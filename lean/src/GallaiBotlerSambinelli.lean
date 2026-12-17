import GallaiBridge
import GallaiRotations
import GallaiLovasz
import GallaiP7Bridge
import GallaiEulerianBlockCut

/-!
# GallaiBotlerSambinelli: Self-Contained Botler-Sambinelli Theorem B

Formalizes Section B of `BOUND_9_14_PARTIAL.md` (zero computer, zero external citations,
axioms strictly within `{propext, Classical.choice, Quot.sound}`):

1. Addibility primitives (`add_edge_towards`, `half_star`, `induced_matching`, `triple_add`).
2. `IsSET` predicate, special SET and Type-II ESET decompositions (`set_special_even`,
   `set_special_odd`, `eset_type2_special`), and `absorb_two_side` (reusing `two_side_join`
   and `split_internal_at` from `GallaiEulerianBlockCut`).
3. Edge-minimal counterexample Claims 1 through 10 on fixed `[Fintype V]` yielding:
   - `botler_sambinelli_connected`: every active-connected graph with `Delta(J) ≤ 3`
     satisfies `FloorBound G` (`2 * P.length ≤ NonIsolatedCount G`) or `IsSET G`.
   - `botler_sambinelli_components`: every graph with `Delta(J) ≤ 3` and no SET active
     component satisfies `FloorBound G`.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

section DefsAndHelpers

variable {V : Type*} [Fintype V]

/-- Floor path-number bound: `G` admits a path decomposition of size `≤ NonIsolatedCount G / 2`. -/
def FloorBound (G : SimpleGraph V) : Prop :=
  ∃ P : List (List V), PathDecomposition G P ∧ 2 * P.length ≤ NonIsolatedCount G

/-- Subcubic even-subgraph hypothesis `Delta(G[E]) ≤ 3`. -/
def SubcubicEven (G : SimpleGraph V) : Prop :=
  ∀ x ∈ evenActive G, (evenNbr G x).card ≤ 3

/-- A SET graph: active-connected, positive even vertices form a single triangle, and every odd
    vertex has at least 2 positive even neighbors. -/
def IsSET (G : SimpleGraph V) : Prop :=
  ActiveConnected G ∧
  (evenActive G).card = 3 ∧
  (∀ a ∈ evenActive G, ∀ b ∈ evenActive G, a ≠ b → G.Adj a b) ∧
  (∀ u : V, (nbr G u).card % 2 = 1 → 2 ≤ (evenNbr G u).card)

/-- Active connected component of `G` containing `v`. -/
def compOf (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter fun w => G.Reachable v w

/-- Every active component `C = compOf G v` (for `v ∈ active G`) satisfies `IsSET (restrictGraph G C)`
    iff it is a SET component of `G`. -/
def NoSETComp (G : SimpleGraph V) : Prop :=
  ∀ v ∈ active G, ¬ IsSET (restrictGraph G (compOf G v))

lemma mem_evenActive_iff_bs {G : SimpleGraph V} {x : V} :
    x ∈ evenActive G ↔ 0 < (nbr G x).card ∧ (nbr G x).card % 2 = 0 := by
  simp [evenActive]

lemma mem_evenNbr_iff_bs {G : SimpleGraph V} {x y : V} :
    y ∈ evenNbr G x ↔ G.Adj x y ∧ y ∈ evenActive G := by
  simp [evenNbr, mem_nbr]

lemma deg_odd_imp_ends_pos {G : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition G P) {v : V} (hodd : (nbr G v).card % 2 = 1) :
    0 < ends P v :=
  odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil G P).mp hP) hodd

lemma mem_compOf_iff {G : SimpleGraph V} {v w : V} :
    w ∈ compOf G v ↔ G.Reachable v w := by
  simp [compOf]

lemma compOf_closed {G : SimpleGraph V} {v x y : V} (hx : x ∈ compOf G v) (hxy : G.Adj x y) :
    y ∈ compOf G v :=
  mem_compOf_iff.mpr ((mem_compOf_iff.mp hx).trans hxy.reachable)

lemma nbr_restrictGraph_compOf_mem {G : SimpleGraph V} {v w : V} (hw : w ∈ compOf G v) :
    nbr (restrictGraph G (compOf G v)) w = nbr G w := by
  ext z; simp only [mem_nbr, restrictGraph]
  exact ⟨fun h => h.1, fun h => ⟨h, hw, compOf_closed hw h⟩⟩

lemma nbr_restrictGraph_compOf_notMem {G : SimpleGraph V} {v w : V} (hw : w ∉ compOf G v) :
    nbr (restrictGraph G (compOf G v)) w = ∅ := by
  ext z; simp only [mem_nbr, restrictGraph, notMem_empty, iff_false]
  exact fun h => hw h.2.1

lemma active_restrictGraph_compOf {G : SimpleGraph V} {v : V} (hv : v ∈ active G) :
    active (restrictGraph G (compOf G v)) = compOf G v := by
  ext w; simp only [active, mem_filter, mem_univ, true_and]
  by_cases hw : w ∈ compOf G v
  · rw [nbr_restrictGraph_compOf_mem hw]
    refine ⟨fun _ => hw, fun _ => ?_⟩
    obtain ⟨p⟩ := mem_compOf_iff.mp hw
    cases p with
    | nil => exact (mem_filter.mp hv).2
    | @cons _ b _ hvb _ =>
      have : ∀ {a b : V} (q : G.Walk a b), a ∈ active G → b ∈ active G := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x y _ hxy _ ih =>
          intro _; exact ih ((mem_active_iff G).mpr ⟨x, hxy.symm⟩)
      exact (mem_filter.mp (this (Walk.cons hvb ‹_›) hv)).2
  · rw [nbr_restrictGraph_compOf_notMem hw]; simp [hw]

lemma activeConnected_restrictGraph_compOf {G : SimpleGraph V} {v : V} (hv : v ∈ active G) :
    ActiveConnected (restrictGraph G (compOf G v)) := by
  intro a ha b hb
  rw [active_restrictGraph_compOf hv] at ha hb
  have hwalk : ∀ {x y : V}, x ∈ compOf G v → G.Walk x y →
      (restrictGraph G (compOf G v)).Reachable x y := by
    intro x y hx q
    induction q with
    | nil => exact Reachable.refl _
    | @cons u w _ huw _ ih =>
      have hw : w ∈ compOf G v := compOf_closed hx huw
      have h1 : (restrictGraph G (compOf G v)).Adj u w := ⟨huw, hx, hw⟩
      exact h1.reachable.trans (ih hw)
  obtain ⟨p1⟩ := mem_compOf_iff.mp ha
  obtain ⟨p2⟩ := mem_compOf_iff.mp hb
  have hvv : v ∈ compOf G v := mem_compOf_iff.mpr (Reachable.refl v)
  exact (hwalk hvv p1).symm.trans (hwalk hvv p2)

lemma subcubicEven_restrictGraph_compOf {G : SimpleGraph V} (hsub : SubcubicEven G)
    {v : V} : SubcubicEven (restrictGraph G (compOf G v)) := by
  intro x hx
  have hx_mem : x ∈ compOf G v := by
    by_contra hnot
    have h0 := nbr_restrictGraph_compOf_notMem hnot
    have hpos := (mem_evenActive_iff_bs.mp hx).1
    rw [h0] at hpos; simp at hpos
  have hxG : x ∈ evenActive G := by
    rw [mem_evenActive_iff_bs] at hx ⊢
    rw [nbr_restrictGraph_compOf_mem hx_mem] at hx; exact hx
  have hsub_nbr : evenNbr (restrictGraph G (compOf G v)) x ⊆ evenNbr G x := by
    intro y hy
    obtain ⟨hxy, hy_ev⟩ := mem_evenNbr_iff_bs.mp hy
    have hy_mem : y ∈ compOf G v := hxy.2.2
    rw [mem_evenActive_iff_bs, nbr_restrictGraph_compOf_mem hy_mem] at hy_ev
    exact mem_evenNbr_iff_bs.mpr ⟨hxy.1, mem_evenActive_iff_bs.mpr hy_ev⟩
  exact (card_le_card hsub_nbr).trans (hsub x hxG)

lemma isSET_two_evenNbr_of_active {G : SimpleGraph V} (hS : IsSET G) {v : V} (hv : v ∈ active G) :
    2 ≤ (evenNbr G v).card := by
  by_cases hev : v ∈ evenActive G
  · have hsub : (evenActive G).erase v ⊆ evenNbr G v := by
      intro w hw
      obtain ⟨hwv, hwE⟩ := mem_erase.mp hw
      exact mem_evenNbr_iff_bs.mpr ⟨hS.2.2.1 v hev w hwE hwv.symm, hwE⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem hev, hS.2.1] at hle; exact hle
  · have hpos : 0 < (nbr G v).card := (mem_filter.mp hv).2
    have hodd : (nbr G v).card % 2 = 1 := by
      by_contra h
      exact hev (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
    exact hS.2.2.2 v hodd

lemma isSET_nonIsolatedCount_odd {G : SimpleGraph V} (hS : IsSET G) :
    NonIsolatedCount G = OddVertexCount G + 3 ∧ NonIsolatedCount G % 2 = 1 := by
  have hpart : active G = (Finset.univ.filter fun v => (nbr G v).card % 2 = 1) ∪ evenActive G := by
    ext v; simp only [active, evenActive, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro hpos; by_cases h : (nbr G v).card % 2 = 1
      · exact Or.inl h
      · exact Or.inr ⟨hpos, by omega⟩
    · rintro (h | ⟨h, _⟩); omega; exact h
  have hdisj : Disjoint (Finset.univ.filter fun v => (nbr G v).card % 2 = 1) (evenActive G) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_evenActive_iff_bs.mp h2).2
    omega
  have hcard : NonIsolatedCount G = OddVertexCount G + 3 := by
    unfold NonIsolatedCount OddVertexCount
    rw [hpart, Finset.card_union_of_disjoint hdisj, hS.2.1]
  obtain ⟨k, hk⟩ := even_oddVertexCount G
  exact ⟨hcard, by omega⟩

lemma isSET_exists_triangle {G : SimpleGraph V} (hS : IsSET G) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      evenActive G = {a, b, c} ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hS.2.1]; omega : 0 < (evenActive G).card)
  have hcard2 : ((evenActive G).erase a).card = 2 := by rw [card_erase_of_mem ha, hS.2.1]
  obtain ⟨b, c, hbc, heq⟩ := Finset.card_eq_two.mp hcard2
  have hb_er : b ∈ (evenActive G).erase a := heq ▸ mem_insert_self b {c}
  have hc_er : c ∈ (evenActive G).erase a := heq ▸ mem_insert_of_mem (mem_singleton_self c)
  obtain ⟨hba, hb⟩ := mem_erase.mp hb_er
  obtain ⟨hca, hc⟩ := mem_erase.mp hc_er
  have hE : evenActive G = {a, b, c} := by
    rw [← Finset.insert_erase ha, heq]
  exact ⟨a, b, c, hba.symm, hca.symm, hbc, hE,
    hS.2.2.1 a ha b hb hba.symm, hS.2.2.1 a ha c hc hca.symm, hS.2.2.1 b hb c hc hbc⟩

end DefsAndHelpers

/-! ## Section 1: Addibility Primitives (Section B.1) -/

section Addibility

variable {V : Type*} [Fintype V]

/-- Single-edge addition towards `a`: inserts `ab` at zero path cost with `TransferEnd P R b a`. -/
lemma add_edge_towards {F : SimpleGraph V} {P : List (List V)} (hP : PathDecomposition F P)
    {a b : V} (hab : a ≠ b) (hnadj : ¬ F.Adj a b) (hcard : (Miss F P a).card < ends P b) :
    ∃ R : List (List V),
      PathDecomposition (addEdges F {s(a, b)}) R ∧
      R.length = P.length ∧
      TransferEnd P R b a := by
  have ha_not : a ∉ ({b} : Finset V) := by simp [hab]
  have hnadj_s : ∀ z ∈ ({b} : Finset V), ¬ F.Adj a z := fun z hz => by
    rw [mem_singleton.mp hz]; exact hnadj
  have hsum : (Miss F P a).card < ∑ z ∈ ({b} : Finset V), ends P z := by
    rw [Finset.sum_singleton]; exact hcard
  obtain ⟨z, hz, R, hR, hRlen, htr⟩ := pool_one hP ha_not hnadj_s hsum
  have hzb : z = b := mem_singleton.mp hz
  rw [hzb] at hR htr
  exact ⟨R, hR, hRlen, htr⟩

omit [Fintype V] in
private lemma addEdges_addStar_insert_bs (F : SimpleGraph V) {a x : V} (hxa : x ≠ a) (I : Finset V) :
    addEdges (addStar F a I) {s(a, x)} = addStar F a (insert x I) := by
  ext u v
  simp only [addEdges, addStar, Set.mem_singleton_iff, mem_insert]
  constructor
  · rintro ((hF | ⟨hne, z, hzI, hEq⟩) | ⟨hne, hEq⟩)
    · exact Or.inl hF
    · exact Or.inr ⟨hne, z, Or.inr hzI, hEq⟩
    · exact Or.inr ⟨hne, x, Or.inl rfl, hEq⟩
  · rintro (hF | ⟨hne, z, rfl | hzI, hEq⟩)
    · exact Or.inl (Or.inl hF)
    · exact Or.inr ⟨hne, hEq⟩
    · exact Or.inl (Or.inr ⟨hne, z, hzI, hEq⟩)

omit [Fintype V] in
private lemma addStar_empty_bs (F : SimpleGraph V) (a : V) : addStar F a ∅ = F := by
  ext u v; simp [addStar, addEdges]

/-- **Half-Star (Section B.1):**
    Adds `k` spokes (`k ≤ (Z.card + 1) / 2`) of a fresh star `aZ` towards `a` at zero path cost,
    optionally forcing a prescribed leaf `z0 ∈ Z` to be included when `1 ≤ k`. -/
lemma half_star {F : SimpleGraph V} {P : List (List V)} (hP : PathDecomposition F P)
    {a : V} {Z : Finset V} (hfresh : FreshStar F a Z)
    (hends : ∀ v ∈ Z ∪ nbr F a, 0 < ends P v)
    (k : ℕ) (hk : k ≤ (Z.card + 1) / 2)
    (z0 : Option V) (hz0 : ∀ z, z0 = some z → z ∈ Z) :
    ∃ (I : Finset V) (R : List (List V)),
      I ⊆ Z ∧ I.card = k ∧
      (1 ≤ k → ∀ z, z0 = some z → z ∈ I) ∧
      PathDecomposition (addStar F a I) R ∧
      R.length = P.length ∧
      (∀ v : V, ends R v + (if v ∈ I then 1 else 0) = ends P v + (if v = a then k else 0)) := by
  induction k with
  | zero =>
    refine ⟨∅, P, empty_subset _, card_empty, fun h => by omega,
      by rw [addStar_empty_bs]; exact hP, rfl, fun v => by simp⟩
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      cases hreq : z0 with
      | some z =>
        have hzZ : z ∈ Z := hz0 z hreq
        have haz : a ≠ z := fun h => hfresh.1 (h ▸ hzZ)
        have hmiss0 : (Miss F P a).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
          have := hends w (mem_union_right _ hnbr); omega
        obtain ⟨R, hR, hRlen, htr⟩ :=
          add_edge_towards hP haz (hfresh.2 z hzZ) (by have := hends z (mem_union_left _ hzZ); omega)
        have hFeq : addEdges F {s(a, z)} = addStar F a {z} := by
          have := addEdges_addStar_insert_bs F haz.symm ∅
          rw [addStar_empty_bs] at this; exact this
        rw [hFeq] at hR
        refine ⟨{z}, R, singleton_subset_iff.mpr hzZ, card_singleton z,
          fun _ w hw => by rw [← Option.some.inj hw]; exact mem_singleton_self z,
          hR, hRlen, fun v => by
            have := htr v; simp only [mem_singleton]; exact this⟩
      | none =>
        have hZpos : 0 < Z.card := by omega
        obtain ⟨z, hzZ⟩ := Finset.card_pos.mp hZpos
        have haz : a ≠ z := fun h => hfresh.1 (h ▸ hzZ)
        have hmiss0 : (Miss F P a).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
          have := hends w (mem_union_right _ hnbr); omega
        obtain ⟨R, hR, hRlen, htr⟩ :=
          add_edge_towards hP haz (hfresh.2 z hzZ) (by have := hends z (mem_union_left _ hzZ); omega)
        have hFeq : addEdges F {s(a, z)} = addStar F a {z} := by
          have := addEdges_addStar_insert_bs F haz.symm ∅
          rw [addStar_empty_bs] at this; exact this
        rw [hFeq] at hR
        refine ⟨{z}, R, singleton_subset_iff.mpr hzZ, card_singleton z,
          (fun _ _ h => by cases h), hR, hRlen, fun v => by
            have := htr v; simp only [mem_singleton]; exact this⟩
    · obtain ⟨I, P1, hIsub, hIcard, hIz0, hP1, hP1len, hP1ends⟩ := ih (by omega)
      let F1 := addStar F a I
      let E := Z \ I
      have haE : a ∉ E := fun h => hfresh.1 (mem_sdiff.mp h).1
      have hnadjE : ∀ y ∈ E, ¬ F1.Adj a y := by
        intro y hy hadj
        obtain ⟨hyZ, hyI⟩ := mem_sdiff.mp hy
        rcases hadj with hF | ⟨_, z, hzI, hEq⟩
        · exact hfresh.2 y hyZ hF
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact hyI hzI
          · exact hfresh.1 (h1 ▸ hIsub hzI)
      have hmiss_sub : Miss F1 P1 a ⊆ I := by
        intro w hw
        obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
        have haw : F1.Adj a w := (mem_nbr F1).mp hnbr
        rcases haw with hF | ⟨_, z, hzI, hEq⟩
        · by_cases hwI : w ∈ I
          · exact hwI
          · have hwa : w ≠ a := hF.ne.symm
            have h1 := hP1ends w
            simp only [hwI, hwa, ite_false, add_zero] at h1
            have h2 := hends w (mem_union_right _ ((mem_nbr F).mpr hF))
            omega
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact hzI
          · exact (hfresh.1 (h1 ▸ hIsub hzI)).elim
      have hmiss_le : (Miss F1 P1 a).card ≤ k := (card_le_card hmiss_sub).trans (le_of_eq hIcard)
      have hE_sum : E.card ≤ ∑ y ∈ E, ends P1 y := by
        calc E.card = ∑ _y ∈ E, 1 := by simp
          _ ≤ ∑ y ∈ E, ends P1 y := Finset.sum_le_sum fun y hy => by
              obtain ⟨hyZ, hyI⟩ := mem_sdiff.mp hy
              have hya : y ≠ a := fun h => hfresh.1 (h ▸ hyZ)
              have h1 := hP1ends y
              simp only [hyI, hya, ite_false, add_zero] at h1
              have h2 := hends y (mem_union_left _ hyZ)
              omega
      have hE_card : E.card = Z.card - k := by
        dsimp only [E]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub, hIcard]
      have hstrict : (Miss F1 P1 a).card < ∑ y ∈ E, ends P1 y := by omega
      obtain ⟨x, hxE, P2, hP2, hP2len, htr⟩ := pool_one hP1 haE hnadjE hstrict
      obtain ⟨hxZ, hxI⟩ := mem_sdiff.mp hxE
      have hxa : x ≠ a := fun h => hfresh.1 (h ▸ hxZ)
      rw [addEdges_addStar_insert_bs F hxa I] at hP2
      refine ⟨insert x I, P2, Finset.insert_subset hxZ hIsub,
        by rw [card_insert_of_notMem hxI, hIcard],
        fun _ z hz => mem_insert_of_mem (hIz0 (by omega) z hz),
        hP2, by omega, fun v => ?_⟩
      have h1 := htr v
      have h2 := hP1ends v
      by_cases hvx : v = x
      · subst hvx
        simp only [ite_true, hxI, ite_false, add_zero, hxa, mem_insert_self] at h1 h2 ⊢
        omega
      · by_cases hva : v = a
        · subst hva
          have haI : v ∉ I := fun h => hfresh.1 (hIsub h)
          simp only [hvx, haI, mem_insert, ite_false, ite_true, or_self, add_zero] at h1 h2 ⊢
          omega
        · simp only [hvx, hva, mem_insert, false_or, ite_false, add_zero] at h1 h2 ⊢
          omega

/-- **Induced Matching (Section B.1):**
    Inserts a finite set `M` of directed missing edges `(a_i, b_i)` towards `a_i` at zero path cost,
    provided all endpoints are pairwise disjoint, `0 < ends P b_i`, `Miss F P a_i = ∅`, and
    no `F`-edge joins `a_i` to `b_j` for `i ≠ j`. -/
lemma induced_matching {F : SimpleGraph V} {P : List (List V)} (hP : PathDecomposition F P)
    (M : Finset (V × V))
    (hne : ∀ e ∈ M, e.1 ≠ e.2)
    (hnadj : ∀ e ∈ M, ¬ F.Adj e.1 e.2)
    (hpos : ∀ e ∈ M, 0 < ends P e.2)
    (hmiss : ∀ e ∈ M, Miss F P e.1 = ∅)
    (hdisj : ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 →
      e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2)
    (hcross : ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → ¬ F.Adj e1.1 e2.2) :
    ∃ R : List (List V),
      PathDecomposition (addEdges F {s | ∃ e ∈ M, s = s(e.1, e.2)}) R ∧
      R.length = P.length ∧
      ∀ v : V, ends R v + (if ∃ e ∈ M, v = e.2 then 1 else 0) =
        ends P v + (if ∃ e ∈ M, v = e.1 then 1 else 0) := by
  induction M using Finset.induction_on with
  | empty =>
    have hFeq : addEdges F {s | ∃ e ∈ (∅ : Finset (V × V)), s = s(e.1, e.2)} = F := by
      ext u v; simp [addEdges]
    rw [hFeq]
    exact ⟨P, hP, rfl, fun v => by simp⟩
  | @insert p M' hpM' ih =>
    have hM'sub : ∀ e ∈ M', e ∈ insert p M' := fun e he => mem_insert_of_mem he
    obtain ⟨R1, hR1, hR1len, hR1ends⟩ := ih
      (fun e he => hne e (hM'sub e he))
      (fun e he => hnadj e (hM'sub e he))
      (fun e he => hpos e (hM'sub e he))
      (fun e he => hmiss e (hM'sub e he))
      (fun e1 h1 e2 h2 => hdisj e1 (hM'sub e1 h1) e2 (hM'sub e2 h2))
      (fun e1 h1 e2 h2 => hcross e1 (hM'sub e1 h1) e2 (hM'sub e2 h2))
    let F1 := addEdges F {s | ∃ e ∈ M', s = s(e.1, e.2)}
    change PathDecomposition F1 R1 at hR1
    have hp_in : p ∈ insert p M' := mem_insert_self p M'
    have hne_p : p.1 ≠ p.2 := hne p hp_in
    have hp_not_M' : ∀ e ∈ M', p ≠ e := fun e he h => hpM' (h ▸ he)
    have hnadj_p : ¬ F1.Adj p.1 p.2 := by
      rintro (hF | ⟨_, e, heM', hEq⟩)
      · exact hnadj p hp_in hF
      · rw [Sym2.eq_iff] at hEq
        have hd := hdisj p hp_in e (hM'sub e heM') (hp_not_M' e heM')
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hd.1 h1
        · exact hd.2.1 h1
    have hmiss1 : (Miss F1 R1 p.1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
      have hpw : F1.Adj p.1 w := (mem_nbr F1).mp hnbr
      rcases hpw with hF | ⟨_, e, heM', hEq⟩
      · have hw_not_snd : ¬ ∃ e ∈ M', w = e.2 := by
          rintro ⟨e, heM', rfl⟩
          exact hcross p hp_in e (hM'sub e heM') (hp_not_M' e heM') hF
        have h1 := hR1ends w
        simp only [hw_not_snd, ite_false, add_zero] at h1
        have hw_pos : 0 < ends P w := by
          by_contra hle0
          have hw0 : ends P w = 0 := by omega
          have hm : w ∈ Miss F P p.1 := mem_filter.mpr ⟨(mem_nbr F).mpr hF, hw0⟩
          rw [hmiss p hp_in] at hm; exact notMem_empty w hm
        omega
      · rw [Sym2.eq_iff] at hEq
        have hd := hdisj p hp_in e (hM'sub e heM') (hp_not_M' e heM')
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hd.1 h1
        · exact hd.2.1 h1
    have hp2_pos : 0 < ends R1 p.2 := by
      have hnot1 : ¬ ∃ e ∈ M', p.2 = e.2 := by
        rintro ⟨e, heM', hEq⟩
        exact (hdisj p hp_in e (hM'sub e heM') (hp_not_M' e heM')).2.2.2 hEq
      have h1 := hR1ends p.2
      simp only [hnot1, ite_false, add_zero] at h1
      have := hpos p hp_in; omega
    obtain ⟨R2, hR2, hR2len, htr⟩ := add_edge_towards hR1 hne_p hnadj_p (by omega)
    have hF2_eq : addEdges F1 {s(p.1, p.2)} =
        addEdges F {s | ∃ e ∈ insert p M', s = s(e.1, e.2)} := by
      ext u v
      simp only [F1, addEdges, Set.mem_singleton_iff, Set.mem_ofPred_eq, mem_insert]
      constructor
      · rintro ((hF | ⟨huv, e, heM', hEq⟩) | ⟨huv, hEq⟩)
        · exact Or.inl hF
        · exact Or.inr ⟨huv, e, Or.inr heM', hEq⟩
        · exact Or.inr ⟨huv, p, Or.inl rfl, hEq⟩
      · rintro (hF | ⟨huv, e, rfl | heM', hEq⟩)
        · exact Or.inl (Or.inl hF)
        · exact Or.inr ⟨huv, hEq⟩
        · exact Or.inl (Or.inr ⟨huv, e, heM', hEq⟩)
    rw [hF2_eq] at hR2
    refine ⟨R2, hR2, by omega, fun v => ?_⟩
    have h1 := htr v
    have h2 := hR1ends v
    by_cases hv1 : v = p.1
    · subst hv1
      have hnot1 : ¬ ∃ e ∈ M', p.1 = e.1 := by
        rintro ⟨e, heM', hEq⟩; exact (hdisj p hp_in e (hM'sub e heM') (hp_not_M' e heM')).1 hEq
      have hnot2 : ¬ ∃ e ∈ M', p.1 = e.2 := by
        rintro ⟨e, heM', hEq⟩; exact (hdisj p hp_in e (hM'sub e heM') (hp_not_M' e heM')).2.1 hEq
      have hex1 : ∃ e ∈ insert p M', p.1 = e.1 := ⟨p, hp_in, rfl⟩
      have hnot2' : ¬ ∃ e ∈ insert p M', p.1 = e.2 := by
        rintro ⟨e, he, hEq⟩
        rcases mem_insert.mp he with rfl | heM'
        · exact hne_p hEq
        · exact hnot2 ⟨e, heM', hEq⟩
      simp only [hne_p, hnot1, hnot2, hex1, hnot2', ite_true, ite_false, add_zero] at h1 h2 ⊢
      omega
    · by_cases hv2 : v = p.2
      · subst hv2
        have hnot1 : ¬ ∃ e ∈ M', p.2 = e.1 := by
          rintro ⟨e, heM', hEq⟩; exact (hdisj p hp_in e (hM'sub e heM') (hp_not_M' e heM')).2.2.1 hEq
        have hnot2 : ¬ ∃ e ∈ M', p.2 = e.2 := by
          rintro ⟨e, heM', hEq⟩; exact (hdisj p hp_in e (hM'sub e heM') (hp_not_M' e heM')).2.2.2 hEq
        have hex2 : ∃ e ∈ insert p M', p.2 = e.2 := ⟨p, hp_in, rfl⟩
        have hnot1' : ¬ ∃ e ∈ insert p M', p.2 = e.1 := by
          rintro ⟨e, he, hEq⟩
          rcases mem_insert.mp he with rfl | heM'
          · exact hne_p.symm hEq
          · exact hnot1 ⟨e, heM', hEq⟩
        simp only [hv1, hnot1, hnot2, hex2, hnot1', ite_true, ite_false, add_zero] at h1 h2 ⊢
        omega
      · have hiff1 : (∃ e ∈ insert p M', v = e.1) ↔ (∃ e ∈ M', v = e.1) := by
          constructor
          · rintro ⟨e, he, rfl⟩
            rcases mem_insert.mp he with rfl | heM'
            · exact (hv1 rfl).elim
            · exact ⟨e, heM', rfl⟩
          · rintro ⟨e, heM', rfl⟩; exact ⟨e, mem_insert_of_mem heM', rfl⟩
        have hiff2 : (∃ e ∈ insert p M', v = e.2) ↔ (∃ e ∈ M', v = e.2) := by
          constructor
          · rintro ⟨e, he, rfl⟩
            rcases mem_insert.mp he with rfl | heM'
            · exact (hv2 rfl).elim
            · exact ⟨e, heM', rfl⟩
          · rintro ⟨e, heM', rfl⟩; exact ⟨e, mem_insert_of_mem heM', rfl⟩
        simp only [hv1, hv2, hiff1, hiff2, ite_false, add_zero] at h1 h2 ⊢
        omega

/-- **Triple Addition (Section B.1):**
    Restores 3 missing spokes `aZ` at zero path cost when `1 ≤ ends P a`, every vertex of
    `Z ∪ nbr F a` has an end, and every `z ∈ Z` has at most 2 passing neighbors after 2 inward
    additions (in particular `((nbr F z).filter (fun w => w ∉ Z ∧ ends P w = 0)).card = 0`).
    Increases `ends a` by 1 and preserves `ends` outside `insert a Z`. -/
lemma triple_add {F : SimpleGraph V} {P : List (List V)} (hP : PathDecomposition F P)
    {a : V} {Z : Finset V} (hfresh : FreshStar F a Z) (hZ3 : Z.card = 3)
    (ha_pos : 1 ≤ ends P a)
    (hends : ∀ v ∈ Z ∪ nbr F a, 0 < ends P v)
    (hZ_miss : ∀ z ∈ Z, ((nbr F z).filter fun w => w ∉ Z ∧ ends P w = 0).card = 0) :
    ∃ R : List (List V),
      PathDecomposition (addStar F a Z) R ∧
      R.length = P.length ∧
      ends R a = ends P a + 1 ∧
      ∀ v : V, v ≠ a → v ∉ Z → ends R v = ends P v := by
  obtain ⟨I, R1, hIsub, hIcard, _, hR1, hR1len, hR1ends⟩ :=
    half_star hP hfresh hends 2 (by omega) none (fun _ h => by cases h)
  have hrem_card : (Z \ I).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub, hZ3, hIcard]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hz_mem : z ∈ Z \ I := hz_eq ▸ mem_singleton_self z
  obtain ⟨hzZ, hzI⟩ := mem_sdiff.mp hz_mem
  have hza : z ≠ a := fun h => hfresh.1 (h ▸ hzZ)
  let F1 := addStar F a I
  change PathDecomposition F1 R1 at hR1
  have hnadj_za : ¬ F1.Adj z a := by
    rintro (hF | ⟨_, w, hwI, hEq⟩)
    · exact hfresh.2 z hzZ hF.symm
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hza h1
      · exact hzI (h1 ▸ hwI)
  have hmiss_le : (Miss F1 R1 z).card ≤ 2 := by
    have hsub : Miss F1 R1 z ⊆ I := by
      intro w hw
      obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
      have hzw : F1.Adj z w := (mem_nbr F1).mp hnbr
      rcases hzw with hF | ⟨_, y, hyI, hEq⟩
      · by_cases hwI : w ∈ I
        · exact hwI
        · by_cases hwa : w = a
          · subst hwa; exact (hfresh.2 z hzZ hF.symm).elim
          · have h1 := hR1ends w
            simp only [hwI, hwa, ite_false, add_zero] at h1
            have hw0 : ends P w = 0 := by omega
            have hw_not_Z : w ∉ Z := fun hwZ => by
              have := hends w (mem_union_left _ hwZ); omega
            have hmem_f : w ∈ (nbr F z).filter fun u => u ∉ Z ∧ ends P u = 0 :=
              mem_filter.mpr ⟨(mem_nbr F).mpr hF, hw_not_Z, hw0⟩
            have hpos := Finset.card_pos.mpr ⟨w, hmem_f⟩
            have := hZ_miss z hzZ; omega
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩
        · exact (hza h1).elim
        · exact (hzI hyI).elim
    exact (card_le_card hsub).trans (le_of_eq hIcard)
  have hR1_a : ends R1 a = ends P a + 2 := by
    have h1 := hR1ends a
    have haI : a ∉ I := fun h => hfresh.1 (hIsub h)
    simp only [haI, ite_false, add_zero, ite_true] at h1
    omega
  obtain ⟨R2, hR2, hR2len, htr⟩ := add_edge_towards hR1 hza hnadj_za (by omega)
  have hZ_ins : insert z I = Z := by
    ext w; simp only [mem_insert]
    constructor
    · rintro (rfl | hwI); exact hzZ; exact hIsub hwI
    · intro hwZ; by_cases hwI : w ∈ I
      · exact Or.inr hwI
      · left; exact mem_singleton.mp (hz_eq ▸ mem_sdiff.mpr ⟨hwZ, hwI⟩)
  have hFeq : addEdges F1 {s(z, a)} = addStar F a Z := by
    have hsw : s(z, a) = s(a, z) := Sym2.eq_swap
    rw [hsw, addEdges_addStar_insert_bs F hza I, hZ_ins]
  rw [hFeq] at hR2
  refine ⟨R2, hR2, by omega, ?_, fun v hva hvZ => ?_⟩
  · have := htr a; simp [hza.symm] at this; omega
  · have hvz : v ≠ z := fun h => hvZ (h ▸ hzZ)
    have hvI : v ∉ I := fun h => hvZ (hIsub h)
    have h1 := htr v; simp [hva, hvz] at h1
    have h2 := hR1ends v; simp [hvI, hva] at h2
    omega

end Addibility

/-! ## Section 2: Special SET / ESET Decompositions & Absorption (Section B.3) -/

section SpecialAndAbsorption

variable {V : Type*} [Fintype V]

/-- **Special SET Decomposition at Two Even Vertices (Section B.3):**
    On any SET graph `K` with distinct even triangle vertices `a, b`, there is a decomposition `P`
    with `2 * P.length = NonIsolatedCount K + 1`, `ends P a = 2`, `ends P b = 2`, and `ends P v = 1`
    for every odd vertex `v` of `K`. -/
lemma set_special_even {K : SimpleGraph V} (hS : IsSET K) {a b : V}
    (ha : a ∈ evenActive K) (hb : b ∈ evenActive K) (hab : a ≠ b) :
    ∃ P : List (List V),
      PathDecomposition K P ∧
      2 * P.length = NonIsolatedCount K + 1 ∧
      ends P a = 2 ∧ ends P b = 2 ∧
      (∀ v : V, (nbr K v).card % 2 = 1 → ends P v = 1) := by
  obtain ⟨a0, b0, c0, _, _, _, hE3, _, _, _⟩ := isSET_exists_triangle hS
  have hKab : K.Adj a b := hS.2.2.1 a ha b hb hab
  let K' := deleteEdges K {s(a, b)}
  have hdeg' : ∀ v : V, (nbr K' v).card =
      if v = a ∨ v = b then (nbr K v).card - 1 else (nbr K v).card := by
    intro v
    by_cases hva : v = a
    · subst hva
      have heq : nbr K' v = (nbr K v).erase b := by
        ext w; simp only [mem_nbr, mem_erase, K', deleteEdges, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨hvw, hnot⟩
          exact ⟨fun hwb => hnot (Or.inl ⟨True.intro, hwb⟩), hvw⟩
        · rintro ⟨hwb, hvw⟩
          refine ⟨hvw, fun h => ?_⟩
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hwb h2; exact hab h1
      rw [heq, card_erase_of_mem ((mem_nbr K).mpr hKab), if_pos (Or.inl rfl)]
    · by_cases hvb : v = b
      · subst hvb
        have heq : nbr K' v = (nbr K v).erase a := by
          ext w; simp only [mem_nbr, mem_erase, K', deleteEdges, Set.mem_singleton_iff, Sym2.eq_iff]
          constructor
          · rintro ⟨hvw, hnot⟩
            exact ⟨fun hwa => hnot (Or.inr ⟨True.intro, hwa⟩), hvw⟩
          · rintro ⟨hwa, hvw⟩
            refine ⟨hvw, fun h => ?_⟩
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1.symm; exact hwa h2
        rw [heq, card_erase_of_mem ((mem_nbr K).mpr hKab.symm), if_pos (Or.inr rfl)]
      · have heq : nbr K' v = nbr K v := by
          ext w; simp only [mem_nbr, K', deleteEdges, Set.mem_singleton_iff, Sym2.eq_iff]
          refine ⟨fun h => h.1, fun hvw => ⟨hvw, fun h => ?_⟩⟩
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hva h1; exact hvb h1
        rw [heq, if_neg (by push Not; exact ⟨hva, hvb⟩)]
  have hind' : ∀ x ∈ evenActive K', evenNbr K' x = ∅ := by
    intro x hx
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hxy, hy_ev⟩ := mem_evenNbr_iff_bs.mp hy
    have hxin : x ∈ evenActive K ∧ x ≠ a ∧ x ≠ b := by
      have hx' := mem_evenActive_iff_bs.mp hx
      rw [hdeg' x] at hx'
      by_cases h1 : x = a ∨ x = b
      · rw [if_pos h1] at hx'
        rcases h1 with rfl | rfl
        · have := (mem_evenActive_iff_bs.mp ha).2; omega
        · have := (mem_evenActive_iff_bs.mp hb).2; omega
      · rw [if_neg h1] at hx'
        push Not at h1
        exact ⟨mem_evenActive_iff_bs.mpr hx', h1.1, h1.2⟩
    have hyin : y ∈ evenActive K ∧ y ≠ a ∧ y ≠ b := by
      have hy' := mem_evenActive_iff_bs.mp hy_ev
      rw [hdeg' y] at hy'
      by_cases h1 : y = a ∨ y = b
      · rw [if_pos h1] at hy'
        rcases h1 with rfl | rfl
        · have := (mem_evenActive_iff_bs.mp ha).2; omega
        · have := (mem_evenActive_iff_bs.mp hb).2; omega
      · rw [if_neg h1] at hy'
        push Not at h1
        exact ⟨mem_evenActive_iff_bs.mpr hy', h1.1, h1.2⟩
    have hcard_le1 : (((evenActive K).erase a).erase b).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hS.2.1]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_le1
    have hx_eq : x = z := mem_singleton.mp (hz ▸ mem_erase.mpr ⟨hxin.2.2, mem_erase.mpr ⟨hxin.2.1, hxin.1⟩⟩)
    have hy_eq : y = z := mem_singleton.mp (hz ▸ mem_erase.mpr ⟨hyin.2.2, mem_erase.mpr ⟨hyin.2.1, hyin.1⟩⟩)
    exact hxy.ne (hx_eq.trans hy_eq.symm)
  obtain ⟨P0, hP0, hP0len⟩ := independent_even K' hind'
  have hact_le : NonIsolatedCount K' ≤ NonIsolatedCount K := by
    refine card_le_card fun v hv => ?_
    have hpos : 0 < (nbr K' v).card := (mem_filter.mp hv).2
    have hle : (nbr K' v).card ≤ (nbr K v).card :=
      card_le_card fun w hw => (mem_nbr K).mpr ((mem_nbr K').mp hw).1
    exact mem_filter.mpr ⟨mem_univ v, by omega⟩
  have hodd_set : (Finset.univ.filter fun v => (nbr K' v).card % 2 = 1) =
      insert a (insert b (Finset.univ.filter fun v => (nbr K v).card % 2 = 1)) := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, hdeg' v]
    by_cases hva : v = a
    · subst hva; have := mem_evenActive_iff_bs.mp ha; simp only [true_or, ite_true, iff_true]; omega
    · by_cases hvb : v = b
      · subst hvb; have := mem_evenActive_iff_bs.mp hb; simp only [or_true, true_or, ite_true, iff_true]; omega
      · simp [hva, hvb]
  have ha_not_odd : a ∉ Finset.univ.filter fun v => (nbr K v).card % 2 = 1 := by
    simp only [mem_filter, mem_univ, true_and]; have := (mem_evenActive_iff_bs.mp ha).2; omega
  have hb_not_odd : b ∉ Finset.univ.filter fun v => (nbr K v).card % 2 = 1 := by
    simp only [mem_filter, mem_univ, true_and]; have := (mem_evenActive_iff_bs.mp hb).2; omega
  have hodd_card : OddVertexCount K' = NonIsolatedCount K - 1 := by
    unfold OddVertexCount
    rw [hodd_set, card_insert_of_notMem (by simp [hab, ha_not_odd]),
      card_insert_of_notMem hb_not_odd]
    have := isSET_nonIsolatedCount_odd hS
    unfold OddVertexCount at this; omega
  have hsum_ge : OddVertexCount K' ≤ ∑ v : V, ends P0 v := by
    calc OddVertexCount K'
        = ∑ _v ∈ Finset.univ.filter (fun v => (nbr K' v).card % 2 = 1), 1 := by simp [OddVertexCount]
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v => (nbr K' v).card % 2 = 1), ends P0 v :=
          Finset.sum_le_sum fun v hv => deg_odd_imp_ends_pos hP0 (mem_filter.mp hv).2
      _ ≤ ∑ v : V, ends P0 v := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum_eq := ends_sum_eq (fun p hp => (hP0.1 p hp).1)
  have hn_odd := isSET_nonIsolatedCount_odd hS
  have hP0_exact : 2 * P0.length = NonIsolatedCount K - 1 := by omega
  have hends_eq1 : ∀ v : V, (nbr K' v).card % 2 = 1 → ends P0 v = 1 := by
    intro v hv
    by_contra hne1
    have hge2 : 2 ≤ ends P0 v := by have := deg_odd_imp_ends_pos hP0 hv; omega
    let O' := Finset.univ.filter fun w : V => (nbr K' w).card % 2 = 1
    have hvO : v ∈ O' := mem_filter.mpr ⟨mem_univ v, hv⟩
    have hsplit := Finset.add_sum_erase O' (fun w => ends P0 w) hvO
    have hrest : (O'.erase v).card ≤ ∑ w ∈ O'.erase v, ends P0 w := by
      calc (O'.erase v).card = ∑ _w ∈ O'.erase v, 1 := by simp
        _ ≤ ∑ w ∈ O'.erase v, ends P0 w :=
          Finset.sum_le_sum fun w hw => deg_odd_imp_ends_pos hP0 (mem_filter.mp (mem_erase.mp hw).2).2
    have hle_univ : ∑ w ∈ O', ends P0 w ≤ ∑ w : V, ends P0 w :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hOcard : (O'.erase v).card + 1 = OddVertexCount K' := by
      have hOeq : OddVertexCount K' = O'.card := rfl
      rw [hOeq, card_erase_of_mem hvO]
      have : 0 < O'.card := Finset.card_pos.mpr ⟨v, hvO⟩; omega
    omega
  -- Prepend `[a, b]` to `P0`!
  let P := [a, b] :: P0
  have hab_not_K' : s(a, b) ∉ K'.edgeSet := fun h => h.2 rfl
  have hP_pd : PathDecomposition K P := by
    refine ⟨fun p hp => ?_, ?_, fun e => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp0
      · refine ⟨by simp, by simp [hab], fun e he => ?_⟩
        simp only [steps_cons_cons, steps_singleton, List.mem_singleton] at he
        rw [he]; exact hKab
      · have hsp := hP0.1 p hp0
        exact ⟨hsp.1, hsp.2.1, fun e he => by
          rcases sym2_exists_eq e with ⟨u, v, rfl⟩; exact (hsp.2.2 _ he).1⟩
    · simp only [P, List.flatMap_cons, steps_cons_cons, steps_singleton, List.cons_append,
        List.nil_append, List.nodup_cons]
      exact ⟨fun hm => hab_not_K' ((hP0.2.2 _).mp hm), hP0.2.1⟩
    · simp only [P, List.flatMap_cons, steps_cons_cons, steps_singleton, List.cons_append,
        List.nil_append, List.mem_cons, hP0.2.2]
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      simp only [mem_edgeSet, K', deleteEdges, Set.mem_singleton_iff]
      constructor
      · rintro (hEq | ⟨hK, _⟩)
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hKab; exact hKab.symm
        · exact hK
      · intro hK
        by_cases hEq : s(u, v) = s(a, b)
        · exact Or.inl hEq
        · exact Or.inr ⟨hK, hEq⟩
  have hP_ends : ∀ v : V, ends P v =
      ends P0 v + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
    intro v
    simp only [P, ends, List.flatMap_cons, List.count_append, pathEnds_cons_cons,
      List.getLast_singleton, List.count_cons, List.count_nil, beq_iff_eq]
    by_cases h1 : v = a <;> by_cases h2 : v = b
    · exact (hab (h1.symm.trans h2)).elim
    · subst h1; simp [hab, hab.symm]; omega
    · subst h2; simp [hab, hab.symm]; omega
    · have h1' := Ne.symm h1; have h2' := Ne.symm h2; simp [*]
  have ha_odd' : (nbr K' a).card % 2 = 1 := by
    rw [hdeg' a, if_pos (Or.inl rfl)]; have := mem_evenActive_iff_bs.mp ha; omega
  have hb_odd' : (nbr K' b).card % 2 = 1 := by
    rw [hdeg' b, if_pos (Or.inr rfl)]; have := mem_evenActive_iff_bs.mp hb; omega
  refine ⟨P, hP_pd, by simp only [P, List.length_cons]; omega,
    by rw [hP_ends a, hends_eq1 a ha_odd']; simp [hab],
    by rw [hP_ends b, hends_eq1 b hb_odd']; simp [hab.symm], fun v hv => ?_⟩
  have hva : v ≠ a := fun h => by subst h; have := (mem_evenActive_iff_bs.mp ha).2; omega
  have hvb : v ≠ b := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hb).2; omega
  have hv_odd' : (nbr K' v).card % 2 = 1 := by
    rw [hdeg' v, if_neg (by push Not; exact ⟨hva, hvb⟩)]; exact hv
  rw [hP_ends v, hends_eq1 v hv_odd']; simp [hva, hvb]

/-- **Special SET Decomposition at an Odd Vertex (Section B.3):**
    On any SET graph `K` and odd vertex `u`, there is a decomposition `P` with
    `2 * P.length = NonIsolatedCount K + 1` and `ends P u = 3`. -/
lemma set_special_odd {K : SimpleGraph V} (hS : IsSET K) {u : V}
    (hu : (nbr K u).card % 2 = 1) :
    ∃ P : List (List V),
      PathDecomposition K P ∧
      2 * P.length = NonIsolatedCount K + 1 ∧
      ends P u = 3 := by
  let Z := evenNbr K u
  have hZsub : Z ⊆ nbr K u := filter_subset _ _
  have hZ_ev : ∀ z ∈ Z, z ∈ evenActive K := fun z hz => (mem_evenNbr_iff_bs.mp hz).2
  have hZ_ge2 : 2 ≤ Z.card := hS.2.2.2 u hu
  have hZ_le3 : Z.card ≤ 3 := by
    have hsub : Z ⊆ evenActive K := fun z hz => hZ_ev z hz
    exact (card_le_card hsub).trans (le_of_eq hS.2.1)
  have hu_not_Z : u ∉ Z := fun h => ((mem_nbr K).mp (hZsub h)).ne rfl
  let K' := deleteStar K u Z
  have hdeg' : ∀ v : V, (nbr K' v).card =
      if v = u then (nbr K u).card - Z.card
      else if v ∈ Z then (nbr K v).card - 1
      else (nbr K v).card := fun v => card_nbr_deleteStar hZsub v
  have hind' : ∀ x ∈ evenActive K', evenNbr K' x = ∅ := by
    intro x hx
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hxy, hy_ev⟩ := mem_evenNbr_iff_bs.mp hy
    have hcheck : ∀ w, w ∈ evenActive K' →
        (Z.card = 2 ∧ w ∈ evenActive K \ Z) ∨ (Z.card = 3 ∧ w = u) := by
      intro w hw
      have hw' := mem_evenActive_iff_bs.mp hw
      rw [hdeg' w] at hw'
      by_cases hwu : w = u
      · subst hwu; rw [if_pos rfl] at hw'
        exact Or.inr ⟨by omega, rfl⟩
      · by_cases hwZ : w ∈ Z
        · rw [if_neg hwu, if_pos hwZ] at hw'
          have := (mem_evenActive_iff_bs.mp (hZ_ev w hwZ)).2; omega
        · rw [if_neg hwu, if_neg hwZ] at hw'
          have hwE : w ∈ evenActive K := mem_evenActive_iff_bs.mpr hw'
          have hZ_ne3 : Z.card ≠ 3 := fun h3 => by
            have hEq : Z = evenActive K :=
              Finset.eq_of_subset_of_card_le (fun z hz => hZ_ev z hz) (by rw [hS.2.1, h3])
            exact hwZ (hEq ▸ hwE)
          exact Or.inl ⟨by omega, mem_sdiff.mpr ⟨hwE, hwZ⟩⟩
    rcases hcheck x hx with ⟨h2, hx_sd⟩ | ⟨h3, rfl⟩
    · rcases hcheck y hy_ev with ⟨_, hy_sd⟩ | ⟨h3, _⟩
      · have hsd1 : (evenActive K \ Z).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (fun z hz => hZ_ev z hz), hS.2.1, h2]
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hsd1
        have hx_eq : x = c := mem_singleton.mp (hc ▸ hx_sd)
        have hy_eq : y = c := mem_singleton.mp (hc ▸ hy_sd)
        exact hxy.ne (hx_eq.trans hy_eq.symm)
      · omega
    · rcases hcheck y hy_ev with ⟨h2, _⟩ | ⟨_, rfl⟩
      · omega
      · exact hxy.ne rfl
  obtain ⟨P0, hP0, hP0len⟩ := independent_even K' hind'
  have hact_le : NonIsolatedCount K' ≤ NonIsolatedCount K := by
    refine card_le_card fun v hv => ?_
    have hpos : 0 < (nbr K' v).card := (mem_filter.mp hv).2
    have hle : (nbr K' v).card ≤ (nbr K v).card :=
      card_le_card fun w hw => (mem_nbr K).mpr ((mem_nbr K').mp hw).1
    exact mem_filter.mpr ⟨mem_univ v, by omega⟩
  have hn_odd := isSET_nonIsolatedCount_odd hS
  have hodd_card : OddVertexCount K' = NonIsolatedCount K - 1 := by
    by_cases hZ2 : Z.card = 2
    · have hodd_set : (Finset.univ.filter fun v => (nbr K' v).card % 2 = 1) =
          (Finset.univ.filter fun v => (nbr K v).card % 2 = 1) ∪ Z := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_union, hdeg' v]
        by_cases hvu : v = u
        · subst hvu; rw [if_pos rfl]
          have hle : Z.card ≤ (nbr K v).card := card_le_card hZsub
          simp only [hu, hu_not_Z, or_false, iff_true]; omega
        · by_cases hvZ : v ∈ Z
          · rw [if_neg hvu, if_pos hvZ]
            have := mem_evenActive_iff_bs.mp (hZ_ev v hvZ); simp [hvZ]; omega
          · rw [if_neg hvu, if_neg hvZ]; simp [hvZ]
      have hdisj : Disjoint (Finset.univ.filter fun v => (nbr K v).card % 2 = 1) Z := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have := (mem_filter.mp h1).2
        have := (mem_evenActive_iff_bs.mp (hZ_ev v h2)).2; omega
      unfold OddVertexCount; rw [hodd_set, Finset.card_union_of_disjoint hdisj, hZ2]
      unfold OddVertexCount at hn_odd; omega
    · have hZ3 : Z.card = 3 := by omega
      have hodd_set : (Finset.univ.filter fun v => (nbr K' v).card % 2 = 1) =
          ((Finset.univ.filter fun v => (nbr K v).card % 2 = 1).erase u) ∪ Z := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_union, mem_erase, hdeg' v]
        by_cases hvu : v = u
        · subst hvu; rw [if_pos rfl]
          have hle : Z.card ≤ (nbr K v).card := card_le_card hZsub
          simp only [hu_not_Z, ne_eq, not_true_eq_false, false_and, or_false, iff_false]; omega
        · by_cases hvZ : v ∈ Z
          · rw [if_neg hvu, if_pos hvZ]
            have := mem_evenActive_iff_bs.mp (hZ_ev v hvZ); simp [hvZ]; omega
          · rw [if_neg hvu, if_neg hvZ]; simp [hvu, hvZ]
      have hdisj : Disjoint ((Finset.univ.filter fun v => (nbr K v).card % 2 = 1).erase u) Z := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have := (mem_filter.mp (mem_erase.mp h1).2).2
        have := (mem_evenActive_iff_bs.mp (hZ_ev v h2)).2; omega
      unfold OddVertexCount
      rw [hodd_set, Finset.card_union_of_disjoint hdisj,
        card_erase_of_mem (mem_filter.mpr ⟨mem_univ u, hu⟩), hZ3]
      have hOpos : 0 < OddVertexCount K :=
        Finset.card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩
      unfold OddVertexCount at hn_odd hOpos; omega
  have hsum_eq := ends_sum_eq (fun p hp => (hP0.1 p hp).1)
  have hsum_ge : OddVertexCount K' ≤ ∑ v : V, ends P0 v := by
    calc OddVertexCount K'
        = ∑ _v ∈ Finset.univ.filter (fun v => (nbr K' v).card % 2 = 1), 1 := by simp [OddVertexCount]
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v => (nbr K' v).card % 2 = 1), ends P0 v :=
          Finset.sum_le_sum fun v hv => deg_odd_imp_ends_pos hP0 (mem_filter.mp hv).2
      _ ≤ ∑ v : V, ends P0 v := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hP0_exact : 2 * P0.length = NonIsolatedCount K - 1 := by omega
  have hends_eq1 : ∀ v : V, (nbr K' v).card % 2 = 1 → ends P0 v = 1 := by
    intro v hv
    by_contra hne1
    have hge2 : 2 ≤ ends P0 v := by have := deg_odd_imp_ends_pos hP0 hv; omega
    let O' := Finset.univ.filter fun w : V => (nbr K' w).card % 2 = 1
    have hvO : v ∈ O' := mem_filter.mpr ⟨mem_univ v, hv⟩
    have hsplit := Finset.add_sum_erase O' (fun w => ends P0 w) hvO
    have hrest : (O'.erase v).card ≤ ∑ w ∈ O'.erase v, ends P0 w := by
      calc (O'.erase v).card = ∑ _w ∈ O'.erase v, 1 := by simp
        _ ≤ ∑ w ∈ O'.erase v, ends P0 w :=
          Finset.sum_le_sum fun w hw => deg_odd_imp_ends_pos hP0 (mem_filter.mp (mem_erase.mp hw).2).2
    have hle_univ : ∑ w ∈ O', ends P0 w ≤ ∑ w : V, ends P0 w :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hOcard : (O'.erase v).card + 1 = OddVertexCount K' := by
      have hOeq : OddVertexCount K' = O'.card := rfl
      rw [hOeq, card_erase_of_mem hvO]
      have : 0 < O'.card := Finset.card_pos.mpr ⟨v, hvO⟩; omega
    omega
  have hends_eq0 : ∀ v : V, (nbr K' v).card % 2 = 0 → ends P0 v = 0 := by
    intro v hv
    by_contra hne0
    have hpos : 0 < ends P0 v := Nat.pos_of_ne_zero hne0
    let O' := Finset.univ.filter fun w : V => (nbr K' w).card % 2 = 1
    have hv_notO : v ∉ O' := by simp [O', hv]
    have hsub : insert v O' ⊆ Finset.univ := subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => ends P0 w) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert hv_notO] at hle
    have hOsum : OddVertexCount K' ≤ ∑ w ∈ O', ends P0 w := by
      calc OddVertexCount K' = ∑ _w ∈ O', 1 := by simp [OddVertexCount, O']
        _ ≤ ∑ w ∈ O', ends P0 w :=
            Finset.sum_le_sum fun w hw => deg_odd_imp_ends_pos hP0 (mem_filter.mp hw).2
    omega
  have hfreshZ : FreshStar K' u Z := ⟨hu_not_Z, fun z hz h => h.2 ⟨z, hz, rfl⟩⟩
  have hends_Z_nbr : ∀ v ∈ Z ∪ nbr K' u, 0 < ends P0 v := by
    intro v hv
    rcases mem_union.mp hv with hvZ | hvn
    · have hvu : v ≠ u := fun h => hu_not_Z (h ▸ hvZ)
      apply deg_odd_imp_ends_pos hP0
      rw [hdeg' v, if_neg hvu, if_pos hvZ]
      have := mem_evenActive_iff_bs.mp (hZ_ev v hvZ); omega
    · have huv : K'.Adj u v := (mem_nbr K').mp hvn
      have hvu : v ≠ u := huv.ne.symm
      have hvZ : v ∉ Z := fun h => huv.2 ⟨v, h, rfl⟩
      apply deg_odd_imp_ends_pos hP0
      rw [hdeg' v, if_neg hvu, if_neg hvZ]
      by_contra hev
      have hv_pos : 0 < (nbr K v).card := Finset.card_pos.mpr ⟨u, (mem_nbr K).mpr huv.1.symm⟩
      exact hvZ (mem_evenNbr_iff_bs.mpr ⟨huv.1, mem_evenActive_iff_bs.mpr ⟨hv_pos, by omega⟩⟩)
  -- Use `half_star` to add `Z.card - 1` spokes towards `u`!
  have hk_le : Z.card - 1 ≤ (Z.card + 1) / 2 := by omega
  obtain ⟨I, P1, hIsub, hIcard, _, hP1, hP1len, hP1ends⟩ :=
    half_star hP0 hfreshZ hends_Z_nbr (Z.card - 1) hk_le none (fun _ h => by cases h)
  have hrem1 : (Z \ I).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub, hIcard]; omega
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrem1
  have hz_mem : z ∈ Z \ I := hz_eq ▸ mem_singleton_self z
  obtain ⟨hzZ, hzI⟩ := mem_sdiff.mp hz_mem
  have huz : u ≠ z := fun h => hu_not_Z (h ▸ hzZ)
  have hZ_ins : insert z I = Z := by
    ext w; simp only [mem_insert]
    constructor
    · rintro (rfl | hwI); exact hzZ; exact hIsub hwI
    · intro hwZ; by_cases hwI : w ∈ I
      · exact Or.inr hwI
      · left; exact mem_singleton.mp (hz_eq ▸ mem_sdiff.mpr ⟨hwZ, hwI⟩)
  -- Prepend `[u, z]` to `P1`!
  let P := [u, z] :: P1
  have huz_not_F1 : s(u, z) ∉ (addStar K' u I).edgeSet := by
    rintro (hK' | ⟨_, w, hwI, hEq⟩)
    · exact hK'.2 ⟨z, hzZ, rfl⟩
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hzI hwI
      · change u = w at h1; exact hu_not_Z (h1 ▸ hIsub hwI)
  have hK_eq : addEdges (addStar K' u I) {s(u, z)} = K := by
    rw [addEdges_addStar_insert_bs K' huz.symm I, hZ_ins]
    ext a b; simp only [addStar, K', deleteStar]
    constructor
    · rintro (⟨hK, _⟩ | ⟨_, w, hwZ, hEq⟩)
      · exact hK
      · have huw : K.Adj u w := (mem_nbr K).mp (hZsub hwZ)
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huw; exact huw.symm
    · intro hab
      by_cases hex : ∃ w ∈ Z, s(a, b) = s(u, w)
      · obtain ⟨w, hwZ, hEq⟩ := hex; exact Or.inr ⟨hab.ne, w, hwZ, hEq⟩
      · exact Or.inl ⟨hab, fun h => hex h⟩
  have hP_pd : PathDecomposition K P := by
    rw [← hK_eq]
    refine ⟨fun p hp => ?_, ?_, fun e => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp1
      · refine ⟨by simp, by simp [huz], fun e he => ?_⟩
        simp only [steps_cons_cons, steps_singleton, List.mem_singleton] at he
        rw [he]; exact Or.inr ⟨huz, rfl⟩
      · have hsp := hP1.1 p hp1
        exact ⟨hsp.1, hsp.2.1, fun e he => by
          rcases sym2_exists_eq e with ⟨a, b, rfl⟩; exact Or.inl (hsp.2.2 _ he)⟩
    · simp only [P, List.flatMap_cons, steps_cons_cons, steps_singleton, List.cons_append,
        List.nil_append, List.nodup_cons]
      exact ⟨fun hm => huz_not_F1 ((hP1.2.2 _).mp hm), hP1.2.1⟩
    · simp only [P, List.flatMap_cons, steps_cons_cons, steps_singleton, List.cons_append,
        List.nil_append, List.mem_cons, hP1.2.2]
      rcases sym2_exists_eq e with ⟨a, b, rfl⟩
      simp only [mem_edgeSet, addEdges, Set.mem_singleton_iff]
      constructor
      · rintro (hEq | hF1)
        · have hne : a ≠ b := by
            rintro rfl; simp only [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
            · exact huz h1
            · exact huz.symm h1
          exact Or.inr ⟨hne, hEq⟩
        · exact Or.inl hF1
      · rintro (hF1 | ⟨_, hEq⟩); exact Or.inr hF1; exact Or.inl hEq
  have hP0_u : ends P0 u = 3 - Z.card := by
    have hle : Z.card ≤ (nbr K u).card := card_le_card hZsub
    by_cases hZ2 : Z.card = 2
    · rw [hends_eq1 u (by rw [hdeg' u, if_pos rfl]; omega), hZ2]
    · have hZ3 : Z.card = 3 := by omega
      rw [hends_eq0 u (by rw [hdeg' u, if_pos rfl]; omega), hZ3]
  have hP1_u : ends P1 u = 2 := by
    have h1 := hP1ends u
    have huI : u ∉ I := fun h => hu_not_Z (hIsub h)
    simp only [huI, ite_false, add_zero, ite_true] at h1
    omega
  have hP_u : ends P u = 3 := by
    have hpe : pathEnds [u, z] = [u, z] := rfl
    have h1 : ends P u = (pathEnds [u, z]).count u + ends P1 u := by
      simp only [P, ends, List.flatMap_cons, List.count_append]
    rw [h1, hpe, hP1_u]; simp [huz.symm]
  exact ⟨P, hP_pd, by simp only [P, List.length_cons]; omega, hP_u⟩

/-- **Type-II ESET Special Decomposition (Section B.3):**
    Adjoining an isolated vertex `z` joined to one even vertex `a` and one odd vertex `b` of a SET
    graph `K` yields a decomposition `P` with `2 * P.length = NonIsolatedCount K + 1` and `ends P z = 2`. -/
lemma eset_type2_special {K : SimpleGraph V} (hS : IsSET K) {z a b : V}
    (hz : z ∉ active K) (ha : a ∈ evenActive K) (hb : (nbr K b).card % 2 = 1) :
    ∃ P : List (List V),
      PathDecomposition (addEdges K {s(z, a), s(z, b)}) P ∧
      2 * P.length = NonIsolatedCount K + 1 ∧
      ends P z = 2 := by
  have hza : z ≠ a := fun h => hz (by subst h; exact mem_filter.mpr ⟨mem_univ _, (mem_evenActive_iff_bs.mp ha).1⟩)
  have hzb : z ≠ b := fun h => hz (by subst h; exact mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have hab : a ≠ b := fun h => by subst h; have := (mem_evenActive_iff_bs.mp ha).2; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha, hS.2.1]; omega : 0 < ((evenActive K).erase a).card)
  obtain ⟨hca, hcE⟩ := mem_erase.mp hc
  obtain ⟨P0, hP0, hP0len, hP0a, _, hP0odd⟩ := set_special_even hS ha hcE hca.symm
  have hP0b : ends P0 b = 1 := hP0odd b hb
  have hno_z : ∀ p ∈ P0, z ∉ p := by
    intro p hp hzp
    have hsp := hP0.1 p hp
    cases p with
    | nil => simp [SimplePath] at hsp
    | cons u t =>
      cases t with
      | nil => simp [SimplePath] at hsp
      | cons w r =>
        have hex_e : ∃ e ∈ steps (u :: w :: r), z ∈ e := by
          have hgen : ∀ (x y : V) (l : List V), z ∈ x :: y :: l → ∃ e ∈ steps (x :: y :: l), z ∈ e := by
            intro x y l; induction l generalizing x y with
            | nil =>
              intro h; simp only [steps_cons_cons, steps_singleton, List.mem_singleton, exists_eq_left]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl <;> simp
            | cons d s ih =>
              intro h; rcases List.mem_cons.mp h with rfl | htail
              · exact ⟨s(z, y), List.mem_cons_self, by simp⟩
              · obtain ⟨e, he, hze⟩ := ih y d htail
                exact ⟨e, List.mem_cons_of_mem _ he, hze⟩
          exact hgen u w r hzp
        obtain ⟨e, he, hze⟩ := hex_e
        rcases sym2_exists_eq e with ⟨x1, x2, rfl⟩
        have hadj : K.Adj x1 x2 := hsp.2.2 _ he
        rcases Sym2.mem_iff.mp hze with rfl | rfl
        · exact hz ((mem_active_iff K).mpr ⟨x2, hadj⟩)
        · exact hz ((mem_active_iff K).mpr ⟨x1, hadj.symm⟩)
  -- Pick `p1 ∈ P0` ending at `b`, orienting `p1` so `b` is last (`q1`).
  have hb_mem : b ∈ P0.flatMap pathEnds := by
    rw [← List.count_pos_iff]; change 0 < ends P0 b; omega
  obtain ⟨p1, hp1P0, hb_p1⟩ := List.mem_flatMap.mp hb_mem
  obtain ⟨L1, R1, hP0_eq1⟩ := List.append_of_mem hp1P0
  -- In `L1 ++ R1`, `a` still has `ends ≥ 1` because `p1` is `Nodup` and has `b ≠ a` as one end!
  have ha_in_rest : 0 < ends (L1 ++ R1) a := by
    have hsp1 := hP0.1 p1 hp1P0
    have hpe1_le : (pathEnds p1).count a ≤ 1 := by
      have hne1 : p1 ≠ [] := by intro h; rw [h] at hsp1; simp [SimplePath] at hsp1
      rw [pathEnds_eq_head_last hsp1.1 hne1]
      have hne_hl : p1.head hne1 ≠ p1.getLast hne1 := by
        cases p1 with
        | nil => exact (hne1 rfl).elim
        | cons u t =>
          cases t with
          | nil => simp [SimplePath] at hsp1
          | cons w r =>
            intro hEq
            have hmem := List.getLast_mem (List.cons_ne_nil w r)
            rw [List.head_cons, List.getLast_cons (List.cons_ne_nil w r)] at hEq
            exact (List.nodup_cons.mp hsp1.2.1).1 (hEq ▸ hmem)
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      by_cases h1 : p1.head hne1 = a <;> by_cases h2 : p1.getLast hne1 = a
      · exact (hne_hl (h1.trans h2.symm)).elim
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hsum1 : ends P0 a = ends (L1 ++ R1) a + (pathEnds p1).count a := by
      simp only [hP0_eq1, ends, List.flatMap_append, List.flatMap_cons, List.count_append]; omega
    omega
  have ha_mem : a ∈ (L1 ++ R1).flatMap pathEnds := by
    rw [← List.count_pos_iff]; exact ha_in_rest
  obtain ⟨p2, hp2_rest, ha_p2⟩ := List.mem_flatMap.mp ha_mem
  obtain ⟨M1, M2, hrest_eq⟩ := List.append_of_mem hp2_rest
  have hP0_perm : P0.Perm (p1 :: p2 :: (M1 ++ M2)) := by
    rw [hP0_eq1]
    have h1 : (L1 ++ p1 :: R1).Perm (p1 :: (L1 ++ R1)) := List.perm_middle
    have h2 : (L1 ++ R1).Perm (p2 :: (M1 ++ M2)) := by rw [hrest_eq]; exact List.perm_middle
    exact h1.trans (h2.cons p1)
  have hsp1 := hP0.1 p1 (hP0_perm.mem_iff.mpr List.mem_cons_self)
  have hsp2 := hP0.1 p2 (hP0_perm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
  -- Orient `p1` so `b` is last (`q1`) and `p2` so `a` is last (`q2`).
  have horient_last : ∀ {p : List V} {v : V}, 2 ≤ p.length → p.Nodup → v ∈ pathEnds p →
      ∃ q : List V, ∃ hne : q ≠ [], 2 ≤ q.length ∧ q.Nodup ∧ q.getLast hne = v ∧
        (∀ x, x ∈ q ↔ x ∈ p) ∧
        (↑(steps q) : Multiset (Sym2 V)) = ↑(steps p) := by
    intro p v hlen hnd hv
    have hne : p ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rw [pathEnds_eq_head_last hlen hne, List.mem_cons, List.mem_singleton] at hv
    rcases hv with rfl | rfl
    · have hne' : p.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
      exact ⟨p.reverse, hne', by simpa using hlen, List.nodup_reverse.mpr hnd,
        List.getLast_reverse hne', fun _ => List.mem_reverse, steps_reverse_multiset p⟩
    · exact ⟨p, hne, hlen, hnd, rfl, fun _ => Iff.rfl, rfl⟩
  obtain ⟨q1, hq1ne, hq1len, hq1nd, hq1last, hq1mem, hq1st⟩ := horient_last hsp1.1 hsp1.2.1 hb_p1
  obtain ⟨q2, hq2ne, hq2len, hq2nd, hq2last, hq2mem, hq2st⟩ := horient_last hsp2.1 hsp2.2.1 ha_p2
  have hz_not_q1 : z ∉ q1 := fun h => hno_z p1 hp1P0 ((hq1mem z).mp h)
  have hz_not_q2 : z ∉ q2 := fun h =>
    hno_z p2 (hP0_perm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)) ((hq2mem z).mp h)
  let q1' := q1 ++ [z]
  let q2' := q2 ++ [z]
  let P := q1' :: q2' :: (M1 ++ M2)
  have hbag_P : (↑(P.flatMap steps) : Multiset (Sym2 V)) =
      s(z, a) ::ₘ s(z, b) ::ₘ ↑(P0.flatMap steps) := by
    have hperm_st : (↑(P0.flatMap steps) : Multiset (Sym2 V)) =
        ↑(steps p1) + ↑(steps p2) + ↑((M1 ++ M2).flatMap steps) := by
      have hfm : ∀ {l1 l2 : List (List V)}, l1.Perm l2 →
          (l1.flatMap steps).Perm (l2.flatMap steps) := by
        intro l1 l2 hp
        induction hp with
        | nil => exact List.Perm.nil
        | cons _ _ ih => exact List.Perm.append_left _ ih
        | swap a b l =>
          simp only [List.flatMap_cons, ← List.append_assoc]
          exact List.perm_append_comm.append_right _
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      have := Multiset.coe_eq_coe.mpr (hfm hP0_perm)
      simp only [List.flatMap_cons, ← Multiset.coe_add] at this
      rw [this, add_assoc]
    rw [hperm_st]
    simp only [P, q1', q2', List.flatMap_cons, steps_snoc hq1ne z, steps_snoc hq2ne z,
      hq1last, hq2last, ← Multiset.coe_add, hq1st, hq2st, ← Multiset.cons_coe, Multiset.coe_nil,
      Sym2.eq_swap (a := b) (b := z), Sym2.eq_swap (a := a) (b := z),
      Multiset.add_cons, Multiset.cons_add, Multiset.add_zero]
    ac_rfl
  have hza_not_K : s(z, a) ∉ K.edgeSet := fun h => hz ((mem_active_iff K).mpr ⟨a, h⟩)
  have hzb_not_K : s(z, b) ∉ K.edgeSet := fun h => hz ((mem_active_iff K).mpr ⟨b, h⟩)
  have hza_ne_zb : s(z, a) ≠ s(z, b) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exact hab h1; exact hzb h1
  have hP_nd : (P.flatMap steps).Nodup := by
    apply Multiset.coe_nodup.mp
    rw [hbag_P, Multiset.nodup_cons, Multiset.nodup_cons]
    refine ⟨?_, ?_, Multiset.coe_nodup.mpr hP0.2.1⟩
    · simp only [Multiset.mem_cons, Multiset.mem_coe, hP0.2.2, not_or]
      exact ⟨hza_ne_zb, hza_not_K⟩
    · simp only [Multiset.mem_coe, hP0.2.2]; exact hzb_not_K
  have hP_acc : Accounts (addEdges K {s(z, a), s(z, b)}) (P.flatMap steps) := by
    refine ⟨hP_nd, fun e => ?_⟩
    rw [← Multiset.mem_coe, hbag_P]
    simp only [Multiset.mem_cons, Multiset.mem_coe, hP0.2.2]
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    simp only [mem_edgeSet, addEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h1 | h2 | hK)
      · have huv : u ≠ v := by
          rintro rfl; simp only [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, h⟩ | ⟨rfl, h⟩; exact hza h; exact hza.symm h
        exact Or.inr ⟨huv, Or.inl h1⟩
      · have huv : u ≠ v := by
          rintro rfl; simp only [Sym2.eq_iff] at h2
          rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩; exact hzb h; exact hzb.symm h
        exact Or.inr ⟨huv, Or.inr h2⟩
      · exact Or.inl hK
    · rintro (hK | ⟨_, h1 | h2⟩)
      · exact Or.inr (Or.inr hK)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
  have hP_pd : PathDecomposition (addEdges K {s(z, a), s(z, b)}) P := by
    refine ⟨fun p hp => ?_, hP_acc⟩
    have hok : 2 ≤ p.length ∧ p.Nodup := by
      simp only [P, List.mem_cons] at hp
      rcases hp with rfl | rfl | hpM
      · refine ⟨by simp [q1']; omega, ?_⟩
        rw [List.nodup_append]; exact ⟨hq1nd, List.nodup_singleton z, fun x hx y hy hEq =>
          hz_not_q1 ((List.mem_singleton.mp hy ▸ hEq) ▸ hx)⟩
      · refine ⟨by simp [q2']; omega, ?_⟩
        rw [List.nodup_append]; exact ⟨hq2nd, List.nodup_singleton z, fun x hx y hy hEq =>
          hz_not_q2 ((List.mem_singleton.mp hy ▸ hEq) ▸ hx)⟩
      · have hpP0 : p ∈ P0 := hP0_perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpM))
        exact ⟨(hP0.1 p hpP0).1, (hP0.1 p hpP0).2.1⟩
    exact ⟨hok.1, hok.2, fun e he => (hP_acc.2 e).mp (List.mem_flatMap.mpr ⟨p, hp, he⟩)⟩
  have hPlen : P.length = P0.length := by
    have := hP0_perm.length_eq; simpa [P] using this.symm
  have hPz : ends P z = 2 := by
    have hM_z0 : ends (M1 ++ M2) z = 0 := by
      simp only [ends, List.count_eq_zero, List.mem_flatMap, not_exists, not_and]
      intro p hp hzpe
      have hpP0 : p ∈ P0 := hP0_perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
      have hsp := hP0.1 p hpP0
      have hne : p ≠ [] := by intro h; rw [h] at hsp; simp [SimplePath] at hsp
      rw [pathEnds_eq_head_last hsp.1 hne, List.mem_cons, List.mem_singleton] at hzpe
      rcases hzpe with rfl | rfl
      · exact hno_z p hpP0 (List.head_mem hne)
      · exact hno_z p hpP0 (List.getLast_mem hne)
    have hpe1 : pathEnds q1' = [q1.head hq1ne, z] := by
      have hne' : q1' ≠ [] := by simp [q1']
      rw [pathEnds_eq_head_last (by simp [q1']; omega) hne',
        List.head_append_of_ne_nil hq1ne, List.getLast_append_singleton]
    have hpe2 : pathEnds q2' = [q2.head hq2ne, z] := by
      have hne' : q2' ≠ [] := by simp [q2']
      rw [pathEnds_eq_head_last (by simp [q2']; omega) hne',
        List.head_append_of_ne_nil hq2ne, List.getLast_append_singleton]
    have hq1h_ne : q1.head hq1ne ≠ z := fun h => hz_not_q1 (h ▸ List.head_mem hq1ne)
    have hq2h_ne : q2.head hq2ne ≠ z := fun h => hz_not_q2 (h ▸ List.head_mem hq2ne)
    have hcalc : ends P z = (pathEnds q1').count z + (pathEnds q2').count z + ends (M1 ++ M2) z := by
      simp only [P, ends, List.flatMap_cons, List.count_append]; omega
    rw [hcalc, hpe1, hpe2, hM_z0]
    simp [hq1h_ne, hq2h_ne]
  exact ⟨P, hP_pd, by omega, hPz⟩

/-- **Absorption Lemma (Section B.3):**
    If edge-disjoint graphs `K` and `L` have active sets meeting only at `u`, `u ∈ active L`,
    and `K` has a decomposition `PK` with `2 ≤ ends PK u`, then for any decomposition `PL` of `L`:
    1. `K ⊔ L` admits a decomposition of size `PK.length + PL.length - 1`.
    2. If `2 ≤ ends PL u`, `K ⊔ L` admits a decomposition of size `PK.length + PL.length - 2`. -/
lemma absorb_two_side {K L : SimpleGraph V} {u : V}
    (hinter : ∀ v : V, v ∈ active K → v ∈ active L → v = u)
    (huL : u ∈ active L)
    {PK PL : List (List V)} (hPK : PathDecomposition K PK) (hPL : PathDecomposition L PL)
    (hPKu : 2 ≤ ends PK u) :
    (∃ P : List (List V), PathDecomposition (K ⊔ L) P ∧ P.length + 1 = PK.length + PL.length) ∧
    (2 ≤ ends PL u →
      ∃ P : List (List V), PathDecomposition (K ⊔ L) P ∧ P.length + 2 = PK.length + PL.length) := by
  let A : Finset V := insert u (active K)
  let B : Finset V := Finset.univ \ ((active K).erase u)
  have hAB_i : A ∩ B = {u} := by
    ext v; simp only [A, B, mem_inter, mem_insert, mem_sdiff, mem_univ, mem_erase, true_and, mem_singleton]
    constructor
    · rintro ⟨rfl | hvK, hnot⟩; rfl; by_contra hvu; exact hnot ⟨hvu, hvK⟩
    · rintro rfl; exact ⟨Or.inl rfl, fun h => h.1 rfl⟩
  have hsplit : TwoSideSplit (K ⊔ L) K L A B u := by
    refine ⟨hAB_i, ?_, ?_, fun x y => Iff.rfl⟩
    · intro x y hK
      exact ⟨mem_insert_of_mem ((mem_active_iff K).mpr ⟨y, hK⟩),
        mem_insert_of_mem ((mem_active_iff K).mpr ⟨x, hK.symm⟩)⟩
    · intro x y hL
      have hxL : x ∈ active L := (mem_active_iff L).mpr ⟨y, hL⟩
      have hyL : y ∈ active L := (mem_active_iff L).mpr ⟨x, hL.symm⟩
      exact ⟨mem_sdiff.mpr ⟨mem_univ x, fun h => (mem_erase.mp h).1 (hinter x (mem_erase.mp h).2 hxL)⟩,
        mem_sdiff.mpr ⟨mem_univ y, fun h => (mem_erase.mp h).1 (hinter y (mem_erase.mp h).2 hyL)⟩⟩
  constructor
  · by_cases h0 : ends PL u = 0
    · have hu_pos : 0 < (nbr L u).card := (mem_filter.mp huL).2
      have hins : 0 < inside PL u := inside_pos_of_ends_zero hPL hu_pos h0
      obtain ⟨PL', hPL', hPL'len, hPL'ends⟩ := split_internal_at hPL hins
      have hPL'u : 2 ≤ ends PL' u := by have := hPL'ends u; simp at this; omega
      obtain ⟨P, hP, hPlen, _⟩ := two_side_join hsplit hPK hPL' hPKu hPL'u
      exact ⟨P, hP, by omega⟩
    · obtain ⟨P, hP, hPlen, _⟩ := two_side_join hsplit hPK hPL (k := 1) (by omega) (by omega)
      exact ⟨P, hP, hPlen⟩
  · intro hPLu
    obtain ⟨P, hP, hPlen, _⟩ := two_side_join hsplit hPK hPL hPKu hPLu
    exact ⟨P, hP, hPlen⟩

end SpecialAndAbsorption

/-! ## Section 3: Botler-Sambinelli Theorem B (Sections B.4 and B.5) -/

section TheoremB

variable {V : Type*} [Fintype V]

/-- Helper: given the connected dichotomy on strictly fewer edges, any subcubic graph with
    strictly fewer edges and no SET active component satisfies `FloorBound`. -/
private lemma floorBound_of_noSETComp_lt {m : ℕ}
    (ih : ∀ m' < m, ∀ H : SimpleGraph V, edgeCount H = m' →
      SubcubicEven H → ActiveConnected H → FloorBound H ∨ IsSET H) :
    ∀ k : ℕ, ∀ H : SimpleGraph V, edgeCount H = k → k < m →
      SubcubicEven H → NoSETComp H → FloorBound H := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro H hk hkm hsub hnoSET
    by_cases h0 : edgeCount H = 0
    · exact ⟨[], pathDecomposition_empty_of_edgeCount_zero h0, by simp⟩
    · by_cases hconn : ActiveConnected H
      · rcases ih k hkm H hk hsub hconn with hfl | hS
        · exact hfl
        · obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by
            have h := isSET_nonIsolatedCount_odd hS; unfold NonIsolatedCount at h; omega :
            0 < (active H).card)
          have hcomp_eq : compOf H v0 = active H := by
            ext w; simp only [mem_compOf_iff]
            constructor
            · intro hr
              obtain ⟨p⟩ := hr
              cases p with
              | nil => exact hv0
              | @cons a b _ hab _ =>
                have : ∀ {x y : V} (q : H.Walk x y), x ∈ active H → y ∈ active H := by
                  intro x y q; induction q with
                  | nil => exact id
                  | @cons c d _ hcd _ ihw => intro _; exact ihw ((mem_active_iff H).mpr ⟨c, hcd.symm⟩)
                exact this (Walk.cons hab ‹_›) hv0
            · intro hw; exact hconn v0 hv0 w hw
          have hHeq : restrictGraph H (compOf H v0) = H := by
            ext x y; simp only [restrictGraph, hcomp_eq]
            exact ⟨fun h => h.1, fun h => ⟨h, (mem_active_iff H).mpr ⟨y, h⟩, (mem_active_iff H).mpr ⟨x, h.symm⟩⟩⟩
          exact (hnoSET v0 hv0 (hHeq.symm ▸ hS)).elim
      · obtain ⟨H1, H2, hlt1, hlt2, _, hn_add, _, _, hcomb⟩ := split_nonconnected hconn
        -- Extract that `H1, H2` are unions of components of `H` (`nbr` preserved on `active`).
        have hcomp_preserve : ∀ (F : SimpleGraph V), F ≤ H →
            (∀ u ∈ active F, nbr F u = nbr H u) →
            SubcubicEven F ∧ NoSETComp F := by
          intro F hFle hFnbr
          have hsubF : SubcubicEven F := by
            intro x hx
            have hxA : x ∈ active F := mem_filter.mpr ⟨mem_univ x, (mem_evenActive_iff_bs.mp hx).1⟩
            have hxH : x ∈ evenActive H := by
              rw [mem_evenActive_iff_bs, ← hFnbr x hxA]; exact mem_evenActive_iff_bs.mp hx
            have hnbr_sub : evenNbr F x ⊆ evenNbr H x := by
              intro y hy
              obtain ⟨hxy, hyE⟩ := mem_evenNbr_iff_bs.mp hy
              have hyA : y ∈ active F := mem_filter.mpr ⟨mem_univ y, (mem_evenActive_iff_bs.mp hyE).1⟩
              rw [mem_evenActive_iff_bs, hFnbr y hyA] at hyE
              exact mem_evenNbr_iff_bs.mpr ⟨hFle hxy, mem_evenActive_iff_bs.mpr hyE⟩
            exact (card_le_card hnbr_sub).trans (hsub x hxH)
          have hnoF : NoSETComp F := by
            intro v hv hSF
            have hvH : v ∈ active H := by
              have hpos : 0 < (nbr F v).card := (mem_filter.mp hv).2
              rw [hFnbr v hv] at hpos; exact mem_filter.mpr ⟨mem_univ v, hpos⟩
            have hceq : compOf F v = compOf H v := by
              ext w; simp only [mem_compOf_iff]
              constructor
              · intro ⟨p⟩; exact ⟨p.mapLe hFle⟩
              · intro ⟨p⟩
                have hgen : ∀ {a b : V} (q : H.Walk a b), a ∈ active F → F.Reachable a b := by
                  intro a b q; induction q with
                  | nil => intro _; exact Reachable.refl _
                  | @cons x y _ hxy _ ihq =>
                    intro hxA
                    have hxyF : F.Adj x y := (mem_nbr F).mp (hFnbr x hxA ▸ (mem_nbr H).mpr hxy)
                    exact hxyF.reachable.trans (ihq ((mem_active_iff F).mpr ⟨x, hxyF.symm⟩))
                exact hgen p hv
            have hreq : restrictGraph F (compOf F v) = restrictGraph H (compOf H v) := by
              rw [hceq]; ext x y; simp only [restrictGraph]
              constructor
              · rintro ⟨h1, h2, h3⟩; exact ⟨hFle h1, h2, h3⟩
              · rintro ⟨h1, h2, h3⟩
                have hxF : x ∈ active F := by
                  have hxf : x ∈ compOf F v := hceq ▸ h2
                  rw [← active_restrictGraph_compOf hv] at hxf
                  exact (mem_active_iff F).mpr (by
                    obtain ⟨z, hz⟩ := (mem_active_iff _).mp hxf; exact ⟨z, hz.1⟩)
                exact ⟨(mem_nbr F).mp (hFnbr x hxF ▸ (mem_nbr H).mpr h1), h2, h3⟩
            exact hnoSET v hvH (hreq ▸ hSF)
          exact ⟨hsubF, hnoF⟩
        -- Re-split cleanly via `compOf H u0` so `H1, H2` explicitly satisfy `hFnbr`!
        simp only [ActiveConnected, not_forall] at hconn
        obtain ⟨u0, hu0, v0, hv0, hnotreach⟩ := hconn
        let C1 := compOf H u0
        let G1 := restrictGraph H C1
        let G2 := restrictGraph H (Finset.univ \ C1)
        have hG1_le : G1 ≤ H := fun _ _ h => h.1
        have hG2_le : G2 ≤ H := fun _ _ h => h.1
        have hG1_nbr : ∀ u ∈ active G1, nbr G1 u = nbr H u := fun u hu => by
          rw [active_restrictGraph_compOf hu0] at hu
          exact nbr_restrictGraph_compOf_mem hu
        have hG2_nbr : ∀ u ∈ active G2, nbr G2 u = nbr H u := fun u hu => by
          obtain ⟨w, hwu⟩ := (mem_active_iff G2).mp hu
          have hu_not : u ∉ C1 := (mem_sdiff.mp hwu.2.1).2
          ext z; simp only [mem_nbr, G2, restrictGraph, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h => h.1, fun h => ⟨h, hu_not, fun hzC1 => hu_not (compOf_closed hzC1 h.symm)⟩⟩
        have hG1_lt : edgeCount G1 < edgeCount H := by
          obtain ⟨v1, hv01⟩ := (mem_active_iff H).mp hv0
          exact edgeCount_lt_of_le_of_exists hG1_le hv01 fun h => hnotreach (mem_compOf_iff.mp h.2.1)
        have hG2_lt : edgeCount G2 < edgeCount H := by
          obtain ⟨u1, hu01⟩ := (mem_active_iff H).mp hu0
          exact edgeCount_lt_of_le_of_exists hG2_le hu01 fun h =>
            (mem_sdiff.mp h.2.1).2 (mem_compOf_iff.mpr (Reachable.refl u0))
        have h1prop := hcomp_preserve G1 hG1_le hG1_nbr
        have h2prop := hcomp_preserve G2 hG2_le hG2_nbr
        obtain ⟨P1, hP1, hP1len⟩ := ihk (edgeCount G1) (by omega) G1 rfl (by omega) h1prop.1 h1prop.2
        obtain ⟨P2, hP2, hP2len⟩ := ihk (edgeCount G2) (by omega) G2 rfl (by omega) h2prop.1 h2prop.2
        have hn_add' : NonIsolatedCount G1 + NonIsolatedCount G2 = NonIsolatedCount H := by
          unfold NonIsolatedCount
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext x; simp only [mem_union, active, mem_filter, mem_univ, true_and]
            by_cases hx : x ∈ C1
            · have h20 : nbr G2 x = ∅ := by
                ext y; simp only [mem_nbr, G2, restrictGraph, mem_sdiff, mem_univ, true_and,
                  notMem_empty, iff_false]; exact fun h => h.2.1 hx
              rw [nbr_restrictGraph_compOf_mem hx, h20]; simp
            · have h10 : nbr G1 x = ∅ := nbr_restrictGraph_compOf_notMem hx
              have h2eq : nbr G2 x = nbr H x := by
                ext y; simp only [mem_nbr, G2, restrictGraph, mem_sdiff, mem_univ, true_and]
                exact ⟨fun h => h.1, fun h => ⟨h, hx, fun hy => hx (compOf_closed hy h.symm)⟩⟩
              rw [h10, h2eq]; simp
          · rw [Finset.disjoint_left]; intro x h1 h2
            obtain ⟨y, hxy⟩ := (mem_active_iff G1).mp h1
            obtain ⟨z, hxz⟩ := (mem_active_iff G2).mp h2
            exact (mem_sdiff.mp hxz.2.1).2 hxy.2.1
        have hP_comb : PathDecomposition H (P1 ++ P2) := by
          have hdisj_e : ∀ e : Sym2 V, e ∈ G1.edgeSet → e ∉ G2.edgeSet := by
            intro e h1 h2; rcases sym2_exists_eq e with ⟨x, y, rfl⟩
            exact (mem_sdiff.mp h2.2.1).2 h1.2.1
          have hpart_e : ∀ e : Sym2 V, e ∈ H.edgeSet ↔ e ∈ G1.edgeSet ∨ e ∈ G2.edgeSet := by
            intro e; rcases sym2_exists_eq e with ⟨x, y, rfl⟩
            simp only [mem_edgeSet, G1, G2, restrictGraph, mem_sdiff, mem_univ, true_and]
            constructor
            · intro hxy
              by_cases hx : x ∈ C1
              · exact Or.inl ⟨hxy, hx, compOf_closed hx hxy⟩
              · exact Or.inr ⟨hxy, hx, fun hy => hx (compOf_closed hy hxy.symm)⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
          refine ⟨fun p hp => ?_, ?_, fun e => ?_⟩
          · rcases List.mem_append.mp hp with hp1 | hp2
            · have hsp := hP1.1 p hp1
              exact ⟨hsp.1, hsp.2.1, fun e he => by
                rcases sym2_exists_eq e with ⟨x, y, rfl⟩; exact (hsp.2.2 _ he).1⟩
            · have hsp := hP2.1 p hp2
              exact ⟨hsp.1, hsp.2.1, fun e he => by
                rcases sym2_exists_eq e with ⟨x, y, rfl⟩; exact (hsp.2.2 _ he).1⟩
          · rw [List.flatMap_append, List.nodup_append]
            exact ⟨hP1.2.1, hP2.2.1, fun e1 he1 e2 he2 hEq =>
              hdisj_e e1 ((hP1.2.2 e1).mp he1) (hEq ▸ (hP2.2.2 e2).mp he2)⟩
          · rw [List.flatMap_append, List.mem_append, hP1.2.2 e, hP2.2.2 e, hpart_e e]
        exact ⟨P1 ++ P2, hP_comb, by rw [List.length_append]; omega⟩

set_option maxHeartbeats 2000000 in
/-- **Botler-Sambinelli Theorem B (Connected Form, Sections B.4-B.5):**
    Every active-connected finite simple graph `G` with `Delta(G[E]) ≤ 3` either satisfies
    `FloorBound G` (`∃ P, PathDecomposition G P ∧ 2 * P.length ≤ NonIsolatedCount G`) or `IsSET G`. -/
theorem botler_sambinelli_connected (G : SimpleGraph V)
    (hsub : SubcubicEven G) (hconn : ActiveConnected G) :
    FloorBound G ∨ IsSET G := by
  have hmain : ∀ m : ℕ, ∀ G : SimpleGraph V, edgeCount G = m →
      SubcubicEven G → ActiveConnected G → FloorBound G ∨ IsSET G := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro G hm hsub hconn
      by_contra hcontra
      push Not at hcontra
      obtain ⟨hnoFloor, hnoSET⟩ := hcontra
      have hEdgePos : 0 < edgeCount G := by
        by_contra h0
        have h0' : edgeCount G = 0 := by omega
        exact hnoFloor ⟨[], pathDecomposition_empty_of_edgeCount_zero h0', by simp⟩
      have hih_noSET : ∀ H : SimpleGraph V, edgeCount H < edgeCount G →
          SubcubicEven H → NoSETComp H → FloorBound H :=
        fun H hlt hsubH hno => floorBound_of_noSETComp_lt ih (edgeCount H) H rfl (hm ▸ hlt) hsubH hno
      -- **Claim 1:** If `G = K ⊔ L` with `active K ∩ active L ⊆ {u}`, `u ∈ active L`, `K` has
      -- a special decomposition `2 * PK.length ≤ NonIsolatedCount K + 1` with `2 ≤ ends PK u`,
      -- and `L` has `edgeCount L < edgeCount G`, then `u` is odd in `G` and even in `L`!
      have hClaim1 : ∀ (K L : SimpleGraph V) (u : V),
          K ⊔ L = G →
          (∀ v : V, v ∈ active K → v ∈ active L → v = u) →
          u ∈ active K → u ∈ active L →
          (∃ PK, PathDecomposition K PK ∧ 2 * PK.length ≤ NonIsolatedCount K + 1 ∧ 2 ≤ ends PK u) →
          (nbr G u).card % 2 = 1 ∧ (nbr L u).card % 2 = 0 := by
        intro K L u hKL hinter huK huL ⟨PK, hPK, hPKlen, hPKu⟩
        have hK_le : K ≤ G := hKL ▸ le_sup_left
        have hL_le : L ≤ G := hKL ▸ le_sup_right
        have hL_lt : edgeCount L < edgeCount G := by
          obtain ⟨w, hwu⟩ := (mem_active_iff K).mp huK
          refine edgeCount_lt_of_le_of_exists hL_le (hK_le hwu) fun hLuw => ?_
          have hwL : w ∈ active L := (mem_active_iff L).mpr ⟨u, hLuw.symm⟩
          have hwK : w ∈ active K := (mem_active_iff K).mpr ⟨u, hwu.symm⟩
          exact hwu.ne (hinter w hwK hwL).symm
        have hL_nbr_ne : ∀ v : V, v ≠ u → v ∈ active L → nbr L v = nbr G v := by
          intro v hvu hvL
          ext w; simp only [mem_nbr, ← hKL, SimpleGraph.sup_adj]
          refine ⟨fun h => Or.inr h, ?_⟩
          rintro (hK | hL)
          · exact (hvu (hinter v ((mem_active_iff K).mpr ⟨w, hK⟩) hvL)).elim
          · exact hL
        have hL_conn : ActiveConnected L := by
          intro a ha b hb
          have hreach_u : ∀ x ∈ active L, L.Reachable x u := by
            intro x hx
            have hxG : x ∈ active G := (mem_active_iff G).mpr (by
              obtain ⟨y, hy⟩ := (mem_active_iff L).mp hx; exact ⟨y, hL_le hy⟩)
            have huG : u ∈ active G := (mem_active_iff G).mpr (by
              obtain ⟨y, hy⟩ := (mem_active_iff L).mp huL; exact ⟨y, hL_le hy⟩)
            obtain ⟨q⟩ := hconn x hxG u huG
            have hwalk_L : ∀ {a b : V} (p : G.Walk a b), a ∈ active L → b = u → L.Reachable a u := by
              intro a b p; induction p with
              | nil => intro _ h; subst h; exact Reachable.refl _
              | @cons c d _ hcd _ ihq =>
                intro hcL hbu
                by_cases hcu : c = u
                · subst hcu; exact Reachable.refl _
                · have hcdL : L.Adj c d := (mem_nbr L).mp (hL_nbr_ne c hcu hcL ▸ (mem_nbr G).mpr hcd)
                  exact hcdL.reachable.trans (ihq ((mem_active_iff L).mpr ⟨c, hcdL.symm⟩) hbu)
            exact hwalk_L q hx rfl
          exact (hreach_u a ha).trans (hreach_u b hb).symm
        have hn_KL : NonIsolatedCount K + NonIsolatedCount L = NonIsolatedCount G + 1 := by
          unfold NonIsolatedCount
          have hA_eq : active G = active K ∪ active L := by
            ext v; simp only [mem_active_iff, mem_union, ← hKL, SimpleGraph.sup_adj, exists_or]
          have hA_inter : active K ∩ active L = {u} := by
            ext v; simp only [mem_inter, mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => hinter v h1 h2, fun h => h ▸ ⟨huK, huL⟩⟩
          rw [hA_eq, ← Finset.card_union_add_card_inter, hA_inter, card_singleton]
        by_contra hnot
        have hL_sub : SubcubicEven L := by
          intro x hx
          have hxA : x ∈ active L := mem_filter.mpr ⟨mem_univ x, (mem_evenActive_iff_bs.mp hx).1⟩
          have hxG : x ∈ evenActive G := by
            by_cases hxu : x = u
            · subst hxu
              have hx_evL := (mem_evenActive_iff_bs.mp hx).2
              have hx_evG : (nbr G x).card % 2 = 0 := by
                by_contra hodd; exact hnot ⟨by omega, hx_evL⟩
              have hx_posG : 0 < (nbr G x).card := by
                have hle : (nbr L x).card ≤ (nbr G x).card :=
                  card_le_card fun w hw => (mem_nbr G).mpr (hL_le ((mem_nbr L).mp hw))
                have := (mem_evenActive_iff_bs.mp hx).1; omega
              exact mem_evenActive_iff_bs.mpr ⟨hx_posG, hx_evG⟩
            · rw [mem_evenActive_iff_bs, ← hL_nbr_ne x hxu hxA]
              exact mem_evenActive_iff_bs.mp hx
          have hnbr_sub : evenNbr L x ⊆ evenNbr G x := by
            intro y hy
            obtain ⟨hxy, hyE⟩ := mem_evenNbr_iff_bs.mp hy
            have hyA : y ∈ active L := mem_filter.mpr ⟨mem_univ y, (mem_evenActive_iff_bs.mp hyE).1⟩
            have hyG : y ∈ evenActive G := by
              by_cases hyu : y = u
              · subst hyu
                have hy_evL := (mem_evenActive_iff_bs.mp hyE).2
                have hy_evG : (nbr G y).card % 2 = 0 := by
                  by_contra hodd; exact hnot ⟨by omega, hy_evL⟩
                have hy_posG : 0 < (nbr G y).card := by
                  have hle : (nbr L y).card ≤ (nbr G y).card :=
                    card_le_card fun w hw => (mem_nbr G).mpr (hL_le ((mem_nbr L).mp hw))
                  have := (mem_evenActive_iff_bs.mp hyE).1; omega
                exact mem_evenActive_iff_bs.mpr ⟨hy_posG, hy_evG⟩
              · rw [mem_evenActive_iff_bs, ← hL_nbr_ne y hyu hyA]
                exact mem_evenActive_iff_bs.mp hyE
            exact mem_evenNbr_iff_bs.mpr ⟨hL_le hxy, hyG⟩
          exact (card_le_card hnbr_sub).trans (hsub x hxG)
        rcases ih (edgeCount L) (hm ▸ hL_lt) L rfl hL_sub hL_conn with ⟨PL, hPL, hPLlen⟩ | hL_SET
        · obtain ⟨P, hP, hPlen⟩ := (absorb_two_side hinter huL hPK hPL hPKu).1
          rw [hKL] at hP
          exact hnoFloor ⟨P, hP, by omega⟩
        · have hPL_spec : ∃ PL, PathDecomposition L PL ∧
              2 * PL.length = NonIsolatedCount L + 1 ∧ 2 ≤ ends PL u := by
            by_cases hu_evL : u ∈ evenActive L
            · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
                rw [card_erase_of_mem hu_evL, hL_SET.2.1]; omega : 0 < ((evenActive L).erase u).card)
              obtain ⟨hwu, hwE⟩ := mem_erase.mp hw
              obtain ⟨PL, hPL, hPLlen, hPLu, _, _⟩ := set_special_even hL_SET hu_evL hwE hwu.symm
              exact ⟨PL, hPL, hPLlen, by omega⟩
            · have hu_oddL : (nbr L u).card % 2 = 1 := by
                have hpos : 0 < (nbr L u).card := (mem_filter.mp huL).2
                by_contra h; exact hu_evL (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
              obtain ⟨PL, hPL, hPLlen, hPLu⟩ := set_special_odd hL_SET hu_oddL
              exact ⟨PL, hPL, hPLlen, by omega⟩
          obtain ⟨PL, hPL, hPLlen, hPLu⟩ := hPL_spec
          obtain ⟨P, hP, hPlen⟩ := (absorb_two_side hinter huL hPK hPL hPKu).2 hPLu
          rw [hKL] at hP
          exact hnoFloor ⟨P, hP, by omega⟩
      -- Helper: any SET component `C` of `H ≤ G` with a single boundary vertex `y` (every `G`-edge
      -- leaving `C` is incident to `y`) violates Claim 1 unless `y` is odd in `G` and even in `L`!
      have hSET_single_attach : ∀ (H : SimpleGraph V) (_ : H ≤ G) (v0 : V) (hv0 : v0 ∈ active H),
          IsSET (restrictGraph H (compOf H v0)) →
          ∀ y ∈ compOf H v0,
            (∀ a ∈ compOf H v0, ∀ b : V, G.Adj a b → ¬ H.Adj a b → a = y) →
            (∀ a ∈ compOf H v0, ∀ b ∉ compOf H v0, G.Adj a b → a = y) →
            (∃ b : V, G.Adj y b ∧ ¬ (restrictGraph H (compOf H v0)).Adj y b) →
            (nbr G y).card % 2 = 1 ∧
              (nbr (deleteEdges G (restrictGraph H (compOf H v0)).edgeSet) y).card % 2 = 0 := by
        intro H hHle v0 hv0 hSC y hyC hdel_y hcut_y ⟨b0, hyb0, hyb0_not⟩
        let K := restrictGraph H (compOf H v0)
        let L := deleteEdges G K.edgeSet
        have hKL : K ⊔ L = G := by
          ext a b; simp only [SimpleGraph.sup_adj, L, deleteEdges, mem_edgeSet]
          constructor
          · rintro (hK | ⟨hG, _⟩); exact hHle hK.1; exact hG
          · intro hG; by_cases hK : K.Adj a b; exact Or.inl hK; exact Or.inr ⟨hG, hK⟩
        have hactK : active K = compOf H v0 := active_restrictGraph_compOf hv0
        have hinter : ∀ w : V, w ∈ active K → w ∈ active L → w = y := by
          intro w hwK hwL
          rw [hactK] at hwK
          obtain ⟨z, hwz⟩ := (mem_active_iff L).mp hwL
          by_cases hzC : z ∈ compOf H v0
          · have hnotH : ¬ H.Adj w z := fun hH => hwz.2 ⟨hH, hwK, hzC⟩
            exact hdel_y w hwK z hwz.1 hnotH
          · exact hcut_y w hwK z hzC hwz.1
        have hyK : y ∈ active K := hactK ▸ hyC
        have hyL : y ∈ active L := (mem_active_iff L).mpr ⟨b0, hyb0, hyb0_not⟩
        have hPK_ex : ∃ PK, PathDecomposition K PK ∧
            2 * PK.length ≤ NonIsolatedCount K + 1 ∧ 2 ≤ ends PK y := by
          by_cases hyE : y ∈ evenActive K
          · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
              rw [card_erase_of_mem hyE, hSC.2.1]; omega : 0 < ((evenActive K).erase y).card)
            obtain ⟨hwy, hwE⟩ := mem_erase.mp hw
            obtain ⟨PK, hPK, hPKlen, hPKy, _, _⟩ := set_special_even hSC hyE hwE hwy.symm
            exact ⟨PK, hPK, le_of_eq hPKlen, by omega⟩
          · have hy_odd : (nbr K y).card % 2 = 1 := by
              have hpos : 0 < (nbr K y).card := (mem_filter.mp hyK).2
              by_contra h; exact hyE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
            obtain ⟨PK, hPK, hPKlen, hPKy⟩ := set_special_odd hSC hy_odd
            exact ⟨PK, hPK, le_of_eq hPKlen, by omega⟩
        exact hClaim1 K L y hKL hinter hyK hyL hPK_ex
      -- **Claim 2:** No vertex `u` has `(evenNbr G u).card = 1`.
      have hClaim2 : ∀ u : V, (evenNbr G u).card ≠ 1 := by
        intro u h1
        obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp h1
        have hv_mem : v ∈ evenNbr G u := hv_eq ▸ mem_singleton_self v
        obtain ⟨huv, hvE⟩ := mem_evenNbr_iff_bs.mp hv_mem
        let H := deleteEdges G {s(u, v)}
        have hdegH : ∀ w : V, (nbr H w).card =
            if w = u ∨ w = v then (nbr G w).card - 1 else (nbr G w).card := by
          intro w
          by_cases hwu : w = u
          · subst hwu
            have heq : nbr H w = (nbr G w).erase v := by
              ext z; simp only [mem_nbr, mem_erase, H, deleteEdges, Set.mem_singleton_iff, Sym2.eq_iff]
              exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 (Or.inl ⟨True.intro, h⟩), h1⟩,
                fun ⟨h1, h2⟩ => ⟨h2, fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩; exact h1 h; exact huv.ne h⟩⟩
            rw [heq, card_erase_of_mem ((mem_nbr G).mpr huv), if_pos (Or.inl rfl)]
          · by_cases hwv : w = v
            · subst hwv
              have heq : nbr H w = (nbr G w).erase u := by
                ext z; simp only [mem_nbr, mem_erase, H, deleteEdges, Set.mem_singleton_iff, Sym2.eq_iff]
                exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 (Or.inr ⟨True.intro, h⟩), h1⟩,
                  fun ⟨h1, h2⟩ => ⟨h2, fun h => by rcases h with ⟨h, _⟩ | ⟨_, h⟩; exact huv.ne h.symm; exact h1 h⟩⟩
              rw [heq, card_erase_of_mem ((mem_nbr G).mpr huv.symm), if_pos (Or.inr rfl)]
            · have heq : nbr H w = nbr G w := by
                ext z; simp only [mem_nbr, H, deleteEdges, Set.mem_singleton_iff, Sym2.eq_iff]
                exact ⟨fun h => h.1, fun h1 => ⟨h1, fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩; exact hwu h; exact hwv h⟩⟩
              rw [heq, if_neg (by push Not; exact ⟨hwu, hwv⟩)]
        have hH_lt : edgeCount H < edgeCount G :=
          edgeCount_lt_of_le_of_exists (deleteEdges_le G _) huv (fun h => h.2 rfl)
        have hu_no_evenH : evenNbr H u = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨huw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
          have hwu : w ≠ u := huw.ne.symm
          have hwv : w ≠ v := fun h => by subst h; exact huw.2 rfl
          have hwE_G : w ∈ evenActive G := by
            have := mem_evenActive_iff_bs.mp hwE
            rw [hdegH w, if_neg (by push Not; exact ⟨hwu, hwv⟩)] at this
            exact mem_evenActive_iff_bs.mpr this
          have hw_in : w ∈ evenNbr G u := mem_evenNbr_iff_bs.mpr ⟨huw.1, hwE_G⟩
          rw [hv_eq, mem_singleton] at hw_in; exact hwv hw_in
        have hH_sub : SubcubicEven H := by
          intro x hx
          by_cases hxu : x = u
          · subst hxu; rw [hu_no_evenH]; simp
          · have hxv : x ≠ v := by
              intro h; subst h; have := mem_evenActive_iff_bs.mp hx
              rw [hdegH x, if_pos (Or.inr rfl)] at this
              have := (mem_evenActive_iff_bs.mp hvE).2; omega
            have hxG : x ∈ evenActive G := by
              have := mem_evenActive_iff_bs.mp hx
              rw [hdegH x, if_neg (by push Not; exact ⟨hxu, hxv⟩)] at this
              exact mem_evenActive_iff_bs.mpr this
            have hnbr_sub : evenNbr H x ⊆ evenNbr G x := by
              intro y hy
              obtain ⟨hxy, hyE⟩ := mem_evenNbr_iff_bs.mp hy
              have hyu : y ≠ u := fun h => by
                subst h; exact notMem_empty x (hu_no_evenH ▸ mem_evenNbr_iff_bs.mpr ⟨hxy.symm, hx⟩)
              have hyv : y ≠ v := fun h => by
                subst h; have := mem_evenActive_iff_bs.mp hyE
                rw [hdegH y, if_pos (Or.inr rfl)] at this
                have := (mem_evenActive_iff_bs.mp hvE).2; omega
              have hyG : y ∈ evenActive G := by
                have := mem_evenActive_iff_bs.mp hyE
                rw [hdegH y, if_neg (by push Not; exact ⟨hyu, hyv⟩)] at this
                exact mem_evenActive_iff_bs.mpr this
              exact mem_evenNbr_iff_bs.mpr ⟨hxy.1, hyG⟩
            exact (card_le_card hnbr_sub).trans (hsub x hxG)
        have hH_noSET : NoSETComp H := by
          intro w0 hw0 hSC
          let C := compOf H w0
          change IsSET (restrictGraph H C) at hSC
          have hu_not_C : u ∉ C := fun huC => by
            have huA : u ∈ active (restrictGraph H C) := active_restrictGraph_compOf hw0 ▸ huC
            have h2 := isSET_two_evenNbr_of_active hSC huA
            have hsub0 : evenNbr (restrictGraph H C) u ⊆ evenNbr H u := by
              intro z hz
              obtain ⟨huz, hzE⟩ := mem_evenNbr_iff_bs.mp hz
              rw [mem_evenActive_iff_bs, nbr_restrictGraph_compOf_mem huz.2.2] at hzE
              exact mem_evenNbr_iff_bs.mpr ⟨huz.1, mem_evenActive_iff_bs.mpr hzE⟩
            have hle0 := card_le_card hsub0
            rw [hu_no_evenH, card_empty] at hle0
            omega
          -- Since `G` is active-connected and `C` is a component of `H = G - uv` missing `u`, `v ∈ C`!
          have hvC : v ∈ C := by
            by_contra hv_not_C
            have hw0G : w0 ∈ active G := (mem_active_iff G).mpr (by
              obtain ⟨z, hz⟩ := (mem_active_iff H).mp hw0; exact ⟨z, hz.1⟩)
            have huG : u ∈ active G := (mem_active_iff G).mpr ⟨v, huv⟩
            obtain ⟨q⟩ := hconn w0 hw0G u huG
            have hstay : ∀ {a b : V} (p : G.Walk a b), a ∈ C → b ∈ C := by
              intro a b p; induction p with
              | nil => exact id
              | @cons x y _ hxy _ ihq =>
                intro hxC
                have hxyH : H.Adj x y := by
                  refine ⟨hxy, fun hEq => ?_⟩
                  rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
                  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hu_not_C hxC
                  · exact hv_not_C hxC
                exact ihq (compOf_closed hxC hxyH)
            exact hu_not_C (hstay q (mem_compOf_iff.mpr (Reachable.refl w0)))
          have hC1 := hSET_single_attach H (deleteEdges_le G _) w0 hw0 hSC v hvC
            (fun a ha b hab hnotH => by
              have hEq : s(a, b) = s(u, v) := by by_contra h; exact hnotH ⟨hab, h⟩
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hu_not_C ha).elim
              · rfl)
            (fun a ha b hb hab => by
              have hnotH : ¬ H.Adj a b := fun hH => hb (compOf_closed ha hH)
              have hEq : s(a, b) = s(u, v) := by by_contra h; exact hnotH ⟨hab, h⟩
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hu_not_C ha).elim
              · rfl)
            ⟨u, huv.symm, fun h => hu_not_C h.2.2⟩
          have := (mem_evenActive_iff_bs.mp hvE).2; omega
        obtain ⟨P0, hP0, hP0len⟩ := hih_noSET H hH_lt hH_sub hH_noSET
        have hmiss0 : (Miss H P0 u).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
          have huw : H.Adj u w := (mem_nbr H).mp hnbr
          have hw_odd : (nbr H w).card % 2 = 1 := by
            by_contra hev
            have hw_pos : 0 < (nbr H w).card := Finset.card_pos.mpr ⟨u, (mem_nbr H).mpr huw.symm⟩
            exact notMem_empty w (hu_no_evenH ▸ mem_evenNbr_iff_bs.mpr ⟨huw, mem_evenActive_iff_bs.mpr ⟨hw_pos, by omega⟩⟩)
          have := deg_odd_imp_ends_pos hP0 hw_odd; omega
        have hv_oddH : (nbr H v).card % 2 = 1 := by
          rw [hdegH v, if_pos (Or.inr rfl)]
          have := mem_evenActive_iff_bs.mp hvE; omega
        obtain ⟨P, hP, hPlen, _⟩ := add_edge_towards hP0 huv.ne (fun h => h.2 rfl)
          (by rw [hmiss0]; exact deg_odd_imp_ends_pos hP0 hv_oddH)
        have hG_eq : addEdges H {s(u, v)} = G := by
          ext a b; simp only [addEdges, H, deleteEdges, Set.mem_singleton_iff]
          constructor
          · rintro (⟨hG, _⟩ | ⟨_, hEq⟩)
            · exact hG
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
          · intro hG
            by_cases hEq : s(a, b) = s(u, v)
            · exact Or.inr ⟨hG.ne, hEq⟩
            · exact Or.inl ⟨hG, hEq⟩
        rw [hG_eq] at hP
        have hact_le : NonIsolatedCount H ≤ NonIsolatedCount G := by
          refine card_le_card fun w hw => ?_
          obtain ⟨z, hz⟩ := (mem_active_iff H).mp hw
          exact (mem_active_iff G).mpr ⟨z, hz.1⟩
        exact hnoFloor ⟨P, hP, by omega⟩
      -- **Claim 3 (Fan Deletions):**
      -- Delete a nonempty edge set `F ⊆ G.edgeSet` consisting of:
      --   * a matching of edges between vertices of `evenActive G` (each incident vertex loses 1 edge),
      --   * optionally a disjoint star centered at `u` with `≥ 2` leaves `Z` (`u ∉ Z`), where `evenNbr H u = ∅`,
      --     all `z ∈ Z` are in `evenActive G` except at most one `v_exc ∈ Z` when `u` is odd in `G` and
      --     every component of `J` is a triangle (`∀ a ∈ evenActive G, (evenNbr G a).card = 2 ∧ ...`).
      -- If `SubcubicEven (deleteEdges G F)`, then `FloorBound (deleteEdges G F)`!
      have hClaim3 : ∀ (F : Finset (Sym2 V)),
          F.Nonempty → (∀ e ∈ F, e ∈ G.edgeSet) →
          let H := deleteEdges G (F : Set (Sym2 V))
          SubcubicEven H →
          ∀ (center : Option V),
            (∀ u, center = some u → evenNbr H u = ∅ ∧
              (∀ w, G.Adj u w → s(u, w) ∈ F → w ∈ evenActive G ∨
                ((nbr G u).card % 2 = 1 ∧
                  (∀ a ∈ evenActive G, (evenNbr G a).card = 2 ∧
                    ∀ b ∈ evenNbr G a, ∀ c ∈ evenNbr G a, b ≠ c → G.Adj b c) ∧
                  ∀ w', G.Adj u w' → s(u, w') ∈ F → w' ∉ evenActive G → w' = w))) →
            (∀ w, (∀ u, center = some u → w ≠ u) →
              (F.filter fun e => w ∈ e).card ≤ 1 ∧
              ((F.filter fun e => w ∈ e).card = 1 →
                w ∈ evenActive G ∨ ∃ u, center = some u ∧ s(u, w) ∈ F)) →
            FloorBound H := by
        intro F hFne hFsub H hHsub center hcent hnoncent
        have hH_lt : edgeCount H < edgeCount G := by
          obtain ⟨e0, he0⟩ := hFne
          rcases sym2_exists_eq e0 with ⟨a, b, rfl⟩
          exact edgeCount_lt_of_le_of_exists (deleteEdges_le G _) (hFsub _ he0) (fun h => h.2 he0)
        apply hih_noSET H hH_lt hHsub
        intro w0 hw0 hSC
        let C := compOf H w0
        let K := restrictGraph H C
        change IsSET K at hSC
        have hactK : active K = C := active_restrictGraph_compOf hw0
        -- No center lies in `C` (since `evenNbr H u = ∅`, while every active vertex of `K` has ≥ 2 even neighbors).
        have hcent_not_C : ∀ u, center = some u → u ∉ C := by
          intro u hcu huC
          have huA : u ∈ active K := hactK ▸ huC
          have h2 := isSET_two_evenNbr_of_active hSC huA
          have hsub0 : evenNbr K u ⊆ evenNbr H u := by
            intro z hz
            obtain ⟨huz, hzE⟩ := mem_evenNbr_iff_bs.mp hz
            rw [mem_evenActive_iff_bs, nbr_restrictGraph_compOf_mem huz.2.2] at hzE
            exact mem_evenNbr_iff_bs.mpr ⟨huz.1, mem_evenActive_iff_bs.mpr hzE⟩
          have hle0 := card_le_card hsub0
          rw [(hcent u hcu).1, card_empty] at hle0
          omega
        -- Every `w ∈ C` loses at most 1 edge in `F`!
        have hC_deg_loss : ∀ w ∈ C,
            (nbr G w).card = (nbr H w).card + (F.filter fun e => w ∈ e).card ∧
            (F.filter fun e => w ∈ e).card ≤ 1 := by
          intro w hwC
          have hnc := hnoncent w (fun u hcu hwu => hcent_not_C u hcu (hwu ▸ hwC))
          refine ⟨?_, hnc.1⟩
          have hpart : nbr G w = nbr H w ∪ (nbr G w).filter (fun z => s(w, z) ∈ F) := by
            ext z; simp only [mem_union, mem_filter, mem_nbr, H, deleteEdges, Finset.mem_coe]
            by_cases hz : s(w, z) ∈ F
            · simp [hz]
            · simp [hz]
          have hdisj : Disjoint (nbr H w) ((nbr G w).filter fun z => s(w, z) ∈ F) := by
            rw [Finset.disjoint_left]; intro z h1 h2
            exact ((mem_nbr H).mp h1).2 (mem_filter.mp h2).2
          have hbij : ((nbr G w).filter fun z => s(w, z) ∈ F).card = (F.filter fun e => w ∈ e).card := by
            refine Finset.card_bij (fun z _ => s(w, z)) ?_ ?_ ?_
            · intro z hz; exact mem_filter.mpr ⟨(mem_filter.mp hz).2, by simp⟩
            · intro z1 hz1 z2 hz2 hEq
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
              · rfl
              · exact (((mem_nbr G).mp (mem_filter.mp hz2).1).ne h1).elim
            · intro e he
              obtain ⟨heF, hwe⟩ := mem_filter.mp he
              rcases sym2_exists_eq e with ⟨a, b, rfl⟩
              have hab : G.Adj a b := hFsub _ heF
              rcases Sym2.mem_iff.mp hwe with rfl | rfl
              · exact ⟨b, mem_filter.mpr ⟨(mem_nbr G).mpr hab, heF⟩, rfl⟩
              · exact ⟨a, mem_filter.mpr ⟨(mem_nbr G).mpr hab.symm, by rw [Sym2.eq_swap]; exact heF⟩, Sym2.eq_swap⟩
          rw [hpart, Finset.card_union_of_disjoint hdisj, hbij]
        -- Touch set `Touch := C.filter (fun w => (F.filter (w ∈ ·)).card = 1)`.
        let Touch := C.filter fun w => (F.filter fun e => w ∈ e).card = 1
        have hTouch_ne : Touch.Nonempty := by
          by_contra hEmp
          rw [Finset.not_nonempty_iff_eq_empty] at hEmp
          -- No vertex of `C` is incident to `F`, so `C` is closed under `G.Adj`, forcing `C = active G`!
          have hC_closed_G : ∀ a ∈ C, ∀ b : V, G.Adj a b → b ∈ C := by
            intro a ha b hab
            have ha0 : (F.filter fun e => a ∈ e).card = 0 := by
              have hle := (hC_deg_loss a ha).2
              by_contra hne0
              have h1 : (F.filter fun e => a ∈ e).card = 1 := by omega
              exact notMem_empty a (hEmp ▸ mem_filter.mpr ⟨ha, h1⟩)
            have hab_notF : s(a, b) ∉ F := fun hm => by
              have hpos : 0 < (F.filter fun e => a ∈ e).card :=
                Finset.card_pos.mpr ⟨s(a, b), mem_filter.mpr ⟨hm, Sym2.mem_mk_left a b⟩⟩; omega
            exact compOf_closed ha ⟨hab, hab_notF⟩
          obtain ⟨e0, he0⟩ := hFne
          rcases sym2_exists_eq e0 with ⟨a0, b0, rfl⟩
          have ha0G : a0 ∈ active G := (mem_active_iff G).mpr ⟨b0, hFsub _ he0⟩
          have hw0G : w0 ∈ active G := (mem_active_iff G).mpr (by
            obtain ⟨z, hz⟩ := (mem_active_iff H).mp hw0; exact ⟨z, hz.1⟩)
          obtain ⟨q⟩ := hconn w0 hw0G a0 ha0G
          have ha0C : a0 ∈ C := by
            have hgen : ∀ {x y : V} (p : G.Walk x y), x ∈ C → y ∈ C := by
              intro x y p; induction p with
              | nil => exact id
              | @cons x1 y1 _ hxy _ ihq => intro hx; exact ihq (hC_closed_G x1 hx y1 hxy)
            exact hgen q (mem_compOf_iff.mpr (Reachable.refl w0))
          have h1 : (F.filter fun e => a0 ∈ e).card = 1 := by
            have hle := (hC_deg_loss a0 ha0C).2
            have hpos : 0 < (F.filter fun e => a0 ∈ e).card :=
              Finset.card_pos.mpr ⟨s(a0, b0), mem_filter.mpr ⟨he0, Sym2.mem_mk_left a0 b0⟩⟩
            omega
          exact notMem_empty a0 (hEmp ▸ mem_filter.mpr ⟨ha0C, h1⟩)
        -- Split on whether all 3 vertices of `T = evenActive K` are in `evenActive G`!
        by_cases hT_all_G : evenActive K ⊆ evenActive G
        · -- Every `w ∈ Touch` is odd in `K` and even in `G`!
          have hTouch_odd_K : ∀ w ∈ Touch, (nbr K w).card % 2 = 1 ∧ w ∈ evenActive G := by
            intro w hw
            obtain ⟨hwC, hw1⟩ := mem_filter.mp hw
            have hnc := hnoncent w (fun u hcu hwu => hcent_not_C u hcu (hwu ▸ hwC))
            have hloss := (hC_deg_loss w hwC).1
            rw [hw1] at hloss
            have hw_nbrK : (nbr K w).card = (nbr H w).card := by
              rw [nbr_restrictGraph_compOf_mem hwC]
            by_cases hw_evK : w ∈ evenActive K
            · have hw_evG : w ∈ evenActive G := hT_all_G hw_evK
              have h1 := (mem_evenActive_iff_bs.mp hw_evK).2
              have h2 := (mem_evenActive_iff_bs.mp hw_evG).2
              omega
            · have hw_posK : 0 < (nbr K w).card := by
                have : w ∈ active K := hactK ▸ hwC; exact (mem_filter.mp this).2
              have hw_oddK : (nbr K w).card % 2 = 1 := by
                by_contra h; exact hw_evK (mem_evenActive_iff_bs.mpr ⟨hw_posK, by omega⟩)
              exact ⟨hw_oddK, mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩⟩
          -- `Touch.card = 1`: two distinct `w1, w2 ∈ Touch` would share a triangle neighbor `t ∈ evenActive K`,
          -- giving `t` at least 4 neighbors in `evenActive G` (`t`'s 2 triangle neighbors + `w1, w2`)!
          have hTouch_card1 : Touch.card = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ Touch.card := by have := Finset.card_pos.mpr hTouch_ne; omega
            obtain ⟨w1, hw1⟩ := hTouch_ne
            obtain ⟨w2, hw2⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hw1]; omega : 0 < (Touch.erase w1).card)
            obtain ⟨hw21, hw2T⟩ := mem_erase.mp hw2
            have h1 := hTouch_odd_K w1 hw1
            have h2 := hTouch_odd_K w2 hw2T
            have hsub1 : evenNbr K w1 ⊆ evenActive K := fun t ht => (mem_evenNbr_iff_bs.mp ht).2
            have hsub2 : evenNbr K w2 ⊆ evenActive K := fun t ht => (mem_evenNbr_iff_bs.mp ht).2
            have hge1 : 2 ≤ (evenNbr K w1).card := hSC.2.2.2 w1 h1.1
            have hge2' : 2 ≤ (evenNbr K w2).card := hSC.2.2.2 w2 h2.1
            have hinter_pos : 0 < (evenNbr K w1 ∩ evenNbr K w2).card := by
              have hu := Finset.card_union_add_card_inter (evenNbr K w1) (evenNbr K w2)
              have hle : (evenNbr K w1 ∪ evenNbr K w2).card ≤ (evenActive K).card :=
                card_le_card (Finset.union_subset hsub1 hsub2)
              rw [hSC.2.1] at hle; omega
            obtain ⟨t, ht⟩ := Finset.card_pos.mp hinter_pos
            obtain ⟨ht1, ht2⟩ := mem_inter.mp ht
            have htE_K : t ∈ evenActive K := hsub1 ht1
            have htE_G : t ∈ evenActive G := hT_all_G htE_K
            have hw1_notE : w1 ∉ evenActive K := fun hm => by
              have := (mem_evenActive_iff_bs.mp hm).2; omega
            have hw2_notE : w2 ∉ evenActive K := fun hm => by
              have := (mem_evenActive_iff_bs.mp hm).2; omega
            have h4_sub : insert w1 (insert w2 ((evenActive K).erase t)) ⊆ evenNbr G t := by
              intro z hz
              simp only [mem_insert, mem_erase] at hz
              rcases hz with rfl | rfl | ⟨hzt, hzE⟩
              · exact mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp ht1).1.1.1.symm, h1.2⟩
              · exact mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp ht2).1.1.1.symm, h2.2⟩
              · exact mem_evenNbr_iff_bs.mpr ⟨(hSC.2.2.1 t htE_K z hzE hzt.symm).1.1, hT_all_G hzE⟩
            have h4_card : (insert w1 (insert w2 ((evenActive K).erase t))).card = 4 := by
              rw [card_insert_of_notMem (by simp [hw21.symm, hw1_notE]),
                card_insert_of_notMem (by simp [hw2_notE]), card_erase_of_mem htE_K, hSC.2.1]
            have := (card_le_card h4_sub).trans (hsub t htE_G)
            omega
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hTouch_card1
          have hyT : y ∈ Touch := hy_eq ▸ mem_singleton_self y
          have hyC : y ∈ C := (mem_filter.mp hyT).1
          have hy_evG : y ∈ evenActive G := (hTouch_odd_K y hyT).2
          have hy_f1 : (F.filter fun e => y ∈ e).card = 1 := (mem_filter.mp hyT).2
          obtain ⟨ey, hey⟩ := Finset.card_pos.mp (by omega : 0 < (F.filter fun e => y ∈ e).card)
          obtain ⟨heyF, hy_in_ey⟩ := mem_filter.mp hey
          rcases sym2_exists_eq ey with ⟨a1, b1, rfl⟩
          have hab1 : G.Adj a1 b1 := hFsub _ heyF
          have hex_out : ∃ b : V, G.Adj y b ∧ ¬ K.Adj y b := by
            rcases Sym2.mem_iff.mp hy_in_ey with rfl | rfl
            · exact ⟨b1, hab1, fun h => h.1.2 heyF⟩
            · exact ⟨a1, hab1.symm, fun h => h.1.2 (by rw [Sym2.eq_swap]; exact heyF)⟩
          have hC1 := hSET_single_attach H (deleteEdges_le G _) w0 hw0 hSC y hyC
            (fun a ha b hab hnotH => by
              have habF : s(a, b) ∈ F := by by_contra h; exact hnotH ⟨hab, h⟩
              have ha1 : (F.filter fun e => a ∈ e).card = 1 := by
                have hle := (hC_deg_loss a ha).2
                have hpos : 0 < (F.filter fun e => a ∈ e).card :=
                  Finset.card_pos.mpr ⟨s(a, b), mem_filter.mpr ⟨habF, Sym2.mem_mk_left a b⟩⟩; omega
              exact mem_singleton.mp (hy_eq ▸ mem_filter.mpr ⟨ha, ha1⟩))
            (fun a ha b hb hab => by
              have hnotH : ¬ H.Adj a b := fun hH => hb (compOf_closed ha hH)
              have habF : s(a, b) ∈ F := by by_contra h; exact hnotH ⟨hab, h⟩
              have ha1 : (F.filter fun e => a ∈ e).card = 1 := by
                have hle := (hC_deg_loss a ha).2
                have hpos : 0 < (F.filter fun e => a ∈ e).card :=
                  Finset.card_pos.mpr ⟨s(a, b), mem_filter.mpr ⟨habF, Sym2.mem_mk_left a b⟩⟩; omega
              exact mem_singleton.mp (hy_eq ▸ mem_filter.mpr ⟨ha, ha1⟩))
            hex_out
          have hodd_y := hC1.1
          have := (mem_evenActive_iff_bs.mp hy_evG).2; omega
        · -- Some `v ∈ evenActive K` is NOT in `evenActive G` (so `v` is the unique odd exceptional star leaf!).
          rw [Finset.not_subset] at hT_all_G
          obtain ⟨v, hvE_K, hv_notE_G⟩ := hT_all_G
          have hvC : v ∈ C := hactK ▸ mem_filter.mpr ⟨mem_univ v, (mem_evenActive_iff_bs.mp hvE_K).1⟩
          have hv_nbrK : (nbr K v).card = (nbr H v).card := by rw [nbr_restrictGraph_compOf_mem hvC]
          have hv_loss := hC_deg_loss v hvC
          have hv_f1 : (F.filter fun e => v ∈ e).card = 1 := by
            by_contra hne1
            have hv0 : (F.filter fun e => v ∈ e).card = 0 := by omega
            have := mem_evenActive_iff_bs.mp hvE_K
            exact hv_notE_G (mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩)
          have hnc_v := hnoncent v (fun u hcu hvu => hcent_not_C u hcu (hvu ▸ hvC))
          obtain ⟨u, hcu, huvF⟩ := (hnc_v.2 hv_f1).resolve_left hv_notE_G
          have huvG : G.Adj u v := hFsub _ huvF
          have hcent_u := hcent u hcu
          have hu_prop := (hcent_u.2 v huvG huvF).resolve_left hv_notE_G
          obtain ⟨hu_oddG, hJ_tri, hu_uniq_exc⟩ := hu_prop
          -- Every other vertex `w ∈ C` (`w ≠ v`) with `(F.filter (w ∈ ·)).card = 1` is in `evenActive G`!
          have hother_evG : ∀ w ∈ C, w ≠ v → (F.filter fun e => w ∈ e).card = 1 → w ∈ evenActive G := by
            intro w hwC hwv hw1
            have hnc_w := hnoncent w (fun u' hcu' hwu' => hcent_not_C u' hcu' (hwu' ▸ hwC))
            rcases hnc_w.2 hw1 with hwE | ⟨u', hcu', hu'wF⟩
            · exact hwE
            · have hu'eq : u' = u := Option.some.inj (hcu'.symm.trans hcu); subst hu'eq
              by_contra hnotE
              exact hwv (hu_uniq_exc w (hFsub _ hu'wF) hu'wF hnotE)
          -- The other two vertices `b, c` of `evenActive K` are untouched (`∉ Touch`) and in `evenActive G`!
          have hcard2 : ((evenActive K).erase v).card = 2 := by rw [card_erase_of_mem hvE_K, hSC.2.1]
          obtain ⟨b, c, hbc, hbc_eq⟩ := Finset.card_eq_two.mp hcard2
          have hb_er : b ∈ (evenActive K).erase v := hbc_eq ▸ mem_insert_self b {c}
          have hc_er : c ∈ (evenActive K).erase v := hbc_eq ▸ mem_insert_of_mem (mem_singleton_self c)
          obtain ⟨hbv, hbE_K⟩ := mem_erase.mp hb_er
          obtain ⟨hcv, hcE_K⟩ := mem_erase.mp hc_er
          have hbc_G : ∀ x ∈ ({b, c} : Finset V), x ∈ evenActive G ∧ (F.filter fun e => x ∈ e).card = 0 := by
            intro x hx
            have hx_er : x ∈ (evenActive K).erase v := hbc_eq.symm ▸ hx
            obtain ⟨hxv, hxE_K⟩ := mem_erase.mp hx_er
            have hxC : x ∈ C := hactK ▸ mem_filter.mpr ⟨mem_univ x, (mem_evenActive_iff_bs.mp hxE_K).1⟩
            have hx_nbrK : (nbr K x).card = (nbr H x).card := by rw [nbr_restrictGraph_compOf_mem hxC]
            have hx_loss := hC_deg_loss x hxC
            have hx0 : (F.filter fun e => x ∈ e).card = 0 := by
              by_contra hne0
              have hx1 : (F.filter fun e => x ∈ e).card = 1 := by omega
              have hxE_G := hother_evG x hxC hxv hx1
              have h1 := (mem_evenActive_iff_bs.mp hxE_K).2
              have h2 := (mem_evenActive_iff_bs.mp hxE_G).2
              omega
            have := mem_evenActive_iff_bs.mp hxE_K
            exact ⟨mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩, hx0⟩
          have hbE_G : b ∈ evenActive G := (hbc_G b (mem_insert_self b {c})).1
          have hcE_G : c ∈ evenActive G := (hbc_G c (mem_insert_of_mem (mem_singleton_self c))).1
          have hb0 : (F.filter fun e => b ∈ e).card = 0 := (hbc_G b (mem_insert_self b {c})).2
          have hc0 : (F.filter fun e => c ∈ e).card = 0 := (hbc_G c (mem_insert_of_mem (mem_singleton_self c))).2
          have hbc_adj : G.Adj b c := (hSC.2.2.1 b hbE_K c hcE_K hbc).1.1
          -- `Touch.erase v`: every `y ∈ Touch.erase v` is odd in `K`, even in `G`, adjacent to `b` or `c`!
          by_cases hTouch_only_v : Touch.erase v = ∅
          · -- Only `v` is in `Touch`, so `K` meets the rest only at `v`, with `L`-deg of `v` equal to `1` (odd)!
            have hvT : v ∈ Touch := mem_filter.mpr ⟨hvC, hv_f1⟩
            have hTouch_eq : Touch = {v} := by
              rw [← Finset.insert_erase hvT, hTouch_only_v]; rfl
            have hC1 := hSET_single_attach H (deleteEdges_le G _) w0 hw0 hSC v hvC
              (fun a ha b hab hnotH => by
                have habF : s(a, b) ∈ F := by by_contra h; exact hnotH ⟨hab, h⟩
                have ha1 : (F.filter fun e => a ∈ e).card = 1 := by
                  have hle := (hC_deg_loss a ha).2
                  have hpos : 0 < (F.filter fun e => a ∈ e).card :=
                  Finset.card_pos.mpr ⟨s(a, b), mem_filter.mpr ⟨habF, Sym2.mem_mk_left a b⟩⟩; omega
                exact mem_singleton.mp (hTouch_eq ▸ mem_filter.mpr ⟨ha, ha1⟩))
              (fun a ha b hb hab => by
                have hnotH : ¬ H.Adj a b := fun hH => hb (compOf_closed ha hH)
                have habF : s(a, b) ∈ F := by by_contra h; exact hnotH ⟨hab, h⟩
                have ha1 : (F.filter fun e => a ∈ e).card = 1 := by
                  have hle := (hC_deg_loss a ha).2
                  have hpos : 0 < (F.filter fun e => a ∈ e).card :=
                  Finset.card_pos.mpr ⟨s(a, b), mem_filter.mpr ⟨habF, Sym2.mem_mk_left a b⟩⟩; omega
                exact mem_singleton.mp (hTouch_eq ▸ mem_filter.mpr ⟨ha, ha1⟩))
              ⟨u, huvG.symm, fun h => hcent_not_C u hcu h.2.2⟩
            have hdegL_v : (nbr (deleteEdges G K.edgeSet) v).card = 1 := by
              have heq : nbr (deleteEdges G K.edgeSet) v = {u} := by
                ext z; simp only [mem_nbr, deleteEdges, mem_edgeSet, mem_singleton]
                constructor
                · rintro ⟨hvzG, hnotK⟩
                  have hnotH : ¬ H.Adj v z := fun hH => hnotK ⟨hH, hvC, compOf_closed hvC hH⟩
                  have hvzF : s(v, z) ∈ F := by by_contra h; exact hnotH ⟨hvzG, h⟩
                  have hfilt_eq : F.filter (fun e => v ∈ e) = {s(u, v)} := by
                    have hsub1 : {s(u, v)} ⊆ F.filter (fun e => v ∈ e) :=
                      singleton_subset_iff.mpr (mem_filter.mpr ⟨huvF, Sym2.mem_mk_right u v⟩)
                    exact (Finset.eq_of_subset_of_card_le hsub1 (by rw [hv_f1, card_singleton])).symm
                  have hEq : s(v, z) = s(u, v) :=
                    mem_singleton.mp (hfilt_eq ▸ mem_filter.mpr ⟨hvzF, Sym2.mem_mk_left v z⟩)
                  rw [Sym2.eq_iff] at hEq
                  rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact (huvG.ne h1.symm).elim
                  · exact h2
                · rintro hzu; rw [hzu]; exact ⟨huvG.symm, fun h => hcent_not_C u hcu h.2.2⟩
              rw [heq, card_singleton]
            dsimp only [K, C] at hdegL_v
            have := hC1.2; omega
          · -- Some `y ∈ Touch.erase v`: `y` is the unique third vertex of `{b, c}`'s triangle in `J`,
            -- its sole deleted edge must be `uy`, so `K + {uv, uy}` is a Type-II ESET attached at `u`!
            obtain ⟨y, hy_er⟩ := Finset.nonempty_iff_ne_empty.mpr hTouch_only_v
            obtain ⟨hyv, hyT⟩ := mem_erase.mp hy_er
            obtain ⟨hyC, hy1⟩ := mem_filter.mp hyT
            have hyE_G : y ∈ evenActive G := hother_evG y hyC hyv hy1
            have hy_unique : ∀ z ∈ Touch.erase v, z = y ∧ s(u, z) ∈ F := by
              intro z hz_er
              obtain ⟨hzv, hzT⟩ := mem_erase.mp hz_er
              obtain ⟨hzC, hz1⟩ := mem_filter.mp hzT
              have hzE_G : z ∈ evenActive G := hother_evG z hzC hzv hz1
              have hz_notE_K : z ∉ evenActive K := fun hm => by
                have hz_loss := (hC_deg_loss z hzC).1
                have hz_nbrK : (nbr K z).card = (nbr H z).card := by rw [nbr_restrictGraph_compOf_mem hzC]
                have := (mem_evenActive_iff_bs.mp hm).2
                have := (mem_evenActive_iff_bs.mp hzE_G).2; omega
              have hz_oddK : (nbr K z).card % 2 = 1 := by
                have hzA : z ∈ active K := hactK ▸ hzC
                have hpos : 0 < (nbr K z).card := (mem_filter.mp hzA).2
                by_contra h; exact hz_notE_K (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
              have hz_ge2 : 2 ≤ (evenNbr K z).card := hSC.2.2.2 z hz_oddK
              -- Since `evenActive K = {v, b, c}`, `z` is adjacent in `K` (hence in `G`) to `b` or `c`!
              have hz_adj_bc : G.Adj z b ∨ G.Adj z c := by
                have hex : ∃ t ∈ evenNbr K z, t ≠ v := by
                  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by
                    have := Finset.card_erase_le (s := evenNbr K z) (a := v)
                    by_cases hm : v ∈ evenNbr K z
                    · rw [card_erase_of_mem hm]; omega
                    · rw [erase_eq_of_notMem hm]; omega : 0 < ((evenNbr K z).erase v).card)
                  exact ⟨t, (mem_erase.mp ht).2, (mem_erase.mp ht).1⟩
                obtain ⟨t, ht, htv⟩ := hex
                have htE_K : t ∈ evenActive K := (mem_evenNbr_iff_bs.mp ht).2
                have ht_bc : t ∈ ({b, c} : Finset V) := hbc_eq ▸ mem_erase.mpr ⟨htv, htE_K⟩
                rcases mem_insert.mp ht_bc with rfl | ht_c
                · exact Or.inl (mem_evenNbr_iff_bs.mp ht).1.1.1
                · rw [mem_singleton.mp ht_c] at ht; exact Or.inr (mem_evenNbr_iff_bs.mp ht).1.1.1
              -- In `J`, `{b, c}` has a unique third triangle vertex `t0` (since every component of `J` is a triangle)!
              have hb_tri := hJ_tri b hbE_G
              have hc_mem_b : c ∈ evenNbr G b := mem_evenNbr_iff_bs.mpr ⟨hbc_adj, hcE_G⟩
              have hb_rem : ((evenNbr G b).erase c).card = 1 := by rw [card_erase_of_mem hc_mem_b, hb_tri.1]
              obtain ⟨t0, ht0_eq⟩ := Finset.card_eq_one.mp hb_rem
              have ht0_b : t0 ∈ evenNbr G b := (mem_erase.mp (ht0_eq ▸ mem_singleton_self t0)).2
              have ht0_ne_c : t0 ≠ c := (mem_erase.mp (ht0_eq ▸ mem_singleton_self t0)).1
              have ht0_c : t0 ∈ evenNbr G c :=
                mem_evenNbr_iff_bs.mpr ⟨(hb_tri.2 t0 ht0_b c hc_mem_b ht0_ne_c).symm, (mem_evenNbr_iff_bs.mp ht0_b).2⟩
              have hzt0 : z = t0 := by
                rcases hz_adj_bc with hzb | hzc
                · have hzb_e : z ∈ evenNbr G b := mem_evenNbr_iff_bs.mpr ⟨hzb.symm, hzE_G⟩
                  have hzc_ne : z ≠ c := fun h => hz_notE_K (h ▸ hcE_K)
                  exact mem_singleton.mp (ht0_eq ▸ mem_erase.mpr ⟨hzc_ne, hzb_e⟩)
                · have hzc_e : z ∈ evenNbr G c := mem_evenNbr_iff_bs.mpr ⟨hzc.symm, hzE_G⟩
                  have hzb_ne : z ≠ b := fun h => hz_notE_K (h ▸ hbE_K)
                  have hc_tri := hJ_tri c hcE_G
                  have hb_mem_c : b ∈ evenNbr G c := mem_evenNbr_iff_bs.mpr ⟨hbc_adj.symm, hbE_G⟩
                  have hc_rem : ((evenNbr G c).erase b).card = 1 := by rw [card_erase_of_mem hb_mem_c, hc_tri.1]
                  have ht0_ne_b : t0 ≠ b := ((mem_evenNbr_iff_bs.mp ht0_b).1).ne.symm
                  have hc_eq_t0 : (evenNbr G c).erase b = {t0} :=
                    (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_erase.mpr ⟨ht0_ne_b, ht0_c⟩))
                      (by rw [hc_rem, card_singleton])).symm
                  exact mem_singleton.mp (hc_eq_t0 ▸ mem_erase.mpr ⟨hzb_ne, hzc_e⟩)
              -- Since `z = t0`, its ONLY even neighbors in `G` are `b` and `c`, neither incident to `F`!
              -- Hence its deleted edge in `F` CANNOT go to an even vertex, so it MUST be `s(u, z)`!
              have huzF : s(u, z) ∈ F := by
                obtain ⟨ez, hez⟩ := Finset.card_pos.mp (by omega : 0 < (F.filter fun e => z ∈ e).card)
                obtain ⟨hezF, hz_in_ez⟩ := mem_filter.mp hez
                rcases sym2_exists_eq ez with ⟨a1, b1, rfl⟩
                have hab1 : G.Adj a1 b1 := hFsub _ hezF
                have hother : ∃ w, G.Adj z w ∧ s(z, w) ∈ F := by
                  rcases Sym2.mem_iff.mp hz_in_ez with rfl | rfl
                  · exact ⟨b1, hab1, hezF⟩
                  · exact ⟨a1, hab1.symm, by rw [Sym2.eq_swap]; exact hezF⟩
                obtain ⟨w, hzwG, hzwF⟩ := hother
                by_cases hwu : w = u
                · subst hwu; rw [Sym2.eq_swap] at hzwF; exact hzwF
                · -- `w ≠ u`, so `w` is non-center and incident to `F`, hence `w ∈ evenActive G` (or star leaf, impossible)!
                  have hnc_w := hnoncent w (fun u' hcu' hwu' => hwu (hwu'.trans (Option.some.inj (hcu'.symm.trans hcu))))
                  have hw_fpos : 0 < (F.filter fun e => w ∈ e).card :=
                    Finset.card_pos.mpr ⟨s(z, w), mem_filter.mpr ⟨hzwF, by simp⟩⟩
                  have hw1 : (F.filter fun e => w ∈ e).card = 1 := by omega
                  have hwE_G : w ∈ evenActive G := by
                    rcases hnc_w.2 hw1 with hE | ⟨u', hcu', hu'wF⟩
                    · exact hE
                    · have hu'eq : u' = u := Option.some.inj (hcu'.symm.trans hcu); subst u'
                      have hfilt_w : F.filter (fun e => w ∈ e) = {s(u, w)} :=
                        (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hu'wF, by simp [Sym2.mem_iff]⟩))
                          (by rw [hw1, card_singleton])).symm
                      have hEq : s(z, w) = s(u, w) :=
                        mem_singleton.mp (hfilt_w ▸ mem_filter.mpr ⟨hzwF, by simp [Sym2.mem_iff]⟩)
                      rw [Sym2.eq_iff] at hEq
                      rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
                      · exact (hcent_not_C z hcu hzC).elim
                      · exact (hzwG.ne rfl).elim
                  -- So `w ∈ evenNbr G z = {b, c}`, contradicting `hb0` and `hc0`!
                  have hz_tri := hJ_tri z hzE_G
                  have hbc_sub_z : ({b, c} : Finset V) ⊆ evenNbr G z := by
                    intro t ht; rcases mem_insert.mp ht with rfl | ht'
                    · exact mem_evenNbr_iff_bs.mpr ⟨(hzt0 ▸ (mem_evenNbr_iff_bs.mp ht0_b).1).symm, hbE_G⟩
                    · rw [mem_singleton.mp ht']
                      exact mem_evenNbr_iff_bs.mpr ⟨(hzt0 ▸ (mem_evenNbr_iff_bs.mp ht0_c).1).symm, hcE_G⟩
                  have hz_eq_bc : evenNbr G z = {b, c} :=
                    (Finset.eq_of_subset_of_card_le hbc_sub_z (by rw [hz_tri.1, card_pair hbc])).symm
                  have hw_bc : w ∈ ({b, c} : Finset V) := hz_eq_bc ▸ mem_evenNbr_iff_bs.mpr ⟨hzwG, hwE_G⟩
                  rcases mem_insert.mp hw_bc with rfl | hw_c
                  · omega
                  · rw [mem_singleton.mp hw_c] at hw1; omega
              -- Also `y = t0`, so `z = y`!
              have hy_notE_K : y ∉ evenActive K := fun hm => by
                have hy_loss := (hC_deg_loss y hyC).1
                have hy_nbrK : (nbr K y).card = (nbr H y).card := by rw [nbr_restrictGraph_compOf_mem hyC]
                have := (mem_evenActive_iff_bs.mp hm).2
                have := (mem_evenActive_iff_bs.mp hyE_G).2; omega
              have hy_oddK : (nbr K y).card % 2 = 1 := by
                have hyA : y ∈ active K := hactK ▸ hyC
                have hpos : 0 < (nbr K y).card := (mem_filter.mp hyA).2
                by_contra h; exact hy_notE_K (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
              have hy_adj_bc : G.Adj y b ∨ G.Adj y c := by
                have hy_ge2 : 2 ≤ (evenNbr K y).card := hSC.2.2.2 y hy_oddK
                obtain ⟨t, ht⟩ := Finset.card_pos.mp (by
                  by_cases hm : v ∈ evenNbr K y
                  · rw [card_erase_of_mem hm]; omega
                  · rw [erase_eq_of_notMem hm]; omega : 0 < ((evenNbr K y).erase v).card)
                obtain ⟨htv, ht'⟩ := mem_erase.mp ht
                have ht_bc : t ∈ ({b, c} : Finset V) := hbc_eq ▸ mem_erase.mpr ⟨htv, (mem_evenNbr_iff_bs.mp ht').2⟩
                rcases mem_insert.mp ht_bc with rfl | ht_c
                · exact Or.inl (mem_evenNbr_iff_bs.mp ht').1.1.1
                · rw [mem_singleton.mp ht_c] at ht'; exact Or.inr (mem_evenNbr_iff_bs.mp ht').1.1.1
              have hyt0 : y = t0 := by
                rcases hy_adj_bc with hyb | hyc
                · exact mem_singleton.mp (ht0_eq ▸ mem_erase.mpr ⟨fun h => hy_notE_K (h ▸ hcE_K),
                    mem_evenNbr_iff_bs.mpr ⟨hyb.symm, hyE_G⟩⟩)
                · have hc_tri := hJ_tri c hcE_G
                  have hb_mem_c : b ∈ evenNbr G c := mem_evenNbr_iff_bs.mpr ⟨hbc_adj.symm, hbE_G⟩
                  have ht0_ne_b : t0 ≠ b := ((mem_evenNbr_iff_bs.mp ht0_b).1).ne.symm
                  have hc_eq_t0 : (evenNbr G c).erase b = {t0} :=
                    (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_erase.mpr ⟨ht0_ne_b, ht0_c⟩))
                      (by rw [card_erase_of_mem hb_mem_c, hc_tri.1, card_singleton])).symm
                  exact mem_singleton.mp (hc_eq_t0 ▸ mem_erase.mpr ⟨fun h => hy_notE_K (h ▸ hbE_K),
                    mem_evenNbr_iff_bs.mpr ⟨hyc.symm, hyE_G⟩⟩)
              exact ⟨hzt0.trans hyt0.symm, huzF⟩
            have huyF : s(u, y) ∈ F := (hy_unique y hy_er).2
            have huyG : G.Adj u y := hFsub _ huyF
            have hTouch_eq : Touch = {v, y} := by
              ext z; simp only [mem_insert, mem_singleton]
              constructor
              · intro hzT
                by_cases hzv : z = v
                · exact Or.inl hzv
                · exact Or.inr (hy_unique z (mem_erase.mpr ⟨hzv, hzT⟩)).1
              · rintro (rfl | rfl); exact mem_filter.mpr ⟨hvC, hv_f1⟩; exact hyT
            -- Build Type-II ESET `K2 = addEdges K {s(u, v), s(u, y)}` and `L2 = deleteEdges G K2.edgeSet`!
            let K2 := addEdges K {s(u, v), s(u, y)}
            let L2 := deleteEdges G K2.edgeSet
            have hy_oddK : (nbr K y).card % 2 = 1 := by
              have hy_loss := (hC_deg_loss y hyC).1
              have hy_nbrK : (nbr K y).card = (nbr H y).card := by rw [nbr_restrictGraph_compOf_mem hyC]
              have := (mem_evenActive_iff_bs.mp hyE_G).2; omega
            have hu_not_actK : u ∉ active K := hactK ▸ hcent_not_C u hcu
            obtain ⟨PK2, hPK2, hPK2len, hPK2u⟩ := eset_type2_special hSC hu_not_actK hvE_K hy_oddK
            change PathDecomposition K2 PK2 at hPK2
            change 2 * PK2.length = NonIsolatedCount K + 1 at hPK2len
            have hK2_le : K2 ≤ G := by
              intro a1 b1 h; rcases h with hK | ⟨_, h1 | h2⟩
              · exact hK.1.1
              · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huvG; exact huvG.symm
              · rw [Set.mem_singleton_iff, Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huyG; exact huyG.symm
            have hK2L2 : K2 ⊔ L2 = G := by
              ext a1 b1; simp only [SimpleGraph.sup_adj, L2, deleteEdges, mem_edgeSet]
              exact ⟨fun h => by rcases h with h1 | ⟨h2, _⟩; exact hK2_le h1; exact h2,
                fun h => by by_cases h1 : K2.Adj a1 b1; exact Or.inl h1; exact Or.inr ⟨h, h1⟩⟩
            have hactK2 : active K2 = insert u C := by
              ext a1; simp only [mem_active_iff, mem_insert]
              constructor
              · rintro ⟨b1, hK | ⟨_, h1 | h2⟩⟩
                · exact Or.inr hK.2.1
                · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl rfl; exact Or.inr hvC
                · rw [Set.mem_singleton_iff, Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl rfl; exact Or.inr hyC
              · rintro (rfl | haC)
                · exact ⟨v, Or.inr ⟨huvG.ne, Or.inl rfl⟩⟩
                · obtain ⟨b1, hb1⟩ := (mem_active_iff K).mp (hactK ▸ haC)
                  exact ⟨b1, Or.inl hb1⟩
            have hcard_K2 : NonIsolatedCount K2 = NonIsolatedCount K + 1 := by
              unfold NonIsolatedCount; rw [hactK2, hactK, card_insert_of_notMem (hcent_not_C u hcu)]
            have hinter2 : ∀ w : V, w ∈ active K2 → w ∈ active L2 → w = u := by
              intro w hwK2 hwL2
              rw [hactK2] at hwK2
              rcases mem_insert.mp hwK2 with rfl | hwC
              · rfl
              · obtain ⟨z, hwzG, hnotK2⟩ := (mem_active_iff L2).mp hwL2
                have hnotH : ¬ H.Adj w z := fun hH => hnotK2 (Or.inl ⟨hH, hwC, compOf_closed hwC hH⟩)
                have hwzF : s(w, z) ∈ F := by by_contra h; exact hnotH ⟨hwzG, h⟩
                have hw1 : (F.filter fun e => w ∈ e).card = 1 := by
                  have hle := (hC_deg_loss w hwC).2
                  have hpos : 0 < (F.filter fun e => w ∈ e).card :=
                    Finset.card_pos.mpr ⟨s(w, z), mem_filter.mpr ⟨hwzF, Sym2.mem_mk_left w z⟩⟩; omega
                have hw_vy : w ∈ ({v, y} : Finset V) := hTouch_eq ▸ mem_filter.mpr ⟨hwC, hw1⟩
                rcases mem_insert.mp hw_vy with hwv | hwy
                · rw [hwv] at hwzG hwzF hnotK2
                  have hfilt : F.filter (fun e => v ∈ e) = {s(u, v)} :=
                    (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨huvF, Sym2.mem_mk_right u v⟩))
                      (by rw [hv_f1, card_singleton])).symm
                  have hEq : s(v, z) = s(u, v) := mem_singleton.mp (hfilt ▸ mem_filter.mpr ⟨hwzF, Sym2.mem_mk_left v z⟩)
                  exact (hnotK2 (Or.inr ⟨hwzG.ne, Or.inl hEq⟩)).elim
                · rw [mem_singleton.mp hwy] at hwzG hwzF hnotK2
                  have hfilt : F.filter (fun e => y ∈ e) = {s(u, y)} :=
                    (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨huyF, Sym2.mem_mk_right u y⟩))
                      (by rw [hy1, card_singleton])).symm
                  have hEq : s(y, z) = s(u, y) := mem_singleton.mp (hfilt ▸ mem_filter.mpr ⟨hwzF, Sym2.mem_mk_left y z⟩)
                  exact (hnotK2 (Or.inr ⟨hwzG.ne, Or.inr hEq⟩)).elim
            have hdegL2_u : (nbr L2 u).card + 2 = (nbr G u).card := by
              have hpart : nbr G u = nbr L2 u ∪ {v, y} := by
                ext z; simp only [mem_union, mem_nbr, mem_insert, mem_singleton, L2, deleteEdges,
                  mem_edgeSet, K2, addEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
                constructor
                · intro huz
                  by_cases hzv : z = v
                  · exact Or.inr (Or.inl hzv)
                  · by_cases hzy : z = y
                    · exact Or.inr (Or.inr hzy)
                    · refine Or.inl ⟨huz, ?_⟩
                      rintro (hK | ⟨_, h1 | h2⟩)
                      · exact hcent_not_C u hcu hK.2.1
                      · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
                        · exact hzv h
                        · exact hcent_not_C u hcu (h ▸ hvC)
                      · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
                        · exact hzy h
                        · exact hcent_not_C u hcu (h ▸ hyC)
                · rintro (⟨h1, _⟩ | rfl | rfl); exact h1; exact huvG; exact huyG
              have hdisj : Disjoint (nbr L2 u) {v, y} := by
                rw [Finset.disjoint_left]; intro z h1 h2
                have hnot := ((mem_nbr L2).mp h1).2
                rcases mem_insert.mp h2 with rfl | hzy
                · exact hnot (Or.inr ⟨huvG.ne, Or.inl rfl⟩)
                · rw [mem_singleton.mp hzy] at hnot; exact hnot (Or.inr ⟨huyG.ne, Or.inr rfl⟩)
              rw [hpart, Finset.card_union_of_disjoint hdisj, card_pair hyv.symm]
            have hu_deg_ge3 : 3 ≤ (nbr G u).card := by
              have h2 : 2 ≤ (nbr G u).card := by omega
              omega
            have huL2 : u ∈ active L2 := mem_filter.mpr ⟨mem_univ u, by omega⟩
            have huK2 : u ∈ active K2 := hactK2 ▸ mem_insert_self u C
            have hC1 := hClaim1 K2 L2 u hK2L2 hinter2 huK2 huL2 ⟨PK2, hPK2, by omega, by omega⟩
            have := hC1.2; omega
      -- **Claim 4:** Every component of `J` is a triangle or an isolated vertex!
      have hClaim4_deg : ∀ a ∈ evenActive G, (evenNbr G a).card = 0 ∨ (evenNbr G a).card = 2 := by
        intro a ha
        have hle3 := hsub a ha
        have hne1 := hClaim2 a
        by_contra hnot
        have h3 : (evenNbr G a).card = 3 := by omega
        -- Delete the 3 spokes from `a` to `Z = evenNbr G a`!
        let Z := evenNbr G a
        have hZ3 : Z.card = 3 := h3
        have hZsub : Z ⊆ nbr G a := filter_subset _ _
        have haZ : a ∉ Z := fun h => ((mem_nbr G).mp (hZsub h)).ne rfl
        have hZ_ev : ∀ z ∈ Z, z ∈ evenActive G := fun z hz => (mem_evenNbr_iff_bs.mp hz).2
        let F : Finset (Sym2 V) := Z.image fun z => s(a, z)
        have hF_eq : deleteEdges G (F : Set (Sym2 V)) = deleteStar G a Z := by
          ext x y; simp only [deleteEdges, deleteStar, Finset.mem_coe, mem_image, F, Set.mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨z, hz, hEq⟩ => h2 ⟨z, hz, hEq.symm⟩⟩,
            fun ⟨h1, h2⟩ => ⟨h1, fun ⟨z, hz, hEq⟩ => h2 ⟨z, hz, hEq.symm⟩⟩⟩
        let H := deleteStar G a Z
        have hdegH := card_nbr_deleteStar hZsub
        have ha_no_evH : evenNbr H a = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          obtain ⟨haw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
          have hwa : w ≠ a := haw.ne.symm
          have hwZ : w ∉ Z := fun h => haw.2 ⟨w, h, rfl⟩
          have hwE_G : w ∈ evenActive G := by
            have := mem_evenActive_iff_bs.mp hwE
            rw [hdegH w, if_neg hwa, if_neg hwZ] at this; exact mem_evenActive_iff_bs.mpr this
          exact hwZ (mem_evenNbr_iff_bs.mpr ⟨haw.1, hwE_G⟩)
        have hH_sub : SubcubicEven H := by
          intro x hx
          have hx_ne : x ≠ a ∧ x ∉ Z := by
            have hx' := mem_evenActive_iff_bs.mp hx
            rw [hdegH x] at hx'
            by_cases hxa : x = a
            · subst hxa; rw [if_pos rfl] at hx'
              have := (mem_evenActive_iff_bs.mp ha).2; omega
            · by_cases hxZ : x ∈ Z
              · rw [if_neg hxa, if_pos hxZ] at hx'
                have := (mem_evenActive_iff_bs.mp (hZ_ev x hxZ)).2; omega
              · exact ⟨hxa, hxZ⟩
          have hxG : x ∈ evenActive G := by
            have := mem_evenActive_iff_bs.mp hx
            rw [hdegH x, if_neg hx_ne.1, if_neg hx_ne.2] at this; exact mem_evenActive_iff_bs.mpr this
          have hnbr_sub : evenNbr H x ⊆ evenNbr G x := by
            intro y hy
            obtain ⟨hxy, hyE⟩ := mem_evenNbr_iff_bs.mp hy
            have hy_ne : y ≠ a ∧ y ∉ Z := by
              have hy' := mem_evenActive_iff_bs.mp hyE
              rw [hdegH y] at hy'
              by_cases hya : y = a
              · subst hya; rw [if_pos rfl] at hy'; have := (mem_evenActive_iff_bs.mp ha).2; omega
              · by_cases hyZ : y ∈ Z
                · rw [if_neg hya, if_pos hyZ] at hy'; have := (mem_evenActive_iff_bs.mp (hZ_ev y hyZ)).2; omega
                · exact ⟨hya, hyZ⟩
            have hyG : y ∈ evenActive G := by
              have := mem_evenActive_iff_bs.mp hyE
              rw [hdegH y, if_neg hy_ne.1, if_neg hy_ne.2] at this; exact mem_evenActive_iff_bs.mpr this
            exact mem_evenNbr_iff_bs.mpr ⟨hxy.1, hyG⟩
          exact (card_le_card hnbr_sub).trans (hsub x hxG)
        have hF_ne : F.Nonempty := by
          obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
          exact ⟨s(a, z0), mem_image.mpr ⟨z0, hz0, rfl⟩⟩
        have hH_fl : FloorBound H := by
          dsimp only [H]
          rw [← hF_eq]
          apply hClaim3 F hF_ne (fun e he => by
              obtain ⟨z, hz, rfl⟩ := mem_image.mp he; exact (mem_nbr G).mp (hZsub hz))
            (by rw [hF_eq]; exact hH_sub) (some a)
            (fun u hu => by
              have hua : u = a := Option.some.inj hu.symm; subst hua
              rw [hF_eq]
              refine ⟨ha_no_evH, fun w haw hwF => Or.inl ?_⟩
              obtain ⟨z, hz, hEq⟩ := mem_image.mp hwF
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
              · exact hZ_ev z hz
              · exact (haw.ne h1).elim)
            (fun w hwa => by
              have hwa' : w ≠ a := hwa a rfl
              by_cases hwZ : w ∈ Z
              · have hfilt : F.filter (fun e => w ∈ e) = {s(a, w)} := by
                  ext e; simp only [mem_filter, mem_image, mem_singleton, F]
                  constructor
                  · rintro ⟨⟨z, hz, rfl⟩, hwe⟩
                    rcases Sym2.mem_iff.mp hwe with rfl | rfl
                    · exact (hwa' rfl).elim
                    · rfl
                  · rintro rfl; exact ⟨⟨w, hwZ, rfl⟩, by simp⟩
                rw [hfilt, card_singleton]
                exact ⟨le_rfl, fun _ => Or.inl (hZ_ev w hwZ)⟩
              · have hfilt : F.filter (fun e => w ∈ e) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]; intro e he
                  obtain ⟨heF, hwe⟩ := mem_filter.mp he
                  obtain ⟨z, hz, rfl⟩ := mem_image.mp heF
                  rcases Sym2.mem_iff.mp hwe with rfl | rfl
                  · exact hwa' rfl
                  · exact hwZ hz
                rw [hfilt, card_empty]; exact ⟨Nat.zero_le 1, fun h => by omega⟩)
        obtain ⟨P0, hP0, hP0len⟩ := hH_fl
        -- Use `GallaiRotations.triple`? Even cleaner: `triple_add` directly!
        have hfreshZ : FreshStar H a Z := ⟨haZ, fun z hz h => h.2 ⟨z, hz, rfl⟩⟩
        have ha_oddH : (nbr H a).card % 2 = 1 := by
          have hle : Z.card ≤ (nbr G a).card := card_le_card hZsub
          rw [hdegH a, if_pos rfl]; have := (mem_evenActive_iff_bs.mp ha).2; omega
        have hends_ok : ∀ v ∈ Z ∪ nbr H a, 0 < ends P0 v := by
          intro v hv
          rcases mem_union.mp hv with hvZ | hvn
          · have hva : v ≠ a := fun h => haZ (h ▸ hvZ)
            apply deg_odd_imp_ends_pos hP0
            rw [hdegH v, if_neg hva, if_pos hvZ]; have := mem_evenActive_iff_bs.mp (hZ_ev v hvZ); omega
          · have hav : H.Adj a v := (mem_nbr H).mp hvn
            have hva : v ≠ a := hav.ne.symm
            have hvZ : v ∉ Z := fun h => hav.2 ⟨v, h, rfl⟩
            apply deg_odd_imp_ends_pos hP0
            rw [hdegH v, if_neg hva, if_neg hvZ]
            by_contra hev
            have hv_pos : 0 < (nbr G v).card := Finset.card_pos.mpr ⟨a, (mem_nbr G).mpr hav.1.symm⟩
            exact hvZ (mem_evenNbr_iff_bs.mpr ⟨hav.1, mem_evenActive_iff_bs.mpr ⟨hv_pos, by omega⟩⟩)
        -- Use `half_star` (2 inward) + `add_edge_towards` (1 outward against ≤ 2 passing even neighbors of `z`)!
        obtain ⟨I, R1, hIsub, hIcard, _, hR1, hR1len, hR1ends⟩ :=
          half_star hP0 hfreshZ hends_ok 2 (by omega) none (fun _ h => by cases h)
        have hrem : (Z \ I).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub, h3, hIcard]
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrem
        obtain ⟨hzZ, hzI⟩ := mem_sdiff.mp (hz_eq ▸ mem_singleton_self z)
        have hza : z ≠ a := fun h => haZ (h ▸ hzZ)
        have hmiss_z : (Miss (addStar H a I) R1 z).card ≤ 2 := by
          have hsub_m : Miss (addStar H a I) R1 z ⊆ (evenNbr G z).erase a := by
            intro w hw
            obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
            have hzw : (addStar H a I).Adj z w := (mem_nbr _).mp hnbr
            rcases hzw with hH | ⟨_, y, hyI, hEq⟩
            · have hwa : w ≠ a := fun h => by subst h; exact hH.2 ⟨z, hzZ, Sym2.eq_swap⟩
              refine mem_erase.mpr ⟨hwa, mem_evenNbr_iff_bs.mpr ⟨hH.1, ?_⟩⟩
              by_cases hwZ : w ∈ Z
              · exact hZ_ev w hwZ
              · by_contra hw_notE
                have hw_oddG : (nbr G w).card % 2 = 1 := by
                  have hpos : 0 < (nbr G w).card := Finset.card_pos.mpr ⟨z, (mem_nbr G).mpr hH.1.symm⟩
                  by_contra h; exact hw_notE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
                have hw_oddH : (nbr H w).card % 2 = 1 := by
                  rw [hdegH w, if_neg hwa, if_neg hwZ]; exact hw_oddG
                have hwI : w ∉ I := fun h => hwZ (hIsub h)
                have h1 := hR1ends w; simp [hwI, hwa] at h1
                have := deg_odd_imp_ends_pos hP0 hw_oddH; omega
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact (hza h1).elim; exact (hzI hyI).elim
          have ha_mem_z : a ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨((mem_nbr G).mp (hZsub hzZ)).symm, ha⟩
          have hle := card_le_card hsub_m
          rw [card_erase_of_mem ha_mem_z] at hle
          have := hsub z (hZ_ev z hzZ); omega
        have hR1a : 3 ≤ ends R1 a := by
          have h1 := hR1ends a
          have haI : a ∉ I := fun h => haZ (hIsub h)
          simp only [haI, ite_false, add_zero, ite_true] at h1
          have := deg_odd_imp_ends_pos hP0 ha_oddH; omega
        have hnadj_za : ¬ (addStar H a I).Adj z a := by
          rintro (hH | ⟨_, y, hyI, hEq⟩)
          · exact hH.2 ⟨z, hzZ, Sym2.eq_swap⟩
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hza h1; exact hzI hyI
        obtain ⟨R2, hR2, hR2len, _⟩ := add_edge_towards hR1 hza hnadj_za (by omega)
        have hZ_ins : insert z I = Z := by
          ext w; simp only [mem_insert]
          exact ⟨fun h => by rcases h with rfl | h; exact hzZ; exact hIsub h,
            fun hwZ => by by_cases hwI : w ∈ I; exact Or.inr hwI; exact Or.inl (mem_singleton.mp (hz_eq ▸ mem_sdiff.mpr ⟨hwZ, hwI⟩))⟩
        have hG_eq : addEdges (addStar H a I) {s(z, a)} = G := by
          have hsw : s(z, a) = s(a, z) := Sym2.eq_swap
          rw [hsw, addEdges_addStar_insert_bs H hza I, hZ_ins]
          ext x y; simp only [addStar, H, deleteStar]
          exact ⟨fun h => by
            rcases h with ⟨hG, _⟩ | ⟨_, w, hwZ, hEq⟩
            · exact hG
            · have haw := (mem_nbr G).mp (hZsub hwZ)
              rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact haw; exact haw.symm,
            fun hxy => by
              by_cases hex : ∃ w ∈ Z, s(x, y) = s(a, w)
              · obtain ⟨w, hwZ, hEq⟩ := hex; exact Or.inr ⟨hxy.ne, w, hwZ, hEq⟩
              · exact Or.inl ⟨hxy, fun h => hex h⟩⟩
        rw [hG_eq] at hR2
        have hact_le : NonIsolatedCount H ≤ NonIsolatedCount G := by
          refine card_le_card fun v hv => ?_
          obtain ⟨w, hw⟩ := (mem_active_iff H).mp hv; exact (mem_active_iff G).mpr ⟨w, hw.1⟩
        exact hnoFloor ⟨R2, hR2, by omega⟩
      -- **Claim 4 (Triangles):** Every `a ∈ evenActive G` with `(evenNbr G a).card = 2` has its two even neighbors adjacent!
      have hClaim4_tri : ∀ a ∈ evenActive G, (evenNbr G a).card = 2 →
          ∀ b ∈ evenNbr G a, ∀ c ∈ evenNbr G a, b ≠ c → G.Adj b c := by
        intro a ha ha2 b hb c hc hbc
        by_contra hnadj_bc
        have hbE : b ∈ evenActive G := (mem_evenNbr_iff_bs.mp hb).2
        have hcE : c ∈ evenActive G := (mem_evenNbr_iff_bs.mp hc).2
        have hab : G.Adj a b := (mem_evenNbr_iff_bs.mp hb).1
        have hac : G.Adj a c := (mem_evenNbr_iff_bs.mp hc).1
        have hc2 : (evenNbr G c).card = 2 := by
          rcases hClaim4_deg c hcE with h0 | h2
          · have := Finset.card_pos.mpr ⟨a, mem_evenNbr_iff_bs.mpr ⟨hac.symm, ha⟩⟩; omega
          · exact h2
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by
          rw [card_erase_of_mem (mem_evenNbr_iff_bs.mpr ⟨hac.symm, ha⟩), hc2]; omega :
          0 < ((evenNbr G c).erase a).card)
        obtain ⟨hda, hd_nbr⟩ := mem_erase.mp hd
        obtain ⟨hcd, hdE⟩ := mem_evenNbr_iff_bs.mp hd_nbr
        have hdb : d ≠ b := fun h => hnadj_bc (h ▸ hcd.symm)
        have hba : b ≠ a := hab.ne.symm
        have hca : c ≠ a := hac.ne.symm
        have hdc : d ≠ c := hcd.ne.symm
        -- Delete the two vertex-disjoint edges `{s(a, b), s(c, d)}`!
        let F : Finset (Sym2 V) := {s(a, b), s(c, d)}
        let H := deleteEdges G (F : Set (Sym2 V))
        have hdegH : ∀ v : V, (nbr H v).card =
            if v ∈ ({a, b, c, d} : Finset V) then (nbr G v).card - 1 else (nbr G v).card := by
          intro v
          have hpair : ∀ x y z w : V, G.Adj x y → x ≠ z → x ≠ w → y ≠ z → y ≠ w →
              nbr (deleteEdges G ({s(x, y), s(z, w)} : Set (Sym2 V))) x = (nbr G x).erase y := by
            intro x y z w hxy hxz hxw hyz hyw
            ext t; simp only [mem_nbr, mem_erase, deleteEdges, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
            constructor
            · rintro ⟨hxt, hnot⟩
              exact ⟨fun hty => hnot (Or.inl (Or.inl ⟨True.intro, hty⟩)), hxt⟩
            · rintro ⟨hty, hxt⟩
              refine ⟨hxt, ?_⟩
              rintro ((⟨_, h2⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
              · exact hty h2
              · exact hxy.ne h1
              · exact hxz h1
              · exact hxw h1
          have hFset : (F : Set (Sym2 V)) = {s(a, b), s(c, d)} := by simp [F]
          have hFset_sw : (F : Set (Sym2 V)) = {s(c, d), s(a, b)} := by
            rw [hFset]; exact Set.pair_comm _ _
          by_cases hv1 : v = a
          · subst hv1; simp only [mem_insert, mem_singleton, true_or, ite_true]
            change (nbr (deleteEdges G (F : Set (Sym2 V))) v).card = _
            rw [hFset, hpair v b c d hab hca.symm hda.symm hbc hdb.symm, card_erase_of_mem ((mem_nbr G).mpr hab)]
          · by_cases hv2 : v = b
            · subst hv2; simp only [mem_insert, mem_singleton, true_or, or_true, ite_true]
              change (nbr (deleteEdges G (F : Set (Sym2 V))) v).card = _
              have hFsw : (F : Set (Sym2 V)) = {s(v, a), s(c, d)} := by rw [hFset, Sym2.eq_swap]
              rw [hFsw, hpair v a c d hab.symm hbc hdb.symm hca.symm hda.symm, card_erase_of_mem ((mem_nbr G).mpr hab.symm)]
            · by_cases hv3 : v = c
              · subst hv3; simp only [mem_insert, mem_singleton, true_or, or_true, ite_true]
                change (nbr (deleteEdges G (F : Set (Sym2 V))) v).card = _
                rw [hFset_sw, hpair v d a b hcd hca hbc.symm hda hdb, card_erase_of_mem ((mem_nbr G).mpr hcd)]
              · by_cases hv4 : v = d
                · subst hv4; simp only [mem_insert, mem_singleton, or_true, ite_true]
                  change (nbr (deleteEdges G (F : Set (Sym2 V))) v).card = _
                  have hFsw : (F : Set (Sym2 V)) = {s(v, c), s(a, b)} := by rw [hFset_sw, Sym2.eq_swap]
                  rw [hFsw, hpair v c a b hcd.symm hda hdb hca hbc.symm, card_erase_of_mem ((mem_nbr G).mpr hcd.symm)]
                · simp only [mem_insert, mem_singleton, hv1, hv2, hv3, hv4, or_self, ite_false]
                  have heq : nbr H v = nbr G v := by
                    ext t; simp only [mem_nbr, H, deleteEdges, hFset, Set.mem_insert_iff,
                      Set.mem_singleton_iff, Sym2.eq_iff]
                    refine ⟨fun h => h.1, fun hvt => ⟨hvt, ?_⟩⟩
                    rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
                    · exact hv1 h1
                    · exact hv2 h1
                    · exact hv3 h1
                    · exact hv4 h1
                  rw [heq]
        have hH_sub : SubcubicEven H := by
          intro x hx
          have hx_not4 : x ∉ ({a, b, c, d} : Finset V) := by
            intro h4
            have hx' := mem_evenActive_iff_bs.mp hx
            rw [hdegH x, if_pos h4] at hx'
            simp only [mem_insert, mem_singleton] at h4
            rcases h4 with rfl | rfl | rfl | rfl
            · have := (mem_evenActive_iff_bs.mp ha).2; omega
            · have := (mem_evenActive_iff_bs.mp hbE).2; omega
            · have := (mem_evenActive_iff_bs.mp hcE).2; omega
            · have := (mem_evenActive_iff_bs.mp hdE).2; omega
          have hxG : x ∈ evenActive G := by
            have := mem_evenActive_iff_bs.mp hx; rw [hdegH x, if_neg hx_not4] at this
            exact mem_evenActive_iff_bs.mpr this
          have hnbr_sub : evenNbr H x ⊆ evenNbr G x := by
            intro y hy
            obtain ⟨hxy, hyE⟩ := mem_evenNbr_iff_bs.mp hy
            have hy_not4 : y ∉ ({a, b, c, d} : Finset V) := by
              intro h4
              have hy' := mem_evenActive_iff_bs.mp hyE
              rw [hdegH y, if_pos h4] at hy'
              simp only [mem_insert, mem_singleton] at h4
              rcases h4 with rfl | rfl | rfl | rfl
              · have := (mem_evenActive_iff_bs.mp ha).2; omega
              · have := (mem_evenActive_iff_bs.mp hbE).2; omega
              · have := (mem_evenActive_iff_bs.mp hcE).2; omega
              · have := (mem_evenActive_iff_bs.mp hdE).2; omega
            have hyG : y ∈ evenActive G := by
              have := mem_evenActive_iff_bs.mp hyE; rw [hdegH y, if_neg hy_not4] at this
              exact mem_evenActive_iff_bs.mpr this
            exact mem_evenNbr_iff_bs.mpr ⟨hxy.1, hyG⟩
          exact (card_le_card hnbr_sub).trans (hsub x hxG)
        have hH_fl : FloorBound H := by
          apply hClaim3 F (by simp [F]) (fun e he => by
              simp only [F, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl; exact hab; exact hcd)
            hH_sub none (fun _ h => by cases h) (fun w _ => by
              by_cases hw1 : w = a ∨ w = b
              · have hfilt : F.filter (fun e => w ∈ e) = {s(a, b)} := by
                  ext e; simp only [mem_filter, F, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hwe⟩; rfl
                    rcases Sym2.mem_iff.mp hwe with rfl | rfl
                    · rcases hw1 with h | h; exact (hca h).elim; exact (hbc h.symm).elim
                    · rcases hw1 with h | h; exact (hda h).elim; exact (hdb h).elim
                  · rintro rfl; exact ⟨Or.inl rfl, by rcases hw1 with rfl | rfl <;> simp⟩
                rw [hfilt, card_singleton]
                exact ⟨le_rfl, fun _ => Or.inl (by rcases hw1 with rfl | rfl; exact ha; exact hbE)⟩
              · by_cases hw2 : w = c ∨ w = d
                · have hfilt : F.filter (fun e => w ∈ e) = {s(c, d)} := by
                    ext e; simp only [mem_filter, F, mem_insert, mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl, hwe⟩
                      · rcases Sym2.mem_iff.mp hwe with rfl | rfl
                        · rcases hw2 with h | h; exact (hca h.symm).elim; exact (hda h.symm).elim
                        · rcases hw2 with h | h; exact (hbc h).elim; exact (hdb h.symm).elim
                      · rfl
                    · rintro rfl; exact ⟨Or.inr rfl, by rcases hw2 with rfl | rfl <;> simp⟩
                  rw [hfilt, card_singleton]
                  exact ⟨le_rfl, fun _ => Or.inl (by rcases hw2 with rfl | rfl; exact hcE; exact hdE)⟩
                · have hfilt : F.filter (fun e => w ∈ e) = ∅ := by
                    rw [Finset.eq_empty_iff_forall_notMem]; intro e he
                    obtain ⟨heF, hwe⟩ := mem_filter.mp he
                    simp only [F, mem_insert, mem_singleton] at heF
                    rcases heF with rfl | rfl
                    · rcases Sym2.mem_iff.mp hwe with rfl | rfl
                      · exact hw1 (Or.inl rfl)
                      · exact hw1 (Or.inr rfl)
                    · rcases Sym2.mem_iff.mp hwe with rfl | rfl
                      · exact hw2 (Or.inl rfl)
                      · exact hw2 (Or.inr rfl)
                  rw [hfilt, card_empty]; exact ⟨Nat.zero_le 1, fun h => by omega⟩)
        obtain ⟨P0, hP0, hP0len⟩ := hH_fl
        -- Every neighbor of `c` in `H` is odd (its only even neighbors in `G` were `a, d`, now odd/deleted)!
        have hmiss_c : (Miss H P0 c).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
          have hcw : H.Adj c w := (mem_nbr H).mp hnbr
          have hw_oddH : (nbr H w).card % 2 = 1 := by
            by_cases hw4 : w ∈ ({a, b, c, d} : Finset V)
            · rw [hdegH w, if_pos hw4]
              simp only [mem_insert, mem_singleton] at hw4
              rcases hw4 with rfl | rfl | rfl | rfl
              · have := mem_evenActive_iff_bs.mp ha; omega
              · have := mem_evenActive_iff_bs.mp hbE; omega
              · exact (hcw.ne rfl).elim
              · have := mem_evenActive_iff_bs.mp hdE; omega
            · rw [hdegH w, if_neg hw4]
              by_contra hev
              have hw_pos : 0 < (nbr G w).card := Finset.card_pos.mpr ⟨c, (mem_nbr G).mpr hcw.1.symm⟩
              have hw_nbr_c : w ∈ evenNbr G c := mem_evenNbr_iff_bs.mpr ⟨hcw.1, mem_evenActive_iff_bs.mpr ⟨hw_pos, by omega⟩⟩
              have hc_eq : evenNbr G c = {a, d} :=
                (Finset.eq_of_subset_of_card_le (by
                  intro z hz; rcases mem_insert.mp hz with rfl | hz'
                  · exact mem_evenNbr_iff_bs.mpr ⟨hac.symm, ha⟩
                  · rw [mem_singleton.mp hz']; exact hd_nbr) (by rw [hc2, card_pair hda.symm])).symm
              rw [hc_eq] at hw_nbr_c
              rcases mem_insert.mp hw_nbr_c with rfl | hwd
              · exact hw4 (by simp)
              · rw [mem_singleton.mp hwd] at hw4; exact hw4 (by simp)
          have := deg_odd_imp_ends_pos hP0 hw_oddH; omega
        have hd_oddH : (nbr H d).card % 2 = 1 := by
          rw [hdegH d, if_pos (by simp)]; have := mem_evenActive_iff_bs.mp hdE; omega
        have hc_oddH : (nbr H c).card % 2 = 1 := by
          rw [hdegH c, if_pos (by simp)]; have := mem_evenActive_iff_bs.mp hcE; omega
        have hb_oddH : (nbr H b).card % 2 = 1 := by
          rw [hdegH b, if_pos (by simp)]; have := mem_evenActive_iff_bs.mp hbE; omega
        have hnadj_cd : ¬ H.Adj c d := fun h => h.2 (by simp [F])
        obtain ⟨P1, hP1, hP1len, htr1⟩ := add_edge_towards hP0 hcd.ne hnadj_cd
          (by rw [hmiss_c]; exact deg_odd_imp_ends_pos hP0 hd_oddH)
        -- Now `ends P1 c ≥ 2` and `ends P1 b = ends P0 b ≥ 1`, and EVERY neighbor of `a` in `H + cd` has an end!
        have hmiss_a : (Miss (addEdges H {s(c, d)}) P1 a).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
          have haw : (addEdges H {s(c, d)}).Adj a w := (mem_nbr _).mp hnbr
          rcases haw with hH | ⟨_, hEq⟩
          · by_cases hwc : w = c
            · rw [hwc] at h0
              have h1 := htr1 c; simp [hcd.ne] at h1
              have := deg_odd_imp_ends_pos hP0 hc_oddH; omega
            · have hwd : w ≠ d := fun h => by
                rw [h] at hH
                have ha_eq : evenNbr G a = {b, c} :=
                  (Finset.eq_of_subset_of_card_le (by
                    intro z hz; rcases mem_insert.mp hz with rfl | hz'
                    · exact hb
                    · rw [mem_singleton.mp hz']; exact hc) (by rw [ha2, card_pair hbc])).symm
                have hd_in : d ∈ evenNbr G a := mem_evenNbr_iff_bs.mpr ⟨hH.1, hdE⟩
                rw [ha_eq] at hd_in
                rcases mem_insert.mp hd_in with h1 | h1
                · exact hdb h1
                · exact hdc (mem_singleton.mp h1)
              have hwb : w ≠ b := fun h => by subst h; exact hH.2 (by simp [F])
              have hwa : w ≠ a := hH.ne.symm
              have hw_oddH : (nbr H w).card % 2 = 1 := by
                rw [hdegH w, if_neg (by simp [hwa, hwb, hwc, hwd])]
                by_contra hev
                have hw_pos : 0 < (nbr G w).card := Finset.card_pos.mpr ⟨a, (mem_nbr G).mpr hH.1.symm⟩
                have hw_in : w ∈ evenNbr G a := mem_evenNbr_iff_bs.mpr ⟨hH.1, mem_evenActive_iff_bs.mpr ⟨hw_pos, by omega⟩⟩
                have ha_eq : evenNbr G a = {b, c} :=
                  (Finset.eq_of_subset_of_card_le (by
                    intro z hz; rcases mem_insert.mp hz with rfl | hz'
                    · exact hb
                    · rw [mem_singleton.mp hz']; exact hc) (by rw [ha2, card_pair hbc])).symm
                rw [ha_eq] at hw_in
                rcases mem_insert.mp hw_in with rfl | h1
                · exact hwb rfl
                · exact hwc (mem_singleton.mp h1)
              have h1 := htr1 w; simp [hwd, hwc] at h1
              have := deg_odd_imp_ends_pos hP0 hw_oddH; omega
          · simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hca h1.symm; exact hda h1.symm
        have hb_pos1 : 0 < ends P1 b := by
          have h1 := htr1 b; simp [hdb.symm, hbc] at h1
          have := deg_odd_imp_ends_pos hP0 hb_oddH; omega
        have hnadj_ab : ¬ (addEdges H {s(c, d)}).Adj a b := by
          rintro (hH | ⟨_, hEq⟩)
          · exact hH.2 (by simp [F])
          · simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hca h1.symm; exact hda h1.symm
        obtain ⟨P2, hP2, hP2len, _⟩ := add_edge_towards hP1 hab.ne hnadj_ab (by omega)
        have hG_eq : addEdges (addEdges H {s(c, d)}) {s(a, b)} = G := by
          ext x y; simp only [addEdges, H, deleteEdges, F, Finset.mem_coe, mem_insert, mem_singleton,
            Set.mem_singleton_iff]
          constructor
          · rintro ((⟨hG, _⟩ | ⟨_, hEq⟩) | ⟨_, hEq⟩)
            · exact hG
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hcd; exact hcd.symm
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
          · intro hG
            by_cases h1 : s(x, y) = s(a, b)
            · exact Or.inr ⟨hG.ne, h1⟩
            · by_cases h2 : s(x, y) = s(c, d)
              · exact Or.inl (Or.inr ⟨hG.ne, h2⟩)
              · exact Or.inl (Or.inl ⟨hG, by push Not; exact ⟨h1, h2⟩⟩)
        rw [hG_eq] at hP2
        have hact_le : NonIsolatedCount H ≤ NonIsolatedCount G := by
          refine card_le_card fun v hv => ?_
          obtain ⟨w, hw⟩ := (mem_active_iff H).mp hv; exact (mem_active_iff G).mpr ⟨w, hw.1⟩
        exact hnoFloor ⟨P2, hP2, by omega⟩
      -- Every component of `J` is now `jComp a := insert a (evenNbr G a)` (size 1 or closed triangle of size 3)!
      let jComp : V → Finset V := fun a => insert a (evenNbr G a)
      have hjComp_props : ∀ a ∈ evenActive G,
          (jComp a).card = 1 ∨
            ((jComp a).card = 3 ∧ ∀ x ∈ jComp a, x ∈ evenActive G ∧ jComp x = jComp a ∧
              ∀ y ∈ jComp a, x ≠ y → G.Adj x y) := by
        intro a ha
        rcases hClaim4_deg a ha with h0 | h2
        · left; dsimp only [jComp]; rw [Finset.card_eq_zero.mp h0]; simp
        · right
          obtain ⟨b, c, hbc, hEq⟩ := Finset.card_eq_two.mp h2
          have hb : b ∈ evenNbr G a := hEq ▸ mem_insert_self b {c}
          have hc : c ∈ evenNbr G a := hEq ▸ mem_insert_of_mem (mem_singleton_self c)
          have hbE : b ∈ evenActive G := (mem_evenNbr_iff_bs.mp hb).2
          have hcE : c ∈ evenActive G := (mem_evenNbr_iff_bs.mp hc).2
          have hab : G.Adj a b := (mem_evenNbr_iff_bs.mp hb).1
          have hac : G.Adj a c := (mem_evenNbr_iff_bs.mp hc).1
          have hbc_adj : G.Adj b c := hClaim4_tri a ha h2 b hb c hc hbc
          have hja : jComp a = {a, b, c} := by dsimp only [jComp]; rw [hEq]
          have hb2 : (evenNbr G b).card = 2 := by
            rcases hClaim4_deg b hbE with h | h
            · have := Finset.card_pos.mpr ⟨a, mem_evenNbr_iff_bs.mpr ⟨hab.symm, ha⟩⟩; omega
            · exact h
          have hc2 : (evenNbr G c).card = 2 := by
            rcases hClaim4_deg c hcE with h | h
            · have := Finset.card_pos.mpr ⟨a, mem_evenNbr_iff_bs.mpr ⟨hac.symm, ha⟩⟩; omega
            · exact h
          have hjb : evenNbr G b = {a, c} :=
            (Finset.eq_of_subset_of_card_le (by
              intro z hz; rcases mem_insert.mp hz with rfl | hz'
              · exact mem_evenNbr_iff_bs.mpr ⟨hab.symm, ha⟩
              · rw [mem_singleton.mp hz']; exact mem_evenNbr_iff_bs.mpr ⟨hbc_adj, hcE⟩)
              (by rw [hb2, card_pair hac.ne])).symm
          have hjc : evenNbr G c = {a, b} :=
            (Finset.eq_of_subset_of_card_le (by
              intro z hz; rcases mem_insert.mp hz with rfl | hz'
              · exact mem_evenNbr_iff_bs.mpr ⟨hac.symm, ha⟩
              · rw [mem_singleton.mp hz']; exact mem_evenNbr_iff_bs.mpr ⟨hbc_adj.symm, hbE⟩)
              (by rw [hc2, card_pair hab.ne])).symm
          have hcard3 : (jComp a).card = 3 := by
            rw [hja, card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc]
          refine ⟨hcard3, fun x hx => ?_⟩
          rw [hja] at hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · refine ⟨ha, rfl, fun y hy hne => ?_⟩
            rw [hja] at hy; simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl | rfl; exact (hne rfl).elim; exact hab; exact hac
          · refine ⟨hbE, by dsimp only [jComp]; rw [hjb, hEq]; ext w; simp [or_comm, or_left_comm], fun y hy hne => ?_⟩
            rw [hja] at hy; simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl | rfl; exact hab.symm; exact (hne rfl).elim; exact hbc_adj
          · refine ⟨hcE, by dsimp only [jComp]; rw [hjc, hEq]; ext w; simp [or_comm, or_left_comm], fun y hy hne => ?_⟩
            rw [hja] at hy; simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl | rfl; exact hac.symm; exact hbc_adj.symm; exact (hne rfl).elim
      have hjComp_disj : ∀ a ∈ evenActive G, ∀ b ∈ evenActive G,
          jComp a = jComp b ∨ Disjoint (jComp a) (jComp b) := by
        intro a ha b hb
        by_cases h : Disjoint (jComp a) (jComp b)
        · exact Or.inr h
        · left
          rw [Finset.not_disjoint_iff] at h
          obtain ⟨x, hxa, hxb⟩ := h
          have hEq_of_mem : ∀ z ∈ evenActive G, x ∈ jComp z → jComp x = jComp z := by
            intro z hz hxz
            rcases hjComp_props z hz with h1 | ⟨_, hall⟩
            · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
              have hz_eq : z = w := mem_singleton.mp (hw ▸ mem_insert_self z _)
              have hx_eq : x = w := mem_singleton.mp (hw ▸ hxz)
              rw [hx_eq, ← hz_eq]
            · exact (hall x hxz).2.1
          exact (hEq_of_mem a ha hxa).symm.trans (hEq_of_mem b hb hxb)
      -- **Claim 5:** Every odd vertex `u` meets at most one component of `J`!
      have hClaim5 : ∀ u : V, (nbr G u).card % 2 = 1 →
          ((evenNbr G u).image jComp).card ≤ 1 := by
        intro u hu_odd
        by_contra hgt1
        let Comps : Finset (Finset V) := (evenNbr G u).image jComp
        have hComps_ge2 : 2 ≤ Comps.card := by dsimp only [Comps]; omega
        -- Every `T ∈ Comps` has `T ⊆ evenActive G`, `T.card ∈ {1, 3}`, and `T ∩ evenNbr G u` nonempty!
        have hT_props : ∀ T ∈ Comps,
            (∃ a ∈ evenNbr G u, T = jComp a) ∧
            (T.card = 1 ∨ (T.card = 3 ∧ ∀ x ∈ T, x ∈ evenActive G ∧ jComp x = T ∧
              ∀ y ∈ T, x ≠ y → G.Adj x y)) := by
          intro T hT
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hT
          exact ⟨⟨a, ha, rfl⟩, hjComp_props a (mem_evenNbr_iff_bs.mp ha).2⟩
        have hComps_disj : ∀ T1 ∈ Comps, ∀ T2 ∈ Comps, T1 ≠ T2 → Disjoint T1 T2 := by
          intro T1 h1 T2 h2 hne
          obtain ⟨a1, ha1, rfl⟩ := mem_image.mp h1
          obtain ⟨a2, ha2, rfl⟩ := mem_image.mp h2
          exact (hjComp_disj a1 (mem_evenNbr_iff_bs.mp ha1).2 a2 (mem_evenNbr_iff_bs.mp ha2).2).resolve_left hne
        -- For each `T ∈ Comps`, classify `(T ∩ evenNbr G u).card ∈ {1, 2, 3}`:
        -- Initial choice: if `|T ∩ N_u| = 3`, spokes = `T`, edge = `none`;
        -- if `T.card = 1`, spokes = `T`, edge = `none`;
        -- if `T.card = 3` and `|T ∩ N_u| ∈ {1, 2}`, pick `a ∈ T ∩ N_u`, `{b, c} = T \ {a}` with `b ∈ T ∩ N_u` if `|T ∩ N_u| = 2`,
        --   spokes = `{a}`, directed edge = `some (b, c)`.
        -- If total initial spokes is odd AND there is a `T0 ∈ Comps` with `|T0 ∩ N_u| = 2`, adjust `T0` to
        --   spokes = `T0 ∩ N_u` (size 2), edge = `none`!
        let initSpokeCount : Finset V → ℕ := fun T => if (T ∩ evenNbr G u).card = 3 then 3 else 1
        let twoComps : Finset (Finset V) := Comps.filter fun T => (T ∩ evenNbr G u).card = 2
        let adjComp : Option (Finset V) :=
          if h : (∑ T ∈ Comps, initSpokeCount T) % 2 = 1 ∧ twoComps.Nonempty then
            some h.2.choose
          else none
        have hadj_spec : ∀ T0, adjComp = some T0 →
            T0 ∈ Comps ∧ (T0 ∩ evenNbr G u).card = 2 ∧ (∑ T ∈ Comps, initSpokeCount T) % 2 = 1 := by
          intro T0 hEq
          dsimp only [adjComp] at hEq
          split_ifs at hEq with h
          · have hT0 : T0 = h.2.choose := (Option.some.inj hEq).symm
            subst hT0
            have hm := mem_filter.mp h.2.choose_spec
            exact ⟨hm.1, hm.2, h.1⟩
        -- For each `T ∈ Comps`, pick `(spokes T, matchEdge T)`:
        have hex_choice : ∀ T ∈ Comps,
            ∃ (Z_T : Finset V) (M_T : Option (V × V)),
              Z_T ⊆ T ∩ evenNbr G u ∧
              (T.card = 1 → Z_T = T ∧ M_T = none) ∧
              ((T ∩ evenNbr G u).card = 3 → Z_T = T ∧ M_T = none) ∧
              (adjComp = some T → Z_T = T ∩ evenNbr G u ∧ Z_T.card = 2 ∧ M_T = none) ∧
              (T.card = 3 → (T ∩ evenNbr G u).card ≠ 3 → adjComp ≠ some T →
                ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} ∧
                  a ∈ evenNbr G u ∧ c ∉ evenNbr G u ∧
                  ((T ∩ evenNbr G u).card = 2 → b ∈ evenNbr G u) ∧
                  Z_T = {a} ∧ M_T = some (b, c)) := by
          intro T hT
          obtain ⟨⟨a0, ha0, hTa0⟩, h13⟩ := hT_props T hT
          have ha0_in : a0 ∈ T ∩ evenNbr G u := mem_inter.mpr ⟨hTa0 ▸ mem_insert_self a0 _, ha0⟩
          have hpos_int : 0 < (T ∩ evenNbr G u).card := Finset.card_pos.mpr ⟨a0, ha0_in⟩
          rcases h13 with h1 | ⟨h3, hall⟩
          · have hle1 : (T ∩ evenNbr G u).card ≤ 1 :=
              (card_le_card inter_subset_left).trans (le_of_eq h1)
            refine ⟨T, none, ?_, fun _ => ⟨rfl, rfl⟩, fun h3' => by omega,
              fun hAdj => by have := (hadj_spec T hAdj).2.1; omega, fun h3' => by omega⟩
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
            have ha0_eq : a0 = w := mem_singleton.mp (hw ▸ (mem_inter.mp ha0_in).1)
            intro x hx; rw [hw, mem_singleton] at hx; rw [hx, ← ha0_eq]; exact ha0_in
          · by_cases h3int : (T ∩ evenNbr G u).card = 3
            · have hsub_eq : T ∩ evenNbr G u = T :=
                Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
              refine ⟨T, none, by rw [hsub_eq], fun h1 => by omega, fun _ => ⟨rfl, rfl⟩,
                fun hAdj => by have := (hadj_spec T hAdj).2.1; omega, fun _ hne => (hne h3int).elim⟩
            · by_cases hAdj : adjComp = some T
              · have h2 := (hadj_spec T hAdj).2.1
                exact ⟨T ∩ evenNbr G u, none, Subset.rfl, fun h1 => by omega, fun h => by omega,
                  fun _ => ⟨rfl, h2, rfl⟩, fun _ _ hne => (hne hAdj).elim⟩
              · have hle2 : (T ∩ evenNbr G u).card ≤ 2 := by
                  have := card_le_card (inter_subset_left (s₁ := T) (s₂ := evenNbr G u)); omega
                by_cases h2int : (T ∩ evenNbr G u).card = 2
                · obtain ⟨a, b, hab, hEq2⟩ := Finset.card_eq_two.mp h2int
                  have ha_in : a ∈ T ∩ evenNbr G u := hEq2 ▸ mem_insert_self a {b}
                  have hb_in : b ∈ T ∩ evenNbr G u := hEq2 ▸ mem_insert_of_mem (mem_singleton_self b)
                  have hrem1 : (T \ (T ∩ evenNbr G u)).card = 1 := by
                    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr inter_subset_left, h3, h2int]
                  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrem1
                  obtain ⟨hcT, hc_not⟩ := mem_sdiff.mp (hc_eq ▸ mem_singleton_self c)
                  have hc_not_u : c ∉ evenNbr G u := fun hm => hc_not (mem_inter.mpr ⟨hcT, hm⟩)
                  have hac : a ≠ c := fun h => hc_not_u (h ▸ (mem_inter.mp ha_in).2)
                  have hbc : b ≠ c := fun h => hc_not_u (h ▸ (mem_inter.mp hb_in).2)
                  have hTeq : T = {a, b, c} := by
                    have hsub : ({a, b, c} : Finset V) ⊆ T := by
                      intro x hx; simp only [mem_insert, mem_singleton] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact (mem_inter.mp ha_in).1
                      · exact (mem_inter.mp hb_in).1
                      · exact hcT
                    have hc3 : ({a, b, c} : Finset V).card = 3 := by
                      rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
                    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
                  refine ⟨{a}, some (b, c), singleton_subset_iff.mpr ha_in, fun h => by omega,
                    fun h => by omega, fun h => (hAdj h).elim, fun _ _ _ =>
                    ⟨a, b, c, hab, hac, hbc, hTeq, (mem_inter.mp ha_in).2, hc_not_u,
                      fun _ => (mem_inter.mp hb_in).2, rfl, rfl⟩⟩
                · have h1int : (T ∩ evenNbr G u).card = 1 := by omega
                  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1int
                  have ha_in : a ∈ T ∩ evenNbr G u := ha_eq ▸ mem_singleton_self a
                  have hrem2 : (T.erase a).card = 2 := by rw [card_erase_of_mem (mem_inter.mp ha_in).1, h3]
                  obtain ⟨b, c, hbc, hbc_eq⟩ := Finset.card_eq_two.mp hrem2
                  obtain ⟨hba, hbT⟩ := mem_erase.mp (hbc_eq ▸ mem_insert_self b {c})
                  obtain ⟨hca, hcT⟩ := mem_erase.mp (hbc_eq ▸ mem_insert_of_mem (mem_singleton_self c))
                  have hc_not_u : c ∉ evenNbr G u := fun hm =>
                    hca (mem_singleton.mp (ha_eq ▸ mem_inter.mpr ⟨hcT, hm⟩))
                  have hTeq : T = {a, b, c} := by rw [← Finset.insert_erase (mem_inter.mp ha_in).1, hbc_eq]
                  refine ⟨{a}, some (b, c), singleton_subset_iff.mpr ha_in, fun h => by omega,
                    fun h => by omega, fun h => (hAdj h).elim, fun _ _ _ =>
                    ⟨a, b, c, hba.symm, hca.symm, hbc, hTeq, (mem_inter.mp ha_in).2, hc_not_u,
                      fun h2 => by omega, rfl, rfl⟩⟩
        let Z_of : Finset V → Finset V := fun T =>
          if h : T ∈ Comps then (hex_choice T h).choose else ∅
        let M_of : Finset V → Option (V × V) := fun T =>
          if h : T ∈ Comps then (hex_choice T h).choose_spec.choose else none
        have hchoice_spec : ∀ T (hT : T ∈ Comps),
            Z_of T ⊆ T ∩ evenNbr G u ∧
            (T.card = 1 → Z_of T = T ∧ M_of T = none) ∧
            ((T ∩ evenNbr G u).card = 3 → Z_of T = T ∧ M_of T = none) ∧
            (adjComp = some T → Z_of T = T ∩ evenNbr G u ∧ (Z_of T).card = 2 ∧ M_of T = none) ∧
            (T.card = 3 → (T ∩ evenNbr G u).card ≠ 3 → adjComp ≠ some T →
              ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} ∧
                a ∈ evenNbr G u ∧ c ∉ evenNbr G u ∧
                ((T ∩ evenNbr G u).card = 2 → b ∈ evenNbr G u) ∧
                Z_of T = {a} ∧ M_of T = some (b, c)) := fun T hT => by
          simpa only [Z_of, M_of, dif_pos hT] using (hex_choice T hT).choose_spec.choose_spec
        -- Total spokes `Z := Comps.biUnion Z_of`, total matching `M : Finset (V × V)`.
        let Z : Finset V := Comps.biUnion Z_of
        let M : Finset (V × V) := Comps.biUnion fun T => (M_of T).toFinset
        have hZ_disj : Set.PairwiseDisjoint (Comps : Set (Finset V)) Z_of := by
          intro T1 h1 T2 h2 hne
          have hd := hComps_disj T1 h1 T2 h2 hne
          exact hd.mono ((hchoice_spec T1 h1).1.trans inter_subset_left)
            ((hchoice_spec T2 h2).1.trans inter_subset_left)
        have hZ_card_sum : Z.card = ∑ T ∈ Comps, (Z_of T).card := Finset.card_biUnion hZ_disj
        have hZ_of_card : ∀ T ∈ Comps, (Z_of T).card =
            initSpokeCount T + if adjComp = some T then 1 else 0 := by
          intro T hT
          have hsp := hchoice_spec T hT
          rcases (hT_props T hT).2 with h1 | ⟨h3, _⟩
          · have hle1 : (T ∩ evenNbr G u).card ≤ 1 :=
              (card_le_card inter_subset_left).trans (le_of_eq h1)
            have hlt3 : (T ∩ evenNbr G u).card ≠ 3 := by omega
            have hnotA : adjComp ≠ some T := fun hA => by have := (hadj_spec T hA).2.1; omega
            rw [(hsp.2.1 h1).1, h1]; simp [initSpokeCount, hlt3, hnotA]
          · by_cases h3i : (T ∩ evenNbr G u).card = 3
            · have hnotA : adjComp ≠ some T := fun hA => by have := (hadj_spec T hA).2.1; omega
              rw [(hsp.2.2.1 h3i).1, h3]; simp [initSpokeCount, h3i, hnotA]
            · by_cases hA : adjComp = some T
              · rw [(hsp.2.2.2.1 hA).2.1]; simp [initSpokeCount, h3i, hA]
              · obtain ⟨a, b, c, _, _, _, _, _, _, _, hZa, _⟩ := hsp.2.2.2.2 h3 h3i hA
                rw [hZa, card_singleton]; simp [initSpokeCount, h3i, hA]
        have hZ_ge2 : 2 ≤ Z.card := by
          rw [hZ_card_sum]
          have h1 : ∀ T ∈ Comps, 1 ≤ (Z_of T).card := fun T hT => by
            rw [hZ_of_card T hT]; dsimp only [initSpokeCount]; split_ifs <;> omega
          have hle : Comps.card ≤ ∑ T ∈ Comps, (Z_of T).card := by
            calc Comps.card = ∑ _T ∈ Comps, 1 := by simp
              _ ≤ ∑ T ∈ Comps, (Z_of T).card := Finset.sum_le_sum h1
          omega
        -- If ANY `T ∈ Comps` has `|T ∩ evenNbr G u| = 2`, then `Z.card` is EVEN!
        have hZ_even_if_two : twoComps.Nonempty → Z.card % 2 = 0 := by
          intro htwo
          rw [hZ_card_sum]
          have hsum_eq : ∑ T ∈ Comps, (Z_of T).card =
              (∑ T ∈ Comps, initSpokeCount T) + ∑ T ∈ Comps, (if adjComp = some T then 1 else 0) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hZ_of_card
          rw [hsum_eq]
          by_cases hodd_init : (∑ T ∈ Comps, initSpokeCount T) % 2 = 1
          · have hA : adjComp = some htwo.choose := by
              dsimp only [adjComp]; rw [dif_pos ⟨hodd_init, htwo⟩]
            have hT0_mem : htwo.choose ∈ Comps := (mem_filter.mp htwo.choose_spec).1
            have hsum1 : ∑ T ∈ Comps, (if adjComp = some T then 1 else 0) = 1 := by
              rw [Finset.sum_eq_single htwo.choose]
              · simp [hA]
              · intro T _ hne; simp [hA, Ne.symm hne]
              · intro hnot; exact (hnot hT0_mem).elim
            omega
          · have hA : adjComp = none := by
              dsimp only [adjComp]; rw [dif_neg (fun h => hodd_init h.1)]
            have hsum0 : ∑ T ∈ Comps, (if adjComp = some T then 1 else 0) = 0 := by simp [hA]
            omega
        -- Check properties of `Z` and `M`:
        have hZ_sub_u : Z ⊆ evenNbr G u := by
          intro z hz; obtain ⟨T, hT, hzT⟩ := mem_biUnion.mp hz
          exact (mem_inter.mp ((hchoice_spec T hT).1 hzT)).2
        have hZ_ev : ∀ z ∈ Z, z ∈ evenActive G := fun z hz => (mem_evenNbr_iff_bs.mp (hZ_sub_u hz)).2
        have huZ : u ∉ Z := fun h => ((mem_evenNbr_iff_bs.mp (hZ_sub_u h)).1).ne rfl
        -- Every `e ∈ M` lies in a unique `T ∈ Comps` with `T = {a, e.1, e.2}`, `e.1 ≠ e.2`, `G.Adj e.1 e.2`,
        -- `e.1, e.2 ∈ evenActive G`, `e.1, e.2 ∉ Z`, `e.2 ∉ evenNbr G u`, and `e.1 ∈ evenNbr G u → Z.card % 2 = 0`!
        have hM_props : ∀ e ∈ M,
            ∃ T ∈ Comps, ∃ a : V,
              a ≠ e.1 ∧ a ≠ e.2 ∧ e.1 ≠ e.2 ∧ T = {a, e.1, e.2} ∧
              Z_of T = {a} ∧ M_of T = some e ∧
              e.1 ∈ evenActive G ∧ e.2 ∈ evenActive G ∧ G.Adj e.1 e.2 ∧
              e.1 ∉ Z ∧ e.2 ∉ Z ∧ e.2 ∉ evenNbr G u ∧
              (e.1 ∈ evenNbr G u → Z.card % 2 = 0) := by
          intro e he
          obtain ⟨T, hT, heT⟩ := mem_biUnion.mp he
          have hMeq : M_of T = some e := Option.mem_toFinset.mp heT
          have hsp := hchoice_spec T hT
          rcases (hT_props T hT).2 with h1 | ⟨h3, hall⟩
          · rw [(hsp.2.1 h1).2] at hMeq; cases hMeq
          · by_cases h3i : (T ∩ evenNbr G u).card = 3
            · rw [(hsp.2.2.1 h3i).2] at hMeq; cases hMeq
            · by_cases hA : adjComp = some T
              · rw [(hsp.2.2.2.1 hA).2.2] at hMeq; cases hMeq
              · obtain ⟨a, b, c, hab, hac, hbc, hTeq, hau, hcu, hb2, hZa, hMbc⟩ := hsp.2.2.2.2 h3 h3i hA
                have he_eq : e = (b, c) := Option.some.inj (hMeq.symm.trans hMbc)
                rcases e with ⟨e1, e2⟩
                injection he_eq with h1 h2; subst e1; subst e2
                have hbT : b ∈ T := by rw [hTeq]; simp
                have hcT : c ∈ T := by rw [hTeq]; simp
                have hb_notZ : b ∉ Z := by
                  intro hm; obtain ⟨T', hT', hbT'⟩ := mem_biUnion.mp hm
                  have hb_in_T' : b ∈ T' := (mem_inter.mp ((hchoice_spec T' hT').1 hbT')).1
                  have hTT' : T = T' := by
                    by_contra hne; exact Finset.disjoint_left.mp (hComps_disj T hT T' hT' hne) hbT hb_in_T'
                  subst hTT'; rw [hZa, mem_singleton] at hbT'; exact hab hbT'.symm
                have hc_notZ : c ∉ Z := by
                  intro hm; exact hcu (hZ_sub_u hm)
                refine ⟨T, hT, a, hab, hac, hbc, hTeq, hZa, hMeq,
                  (hall b hbT).1, (hall c hcT).1, (hall b hbT).2.2 c hcT hbc,
                  hb_notZ, hc_notZ, hcu, fun hbu => hZ_even_if_two ⟨T, mem_filter.mpr ⟨hT, ?_⟩⟩⟩
                have hsub2 : ({a, b} : Finset V) ⊆ T ∩ evenNbr G u := by
                  intro x hx; rcases mem_insert.mp hx with rfl | hx'
                  · exact mem_inter.mpr ⟨hTeq ▸ by simp, hau⟩
                  · rw [mem_singleton.mp hx']; exact mem_inter.mpr ⟨hbT, hbu⟩
                have hge2' : 2 ≤ (T ∩ evenNbr G u).card := by
                  have := card_le_card hsub2; rw [card_pair hab] at this; exact this
                have hle3 : (T ∩ evenNbr G u).card ≤ 3 := by
                  have := card_le_card (inter_subset_left (s₁ := T) (s₂ := evenNbr G u)); omega
                omega
        -- Every `w ≠ u` has `(F.filter (w ∈ ·)).card ≤ 1`, and equals `1` iff `w ∈ Z` or `w` is an endpoint of `M`!
        let F : Finset (Sym2 V) := (Z.image fun z => s(u, z)) ∪ (M.image fun e => s(e.1, e.2))
        let H := deleteEdges G (F : Set (Sym2 V))
        have hM_disj_pair : ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 →
            e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2 := by
          intro e1 h1 e2 h2 hne
          obtain ⟨T1, hT1, _, _, _, _, hT1eq, _, hM1, _, _, _, _, _, _, _⟩ := hM_props e1 h1
          obtain ⟨T2, hT2, _, _, _, _, hT2eq, _, hM2, _, _, _, _, _, _, _⟩ := hM_props e2 h2
          have hTne : T1 ≠ T2 := fun hEq => hne (Option.some.inj (hM1.symm.trans (hEq ▸ hM2)))
          have hd := Finset.disjoint_left.mp (hComps_disj T1 hT1 T2 hT2 hTne)
          have he1_1 : e1.1 ∈ T1 := by rw [hT1eq]; simp
          have he1_2 : e1.2 ∈ T1 := by rw [hT1eq]; simp
          have he2_1 : e2.1 ∈ T2 := by rw [hT2eq]; simp
          have he2_2 : e2.2 ∈ T2 := by rw [hT2eq]; simp
          exact ⟨fun h => hd he1_1 (h ▸ he2_1),
                 fun h => hd he1_1 (h ▸ he2_2),
                 fun h => hd he1_2 (h ▸ he2_1),
                 fun h => hd he1_2 (h ▸ he2_2)⟩
        have hM_not_u : ∀ e ∈ M, e.1 ≠ u ∧ e.2 ≠ u := fun e he => by
          obtain ⟨_, _, _, _, _, _, _, _, _, h1E, h2E, _, _, _, _, _⟩ := hM_props e he
          exact ⟨fun h => by subst h; have := (mem_evenActive_iff_bs.mp h1E).2; omega,
                 fun h => by subst h; have := (mem_evenActive_iff_bs.mp h2E).2; omega⟩
        have hF_sub_G : ∀ e ∈ F, e ∈ G.edgeSet := by
          intro e he
          rcases mem_union.mp he with h1 | h2
          · obtain ⟨z, hz, rfl⟩ := mem_image.mp h1; exact (mem_evenNbr_iff_bs.mp (hZ_sub_u hz)).1
          · obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hAdj, _, _, _, _⟩ := hM_props p hp
            exact hAdj
        have hF_noncent : ∀ w : V, w ≠ u →
            ((w ∈ Z → F.filter (fun e => w ∈ e) = {s(u, w)}) ∧
             (∀ p ∈ M, (w = p.1 ∨ w = p.2) → F.filter (fun e => w ∈ e) = {s(p.1, p.2)}) ∧
             (w ∉ Z → (∀ p ∈ M, w ≠ p.1 ∧ w ≠ p.2) → F.filter (fun e => w ∈ e) = ∅)) := by
          intro w hwu
          refine ⟨fun hwZ => ?_, fun p hp hwp => ?_, fun hwZ hwM => ?_⟩
          · ext e; simp only [mem_filter, F, mem_union, mem_image, mem_singleton]
            constructor
            · rintro ⟨⟨z, hzZ, rfl⟩ | ⟨q, hqM, rfl⟩, hwe⟩
              · rcases Sym2.mem_iff.mp hwe with rfl | rfl; exact (hwu rfl).elim; rfl
              · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1Z, h2Z, _, _⟩ := hM_props q hqM
                rcases Sym2.mem_iff.mp hwe with rfl | rfl; exact (h1Z hwZ).elim; exact (h2Z hwZ).elim
            · rintro rfl; exact ⟨Or.inl ⟨w, hwZ, rfl⟩, by simp⟩
          · ext e; simp only [mem_filter, F, mem_union, mem_image, mem_singleton]
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp1Z, hp2Z, _, _⟩ := hM_props p hp
            constructor
            · rintro ⟨⟨z, hzZ, rfl⟩ | ⟨q, hqM, rfl⟩, hwe⟩
              · rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact (hwu rfl).elim
                · rcases hwp with rfl | rfl; exact (hp1Z hzZ).elim; exact (hp2Z hzZ).elim
              · by_cases hqp : q = p
                · rw [hqp]
                · have hd := hM_disj_pair q hqM p hp hqp
                  rcases Sym2.mem_iff.mp hwe with rfl | rfl
                  · rcases hwp with h | h; exact (hd.1 h).elim; exact (hd.2.1 h).elim
                  · rcases hwp with h | h; exact (hd.2.2.1 h).elim; exact (hd.2.2.2 h).elim
            · rintro rfl; exact ⟨Or.inr ⟨p, hp, rfl⟩, by rcases hwp with rfl | rfl <;> simp⟩
          · rw [Finset.eq_empty_iff_forall_notMem]; intro e he
            obtain ⟨heF, hwe⟩ := mem_filter.mp he
            rcases mem_union.mp heF with h1 | h2
            · obtain ⟨z, hzZ, rfl⟩ := mem_image.mp h1
              rcases Sym2.mem_iff.mp hwe with rfl | rfl; exact hwu rfl; exact hwZ hzZ
            · obtain ⟨q, hqM, rfl⟩ := mem_image.mp h2
              rcases Sym2.mem_iff.mp hwe with rfl | rfl
              · exact (hwM q hqM).1 rfl
              · exact (hwM q hqM).2 rfl
        have hdegH_loss : ∀ w : V, (nbr G w).card = (nbr H w).card + (F.filter fun e => w ∈ e).card := by
          intro w
          have hpart : nbr G w = nbr H w ∪ (nbr G w).filter (fun z => s(w, z) ∈ F) := by
            ext z; simp only [mem_union, mem_filter, mem_nbr, H, deleteEdges, Finset.mem_coe]
            by_cases hz : s(w, z) ∈ F <;> simp [hz]
          have hdisj : Disjoint (nbr H w) ((nbr G w).filter fun z => s(w, z) ∈ F) := by
            rw [Finset.disjoint_left]; intro z h1 h2; exact ((mem_nbr H).mp h1).2 (mem_filter.mp h2).2
          have hbij : ((nbr G w).filter fun z => s(w, z) ∈ F).card = (F.filter fun e => w ∈ e).card := by
            refine Finset.card_bij (fun z _ => s(w, z)) (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).2, by simp⟩)
              (fun z1 hz1 z2 hz2 hEq => by
                rw [Sym2.eq_iff] at hEq
                rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; rfl; exact (((mem_nbr G).mp (mem_filter.mp hz2).1).ne h1).elim)
              (fun e he => by
                obtain ⟨heF, hwe⟩ := mem_filter.mp he
                rcases sym2_exists_eq e with ⟨a1, b1, rfl⟩
                have hab1 : G.Adj a1 b1 := hF_sub_G _ heF
                rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact ⟨b1, mem_filter.mpr ⟨(mem_nbr G).mpr hab1, heF⟩, rfl⟩
                · exact ⟨a1, mem_filter.mpr ⟨(mem_nbr G).mpr hab1.symm, by rw [Sym2.eq_swap]; exact heF⟩, Sym2.eq_swap⟩)
          rw [hpart, Finset.card_union_of_disjoint hdisj, hbij]
        have hdegH_u : (nbr H u).card + Z.card = (nbr G u).card := by
          have hfilt_u : F.filter (fun e => u ∈ e) = Z.image fun z => s(u, z) := by
            ext e; simp only [mem_filter, F, mem_union, mem_image]
            constructor
            · rintro ⟨⟨z, hzZ, rfl⟩ | ⟨q, hqM, rfl⟩, hue⟩
              · exact ⟨z, hzZ, rfl⟩
              · rcases Sym2.mem_iff.mp hue with h1 | h1
                · exact ((hM_not_u q hqM).1 h1.symm).elim
                · exact ((hM_not_u q hqM).2 h1.symm).elim
            · rintro ⟨z, hzZ, rfl⟩; exact ⟨Or.inl ⟨z, hzZ, rfl⟩, by simp⟩
          have hinj : Set.InjOn (fun z => s(u, z)) (Z : Set V) := by
            intro z1 hz1 z2 hz2 hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; rfl; exact (huZ (h1 ▸ hz2)).elim
          have hcard_u : (F.filter fun e => u ∈ e).card = Z.card := by
            rw [hfilt_u, Finset.card_image_of_injOn hinj]
          have := hdegH_loss u; omega
        -- Every vertex of `evenNbr G u` is either in `Z` or is `p.1` for some `p ∈ M`, hence ODD in `H`!
        have hu_ev_touched : ∀ w ∈ evenNbr G u, w ∈ Z ∨ ∃ p ∈ M, w = p.1 := by
          intro w hw
          let T := jComp w
          have hT : T ∈ Comps := mem_image.mpr ⟨w, hw, rfl⟩
          have hwT : w ∈ T := mem_insert_self w _
          have hsp := hchoice_spec T hT
          rcases (hT_props T hT).2 with h1 | ⟨h3, _⟩
          · exact Or.inl (mem_biUnion.mpr ⟨T, hT, by rw [(hsp.2.1 h1).1]; exact hwT⟩)
          · by_cases h3i : (T ∩ evenNbr G u).card = 3
            · exact Or.inl (mem_biUnion.mpr ⟨T, hT, by rw [(hsp.2.2.1 h3i).1]; exact hwT⟩)
            · by_cases hA : adjComp = some T
              · exact Or.inl (mem_biUnion.mpr ⟨T, hT, by rw [(hsp.2.2.2.1 hA).1]; exact mem_inter.mpr ⟨hwT, hw⟩⟩)
              · obtain ⟨a, b, c, hab, hac, hbc, hTeq, hau, hcu, hb2, hZa, hMbc⟩ := hsp.2.2.2.2 h3 h3i hA
                rw [hTeq] at hwT; simp only [mem_insert, mem_singleton] at hwT
                rcases hwT with rfl | rfl | rfl
                · exact Or.inl (mem_biUnion.mpr ⟨T, hT, hZa ▸ mem_singleton_self w⟩)
                · exact Or.inr ⟨(w, c), mem_biUnion.mpr ⟨T, hT, Option.mem_toFinset.mpr hMbc⟩, rfl⟩
                · exact (hcu hw).elim
        have hu_no_evH : evenNbr H u = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          obtain ⟨huw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
          have hwu : w ≠ u := huw.ne.symm
          have hloss := hdegH_loss w
          have hw_not_F : (F.filter fun e => w ∈ e).card = 0 := by
            by_cases hwZ : w ∈ Z
            · rw [(hF_noncent w hwu).1 hwZ, card_singleton] at hloss
              have := (mem_evenActive_iff_bs.mp (hZ_ev w hwZ)).2
              have := (mem_evenActive_iff_bs.mp hwE).2; omega
            · by_cases hwM : ∃ p ∈ M, w = p.1 ∨ w = p.2
              · obtain ⟨p, hpM, hwp⟩ := hwM
                rw [(hF_noncent w hwu).2.1 p hpM hwp, card_singleton] at hloss
                obtain ⟨_, _, _, _, _, _, _, _, _, hp1E, hp2E, _, _, _, _, _⟩ := hM_props p hpM
                have hwE_G : w ∈ evenActive G := by rcases hwp with rfl | rfl; exact hp1E; exact hp2E
                have := (mem_evenActive_iff_bs.mp hwE_G).2
                have := (mem_evenActive_iff_bs.mp hwE).2; omega
              · push Not at hwM; rw [(hF_noncent w hwu).2.2 hwZ hwM, card_empty]
          have hwE_G : w ∈ evenActive G := by
            have := mem_evenActive_iff_bs.mp hwE
            exact mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩
          rcases hu_ev_touched w (mem_evenNbr_iff_bs.mpr ⟨huw.1, hwE_G⟩) with hwZ | ⟨p, hpM, rfl⟩
          · rw [(hF_noncent w hwu).1 hwZ, card_singleton] at hw_not_F; omega
          · rw [(hF_noncent p.1 hwu).2.1 p hpM (Or.inl rfl), card_singleton] at hw_not_F; omega
        have hH_sub : SubcubicEven H := by
          intro x hx
          by_cases hxu : x = u
          · subst hxu; rw [hu_no_evH]; simp
          · have hx_untouched : (F.filter fun e => x ∈ e).card = 0 := by
              have hloss := hdegH_loss x
              by_cases hxZ : x ∈ Z
              · rw [(hF_noncent x hxu).1 hxZ, card_singleton] at hloss
                have := (mem_evenActive_iff_bs.mp (hZ_ev x hxZ)).2
                have := (mem_evenActive_iff_bs.mp hx).2; omega
              · by_cases hxM : ∃ p ∈ M, x = p.1 ∨ x = p.2
                · obtain ⟨p, hpM, hxp⟩ := hxM
                  rw [(hF_noncent x hxu).2.1 p hpM hxp, card_singleton] at hloss
                  obtain ⟨_, _, _, _, _, _, _, _, _, hp1E, hp2E, _, _, _, _, _⟩ := hM_props p hpM
                  have hxE_G : x ∈ evenActive G := by rcases hxp with rfl | rfl; exact hp1E; exact hp2E
                  have := (mem_evenActive_iff_bs.mp hxE_G).2
                  have := (mem_evenActive_iff_bs.mp hx).2; omega
                · push Not at hxM; rw [(hF_noncent x hxu).2.2 hxZ hxM, card_empty]
            have hxG : x ∈ evenActive G := by
              have := hdegH_loss x; have := mem_evenActive_iff_bs.mp hx
              exact mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩
            have hnbr_sub : evenNbr H x ⊆ evenNbr G x := by
              intro y hy
              obtain ⟨hxy, hyE⟩ := mem_evenNbr_iff_bs.mp hy
              have hyu : y ≠ u := fun h => by
                subst h; exact notMem_empty x (hu_no_evH ▸ mem_evenNbr_iff_bs.mpr ⟨hxy.symm, hx⟩)
              have hy_untouched : (F.filter fun e => y ∈ e).card = 0 := by
                have hloss := hdegH_loss y
                by_cases hyZ : y ∈ Z
                · rw [(hF_noncent y hyu).1 hyZ, card_singleton] at hloss
                  have := (mem_evenActive_iff_bs.mp (hZ_ev y hyZ)).2
                  have := (mem_evenActive_iff_bs.mp hyE).2; omega
                · by_cases hyM : ∃ p ∈ M, y = p.1 ∨ y = p.2
                  · obtain ⟨p, hpM, hyp⟩ := hyM
                    rw [(hF_noncent y hyu).2.1 p hpM hyp, card_singleton] at hloss
                    obtain ⟨_, _, _, _, _, _, _, _, _, hp1E, hp2E, _, _, _, _, _⟩ := hM_props p hpM
                    have hyE_G : y ∈ evenActive G := by rcases hyp with rfl | rfl; exact hp1E; exact hp2E
                    have := (mem_evenActive_iff_bs.mp hyE_G).2
                    have := (mem_evenActive_iff_bs.mp hyE).2; omega
                  · push Not at hyM; rw [(hF_noncent y hyu).2.2 hyZ hyM, card_empty]
              have hyG : y ∈ evenActive G := by
                have := hdegH_loss y; have := mem_evenActive_iff_bs.mp hyE
                exact mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩
              exact mem_evenNbr_iff_bs.mpr ⟨hxy.1, hyG⟩
            exact (card_le_card hnbr_sub).trans (hsub x hxG)
        have hF_ne : F.Nonempty := by
          obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
          exact ⟨s(u, z0), mem_union_left _ (mem_image.mpr ⟨z0, hz0, rfl⟩)⟩
        have hH_fl : FloorBound H := by
          apply hClaim3 F hF_ne hF_sub_G hH_sub (some u)
            (fun u' hu' => by
              have hEq : u' = u := Option.some.inj hu'.symm; subst u'
              refine ⟨hu_no_evH, fun w huw huwF => Or.inl ?_⟩
              rcases mem_union.mp huwF with h1 | h2
              · obtain ⟨z, hzZ, hEq⟩ := mem_image.mp h1
                rw [Sym2.eq_iff] at hEq
                rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact hZ_ev z hzZ; exact (huw.ne h1).elim
              · obtain ⟨q, hqM, hEq⟩ := mem_image.mp h2
                rw [Sym2.eq_iff] at hEq
                rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact ((hM_not_u q hqM).1 h1).elim
                · exact ((hM_not_u q hqM).2 h2).elim)
            (fun w hwu => by
              have hwu' : w ≠ u := hwu u rfl
              by_cases hwZ : w ∈ Z
              · rw [(hF_noncent w hwu').1 hwZ, card_singleton]
                exact ⟨le_rfl, fun _ => Or.inl (hZ_ev w hwZ)⟩
              · by_cases hwM : ∃ p ∈ M, w = p.1 ∨ w = p.2
                · obtain ⟨p, hpM, hwp⟩ := hwM
                  rw [(hF_noncent w hwu').2.1 p hpM hwp, card_singleton]
                  obtain ⟨_, _, _, _, _, _, _, _, _, hp1E, hp2E, _, _, _, _, _⟩ := hM_props p hpM
                  exact ⟨le_rfl, fun _ => Or.inl (by rcases hwp with rfl | rfl; exact hp1E; exact hp2E)⟩
                · push Not at hwM
                  rw [(hF_noncent w hwu').2.2 hwZ hwM, card_empty]
                  exact ⟨Nat.zero_le 1, fun h => by omega⟩)
        obtain ⟨P0, hP0, hP0len⟩ := hH_fl
        -- Step 1: Restore `M` via `induced_matching`!
        have hM_miss : ∀ e ∈ M, Miss H P0 e.1 = ∅ := by
          intro e he
          obtain ⟨T, hT, a, hae1, hae2, he12, hTeq, hZa, hMT, he1E, he2E, _, _, _, _, he1u_even⟩ := hM_props e he
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
          have hew : H.Adj e.1 w := (mem_nbr H).mp hnbr
          have hwe1 : w ≠ e.1 := hew.ne.symm
          have hwe2 : w ≠ e.2 := fun h => by subst h; exact hew.2 (mem_union_right _ (mem_image.mpr ⟨e, he, rfl⟩))
          by_cases hwu : w = u
          · subst w
            have he1_in_u : e.1 ∈ evenNbr G u := mem_evenNbr_iff_bs.mpr ⟨hew.1.symm, he1E⟩
            have hZ_ev_card : Z.card % 2 = 0 := he1u_even he1_in_u
            have hu_oddH : (nbr H u).card % 2 = 1 := by omega
            have := deg_odd_imp_ends_pos hP0 hu_oddH; omega
          · have hw_oddH : (nbr H w).card % 2 = 1 := by
              by_cases hwa : w = a
              · subst w
                have haZ : a ∈ Z := mem_biUnion.mpr ⟨T, hT, hZa ▸ mem_singleton_self a⟩
                have hloss := hdegH_loss a
                rw [(hF_noncent a hwu).1 haZ, card_singleton] at hloss
                have := (mem_evenActive_iff_bs.mp (hZ_ev a haZ)).2; omega
              · -- `w ∉ {a, e.1, e.2} = T = jComp e.1`, so `w ∉ evenActive G` (hence originally odd and untouched)!
                have hw_notE : w ∉ evenActive G := by
                  intro hwE
                  have hwin : w ∈ jComp e.1 := mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hew.1, hwE⟩)
                  have hj_eq : jComp e.1 = T := ((hT_props T hT).2.resolve_left (by rw [hTeq, card_insert_of_notMem (by simp [hae1, hae2]), card_pair he12]; omega)).2 e.1 (hTeq ▸ by simp) |>.2.1
                  rw [hj_eq, hTeq] at hwin; simp only [mem_insert, mem_singleton] at hwin
                  rcases hwin with rfl | rfl | rfl; exact hwa rfl; exact hwe1 rfl; exact hwe2 rfl
                have hw_oddG : (nbr G w).card % 2 = 1 := by
                  have hpos : 0 < (nbr G w).card := Finset.card_pos.mpr ⟨e.1, (mem_nbr G).mpr hew.1.symm⟩
                  by_contra h; exact hw_notE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
                have hw_notZ : w ∉ Z := fun h => hw_notE (hZ_ev w h)
                have hw_notM : ∀ q ∈ M, w ≠ q.1 ∧ w ≠ q.2 := fun q hq => by
                  obtain ⟨_, _, _, _, _, _, _, _, _, hq1E, hq2E, _, _, _, _, _⟩ := hM_props q hq
                  exact ⟨fun h => hw_notE (h ▸ hq1E), fun h => hw_notE (h ▸ hq2E)⟩
                have hloss := hdegH_loss w
                rw [(hF_noncent w hwu).2.2 hw_notZ hw_notM, card_empty] at hloss; omega
            have := deg_odd_imp_ends_pos hP0 hw_oddH; omega
        have hM_pos : ∀ e ∈ M, 0 < ends P0 e.2 := by
          intro e he
          obtain ⟨_, _, _, _, _, _, _, _, _, _, he2E, _, _, _, _, _⟩ := hM_props e he
          apply deg_odd_imp_ends_pos hP0
          have hloss := hdegH_loss e.2
          rw [(hF_noncent e.2 (hM_not_u e he).2).2.1 e he (Or.inr rfl), card_singleton] at hloss
          have := (mem_evenActive_iff_bs.mp he2E).2; omega
        have hM_cross : ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → ¬ H.Adj e1.1 e2.2 := by
          intro e1 h1 e2 h2 hne hadj
          obtain ⟨T1, hT1, w1, _, _, h12, hT1eq, _, hM1, he1E, _, _, _, _, _, _⟩ := hM_props e1 h1
          obtain ⟨T2, hT2, _, _, _, _, hT2eq, _, hM2, _, he2E, _, _, _, _, _⟩ := hM_props e2 h2
          have hTne : T1 ≠ T2 := fun hEq => hne (Option.some.inj (hM1.symm.trans (hEq ▸ hM2)))
          have he2_in : e2.2 ∈ jComp e1.1 := mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hadj.1, he2E⟩)
          have hje1 : jComp e1.1 = T1 := by
            rcases (hT_props T1 hT1).2 with hcard1 | ⟨_, hall⟩
            · have hsub2 : ({e1.1, e1.2} : Finset V) ⊆ T1 := by
                rw [hT1eq]; intro x hx; simp at hx ⊢; tauto
              have hge2' := card_le_card hsub2
              rw [card_pair h12] at hge2'; omega
            · exact (hall e1.1 (hT1eq ▸ by simp)).2.1
          rw [hje1] at he2_in
          exact Finset.disjoint_left.mp (hComps_disj T1 hT1 T2 hT2 hTne) he2_in (hT2eq ▸ by simp)
        obtain ⟨P1, hP1, hP1len, hP1ends⟩ := induced_matching hP0 M
          (fun e he => by obtain ⟨_, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _⟩ := hM_props e he; exact hne)
          (fun e he hH => hH.2 (mem_union_right _ (mem_image.mpr ⟨e, he, rfl⟩)))
          hM_pos hM_miss hM_disj_pair hM_cross
        let F1 := addEdges H {s | ∃ e ∈ M, s = s(e.1, e.2)}
        change PathDecomposition F1 P1 at hP1
        have hF1_eq : F1 = deleteStar G u Z := by
          ext x y; simp only [F1, H, addEdges, deleteEdges, deleteStar, F, Finset.mem_coe, mem_union,
            mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨hG, hnot⟩ | ⟨_, e, heM, hEq⟩)
            · exact ⟨hG, fun ⟨z, hzZ, hEq⟩ => hnot (Or.inl ⟨z, hzZ, hEq.symm⟩)⟩
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, heG, _, _, _, _⟩ := hM_props e heM
              have hxyG : G.Adj x y := by
                rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact heG; exact heG.symm
              refine ⟨hxyG, fun ⟨z, hzZ, hEq2⟩ => ?_⟩
              have hEq3 : s(e.1, e.2) = s(u, z) := hEq.symm.trans hEq2
              rw [Sym2.eq_iff] at hEq3
              rcases hEq3 with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (hM_not_u e heM).1 h1
              · exact (hM_not_u e heM).2 h2
          · rintro ⟨hG, hnotZ⟩
            by_cases hex : ∃ e ∈ M, s(x, y) = s(e.1, e.2)
            · obtain ⟨e, heM, hEq⟩ := hex; exact Or.inr ⟨hG.ne, e, heM, hEq⟩
            · refine Or.inl ⟨hG, ?_⟩
              rintro (⟨z, hzZ, hEq⟩ | ⟨e, heM, hEq⟩)
              · exact hnotZ ⟨z, hzZ, hEq.symm⟩
              · exact hex ⟨e, heM, hEq.symm⟩
        rw [hF1_eq] at hP1
        -- Step 2: Apply `half_star` at `u` on `Z` with `A = (Z.card + 1) / 2`!
        let F1' := deleteStar G u Z
        have hfreshZ : FreshStar F1' u Z := ⟨huZ, fun z hz h => h.2 ⟨z, hz, rfl⟩⟩
        have hP1_Z_nbr : ∀ v ∈ Z ∪ nbr F1' u, 0 < ends P1 v := by
          intro v hv
          rcases mem_union.mp hv with hvZ | hvn
          · have hvu : v ≠ u := fun h => huZ (h ▸ hvZ)
            have hnot1 : ¬ ∃ e ∈ M, v = e.1 := fun ⟨e, heM, hEq⟩ => by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1Z, _, _, _⟩ := hM_props e heM
              exact h1Z (hEq ▸ hvZ)
            have hnot2 : ¬ ∃ e ∈ M, v = e.2 := fun ⟨e, heM, hEq⟩ => by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h2Z, _, _⟩ := hM_props e heM
              exact h2Z (hEq ▸ hvZ)
            have h1 := hP1ends v; simp only [hnot1, hnot2, ite_false, add_zero] at h1
            have hv_oddH : (nbr H v).card % 2 = 1 := by
              have hloss := hdegH_loss v
              rw [(hF_noncent v hvu).1 hvZ, card_singleton] at hloss
              have := (mem_evenActive_iff_bs.mp (hZ_ev v hvZ)).2; omega
            have := deg_odd_imp_ends_pos hP0 hv_oddH; omega
          · have huv : F1'.Adj u v := (mem_nbr F1').mp hvn
            have hvu : v ≠ u := huv.ne.symm
            have hvZ : v ∉ Z := fun h => huv.2 ⟨v, h, rfl⟩
            by_cases hvE : v ∈ evenActive G
            · rcases hu_ev_touched v (mem_evenNbr_iff_bs.mpr ⟨huv.1, hvE⟩) with hvZ' | ⟨p, hpM, rfl⟩
              · exact (hvZ hvZ').elim
              · have hnot2 : ¬ ∃ e ∈ M, p.1 = e.2 := fun ⟨e, heM, hEq⟩ => by
                  by_cases hep : e = p
                  · subst hep; obtain ⟨_, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _⟩ := hM_props e heM; exact hne hEq
                  · exact (hM_disj_pair p hpM e heM (Ne.symm hep)).2.1 hEq
                have hex1 : ∃ e ∈ M, p.1 = e.1 := ⟨p, hpM, rfl⟩
                have h1 := hP1ends p.1; simp only [hnot2, hex1, ite_false, ite_true, add_zero] at h1
                omega
            · have hv_oddG : (nbr G v).card % 2 = 1 := by
                have hpos : 0 < (nbr G v).card := Finset.card_pos.mpr ⟨u, (mem_nbr G).mpr huv.1.symm⟩
                by_contra h; exact hvE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
              have hnot1 : ¬ ∃ e ∈ M, v = e.1 := fun ⟨e, heM, hEq⟩ => by
                obtain ⟨_, _, _, _, _, _, _, _, _, h1E, _, _, _, _, _, _⟩ := hM_props e heM
                exact hvE (hEq ▸ h1E)
              have hnot2 : ¬ ∃ e ∈ M, v = e.2 := fun ⟨e, heM, hEq⟩ => by
                obtain ⟨_, _, _, _, _, _, _, _, _, _, h2E, _, _, _, _, _⟩ := hM_props e heM
                exact hvE (hEq ▸ h2E)
              have h1 := hP1ends v; simp only [hnot1, hnot2, ite_false, add_zero] at h1
              have hloss := hdegH_loss v
              rw [(hF_noncent v hvu).2.2 hvZ (fun q hq => ⟨fun h => hnot1 ⟨q, hq, h⟩, fun h => hnot2 ⟨q, hq, h⟩⟩),
                card_empty] at hloss
              have := deg_odd_imp_ends_pos hP0 (v := v) (by omega); omega
        let A := (Z.card + 1) / 2
        let r := Z.card / 2
        obtain ⟨I, P2, hIsub, hIcard, _, hP2, hP2len, hP2ends⟩ :=
          half_star hP1 hfreshZ hP1_Z_nbr A le_rfl none (fun _ h => by cases h)
        let F2 := addStar F1' u I
        have hP2_u_ge : r + 1 ≤ ends P2 u := by
          have hnot1 : ¬ ∃ e ∈ M, u = e.1 := fun ⟨e, heM, hEq⟩ => (hM_not_u e heM).1 hEq.symm
          have hnot2 : ¬ ∃ e ∈ M, u = e.2 := fun ⟨e, heM, hEq⟩ => (hM_not_u e heM).2 hEq.symm
          have h1 := hP1ends u; simp only [hnot1, hnot2, ite_false, add_zero] at h1
          have h2 := hP2ends u
          have huI : u ∉ I := fun h => huZ (hIsub h)
          simp only [huI, ite_false, add_zero, ite_true] at h2
          by_cases hZev : Z.card % 2 = 0
          · have hu_oddH : (nbr H u).card % 2 = 1 := by omega
            have := deg_odd_imp_ends_pos hP0 hu_oddH
            dsimp only [A, r] at h2 ⊢; omega
          · dsimp only [A, r] at h2 ⊢; omega
        -- Step 3: Analyze `Miss F2 P2 z` for every `z ∈ Z \ I`!
        have hMiss_F2_sub : ∀ z ∈ Z \ I, Miss F2 P2 z ⊆ (jComp z).erase z := by
          intro z hz w hw
          obtain ⟨hzZ, hzI⟩ := mem_sdiff.mp hz
          obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
          have hzw : F2.Adj z w := (mem_nbr F2).mp hnbr
          have hzu : z ≠ u := fun h => huZ (h ▸ hzZ)
          have hzwG : G.Adj z w := by
            rcases hzw with hF1' | ⟨_, y, hyI, hEq⟩
            · exact hF1'.1
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact (hzu h1).elim; exact (hzI hyI).elim
          have hwu : w ≠ u := by
            intro h; subst h
            rcases hzw with hF1' | ⟨_, y, hyI, hEq⟩
            · exact hF1'.2 ⟨z, hzZ, Sym2.eq_swap⟩
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨h2, _⟩; exact hzu h1; exact hzI (h2 ▸ hyI)
          have hwE : w ∈ evenActive G := by
            by_contra hw_notE
            have hw_oddG : (nbr G w).card % 2 = 1 := by
              have hpos : 0 < (nbr G w).card := Finset.card_pos.mpr ⟨z, (mem_nbr G).mpr hzwG.symm⟩
              by_contra h; exact hw_notE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
            have hwZ : w ∉ Z := fun h => hw_notE (hZ_ev w h)
            have hwI : w ∉ I := fun h => hwZ (hIsub h)
            have hnot1 : ¬ ∃ e ∈ M, w = e.1 := fun ⟨e, heM, hEq⟩ => by
              obtain ⟨_, _, _, _, _, _, _, _, _, h1E, _, _, _, _, _, _⟩ := hM_props e heM
              exact hw_notE (hEq ▸ h1E)
            have hnot2 : ¬ ∃ e ∈ M, w = e.2 := fun ⟨e, heM, hEq⟩ => by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, h2E, _, _, _, _, _⟩ := hM_props e heM
              exact hw_notE (hEq ▸ h2E)
            have hloss := hdegH_loss w
            rw [(hF_noncent w hwu).2.2 hwZ (fun q hq => ⟨fun h => hnot1 ⟨q, hq, h⟩, fun h => hnot2 ⟨q, hq, h⟩⟩),
              card_empty] at hloss
            have h1 := hP1ends w; simp only [hnot1, hnot2, ite_false, add_zero] at h1
            have h2 := hP2ends w; simp only [hwI, hwu, ite_false, add_zero] at h2
            have := deg_odd_imp_ends_pos hP0 (v := w) (by omega); omega
          exact mem_erase.mpr ⟨hzwG.ne.symm, mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hzwG, hwE⟩)⟩
        have hMiss_F2_le2 : ∀ z ∈ Z \ I, (Miss F2 P2 z).card ≤ 2 := by
          intro z hz
          have hzZ := (mem_sdiff.mp hz).1
          have hle := card_le_card (hMiss_F2_sub z hz)
          rcases hjComp_props z (hZ_ev z hzZ) with h1 | ⟨h3, _⟩
          · rw [card_erase_of_mem (mem_insert_self z _), h1] at hle; omega
          · rw [card_erase_of_mem (mem_insert_self z _), h3] at hle; omega
        -- Pigeonhole: ∃ `z_res ∈ Z \ I` with `(Miss F2 P2 z_res).card ≤ 1`!
        have hex_res : ∃ z_res ∈ Z \ I, (Miss F2 P2 z_res).card ≤ 1 := by
          by_contra hall2
          push Not at hall2
          -- For every `z ∈ Z \ I`, `(Miss F2 P2 z).card = 2`, forcing `jComp z` to be a triangle with
          -- `M_of (jComp z) = none`, and `|(I ∩ jComp z)| ≥ 2` (or `1` if `adjComp = some (jComp z)`),
          -- AND `jComp z ∩ (Z \ I) = {z}`!
          have hT_forced : ∀ z ∈ Z \ I,
              let T := jComp z
              T ∈ Comps ∧ T.card = 3 ∧
              (Z \ I) ∩ T = {z} ∧
              (adjComp = some T → 1 ≤ (I ∩ T).card) ∧
              (adjComp ≠ some T → 2 ≤ (I ∩ T).card) := by
            intro z hz
            obtain ⟨hzZ, hzI⟩ := mem_sdiff.mp hz
            have hge2 := hall2 z hz
            have hsub := hMiss_F2_sub z hz
            have hcard_er : 2 ≤ ((jComp z).erase z).card := by
              have := Nat.lt_of_lt_of_le hge2 (card_le_card hsub); omega
            have hzT_in : z ∈ jComp z := mem_insert_self z _
            have hT : jComp z ∈ Comps := mem_image.mpr ⟨z, hZ_sub_u hzZ, rfl⟩
            rcases hjComp_props z (hZ_ev z hzZ) with h1 | ⟨h3, hall⟩
            · rw [card_erase_of_mem hzT_in, h1] at hcard_er; omega
            · have hMiss_eq : Miss F2 P2 z = (jComp z).erase z :=
                Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hzT_in, h3]; omega)
              -- Every `w ∈ (jComp z).erase z` has `ends P2 w = 0`, so `w ∉ Z \ I` and `w` is NOT `p.1` of any `p ∈ M`!
              have hzero_er : ∀ w ∈ (jComp z).erase z, ends P2 w = 0 := fun w hw => by
                have hwM : w ∈ Miss F2 P2 z := hMiss_eq.symm ▸ hw
                exact (mem_filter.mp hwM).2
              have hnot_ZI : ∀ w ∈ (jComp z).erase z, w ∉ Z \ I := by
                intro w hw hwZI
                obtain ⟨hwZ, hwI⟩ := mem_sdiff.mp hwZI
                have hwu : w ≠ u := fun h => huZ (h ▸ hwZ)
                have h2 := hP2ends w; simp only [hwI, hwu, ite_false, add_zero] at h2
                have hpos := hP1_Z_nbr w (mem_union_left _ hwZ)
                have h0 := hzero_er w hw; omega
              have hinter_eq : (Z \ I) ∩ jComp z = {z} := by
                ext w; simp only [mem_inter, mem_singleton]
                constructor
                · rintro ⟨hwZI, hwT⟩
                  by_contra hwz; exact hnot_ZI w (mem_erase.mpr ⟨hwz, hwT⟩) hwZI
                · rintro rfl; exact ⟨hz, hzT_in⟩
              -- Also `M_of (jComp z) = none` (otherwise `b = p.1 ∈ (jComp z).erase z` has `ends P2 b ≥ 2 > 0`!).
              have hsp := hchoice_spec (jComp z) hT
              by_cases hA : adjComp = some (jComp z)
              · obtain ⟨hZT, hZ2, _⟩ := hsp.2.2.2.1 hA
                have hsub_Z : Z_of (jComp z) ⊆ Z := fun w hw => mem_biUnion.mpr ⟨jComp z, hT, hw⟩
                obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by
                  rw [card_erase_of_mem (hZT ▸ mem_inter.mpr ⟨hzT_in, hZ_sub_u hzZ⟩), hZ2]; omega :
                  0 < ((Z_of (jComp z)).erase z).card)
                obtain ⟨hw1z, hw1ZT⟩ := mem_erase.mp hw1
                have hw1T : w1 ∈ jComp z := (mem_inter.mp (hZT ▸ hw1ZT)).1
                have hw1I : w1 ∈ I := by
                  by_contra hnotI; exact hnot_ZI w1 (mem_erase.mpr ⟨hw1z, hw1T⟩) (mem_sdiff.mpr ⟨hsub_Z hw1ZT, hnotI⟩)
                exact ⟨hT, h3, hinter_eq, fun _ => Finset.card_pos.mpr ⟨w1, mem_inter.mpr ⟨hw1I, hw1T⟩⟩,
                  fun hne => (hne hA).elim⟩
              · by_cases h3i : (jComp z ∩ evenNbr G u).card = 3
                · have hZT := (hsp.2.2.1 h3i).1
                  have hsub_I : (jComp z).erase z ⊆ I ∩ jComp z := by
                    intro w hw; obtain ⟨hwz, hwT⟩ := mem_erase.mp hw
                    have hwZ : w ∈ Z := mem_biUnion.mpr ⟨jComp z, hT, hZT.symm ▸ hwT⟩
                    have hwI : w ∈ I := by
                      by_contra hnotI; exact hnot_ZI w hw (mem_sdiff.mpr ⟨hwZ, hnotI⟩)
                    exact mem_inter.mpr ⟨hwI, hwT⟩
                  have hge2I : 2 ≤ (I ∩ jComp z).card := by
                    have := card_le_card hsub_I; rw [card_erase_of_mem hzT_in, h3] at this; exact this
                  exact ⟨hT, h3, hinter_eq, fun h => (hA h).elim, fun _ => hge2I⟩
                · obtain ⟨a, b, c, hab, hac, hbc, hTeq, _, _, _, hZa, hMbc⟩ := hsp.2.2.2.2 h3 h3i hA
                  have hza : z = a := by
                    obtain ⟨T', hT', hzT'⟩ := mem_biUnion.mp hzZ
                    have hTT' : T' = jComp z := by
                      by_contra hne
                      exact Finset.disjoint_left.mp (hComps_disj T' hT' (jComp z) hT hne)
                        (mem_inter.mp ((hchoice_spec T' hT').1 hzT')).1 hzT_in
                    subst hTT'; exact mem_singleton.mp (hZa ▸ hzT')
                  subst hza
                  have hb_er : b ∈ (jComp z).erase z := mem_erase.mpr ⟨hab.symm, hTeq ▸ by simp⟩
                  have hbM : (b, c) ∈ M := mem_biUnion.mpr ⟨jComp z, hT, Option.mem_toFinset.mpr hMbc⟩
                  have hb_notZ : b ∉ Z := by
                    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1Z, _, _, _⟩ := hM_props (b, c) hbM; exact h1Z
                  have hb_notI : b ∉ I := fun h => hb_notZ (hIsub h)
                  have hbu : b ≠ u := (hM_not_u (b, c) hbM).1
                  have hb_not2 : ¬ ∃ e ∈ M, b = e.2 := fun ⟨e, heM, hEq⟩ => by
                    by_cases hep : e = (b, c)
                    · subst hep; exact hbc hEq
                    · exact (hM_disj_pair (b, c) hbM e heM (Ne.symm hep)).2.1 hEq
                  have h1 := hP1ends b; simp only [hb_not2, ite_false, add_zero] at h1
                  have hex1 : ∃ e ∈ M, b = e.1 := ⟨(b, c), hbM, rfl⟩
                  rw [if_pos hex1] at h1
                  have h2 := hP2ends b; simp only [hb_notI, hbu, ite_false, add_zero] at h2
                  have h0 := hzero_er b hb_er; omega
          -- Sum `|(I ∩ T)|` over `S_rem := (Z \ I).image jComp`!
          let S_rem := (Z \ I).image jComp
          have hS_rem_sub : S_rem ⊆ Comps := fun T hT => by
            obtain ⟨z, hz, rfl⟩ := mem_image.mp hT; exact (hT_forced z hz).1
          have hj_inj : Set.InjOn jComp ((Z \ I : Finset V) : Set V) := by
            intro z1 hz1 z2 hz2 hEq
            have h1 := (hT_forced z1 hz1).2.2.1
            have hz2_in : z2 ∈ (Z \ I) ∩ jComp z1 := mem_inter.mpr ⟨hz2, hEq ▸ mem_insert_self z2 _⟩
            exact (mem_singleton.mp (h1 ▸ hz2_in)).symm
          have hS_rem_card : S_rem.card = r := by
            rw [Finset.card_image_of_injOn hj_inj, Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub, hIcard]
            dsimp only [A, r]; omega
          have hsum_le_I : ∑ T ∈ S_rem, (I ∩ T).card ≤ A := by
            have hdisj_IT : Set.PairwiseDisjoint (S_rem : Set (Finset V)) (fun T => I ∩ T) := by
              intro T1 h1 T2 h2 hne
              exact (hComps_disj T1 (hS_rem_sub h1) T2 (hS_rem_sub h2) hne).mono
                inter_subset_right inter_subset_right
            rw [← Finset.card_biUnion hdisj_IT, ← hIcard]
            exact card_le_card (Finset.biUnion_subset.mpr fun T _ => inter_subset_left)
          by_cases hA_in : ∃ T0 ∈ S_rem, adjComp = some T0
          · obtain ⟨T0, hT0_S, hAT0⟩ := hA_in
            have hZev : Z.card % 2 = 0 := hZ_even_if_two ⟨T0, mem_filter.mpr ⟨(hadj_spec T0 hAT0).1, (hadj_spec T0 hAT0).2.1⟩⟩
            have hsum_ge : 2 * r - 1 ≤ ∑ T ∈ S_rem, (I ∩ T).card := by
              have hsplit := Finset.add_sum_erase S_rem (fun T => (I ∩ T).card) hT0_S
              obtain ⟨z0, hz0, rfl⟩ := mem_image.mp hT0_S
              have h1 := (hT_forced z0 hz0).2.2.2.1 hAT0
              have h2 : 2 * (S_rem.erase (jComp z0)).card ≤ ∑ T ∈ S_rem.erase (jComp z0), (I ∩ T).card := by
                calc 2 * (S_rem.erase (jComp z0)).card = ∑ _T ∈ S_rem.erase (jComp z0), 2 := by simp [mul_comm]
                  _ ≤ ∑ T ∈ S_rem.erase (jComp z0), (I ∩ T).card := Finset.sum_le_sum fun T hT => by
                      obtain ⟨hTne, hTS⟩ := mem_erase.mp hT
                      obtain ⟨z, hz, rfl⟩ := mem_image.mp hTS
                      exact (hT_forced z hz).2.2.2.2 (fun hEq => hTne (Option.some.inj (hEq.symm.trans hAT0)))
              rw [card_erase_of_mem hT0_S, hS_rem_card] at h2
              have hr_pos : 1 ≤ r := by dsimp only [r]; omega
              omega
            have hr1 : r = 1 := by dsimp only [A, r] at hsum_le_I hsum_ge ⊢; omega
            have hZ2 : Z.card = 2 := by dsimp only [r] at hr1; omega
            have hT0_Z2 := (hchoice_spec T0 (hS_rem_sub hT0_S)).2.2.2.1 hAT0 |>.2.1
            have hZ_eq_T0 : Z_of T0 = Z :=
              Finset.eq_of_subset_of_card_le (fun w hw => mem_biUnion.mpr ⟨T0, hS_rem_sub hT0_S, hw⟩) (by omega)
            -- Then no other `T' ∈ Comps` can have nonempty `Z_of T'`, contradicting `2 ≤ Comps.card`!
            obtain ⟨T1, hT1⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem (hS_rem_sub hT0_S)]; omega :
              0 < (Comps.erase T0).card)
            obtain ⟨hT1_ne, hT1_C⟩ := mem_erase.mp hT1
            have hpos1 : 0 < (Z_of T1).card := by
              rw [hZ_of_card T1 hT1_C]; dsimp only [initSpokeCount]; split_ifs <;> omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos1
            have hwZ : w ∈ Z := mem_biUnion.mpr ⟨T1, hT1_C, hw⟩
            exact Finset.disjoint_left.mp (hZ_disj (hS_rem_sub hT0_S) hT1_C hT1_ne.symm) (hZ_eq_T0 ▸ hwZ) hw
          · push Not at hA_in
            have hsum_ge : 2 * r ≤ ∑ T ∈ S_rem, (I ∩ T).card := by
              calc 2 * r = ∑ _T ∈ S_rem, 2 := by rw [← hS_rem_card]; simp [mul_comm]
                _ ≤ ∑ T ∈ S_rem, (I ∩ T).card := Finset.sum_le_sum fun T hT => by
                    obtain ⟨z, hz, rfl⟩ := mem_image.mp hT
                    exact (hT_forced z hz).2.2.2.2 (hA_in (jComp z) hT)
            have hr1 : r = 1 := by dsimp only [A, r] at hsum_le_I hsum_ge ⊢; omega
            have hZ3 : Z.card = 3 := by dsimp only [A, r] at hsum_le_I hsum_ge hr1 ⊢; omega
            obtain ⟨z0, hz0⟩ := Finset.card_pos.mp (by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub, hIcard]; dsimp only [A]; omega :
              0 < (Z \ I).card)
            let T0 := jComp z0
            have hT0_S : T0 ∈ S_rem := mem_image.mpr ⟨z0, hz0, rfl⟩
            have hT0_C : T0 ∈ Comps := hS_rem_sub hT0_S
            have h2I : 2 ≤ (I ∩ T0).card := (hT_forced z0 hz0).2.2.2.2 (hA_in T0 hT0_S)
            have hsub3 : insert z0 (I ∩ T0) ⊆ Z_of T0 := by
              intro w hw; rcases mem_insert.mp hw with rfl | hw'
              · obtain ⟨T', hT', hzT'⟩ := mem_biUnion.mp (mem_sdiff.mp hz0).1
                have hEq : T' = T0 := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hComps_disj T' hT' T0 hT0_C hne)
                    (mem_inter.mp ((hchoice_spec T' hT').1 hzT')).1 (mem_insert_self _ _)
                rw [hEq] at hzT'; exact hzT'
              · obtain ⟨hwI, hwT0⟩ := mem_inter.mp hw'
                obtain ⟨T', hT', hwT'⟩ := mem_biUnion.mp (hIsub hwI)
                have hEq : T' = T0 := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hComps_disj T' hT' T0 hT0_C hne)
                    (mem_inter.mp ((hchoice_spec T' hT').1 hwT')).1 hwT0
                rw [hEq] at hwT'; exact hwT'
            have hcard_T0 : 3 ≤ (Z_of T0).card := by
              have hnot_z0 : z0 ∉ I ∩ T0 := fun h => (mem_sdiff.mp hz0).2 (mem_inter.mp h).1
              have := card_le_card hsub3
              rw [card_insert_of_notMem hnot_z0] at this; omega
            have hZ_eq_T0 : Z_of T0 = Z :=
              Finset.eq_of_subset_of_card_le (fun w hw => mem_biUnion.mpr ⟨T0, hT0_C, hw⟩) (by omega)
            obtain ⟨T1, hT1⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hT0_C]; omega :
              0 < (Comps.erase T0).card)
            obtain ⟨hT1_ne, hT1_C⟩ := mem_erase.mp hT1
            have hpos1 : 0 < (Z_of T1).card := by
              rw [hZ_of_card T1 hT1_C]; dsimp only [initSpokeCount]; split_ifs <;> omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos1
            exact Finset.disjoint_left.mp (hZ_disj hT0_C hT1_C hT1_ne.symm)
              (hZ_eq_T0 ▸ mem_biUnion.mpr ⟨T1, hT1_C, hw⟩) hw
        -- Step 4: Add remaining spokes `(Z \ I).erase z_res` outwards, then `z_res` last!
        obtain ⟨z_res, hz_res_ZI, hMiss_res_le1⟩ := hex_res
        have hout_batch : ∀ (Y : Finset V), Y ⊆ (Z \ I).erase z_res →
            ∃ R : List (List V),
              PathDecomposition (addStar F1' u (I ∪ Y)) R ∧
              R.length = P0.length ∧
              (∀ v : V, v ≠ u → ends P2 v ≤ ends R v) ∧
              ends R u + Y.card = ends P2 u := by
          intro Y
          induction Y using Finset.induction_on with
          | empty =>
            intro _; rw [Finset.union_empty]
            exact ⟨P2, hP2, by omega, fun _ _ => le_rfl, by simp⟩
          | @insert y Y' hyY' ih =>
            intro hYsub
            have hy_mem : y ∈ (Z \ I).erase z_res := hYsub (mem_insert_self y Y')
            obtain ⟨hy_ne_res, hyZI⟩ := mem_erase.mp hy_mem
            obtain ⟨hyZ, hyI⟩ := mem_sdiff.mp hyZI
            have hyu : y ≠ u := fun h => huZ (h ▸ hyZ)
            obtain ⟨R1, hR1, hR1len, hR1_mono, hR1_u⟩ := ih (fun w hw => hYsub (mem_insert_of_mem hw))
            let Fcur := addStar F1' u (I ∪ Y')
            have hy_not_IY' : y ∉ I ∪ Y' := fun h => by
              rcases mem_union.mp h with h1 | h2; exact hyI h1; exact hyY' h2
            have hnadj_yu : ¬ Fcur.Adj y u := by
              rintro (hF1' | ⟨_, w, hw, hEq⟩)
              · exact hF1'.2 ⟨y, hyZ, Sym2.eq_swap⟩
              · rw [Sym2.eq_iff] at hEq
                rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hyu h1; exact hy_not_IY' hw
            have hmiss_y_sub : Miss Fcur R1 y ⊆ Miss F2 P2 y := by
              intro w hw
              obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
              have hyw : Fcur.Adj y w := (mem_nbr Fcur).mp hnbr
              have hyw2 : F2.Adj y w := by
                rcases hyw with hF1' | ⟨_, t, ht, hEq⟩
                · exact Or.inl hF1'
                · rw [Sym2.eq_iff] at hEq
                  rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact (hyu h1).elim; exact (hy_not_IY' ht).elim
              have hwu : w ≠ u := fun h => hnadj_yu (h ▸ hyw)
              have hle := hR1_mono w hwu
              exact mem_filter.mpr ⟨(mem_nbr F2).mpr hyw2, by omega⟩
            have hmiss_y_le2 : (Miss Fcur R1 y).card ≤ 2 :=
              (card_le_card hmiss_y_sub).trans (hMiss_F2_le2 y hyZI)
            have hY'_card : Y'.card + 2 ≤ r := by
              have hsub1 : insert y Y' ⊆ (Z \ I).erase z_res := hYsub
              have hle := card_le_card hsub1
              rw [card_insert_of_notMem hyY', card_erase_of_mem hz_res_ZI, Finset.card_sdiff,
                Finset.inter_eq_left.mpr hIsub, hIcard] at hle
              dsimp only [A, r] at hle ⊢; omega
            change PathDecomposition Fcur R1 at hR1
            obtain ⟨R2, hR2, hR2len, htr⟩ := add_edge_towards hR1 hyu hnadj_yu (by omega)
            have hFeq : addEdges Fcur {s(y, u)} = addStar F1' u (I ∪ insert y Y') := by
              have hsw : s(y, u) = s(u, y) := Sym2.eq_swap
              rw [hsw, addEdges_addStar_insert_bs F1' hyu (I ∪ Y'), Finset.union_insert]
            rw [hFeq] at hR2
            refine ⟨R2, hR2, by omega, fun v hvu => ?_, ?_⟩
            · have h1 := htr v; have h2 := hR1_mono v hvu
              by_cases hvy : v = y
              · subst hvy; simp [hvu] at h1; omega
              · simp [hvu, hvy] at h1; omega
            · have h1 := htr u; simp [hyu.symm] at h1
              rw [card_insert_of_notMem hyY']; omega
        obtain ⟨R3, hR3, hR3len, hR3_mono, hR3_u⟩ := hout_batch ((Z \ I).erase z_res) Subset.rfl
        have hres_Z := (mem_sdiff.mp hz_res_ZI).1
        have hres_I := (mem_sdiff.mp hz_res_ZI).2
        have hres_u : z_res ≠ u := fun h => huZ (h ▸ hres_Z)
        let F3 := addStar F1' u (I ∪ (Z \ I).erase z_res)
        have hres_not_set : z_res ∉ I ∪ (Z \ I).erase z_res := by simp [hres_I]
        have hnadj_res : ¬ F3.Adj z_res u := by
          rintro (hF1' | ⟨_, w, hw, hEq⟩)
          · exact hF1'.2 ⟨z_res, hres_Z, Sym2.eq_swap⟩
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hres_u h1; exact hres_not_set hw
        have hmiss_res_sub : Miss F3 R3 z_res ⊆ Miss F2 P2 z_res := by
          intro w hw
          obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
          have hzw : F3.Adj z_res w := (mem_nbr F3).mp hnbr
          have hzw2 : F2.Adj z_res w := by
            rcases hzw with hF1' | ⟨_, t, ht, hEq⟩
            · exact Or.inl hF1'
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact (hres_u h1).elim; exact (hres_not_set ht).elim
          have hwu : w ≠ u := fun h => hnadj_res (h ▸ hzw)
          have hle := hR3_mono w hwu
          exact mem_filter.mpr ⟨(mem_nbr F2).mpr hzw2, by omega⟩
        have hmiss_res_le1 : (Miss F3 R3 z_res).card ≤ 1 :=
          (card_le_card hmiss_res_sub).trans hMiss_res_le1
        have hR3_u_ge2 : 2 ≤ ends R3 u := by
          have hcard_er : ((Z \ I).erase z_res).card = r - 1 := by
            rw [card_erase_of_mem hz_res_ZI, Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub, hIcard]
            dsimp only [A, r]; omega
          have hr_pos : 1 ≤ r := by dsimp only [r]; omega
          omega
        change PathDecomposition F3 R3 at hR3
        obtain ⟨R4, hR4, hR4len, _⟩ := add_edge_towards hR3 hres_u hnadj_res (by omega)
        have hZ_full : insert z_res (I ∪ (Z \ I).erase z_res) = Z := by
          ext w; simp only [mem_insert, mem_union, mem_erase, mem_sdiff]
          constructor
          · rintro (rfl | hwI | ⟨_, hwZ, _⟩); exact hres_Z; exact hIsub hwI; exact hwZ
          · intro hwZ; by_cases hw : w = z_res
            · exact Or.inl hw
            · by_cases hwI : w ∈ I
              · exact Or.inr (Or.inl hwI)
              · exact Or.inr (Or.inr ⟨hw, hwZ, hwI⟩)
        have hG_eq : addEdges F3 {s(z_res, u)} = G := by
          have hsw : s(z_res, u) = s(u, z_res) := Sym2.eq_swap
          rw [hsw, addEdges_addStar_insert_bs F1' hres_u _, hZ_full]
          ext x y; simp only [addStar, F1', deleteStar]
          exact ⟨fun h => by
            rcases h with ⟨hG, _⟩ | ⟨_, w, hwZ, hEq⟩; exact hG
            have huw := (mem_evenNbr_iff_bs.mp (hZ_sub_u hwZ)).1
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huw; exact huw.symm,
            fun hxy => by
              by_cases hex : ∃ w ∈ Z, s(x, y) = s(u, w)
              · obtain ⟨w, hwZ, hEq⟩ := hex; exact Or.inr ⟨hxy.ne, w, hwZ, hEq⟩
              · exact Or.inl ⟨hxy, fun h => hex h⟩⟩
        rw [hG_eq] at hR4
        have hact_le : NonIsolatedCount H ≤ NonIsolatedCount G := by
          refine card_le_card fun v hv => ?_
          obtain ⟨w, hw⟩ := (mem_active_iff H).mp hv; exact (mem_active_iff G).mpr ⟨w, hw.1⟩
        exact hnoFloor ⟨R4, hR4, by omega⟩
      -- Consequences of Claims 2, 4, 5: EVERY component of `J` is a triangle, and `evenActive G` is nonempty!
      have hJ_all_tri : ∀ a ∈ evenActive G, (evenNbr G a).card = 2 ∧
          ∀ b ∈ evenNbr G a, ∀ c ∈ evenNbr G a, b ≠ c → G.Adj b c := by
        intro a ha
        rcases hClaim4_deg a ha with h0 | h2
        · -- `a` is isolated in `J`, so any neighbor `u` of `a` is odd and has `evenNbr G u = {a}`, violating Claim 2!
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (mem_evenActive_iff_bs.mp ha).1
          have hau : G.Adj a u := (mem_nbr G).mp hu
          have hu_odd : (nbr G u).card % 2 = 1 := by
            by_contra hev
            have hu_pos : 0 < (nbr G u).card := Finset.card_pos.mpr ⟨a, (mem_nbr G).mpr hau.symm⟩
            have := Finset.card_pos.mpr ⟨u, mem_evenNbr_iff_bs.mpr ⟨hau, mem_evenActive_iff_bs.mpr ⟨hu_pos, by omega⟩⟩⟩
            omega
          have ha_in_u : a ∈ evenNbr G u := mem_evenNbr_iff_bs.mpr ⟨hau.symm, ha⟩
          have h1 := hClaim5 u hu_odd
          have hEq_u : evenNbr G u = {a} := by
            ext w; simp only [mem_singleton]
            constructor
            · intro hw
              have hja_in : jComp a ∈ (evenNbr G u).image jComp := mem_image.mpr ⟨a, ha_in_u, rfl⟩
              have hjw_in : jComp w ∈ (evenNbr G u).image jComp := mem_image.mpr ⟨w, hw, rfl⟩
              have hcard1 : ((evenNbr G u).image jComp).card = 1 := by
                have hpos := Finset.card_pos.mpr ⟨jComp a, hja_in⟩; omega
              obtain ⟨T0, hT0⟩ := Finset.card_eq_one.mp hcard1
              have hjeq : jComp w = jComp a :=
                (mem_singleton.mp (hT0 ▸ hjw_in)).trans (mem_singleton.mp (hT0 ▸ hja_in)).symm
              have hja_sing : jComp a = {a} := by dsimp only [jComp]; rw [Finset.card_eq_zero.mp h0]; rfl
              exact mem_singleton.mp (hja_sing ▸ hjeq ▸ mem_insert_self w _)
            · rintro rfl; exact ha_in_u
          exact (hClaim2 u (by rw [hEq_u, card_singleton])).elim
        · exact ⟨h2, hClaim4_tri a ha h2⟩
      have heven_ne : (evenActive G).Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        obtain ⟨P, hP, hPlen⟩ := independent_even G (fun x hx => by rw [hEmp] at hx; exact (notMem_empty x hx).elim)
        exact hnoFloor ⟨P, hP, hPlen⟩
      -- Helper for `L(u)` (used in Claims 6, 7, and 10!):
      -- For any odd vertex `u` with `(evenNbr G u).Nonempty`, `u` meets a unique triangle `T = {a, b, c}` in `{a, b}` or `{a, b, c}`,
      -- giving edge set `L_u ⊆ G.edgeSet` (size 2 or 3) touching `{u, a, b, c}` with exact degree drops!
      have hLu_exists : ∀ u : V, (nbr G u).card % 2 = 1 → (evenNbr G u).Nonempty →
          ∃ (a b c : V) (Lu : Finset (Sym2 V)),
            a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧
            jComp a = {a, b, c} ∧ a ∈ evenActive G ∧ b ∈ evenActive G ∧ c ∈ evenActive G ∧
            G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
            G.Adj u a ∧ G.Adj u b ∧
            (∀ w ∈ evenNbr G u, w ∈ ({a, b, c} : Finset V)) ∧
            (∀ e ∈ Lu, e ∈ G.edgeSet) ∧
            ((¬ G.Adj u c ∧ Lu = {s(u, a), s(b, c)}) ∨
             (G.Adj u c ∧ Lu = {s(u, a), s(u, b), s(u, c)})) := by
        intro u hu_odd ⟨a0, ha0⟩
        have hge2 : 2 ≤ (evenNbr G u).card := by
          have hpos := Finset.card_pos.mpr ⟨a0, ha0⟩; have := hClaim2 u; omega
        have h1 := hClaim5 u hu_odd
        have hsubT : evenNbr G u ⊆ jComp a0 := by
          intro w hw
          have hcard1 : ((evenNbr G u).image jComp).card = 1 := by
            have := Finset.card_pos.mpr ⟨jComp a0, mem_image.mpr ⟨a0, ha0, rfl⟩⟩; omega
          obtain ⟨T0, hT0⟩ := Finset.card_eq_one.mp hcard1
          have hjeq : jComp w = jComp a0 :=
            (mem_singleton.mp (hT0 ▸ mem_image.mpr ⟨w, hw, rfl⟩)).trans
              (mem_singleton.mp (hT0 ▸ mem_image.mpr ⟨a0, ha0, rfl⟩)).symm
          exact hjeq ▸ mem_insert_self w _
        have ha0E : a0 ∈ evenActive G := (mem_evenNbr_iff_bs.mp ha0).2
        have htri := hjComp_props a0 ha0E |>.resolve_left (by
          have := (hJ_all_tri a0 ha0E).1; dsimp only [jComp]
          rw [card_insert_of_notMem (fun h => ((mem_evenNbr_iff_bs.mp h).1).ne rfl), this]; omega)
        obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha0]; omega : 0 < ((evenNbr G u).erase a0).card)
        obtain ⟨hb0a0, hb0u⟩ := mem_erase.mp hb0
        have hb0T : b0 ∈ jComp a0 := hsubT hb0u
        have hrem1 : (((jComp a0).erase a0).erase b0).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hb0a0, hb0T⟩), card_erase_of_mem (mem_insert_self a0 _), htri.1]
        obtain ⟨c0, hc0_eq⟩ := Finset.card_eq_one.mp hrem1
        obtain ⟨hc0b0, hc0_er⟩ := mem_erase.mp (hc0_eq ▸ mem_singleton_self c0)
        obtain ⟨hc0a0, hc0T⟩ := mem_erase.mp hc0_er
        have hTeq : jComp a0 = {a0, b0, c0} := by
          have h1 : (jComp a0).erase a0 = {b0, c0} := by
            calc (jComp a0).erase a0 = insert b0 (((jComp a0).erase a0).erase b0) :=
                  (Finset.insert_erase (mem_erase.mpr ⟨hb0a0, hb0T⟩)).symm
              _ = {b0, c0} := by rw [hc0_eq]
          calc jComp a0 = insert a0 ((jComp a0).erase a0) :=
                (Finset.insert_erase (mem_insert_self a0 _)).symm
            _ = {a0, b0, c0} := by rw [h1]
        have hb0E : b0 ∈ evenActive G := (htri.2 b0 hb0T).1
        have hc0E : c0 ∈ evenActive G := (htri.2 c0 hc0T).1
        have hab0 : G.Adj a0 b0 := (htri.2 a0 (mem_insert_self a0 _)).2.2 b0 hb0T hb0a0.symm
        have hac0 : G.Adj a0 c0 := (htri.2 a0 (mem_insert_self a0 _)).2.2 c0 hc0T hc0a0.symm
        have hbc0 : G.Adj b0 c0 := (htri.2 b0 hb0T).2.2 c0 hc0T hc0b0.symm
        have hua0 : G.Adj u a0 := (mem_evenNbr_iff_bs.mp ha0).1
        have hub0 : G.Adj u b0 := (mem_evenNbr_iff_bs.mp hb0u).1
        have huc0_ne : u ≠ c0 := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hc0E).2; omega
        by_cases huc0 : G.Adj u c0
        · refine ⟨a0, b0, c0, {s(u, a0), s(u, b0), s(u, c0)}, hb0a0.symm, hc0a0.symm, hc0b0.symm,
            hua0.ne, hub0.ne, huc0_ne, hTeq, ha0E, hb0E, hc0E, hab0, hac0, hbc0, hua0, hub0,
            fun w hw => hTeq ▸ hsubT hw, fun e he => by
              simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl; exact hua0; exact hub0; exact huc0,
            Or.inr ⟨huc0, rfl⟩⟩
        · refine ⟨a0, b0, c0, {s(u, a0), s(b0, c0)}, hb0a0.symm, hc0a0.symm, hc0b0.symm,
            hua0.ne, hub0.ne, huc0_ne, hTeq, ha0E, hb0E, hc0E, hab0, hac0, hbc0, hua0, hub0,
            fun w hw => hTeq ▸ hsubT hw, fun e he => by
              simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl; exact hua0; exact hbc0,
            Or.inl ⟨huc0, rfl⟩⟩
      -- Common local restoration of `L(u)`!
      have hLu_restore : ∀ (F : SimpleGraph V) (P : List (List V)) (u a b c : V) (Lu : Finset (Sym2 V)),
          PathDecomposition F P →
          a ≠ b → a ≠ c → b ≠ c → u ≠ a → u ≠ b → u ≠ c →
          ((¬ F.Adj u c ∧ Lu = {s(u, a), s(b, c)}) ∨ Lu = {s(u, a), s(u, b), s(u, c)}) →
          (∀ e ∈ Lu, e ∉ F.edgeSet) →
          0 < ends P u → 0 < ends P a → 0 < ends P b → 0 < ends P c →
          (∀ x ∈ ({u, a, b, c} : Finset V), ∀ w : V, F.Adj x w → w ∉ ({u, a, b, c} : Finset V) → 0 < ends P w) →
          ∃ R : List (List V),
            PathDecomposition (addEdges F (Lu : Set (Sym2 V))) R ∧
            R.length = P.length ∧
            ends R u = ends P u + 1 ∧
            (∀ w : V, w ∉ ({u, a, b, c} : Finset V) → ends R w = ends P w) := by
        intro F P u a b c Lu hP hab hac hbc hua hub huc hLu_cases hmiss_e hPu hPa hPb hPc hout
        rcases hLu_cases with ⟨hnuc, rfl⟩ | rfl
        · -- `Lu = {s(u, a), s(b, c)}`: add `bc` towards `b`, then `ua` towards `u`!
          have hmiss_b : (Miss F P b).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
            obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
            have hbw : F.Adj b w := (mem_nbr F).mp hnbr
            by_cases hw4 : w ∈ ({u, a, b, c} : Finset V)
            · simp only [mem_insert, mem_singleton] at hw4
              rcases hw4 with rfl | rfl | rfl | rfl <;> omega
            · have := hout b (by simp) w hbw hw4; omega
          have hnadj_bc : ¬ F.Adj b c := hmiss_e s(b, c) (by simp)
          obtain ⟨P1, hP1, hP1len, htr1⟩ := add_edge_towards hP hbc hnadj_bc (by omega)
          let F1 := addEdges F {s(b, c)}
          change PathDecomposition F1 P1 at hP1
          have hmiss_u : (Miss F1 P1 u).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
            obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
            have huw : F1.Adj u w := (mem_nbr F1).mp hnbr
            have huwF : F.Adj u w := by
              rcases huw with hF | ⟨_, hEq⟩; exact hF
              simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hub h1).elim; exact (huc h1).elim
            have hwc : w ≠ c := fun h => hnuc (h ▸ huwF)
            by_cases hwb : w = b
            · rw [hwb] at h0; have h1 := htr1 b; simp [hbc] at h1; omega
            · have h1 := htr1 w; simp [hwc, hwb] at h1
              by_cases hw4 : w ∈ ({u, a, b, c} : Finset V)
              · simp only [mem_insert, mem_singleton] at hw4
                rcases hw4 with rfl | rfl | rfl | rfl <;> omega
              · have := hout u (by simp) w huwF hw4; omega
          have hPa1 : 0 < ends P1 a := by have := htr1 a; simp [hac, hab] at this; omega
          have hnadj_ua : ¬ F1.Adj u a := by
            rintro (hF | ⟨_, hEq⟩); exact hmiss_e s(u, a) (by simp) hF
            simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hub h1; exact huc h1
          obtain ⟨P2, hP2, hP2len, htr2⟩ := add_edge_towards hP1 hua hnadj_ua (by omega)
          have hFeq : addEdges F1 {s(u, a)} = addEdges F (({s(u, a), s(b, c)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
            ext x y; simp only [F1, addEdges, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff]
            tauto
          rw [hFeq] at hP2
          refine ⟨P2, hP2, by omega, ?_, fun w hw => ?_⟩
          · have h1 := htr1 u; simp [huc, hub] at h1
            have h2 := htr2 u; simp [hua] at h2; omega
          · simp only [mem_insert, mem_singleton, not_or] at hw
            have h1 := htr1 w; simp [hw.2.2.2, hw.2.2.1] at h1
            have h2 := htr2 w; simp [hw.2.1, hw.1] at h2; omega
        · -- `Lu = {s(u, a), s(u, b), s(u, c)}`: `triple_add` directly!
          let Z : Finset V := {a, b, c}
          have hZ3 : Z.card = 3 := by dsimp only [Z]; rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
          have hfreshZ : FreshStar F u Z := by
            refine ⟨by simp [Z, hua, hub, huc], fun z hz => ?_⟩
            simp only [Z, mem_insert, mem_singleton] at hz
            rcases hz with hza | hzb | hzc
            · rw [hza]; exact hmiss_e s(u, a) (by simp)
            · rw [hzb]; exact hmiss_e s(u, b) (by simp)
            · rw [hzc]; exact hmiss_e s(u, c) (by simp)
          have hendsZ : ∀ v ∈ Z ∪ nbr F u, 0 < ends P v := by
            intro v hv; rcases mem_union.mp hv with hvZ | hvn
            · simp only [Z, mem_insert, mem_singleton] at hvZ
              rcases hvZ with rfl | rfl | rfl <;> assumption
            · have huv : F.Adj u v := (mem_nbr F).mp hvn
              by_cases hv4 : v ∈ ({u, a, b, c} : Finset V)
              · simp only [mem_insert, mem_singleton] at hv4
                rcases hv4 with rfl | rfl | rfl | rfl <;> omega
              · exact hout u (by simp) v huv hv4
          have hZ_miss : ∀ z ∈ Z, ((nbr F z).filter fun w => w ∉ Z ∧ ends P w = 0).card = 0 := by
            intro z hz
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
            obtain ⟨hnbr, hwZ, h0⟩ := mem_filter.mp hw
            have hzw : F.Adj z w := (mem_nbr F).mp hnbr
            have hz4 : z ∈ ({u, a, b, c} : Finset V) := mem_insert_of_mem hz
            by_cases hwu : w = u
            · subst hwu; omega
            · have hw4 : w ∉ ({u, a, b, c} : Finset V) := by
                simp only [mem_insert, not_or]; exact ⟨hwu, by simpa [Z] using hwZ⟩
              have := hout z hz4 w hzw hw4; omega
          obtain ⟨R, hR, hRlen, hRu, hRoth⟩ := triple_add hP hfreshZ hZ3 hPu hendsZ hZ_miss
          have hFeq : addStar F u Z = addEdges F (({s(u, a), s(u, b), s(u, c)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
            ext x y; simp only [addStar, addEdges, Z, Finset.coe_insert, Finset.coe_singleton,
              Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, mem_insert, mem_singleton]
            constructor
            · rintro (hF | ⟨hne, w, rfl | rfl | rfl, hEq⟩)
              · exact Or.inl hF
              · exact Or.inr ⟨hne, Or.inl hEq⟩
              · exact Or.inr ⟨hne, Or.inr (Or.inl hEq)⟩
              · exact Or.inr ⟨hne, Or.inr (Or.inr hEq)⟩
            · rintro (hF | ⟨hne, h1 | h2 | h3⟩)
              · exact Or.inl hF
              · exact Or.inr ⟨hne, a, Or.inl rfl, h1⟩
              · exact Or.inr ⟨hne, b, Or.inr (Or.inl rfl), h2⟩
              · exact Or.inr ⟨hne, c, Or.inr (Or.inr rfl), h3⟩
          rw [hFeq] at hR
          exact ⟨R, hR, hRlen, hRu, fun w hw => hRoth w (fun h => hw (by simp [h])) (fun h => hw (mem_insert_of_mem h))⟩
      -- **Claims 6 & 7 (unified):** No odd vertex `u` with `(evenNbr G u).Nonempty` is adjacent to a free odd vertex `v`!
      have hClaim67 : ∀ u v : V, (nbr G u).card % 2 = 1 → (evenNbr G u).Nonempty →
          G.Adj u v → (nbr G v).card % 2 = 1 → evenNbr G v = ∅ → False := by
        intro u v hu_odd hu_ev huv hv_odd hv_free
        obtain ⟨a, b, c, Lu, hab, hac, hbc, hua, hub, huc, hTeq, haE, hbE, hcE,
          habG, hacG, hbcG, huaG, hubG, hu_subT, hLu_G, hLu_cases⟩ := hLu_exists u hu_odd hu_ev
        have hv_not4 : v ∉ ({u, a, b, c} : Finset V) := by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨huv.ne.symm, fun h => by subst h; have := (mem_evenActive_iff_bs.mp haE).2; omega,
            fun h => by subst h; have := (mem_evenActive_iff_bs.mp hbE).2; omega,
            fun h => by subst h; have := (mem_evenActive_iff_bs.mp hcE).2; omega⟩
        have hv_ne_u : v ≠ u := fun h => hv_not4 (by simp [h])
        have hv_ne_a : v ≠ a := fun h => hv_not4 (by simp [h])
        have hv_ne_b : v ≠ b := fun h => hv_not4 (by simp [h])
        have hv_ne_c : v ≠ c := fun h => hv_not4 (by simp [h])
        let F := insert s(u, v) Lu
        let H := deleteEdges G (F : Set (Sym2 V))
        have hF_G : ∀ e ∈ F, e ∈ G.edgeSet := fun e he => by
          rcases mem_insert.mp he with rfl | heL; exact huv; exact hLu_G e heL
        have hdegH_loss : ∀ w : V, (nbr G w).card = (nbr H w).card + (F.filter fun e => w ∈ e).card := by
          intro w
          have hpart : nbr G w = nbr H w ∪ (nbr G w).filter (fun z => s(w, z) ∈ F) := by
            ext z; simp only [mem_union, mem_filter, mem_nbr, H, deleteEdges, Finset.mem_coe]
            by_cases hz : s(w, z) ∈ F <;> simp [hz]
          have hdisj : Disjoint (nbr H w) ((nbr G w).filter fun z => s(w, z) ∈ F) := by
            rw [Finset.disjoint_left]; intro z h1 h2; exact ((mem_nbr H).mp h1).2 (mem_filter.mp h2).2
          have hbij : ((nbr G w).filter fun z => s(w, z) ∈ F).card = (F.filter fun e => w ∈ e).card := by
            refine Finset.card_bij (fun z _ => s(w, z)) (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).2, by simp⟩)
              (fun z1 hz1 z2 hz2 hEq => by
                rw [Sym2.eq_iff] at hEq
                rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; rfl; exact (((mem_nbr G).mp (mem_filter.mp hz2).1).ne h1).elim)
              (fun e he => by
                obtain ⟨heF, hwe⟩ := mem_filter.mp he; rcases sym2_exists_eq e with ⟨x, y, rfl⟩
                have hxy := hF_G _ heF
                rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact ⟨y, mem_filter.mpr ⟨(mem_nbr G).mpr hxy, heF⟩, rfl⟩
                · exact ⟨x, mem_filter.mpr ⟨(mem_nbr G).mpr hxy.symm, by rw [Sym2.eq_swap]; exact heF⟩, Sym2.eq_swap⟩)
          rw [hpart, Finset.card_union_of_disjoint hdisj, hbij]
        have hF_cnt : ∀ w : V,
            (w = u → (F.filter fun e => w ∈ e).card % 2 = 0) ∧
            (w ∈ ({v, a, b, c} : Finset V) → (F.filter fun e => w ∈ e).card = 1) ∧
            (w ∉ ({u, v, a, b, c} : Finset V) → (F.filter fun e => w ∈ e).card = 0) := by
          intro w
          rcases hLu_cases with ⟨_, hLu_eq⟩ | ⟨_, hLu_eq⟩
          · have hF_eq : F = {s(u, v), s(u, a), s(b, c)} := by simp [F, hLu_eq]
            refine ⟨fun hwu => ?_, fun hw4 => ?_, fun hw5 => ?_⟩
            · rw [hwu]
              have hf : F.filter (fun e => u ∈ e) = {s(u, v), s(u, a)} := by
                ext e; simp only [mem_filter, hF_eq, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl, hue⟩; exact Or.inl rfl; exact Or.inr rfl
                  rcases Sym2.mem_iff.mp hue with h1 | h1; exact (hub h1).elim; exact (huc h1).elim
                · rintro (rfl | rfl) <;> simp
              rw [hf, card_pair (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exact hv_ne_a h1; exact hua h1)]
            · simp only [mem_insert, mem_singleton] at hw4
              rcases hw4 with hwv | hwa | hwb | hwc
              · rw [hwv]
                have hf : F.filter (fun e => v ∈ e) = {s(u, v)} := by
                  ext e; simp only [mem_filter, hF_eq, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, hve⟩; rfl
                    rcases Sym2.mem_iff.mp hve with h | h; exact (hv_ne_u h).elim; exact (hv_ne_a h).elim
                    rcases Sym2.mem_iff.mp hve with h | h; exact (hv_ne_b h).elim; exact (hv_ne_c h).elim
                  · rintro rfl; simp
                rw [hf, card_singleton]
              · rw [hwa]
                have hf : F.filter (fun e => a ∈ e) = {s(u, a)} := by
                  ext e; simp only [mem_filter, hF_eq, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, hae⟩
                    rcases Sym2.mem_iff.mp hae with h | h; exact (hua h.symm).elim; exact (hv_ne_a h.symm).elim
                    rfl
                    rcases Sym2.mem_iff.mp hae with h | h; exact (hab h).elim; exact (hac h).elim
                  · rintro rfl; simp
                rw [hf, card_singleton]
              · rw [hwb]
                have hf : F.filter (fun e => b ∈ e) = {s(b, c)} := by
                  ext e; simp only [mem_filter, hF_eq, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, hbe⟩
                    rcases Sym2.mem_iff.mp hbe with h | h; exact (hub h.symm).elim; exact (hv_ne_b h.symm).elim
                    rcases Sym2.mem_iff.mp hbe with h | h; exact (hub h.symm).elim; exact (hab h.symm).elim
                    rfl
                  · rintro rfl; simp
                rw [hf, card_singleton]
              · rw [hwc]
                have hf : F.filter (fun e => c ∈ e) = {s(b, c)} := by
                  ext e; simp only [mem_filter, hF_eq, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, hce⟩
                    rcases Sym2.mem_iff.mp hce with h | h; exact (huc h.symm).elim; exact (hv_ne_c h.symm).elim
                    rcases Sym2.mem_iff.mp hce with h | h; exact (huc h.symm).elim; exact (hac h.symm).elim
                    rfl
                  · rintro rfl; simp
                rw [hf, card_singleton]
            · simp only [mem_insert, mem_singleton, not_or] at hw5
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
              obtain ⟨heF, hwe⟩ := mem_filter.mp he
              rw [hF_eq] at heF; simp only [mem_insert, mem_singleton] at heF
              rcases heF with rfl | rfl | rfl
              · rcases Sym2.mem_iff.mp hwe with rfl | rfl; exact hw5.1 rfl; exact hw5.2.1 rfl
              · rcases Sym2.mem_iff.mp hwe with rfl | rfl; exact hw5.1 rfl; exact hw5.2.2.1 rfl
              · rcases Sym2.mem_iff.mp hwe with rfl | rfl; exact hw5.2.2.2.1 rfl; exact hw5.2.2.2.2 rfl
          · have hF_eq : F = {s(u, v), s(u, a), s(u, b), s(u, c)} := by simp [F, hLu_eq]
            refine ⟨fun hwu => ?_, fun hw4 => ?_, fun hw5 => ?_⟩
            · rw [hwu]
              have hf : F.filter (fun e => u ∈ e) = F :=
                Finset.filter_true_of_mem fun e he => by
                  rw [hF_eq] at he; simp only [mem_insert, mem_singleton] at he
                  rcases he with rfl | rfl | rfl | rfl <;> simp
              rw [hf, hF_eq]
              have hne1 : s(u, v) ∉ ({s(u, a), s(u, b), s(u, c)} : Finset (Sym2 V)) := by
                simp only [mem_insert, mem_singleton, Sym2.eq_iff, not_or]
                exact ⟨by push Not; exact ⟨fun _ => hv_ne_a, fun h => (hua h).elim⟩,
                  by push Not; exact ⟨fun _ => hv_ne_b, fun h => (hub h).elim⟩,
                  by push Not; exact ⟨fun _ => hv_ne_c, fun h => (huc h).elim⟩⟩
              have hne2 : s(u, a) ∉ ({s(u, b), s(u, c)} : Finset (Sym2 V)) := by
                simp only [mem_insert, mem_singleton, Sym2.eq_iff, not_or]
                exact ⟨by push Not; exact ⟨fun _ => hab, fun h => (hub h).elim⟩,
                  by push Not; exact ⟨fun _ => hac, fun h => (huc h).elim⟩⟩
              have hne3 : s(u, b) ≠ s(u, c) := by
                intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exact hbc h1; exact huc h1
              rw [card_insert_of_notMem hne1, card_insert_of_notMem hne2, card_pair hne3]
            · simp only [mem_insert, mem_singleton] at hw4
              rcases hw4 with hwv | hwa | hwb | hwc
              · rw [hwv]
                have hf : F.filter (fun e => v ∈ e) = {s(u, v)} := by
                  ext e; simp only [mem_filter, hF_eq, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, hve⟩; rfl
                    rcases Sym2.mem_iff.mp hve with h | h; exact (hv_ne_u h).elim; exact (hv_ne_a h).elim
                    rcases Sym2.mem_iff.mp hve with h | h; exact (hv_ne_u h).elim; exact (hv_ne_b h).elim
                    rcases Sym2.mem_iff.mp hve with h | h; exact (hv_ne_u h).elim; exact (hv_ne_c h).elim
                  · rintro rfl; simp
                rw [hf, card_singleton]
              · rw [hwa]
                have hf : F.filter (fun e => a ∈ e) = {s(u, a)} := by
                  ext e; simp only [mem_filter, hF_eq, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, hae⟩
                    rcases Sym2.mem_iff.mp hae with h | h; exact (hua h.symm).elim; exact (hv_ne_a h.symm).elim
                    rfl
                    rcases Sym2.mem_iff.mp hae with h | h; exact (hua h.symm).elim; exact (hab h).elim
                    rcases Sym2.mem_iff.mp hae with h | h; exact (hua h.symm).elim; exact (hac h).elim
                  · rintro rfl; simp
                rw [hf, card_singleton]
              · rw [hwb]
                have hf : F.filter (fun e => b ∈ e) = {s(u, b)} := by
                  ext e; simp only [mem_filter, hF_eq, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, hbe⟩
                    rcases Sym2.mem_iff.mp hbe with h | h; exact (hub h.symm).elim; exact (hv_ne_b h.symm).elim
                    rcases Sym2.mem_iff.mp hbe with h | h; exact (hub h.symm).elim; exact (hab h.symm).elim
                    rfl
                    rcases Sym2.mem_iff.mp hbe with h | h; exact (hub h.symm).elim; exact (hbc h).elim
                  · rintro rfl; simp
                rw [hf, card_singleton]
              · rw [hwc]
                have hf : F.filter (fun e => c ∈ e) = {s(u, c)} := by
                  ext e; simp only [mem_filter, hF_eq, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, hce⟩
                    rcases Sym2.mem_iff.mp hce with h | h; exact (huc h.symm).elim; exact (hv_ne_c h.symm).elim
                    rcases Sym2.mem_iff.mp hce with h | h; exact (huc h.symm).elim; exact (hac h.symm).elim
                    rcases Sym2.mem_iff.mp hce with h | h; exact (huc h.symm).elim; exact (hbc h.symm).elim
                    rfl
                  · rintro rfl; simp
                rw [hf, card_singleton]
            · simp only [mem_insert, mem_singleton, not_or] at hw5
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
              obtain ⟨heF, hwe⟩ := mem_filter.mp he
              rw [hF_eq] at heF; simp only [mem_insert, mem_singleton] at heF
              rcases heF with rfl | rfl | rfl | rfl
              · rcases Sym2.mem_iff.mp hwe with rfl | rfl; exact hw5.1 rfl; exact hw5.2.1 rfl
              · rcases Sym2.mem_iff.mp hwe with rfl | rfl; exact hw5.1 rfl; exact hw5.2.2.1 rfl
              · rcases Sym2.mem_iff.mp hwe with rfl | rfl; exact hw5.1 rfl; exact hw5.2.2.2.1 rfl
              · rcases Sym2.mem_iff.mp hwe with rfl | rfl; exact hw5.1 rfl; exact hw5.2.2.2.2 rfl
        have hH_odd_uabc : ∀ x ∈ ({u, a, b, c} : Finset V), (nbr H x).card % 2 = 1 := by
          intro x hx; have hloss := hdegH_loss x
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with h | h | h | h
          · rw [h] at hloss ⊢; have := (hF_cnt u).1 rfl; omega
          · rw [h] at hloss ⊢; have := (hF_cnt a).2.1 (by simp); have := (mem_evenActive_iff_bs.mp haE).2; omega
          · rw [h] at hloss ⊢; have := (hF_cnt b).2.1 (by simp); have := (mem_evenActive_iff_bs.mp hbE).2; omega
          · rw [h] at hloss ⊢; have := (hF_cnt c).2.1 (by simp); have := (mem_evenActive_iff_bs.mp hcE).2; omega
        have hu_no_evH : evenNbr H u = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          obtain ⟨huw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
          by_cases hwv : w = v
          · subst hwv; exact huw.2 (mem_insert_self s(u, w) Lu)
          · by_cases hw4 : w ∈ ({u, a, b, c} : Finset V)
            · have := hH_odd_uabc w hw4; have := (mem_evenActive_iff_bs.mp hwE).2; omega
            · have hw5 : w ∉ ({u, v, a, b, c} : Finset V) := by
                simp only [mem_insert, mem_singleton, not_or] at hw4 ⊢
                exact ⟨hw4.1, hwv, hw4.2⟩
              have hloss := hdegH_loss w; rw [(hF_cnt w).2.2 hw5] at hloss
              have hwE_G : w ∈ evenActive G := by
                have := mem_evenActive_iff_bs.mp hwE; exact mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩
              have hw_in_T := hu_subT w (mem_evenNbr_iff_bs.mpr ⟨huw.1, hwE_G⟩)
              exact hw4 (mem_insert_of_mem hw_in_T)
        have hv_no_evH : evenNbr H v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          obtain ⟨hvw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
          have hwv : w ≠ v := hvw.ne.symm
          by_cases hw4 : w ∈ ({u, a, b, c} : Finset V)
          · have := hH_odd_uabc w hw4; have := (mem_evenActive_iff_bs.mp hwE).2; omega
          · have hw5 : w ∉ ({u, v, a, b, c} : Finset V) := by
              simp only [mem_insert, mem_singleton, not_or] at hw4 ⊢
              exact ⟨hw4.1, hwv, hw4.2⟩
            have hloss := hdegH_loss w; rw [(hF_cnt w).2.2 hw5] at hloss
            have hwE_G : w ∈ evenActive G := by
              have := mem_evenActive_iff_bs.mp hwE; exact mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩
            exact notMem_empty w (hv_free ▸ mem_evenNbr_iff_bs.mpr ⟨hvw.1, hwE_G⟩)
        have hH_sub : SubcubicEven H := by
          intro x hx
          by_cases hxv : x = v
          · subst hxv; rw [hv_no_evH]; simp
          · have hx_not4 : x ∉ ({u, a, b, c} : Finset V) := fun h => by
              have := hH_odd_uabc x h; have := (mem_evenActive_iff_bs.mp hx).2; omega
            have hx_not5 : x ∉ ({u, v, a, b, c} : Finset V) := by
              simp only [mem_insert, mem_singleton, not_or] at hx_not4 ⊢
              exact ⟨hx_not4.1, hxv, hx_not4.2⟩
            have hxG : x ∈ evenActive G := by
              have hloss := hdegH_loss x; rw [(hF_cnt x).2.2 hx_not5] at hloss
              have := mem_evenActive_iff_bs.mp hx; exact mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩
            have hnbr_sub : evenNbr H x ⊆ evenNbr G x := by
              intro y hy
              obtain ⟨hxy, hyE⟩ := mem_evenNbr_iff_bs.mp hy
              have hyv : y ≠ v := fun h => by
                subst h; exact notMem_empty x (hv_no_evH ▸ mem_evenNbr_iff_bs.mpr ⟨hxy.symm, hx⟩)
              have hy_not4 : y ∉ ({u, a, b, c} : Finset V) := fun h => by
                have := hH_odd_uabc y h; have := (mem_evenActive_iff_bs.mp hyE).2; omega
              have hy_not5 : y ∉ ({u, v, a, b, c} : Finset V) := by
                simp only [mem_insert, mem_singleton, not_or] at hy_not4 ⊢
                exact ⟨hy_not4.1, hyv, hy_not4.2⟩
              have hyG : y ∈ evenActive G := by
                have hloss := hdegH_loss y; rw [(hF_cnt y).2.2 hy_not5] at hloss
                have := mem_evenActive_iff_bs.mp hyE; exact mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩
              exact mem_evenNbr_iff_bs.mpr ⟨hxy.1, hyG⟩
            exact (card_le_card hnbr_sub).trans (hsub x hxG)
        have hH_fl : FloorBound H := by
          apply hClaim3 F (by simp [F]) hF_G hH_sub (some u)
            (fun u' hu' => by
              have hEq : u' = u := Option.some.inj hu'.symm; subst hEq
              refine ⟨hu_no_evH, fun w huw huwF => ?_⟩
              by_cases hwv : w = v
              · subst hwv
                refine Or.inr ⟨hu_odd, hJ_all_tri, fun w' huw' huw'F hw'_notE => ?_⟩
                rcases mem_insert.mp huw'F with hEq | hLu
                · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩; rfl; exact (huw'.ne h2.symm).elim
                · rcases hLu_cases with ⟨_, hLu_eq⟩ | ⟨_, hLu_eq⟩
                  · rw [hLu_eq] at hLu; simp only [mem_insert, mem_singleton] at hLu
                    rcases hLu with hEq | hEq
                    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩
                      · exact (hw'_notE haE).elim
                      · exact (huw'.ne h2.symm).elim
                    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
                      · exact (hub h1).elim
                      · exact (huc h1).elim
                  · rw [hLu_eq] at hLu; simp only [mem_insert, mem_singleton] at hLu
                    rcases hLu with hEq | hEq | hEq
                    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩; exact (hw'_notE haE).elim; exact (huw'.ne h2.symm).elim
                    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩; exact (hw'_notE hbE).elim; exact (huw'.ne h2.symm).elim
                    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩; exact (hw'_notE hcE).elim; exact (huw'.ne h2.symm).elim
              · left
                rcases mem_insert.mp huwF with hEq | hLu
                · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩; exact (hwv rfl).elim; exact (huw.ne h2.symm).elim
                · rcases hLu_cases with ⟨_, hLu_eq⟩ | ⟨_, hLu_eq⟩
                  · rw [hLu_eq] at hLu; simp only [mem_insert, mem_singleton] at hLu
                    rcases hLu with hEq | hEq
                    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩; exact haE; exact (huw.ne h2.symm).elim
                    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hub h1).elim; exact (huc h1).elim
                  · rw [hLu_eq] at hLu; simp only [mem_insert, mem_singleton] at hLu
                    rcases hLu with hEq | hEq | hEq
                    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩; exact haE; exact (huw.ne h2.symm).elim
                    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩; exact hbE; exact (huw.ne h2.symm).elim
                    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩; exact hcE; exact (huw.ne h2.symm).elim)
            (fun w hwu => by
              have hwu' : w ≠ u := hwu u rfl
              by_cases hw4 : w ∈ ({v, a, b, c} : Finset V)
              · rw [(hF_cnt w).2.1 hw4]
                refine ⟨le_rfl, fun _ => ?_⟩
                simp only [mem_insert, mem_singleton] at hw4
                rcases hw4 with rfl | rfl | rfl | rfl
                · exact Or.inr ⟨u, rfl, mem_insert_self s(u, w) Lu⟩
                · exact Or.inl haE
                · exact Or.inl hbE
                · exact Or.inl hcE
              · have hw5 : w ∉ ({u, v, a, b, c} : Finset V) := by
                  simp only [mem_insert, mem_singleton, not_or] at hw4 ⊢; exact ⟨hwu', hw4⟩
                rw [(hF_cnt w).2.2 hw5]
                exact ⟨Nat.zero_le 1, fun h => by omega⟩)
        obtain ⟨P0, hP0, hP0len⟩ := hH_fl
        -- Restore `Lu` via `hLu_restore`!
        have hout_H : ∀ x ∈ ({u, a, b, c} : Finset V), ∀ w : V, H.Adj x w →
            w ∉ ({u, a, b, c} : Finset V) → 0 < ends P0 w := by
          intro x hx w hxw hw4
          have hwv : w ≠ v := by
            intro h; rw [h] at hxw
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with hxu | hxa | hxb | hxc
            · rw [hxu] at hxw; exact hxw.2 (mem_insert_self s(u, v) Lu)
            · rw [hxa] at hxw; exact notMem_empty a (hv_free ▸ mem_evenNbr_iff_bs.mpr ⟨hxw.1.symm, haE⟩)
            · rw [hxb] at hxw; exact notMem_empty b (hv_free ▸ mem_evenNbr_iff_bs.mpr ⟨hxw.1.symm, hbE⟩)
            · rw [hxc] at hxw; exact notMem_empty c (hv_free ▸ mem_evenNbr_iff_bs.mpr ⟨hxw.1.symm, hcE⟩)
          have hw5 : w ∉ ({u, v, a, b, c} : Finset V) := by
            simp only [mem_insert, mem_singleton, not_or] at hw4 ⊢; exact ⟨hw4.1, hwv, hw4.2⟩
          have hw_notE : w ∉ evenActive G := by
            intro hwE
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with hxu | hxa | hxb | hxc
            · rw [hxu] at hxw; exact hw4 (mem_insert_of_mem (hu_subT w (mem_evenNbr_iff_bs.mpr ⟨hxw.1, hwE⟩)))
            · rw [hxa] at hxw; exact hw4 (mem_insert_of_mem (hTeq ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxw.1, hwE⟩)))
            · rw [hxb] at hxw
              have hjb : jComp b = {a, b, c} := by
                have htri := hjComp_props a haE |>.resolve_left (by rw [hTeq, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]; omega)
                rw [← hTeq]; exact (htri.2 b (hTeq ▸ by simp)).2.1
              exact hw4 (mem_insert_of_mem (hjb ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxw.1, hwE⟩)))
            · rw [hxc] at hxw
              have hjc : jComp c = {a, b, c} := by
                have htri := hjComp_props a haE |>.resolve_left (by rw [hTeq, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]; omega)
                rw [← hTeq]; exact (htri.2 c (hTeq ▸ by simp)).2.1
              exact hw4 (mem_insert_of_mem (hjc ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxw.1, hwE⟩)))
          have hw_oddG : (nbr G w).card % 2 = 1 := by
            have hpos : 0 < (nbr G w).card := Finset.card_pos.mpr ⟨x, (mem_nbr G).mpr hxw.1.symm⟩
            by_contra h; exact hw_notE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
          have hloss := hdegH_loss w; rw [(hF_cnt w).2.2 hw5] at hloss
          exact deg_odd_imp_ends_pos hP0 (by omega)
        have hLu_cases_H : ((¬ H.Adj u c ∧ Lu = {s(u, a), s(b, c)}) ∨ Lu = {s(u, a), s(u, b), s(u, c)}) := by
          rcases hLu_cases with ⟨hnuc, hEq⟩ | ⟨_, hEq⟩
          · exact Or.inl ⟨fun h => hnuc h.1, hEq⟩
          · exact Or.inr hEq
        obtain ⟨P1, hP1, hP1len, hP1u, hP1oth⟩ := hLu_restore H P0 u a b c Lu hP0 hab hac hbc hua hub huc
          hLu_cases_H (fun e he hH => by rcases sym2_exists_eq e with ⟨x, y, rfl⟩; exact hH.2 (mem_insert_of_mem he))
          (deg_odd_imp_ends_pos hP0 (hH_odd_uabc u (by simp)))
          (deg_odd_imp_ends_pos hP0 (hH_odd_uabc a (by simp)))
          (deg_odd_imp_ends_pos hP0 (hH_odd_uabc b (by simp)))
          (deg_odd_imp_ends_pos hP0 (hH_odd_uabc c (by simp)))
          hout_H
        -- Now add `uv` towards `v`: `ends P1 u ≥ 2` and `Miss (H + Lu) P1 v = ∅`!
        let F1 := addEdges H (Lu : Set (Sym2 V))
        have hLu_supp67 : ∀ e ∈ Lu, ∀ x ∈ e, x ∈ ({u, a, b, c} : Finset V) := by
          intro e he x hx
          rcases hLu_cases with ⟨_, hEq⟩ | ⟨_, hEq⟩
          · rw [hEq] at he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl <;> (rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp)
          · rw [hEq] at he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> (rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp)
        have hmiss_v : (Miss F1 P1 v).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
          obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
          have hvw : F1.Adj v w := (mem_nbr F1).mp hnbr
          have hvwH : H.Adj v w := by
            rcases hvw with hH | ⟨_, hLu⟩; exact hH
            exact (hv_not4 (hLu_supp67 _ hLu v (Sym2.mem_mk_left v w))).elim
          have hw_not4 : w ∉ ({u, a, b, c} : Finset V) := by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => hvwH.2 (by rw [h, Sym2.eq_swap]; exact mem_insert_self s(u, v) Lu),
              fun h => notMem_empty a (hv_free ▸ mem_evenNbr_iff_bs.mpr ⟨h ▸ hvwH.1, haE⟩),
              fun h => notMem_empty b (hv_free ▸ mem_evenNbr_iff_bs.mpr ⟨h ▸ hvwH.1, hbE⟩),
              fun h => notMem_empty c (hv_free ▸ mem_evenNbr_iff_bs.mpr ⟨h ▸ hvwH.1, hcE⟩)⟩
          have hw_not5 : w ∉ ({u, v, a, b, c} : Finset V) := by
            simp only [mem_insert, mem_singleton, not_or] at hw_not4 ⊢; exact ⟨hw_not4.1, hvwH.ne.symm, hw_not4.2⟩
          have hw_oddG : (nbr G w).card % 2 = 1 := by
            have hpos : 0 < (nbr G w).card := Finset.card_pos.mpr ⟨v, (mem_nbr G).mpr hvwH.1.symm⟩
            by_contra h
            exact notMem_empty w (hv_free ▸ mem_evenNbr_iff_bs.mpr ⟨hvwH.1, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
          have hloss := hdegH_loss w; rw [(hF_cnt w).2.2 hw_not5] at hloss
          rw [hP1oth w hw_not4] at h0
          have := deg_odd_imp_ends_pos hP0 (v := w) (by omega); omega
        have hnadj_vu : ¬ F1.Adj v u := by
          rintro (hH | ⟨_, hLu⟩)
          · exact hH.2 (by rw [Sym2.eq_swap]; exact mem_insert_self s(u, v) Lu)
          · exact hv_not4 (hLu_supp67 _ hLu v (Sym2.mem_mk_left v u))
        have hP1u_ge2 : 2 ≤ ends P1 u := by
          have := deg_odd_imp_ends_pos hP0 (hH_odd_uabc u (by simp)); omega
        change PathDecomposition F1 P1 at hP1
        obtain ⟨P2, hP2, hP2len, _⟩ := add_edge_towards hP1 hv_ne_u hnadj_vu (by omega)
        have hG_eq : addEdges F1 {s(v, u)} = G := by
          ext x y; simp only [F1, H, addEdges, deleteEdges, F, Finset.coe_insert, Set.mem_insert_iff,
            Set.mem_singleton_iff, Sym2.eq_swap (a := v) (b := u)]
          constructor
          · rintro ((⟨hG, _⟩ | ⟨_, hLu⟩) | ⟨_, hEq⟩)
            · exact hG
            · exact hLu_G _ hLu
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
          · intro hG
            by_cases h1 : s(x, y) = s(u, v)
            · exact Or.inr ⟨hG.ne, h1⟩
            · by_cases h2 : s(x, y) ∈ Lu
              · exact Or.inl (Or.inr ⟨hG.ne, h2⟩)
              · exact Or.inl (Or.inl ⟨hG, by push Not; exact ⟨h1, h2⟩⟩)
        rw [hG_eq] at hP2
        have hact_le : NonIsolatedCount H ≤ NonIsolatedCount G := by
          refine card_le_card fun w hw => ?_
          obtain ⟨z, hz⟩ := (mem_active_iff H).mp hw; exact (mem_active_iff G).mpr ⟨z, hz.1⟩
        exact hnoFloor ⟨P2, hP2, by omega⟩
      -- **Claim 8:** No odd vertex is free!
      have hClaim8 : ∀ u : V, (nbr G u).card % 2 = 1 → (evenNbr G u).Nonempty := by
        intro u hu_odd
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        obtain ⟨a0, ha0E⟩ := heven_ne
        have huA : u ∈ active G := mem_filter.mpr ⟨mem_univ u, by omega⟩
        have ha0A : a0 ∈ active G := mem_filter.mpr ⟨mem_univ a0, (mem_evenActive_iff_bs.mp ha0E).1⟩
        obtain ⟨q⟩ := hconn u huA a0 ha0A
        -- Walk from free odd `u` to even `a0`: find the FIRST edge leaving the free odd set!
        have hex_edge : ∀ {x y : V} (p : G.Walk x y),
            ((nbr G x).card % 2 = 1 ∧ evenNbr G x = ∅) → y ∈ evenActive G →
            ∃ u1 v1 : V, (nbr G u1).card % 2 = 1 ∧ (evenNbr G u1).Nonempty ∧
              G.Adj u1 v1 ∧ (nbr G v1).card % 2 = 1 ∧ evenNbr G v1 = ∅ := by
          intro x y p; induction p with
          | nil => intro hx hy; have := (mem_evenActive_iff_bs.mp hy).2; omega
          | @cons x1 y1 _ hxy _ ihp =>
            intro hx1 hy
            have hy1_odd : (nbr G y1).card % 2 = 1 := by
              by_contra hev
              have hpos : 0 < (nbr G y1).card := Finset.card_pos.mpr ⟨x1, (mem_nbr G).mpr hxy.symm⟩
              exact notMem_empty y1 (hx1.2 ▸ mem_evenNbr_iff_bs.mpr ⟨hxy, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
            by_cases hy1_free : evenNbr G y1 = ∅
            · exact ihp ⟨hy1_odd, hy1_free⟩ hy
            · exact ⟨y1, x1, hy1_odd, Finset.nonempty_iff_ne_empty.mpr hy1_free, hxy.symm, hx1.1, hx1.2⟩
        obtain ⟨u1, v1, h1, h2, h3, h4, h5⟩ := hex_edge q ⟨hu_odd, hEmp⟩ ha0E
        exact hClaim67 u1 v1 h1 h2 h3 h4 h5
      -- **Claim 9:** Any nonempty deletion `F` leaving every incident vertex ODD after deletion,
      -- where every originally odd incident vertex loses an edge to an originally even vertex,
      -- satisfies `FloorBound (deleteEdges G F)`!
      have hClaim9 : ∀ (F : Finset (Sym2 V)), F.Nonempty → (∀ e ∈ F, e ∈ G.edgeSet) →
          let H := deleteEdges G (F : Set (Sym2 V))
          (∀ w : V, (∃ e ∈ F, w ∈ e) → (nbr H w).card % 2 = 1) →
          (∀ w : V, (nbr G w).card % 2 = 1 → (∃ e ∈ F, w ∈ e) →
            ∃ a ∈ evenActive G, s(w, a) ∈ F) →
          FloorBound H := by
        intro F hFne hFsub H hall_odd hodd_loses_ev
        have hH_lt : edgeCount H < edgeCount G := by
          obtain ⟨e0, he0⟩ := hFne; rcases sym2_exists_eq e0 with ⟨x, y, rfl⟩
          exact edgeCount_lt_of_le_of_exists (deleteEdges_le G _) (hFsub _ he0) (fun h => h.2 he0)
        have hE_sub : evenActive H ⊆ evenActive G := by
          intro x hx
          have hnoF : ¬ ∃ e ∈ F, x ∈ e := fun h => by
            have := hall_odd x h; have := (mem_evenActive_iff_bs.mp hx).2; omega
          have hnbr_eq : nbr H x = nbr G x := by
            ext y; simp only [mem_nbr, H, deleteEdges, Finset.mem_coe]
            exact ⟨fun h => h.1, fun h => ⟨h, fun hm => hnoF ⟨s(x, y), hm, by simp⟩⟩⟩
          rw [mem_evenActive_iff_bs, hnbr_eq] at hx; exact mem_evenActive_iff_bs.mpr hx
        have hH_sub : SubcubicEven H := by
          intro x hx
          have hsub_n : evenNbr H x ⊆ evenNbr G x := fun y hy => by
            obtain ⟨hxy, hyE⟩ := mem_evenNbr_iff_bs.mp hy
            exact mem_evenNbr_iff_bs.mpr ⟨hxy.1, hE_sub hyE⟩
          exact (card_le_card hsub_n).trans (hsub x (hE_sub hx))
        apply hih_noSET H hH_lt hH_sub
        intro w0 hw0 hSC
        let C := compOf H w0
        let K := restrictGraph H C
        have hactK : active K = C := active_restrictGraph_compOf hw0
        -- Some `w ∈ C` is incident to `F` (by connectedness of `G`).
        have hex_inc : ∃ w ∈ C, ∃ e ∈ F, w ∈ e := by
          by_contra hnone
          push Not at hnone
          have hC_closed : ∀ x ∈ C, ∀ y : V, G.Adj x y → y ∈ C := fun x hx y hxy =>
            compOf_closed hx ⟨hxy, fun hm => hnone x hx s(x, y) hm (by simp)⟩
          obtain ⟨e0, he0⟩ := hFne; rcases sym2_exists_eq e0 with ⟨a0, b0, rfl⟩
          have hw0G : w0 ∈ active G := (mem_active_iff G).mpr (by
            obtain ⟨z, hz⟩ := (mem_active_iff H).mp hw0; exact ⟨z, hz.1⟩)
          obtain ⟨q⟩ := hconn w0 hw0G a0 ((mem_active_iff G).mpr ⟨b0, hFsub _ he0⟩)
          have ha0C : a0 ∈ C := by
            have hgen : ∀ {x y : V} (p : G.Walk x y), x ∈ C → y ∈ C := by
              intro x y p; induction p with
              | nil => exact id
              | @cons x1 y1 _ hxy _ ihq => intro hx; exact ihq (hC_closed x1 hx y1 hxy)
            exact hgen q (mem_compOf_iff.mpr (Reachable.refl w0))
          exact hnone a0 ha0C s(a0, b0) he0 (by simp)
        obtain ⟨w, hwC, hwF⟩ := hex_inc
        have hw_oddH : (nbr H w).card % 2 = 1 := hall_odd w hwF
        have hw_oddK : (nbr K w).card % 2 = 1 := by rw [nbr_restrictGraph_compOf_mem hwC]; exact hw_oddH
        have hw_ge2 : 2 ≤ (evenNbr K w).card := hSC.2.2.2 w hw_oddK
        obtain ⟨t, ht_nbr⟩ := Finset.card_pos.mp (by omega : 0 < (evenNbr K w).card)
        obtain ⟨hwtK, htE_K⟩ := mem_evenNbr_iff_bs.mp ht_nbr
        have htC : t ∈ C := hwtK.2.2
        have htE_H : t ∈ evenActive H := by
          rw [mem_evenActive_iff_bs, nbr_restrictGraph_compOf_mem htC] at htE_K
          exact mem_evenActive_iff_bs.mpr htE_K
        have htE_G : t ∈ evenActive G := hE_sub htE_H
        have hT_eq_jt : evenActive K = jComp t := by
          have hsub_jt : evenActive K ⊆ jComp t := by
            intro z hz
            by_cases hzt : z = t
            · rw [hzt]; exact mem_insert_self t _
            · have htzK : K.Adj t z := hSC.2.2.1 t htE_K z hz (Ne.symm hzt)
              have hzE_H : z ∈ evenActive H := by
                rw [mem_evenActive_iff_bs, nbr_restrictGraph_compOf_mem htzK.2.2] at hz
                exact mem_evenActive_iff_bs.mpr hz
              exact mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨htzK.1.1, hE_sub hzE_H⟩)
          have hjt_card : (jComp t).card = 3 := by
            dsimp only [jComp]; rw [card_insert_of_notMem (fun h => ((mem_evenNbr_iff_bs.mp h).1).ne rfl), (hJ_all_tri t htE_G).1]
          exact Finset.eq_of_subset_of_card_le hsub_jt (by rw [hSC.2.1, hjt_card])
        have hw_notT : w ∉ evenActive K := fun hm => by
          have := (mem_evenActive_iff_bs.mp hm).2; omega
        by_cases hwE_G : w ∈ evenActive G
        · -- `w ∈ evenActive G \ jComp t` is adjacent to `t`, impossible!
          have hw_in : w ∈ jComp t := mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hwtK.1.1.symm, hwE_G⟩)
          exact hw_notT (hT_eq_jt.symm ▸ hw_in)
        · have hw_oddG : (nbr G w).card % 2 = 1 := by
            have hpos : 0 < (nbr G w).card := Finset.card_pos.mpr ⟨t, (mem_nbr G).mpr hwtK.1.1⟩
            by_contra h; exact hwE_G (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
          obtain ⟨a, haE_G, hwaF⟩ := hodd_loses_ev w hw_oddG hwF
          have hwaG : G.Adj w a := hFsub _ hwaF
          -- `a ∉ evenActive K` because every vertex of `evenActive K` is untouched by `F`!
          have ha_notT : a ∉ evenActive K := fun haK => by
            have ha_oddH : (nbr H a).card % 2 = 1 := hall_odd a ⟨s(w, a), hwaF, by simp⟩
            have haC : a ∈ C := hactK ▸ mem_filter.mpr ⟨mem_univ a, (mem_evenActive_iff_bs.mp haK).1⟩
            have := (mem_evenActive_iff_bs.mp haK).2
            rw [nbr_restrictGraph_compOf_mem haC] at this; omega
          -- Yet `w` sees both `t ∈ jComp t` and `a ∉ jComp t`, violating Claim 5!
          have h1 := hClaim5 w hw_oddG
          have hcard1 : ((evenNbr G w).image jComp).card = 1 := by
            have := Finset.card_pos.mpr ⟨jComp t, mem_image.mpr ⟨t, mem_evenNbr_iff_bs.mpr ⟨hwtK.1.1, htE_G⟩, rfl⟩⟩
            omega
          obtain ⟨T0, hT0⟩ := Finset.card_eq_one.mp hcard1
          have hjeq : jComp a = jComp t :=
            (mem_singleton.mp (hT0 ▸ mem_image.mpr ⟨a, mem_evenNbr_iff_bs.mpr ⟨hwaG, haE_G⟩, rfl⟩)).trans
              (mem_singleton.mp (hT0 ▸ mem_image.mpr ⟨t, mem_evenNbr_iff_bs.mpr ⟨hwtK.1.1, htE_G⟩, rfl⟩)).symm
          exact ha_notT (hT_eq_jt.symm ▸ hjeq ▸ mem_insert_self a _)
      -- **Claim 10:** No two adjacent odd vertices `u, v` meet different triangles!
      have hClaim10 : ∀ u v : V, (nbr G u).card % 2 = 1 → (nbr G v).card % 2 = 1 → G.Adj u v →
          ∀ a ∈ evenNbr G u, ∀ b ∈ evenNbr G v, jComp a = jComp b := by
        intro u v hu_odd hv_odd huv a0 ha0 b0 hb0
        by_contra hTne
        obtain ⟨a1, b1, c1, Lu, hab1, hac1, hbc1, hua1, hub1, huc1, hT1eq, ha1E, hb1E, hc1E,
          hab1G, hac1G, hbc1G, hua1G, hub1G, hu_subT1, hLu_G, hLu_cases⟩ := hLu_exists u hu_odd ⟨a0, ha0⟩
        obtain ⟨a2, b2, c2, Lv, hab2, hac2, hbc2, hva2, hvb2, hvc2, hT2eq, ha2E, hb2E, hc2E,
          hab2G, hac2G, hbc2G, hva2G, hvb2G, hv_subT2, hLv_G, hLv_cases⟩ := hLu_exists v hv_odd ⟨b0, hb0⟩
        have hja0 : jComp a0 = {a1, b1, c1} := by
          have ha0T : a0 ∈ ({a1, b1, c1} : Finset V) := hu_subT1 a0 ha0
          have htri := hjComp_props a1 ha1E |>.resolve_left (by rw [hT1eq, card_insert_of_notMem (by simp [hab1, hac1]), card_pair hbc1]; omega)
          rw [← hT1eq]; exact (htri.2 a0 (hT1eq ▸ ha0T)).2.1
        have hjb0 : jComp b0 = {a2, b2, c2} := by
          have hb0T : b0 ∈ ({a2, b2, c2} : Finset V) := hv_subT2 b0 hb0
          have htri := hjComp_props a2 ha2E |>.resolve_left (by rw [hT2eq, card_insert_of_notMem (by simp [hab2, hac2]), card_pair hbc2]; omega)
          rw [← hT2eq]; exact (htri.2 b0 (hT2eq ▸ hb0T)).2.1
        have hT12_disj : Disjoint ({a1, b1, c1} : Finset V) ({a2, b2, c2} : Finset V) := by
          rw [← hT1eq, ← hT2eq]
          exact (hjComp_disj a1 ha1E a2 ha2E).resolve_left (by rw [hT1eq, hT2eq, ← hja0, ← hjb0]; exact hTne)
        have hno_cross_T : ∀ x ∈ ({a1, b1, c1} : Finset V), ∀ y ∈ ({a2, b2, c2} : Finset V), ¬ G.Adj x y := by
          intro x hx y hy hxy
          have htri1 := hjComp_props a1 ha1E |>.resolve_left (by rw [hT1eq, card_insert_of_notMem (by simp [hab1, hac1]), card_pair hbc1]; omega)
          have htri2 := hjComp_props a2 ha2E |>.resolve_left (by rw [hT2eq, card_insert_of_notMem (by simp [hab2, hac2]), card_pair hbc2]; omega)
          have hyE : y ∈ evenActive G := (htri2.2 y (hT2eq ▸ hy)).1
          have hy_in1 : y ∈ jComp x := mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxy, hyE⟩)
          rw [(htri1.2 x (hT1eq ▸ hx)).2.1, hT1eq] at hy_in1
          exact Finset.disjoint_left.mp hT12_disj hy_in1 hy
        have hu_not_T2 : ∀ y ∈ ({a2, b2, c2} : Finset V), ¬ G.Adj u y := by
          intro y hy huy
          have htri2 := hjComp_props a2 ha2E |>.resolve_left (by rw [hT2eq, card_insert_of_notMem (by simp [hab2, hac2]), card_pair hbc2]; omega)
          exact Finset.disjoint_left.mp hT12_disj (hu_subT1 y (mem_evenNbr_iff_bs.mpr ⟨huy, (htri2.2 y (hT2eq ▸ hy)).1⟩)) hy
        have hv_not_T1 : ∀ x ∈ ({a1, b1, c1} : Finset V), ¬ G.Adj v x := by
          intro x hx hvx
          have htri1 := hjComp_props a1 ha1E |>.resolve_left (by rw [hT1eq, card_insert_of_notMem (by simp [hab1, hac1]), card_pair hbc1]; omega)
          exact Finset.disjoint_left.mp hT12_disj hx (hv_subT2 x (mem_evenNbr_iff_bs.mpr ⟨hvx, (htri1.2 x (hT1eq ▸ hx)).1⟩))
        -- Distinctness of all 8 vertices `{u, a1, b1, c1}` and `{v, a2, b2, c2}`!
        have h4_disj : Disjoint ({u, a1, b1, c1} : Finset V) ({v, a2, b2, c2} : Finset V) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | h1'
          · rcases h2 with rfl | h2'
            · exact huv.ne rfl
            · have htri2 := hjComp_props a2 ha2E |>.resolve_left (by rw [hT2eq, card_insert_of_notMem (by simp [hab2, hac2]), card_pair hbc2]; omega)
              have hxe := (htri2.2 x (hT2eq ▸ by simpa using h2')).1
              have := (mem_evenActive_iff_bs.mp hxe).2; omega
          · rcases h2 with rfl | h2'
            · have htri1 := hjComp_props a1 ha1E |>.resolve_left (by rw [hT1eq, card_insert_of_notMem (by simp [hab1, hac1]), card_pair hbc1]; omega)
              have hxe := (htri1.2 x (hT1eq ▸ by simpa using h1')).1
              have := (mem_evenActive_iff_bs.mp hxe).2; omega
            · exact Finset.disjoint_left.mp hT12_disj (by simpa using h1') (by simpa using h2')
        let F : Finset (Sym2 V) := insert s(u, v) (Lu ∪ Lv)
        let H := deleteEdges G (F : Set (Sym2 V))
        have hF_G : ∀ e ∈ F, e ∈ G.edgeSet := fun e he => by
          rcases mem_insert.mp he with rfl | he12; exact huv
          rcases mem_union.mp he12 with h1 | h2; exact hLu_G e h1; exact hLv_G e h2
        have hLu_supp : ∀ e ∈ Lu, ∀ w ∈ e, w ∈ ({u, a1, b1, c1} : Finset V) := by
          intro e he w hw
          rcases hLu_cases with ⟨_, hEq⟩ | ⟨_, hEq⟩
          · rw [hEq] at he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl <;> (rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp)
          · rw [hEq] at he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> (rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp)
        have hLv_supp : ∀ e ∈ Lv, ∀ w ∈ e, w ∈ ({v, a2, b2, c2} : Finset V) := by
          intro e he w hw
          rcases hLv_cases with ⟨_, hEq⟩ | ⟨_, hEq⟩
          · rw [hEq] at he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl <;> (rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp)
          · rw [hEq] at he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> (rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp)
        -- Degree drops on all 8 vertices: `u` and `v` lose an even count (`2` or `4`), all 6 triangle vertices lose `1`!
        have hdegH_loss : ∀ w : V, (nbr G w).card = (nbr H w).card + (F.filter fun e => w ∈ e).card := by
          intro w
          have hpart : nbr G w = nbr H w ∪ (nbr G w).filter (fun z => s(w, z) ∈ F) := by
            ext z; simp only [mem_union, mem_filter, mem_nbr, H, deleteEdges, Finset.mem_coe]
            by_cases hz : s(w, z) ∈ F <;> simp [hz]
          have hdisj : Disjoint (nbr H w) ((nbr G w).filter fun z => s(w, z) ∈ F) := by
            rw [Finset.disjoint_left]; intro z h1 h2; exact ((mem_nbr H).mp h1).2 (mem_filter.mp h2).2
          have hbij : ((nbr G w).filter fun z => s(w, z) ∈ F).card = (F.filter fun e => w ∈ e).card := by
            refine Finset.card_bij (fun z _ => s(w, z)) (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).2, by simp⟩)
              (fun z1 hz1 z2 hz2 hEq => by
                rw [Sym2.eq_iff] at hEq
                rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; rfl; exact (((mem_nbr G).mp (mem_filter.mp hz2).1).ne h1).elim)
              (fun e he => by
                obtain ⟨heF, hwe⟩ := mem_filter.mp he; rcases sym2_exists_eq e with ⟨x, y, rfl⟩
                have hxy := hF_G _ heF
                rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact ⟨y, mem_filter.mpr ⟨(mem_nbr G).mpr hxy, heF⟩, rfl⟩
                · exact ⟨x, mem_filter.mpr ⟨(mem_nbr G).mpr hxy.symm, by rw [Sym2.eq_swap]; exact heF⟩, Sym2.eq_swap⟩)
          rw [hpart, Finset.card_union_of_disjoint hdisj, hbij]
        have hLu_cnt : ∀ w ∈ ({u, a1, b1, c1} : Finset V),
            (w = u → (Lu.filter fun e => w ∈ e).card % 2 = 1) ∧
            (w ≠ u → (Lu.filter fun e => w ∈ e).card = 1) := by
          intro w hw
          rcases hLu_cases with ⟨_, hEq⟩ | ⟨_, hEq⟩
          · rw [hEq]; refine ⟨fun hwu => by
              rw [hwu]
              have hf : ({s(u, a1), s(b1, c1)} : Finset (Sym2 V)).filter (fun e => u ∈ e) = {s(u, a1)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by rcases h1 with rfl | rfl; rfl; rcases Sym2.mem_iff.mp h2 with h | h; exact (hub1 h).elim; exact (huc1 h).elim,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton], fun hwu => ?_⟩
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with h | h | h | h
            · exact (hwu h).elim
            · rw [h]
              have hf : ({s(u, a1), s(b1, c1)} : Finset (Sym2 V)).filter (fun e => a1 ∈ e) = {s(u, a1)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by rcases h1 with rfl | rfl; rfl; rcases Sym2.mem_iff.mp h2 with h | h; exact (hab1 h).elim; exact (hac1 h).elim,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton]
            · rw [h]
              have hf : ({s(u, a1), s(b1, c1)} : Finset (Sym2 V)).filter (fun e => b1 ∈ e) = {s(b1, c1)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by rcases h1 with rfl | rfl; rcases Sym2.mem_iff.mp h2 with h | h; exact (hub1 h.symm).elim; exact (hab1 h.symm).elim; rfl,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton]
            · rw [h]
              have hf : ({s(u, a1), s(b1, c1)} : Finset (Sym2 V)).filter (fun e => c1 ∈ e) = {s(b1, c1)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by rcases h1 with rfl | rfl; rcases Sym2.mem_iff.mp h2 with h | h; exact (huc1 h.symm).elim; exact (hac1 h.symm).elim; rfl,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton]
          · rw [hEq]; refine ⟨fun hwu => by
              rw [hwu]
              have hf : ({s(u, a1), s(u, b1), s(u, c1)} : Finset (Sym2 V)).filter (fun e => u ∈ e) =
                  {s(u, a1), s(u, b1), s(u, c1)} :=
                Finset.filter_true_of_mem fun e he => by simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl <;> simp
              rw [hf, card_insert_of_notMem (by simp only [mem_insert, mem_singleton, Sym2.eq_iff, not_or]; exact ⟨by push Not; exact ⟨fun _ => hab1, fun h => (hub1 h).elim⟩, by push Not; exact ⟨fun _ => hac1, fun h => (huc1 h).elim⟩⟩),
                card_pair (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exact hbc1 h1; exact huc1 h1)], fun hwu => ?_⟩
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with h | h | h | h
            · exact (hwu h).elim
            · rw [h]
              have hf : ({s(u, a1), s(u, b1), s(u, c1)} : Finset (Sym2 V)).filter (fun e => a1 ∈ e) = {s(u, a1)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by
                  rcases h1 with rfl | rfl | rfl; rfl
                  rcases Sym2.mem_iff.mp h2 with h | h; exact (hua1 h.symm).elim; exact (hab1 h).elim
                  rcases Sym2.mem_iff.mp h2 with h | h; exact (hua1 h.symm).elim; exact (hac1 h).elim,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton]
            · rw [h]
              have hf : ({s(u, a1), s(u, b1), s(u, c1)} : Finset (Sym2 V)).filter (fun e => b1 ∈ e) = {s(u, b1)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by
                  rcases h1 with rfl | rfl | rfl
                  rcases Sym2.mem_iff.mp h2 with h | h; exact (hub1 h.symm).elim; exact (hab1 h.symm).elim
                  rfl
                  rcases Sym2.mem_iff.mp h2 with h | h; exact (hub1 h.symm).elim; exact (hbc1 h).elim,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton]
            · rw [h]
              have hf : ({s(u, a1), s(u, b1), s(u, c1)} : Finset (Sym2 V)).filter (fun e => c1 ∈ e) = {s(u, c1)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by
                  rcases h1 with rfl | rfl | rfl
                  rcases Sym2.mem_iff.mp h2 with h | h; exact (huc1 h.symm).elim; exact (hac1 h.symm).elim
                  rcases Sym2.mem_iff.mp h2 with h | h; exact (huc1 h.symm).elim; exact (hbc1 h.symm).elim
                  rfl,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton]
        have hLv_cnt : ∀ w ∈ ({v, a2, b2, c2} : Finset V),
            (w = v → (Lv.filter fun e => w ∈ e).card % 2 = 1) ∧
            (w ≠ v → (Lv.filter fun e => w ∈ e).card = 1) := by
          intro w hw
          rcases hLv_cases with ⟨_, hEq⟩ | ⟨_, hEq⟩
          · rw [hEq]; refine ⟨fun hwv => by
              rw [hwv]
              have hf : ({s(v, a2), s(b2, c2)} : Finset (Sym2 V)).filter (fun e => v ∈ e) = {s(v, a2)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by rcases h1 with rfl | rfl; rfl; rcases Sym2.mem_iff.mp h2 with h | h; exact (hvb2 h).elim; exact (hvc2 h).elim,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton], fun hwv => ?_⟩
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with h | h | h | h
            · exact (hwv h).elim
            · rw [h]
              have hf : ({s(v, a2), s(b2, c2)} : Finset (Sym2 V)).filter (fun e => a2 ∈ e) = {s(v, a2)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by rcases h1 with rfl | rfl; rfl; rcases Sym2.mem_iff.mp h2 with h | h; exact (hab2 h).elim; exact (hac2 h).elim,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton]
            · rw [h]
              have hf : ({s(v, a2), s(b2, c2)} : Finset (Sym2 V)).filter (fun e => b2 ∈ e) = {s(b2, c2)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by rcases h1 with rfl | rfl; rcases Sym2.mem_iff.mp h2 with h | h; exact (hvb2 h.symm).elim; exact (hab2 h.symm).elim; rfl,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton]
            · rw [h]
              have hf : ({s(v, a2), s(b2, c2)} : Finset (Sym2 V)).filter (fun e => c2 ∈ e) = {s(b2, c2)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by rcases h1 with rfl | rfl; rcases Sym2.mem_iff.mp h2 with h | h; exact (hvc2 h.symm).elim; exact (hac2 h.symm).elim; rfl,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton]
          · rw [hEq]; refine ⟨fun hwv => by
              rw [hwv]
              have hf : ({s(v, a2), s(v, b2), s(v, c2)} : Finset (Sym2 V)).filter (fun e => v ∈ e) =
                  {s(v, a2), s(v, b2), s(v, c2)} :=
                Finset.filter_true_of_mem fun e he => by simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl <;> simp
              rw [hf, card_insert_of_notMem (by simp only [mem_insert, mem_singleton, Sym2.eq_iff, not_or]; exact ⟨by push Not; exact ⟨fun _ => hab2, fun h => (hvb2 h).elim⟩, by push Not; exact ⟨fun _ => hac2, fun h => (hvc2 h).elim⟩⟩),
                card_pair (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exact hbc2 h1; exact hvc2 h1)], fun hwv => ?_⟩
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with h | h | h | h
            · exact (hwv h).elim
            · rw [h]
              have hf : ({s(v, a2), s(v, b2), s(v, c2)} : Finset (Sym2 V)).filter (fun e => a2 ∈ e) = {s(v, a2)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by
                  rcases h1 with rfl | rfl | rfl; rfl
                  rcases Sym2.mem_iff.mp h2 with h | h; exact (hva2 h.symm).elim; exact (hab2 h).elim
                  rcases Sym2.mem_iff.mp h2 with h | h; exact (hva2 h.symm).elim; exact (hac2 h).elim,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton]
            · rw [h]
              have hf : ({s(v, a2), s(v, b2), s(v, c2)} : Finset (Sym2 V)).filter (fun e => b2 ∈ e) = {s(v, b2)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by
                  rcases h1 with rfl | rfl | rfl
                  rcases Sym2.mem_iff.mp h2 with h | h; exact (hvb2 h.symm).elim; exact (hab2 h.symm).elim
                  rfl
                  rcases Sym2.mem_iff.mp h2 with h | h; exact (hvb2 h.symm).elim; exact (hbc2 h).elim,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton]
            · rw [h]
              have hf : ({s(v, a2), s(v, b2), s(v, c2)} : Finset (Sym2 V)).filter (fun e => c2 ∈ e) = {s(v, c2)} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                exact ⟨fun ⟨h1, h2⟩ => by
                  rcases h1 with rfl | rfl | rfl
                  rcases Sym2.mem_iff.mp h2 with h | h; exact (hvc2 h.symm).elim; exact (hac2 h.symm).elim
                  rcases Sym2.mem_iff.mp h2 with h | h; exact (hvc2 h.symm).elim; exact (hbc2 h.symm).elim
                  rfl,
                  fun h => by rw [h]; simp⟩
              rw [hf, card_singleton]
        have hH_odd8 : ∀ w ∈ ({u, a1, b1, c1} : Finset V) ∪ ({v, a2, b2, c2} : Finset V), (nbr H w).card % 2 = 1 := by
          intro w hw
          have hloss := hdegH_loss w
          rcases mem_union.mp hw with hw1 | hw2
          · have hnot_Lv : ∀ e ∈ Lv, w ∉ e := fun e he hwe => Finset.disjoint_left.mp h4_disj hw1 (hLv_supp e he w hwe)
            by_cases hwu : w = u
            · rw [hwu] at hloss hw1 ⊢
              have hnot_uv_Lu : s(u, v) ∉ Lu := fun hm => Finset.disjoint_left.mp h4_disj (hLu_supp _ hm v (by simp)) (by simp)
              have hfilt : F.filter (fun e => u ∈ e) = insert s(u, v) (Lu.filter fun e => u ∈ e) := by
                ext e; simp only [mem_filter, F, mem_insert, mem_union]
                constructor
                · rintro ⟨rfl | hL | hR, hue⟩; exact Or.inl rfl; exact Or.inr ⟨hL, hue⟩; exact (hnot_Lv e hR (hwu.symm ▸ hue)).elim
                · rintro (rfl | ⟨hL, hue⟩); exact ⟨Or.inl rfl, by simp⟩; exact ⟨Or.inr (Or.inl hL), hue⟩
              rw [hfilt, card_insert_of_notMem (fun hm => hnot_uv_Lu (mem_filter.mp hm).1)] at hloss
              have := (hLu_cnt u hw1).1 rfl; omega
            · have hfilt : F.filter (fun e => w ∈ e) = Lu.filter fun e => w ∈ e := by
                ext e; simp only [mem_filter, F, mem_insert, mem_union]
                constructor
                · rintro ⟨rfl | hL | hR, hwe⟩
                  · rcases Sym2.mem_iff.mp hwe with rfl | rfl
                    · exact (hwu rfl).elim
                    · exact (Finset.disjoint_left.mp h4_disj hw1 (by simp)).elim
                  · exact ⟨hL, hwe⟩
                  · exact (hnot_Lv e hR hwe).elim
                · rintro ⟨hL, hwe⟩; exact ⟨Or.inr (Or.inl hL), hwe⟩
              rw [hfilt, (hLu_cnt w hw1).2 hwu] at hloss
              simp only [mem_insert, mem_singleton] at hw1
              rcases hw1 with h | h | h | h
              · exact (hwu h).elim
              · rw [h] at hloss ⊢; have := (mem_evenActive_iff_bs.mp ha1E).2; omega
              · rw [h] at hloss ⊢; have := (mem_evenActive_iff_bs.mp hb1E).2; omega
              · rw [h] at hloss ⊢; have := (mem_evenActive_iff_bs.mp hc1E).2; omega
          · have hnot_Lu : ∀ e ∈ Lu, w ∉ e := fun e he hwe => Finset.disjoint_left.mp h4_disj (hLu_supp e he w hwe) hw2
            by_cases hwv : w = v
            · rw [hwv] at hloss hw2 ⊢
              have hnot_uv_Lv : s(u, v) ∉ Lv := fun hm => Finset.disjoint_left.mp h4_disj (by simp) (hLv_supp _ hm u (by simp))
              have hfilt : F.filter (fun e => v ∈ e) = insert s(u, v) (Lv.filter fun e => v ∈ e) := by
                ext e; simp only [mem_filter, F, mem_insert, mem_union]
                constructor
                · rintro ⟨rfl | hL | hR, hve⟩; exact Or.inl rfl; exact (hnot_Lu e hL (hwv.symm ▸ hve)).elim; exact Or.inr ⟨hR, hve⟩
                · rintro (rfl | ⟨hR, hve⟩); exact ⟨Or.inl rfl, by simp⟩; exact ⟨Or.inr (Or.inr hR), hve⟩
              rw [hfilt, card_insert_of_notMem (fun hm => hnot_uv_Lv (mem_filter.mp hm).1)] at hloss
              have := (hLv_cnt v hw2).1 rfl; omega
            · have hfilt : F.filter (fun e => w ∈ e) = Lv.filter fun e => w ∈ e := by
                ext e; simp only [mem_filter, F, mem_insert, mem_union]
                constructor
                · rintro ⟨rfl | hL | hR, hwe⟩
                  · rcases Sym2.mem_iff.mp hwe with rfl | rfl
                    · exact (Finset.disjoint_left.mp h4_disj (by simp) hw2).elim
                    · exact (hwv rfl).elim
                  · exact (hnot_Lu e hL hwe).elim
                  · exact ⟨hR, hwe⟩
                · rintro ⟨hR, hwe⟩; exact ⟨Or.inr (Or.inr hR), hwe⟩
              rw [hfilt, (hLv_cnt w hw2).2 hwv] at hloss
              simp only [mem_insert, mem_singleton] at hw2
              rcases hw2 with h | h | h | h
              · exact (hwv h).elim
              · rw [h] at hloss ⊢; have := (mem_evenActive_iff_bs.mp ha2E).2; omega
              · rw [h] at hloss ⊢; have := (mem_evenActive_iff_bs.mp hb2E).2; omega
              · rw [h] at hloss ⊢; have := (mem_evenActive_iff_bs.mp hc2E).2; omega
        have hF_supp8 : ∀ w : V, (∃ e ∈ F, w ∈ e) → w ∈ ({u, a1, b1, c1} : Finset V) ∪ ({v, a2, b2, c2} : Finset V) := by
          rintro w ⟨e, heF, hwe⟩
          rcases mem_insert.mp heF with rfl | he12
          · rcases Sym2.mem_iff.mp hwe with rfl | rfl; exact mem_union_left _ (by simp); exact mem_union_right _ (by simp)
          · rcases mem_union.mp he12 with h1 | h2
            · exact mem_union_left _ (hLu_supp e h1 w hwe)
            · exact mem_union_right _ (hLv_supp e h2 w hwe)
        have hH_fl : FloorBound H := by
          apply hClaim9 F (by simp [F]) hF_G (fun w hw => hH_odd8 w (hF_supp8 w hw))
          intro w hw_odd hwF
          rcases mem_union.mp (hF_supp8 w hwF) with hw1 | hw2
          · simp only [mem_insert, mem_singleton] at hw1
            rcases hw1 with h | h | h | h
            · rw [h]; exact ⟨a1, ha1E, mem_insert_of_mem (mem_union_left _ (by rcases hLu_cases with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] <;> simp))⟩
            · rw [h] at hw_odd; have := (mem_evenActive_iff_bs.mp ha1E).2; omega
            · rw [h] at hw_odd; have := (mem_evenActive_iff_bs.mp hb1E).2; omega
            · rw [h] at hw_odd; have := (mem_evenActive_iff_bs.mp hc1E).2; omega
          · simp only [mem_insert, mem_singleton] at hw2
            rcases hw2 with h | h | h | h
            · rw [h]; exact ⟨a2, ha2E, mem_insert_of_mem (mem_union_right _ (by rcases hLv_cases with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] <;> simp))⟩
            · rw [h] at hw_odd; have := (mem_evenActive_iff_bs.mp ha2E).2; omega
            · rw [h] at hw_odd; have := (mem_evenActive_iff_bs.mp hb2E).2; omega
            · rw [h] at hw_odd; have := (mem_evenActive_iff_bs.mp hc2E).2; omega
        obtain ⟨P0, hP0, hP0len⟩ := hH_fl
        -- Every vertex outside the 8 vertices that is adjacent to any of the 8 vertices is odd in `G` and untouched!
        have hout_odd : ∀ x ∈ ({u, a1, b1, c1} : Finset V) ∪ ({v, a2, b2, c2} : Finset V),
            ∀ w : V, G.Adj x w → w ∉ ({u, a1, b1, c1} : Finset V) ∪ ({v, a2, b2, c2} : Finset V) →
            (nbr H w).card % 2 = 1 := by
          intro x hx w hxw hw8
          have hw_notE : w ∉ evenActive G := by
            intro hwE
            rcases mem_union.mp hx with hx1 | hx2
            · simp only [mem_insert, mem_singleton] at hx1
              rcases hx1 with h | h | h | h
              · rw [h] at hxw; exact hw8 (mem_union_left _ (mem_insert_of_mem (hu_subT1 w (mem_evenNbr_iff_bs.mpr ⟨hxw, hwE⟩))))
              · rw [h] at hxw; exact hw8 (mem_union_left _ (mem_insert_of_mem (hT1eq ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxw, hwE⟩))))
              · rw [h] at hxw
                have htri := hjComp_props a1 ha1E |>.resolve_left (by rw [hT1eq, card_insert_of_notMem (by simp [hab1, hac1]), card_pair hbc1]; omega)
                have hjb := (htri.2 b1 (hT1eq ▸ by simp)).2.1
                exact hw8 (mem_union_left _ (mem_insert_of_mem (hT1eq ▸ hjb ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxw, hwE⟩))))
              · rw [h] at hxw
                have htri := hjComp_props a1 ha1E |>.resolve_left (by rw [hT1eq, card_insert_of_notMem (by simp [hab1, hac1]), card_pair hbc1]; omega)
                have hjc := (htri.2 c1 (hT1eq ▸ by simp)).2.1
                exact hw8 (mem_union_left _ (mem_insert_of_mem (hT1eq ▸ hjc ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxw, hwE⟩))))
            · simp only [mem_insert, mem_singleton] at hx2
              rcases hx2 with h | h | h | h
              · rw [h] at hxw; exact hw8 (mem_union_right _ (mem_insert_of_mem (hv_subT2 w (mem_evenNbr_iff_bs.mpr ⟨hxw, hwE⟩))))
              · rw [h] at hxw; exact hw8 (mem_union_right _ (mem_insert_of_mem (hT2eq ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxw, hwE⟩))))
              · rw [h] at hxw
                have htri := hjComp_props a2 ha2E |>.resolve_left (by rw [hT2eq, card_insert_of_notMem (by simp [hab2, hac2]), card_pair hbc2]; omega)
                have hjb := (htri.2 b2 (hT2eq ▸ by simp)).2.1
                exact hw8 (mem_union_right _ (mem_insert_of_mem (hT2eq ▸ hjb ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxw, hwE⟩))))
              · rw [h] at hxw
                have htri := hjComp_props a2 ha2E |>.resolve_left (by rw [hT2eq, card_insert_of_notMem (by simp [hab2, hac2]), card_pair hbc2]; omega)
                have hjc := (htri.2 c2 (hT2eq ▸ by simp)).2.1
                exact hw8 (mem_union_right _ (mem_insert_of_mem (hT2eq ▸ hjc ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxw, hwE⟩))))
          have hw_oddG : (nbr G w).card % 2 = 1 := by
            have hpos : 0 < (nbr G w).card := Finset.card_pos.mpr ⟨x, (mem_nbr G).mpr hxw.symm⟩
            by_contra h; exact hw_notE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
          have hloss := hdegH_loss w
          have hw0 : (F.filter fun e => w ∈ e).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
            exact hw8 (hF_supp8 w ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
          omega
        -- Restore `Lu` via `hLu_restore`!
        have hLu_cases_H : ((¬ H.Adj u c1 ∧ Lu = {s(u, a1), s(b1, c1)}) ∨ Lu = {s(u, a1), s(u, b1), s(u, c1)}) := by
          rcases hLu_cases with ⟨h, hEq⟩ | ⟨_, hEq⟩; exact Or.inl ⟨fun h1 => h h1.1, hEq⟩; exact Or.inr hEq
        obtain ⟨P1, hP1, hP1len, hP1u, hP1oth⟩ := hLu_restore H P0 u a1 b1 c1 Lu hP0 hab1 hac1 hbc1 hua1 hub1 huc1
          hLu_cases_H (fun e he hH => by rcases sym2_exists_eq e with ⟨x, y, rfl⟩; exact hH.2 (mem_insert_of_mem (mem_union_left _ he)))
          (deg_odd_imp_ends_pos hP0 (hH_odd8 u (mem_union_left _ (by simp))))
          (deg_odd_imp_ends_pos hP0 (hH_odd8 a1 (mem_union_left _ (by simp))))
          (deg_odd_imp_ends_pos hP0 (hH_odd8 b1 (mem_union_left _ (by simp))))
          (deg_odd_imp_ends_pos hP0 (hH_odd8 c1 (mem_union_left _ (by simp))))
          (fun x hx w hxw hw4 => by
            by_cases hw2 : w ∈ ({v, a2, b2, c2} : Finset V)
            · exact deg_odd_imp_ends_pos hP0 (hH_odd8 w (mem_union_right _ hw2))
            · exact deg_odd_imp_ends_pos hP0 (hout_odd x (mem_union_left _ hx) w hxw.1 (by rw [mem_union]; push Not; exact ⟨hw4, hw2⟩)))
        -- Add `uv` towards `v`!
        let F1 := addEdges H (Lu : Set (Sym2 V))
        have hP1_pos_of_not4 : ∀ w : V, w ∉ ({u, a1, b1, c1} : Finset V) →
            (w ∈ ({v, a2, b2, c2} : Finset V) → 0 < ends P1 w) := fun w hw1 hw2 => by
          rw [hP1oth w hw1]; exact deg_odd_imp_ends_pos hP0 (hH_odd8 w (mem_union_right _ hw2))
        have hmiss_v : (Miss F1 P1 v).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
          obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
          have hvw : F1.Adj v w := (mem_nbr F1).mp hnbr
          have hvwH : H.Adj v w := by
            rcases hvw with hH | ⟨_, hLu⟩; exact hH
            exact (Finset.disjoint_left.mp h4_disj (hLu_supp _ hLu v (by simp)) (by simp)).elim
          have hw_not1 : w ∉ ({u, a1, b1, c1} : Finset V) := by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => hvwH.2 (by rw [h, Sym2.eq_swap]; exact mem_insert_self s(u, v) _),
              fun h => hv_not_T1 a1 (by simp) (h ▸ hvwH.1),
              fun h => hv_not_T1 b1 (by simp) (h ▸ hvwH.1),
              fun h => hv_not_T1 c1 (by simp) (h ▸ hvwH.1)⟩
          rw [hP1oth w hw_not1] at h0
          by_cases hw2 : w ∈ ({v, a2, b2, c2} : Finset V)
          · have := deg_odd_imp_ends_pos hP0 (hH_odd8 w (mem_union_right _ hw2)); omega
          · have := deg_odd_imp_ends_pos hP0 (hout_odd v (mem_union_right _ (by simp)) w hvwH.1 (by rw [mem_union]; push Not; exact ⟨hw_not1, hw2⟩)); omega
        have hnadj_vu : ¬ F1.Adj v u := by
          rintro (hH | ⟨_, hLu⟩)
          · exact hH.2 (by rw [Sym2.eq_swap]; exact mem_insert_self s(u, v) _)
          · exact Finset.disjoint_left.mp h4_disj (hLu_supp _ hLu v (by simp)) (by simp)
        have hP1u_ge2 : 2 ≤ ends P1 u := by
          have := deg_odd_imp_ends_pos hP0 (hH_odd8 u (mem_union_left _ (by simp))); omega
        change PathDecomposition F1 P1 at hP1
        obtain ⟨P2, hP2, hP2len, htr_vu⟩ := add_edge_towards hP1 huv.ne.symm hnadj_vu (by omega)
        -- Restore `Lv` via `hLu_restore`!
        let F2 := addEdges F1 {s(v, u)}
        have hLv_cases_F2 : ((¬ F2.Adj v c2 ∧ Lv = {s(v, a2), s(b2, c2)}) ∨ Lv = {s(v, a2), s(v, b2), s(v, c2)}) := by
          rcases hLv_cases with ⟨h, hEq⟩ | ⟨_, hEq⟩
          · refine Or.inl ⟨fun hF2 => ?_, hEq⟩
            rcases hF2 with (hH | ⟨_, hLu⟩) | ⟨_, hEq2⟩
            · exact h hH.1
            · exact Finset.disjoint_left.mp h4_disj (hLu_supp _ hLu v (by simp)) (by simp)
            · simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq2
              rcases hEq2 with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Finset.disjoint_left.mp h4_disj (by simp : u ∈ ({u, a1, b1, c1} : Finset V))
                  (h2 ▸ (by simp : c2 ∈ ({v, a2, b2, c2} : Finset V)))
              · exact huv.ne.symm h1
          · exact Or.inr hEq
        have hLv_not_F2 : ∀ e ∈ Lv, e ∉ F2.edgeSet := by
          intro e he hF2
          rcases sym2_exists_eq e with ⟨x, y, rfl⟩
          rcases hF2 with (hH | ⟨_, hLu⟩) | ⟨_, hEq2⟩
          · exact hH.2 (mem_insert_of_mem (mem_union_right _ he))
          · exact Finset.disjoint_left.mp h4_disj (hLu_supp _ hLu x (by simp)) (hLv_supp _ he x (by simp))
          · simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq2
            rcases hEq2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2] at he; exact Finset.disjoint_left.mp h4_disj (by simp) (hLv_supp _ he u (by simp))
            · rw [h1, h2] at he; exact Finset.disjoint_left.mp h4_disj (by simp) (hLv_supp _ he u (by simp))
        have hP2_pos2 : ∀ w ∈ ({v, a2, b2, c2} : Finset V), 0 < ends P2 w := by
          intro w hw2
          have hw_not1 : w ∉ ({u, a1, b1, c1} : Finset V) := fun h => Finset.disjoint_left.mp h4_disj h hw2
          have hwu : w ≠ u := fun h => hw_not1 (by simp [h])
          have h1 := htr_vu w; simp only [hwu, ite_false, add_zero] at h1
          have h2 := hP1_pos_of_not4 w hw_not1 hw2; omega
        have hout_F2 : ∀ x ∈ ({v, a2, b2, c2} : Finset V), ∀ w : V, F2.Adj x w →
            w ∉ ({v, a2, b2, c2} : Finset V) → 0 < ends P2 w := by
          intro x hx2 w hxw hw2
          have hxwG : G.Adj x w := by
            rcases hxw with (hH | ⟨_, hLu⟩) | ⟨_, hEq2⟩
            · exact hH.1
            · exact (Finset.disjoint_left.mp h4_disj (hLu_supp _ hLu x (by simp)) hx2).elim
            · simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq2
              rcases hEq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv.symm; exact huv
          by_cases hwu : w = u
          · rw [hwu]
            have h1 := htr_vu u; simp [huv.ne] at h1; omega
          · have hw_not1 : w ∉ ({u, a1, b1, c1} : Finset V) := by
              simp only [mem_insert, mem_singleton, not_or]
              refine ⟨hwu, ?_, ?_, ?_⟩
              · intro h; rw [h] at hxwG; simp only [mem_insert, mem_singleton] at hx2
                rcases hx2 with hxv | hT2
                · rw [hxv] at hxwG; exact hv_not_T1 a1 (by simp) hxwG
                · exact hno_cross_T a1 (by simp) x (by simpa using hT2) hxwG.symm
              · intro h; rw [h] at hxwG; simp only [mem_insert, mem_singleton] at hx2
                rcases hx2 with hxv | hT2
                · rw [hxv] at hxwG; exact hv_not_T1 b1 (by simp) hxwG
                · exact hno_cross_T b1 (by simp) x (by simpa using hT2) hxwG.symm
              · intro h; rw [h] at hxwG; simp only [mem_insert, mem_singleton] at hx2
                rcases hx2 with hxv | hT2
                · rw [hxv] at hxwG; exact hv_not_T1 c1 (by simp) hxwG
                · exact hno_cross_T c1 (by simp) x (by simpa using hT2) hxwG.symm
            have hwv : w ≠ v := fun h => hw2 (by simp [h])
            have h1 := htr_vu w; simp only [hwu, hwv, ite_false, add_zero] at h1
            rw [h1, hP1oth w hw_not1]
            exact deg_odd_imp_ends_pos hP0 (hout_odd x (mem_union_right _ hx2) w hxwG (by rw [mem_union]; push Not; exact ⟨hw_not1, hw2⟩))
        change PathDecomposition F2 P2 at hP2
        obtain ⟨P3, hP3, hP3len, _, _⟩ := hLu_restore F2 P2 v a2 b2 c2 Lv hP2 hab2 hac2 hbc2 hva2 hvb2 hvc2
          hLv_cases_F2 hLv_not_F2
          (hP2_pos2 v (by simp)) (hP2_pos2 a2 (by simp)) (hP2_pos2 b2 (by simp)) (hP2_pos2 c2 (by simp))
          hout_F2
        have hG_eq : addEdges F2 (Lv : Set (Sym2 V)) = G := by
          ext x y; simp only [F2, F1, H, addEdges, deleteEdges, F, Finset.coe_insert, Finset.coe_union,
            Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff, Sym2.eq_swap (a := v) (b := u)]
          constructor
          · rintro (((⟨hG, _⟩ | ⟨_, hLu⟩) | ⟨_, hEq⟩) | ⟨_, hLv⟩)
            · exact hG
            · exact hLu_G _ hLu
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
            · exact hLv_G _ hLv
          · intro hG
            by_cases h1 : s(x, y) ∈ Lv
            · exact Or.inr ⟨hG.ne, h1⟩
            · by_cases h2 : s(x, y) = s(u, v)
              · exact Or.inl (Or.inr ⟨hG.ne, h2⟩)
              · by_cases h3 : s(x, y) ∈ Lu
                · exact Or.inl (Or.inl (Or.inr ⟨hG.ne, h3⟩))
                · exact Or.inl (Or.inl (Or.inl ⟨hG, by push Not; exact ⟨h2, h3, h1⟩⟩))
        rw [hG_eq] at hP3
        have hact_le : NonIsolatedCount H ≤ NonIsolatedCount G := by
          refine card_le_card fun w hw => ?_
          obtain ⟨z, hz⟩ := (mem_active_iff H).mp hw; exact (mem_active_iff G).mpr ⟨z, hz.1⟩
        exact hnoFloor ⟨P3, hP3, by omega⟩
      -- **Final Deduction:** Connectedness forces a single triangle `T0`, giving `IsSET G`!
      obtain ⟨a0, ha0E⟩ := heven_ne
      let T0 := jComp a0
      have hT0_props := hjComp_props a0 ha0E |>.resolve_left (by
        dsimp only [jComp]; rw [card_insert_of_notMem (fun h => ((mem_evenNbr_iff_bs.mp h).1).ne rfl),
          (hJ_all_tri a0 ha0E).1]; omega)
      let inT0 : V → Prop := fun w => w ∈ T0 ∨ ∃ a ∈ evenNbr G w, jComp a = T0
      have hinT0_closed : ∀ x y : V, G.Adj x y → inT0 x → inT0 y := by
        intro x y hxy hx
        by_cases hyE : y ∈ evenActive G
        · left
          rcases hx with hxT0 | ⟨a, ha, hja⟩
          · have hxE : x ∈ evenActive G := (hT0_props.2 x hxT0).1
            have hy_in : y ∈ jComp x := mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxy, hyE⟩)
            rw [(hT0_props.2 x hxT0).2.1] at hy_in; exact hy_in
          · by_cases hxE : x ∈ evenActive G
            · have hjeq := (hjComp_props a (mem_evenNbr_iff_bs.mp ha).2 |>.resolve_left (by
                dsimp only [jComp]; rw [card_insert_of_notMem (fun h => ((mem_evenNbr_iff_bs.mp h).1).ne rfl),
                  (hJ_all_tri a (mem_evenNbr_iff_bs.mp ha).2).1]; omega)).2 x (hja.symm ▸ (hja ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp ha).1.symm, hxE⟩))) |>.2.1
              have hy_in : y ∈ jComp x := mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxy, hyE⟩)
              rw [hjeq, hja] at hy_in; exact hy_in
            · have hx_odd : (nbr G x).card % 2 = 1 := by
                have hpos : 0 < (nbr G x).card := Finset.card_pos.mpr ⟨y, (mem_nbr G).mpr hxy⟩
                by_contra h; exact hxE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
              have h1 := hClaim5 x hx_odd
              have hy_in_u : y ∈ evenNbr G x := mem_evenNbr_iff_bs.mpr ⟨hxy, hyE⟩
              have hcard1 : ((evenNbr G x).image jComp).card = 1 := by
                have := Finset.card_pos.mpr ⟨jComp a, mem_image.mpr ⟨a, ha, rfl⟩⟩; omega
              obtain ⟨T', hT'⟩ := Finset.card_eq_one.mp hcard1
              have hjeq : jComp y = jComp a :=
                (mem_singleton.mp (hT' ▸ mem_image.mpr ⟨y, hy_in_u, rfl⟩)).trans
                  (mem_singleton.mp (hT' ▸ mem_image.mpr ⟨a, ha, rfl⟩)).symm
              exact hja ▸ hjeq ▸ mem_insert_self y _
        · right
          have hy_odd : (nbr G y).card % 2 = 1 := by
            have hpos : 0 < (nbr G y).card := Finset.card_pos.mpr ⟨x, (mem_nbr G).mpr hxy.symm⟩
            by_contra h; exact hyE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
          obtain ⟨b, hb⟩ := hClaim8 y hy_odd
          rcases hx with hxT0 | ⟨a, ha, hja⟩
          · have hxE : x ∈ evenActive G := (hT0_props.2 x hxT0).1
            exact ⟨x, mem_evenNbr_iff_bs.mpr ⟨hxy.symm, hxE⟩, (hT0_props.2 x hxT0).2.1⟩
          · by_cases hxE : x ∈ evenActive G
            · have hxT0 : x ∈ T0 := hja ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp ha).1.symm, hxE⟩)
              exact ⟨x, mem_evenNbr_iff_bs.mpr ⟨hxy.symm, hxE⟩, (hT0_props.2 x hxT0).2.1⟩
            · have hx_odd : (nbr G x).card % 2 = 1 := by
                have hpos : 0 < (nbr G x).card := Finset.card_pos.mpr ⟨y, (mem_nbr G).mpr hxy⟩
                by_contra h; exact hxE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
              exact ⟨b, hb, (hClaim10 x y hx_odd hy_odd hxy a ha b hb).symm.trans hja⟩
      have hE_eq_T0 : evenActive G = T0 := by
        ext v; constructor
        · intro hvE
          have ha0A : a0 ∈ active G := mem_filter.mpr ⟨mem_univ a0, (mem_evenActive_iff_bs.mp ha0E).1⟩
          have hvA : v ∈ active G := mem_filter.mpr ⟨mem_univ v, (mem_evenActive_iff_bs.mp hvE).1⟩
          obtain ⟨q⟩ := hconn a0 ha0A v hvA
          have hv_in : inT0 v := by
            have hgen : ∀ {x y : V} (p : G.Walk x y), inT0 x → inT0 y := by
              intro x y p; induction p with
              | nil => exact id
              | @cons x1 y1 _ hxy _ ihq => intro hx; exact ihq (hinT0_closed x1 y1 hxy hx)
            exact hgen q (Or.inl (mem_insert_self a0 _))
          rcases hv_in with hvT0 | ⟨a, ha, hja⟩
          · exact hvT0
          · exact hja ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp ha).1.symm, hvE⟩)
        · intro hvT0; exact (hT0_props.2 v hvT0).1
      have hIS : IsSET G := by
        refine ⟨hconn, by rw [hE_eq_T0]; exact hT0_props.1, fun x hx y hy hne => ?_, fun u hu_odd => ?_⟩
        · rw [hE_eq_T0] at hx hy; exact (hT0_props.2 x hx).2.2 y hy hne
        · have hne_ev := hClaim8 u hu_odd
          have hpos := Finset.card_pos.mpr hne_ev
          have hne1 := hClaim2 u; omega
      exact hnoSET hIS
  exact hmain (edgeCount G) G rfl hsub hconn

/-- **Botler-Sambinelli Theorem B (Multi-Component Form):**
    Every finite simple graph `G` with `SubcubicEven G` and `NoSETComp G` satisfies `FloorBound G`. -/
theorem botler_sambinelli_components (G : SimpleGraph V)
    (hsub : SubcubicEven G) (hnoSET : NoSETComp G) :
    FloorBound G :=
  floorBound_of_noSETComp_lt (m := edgeCount G + 1)
    (fun _ _ H _ hsubH hconnH => botler_sambinelli_connected H hsubH hconnH)
    (edgeCount G) G rfl (Nat.lt_succ_self _) hsub hnoSET

end TheoremB

end
end Gallai
