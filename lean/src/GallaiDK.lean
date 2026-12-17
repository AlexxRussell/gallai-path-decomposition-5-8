import GallaiBridge
import GallaiRotations
import GallaiDegTwo
import GallaiLovasz
import GallaiPacket7

/-!
# GallaiDK: Star-Batching Lift and Dean-Kouider Bound (Lemma 8)

Proves:
1. `star_batch7_lift`: deleting an admissible star `xZ` has `Lift (deleteStar G x Z) G ((Z.card / 2 + 6) / 7)`.
2. `dean_kouider` (`BOUND_33_50_COMPLETE.md` §7, Lemma 8):
   every finite simple graph `G` admits a path decomposition `P` with
   `6 * P.length + OddVertexCount G ≤ 4 * NonIsolatedCount G`.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Graph, Multiset, and Vertex-Sum Helpers -/

section Helpers

variable {V : Type*}

lemma mem_evenActive_iff_dk [Fintype V] {G : SimpleGraph V} {x : V} :
    x ∈ evenActive G ↔ 0 < (nbr G x).card ∧ (nbr G x).card % 2 = 0 := by
  simp [evenActive]

lemma mem_evenNbr_iff_dk [Fintype V] {G : SimpleGraph V} {x y : V} :
    y ∈ evenNbr G x ↔ G.Adj x y ∧ y ∈ evenActive G := by
  simp [evenNbr, mem_nbr]

lemma accounts_of_multiset_eq_dk {G : SimpleGraph V} {L₁ L₂ : List (Sym2 V)}
    (h1 : Accounts G L₁) (heq : (↑L₂ : Multiset (Sym2 V)) = ↑L₁) : Accounts G L₂ := by
  refine ⟨Multiset.coe_nodup.mp (heq ▸ Multiset.coe_nodup.mpr h1.1), fun e => ?_⟩
  rw [← Multiset.mem_coe, heq, Multiset.mem_coe]
  exact h1.2 e

lemma addStar_deleteStar_eq [Fintype V] {G : SimpleGraph V} {x : V} {Z : Finset V} (hZ : Z ⊆ nbr G x) :
    addStar (deleteStar G x Z) x Z = G := by
  ext u v
  simp only [addStar, addEdges, deleteStar, deleteEdges]
  constructor
  · rintro (⟨hG, _⟩ | ⟨_, z, hz, hEq⟩)
    · exact hG
    · have hGxz : G.Adj x z := (mem_nbr G).mp (hZ hz)
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hGxz
      · exact hGxz.symm
  · intro hG
    by_cases hmem : ∃ z ∈ Z, s(u, v) = s(x, z)
    · obtain ⟨z, hz, hEq⟩ := hmem
      exact Or.inr ⟨hG.ne, z, hz, hEq⟩
    · exact Or.inl ⟨hG, hmem⟩

lemma addEdges_deleteEdge_eq {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) :
    addEdges (deleteEdges G {s(x, y)}) {s(x, y)} = G := by
  ext u v
  simp only [addEdges, deleteEdges, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hG, _⟩ | ⟨_, hEq⟩)
    · exact hG
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
  · intro hG
    by_cases hEq : s(u, v) = s(x, y)
    · exact Or.inr ⟨hG.ne, hEq⟩
    · exact Or.inl ⟨hG, hEq⟩

lemma card_nbr_deleteEdge [Fintype V] {G : SimpleGraph V} {x a : V} (hxa : G.Adj x a) (v : V) :
    (nbr (deleteEdges G {s(x, a)}) v).card =
      (nbr G v).card - (if v = x ∨ v = a then 1 else 0) := by
  have heq_star : deleteEdges G {s(x, a)} = deleteStar G x {a} := by
    ext u w
    simp [deleteStar, deleteEdges]
  rw [heq_star, card_nbr_deleteStar (Finset.singleton_subset_iff.mpr ((mem_nbr G).mpr hxa)) v]
  by_cases hvx : v = x
  · subst hvx; simp
  · by_cases hva : v = a
    · subst hva; simp [hvx]
    · simp [hvx, hva]

lemma card_nbr_attachLeaf_none [Fintype V] (G : SimpleGraph V) (b : V) :
    (nbr (attachLeaf G b) none).card = 1 := by
  have heq : nbr (attachLeaf G b) none = {some b} := by
    ext u; cases u <;> simp [mem_nbr, attachLeaf]
  rw [heq, card_singleton]

lemma card_nbr_attachLeaf_some [Fintype V] (G : SimpleGraph V) (b w : V) :
    (nbr (attachLeaf G b) (some w)).card = (nbr G w).card + if w = b then 1 else 0 := by
  by_cases hwb : w = b
  · subst hwb
    have heq : nbr (attachLeaf G w) (some w) = insert none ((nbr G w).image some) := by
      ext u; cases u <;> simp [mem_nbr, attachLeaf]
    rw [heq, card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective V)]
    simp
  · have heq : nbr (attachLeaf G b) (some w) = (nbr G w).image some := by
      ext u; cases u <;> simp [mem_nbr, attachLeaf, hwb]
    rw [heq, card_image_of_injective _ (Option.some_injective V)]
    simp [hwb]

lemma nonIsolatedCount_eq_sum [Fintype V] (G : SimpleGraph V) :
    NonIsolatedCount G = ∑ v : V, if 0 < (nbr G v).card then 1 else 0 := by
  rw [NonIsolatedCount, active, Finset.card_filter]

lemma oddVertexCount_eq_sum [Fintype V] (G : SimpleGraph V) :
    OddVertexCount G = ∑ v : V, if (nbr G v).card % 2 = 1 then 1 else 0 := by
  rw [OddVertexCount, Finset.card_filter]

lemma even_degree_ge_two [Fintype V] {G : SimpleGraph V} {x : V} (hx : x ∈ evenActive G) :
    2 ≤ (nbr G x).card := by
  have h := mem_evenActive_iff_dk.mp hx
  omega

/-- Twice the number of edges in the subgraph induced by `evenActive G`. -/
def evenEdgeCount [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ x ∈ evenActive G, (evenNbr G x).card

lemma evenEdgeCount_lt_of_sub [Fintype V] {G H : SimpleGraph V}
    (hsubE : evenActive H ⊆ evenActive G)
    (hsubN : ∀ v ∈ evenActive H, evenNbr H v ⊆ evenNbr G v)
    {x₀ : V} (hx₀ : x₀ ∈ evenActive G)
    (hdrop : (x₀ ∉ evenActive H ∧ 0 < (evenNbr G x₀).card) ∨
      (x₀ ∈ evenActive H ∧ (evenNbr H x₀).card < (evenNbr G x₀).card)) :
    evenEdgeCount H < evenEdgeCount G := by
  unfold evenEdgeCount
  have hle_on : ∀ v ∈ evenActive H, (evenNbr H v).card ≤ (evenNbr G v).card :=
    fun v hv => card_le_card (hsubN v hv)
  rcases hdrop with ⟨hx_not, hx_pos⟩ | ⟨hx_in, hx_lt⟩
  · calc ∑ v ∈ evenActive H, (evenNbr H v).card
        ≤ ∑ v ∈ evenActive H, (evenNbr G v).card := Finset.sum_le_sum hle_on
      _ ≤ ∑ v ∈ (evenActive G).erase x₀, (evenNbr G v).card := by
          refine Finset.sum_le_sum_of_subset ?_
          intro v hv
          exact mem_erase.mpr ⟨fun h => hx_not (h ▸ hv), hsubE hv⟩
      _ < (evenNbr G x₀).card + ∑ v ∈ (evenActive G).erase x₀, (evenNbr G v).card := by omega
      _ = ∑ v ∈ evenActive G, (evenNbr G v).card :=
          Finset.add_sum_erase (evenActive G) (fun v => (evenNbr G v).card) hx₀
  · exact (Finset.sum_lt_sum hle_on ⟨x₀, hx_in, hx_lt⟩).trans_le
      (Finset.sum_le_sum_of_subset hsubE)

lemma evenEdgeCount_lt_of_opt [Fintype V] {G : SimpleGraph V} {H : SimpleGraph (Option V)}
    (hnone : none ∉ evenActive H)
    (hsubE : ∀ v : V, some v ∈ evenActive H → v ∈ evenActive G)
    (hsubN : ∀ v : V, some v ∈ evenActive H → evenNbr H (some v) ⊆ (evenNbr G v).image some)
    {x₀ : V} (hx₀ : x₀ ∈ evenActive G) (hx₀_not : some x₀ ∉ evenActive H)
    (hx₀_pos : 0 < (evenNbr G x₀).card) :
    evenEdgeCount H < evenEdgeCount G := by
  unfold evenEdgeCount
  let S : Finset V := (evenActive G).filter fun v => some v ∈ evenActive H
  have himg : evenActive H = S.image some := by
    ext u
    cases u with
    | none => simp [hnone]
    | some v =>
      simp only [S, mem_image, mem_filter, Option.some.injEq, exists_eq_right]
      exact ⟨fun h => ⟨hsubE v h, h⟩, fun h => h.2⟩
  have hS_sub : S ⊆ (evenActive G).erase x₀ := by
    intro v hv
    have ⟨hvG, hvH⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨fun h => hx₀_not (h ▸ hvH), hvG⟩
  calc ∑ u ∈ evenActive H, (evenNbr H u).card
      = ∑ v ∈ S, (evenNbr H (some v)).card := by
        rw [himg, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    _ ≤ ∑ v ∈ S, (evenNbr G v).card := by
        refine Finset.sum_le_sum fun v hv => ?_
        calc (evenNbr H (some v)).card
            ≤ ((evenNbr G v).image some).card := card_le_card (hsubN v (mem_filter.mp hv).2)
          _ = (evenNbr G v).card := card_image_of_injective _ (Option.some_injective V)
    _ ≤ ∑ v ∈ (evenActive G).erase x₀, (evenNbr G v).card := Finset.sum_le_sum_of_subset hS_sub
    _ < (evenNbr G x₀).card + ∑ v ∈ (evenActive G).erase x₀, (evenNbr G v).card := by omega
    _ = ∑ v ∈ evenActive G, (evenNbr G v).card :=
        Finset.add_sum_erase (evenActive G) (fun v => (evenNbr G v).card) hx₀

/-- Replace the cycles `C` in `Mixed G R C` by a `PathCover (cyclesBag C) b`. -/
lemma pathDecomposition_of_mixed_cover {G : SimpleGraph V} {R C : List (List V)} {b : ℕ}
    (hm : Mixed G R C) (hcov : PathCover (cyclesBag C) b) :
    ∃ P : List (List V), PathDecomposition G P ∧ P.length ≤ R.length + b := by
  obtain ⟨Q, hQlen, hQval, hQbag⟩ := hcov
  have hbag_eq : (↑((R ++ Q).flatMap steps) : Multiset (Sym2 V)) =
      ↑(R.flatMap steps ++ C.flatMap cycleSteps) := by
    simp only [List.flatMap_append, ← Multiset.coe_add, hQbag, cyclesBag]
  have hacc : Accounts G ((R ++ Q).flatMap steps) := accounts_of_multiset_eq_dk hm.2.2 hbag_eq
  refine ⟨R ++ Q, ⟨fun q hq => ?_, hacc⟩, by simp only [List.length_append]; omega⟩
  rcases List.mem_append.mp hq with hqR | hqQ
  · exact hm.1 q hqR
  · obtain ⟨hlen, hnd⟩ := hQval q hqQ
    refine ⟨hlen, hnd, fun e he => (hacc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩

/-- Extract `CyclePatch C` from `Mixed G R C`. -/
lemma cyclePatch_of_mixed {G : SimpleGraph V} {R C : List (List V)} (hm : Mixed G R C) :
    CyclePatch C := by
  refine ⟨fun c hc => ⟨(hm.2.1 c hc).1, (hm.2.1 c hc).2.1⟩, ?_⟩
  exact Multiset.coe_nodup.mpr (List.nodup_append.mp hm.2.2.1).2.1

end Helpers

/-! ## Section 2: `star_batch7_lift` and `pair_edge` -/

section StarLiftAndPairEdge

variable {V : Type*} [Fintype V]

/-- **Star + 7-Batching Lift:** deleting an admissible star `xZ` (where all leaves of `Z` are even
    and all remaining neighbours of `x` are odd) lifts back with at most `(Z.card / 2 + 6) / 7`
    extra paths! -/
theorem star_batch7_lift {G : SimpleGraph V} {x : V} {Z : Finset V}
    (hZ : Z ⊆ nbr G x)
    (hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0)
    (hXodd : ∀ y ∈ nbr G x, y ∉ Z → (nbr G y).card % 2 = 1) :
    Lift (deleteStar G x Z) G ((Z.card / 2 + 6) / 7) := by
  intro P hP
  let H := deleteStar G x Z
  have hxZ : x ∉ Z := fun hx => ((mem_nbr G).mp (hZ hx)).ne rfl
  have hfresh : FreshStar H x Z :=
    ⟨hxZ, fun z hz h => h.2 ⟨z, hz, rfl⟩⟩
  have hends : ∀ v ∈ nbr H x ∪ Z, 0 < ends P v := by
    intro v hv
    apply odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H P).mp hP)
    rcases mem_union.mp hv with hv_nbr | hvZ
    · have hGv : G.Adj x v := ((mem_nbr H).mp hv_nbr).1
      have hv_notZ : v ∉ Z := fun h => ((mem_nbr H).mp hv_nbr).2 ⟨v, h, rfl⟩
      change (nbr (deleteStar G x Z) v).card % 2 = 1
      rw [card_nbr_deleteStar hZ v, if_neg hGv.ne.symm, if_neg hv_notZ]
      exact hXodd v ((mem_nbr G).mpr hGv) hv_notZ
    · have hvx : v ≠ x := fun h => hxZ (h ▸ hvZ)
      change (nbr (deleteStar G x Z) v).card % 2 = 1
      rw [card_nbr_deleteStar hZ v, if_neg hvx, if_pos hvZ]
      have := hZeven v hvZ
      omega
  obtain ⟨R, C, hm, hcom, hlen_sum, hC_le, _⟩ := star hP hfresh hends
  rw [addStar_deleteStar_eq hZ] at hm
  have hcov : PathCover (cyclesBag C) (C.length + (C.length + 6) / 7) :=
    batch7 (cyclePatch_of_mixed hm) hcom
  obtain ⟨P', hP', hP'len⟩ := pathDecomposition_of_mixed_cover hm hcov
  refine ⟨P', hP', ?_⟩
  have hCle' : C.length ≤ Z.card / 2 := by omega
  have hdiv : (C.length + 6) / 7 ≤ (Z.card / 2 + 6) / 7 := Nat.div_le_div_right (by omega)
  omega

omit [Fintype V] in
/-- **Pair-Edge Restoration (`BOUND_33_50_COMPLETE.md` §7):**
    Given `Mixed G2 R (C2 ++ C1)` with `Common x C2`, `C2.length ≤ 1`, `Common y C1`, `C1.length ≤ 1`,
    and a missing edge `s(x, y)` (`x ≠ y`, `¬ G2.Adj x y`), produces a `PathDecomposition` of
    `addEdges G2 {s(x, y)}` of size at most `R.length + C2.length + C1.length + 1`! -/
private lemma pair_edge {G2 : SimpleGraph V} {x y : V} (hxy : x ≠ y) (hnadj : ¬ G2.Adj x y)
    {R C2 C1 : List (List V)}
    (hm : Mixed G2 R (C2 ++ C1))
    (hcom2 : Common x C2) (hC2len : C2.length ≤ 1)
    (hcom1 : Common y C1) (hC1len : C1.length ≤ 1) :
    ∃ P' : List (List V),
      PathDecomposition (addEdges G2 {s(x, y)}) P' ∧
      P'.length ≤ R.length + C2.length + C1.length + 1 := by
  have hstepA : ∃ (p1 : List V) (extra1 : List (List V)),
      (p1 = [x, y] ∨ ∃ u : V, u ≠ x ∧ u ≠ y ∧ p1 = [u, x, y]) ∧
      extra1.length = C2.length ∧
      (∀ q ∈ extra1, 2 ≤ q.length ∧ q.Nodup) ∧
      (↑(steps p1) : Multiset (Sym2 V)) + ↑(extra1.flatMap steps) =
        s(x, y) ::ₘ cyclesBag C2 := by
    cases C2 with
    | nil =>
      refine ⟨[x, y], [], Or.inl rfl, rfl, by simp, ?_⟩
      simp [cyclesBag, steps]
    | cons cx C2t =>
      have hC2t : C2t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hC2len; omega)
      subst hC2t
      have hcx : SimpleCycle G2 cx := hm.2.1 cx (by simp)
      have hx_cx : x ∈ cx := hcom2 cx List.mem_cons_self
      obtain ⟨u, _, _, _, _, hux, _, hunbr⟩ := cycle_two_nbrs hcx.1 hcx.2.1 hx_cx
      have hxu_e : s(x, u) ∈ cycleSteps cx := (hunbr u).mpr (Or.inl rfl)
      have huy : u ≠ y := fun h => hnadj (h ▸ hcx.2.2 s(x, u) hxu_e)
      obtain ⟨ox, hoxlen, hoxnd, _, _, hoxbag⟩ := open_cycle_at_edge hcx.1 hcx.2.1 hxu_e
      refine ⟨[u, x, y], [ox], Or.inr ⟨u, hux, huy, rfl⟩, rfl, ?_, ?_⟩
      · intro q hq; simp only [List.mem_singleton] at hq; subst hq
        have h3 := hcx.1; exact ⟨by omega, hoxnd⟩
      · simp only [cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          steps_cons_cons, steps_singleton, ← Multiset.cons_coe, Multiset.coe_nil, hoxbag,
          Sym2.eq_swap (a := u) (b := x)]
        simp only [Multiset.cons_add, Multiset.zero_add]
        rw [Multiset.cons_swap]
  obtain ⟨p1, extra1, hp1_shape, hextra1_len, hextra1_val, hbagA⟩ := hstepA
  have hstepB : ∃ (p2 : List V) (extra2 : List (List V)),
      2 ≤ p2.length ∧ p2.Nodup ∧
      extra2.length = C1.length ∧
      (∀ q ∈ extra2, 2 ≤ q.length ∧ q.Nodup) ∧
      (↑(steps p2) : Multiset (Sym2 V)) + ↑(extra2.flatMap steps) =
        ↑(steps p1) + cyclesBag C1 := by
    cases C1 with
    | nil =>
      have hp1_ok : 2 ≤ p1.length ∧ p1.Nodup := by
        rcases hp1_shape with rfl | ⟨u, hux, huy, rfl⟩
        · exact ⟨by simp, by simp [hxy]⟩
        · exact ⟨by simp, by simp [hux, huy, hxy]⟩
      refine ⟨p1, [], hp1_ok.1, hp1_ok.2, rfl, by simp, by simp [cyclesBag]⟩
    | cons cy C1t =>
      have hC1t : C1t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hC1len; omega)
      subst hC1t
      have hcy : SimpleCycle G2 cy := hm.2.1 cy (by simp)
      have hy_cy : y ∈ cy := hcom1 cy List.mem_cons_self
      obtain ⟨v1, v2, _, _, hv12, hv1y, hv2y, hvnbr⟩ := cycle_two_nbrs hcy.1 hcy.2.1 hy_cy
      have hv1_e : s(y, v1) ∈ cycleSteps cy := (hvnbr v1).mpr (Or.inl rfl)
      have hv2_e : s(y, v2) ∈ cycleSteps cy := (hvnbr v2).mpr (Or.inr rfl)
      have hv1x : v1 ≠ x := fun h => hnadj (h ▸ (hcy.2.2 s(y, v1) hv1_e).symm)
      have hv2x : v2 ≠ x := fun h => hnadj (h ▸ (hcy.2.2 s(y, v2) hv2_e).symm)
      have hex_v : ∃ v : V, s(y, v) ∈ cycleSteps cy ∧ v ∉ p1 := by
        rcases hp1_shape with rfl | ⟨u, _, _, rfl⟩
        · exact ⟨v1, hv1_e, by simp [hv1x, hv1y]⟩
        · by_cases h1 : v1 = u
          · have hv2u : v2 ≠ u := fun h => hv12 (h1.trans h.symm)
            exact ⟨v2, hv2_e, by simp [hv2u, hv2x, hv2y]⟩
          · exact ⟨v1, hv1_e, by simp [h1, hv1x, hv1y]⟩
      obtain ⟨v, hyv_e, hv_notp1⟩ := hex_v
      obtain ⟨oy, hoylen, hoynd, _, _, hoybag⟩ := open_cycle_at_edge hcy.1 hcy.2.1 hyv_e
      have hp1_ok : 2 ≤ p1.length ∧ p1.Nodup ∧ p1 ≠ [] ∧ p1.getLast (by rcases hp1_shape with rfl | ⟨_, _, _, rfl⟩ <;> simp) = y := by
        rcases hp1_shape with rfl | ⟨u, hux, huy, rfl⟩
        · exact ⟨by simp, by simp [hxy], by simp, rfl⟩
        · exact ⟨by simp, by simp [hux, huy, hxy], by simp, rfl⟩
      have hp2_nd : (p1 ++ [v]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hp1_ok.2.1, List.nodup_singleton v, fun a ha b hb hEq =>
          hv_notp1 ((List.mem_singleton.mp hb ▸ hEq) ▸ ha)⟩
      have hsteps_p2 : steps (p1 ++ [v]) = steps p1 ++ [s(y, v)] := by
        have hne : p1 ≠ [] := hp1_ok.2.2.1
        simpa [hp1_ok.2.2.2] using steps_snoc hne v
      refine ⟨p1 ++ [v], [oy], by simp; omega, hp2_nd, rfl, ?_, ?_⟩
      · intro q hq; simp only [List.mem_singleton] at hq; subst hq
        have h3 := hcy.1; exact ⟨by omega, hoynd⟩
      · simp only [cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hsteps_p2, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil, hoybag]
        simp only [Multiset.add_cons, Multiset.add_zero]
        rw [Multiset.cons_add, add_comm]
  obtain ⟨p2, extra2, hp2len, hp2nd, hextra2_len, hextra2_val, hbagB⟩ := hstepB
  let P' := R ++ p2 :: (extra1 ++ extra2)
  have hbag_all : (↑(P'.flatMap steps) : Multiset (Sym2 V)) =
      s(x, y) ::ₘ ↑(R.flatMap steps ++ (C2 ++ C1).flatMap cycleSteps) := by
    simp only [P', List.flatMap_append, List.flatMap_cons, ← Multiset.coe_add]
    change (↑(R.flatMap steps) : Multiset (Sym2 V)) +
        (↑(steps p2) + (↑(extra1.flatMap steps) + ↑(extra2.flatMap steps))) =
      s(x, y) ::ₘ (↑(R.flatMap steps) + (cyclesBag C2 + cyclesBag C1))
    calc (↑(R.flatMap steps) : Multiset (Sym2 V)) + (↑(steps p2) + (↑(extra1.flatMap steps) + ↑(extra2.flatMap steps)))
        = ↑(R.flatMap steps) + ((↑(steps p2) + ↑(extra2.flatMap steps)) + ↑(extra1.flatMap steps)) := by ac_rfl
      _ = ↑(R.flatMap steps) + ((↑(steps p1) + ↑(extra1.flatMap steps)) + cyclesBag C1) := by rw [hbagB]; ac_rfl
      _ = ↑(R.flatMap steps) + ((s(x, y) ::ₘ cyclesBag C2) + cyclesBag C1) := by rw [hbagA]
      _ = s(x, y) ::ₘ (↑(R.flatMap steps) + (cyclesBag C2 + cyclesBag C1)) := by
          simp only [Multiset.cons_add, Multiset.add_cons]
  have hxy_not : s(x, y) ∉ R.flatMap steps ++ (C2 ++ C1).flatMap cycleSteps := by
    rw [hm.2.2.2, mem_edgeSet]; exact hnadj
  have hP'_nd : (P'.flatMap steps).Nodup := by
    apply Multiset.coe_nodup.mp
    rw [hbag_all, Multiset.nodup_cons]
    exact ⟨by simpa using hxy_not, Multiset.coe_nodup.mpr hm.2.2.1⟩
  have hP'_acc : Accounts (addEdges G2 {s(x, y)}) (P'.flatMap steps) := by
    refine ⟨hP'_nd, fun e => ?_⟩
    rw [← Multiset.mem_coe, hbag_all, Multiset.mem_cons, Multiset.mem_coe, hm.2.2.2]
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    simp only [mem_edgeSet, addEdges, Set.mem_singleton_iff]
    constructor
    · rintro (hEq | hG2)
      · exact Or.inr ⟨by
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy
          · exact hxy.symm, hEq⟩
      · exact Or.inl hG2
    · rintro (hG2 | ⟨_, hEq⟩)
      · exact Or.inr hG2
      · exact Or.inl hEq
  refine ⟨P', ⟨fun q hq => ?_, hP'_acc⟩, ?_⟩
  · have hq_ok : 2 ≤ q.length ∧ q.Nodup := by
      rcases List.mem_append.mp hq with hqR | hqrest
      · exact ⟨(hm.1 q hqR).1, (hm.1 q hqR).2.1⟩
      · rcases List.mem_cons.mp hqrest with rfl | hqex
        · exact ⟨hp2len, hp2nd⟩
        · rcases List.mem_append.mp hqex with h1 | h2
          · exact hextra1_val q h1
          · exact hextra2_val q h2
    exact ⟨hq_ok.1, hq_ok.2, fun e he => (hP'_acc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩
  · simp only [P', List.length_append, List.length_cons, hextra1_len, hextra2_len]
    omega

/-- Extract the path-only subgraph `F` of `Mixed G1 R1 C1` and recombine a `star` call on `F`
    with the untouched cycles `C1` (needed for the Double Star step). -/
private lemma combine_star_on_pathPart
    {G1 : SimpleGraph V} {R1 C1 : List (List V)} (hm1 : Mixed G1 R1 C1)
    {x : V} {X : Finset V} (hfresh : FreshStar G1 x X)
    (hends : ∀ v ∈ nbr G1 x ∪ X, 0 < ends R1 v) :
    ∃ R2 C2 : List (List V),
      Mixed (addStar G1 x X) R2 (C2 ++ C1) ∧
      Common x C2 ∧
      R2.length + C2.length = R1.length ∧
      2 * C2.length ≤ X.card := by
  let F1 := graphOfSym2 (· ∈ R1.flatMap steps)
  have hnd_app := List.nodup_append.mp hm1.2.2.1
  have hdisj : ∀ e, e ∈ R1.flatMap steps → e ∉ C1.flatMap cycleSteps :=
    fun e heR heC => hnd_app.2.2 e heR e heC rfl
  have hF1_edges : ∀ e, e ∈ F1.edgeSet ↔ e ∈ R1.flatMap steps := by
    intro e
    rw [mem_edgeSet_graphOfSym2]
    refine ⟨fun h => h.2, fun heR => ⟨?_, heR⟩⟩
    have hG1 : e ∈ G1.edgeSet := (hm1.2.2.2 e).mp (List.mem_append_left _ heR)
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    rw [Sym2.mk_isDiag_iff]; exact hG1.ne
  have hF1_le : F1 ≤ G1 := fun u v hF =>
    (hm1.2.2.2 s(u, v)).mp (List.mem_append_left _ ((hF1_edges s(u, v)).mp hF))
  have hF1_pd : PathDecomposition F1 R1 :=
    ⟨fun p hp => ⟨(hm1.1 p hp).1, (hm1.1 p hp).2.1, fun e he =>
      (hF1_edges e).mpr (List.mem_flatMap.mpr ⟨p, hp, he⟩)⟩, ⟨hnd_app.1, fun e => (hF1_edges e).symm⟩⟩
  have hfresh_F1 : FreshStar F1 x X := ⟨hfresh.1, fun z hz h => hfresh.2 z hz (hF1_le h)⟩
  have hends_F1 : ∀ v ∈ nbr F1 x ∪ X, 0 < ends R1 v := fun v hv => by
    apply hends v
    rcases mem_union.mp hv with hvF | hvX
    · exact mem_union_left _ ((mem_nbr G1).mpr (hF1_le ((mem_nbr F1).mp hvF)))
    · exact mem_union_right _ hvX
  obtain ⟨R2, C2, hm2, hcom2, hlen2, hC2_le, _⟩ := star hF1_pd hfresh_F1 hends_F1
  have hadd_le : addStar F1 x X ≤ addStar G1 x X := fun u v h => by
    rcases h with hF | hX
    · exact Or.inl (hF1_le hF)
    · exact Or.inr hX
  have hG1_le : G1 ≤ addStar G1 x X := fun _ _ h => Or.inl h
  refine ⟨R2, C2, ⟨fun p hp => ?_, fun c hc => ?_, ?_, ?_⟩, hcom2, hlen2, hC2_le⟩
  · have hsp := hm2.1 p hp
    exact ⟨hsp.1, hsp.2.1, fun e he => by
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩; exact hadd_le (hsp.2.2 _ he)⟩
  · rcases List.mem_append.mp hc with h2 | h1
    · have hsc := hm2.2.1 c h2
      exact ⟨hsc.1, hsc.2.1, fun e he => by
        rcases sym2_exists_eq e with ⟨u, v, rfl⟩; exact hadd_le (hsc.2.2 _ he)⟩
    · have hsc := hm1.2.1 c h1
      exact ⟨hsc.1, hsc.2.1, fun e he => by
        rcases sym2_exists_eq e with ⟨u, v, rfl⟩; exact hG1_le (hsc.2.2 _ he)⟩
  · rw [List.flatMap_append, ← List.append_assoc, List.nodup_append]
    refine ⟨hm2.2.2.1, hnd_app.2.1, fun e1 he1 e2 he2 hEq => ?_⟩
    subst hEq
    have h1 : e1 ∈ (addStar F1 x X).edgeSet := (hm2.2.2.2 e1).mp he1
    have h2 : e1 ∈ G1.edgeSet := (hm1.2.2.2 e1).mp (List.mem_append_right _ he2)
    rcases sym2_exists_eq e1 with ⟨u, v, rfl⟩
    rcases h1 with hF | ⟨_, z, hz, hEq'⟩
    · exact hdisj s(u, v) ((hF1_edges s(u, v)).mp hF) he2
    · rw [Sym2.eq_iff] at hEq'
      rcases hEq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hfresh.2 _ hz h2
      · exact hfresh.2 _ hz h2.symm
  · intro e
    rw [List.flatMap_append, ← List.append_assoc, List.mem_append, hm2.2.2.2 e]
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    constructor
    · rintro (hnew | hC1)
      · exact hadd_le hnew
      · exact hG1_le ((hm1.2.2.2 s(u, v)).mp (List.mem_append_right _ hC1))
    · rintro (hG1 | hX)
      · have hmem := (hm1.2.2.2 s(u, v)).mpr hG1
        rcases List.mem_append.mp hmem with hR1 | hC1
        · exact Or.inl (Or.inl ((hF1_edges s(u, v)).mpr hR1))
        · exact Or.inr hC1
      · exact Or.inl (Or.inr hX)

end StarLiftAndPairEdge

/-! ## Section 3: Five Clean Branch Lemmas for Dean-Kouider (§7) -/

section DKBranches

private def DKAt.{u} (m : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    evenEdgeCount G = m →
    ∃ P : List (List V), PathDecomposition G P ∧
      6 * P.length + OddVertexCount G ≤ 4 * NonIsolatedCount G

private lemma dk_star_arith (k : ℕ) (hk : k = 1 ∨ 5 ≤ k) :
    6 * ((k / 2 + 6) / 7) ≤ k + k % 2 := by
  omega

private lemma dk_branch_star.{u} {V : Type u} [Fintype V] (G : SimpleGraph V)
    (ih : ∀ m' < evenEdgeCount G, DKAt.{u} m')
    {x : V} (hx_ev : x ∈ evenActive G) (hk_cond : (evenNbr G x).card = 1 ∨ 5 ≤ (evenNbr G x).card) :
    ∃ P : List (List V), PathDecomposition G P ∧
      6 * P.length + OddVertexCount G ≤ 4 * NonIsolatedCount G := by
  let Z := evenNbr G x
  let H := deleteStar G x Z
  have hZsub : Z ⊆ nbr G x := filter_subset _ _
  have hxZ : x ∉ Z := fun h => ((mem_nbr G).mp (hZsub h)).ne rfl
  have hZpos : 0 < Z.card := by change 0 < (evenNbr G x).card; omega
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_dk.mp (mem_evenNbr_iff_dk.mp hz).2
  have hXodd : ∀ y ∈ nbr G x, y ∉ Z → (nbr G y).card % 2 = 1 := by
    intro y hy hyZ
    have hy_pos : 0 < (nbr G y).card := card_pos.mpr ⟨x, (mem_nbr G).mpr ((mem_nbr G).mp hy).symm⟩
    by_contra hne
    exact hyZ (mem_evenNbr_iff_dk.mpr ⟨(mem_nbr G).mp hy, mem_evenActive_iff_dk.mpr ⟨hy_pos, by omega⟩⟩)
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then (nbr G x).card - Z.card
      else if v ∈ Z then (nbr G v).card - 1
      else (nbr G v).card :=
    fun v => card_nbr_deleteStar hZsub v
  have hH_ev_sub : evenActive H ⊆ evenActive G := by
    intro v hv
    have hv_def := mem_evenActive_iff_dk.mp hv
    by_cases hvx : v = x
    · exact hvx ▸ hx_ev
    · by_cases hvZ : v ∈ Z
      · rw [hdegH v, if_neg hvx, if_pos hvZ] at hv_def
        have := hZeven v hvZ; omega
      · rw [hdegH v, if_neg hvx, if_neg hvZ] at hv_def
        exact mem_evenActive_iff_dk.mpr hv_def
  have hH_nbr_sub : ∀ v ∈ evenActive H, evenNbr H v ⊆ evenNbr G v := fun v _ w hw => by
    obtain ⟨hwH, hw_ev⟩ := mem_evenNbr_iff_dk.mp hw
    exact mem_evenNbr_iff_dk.mpr ⟨hwH.1, hH_ev_sub hw_ev⟩
  have hH_evx0 : x ∈ evenActive H → evenNbr H x = ∅ := by
    intro _
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hwH, hw_ev⟩ := mem_evenNbr_iff_dk.mp hw
    have hw_notZ : w ∉ Z := fun h => hwH.2 ⟨w, h, rfl⟩
    have hw_odd := hXodd w ((mem_nbr G).mpr hwH.1) hw_notZ
    have := mem_evenActive_iff_dk.mp (hH_ev_sub hw_ev)
    omega
  have hlt : evenEdgeCount H < evenEdgeCount G := by
    apply evenEdgeCount_lt_of_sub hH_ev_sub hH_nbr_sub hx_ev
    by_cases hxH : x ∈ evenActive H
    · exact Or.inr ⟨hxH, by rw [hH_evx0 hxH, Finset.card_empty]; exact hZpos⟩
    · exact Or.inl ⟨hxH, hZpos⟩
  obtain ⟨P0, hP0, hdk0⟩ := ih (evenEdgeCount H) hlt V H rfl
  obtain ⟨P, hP, hPlen⟩ := star_batch7_lift hZsub hZeven hXodd P0 hP0
  have hpot : 4 * NonIsolatedCount H + OddVertexCount G + (Z.card + Z.card % 2) ≤
      4 * NonIsolatedCount G + OddVertexCount H := by
    rw [nonIsolatedCount_eq_sum H, nonIsolatedCount_eq_sum G,
      oddVertexCount_eq_sum G, oddVertexCount_eq_sum H]
    have hLHS : 4 * (∑ v : V, if 0 < (nbr H v).card then 1 else 0) +
        (∑ v : V, if (nbr G v).card % 2 = 1 then 1 else 0) =
        ∑ v : V, ((if 0 < (nbr H v).card then 4 else 0) + (if (nbr G v).card % 2 = 1 then 1 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    have hRHS : 4 * (∑ v : V, if 0 < (nbr G v).card then 1 else 0) +
        (∑ v : V, if (nbr H v).card % 2 = 1 then 1 else 0) =
        ∑ v : V, ((if 0 < (nbr G v).card then 4 else 0) + (if (nbr H v).card % 2 = 1 then 1 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    rw [hLHS, hRHS]
    let bonus : V → ℕ := fun v => if v = x then Z.card % 2 else if v ∈ Z then 1 else 0
    have hbonus_sum : ∑ v : V, bonus v = Z.card + Z.card % 2 := by
      have hsplit : ∑ v : V, bonus v =
          (∑ v : V, if v = x then Z.card % 2 else 0) +
          (∑ v : V, if v ∈ Z then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvx : v = x
        · subst hvx; simp [bonus, hxZ]
        · simp [bonus, hvx]
      rw [hsplit, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
        Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp; omega
    rw [← hbonus_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hdegH v]
    by_cases hvx : v = x
    · subst hvx
      have hx_ge : Z.card ≤ (nbr G v).card := card_le_card hZsub
      have hx_def := mem_evenActive_iff_dk.mp hx_ev
      simp only [bonus, ite_true]
      split_ifs <;> omega
    · by_cases hvZ : v ∈ Z
      · have hz_def := hZeven v hvZ
        simp only [bonus, hvx, hvZ, ite_false, ite_true]
        split_ifs <;> omega
      · simp only [bonus, hvx, hvZ, ite_false]; omega
  have harith := dk_star_arith Z.card hk_cond
  exact ⟨P, hP, by omega⟩

private lemma dk_branch_deg2.{u} {V : Type u} [Fintype V] (G : SimpleGraph V)
    (ih : ∀ m' < evenEdgeCount G, DKAt.{u} m')
    {x : V} (hx_ev : x ∈ evenActive G) (hx2 : (evenNbr G x).card = 2) :
    ∃ P : List (List V), PathDecomposition G P ∧
      6 * P.length + OddVertexCount G ≤ 4 * NonIsolatedCount G := by
  obtain ⟨a, b, hab_ne, hev_eq⟩ := Finset.card_eq_two.mp hx2
  have ha_evN : a ∈ evenNbr G x := hev_eq ▸ mem_insert_self a {b}
  have hb_evN : b ∈ evenNbr G x := hev_eq ▸ mem_insert_of_mem (mem_singleton_self b)
  obtain ⟨hxa_adj, ha_ev⟩ := mem_evenNbr_iff_dk.mp ha_evN
  obtain ⟨hxb_adj, hb_ev⟩ := mem_evenNbr_iff_dk.mp hb_evN
  let H0 := deleteEdges G {s(x, a)}
  let H := attachLeaf H0 b
  have hdegH : ∀ v : V, (nbr H (some v)).card =
      (nbr G v).card - (if v = x ∨ v = a then 1 else 0) + (if v = b then 1 else 0) := fun v => by
    rw [card_nbr_attachLeaf_some H0 b v, card_nbr_deleteEdge hxa_adj v]
  have hdeg_none : (nbr H none).card = 1 := card_nbr_attachLeaf_none H0 b
  have hnone_not : none ∉ evenActive H := by rw [mem_evenActive_iff_dk, hdeg_none]; omega
  have hx_notH : some x ∉ evenActive H := by
    rw [mem_evenActive_iff_dk, hdegH x, if_pos (Or.inl rfl), if_neg hxb_adj.ne]
    have := mem_evenActive_iff_dk.mp hx_ev; omega
  have ha_notH : some a ∉ evenActive H := by
    rw [mem_evenActive_iff_dk, hdegH a, if_pos (Or.inr rfl), if_neg hab_ne]
    have := mem_evenActive_iff_dk.mp ha_ev; omega
  have hb_notH : some b ∉ evenActive H := by
    rw [mem_evenActive_iff_dk, hdegH b,
      if_neg (by rintro (h | h); exact hxb_adj.ne h.symm; exact hab_ne h.symm), if_pos rfl]
    have := mem_evenActive_iff_dk.mp hb_ev; omega
  have hsubE : ∀ v : V, some v ∈ evenActive H → v ∈ evenActive G := by
    intro v hvH
    have hvx : v ≠ x := fun h => hx_notH (h ▸ hvH)
    have hva : v ≠ a := fun h => ha_notH (h ▸ hvH)
    have hvb : v ≠ b := fun h => hb_notH (h ▸ hvH)
    have h := mem_evenActive_iff_dk.mp hvH
    rw [hdegH v, if_neg (by tauto), if_neg hvb, Nat.sub_zero, add_zero] at h
    exact mem_evenActive_iff_dk.mpr h
  have hsubN : ∀ v : V, some v ∈ evenActive H → evenNbr H (some v) ⊆ (evenNbr G v).image some := by
    intro v _ u hu
    obtain ⟨hu_adj, hu_ev⟩ := mem_evenNbr_iff_dk.mp hu
    cases u with
    | none => exact (hnone_not hu_ev).elim
    | some w => exact mem_image.mpr ⟨w, mem_evenNbr_iff_dk.mpr ⟨hu_adj.1, hsubE w hu_ev⟩, rfl⟩
  have hlt : evenEdgeCount H < evenEdgeCount G :=
    evenEdgeCount_lt_of_opt hnone_not hsubE hsubN hx_ev hx_notH (by omega)
  obtain ⟨P0, hP0, hdk0⟩ := ih (evenEdgeCount H) hlt (Option V) H rfl
  have hP0_2 : ∀ p ∈ P0, 2 ≤ p.length := fun p hp => (hP0.1 p hp).1
  have ha_oddH : (nbr H (some a)).card % 2 = 1 := by
    rw [hdegH a, if_pos (Or.inr rfl), if_neg hab_ne]; have := mem_evenActive_iff_dk.mp ha_ev; omega
  have ha_ends : 0 < ends P0 (some a) :=
    odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H P0).mp hP0) ha_oddH
  have hMiss0 : (Miss H P0 (some x)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have hu_nbr := (mem_nbr H).mp (mem_filter.mp hu).1
    have hu_end0 := (mem_filter.mp hu).2
    have hu_odd : (nbr H u).card % 2 = 1 := by
      cases u with
      | none => rw [hdeg_none]
      | some w =>
        have hGw : G.Adj x w := hu_nbr.1
        have hwa : w ≠ a := fun h => hu_nbr.2 (by simp [h])
        have hwx : w ≠ x := hGw.ne.symm
        by_cases hwb : w = b
        · subst hwb; rw [hdegH w, if_neg (by tauto), if_pos rfl]
          have := mem_evenActive_iff_dk.mp hb_ev; omega
        · rw [hdegH w, if_neg (by tauto), if_neg hwb, Nat.sub_zero, add_zero]
          have hw_not_ev : w ∉ evenActive G := by
            intro hw_ev
            have hm_w : w ∈ evenNbr G x := mem_evenNbr_iff_dk.mpr ⟨hGw, hw_ev⟩
            rw [hev_eq] at hm_w; simp [hwa, hwb] at hm_w
          have hw_pos : 0 < (nbr G w).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGw.symm⟩
          rw [mem_evenActive_iff_dk] at hw_not_ev; omega
    have hpos := odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H P0).mp hP0) hu_odd
    omega
  let sa := canonOcc hP0_2 (some a) ha_ends
  have hH_nadj_xa : ¬ H.Adj (some x) (some a) := fun h => h.2 (by simp)
  obtain ⟨_, hsa_mem, P1, hP1_raw, hP1_len, _⟩ := one hP0 {sa}
    (fun s hs => by
      rw [mem_singleton.mp hs, occVertex_canonOcc]
      exact ⟨fun h => hxa_adj.ne (Option.some.inj h).symm, hH_nadj_xa⟩)
    (by simp [hMiss0])
  rw [mem_singleton.mp hsa_mem, occVertex_canonOcc] at hP1_raw
  have hadd_eq : addEdges H {s(some x, some a)} = attachLeaf G b := by
    ext u v
    cases u with
    | none =>
      cases v with
      | none => simp [H, H0, addEdges, attachLeaf]
      | some v0 => simp [H, H0, addEdges, attachLeaf]
    | some u0 =>
      cases v with
      | none => simp [H, H0, addEdges, attachLeaf]
      | some v0 =>
        simp only [H, H0, addEdges, attachLeaf, deleteEdges, Set.mem_singleton_iff,
          Option.some.injEq, Sym2.eq_iff]
        constructor
        · rintro (⟨hG, _⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
          · exact hG
          · exact hxa_adj
          · exact hxa_adj.symm
        · intro hG
          by_cases hEq : s(u0, v0) = s(x, a)
          · rw [Sym2.eq_iff] at hEq; exact Or.inr ⟨by simp [hG.ne], hEq⟩
          · exact Or.inl ⟨hG, by rwa [← Sym2.eq_iff]⟩
  rw [hadd_eq] at hP1_raw
  obtain ⟨R, hR, hRlen⟩ := clip_leaf G b P1 hP1_raw
  have hpot : 4 * NonIsolatedCount H + OddVertexCount G =
      4 * NonIsolatedCount G + OddVertexCount H := by
    rw [nonIsolatedCount_eq_sum H, nonIsolatedCount_eq_sum G,
      oddVertexCount_eq_sum G, oddVertexCount_eq_sum H,
      Fintype.sum_option, Fintype.sum_option]
    have hnone_n : (if 0 < (nbr H none).card then 1 else 0) = 1 := by simp [hdeg_none]
    have hnone_o : (if (nbr H none).card % 2 = 1 then 1 else 0) = 1 := by simp [hdeg_none]
    rw [hnone_n, hnone_o]
    have hsame : ∀ v : V, v ≠ x → v ≠ a → v ≠ b →
        (nbr H (some v)).card = (nbr G v).card := fun v hvx hva hvb => by
      rw [hdegH v, if_neg (by tauto), if_neg hvb, Nat.sub_zero, add_zero]
    have hsum_n : (∑ v : V, if 0 < (nbr H (some v)).card then 1 else 0) =
        ∑ v : V, if 0 < (nbr G v).card then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hvx : v = x
      · subst hvx; rw [hdegH v, if_pos (Or.inl rfl), if_neg hxb_adj.ne]
        have := even_degree_ge_two hx_ev; split_ifs <;> omega
      · by_cases hva : v = a
        · subst hva; rw [hdegH v, if_pos (Or.inr rfl), if_neg hab_ne]
          have := even_degree_ge_two ha_ev; split_ifs <;> omega
        · by_cases hvb : v = b
          · subst hvb; rw [hdegH v]
            simp only [hvx, hva, or_self, ite_false, ite_true, Nat.sub_zero]
            have := even_degree_ge_two hb_ev; split_ifs <;> omega
          · rw [hsame v hvx hva hvb]
    have hsum_o : (∑ v : V, if (nbr H (some v)).card % 2 = 1 then 1 else 0) =
        (∑ v : V, if (nbr G v).card % 2 = 1 then 1 else 0) + 3 := by
      let d : V → ℕ := fun v => if v = x ∨ v = a ∨ v = b then 1 else 0
      have hd_sum : ∑ v : V, d v = 3 := by
        have heq : (Finset.univ.filter fun v : V => v = x ∨ v = a ∨ v = b) = {x, a, b} := by
          ext v; simp
        rw [show (∑ v : V, d v) = (Finset.univ.filter fun v : V => v = x ∨ v = a ∨ v = b).card by
          rw [Finset.card_filter], heq]
        rw [card_insert_of_notMem (by simp [hxa_adj.ne, hxb_adj.ne]), card_pair hab_ne]
      rw [← hd_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hvx : v = x
      · subst hvx; rw [hdegH v, if_pos (Or.inl rfl), if_neg hxb_adj.ne]
        have := mem_evenActive_iff_dk.mp hx_ev; simp only [d, true_or, ite_true]; split_ifs <;> omega
      · by_cases hva : v = a
        · subst hva; rw [hdegH v, if_pos (Or.inr rfl), if_neg hab_ne]
          have := mem_evenActive_iff_dk.mp ha_ev; simp only [d, true_or, or_true, ite_true]; split_ifs <;> omega
        · by_cases hvb : v = b
          · subst hvb; rw [hdegH v]
            have := mem_evenActive_iff_dk.mp hb_ev
            simp only [d, hvx, hva, or_self, or_true, ite_false, ite_true, Nat.sub_zero]
            split_ifs <;> omega
          · rw [hsame v hvx hva hvb]; simp [d, hvx, hva, hvb]
    rw [hsum_n, hsum_o]; omega
  exact ⟨R, hR, by omega⟩

private lemma dk_branch_double_star.{u} {V : Type u} [Fintype V] (G : SimpleGraph V)
    (ih : ∀ m' < evenEdgeCount G, DKAt.{u} m')
    (hk_034 : ∀ v ∈ evenActive G, (evenNbr G v).card = 0 ∨ (evenNbr G v).card = 3 ∨ (evenNbr G v).card = 4)
    {x y : V} (hx_ev : x ∈ evenActive G) (hy_evN : y ∈ evenNbr G x)
    (hpq : (evenNbr G x).card ≤ (evenNbr G y).card)
    (hc_cond : (evenNbr G x ∩ evenNbr G y).card = 0 ∨
      ((evenNbr G y).card = 4 ∧ (evenNbr G x ∩ evenNbr G y).card = 1)) :
    ∃ P : List (List V), PathDecomposition G P ∧
      6 * P.length + OddVertexCount G ≤ 4 * NonIsolatedCount G := by
  obtain ⟨hxy_adj, hy_ev⟩ := mem_evenNbr_iff_dk.mp hy_evN
  have hx_evN : x ∈ evenNbr G y := mem_evenNbr_iff_dk.mpr ⟨hxy_adj.symm, hx_ev⟩
  set p := (evenNbr G x).card
  set q := (evenNbr G y).card
  set c := (evenNbr G x ∩ evenNbr G y).card
  have hp_pos : 0 < p := card_pos.mpr ⟨y, hy_evN⟩
  have hq_pos : 0 < q := card_pos.mpr ⟨x, hx_evN⟩
  have hp_34 : p = 3 ∨ p = 4 := by have := hk_034 x hx_ev; omega
  have hq_34 : q = 3 ∨ q = 4 := by have := hk_034 y hy_ev; omega
  let X := (evenNbr G x).erase y
  let Y := (evenNbr G y) \ insert x X
  have hXcard : X.card = p - 1 := card_erase_of_mem hy_evN
  have hxy_notX : x ∉ X ∧ y ∉ X :=
    ⟨fun h => (mem_evenNbr_iff_dk.mp (mem_of_mem_erase h)).1.ne rfl, notMem_erase y _⟩
  have hxy_notY : x ∉ Y ∧ y ∉ Y :=
    ⟨fun h => (mem_sdiff.mp h).2 (mem_insert_self x X),
     fun h => (mem_evenNbr_iff_dk.mp (mem_sdiff.mp h).1).1.ne rfl⟩
  have hXY_disj : Disjoint X Y :=
    Finset.disjoint_left.mpr fun z hzX hzY => (mem_sdiff.mp hzY).2 (mem_insert_of_mem hzX)
  have hX_ev : ∀ z ∈ X, z ∈ evenActive G :=
    fun z hz => (mem_evenNbr_iff_dk.mp (mem_of_mem_erase hz)).2
  have hY_ev : ∀ w ∈ Y, w ∈ evenActive G :=
    fun w hw => (mem_evenNbr_iff_dk.mp (mem_sdiff.mp hw).1).2
  have hYcard : Y.card = q - 1 - c := by
    have hinter : evenNbr G y ∩ insert x X = insert x (evenNbr G x ∩ evenNbr G y) := by
      ext z
      simp only [X, mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨hzy, rfl | ⟨_, hzx⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzx, hzy⟩
      · rintro (rfl | ⟨hzx, hzy⟩)
        · exact ⟨hx_evN, Or.inl rfl⟩
        · exact ⟨hzy, Or.inr ⟨fun h => (mem_evenNbr_iff_dk.mp hzy).1.ne h.symm, hzx⟩⟩
    have hx_not_inter : x ∉ evenNbr G x ∩ evenNbr G y := fun h =>
      (mem_evenNbr_iff_dk.mp (mem_inter.mp h).1).1.ne rfl
    rw [Finset.card_sdiff, Finset.inter_comm, hinter, card_insert_of_notMem hx_not_inter]
    omega
  let G2 := deleteEdges G {s(x, y)}
  let G1 := deleteStar G2 x X
  let H := deleteStar G1 y Y
  have hX_sub_G2 : X ⊆ nbr G2 x := by
    intro z hz
    have hGz : G.Adj x z := (mem_evenNbr_iff_dk.mp (mem_of_mem_erase hz)).1
    have hzy : z ≠ y := (mem_erase.mp hz).1
    refine (mem_nbr G2).mpr ⟨hGz, fun hEq => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hzy h
    · exact hxy_adj.ne h
  have hY_sub_G1 : Y ⊆ nbr G1 y := by
    intro w hw
    have hGw : G.Adj y w := (mem_evenNbr_iff_dk.mp (mem_sdiff.mp hw).1).1
    have hwx : w ≠ x := fun h => hxy_notY.1 (h ▸ hw)
    refine (mem_nbr G1).mpr ⟨⟨hGw, fun hEq => ?_⟩, ?_⟩
    · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
      rcases hEq with ⟨h, _⟩ | ⟨_, h⟩
      · exact hxy_adj.ne h.symm
      · exact hwx h
    · rintro ⟨z, hzX, hEq⟩
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h, _⟩ | ⟨_, h⟩
      · exact hxy_adj.ne h.symm
      · exact hwx h
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then (nbr G x).card - p
      else if v = y then (nbr G y).card - (q - c)
      else if v ∈ X ∨ v ∈ Y then (nbr G v).card - 1
      else (nbr G v).card := by
    intro v
    change (nbr (deleteStar G1 y Y) v).card = _
    rw [card_nbr_deleteStar hY_sub_G1 v]
    have hdegG1 : ∀ u : V, (nbr G1 u).card =
        if u = x then (nbr G x).card - p
        else if u ∈ X then (nbr G u).card - 1
        else if u = y then (nbr G y).card - 1
        else (nbr G u).card := by
      intro u
      change (nbr (deleteStar G2 x X) u).card = _
      rw [card_nbr_deleteStar hX_sub_G2 u]
      have hdegG2 : ∀ t : V, (nbr G2 t).card =
          (nbr G t).card - (if t = x ∨ t = y then 1 else 0) :=
        fun t => card_nbr_deleteEdge hxy_adj t
      by_cases hux : u = x
      · subst hux; rw [if_pos rfl, if_pos rfl, hdegG2 u]; simp [hXcard]; omega
      · by_cases huX : u ∈ X
        · have huy : u ≠ y := fun h => hxy_notX.2 (h ▸ huX)
          rw [if_neg hux, if_pos huX, if_neg hux, if_pos huX, hdegG2 u]; simp [hux, huy]
        · by_cases huy : u = y
          · subst huy; rw [if_neg hux, if_neg huX, if_neg hux, if_neg huX, if_pos rfl, hdegG2 u]; simp
          · rw [if_neg hux, if_neg huX, if_neg hux, if_neg huX, if_neg huy, hdegG2 u]; simp [hux, huy]
    by_cases hvx : v = x
    · subst hvx; rw [if_neg hxy_adj.ne, if_neg hxy_notY.1, if_pos rfl, hdegG1 v]; simp
    · by_cases hvy : v = y
      · subst hvy; rw [if_pos rfl, if_neg hvx, if_pos rfl, hdegG1 v]
        simp [hxy_adj.ne.symm, hxy_notX.2, hYcard]; omega
      · by_cases hvY : v ∈ Y
        · have hvX : v ∉ X := Finset.disjoint_right.mp hXY_disj hvY
          rw [if_neg hvy, if_pos hvY, if_neg hvx, if_neg hvy, if_pos (Or.inr hvY), hdegG1 v]
          simp [hvx, hvX, hvy]
        · by_cases hvX : v ∈ X
          · rw [if_neg hvy, if_neg hvY, if_neg hvx, if_neg hvy, if_pos (Or.inl hvX), hdegG1 v]
            simp [hvx, hvX]
          · rw [if_neg hvy, if_neg hvY, if_neg hvx, if_neg hvy, if_neg (by tauto), hdegG1 v]
            simp [hvx, hvX, hvy]
  have hH_le_G : H ≤ G := fun u w h => h.1.1.1
  have hH_ev_sub : evenActive H ⊆ evenActive G := by
    intro v hv
    have hdef := mem_evenActive_iff_dk.mp hv
    by_cases hvx : v = x
    · exact hvx ▸ hx_ev
    · by_cases hvy : v = y
      · exact hvy ▸ hy_ev
      · by_cases hvXY : v ∈ X ∨ v ∈ Y
        · rw [hdegH v, if_neg hvx, if_neg hvy, if_pos hvXY] at hdef
          have hev : v ∈ evenActive G := by rcases hvXY with h | h; exact hX_ev v h; exact hY_ev v h
          have := mem_evenActive_iff_dk.mp hev; omega
        · rw [hdegH v, if_neg hvx, if_neg hvy, if_neg hvXY] at hdef
          exact mem_evenActive_iff_dk.mpr hdef
  have hH_nbr_sub : ∀ v ∈ evenActive H, evenNbr H v ⊆ evenNbr G v := fun v _ w hw => by
    obtain ⟨hwH, hw_ev⟩ := mem_evenNbr_iff_dk.mp hw
    exact mem_evenNbr_iff_dk.mpr ⟨hH_le_G hwH, hH_ev_sub hw_ev⟩
  have hH_evx0 : x ∈ evenActive H → evenNbr H x = ∅ := by
    intro _
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hwH, hw_ev⟩ := mem_evenNbr_iff_dk.mp hw
    have hw_evN : w ∈ evenNbr G x := mem_evenNbr_iff_dk.mpr ⟨hH_le_G hwH, hH_ev_sub hw_ev⟩
    by_cases hwy : w = y
    · exact hwH.1.1.2 (by simp [hwy])
    · exact hwH.1.2 ⟨w, mem_erase.mpr ⟨hwy, hw_evN⟩, rfl⟩
  have hlt : evenEdgeCount H < evenEdgeCount G := by
    apply evenEdgeCount_lt_of_sub hH_ev_sub hH_nbr_sub hx_ev
    by_cases hxH : x ∈ evenActive H
    · exact Or.inr ⟨hxH, by rw [hH_evx0 hxH, Finset.card_empty]; exact hp_pos⟩
    · exact Or.inl ⟨hxH, hp_pos⟩
  obtain ⟨P0, hP0, hdk0⟩ := ih (evenEdgeCount H) hlt V H rfl
  have hfreshY : FreshStar H y Y := ⟨hxy_notY.2, fun w hw h => h.2 ⟨w, hw, rfl⟩⟩
  have hH_v_odd : ∀ v : V, v ∈ X ∨ v ∈ Y → (nbr H v).card % 2 = 1 := by
    intro v hv
    have hvx : v ≠ x := by rcases hv with h | h <;> intro hEq <;> [exact hxy_notX.1 (hEq ▸ h); exact hxy_notY.1 (hEq ▸ h)]
    have hvy : v ≠ y := by rcases hv with h | h <;> intro hEq <;> [exact hxy_notX.2 (hEq ▸ h); exact hxy_notY.2 (hEq ▸ h)]
    rw [hdegH v, if_neg hvx, if_neg hvy, if_pos hv]
    have hev : v ∈ evenActive G := by rcases hv with h | h; exact hX_ev v h; exact hY_ev v h
    have := mem_evenActive_iff_dk.mp hev; omega
  have hendsY : ∀ v ∈ nbr H y ∪ Y, 0 < ends P0 v := by
    intro v hv
    apply odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H P0).mp hP0)
    rcases mem_union.mp hv with hvn | hvY
    · have hvH : H.Adj y v := (mem_nbr H).mp hvn
      have hvy : v ≠ y := hvH.ne.symm
      have hvx : v ≠ x := fun h => hvH.1.1.2 (by simp [h, Sym2.eq_swap])
      have hvY' : v ∉ Y := fun h => hvH.2 ⟨v, h, rfl⟩
      by_cases hvX : v ∈ X
      · exact hH_v_odd v (Or.inl hvX)
      · rw [hdegH v, if_neg hvx, if_neg hvy, if_neg (by tauto)]
        have hv_not_ev : v ∉ evenActive G := by
          intro hvev
          have hv_evN : v ∈ evenNbr G y := mem_evenNbr_iff_dk.mpr ⟨hH_le_G hvH, hvev⟩
          exact hvY' (mem_sdiff.mpr ⟨hv_evN, by simp [hvx, hvX]⟩)
        have hv_pos : 0 < (nbr G v).card := card_pos.mpr ⟨y, (mem_nbr G).mpr (hH_le_G hvH).symm⟩
        rw [mem_evenActive_iff_dk] at hv_not_ev; omega
    · exact hH_v_odd v (Or.inr hvY)
  obtain ⟨R1, C1, hm1, hcom1, hlen1, hC1_le, hSE1⟩ := star hP0 hfreshY hendsY
  rw [addStar_deleteStar_eq hY_sub_G1] at hm1
  have hfreshX : FreshStar G1 x X := ⟨hxy_notX.1, fun z hz h => h.2 ⟨z, hz, rfl⟩⟩
  have hendsX : ∀ v ∈ nbr G1 x ∪ X, 0 < ends R1 v := by
    intro v hv
    have hv_notY : v ∉ Y := by
      rcases mem_union.mp hv with hvn | hvX
      · intro hvY
        have hvG1 : G1.Adj x v := (mem_nbr G1).mp hvn
        have hvy : v ≠ y := fun h => hvG1.1.2 (by simp [h])
        have hv_evN : v ∈ evenNbr G x := mem_evenNbr_iff_dk.mpr ⟨hvG1.1.1, hY_ev v hvY⟩
        exact Finset.disjoint_left.mp hXY_disj (mem_erase.mpr ⟨hvy, hv_evN⟩) hvY
      · exact Finset.disjoint_left.mp hXY_disj hvX
    have hvy : v ≠ y := by
      rcases mem_union.mp hv with hvn | hvX
      · exact fun h => ((mem_nbr G1).mp hvn).1.2 (by simp [h])
      · exact fun h => hxy_notX.2 (h ▸ hvX)
    have hse := hSE1 v
    simp only [hv_notY, hvy, ite_false, add_zero] at hse
    rw [hse]
    apply odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H P0).mp hP0)
    rcases mem_union.mp hv with hvn | hvX
    · have hvG1 : G1.Adj x v := (mem_nbr G1).mp hvn
      have hvx : v ≠ x := hvG1.ne.symm
      have hvX' : v ∉ X := fun h => hvG1.2 ⟨v, h, rfl⟩
      rw [hdegH v, if_neg hvx, if_neg hvy, if_neg (by tauto)]
      have hv_not_ev : v ∉ evenActive G := by
        intro hvev
        exact hvX' (mem_erase.mpr ⟨hvy, mem_evenNbr_iff_dk.mpr ⟨hvG1.1.1, hvev⟩⟩)
      have hv_pos : 0 < (nbr G v).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hvG1.1.1.symm⟩
      rw [mem_evenActive_iff_dk] at hv_not_ev; omega
    · exact hH_v_odd v (Or.inl hvX)
  obtain ⟨R2, C2, hm2, hcom2, hlen2, hC2_le⟩ := combine_star_on_pathPart hm1 hfreshX hendsX
  rw [addStar_deleteStar_eq hX_sub_G2] at hm2
  have hG2_nadj : ¬ G2.Adj x y := fun h => h.2 (by simp)
  obtain ⟨P, hP, hPlen⟩ := pair_edge hxy_adj.ne hG2_nadj hm2 hcom2 (by omega) hcom1 (by omega)
  rw [addEdges_deleteEdge_eq hxy_adj] at hP
  have hpot : 4 * NonIsolatedCount H + OddVertexCount G + 6 ≤
      4 * NonIsolatedCount G + OddVertexCount H := by
    rw [nonIsolatedCount_eq_sum H, nonIsolatedCount_eq_sum G,
      oddVertexCount_eq_sum G, oddVertexCount_eq_sum H]
    have hLHS : 4 * (∑ v : V, if 0 < (nbr H v).card then 1 else 0) +
        (∑ v : V, if (nbr G v).card % 2 = 1 then 1 else 0) =
        ∑ v : V, ((if 0 < (nbr H v).card then 4 else 0) + (if (nbr G v).card % 2 = 1 then 1 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    have hRHS : 4 * (∑ v : V, if 0 < (nbr G v).card then 1 else 0) +
        (∑ v : V, if (nbr H v).card % 2 = 1 then 1 else 0) =
        ∑ v : V, ((if 0 < (nbr G v).card then 4 else 0) + (if (nbr H v).card % 2 = 1 then 1 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    rw [hLHS, hRHS]
    let bonus : V → ℕ := fun v =>
      if v = x then p % 2
      else if v = y then (q - c) % 2
      else if v ∈ X ∪ Y then 1
      else 0
    have hbonus_sum : ∑ v : V, bonus v = p % 2 + (q - c) % 2 + (X.card + Y.card) := by
      have hsplit : ∑ v : V, bonus v =
          (∑ v : V, if v = x then p % 2 else 0) +
          (∑ v : V, if v = y then (q - c) % 2 else 0) +
          (∑ v : V, if v ∈ X ∪ Y then 1 else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvx : v = x
        · subst hvx; simp [bonus, hxy_adj.ne, hxy_notX.1, hxy_notY.1]
        · by_cases hvy : v = y
          · subst hvy; simp [bonus, hvx, hxy_notX.2, hxy_notY.2]
          · simp [bonus, hvx, hvy]
      rw [hsplit, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
        Finset.sum_ite_eq' Finset.univ y, if_pos (mem_univ y),
        Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_union_of_disjoint hXY_disj]
      simp
    have hge6 : 6 ≤ ∑ v : V, bonus v := by rw [hbonus_sum, hXcard, hYcard]; omega
    calc (∑ v : V, ((if 0 < (nbr H v).card then 4 else 0) + (if (nbr G v).card % 2 = 1 then 1 else 0))) + 6
        ≤ (∑ v : V, ((if 0 < (nbr H v).card then 4 else 0) + (if (nbr G v).card % 2 = 1 then 1 else 0))) +
            ∑ v : V, bonus v := by omega
      _ = ∑ v : V, ((if 0 < (nbr H v).card then 4 else 0) + (if (nbr G v).card % 2 = 1 then 1 else 0) + bonus v) := by
          rw [← Finset.sum_add_distrib]
      _ ≤ ∑ v : V, ((if 0 < (nbr G v).card then 4 else 0) + (if (nbr H v).card % 2 = 1 then 1 else 0)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [hdegH v]
          by_cases hvx : v = x
          · subst hvx
            have hple : p ≤ (nbr G v).card := card_le_card (filter_subset _ _)
            have hdef := mem_evenActive_iff_dk.mp hx_ev
            simp only [bonus, ite_true]; split_ifs <;> omega
          · by_cases hvy : v = y
            · subst hvy
              have hqle : q ≤ (nbr G v).card := card_le_card (filter_subset _ _)
              have hdef := mem_evenActive_iff_dk.mp hy_ev
              simp only [bonus, hvx, ite_false, ite_true]; split_ifs <;> omega
            · by_cases hvXY : v ∈ X ∨ v ∈ Y
              · have hvU : v ∈ X ∪ Y := mem_union.mpr hvXY
                have hev : v ∈ evenActive G := by rcases hvXY with h | h; exact hX_ev v h; exact hY_ev v h
                have hdef := mem_evenActive_iff_dk.mp hev
                simp only [bonus, hvx, hvy, hvXY, hvU, ite_false, ite_true]; split_ifs <;> omega
              · have hvU : v ∉ X ∪ Y := fun h => hvXY (mem_union.mp h)
                simp only [bonus, hvx, hvy, hvXY, hvU, ite_false]; omega
  exact ⟨P, hP, by omega⟩

private lemma dk_branch_triple4.{u} {V : Type u} [Fintype V] (G : SimpleGraph V)
    (ih : ∀ m' < evenEdgeCount G, DKAt.{u} m')
    (hk_034 : ∀ v ∈ evenActive G, (evenNbr G v).card = 0 ∨ (evenNbr G v).card = 3 ∨ (evenNbr G v).card = 4)
    (hno_ds : ∀ x ∈ evenActive G, ∀ y ∈ evenNbr G x,
      (evenNbr G x).card ≤ (evenNbr G y).card →
      (evenNbr G x ∩ evenNbr G y).card ≠ 0 ∧
        ((evenNbr G y).card = 4 → (evenNbr G x ∩ evenNbr G y).card ≠ 1))
    {x : V} (hx_ev : x ∈ evenActive G) (hx4 : (evenNbr G x).card = 4) :
    ∃ P : List (List V), PathDecomposition G P ∧
      6 * P.length + OddVertexCount G ≤ 4 * NonIsolatedCount G := by
  obtain ⟨f, hf_evN⟩ := card_pos.mp (by omega : 0 < (evenNbr G x).card)
  obtain ⟨hxf_adj, hf_ev⟩ := mem_evenNbr_iff_dk.mp hf_evN
  have hfx_evN : x ∈ evenNbr G f := mem_evenNbr_iff_dk.mpr ⟨hxf_adj.symm, hx_ev⟩
  have hf_34 : (evenNbr G f).card = 3 ∨ (evenNbr G f).card = 4 := by
    have hpos : 0 < (evenNbr G f).card := card_pos.mpr ⟨x, hfx_evN⟩
    have := hk_034 f hf_ev; omega
  have hcommon_ge2 : 2 ≤ (evenNbr G x ∩ evenNbr G f).card := by
    have hfail := hno_ds f hf_ev x hfx_evN (by omega)
    have hcomm : evenNbr G f ∩ evenNbr G x = evenNbr G x ∩ evenNbr G f := Finset.inter_comm _ _
    rw [hcomm, hx4] at hfail
    omega
  let G' := attachLeaf G f
  let Z0 := (evenNbr G x).erase f
  let Z : Finset (Option V) := Z0.image some
  have hZ0_3 : Z0.card = 3 := by rw [card_erase_of_mem hf_evN, hx4]
  have hZ_3 : Z.card = 3 := by rw [card_image_of_injective _ (Option.some_injective V), hZ0_3]
  have hZ_sub : Z ⊆ nbr G' (some x) := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    exact (mem_nbr G').mpr (mem_evenNbr_iff_dk.mp (mem_of_mem_erase hz)).1
  have hZ0_ev : ∀ z ∈ Z0, z ∈ evenActive G := fun z hz => (mem_evenNbr_iff_dk.mp (mem_of_mem_erase hz)).2
  have hZ0_nef : ∀ z ∈ Z0, z ≠ f := fun z hz => (mem_erase.mp hz).1
  have hZ0_nex : ∀ z ∈ Z0, z ≠ x := fun z hz =>
    (mem_evenNbr_iff_dk.mp (mem_of_mem_erase hz)).1.ne.symm
  have hTR : TripleReady G' (some x) Z := by
    refine ⟨?_, ?_, hZ_3, hZ_sub, ?_, ?_, ?_⟩
    · rw [card_nbr_attachLeaf_some G f x, if_neg hxf_adj.ne, add_zero]
      exact (mem_evenActive_iff_dk.mp hx_ev).1
    · rw [card_nbr_attachLeaf_some G f x, if_neg hxf_adj.ne, add_zero]
      exact (mem_evenActive_iff_dk.mp hx_ev).2
    · intro u hu
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
      rw [card_nbr_attachLeaf_some G f z, if_neg (hZ0_nef z hz), add_zero]
      exact mem_evenActive_iff_dk.mp (hZ0_ev z hz)
    · intro u hu huZ
      cases u with
      | none => exact (hxf_adj.ne ((mem_nbr G').mp hu)).elim
      | some w =>
        have hGw : G.Adj x w := (mem_nbr G').mp hu
        by_cases hwf : w = f
        · subst hwf
          rw [card_nbr_attachLeaf_some G w w, if_pos rfl]
          have := mem_evenActive_iff_dk.mp hf_ev; omega
        · rw [card_nbr_attachLeaf_some G f w, if_neg hwf, add_zero]
          have hw_not_ev : w ∉ evenActive G := fun hwev =>
            huZ (mem_image.mpr ⟨w, mem_erase.mpr ⟨hwf, mem_evenNbr_iff_dk.mpr ⟨hGw, hwev⟩⟩, rfl⟩)
          have hw_pos : 0 < (nbr G w).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGw.symm⟩
          rw [mem_evenActive_iff_dk] at hw_not_ev; omega
    · let Cxf := evenNbr G x ∩ evenNbr G f
      have hCxf_sub : Cxf ⊆ Z0 := by
        intro z hz
        have hzf : z ≠ f := (mem_evenNbr_iff_dk.mp (mem_inter.mp hz).2).1.ne.symm
        exact mem_erase.mpr ⟨hzf, (mem_inter.mp hz).1⟩
      have hbad_sub : (Z.filter fun u =>
          3 < ((nbr G' u).filter fun w => 0 < (nbr G' w).card ∧ (nbr G' w).card % 2 = 0).card) ⊆
          (Z0 \ Cxf).image some := by
        intro u hu
        obtain ⟨huZ, hu_gt3⟩ := mem_filter.mp hu
        obtain ⟨z, hzZ0, rfl⟩ := mem_image.mp huZ
        refine mem_image.mpr ⟨z, mem_sdiff.mpr ⟨hzZ0, fun hzC => ?_⟩, rfl⟩
        have hzf_adj : G.Adj z f := (mem_evenNbr_iff_dk.mp (mem_inter.mp hzC).2).1.symm
        have hsub_nbr : ((nbr G' (some z)).filter fun w =>
            0 < (nbr G' w).card ∧ (nbr G' w).card % 2 = 0) ⊆ ((evenNbr G z).erase f).image some := by
          intro w hw
          obtain ⟨hw_adj, hw_ev⟩ := mem_filter.mp hw
          cases w with
          | none =>
            have h1 : (nbr G' none).card = 1 := card_nbr_attachLeaf_none G f
            omega
          | some t =>
            have hGt : G.Adj z t := (mem_nbr G').mp hw_adj
            have htf : t ≠ f := by
              intro h; subst h
              rw [card_nbr_attachLeaf_some G t t, if_pos rfl] at hw_ev
              have := mem_evenActive_iff_dk.mp hf_ev; omega
            rw [card_nbr_attachLeaf_some G f t, if_neg htf, add_zero] at hw_ev
            exact mem_image.mpr ⟨t, mem_erase.mpr ⟨htf,
              mem_evenNbr_iff_dk.mpr ⟨hGt, mem_evenActive_iff_dk.mpr hw_ev⟩⟩, rfl⟩
        have hle3 : ((nbr G' (some z)).filter fun w =>
            0 < (nbr G' w).card ∧ (nbr G' w).card % 2 = 0).card ≤ 3 := by
          calc _ ≤ (((evenNbr G z).erase f).image some).card := card_le_card hsub_nbr
            _ = ((evenNbr G z).erase f).card := card_image_of_injective _ (Option.some_injective V)
            _ = (evenNbr G z).card - 1 := card_erase_of_mem
                (mem_evenNbr_iff_dk.mpr ⟨hzf_adj, hf_ev⟩)
            _ ≤ 3 := by have := hk_034 z (hZ0_ev z hzZ0); omega
        omega
      have hCxf_ge2 : 2 ≤ Cxf.card := hcommon_ge2
      calc _ ≤ ((Z0 \ Cxf).image some).card := card_le_card hbad_sub
        _ = (Z0 \ Cxf).card := card_image_of_injective _ (Option.some_injective V)
        _ = Z0.card - Cxf.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCxf_sub]
        _ ≤ 1 := by omega
  let H := deleteStar G' (some x) Z
  have hdegH_none : (nbr H none).card = 1 := by
    change (nbr (deleteStar G' (some x) Z) none).card = 1
    rw [card_nbr_deleteStar hZ_sub none, if_neg (by simp), if_neg (by simp [Z])]
    exact card_nbr_attachLeaf_none G f
  have hdegH_some : ∀ v : V, (nbr H (some v)).card =
      if v = x then (nbr G x).card - 3
      else if v = f then (nbr G f).card + 1
      else if v ∈ Z0 then (nbr G v).card - 1
      else (nbr G v).card := by
    intro v
    change (nbr (deleteStar G' (some x) Z) (some v)).card = _
    rw [card_nbr_deleteStar hZ_sub (some v)]
    have hdegG' : ∀ w : V, (nbr G' (some w)).card = (nbr G w).card + if w = f then 1 else 0 :=
      fun w => card_nbr_attachLeaf_some G f w
    by_cases hvx : v = x
    · subst hvx; rw [if_pos rfl, if_pos rfl, hdegG' v]; simp [hxf_adj.ne, hZ_3]
    · by_cases hvf : v = f
      · subst hvf
        have hnotZ : some v ∉ Z := fun h => by
          obtain ⟨z, hz, hEq⟩ := mem_image.mp h
          exact hZ0_nef z hz (Option.some.inj hEq)
        rw [if_neg (by simp [hvx]), if_neg hnotZ, if_neg hvx, if_pos rfl, hdegG' v]; simp
      · by_cases hvZ0 : v ∈ Z0
        · have hinZ : some v ∈ Z := mem_image.mpr ⟨v, hvZ0, rfl⟩
          rw [if_neg (by simp [hvx]), if_pos hinZ, if_neg hvx, if_neg hvf, if_pos hvZ0, hdegG' v]; simp [hvf]
        · have hnotZ : some v ∉ Z := fun h => by
            obtain ⟨z, hz, hEq⟩ := mem_image.mp h
            exact hvZ0 (Option.some.inj hEq ▸ hz)
          rw [if_neg (by simp [hvx]), if_neg hnotZ, if_neg hvx, if_neg hvf, if_neg hvZ0, hdegG' v]; simp [hvf]
  have hnone_not : none ∉ evenActive H := by rw [mem_evenActive_iff_dk, hdegH_none]; omega
  have hx_notH : some x ∉ evenActive H := by
    rw [mem_evenActive_iff_dk, hdegH_some x, if_pos rfl]
    have hx4_le : 4 ≤ (nbr G x).card := hx4 ▸ card_le_card (filter_subset _ _)
    have := mem_evenActive_iff_dk.mp hx_ev; omega
  have hsubE : ∀ v : V, some v ∈ evenActive H → v ∈ evenActive G := by
    intro v hvH
    have hdef := mem_evenActive_iff_dk.mp hvH
    by_cases hvx : v = x
    · exact (hx_notH (hvx ▸ hvH)).elim
    · by_cases hvf : v = f
      · rw [hdegH_some v, if_neg hvx, if_pos hvf] at hdef
        have := mem_evenActive_iff_dk.mp hf_ev; omega
      · by_cases hvZ0 : v ∈ Z0
        · rw [hdegH_some v, if_neg hvx, if_neg hvf, if_pos hvZ0] at hdef
          have := mem_evenActive_iff_dk.mp (hZ0_ev v hvZ0); omega
        · rw [hdegH_some v, if_neg hvx, if_neg hvf, if_neg hvZ0] at hdef
          exact mem_evenActive_iff_dk.mpr hdef
  have hsubN : ∀ v : V, some v ∈ evenActive H → evenNbr H (some v) ⊆ (evenNbr G v).image some := by
    intro v _ u hu
    obtain ⟨hu_adj, hu_ev⟩ := mem_evenNbr_iff_dk.mp hu
    cases u with
    | none => exact (hnone_not hu_ev).elim
    | some w => exact mem_image.mpr ⟨w, mem_evenNbr_iff_dk.mpr ⟨hu_adj.1, hsubE w hu_ev⟩, rfl⟩
  have hlt : evenEdgeCount H < evenEdgeCount G :=
    evenEdgeCount_lt_of_opt hnone_not hsubE hsubN hx_ev hx_notH (by omega)
  obtain ⟨P0, hP0, hdk0⟩ := ih (evenEdgeCount H) hlt (Option V) H rfl
  obtain ⟨P1, hP1, hP1_len⟩ := triple hTR P0 hP0
  obtain ⟨R, hR, hRlen⟩ := clip_leaf G f P1 hP1
  have hpot : 4 * NonIsolatedCount H + OddVertexCount G ≤
      4 * NonIsolatedCount G + OddVertexCount H := by
    rw [nonIsolatedCount_eq_sum H, nonIsolatedCount_eq_sum G,
      oddVertexCount_eq_sum G, oddVertexCount_eq_sum H,
      Fintype.sum_option, Fintype.sum_option]
    have hn_none : (if 0 < (nbr H none).card then 1 else 0) = 1 := by simp [hdegH_none]
    have ho_none : (if (nbr H none).card % 2 = 1 then 1 else 0) = 1 := by simp [hdegH_none]
    rw [hn_none, ho_none]
    have hsum_n : (∑ v : V, if 0 < (nbr H (some v)).card then 1 else 0) =
        ∑ v : V, if 0 < (nbr G v).card then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hdegH_some v]
      by_cases hvx : v = x
      · subst hvx
        have hx4_le : 4 ≤ (nbr G v).card := hx4 ▸ card_le_card (filter_subset _ _)
        simp only [ite_true]; split_ifs <;> omega
      · by_cases hvf : v = f
        · subst hvf
          have := even_degree_ge_two hf_ev
          simp only [hvx, ite_false, ite_true]; split_ifs <;> omega
        · by_cases hvZ0 : v ∈ Z0
          · have := even_degree_ge_two (hZ0_ev v hvZ0)
            simp only [hvx, hvf, hvZ0, ite_false, ite_true]; split_ifs <;> omega
          · simp only [hvx, hvf, hvZ0, ite_false]
    have hsum_o : (∑ v : V, if (nbr H (some v)).card % 2 = 1 then 1 else 0) =
        (∑ v : V, if (nbr G v).card % 2 = 1 then 1 else 0) + 5 := by
      let d : V → ℕ := fun v => if v = x ∨ v = f ∨ v ∈ Z0 then 1 else 0
      have hd_sum : ∑ v : V, d v = 5 := by
        have heq : (Finset.univ.filter fun v : V => v = x ∨ v = f ∨ v ∈ Z0) = insert x (insert f Z0) := by
          ext v; simp
        have hx_notZ0 : x ∉ Z0 := fun h => hZ0_nex x h rfl
        rw [show (∑ v : V, d v) = (Finset.univ.filter fun v : V => v = x ∨ v = f ∨ v ∈ Z0).card by
          rw [Finset.card_filter], heq,
          card_insert_of_notMem (by simp [hxf_adj.ne, hx_notZ0]),
          card_insert_of_notMem (notMem_erase f _), hZ0_3]
      rw [← hd_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hdegH_some v]
      by_cases hvx : v = x
      · subst hvx
        have hx4_le : 4 ≤ (nbr G v).card := hx4 ▸ card_le_card (filter_subset _ _)
        have := mem_evenActive_iff_dk.mp hx_ev
        simp only [d, true_or, ite_true]; split_ifs <;> omega
      · by_cases hvf : v = f
        · subst hvf
          have := mem_evenActive_iff_dk.mp hf_ev
          simp only [d, hvx, false_or, true_or, ite_false, ite_true]; split_ifs <;> omega
        · by_cases hvZ0 : v ∈ Z0
          · have := mem_evenActive_iff_dk.mp (hZ0_ev v hvZ0)
            simp only [d, hvx, hvf, hvZ0, false_or, ite_false, ite_true]; split_ifs <;> omega
          · simp [d, hvx, hvf, hvZ0]
    rw [hsum_n, hsum_o]; omega
  exact ⟨R, hR, by omega⟩

private lemma dk_branch_triple3.{u} {V : Type u} [Fintype V] (G : SimpleGraph V)
    (ih : ∀ m' < evenEdgeCount G, DKAt.{u} m')
    (hk_le3 : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 3)
    {x : V} (hx_ev : x ∈ evenActive G) (hx3 : (evenNbr G x).card = 3) :
    ∃ P : List (List V), PathDecomposition G P ∧
      6 * P.length + OddVertexCount G ≤ 4 * NonIsolatedCount G := by
  let Z := evenNbr G x
  have hZsub : Z ⊆ nbr G x := filter_subset _ _
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_dk.mp (mem_evenNbr_iff_dk.mp hz).2
  have hXodd : ∀ y ∈ nbr G x, y ∉ Z → (nbr G y).card % 2 = 1 := by
    intro y hy hyZ
    have hy_pos : 0 < (nbr G y).card := card_pos.mpr ⟨x, (mem_nbr G).mpr ((mem_nbr G).mp hy).symm⟩
    by_contra hne
    exact hyZ (mem_evenNbr_iff_dk.mpr ⟨(mem_nbr G).mp hy, mem_evenActive_iff_dk.mpr ⟨hy_pos, by omega⟩⟩)
  have hTR : TripleReady G x Z := by
    refine ⟨(mem_evenActive_iff_dk.mp hx_ev).1, (mem_evenActive_iff_dk.mp hx_ev).2, hx3, hZsub, hZeven, hXodd, ?_⟩
    have hemp : (Z.filter fun z =>
        3 < ((nbr G z).filter fun w => 0 < (nbr G w).card ∧ (nbr G w).card % 2 = 0).card) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨hzZ, hgt3⟩ := mem_filter.mp hz
      have hz_ev : z ∈ evenActive G := (mem_evenNbr_iff_dk.mp hzZ).2
      have hle := hk_le3 z hz_ev
      have heq_f : ((nbr G z).filter fun w => 0 < (nbr G w).card ∧ (nbr G w).card % 2 = 0) = evenNbr G z := by
        ext w; simp [evenNbr, evenActive]
      rw [heq_f] at hgt3; omega
    rw [hemp, Finset.card_empty]; omega
  let H := deleteStar G x Z
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then (nbr G x).card - 3
      else if v ∈ Z then (nbr G v).card - 1
      else (nbr G v).card := fun v => by
    change (nbr (deleteStar G x Z) v).card = _
    rw [card_nbr_deleteStar hZsub v, hx3]
  have hH_ev_sub : evenActive H ⊆ evenActive G := by
    intro v hv
    have hv_def := mem_evenActive_iff_dk.mp hv
    by_cases hvx : v = x
    · exact hvx ▸ hx_ev
    · by_cases hvZ : v ∈ Z
      · rw [hdegH v, if_neg hvx, if_pos hvZ] at hv_def
        have := hZeven v hvZ; omega
      · rw [hdegH v, if_neg hvx, if_neg hvZ] at hv_def
        exact mem_evenActive_iff_dk.mpr hv_def
  have hH_nbr_sub : ∀ v ∈ evenActive H, evenNbr H v ⊆ evenNbr G v := fun v _ w hw => by
    obtain ⟨hwH, hw_ev⟩ := mem_evenNbr_iff_dk.mp hw
    exact mem_evenNbr_iff_dk.mpr ⟨hwH.1, hH_ev_sub hw_ev⟩
  have hx_notH : x ∉ evenActive H := by
    rw [mem_evenActive_iff_dk, hdegH x, if_pos rfl]
    have h3le : 3 ≤ (nbr G x).card := hx3 ▸ card_le_card hZsub
    have := mem_evenActive_iff_dk.mp hx_ev; omega
  have hlt : evenEdgeCount H < evenEdgeCount G :=
    evenEdgeCount_lt_of_sub hH_ev_sub hH_nbr_sub hx_ev (Or.inl ⟨hx_notH, by omega⟩)
  obtain ⟨P0, hP0, hdk0⟩ := ih (evenEdgeCount H) hlt V H rfl
  obtain ⟨P, hP, hPlen⟩ := triple hTR P0 hP0
  have hpot : 4 * NonIsolatedCount H + OddVertexCount G ≤
      4 * NonIsolatedCount G + OddVertexCount H := by
    rw [nonIsolatedCount_eq_sum H, nonIsolatedCount_eq_sum G,
      oddVertexCount_eq_sum G, oddVertexCount_eq_sum H]
    have hLHS : 4 * (∑ v : V, if 0 < (nbr H v).card then 1 else 0) +
        (∑ v : V, if (nbr G v).card % 2 = 1 then 1 else 0) =
        ∑ v : V, ((if 0 < (nbr H v).card then 4 else 0) + (if (nbr G v).card % 2 = 1 then 1 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    have hRHS : 4 * (∑ v : V, if 0 < (nbr G v).card then 1 else 0) +
        (∑ v : V, if (nbr H v).card % 2 = 1 then 1 else 0) =
        ∑ v : V, ((if 0 < (nbr G v).card then 4 else 0) + (if (nbr H v).card % 2 = 1 then 1 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    rw [hLHS, hRHS]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hdegH v]
    by_cases hvx : v = x
    · subst hvx
      have h3le : 3 ≤ (nbr G v).card := hx3 ▸ card_le_card hZsub
      have := mem_evenActive_iff_dk.mp hx_ev
      simp only [ite_true]; split_ifs <;> omega
    · by_cases hvZ : v ∈ Z
      · have := hZeven v hvZ
        simp only [hvx, hvZ, ite_false, ite_true]; split_ifs <;> omega
      · simp only [hvx, hvZ, ite_false]; omega
  exact ⟨P, hP, by omega⟩

private lemma dkAt_all.{u} : ∀ m : ℕ, DKAt.{u} m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V _ G hm
    have ihG : ∀ m' < evenEdgeCount G, DKAt.{u} m' := fun m' hlt => ih m' (hm ▸ hlt)
    by_cases hm0 : m = 0
    · have hind : ∀ x ∈ evenActive G, evenNbr G x = ∅ := by
        intro x hx
        have hsum0 : ∑ v ∈ evenActive G, (evenNbr G v).card = 0 := hm.trans hm0
        exact Finset.card_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hsum0) x hx)
      obtain ⟨P, hP, hle⟩ := independent_even G hind
      have hodd_le := oddVertexCount_le_nonIsolatedCount G
      exact ⟨P, hP, by omega⟩
    by_cases hbr1 : ∃ x ∈ evenActive G, (evenNbr G x).card = 1 ∨ 5 ≤ (evenNbr G x).card
    · obtain ⟨x, hx_ev, hk_cond⟩ := hbr1
      exact dk_branch_star G ihG hx_ev hk_cond
    by_cases hbr2 : ∃ x ∈ evenActive G, (evenNbr G x).card = 2
    · obtain ⟨x, hx_ev, hx2⟩ := hbr2
      exact dk_branch_deg2 G ihG hx_ev hx2
    push Not at hbr1 hbr2
    have hk_034 : ∀ v ∈ evenActive G,
        (evenNbr G v).card = 0 ∨ (evenNbr G v).card = 3 ∨ (evenNbr G v).card = 4 := by
      intro v hv; have := hbr1 v hv; have := hbr2 v hv; omega
    by_cases hbr3 : ∃ x ∈ evenActive G, ∃ y ∈ evenNbr G x,
        (evenNbr G x).card ≤ (evenNbr G y).card ∧
        ((evenNbr G x ∩ evenNbr G y).card = 0 ∨
          ((evenNbr G y).card = 4 ∧ (evenNbr G x ∩ evenNbr G y).card = 1))
    · obtain ⟨x, hx_ev, y, hy_evN, hpq, hc_cond⟩ := hbr3
      exact dk_branch_double_star G ihG hk_034 hx_ev hy_evN hpq hc_cond
    push Not at hbr3
    by_cases hk4 : ∃ x ∈ evenActive G, (evenNbr G x).card = 4
    · obtain ⟨x, hx_ev, hx4⟩ := hk4
      exact dk_branch_triple4 G ihG hk_034 hbr3 hx_ev hx4
    push Not at hk4
    have hk_le3 : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 3 := by
      intro v hv; have := hk_034 v hv; have := hk4 v hv; omega
    have hex3 : ∃ x ∈ evenActive G, (evenNbr G x).card = 3 := by
      by_contra hno3
      push Not at hno3
      have hzero : evenEdgeCount G = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        have := hk_034 v hv; have := hk4 v hv; have := hno3 v hv; omega
      exact hm0 (hm.symm.trans hzero)
    obtain ⟨x, hx_ev, hx3⟩ := hex3
    exact dk_branch_triple3 G ihG hk_le3 hx_ev hx3

/-- **Lemma 8 (Dean-Kouider Bound, `BOUND_33_50_COMPLETE.md` §7):**
    Every finite simple graph `G` admits a path decomposition `P` with
    `6 * P.length + OddVertexCount G ≤ 4 * NonIsolatedCount G`. -/
theorem dean_kouider {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ P : List (List V), PathDecomposition G P ∧
      6 * P.length + OddVertexCount G ≤ 4 * NonIsolatedCount G :=
  dkAt_all (evenEdgeCount G) V G rfl

end DKBranches

end
end Gallai
