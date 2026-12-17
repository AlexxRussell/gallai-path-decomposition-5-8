import GallaiP7Bridge

/-!
# GallaiEulerianBlockCut: `C5_1AB` §A1 Splicing, §A2 Eligible Cuts & §A3 Eulerian Block Reduction

Formalizes Sections A1, A2, and A3 of `C5_1AB_BLOCK_CUT_AND_FAMILIES.md` (zero computer,
pure constructive proofs, axioms strictly within `{propext, Classical.choice, Quot.sound}`):

1. **§A1 Two-Side Splicing (`split_internal_at`, `two_side_join`, `a1_splitA_join2`,
   `a1_splitA_join3`, `a1_splitA_keep`, `delta_ceil`):**
   Every guaranteed row of the two-side splicing table across any edge-disjoint split `A ∩ B = {x}`.
2. **§A2 Eligible-Cut & Pendant-Core Structure (`exists_eligible_cut_or_pendant_core`,
   `exists_eulerian_cut_or_twoConnected`):**
   Every connected graph of order `n ≥ 5` has either an eligible cut (`3 ≤ a, b ≤ n - 2`) or a
   2-connected leaf-stripped core `induceFin G U` (`ceilHalf n ≤ U.card`) with injective leaf supports.
   Every connected Eulerian graph of order `≥ 3` is either 2-connected or splits at a cut vertex
   into two strictly smaller connected Eulerian induced sides.
3. **§A3 Pure Eulerian Block-Cut Reduction & Sharper Block Bounds:**
   Intrinsic maximal 2-connected blocks `EulerianBlocks G`, exact block-order identity
   `∑ S ∈ EulerianBlocks G, S.card = card V + t - 1`, general per-block budget theorems
   (`eulerian_block_budget_rooted`, `eulerian_block_budget_unrooted`), sharp bounds
   `(n + 1 - e) / 2` (rooted) and `(n - 1 - e) / 2` (unrooted, `t ≥ 2`), and the verbatim
   `Erdos583` reduction `erdos_583_eulerian_of_twoConnected`.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Equiv Transport & Induced-Subgraph Helpers -/

section EquivTransport

/-- Induced subgraph on a `Finset V` with vertex type `↥A` (`Fintype.card A = A.card`). -/
def induceFin {V : Type*} (G : SimpleGraph V) (A : Finset V) : SimpleGraph A where
  Adj u v := G.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

/-- Count preservation under injective `List.map` (classical `DecidableEq`). -/
private lemma list_count_map_inj {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (l : List α) (a : α) :
    (l.map f).count (f a) = l.count a := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq, ih]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hfx : f x ≠ f a := fun h => hxa (hf h)
      simp [hxa, hfx]

/-- Map a simple path decomposition across an adjacency-preserving bijection `e : V₁ ≃ V₂`. -/
lemma transport_pathDecomposition {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : V₁ ≃ V₂) (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    {P : List (List V₁)} (hP : PathDecomposition G₁ P) :
    let Q := P.map (List.map e)
    PathDecomposition G₂ Q ∧ Q.length = P.length ∧ ∀ v : V₁, ends Q (e v) = ends P v := by
  intro Q
  have hedge : ∀ a : Sym2 V₁, a ∈ G₁.edgeSet ↔ Sym2.map e a ∈ G₂.edgeSet := by
    intro a; rcases sym2_exists_eq a with ⟨u, v, rfl⟩; exact hadj u v
  have hflat : Q.flatMap steps = (P.flatMap steps).map (Sym2.map e) := by
    simp only [Q, List.flatMap_map, List.map_flatMap]
    congr 1; funext p; exact map_steps e p
  have hpathEnds_map : ∀ p : List V₁, pathEnds (p.map e) = (pathEnds p).map e := by
    intro p
    simp only [pathEnds, List.map_append, List.map_take, List.map_reverse]
  have hQ_acc : Accounts G₂ (Q.flatMap steps) := by
    rw [hflat]
    refine ⟨hP.2.1.map (Sym2.map.injective e.injective), fun s => ?_⟩
    constructor
    · intro hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      exact (hedge a).mp ((hP.2.2 a).mp ha)
    · intro hs
      refine List.mem_map.mpr ⟨Sym2.map e.symm s, ?_, ?_⟩
      · rw [hP.2.2, hedge, Sym2.map_map]
        have hcomp : (e : V₁ → V₂) ∘ (e.symm : V₂ → V₁) = id := by funext x; simp
        simpa [hcomp] using hs
      · rw [Sym2.map_map]
        have hcomp : (e : V₁ → V₂) ∘ (e.symm : V₂ → V₁) = id := by funext x; simp
        rw [hcomp]; simp
  have hQ_pd : PathDecomposition G₂ Q := by
    refine ⟨fun q hq => ?_, hQ_acc⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hsp := hP.1 p hp
    refine ⟨by simpa using hsp.1, hsp.2.1.map e.injective, fun s hs => ?_⟩
    rw [map_steps] at hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    exact (hedge a).mp (hsp.2.2 a ha)
  refine ⟨hQ_pd, List.length_map .., fun v => ?_⟩
  have hflat_ends : Q.flatMap pathEnds = (P.flatMap pathEnds).map e := by
    simp only [Q, List.flatMap_map, List.map_flatMap]
    congr 1; funext p; exact hpathEnds_map p
  simp only [ends, hflat_ends]
  exact list_count_map_inj e e.injective (P.flatMap pathEnds) v

/-- Transport `SimpleGraph.Connected` across an adjacency-preserving bijection. -/
lemma transport_connected {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : V₁ ≃ V₂) (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (h1 : G₁.Connected) : G₂.Connected := by
  have : Nonempty V₂ := h1.nonempty.map e
  refine ⟨fun u v => ?_⟩
  obtain ⟨w⟩ := h1 (e.symm u) (e.symm v)
  have hmap : ∀ {a b : V₁}, G₁.Walk a b → G₂.Reachable (e a) (e b) := by
    intro a b p
    induction p with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact ((hadj _ _).mp h).reachable.trans ih
  simpa using hmap w

/-- Transport `TwoConnected` across an adjacency-preserving bijection. -/
lemma transport_twoConnected {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : V₁ ≃ V₂) (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (h1 : TwoConnected G₁) : TwoConnected G₂ := by
  refine ⟨by rw [← Fintype.card_congr e]; exact h1.1, transport_connected e hadj h1.2.1, fun v => ?_⟩
  let e' : {u : V₁ | u ≠ e.symm v} ≃ {u : V₂ | u ≠ v} :=
    { toFun := fun x => ⟨e x.1, fun h => x.2 (e.injective (by simpa using h))⟩
      invFun := fun y => ⟨e.symm y.1, fun h => y.2 (e.symm.injective (by simpa using h))⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  exact transport_connected e' (fun x y => hadj x.1 y.1) (h1.2.2 (e.symm v))

/-- Transport degrees across an adjacency-preserving bijection. -/
lemma transport_card_nbr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : V₁ ≃ V₂) (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) (u : V₁) :
    (nbr G₂ (e u)).card = (nbr G₁ u).card := by
  refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
  · intro y hy
    rw [mem_nbr] at hy ⊢
    exact (hadj u (e.symm y)).mpr (by simpa using hy)
  · intro y1 _ y2 _ hEq
    exact e.symm.injective hEq
  · intro x hx
    refine ⟨e x, (mem_nbr G₂).mpr ((hadj u x).mp ((mem_nbr G₁).mp hx)), e.symm_apply_apply x⟩

/-- Transport `IsEulerian` across an adjacency-preserving bijection. -/
lemma transport_isEulerian {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : V₁ ≃ V₂) (hadj : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (hE : IsEulerian G₁) : IsEulerian G₂ := by
  intro v
  have h := transport_card_nbr e hadj (e.symm v)
  simp only [e.apply_symm_apply] at h
  rw [h]
  exact hE (e.symm v)

/-- Restrict a graph to edges with both endpoints in `S : Finset V`. -/
def restrictGraph {V : Type*} (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩

/-- Lift a `PathDecomposition` of `induceFin G S` to `restrictGraph G S` on `V`. -/
lemma lift_induce_pathDecomposition {V : Type*} {G : SimpleGraph V} (S : Finset V)
    {P : List (List S)} (hP : PathDecomposition (induceFin G S) P) :
    let Q := P.map (List.map Subtype.val)
    PathDecomposition (restrictGraph G S) Q ∧
      Q.length = P.length ∧
      (∀ v : S, ends Q v.1 = ends P v) ∧
      (∀ v : V, v ∉ S → ends Q v = 0) := by
  intro Q
  have hval_inj : Function.Injective (Subtype.val : S → V) := Subtype.val_injective
  have hflat : Q.flatMap steps = (P.flatMap steps).map (Sym2.map Subtype.val) := by
    simp only [Q, List.flatMap_map, List.map_flatMap]
    congr 1; funext p; exact map_steps Subtype.val p
  have hpathEnds_map : ∀ p : List S, pathEnds (p.map Subtype.val) = (pathEnds p).map Subtype.val := by
    intro p; simp only [pathEnds, List.map_append, List.map_take, List.map_reverse]
  have hQ_acc : Accounts (restrictGraph G S) (Q.flatMap steps) := by
    rw [hflat]
    refine ⟨hP.2.1.map (Sym2.map.injective hval_inj), fun e => ?_⟩
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    constructor
    · intro hm
      obtain ⟨a, ha, hae⟩ := List.mem_map.mp hm
      rcases sym2_exists_eq a with ⟨u', v', rfl⟩
      have hadj' : G.Adj u'.1 v'.1 := (hP.2.2 _).mp ha
      simp only [Sym2.map_mk, Sym2.eq_iff] at hae
      rcases hae with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj', u'.2, v'.2⟩
      · exact ⟨hadj'.symm, v'.2, u'.2⟩
    · rintro ⟨hadj, hu, hv⟩
      exact List.mem_map.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (hP.2.2 _).mpr hadj, rfl⟩
  have hQ_pd : PathDecomposition (restrictGraph G S) Q := by
    refine ⟨fun q hq => ?_, hQ_acc⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hsp := hP.1 p hp
    refine ⟨by simpa using hsp.1, hsp.2.1.map hval_inj, fun e he => ?_⟩
    exact (hQ_acc.2 e).mp (List.mem_flatMap.mpr ⟨p.map Subtype.val, hq, he⟩)
  have hflat_ends : Q.flatMap pathEnds = (P.flatMap pathEnds).map Subtype.val := by
    simp only [Q, List.flatMap_map, List.map_flatMap]
    congr 1; funext p; exact hpathEnds_map p
  refine ⟨hQ_pd, List.length_map .., fun v => ?_, fun v hv => ?_⟩
  · simp only [ends, hflat_ends]
    exact list_count_map_inj Subtype.val hval_inj (P.flatMap pathEnds) v
  · simp only [ends, hflat_ends, List.count_eq_zero]
    intro hmem
    obtain ⟨w, _, hwv⟩ := List.mem_map.mp hmem
    exact hv (hwv ▸ w.2)

/-- Degree in `restrictGraph G S` at `v : S` equals degree in `induceFin G S`. -/
lemma card_nbr_restrictGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) (v : S) :
    (nbr (restrictGraph G S) v.1).card = (nbr (induceFin G S) v).card := by
  refine Finset.card_bij (fun y hy => ⟨y, ((mem_nbr (restrictGraph G S)).mp hy).2.2⟩) ?_ ?_ ?_
  · intro y hy
    exact (mem_nbr (induceFin G S)).mpr ((mem_nbr (restrictGraph G S)).mp hy).1
  · intro y1 _ y2 _ hEq
    exact congrArg Subtype.val hEq
  · intro u hu
    exact ⟨u.1, (mem_nbr (restrictGraph G S)).mpr ⟨(mem_nbr (induceFin G S)).mp hu, v.2, u.2⟩, rfl⟩

end EquivTransport

/-! ## Section 2: `C5_1AB` §A1 Two-Side Splicing Operations & Full Table -/

section SectionA1

variable {V : Type*}

/-- Every vertex in `pathInside p` splits a `Nodup` path into two nonempty sides. -/
private lemma split_at_mem_inside {p : List V} (hnd : p.Nodup) {x : V} (hx : x ∈ pathInside p) :
    ∃ L R : List V,
      p = L ++ x :: R ∧ L ≠ [] ∧ R ≠ [] ∧ x ∉ L ∧ x ∉ R ∧
      L.Nodup ∧ R.Nodup ∧ ∀ u ∈ L, u ∉ R := by
  have hx_mem : x ∈ p := List.mem_of_mem_drop (List.mem_of_mem_dropLast hx)
  obtain ⟨L, R, hp_eq, hxL, hxR, hLnd, hRnd, hdisj⟩ := split_at_mem hnd hx_mem
  have hLne : L ≠ [] := by
    intro hL0; subst hL0
    rw [hp_eq] at hx
    simp only [pathInside, List.nil_append, List.drop_succ_cons, List.drop_zero] at hx
    exact hxR (List.mem_of_mem_dropLast hx)
  have hRne : R ≠ [] := by
    intro hR0; subst hR0
    rw [hp_eq] at hx
    have hpi : pathInside (L ++ [x]) = L.drop 1 := by
      simp only [pathInside]
      have hdrop_snoc : ∀ (t : List V), (t ++ [x]).dropLast = t := by
        intro t; induction t with
        | nil => rfl
        | cons b s ih =>
          rw [List.cons_append,
            List.dropLast_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil x [])), ih]
      cases L with
      | nil => exact (hLne rfl).elim
      | cons a t =>
        change ((a :: t ++ [x]).drop 1).dropLast = t
        rw [List.cons_append, List.drop_succ_cons, List.drop_zero, hdrop_snoc]
    rw [hpi] at hx
    exact hxL (List.mem_of_mem_drop hx)
  exact ⟨L, R, hp_eq, hLne, hRne, hxL, hxR, hLnd, hRnd, hdisj⟩

lemma getLast_append_cons_eq {α : Type*} (L : List α) (x : α) (T : List α) :
    (L ++ x :: T).getLast (List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil x T)) =
      (x :: T).getLast (List.cons_ne_nil x T) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append]
    rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil t (List.cons_ne_nil x T)), ih]

/-- **A1 Split Operation (`split_internal_at`):**
    Splitting a path internally at `x` (`0 < inside P x`) increases path count by `1`,
    increases `ends P x` by `2`, and preserves `ends` at every other vertex. -/
theorem split_internal_at {G : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition G P) {x : V} (hins : 0 < inside P x) :
    ∃ R : List (List V),
      PathDecomposition G R ∧
      R.length = P.length + 1 ∧
      ∀ v : V, ends R v = ends P v + (if v = x then 2 else 0) := by
  have hmem_in : x ∈ P.flatMap pathInside := List.count_pos_iff.mp hins
  obtain ⟨p, hpP, hxp⟩ := List.mem_flatMap.mp hmem_in
  obtain ⟨P1, P2, hPeq⟩ := List.append_of_mem hpP
  have hsp := hP.1 p hpP
  obtain ⟨L, T, hpeq, hLne, hTne, hxL, hxT, hLnd, hTnd, _⟩ := split_at_mem_inside hsp.2.1 hxp
  let p1 : List V := L ++ [x]
  let p2 : List V := x :: T
  let R : List (List V) := P1 ++ p1 :: p2 :: P2
  have hp1_len : 2 ≤ p1.length := by
    have : 1 ≤ L.length := List.length_pos_iff.mpr hLne
    simp only [p1, List.length_append, List.length_singleton]; omega
  have hp2_len : 2 ≤ p2.length := by
    have : 1 ≤ T.length := List.length_pos_iff.mpr hTne
    simp only [p2, List.length_cons]; omega
  have hp1_nd : p1.Nodup := by
    rw [List.nodup_append]
    exact ⟨hLnd, List.nodup_singleton x, fun a ha b hb hEq => hxL (List.mem_singleton.mp hb ▸ hEq ▸ ha)⟩
  have hp2_nd : p2.Nodup := List.nodup_cons.mpr ⟨hxT, hTnd⟩
  have hsteps_split : steps p = steps p1 ++ steps p2 := by
    rw [hpeq]; exact steps_append_cons L x T
  have hflat_eq : R.flatMap steps = P.flatMap steps := by
    rw [hPeq]
    simp only [R, List.flatMap_append, List.flatMap_cons, hsteps_split, List.append_assoc]
  have hR_acc : Accounts G (R.flatMap steps) := hflat_eq ▸ hP.2
  have hR_pd : PathDecomposition G R := by
    refine ⟨fun q hq => ?_, hR_acc⟩
    simp only [R, List.mem_append, List.mem_cons] at hq
    rcases hq with h1 | rfl | rfl | h2
    · exact hP.1 q (hPeq ▸ List.mem_append_left _ h1)
    · exact ⟨hp1_len, hp1_nd, fun e he => (hR_acc.2 e).mp (List.mem_flatMap.mpr ⟨p1, by simp [R], he⟩)⟩
    · exact ⟨hp2_len, hp2_nd, fun e he => (hR_acc.2 e).mp (List.mem_flatMap.mpr ⟨p2, by simp [R], he⟩)⟩
    · exact hP.1 q (hPeq ▸ List.mem_append_right _ (List.mem_cons_of_mem p h2))
  have hends_pair : ∀ v : V,
      (pathEnds p1).count v + (pathEnds p2).count v =
        (pathEnds p).count v + (if v = x then 2 else 0) := by
    intro v
    cases hL : L with
    | nil => exact (hLne hL).elim
    | cons a L' =>
      have hp1_e : pathEnds p1 = [a, x] := by
        simp only [p1, hL, List.cons_append]
        have hne : L' ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil L' (List.cons_ne_nil x [])
        rw [pathEnds_eq_head_last (by simp only [List.length_cons, List.length_append]; omega)
          (List.cons_ne_nil _ _), List.head_cons, List.getLast_cons hne, List.getLast_append_singleton]
      have hp2_e : pathEnds p2 = [x, T.getLast hTne] := by
        simp only [p2]
        rw [pathEnds_eq_head_last hp2_len (List.cons_ne_nil _ _), List.head_cons, List.getLast_cons hTne]
      have hp_e : pathEnds p = [a, T.getLast hTne] := by
        have hpeq' : p = a :: (L' ++ x :: T) := by simpa [hL] using hpeq
        have htail_ne : L' ++ x :: T ≠ [] :=
          List.append_ne_nil_of_right_ne_nil L' (List.cons_ne_nil x T)
        rw [hpeq', pathEnds_eq_head_last (hpeq' ▸ hsp.1) (List.cons_ne_nil _ _),
          List.head_cons, List.getLast_cons htail_ne,
          getLast_append_cons_eq L' x T, List.getLast_cons hTne]
      rw [hp1_e, hp2_e, hp_e]
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      by_cases h1 : a = v <;> by_cases h2 : x = v <;> by_cases h3 : T.getLast hTne = v <;>
        simp [h1, h2, h3, show (v = x) ↔ (x = v) from eq_comm]
  refine ⟨R, hR_pd, ?_, fun v => ?_⟩
  · rw [hPeq]; simp only [R, List.length_append, List.length_cons]; omega
  · rw [hPeq]
    simp only [ends, R, List.flatMap_append, List.flatMap_cons, List.count_append]
    have hpv := hends_pair v
    omega

/-- Edge-disjoint two-side decomposition meeting exclusively at a single vertex `x`. -/
def TwoSideSplit (G G1 G2 : SimpleGraph V) (A B : Finset V) (x : V) : Prop :=
  A ∩ B = {x} ∧
  (∀ u v, G1.Adj u v → u ∈ A ∧ v ∈ A) ∧
  (∀ u v, G2.Adj u v → u ∈ B ∧ v ∈ B) ∧
  (∀ u v, G.Adj u v ↔ G1.Adj u v ∨ G2.Adj u v)

/-- Symmetry of `TwoSideSplit` swapping the two sides. -/
lemma twoSideSplit_symm {G G1 G2 : SimpleGraph V} {A B : Finset V} {x : V}
    (h : TwoSideSplit G G1 G2 A B x) : TwoSideSplit G G2 G1 B A x :=
  ⟨by rw [Finset.inter_comm]; exact h.1, h.2.2.1, h.2.1, fun u v => (h.2.2.2 u v).trans or_comm⟩

/-- Every vertex of a positive simple path in `G1` lies in `A`. -/
private lemma mem_side_of_simplePath {G1 : SimpleGraph V} {A : Finset V}
    (hA : ∀ u v, G1.Adj u v → u ∈ A ∧ v ∈ A) {p : List V} (hp : SimplePath G1 p)
    {u : V} (hu : u ∈ p) : u ∈ A := by
  have haux : ∀ l : List V, 2 ≤ l.length → (∀ e ∈ steps l, e ∈ G1.edgeSet) → ∀ w ∈ l, w ∈ A := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons a t ih =>
      intro hlen hst w hw
      cases t with
      | nil => simp at hlen
      | cons b r =>
        have hab : G1.Adj a b := hst s(a, b) (by rw [steps_cons_cons]; exact List.mem_cons_self)
        rcases List.mem_cons.mp hw with hwa | hwt
        · exact hwa ▸ (hA a b hab).1
        · cases r with
          | nil =>
            have hwb : w = b := List.mem_singleton.mp hwt
            exact hwb ▸ (hA a b hab).2
          | cons c s =>
            exact ih (by simp) (fun e he => hst e (by rw [steps_cons_cons]; exact List.mem_cons_of_mem _ he)) w hwt
  exact haux p hp.1 hp.2.2 u hu

/-- Orient a `Nodup` path of length `≥ 2` having endpoint `x` so `x` is at the tail (`L ++ [x]`). -/
private lemma orient_to_last {p : List V} (hlen : 2 ≤ p.length) (hnd : p.Nodup)
    {x : V} (hx : x ∈ pathEnds p) :
    ∃ L : List V, L ≠ [] ∧ x ∉ L ∧ L.Nodup ∧
      (∀ u ∈ L, u ∈ p) ∧
      (↑(steps (L ++ [x])) : Multiset (Sym2 V)) = ↑(steps p) ∧
      (↑(pathEnds (L ++ [x])) : Multiset V) = ↑(pathEnds p) ∧
      (pathEnds p).count x = 1 := by
  have hne : p ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hpe := pathEnds_eq_head_last hlen hne
  have hhd_ne_lst : p.head hne ≠ p.getLast hne := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b r =>
        obtain ⟨ha_not, _⟩ := List.nodup_cons.mp hnd
        rw [List.head_cons, List.getLast_cons (List.cons_ne_nil b r)]
        intro hEq
        exact ha_not (hEq ▸ List.getLast_mem (List.cons_ne_nil b r))
  rw [hpe, List.mem_cons, List.mem_singleton] at hx
  have hcnt1 : (pathEnds p).count x = 1 := by
    rw [hpe]; simp only [List.count_cons, List.count_nil, beq_iff_eq]
    rcases hx with rfl | rfl
    · simp [hhd_ne_lst.symm]
    · simp [hhd_ne_lst]
  have hex_q : ∃ (q : List V) (hqne : q ≠ []), q.length = p.length ∧ q.Nodup ∧
      (∀ u, u ∈ q ↔ u ∈ p) ∧
      (↑(steps q) : Multiset (Sym2 V)) = ↑(steps p) ∧
      (↑(pathEnds q) : Multiset V) = ↑(pathEnds p) ∧
      q.getLast hqne = x := by
    rcases hx with rfl | rfl
    · have hne' : p.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
      refine ⟨p.reverse, hne', List.length_reverse,
        List.nodup_reverse.mpr hnd, fun u => List.mem_reverse,
        steps_reverse_multiset p, ?_, List.getLast_reverse hne'⟩
      rw [pathEnds_eq_head_last (by simpa using hlen) hne', hpe, List.head_reverse hne', List.getLast_reverse hne']
      simp only [← Multiset.cons_coe, Multiset.coe_nil]
      exact Multiset.cons_swap _ _ _
    · exact ⟨p, hne, rfl, hnd, fun _ => Iff.rfl, rfl, rfl, rfl⟩
  obtain ⟨q, hqne, hqlen, hqnd, hqmem, hqsteps, hqends, hqlast⟩ := hex_q
  have hdecomp : q.dropLast ++ [x] = q := by
    rw [← hqlast]; exact List.dropLast_append_getLast hqne
  let L := q.dropLast
  have hLne : L ≠ [] := by
    intro h0
    have hlen1 : q.length = 1 := by
      rw [← hdecomp]
      change (L ++ [x]).length = 1
      rw [h0]; rfl
    omega
  have hnd' : (L ++ [x]).Nodup := hdecomp ▸ hqnd
  rw [List.nodup_append] at hnd'
  refine ⟨L, hLne, fun hxL => hnd'.2.2 x hxL x (List.mem_singleton_self x) rfl, hnd'.1,
    fun u hu => (hqmem u).mp (hdecomp ▸ List.mem_append_left _ hu),
    hdecomp.symm ▸ hqsteps, hdecomp.symm ▸ hqends, hcnt1⟩

/-- Orient a `Nodup` path of length `≥ 2` having endpoint `x` so `x` is at the head (`x :: R`). -/
private lemma orient_to_head {p : List V} (hlen : 2 ≤ p.length) (hnd : p.Nodup)
    {x : V} (hx : x ∈ pathEnds p) :
    ∃ R : List V, R ≠ [] ∧ x ∉ R ∧ R.Nodup ∧
      (∀ u ∈ R, u ∈ p) ∧
      (↑(steps (x :: R)) : Multiset (Sym2 V)) = ↑(steps p) ∧
      (↑(pathEnds (x :: R)) : Multiset V) = ↑(pathEnds p) ∧
      (pathEnds p).count x = 1 := by
  obtain ⟨L, hLne, hxL, hLnd, hLmem, hLsteps, hLends, hcnt1⟩ := orient_to_last hlen hnd hx
  refine ⟨L.reverse, List.reverse_ne_nil_iff.mpr hLne, by simpa using hxL,
    List.nodup_reverse.mpr hLnd, fun u hu => hLmem u (List.mem_reverse.mp hu), ?_, ?_, hcnt1⟩
  · have hrev : (L ++ [x]).reverse = x :: L.reverse := by simp
    rw [← hrev, steps_reverse_multiset, hLsteps]
  · have hrev : (L ++ [x]).reverse = x :: L.reverse := by simp
    have hlen' : 2 ≤ (L ++ [x]).length := by
      have : 1 ≤ L.length := List.length_pos_iff.mpr hLne
      simp only [List.length_append, List.length_singleton]; omega
    have hne' : L ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil x [])
    have hne_r : (L ++ [x]).reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne'
    rw [← hrev, pathEnds_eq_head_last (by simpa using hlen') hne_r,
      List.head_reverse hne_r, List.getLast_reverse hne_r, ← hLends, pathEnds_eq_head_last hlen' hne']
    simp only [← Multiset.cons_coe, Multiset.coe_nil]
    exact Multiset.cons_swap _ _ _

/-- Inductive `k`-fold joining of endpoint occurrences at `x` between two side path families. -/
private lemma join_k_aux {G G1 G2 : SimpleGraph V} {A B : Finset V} {x : V}
    (hsplit : TwoSideSplit G G1 G2 A B x) :
    ∀ (k : ℕ) (P1 P2 : List (List V)),
      (∀ p ∈ P1, SimplePath G1 p) →
      (∀ q ∈ P2, SimplePath G2 q) →
      k ≤ ends P1 x →
      k ≤ ends P2 x →
      ∃ R : List (List V),
        (∀ r ∈ R, SimplePath G r) ∧
        R.length + k = P1.length + P2.length ∧
        (↑(R.flatMap steps) : Multiset (Sym2 V)) = ↑(P1.flatMap steps) + ↑(P2.flatMap steps) ∧
        ∀ v : V, ends R v + (if v = x then 2 * k else 0) = ends P1 v + ends P2 v := by
  intro k
  induction k with
  | zero =>
    intro P1 P2 hP1 hP2 _ _
    refine ⟨P1 ++ P2, fun r hr => ?_, by simp, by simp [← Multiset.coe_add], fun v => by simp [ends]⟩
    rcases List.mem_append.mp hr with h1 | h2
    · have hp := hP1 r h1
      exact ⟨hp.1, hp.2.1, fun e he => by
        rcases sym2_exists_eq e with ⟨u, v, rfl⟩
        exact (hsplit.2.2.2 u v).mpr (Or.inl (hp.2.2 _ he))⟩
    · have hq := hP2 r h2
      exact ⟨hq.1, hq.2.1, fun e he => by
        rcases sym2_exists_eq e with ⟨u, v, rfl⟩
        exact (hsplit.2.2.2 u v).mpr (Or.inr (hq.2.2 _ he))⟩
  | succ k ih =>
    intro P1 P2 hP1 hP2 hk1 hk2
    have hx1 : x ∈ P1.flatMap pathEnds := List.count_pos_iff.mp (by omega : 0 < ends P1 x)
    have hx2 : x ∈ P2.flatMap pathEnds := List.count_pos_iff.mp (by omega : 0 < ends P2 x)
    obtain ⟨p, hpP1, hxp⟩ := List.mem_flatMap.mp hx1
    obtain ⟨q, hqP2, hxq⟩ := List.mem_flatMap.mp hx2
    obtain ⟨P1a, P1b, hP1eq⟩ := List.append_of_mem hpP1
    obtain ⟨P2a, P2b, hP2eq⟩ := List.append_of_mem hqP2
    let P1' := P1a ++ P1b
    let P2' := P2a ++ P2b
    have hsp := hP1 p hpP1
    have hsq := hP2 q hqP2
    obtain ⟨L, hLne, hxL, hLnd, hLmem, hLsteps, hLends, hpcnt⟩ := orient_to_last hsp.1 hsp.2.1 hxp
    obtain ⟨M, hMne, hxM, hMnd, hMmem, hMsteps, hMends, hqcnt⟩ := orient_to_head hsq.1 hsq.2.1 hxq
    have hP1'_sub : ∀ r ∈ P1', SimplePath G1 r := fun r hr =>
      hP1 r (hP1eq ▸ by
        rcases List.mem_append.mp hr with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem p h))
    have hP2'_sub : ∀ r ∈ P2', SimplePath G2 r := fun r hr =>
      hP2 r (hP2eq ▸ by
        rcases List.mem_append.mp hr with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem q h))
    have hends1_split : ∀ v, ends P1 v = ends P1' v + (pathEnds p).count v := fun v => by
      rw [hP1eq]; simp only [ends, P1', List.flatMap_append, List.flatMap_cons, List.count_append]; omega
    have hends2_split : ∀ v, ends P2 v = ends P2' v + (pathEnds q).count v := fun v => by
      rw [hP2eq]; simp only [ends, P2', List.flatMap_append, List.flatMap_cons, List.count_append]; omega
    have hk1' : k ≤ ends P1' x := by have := hends1_split x; omega
    have hk2' : k ≤ ends P2' x := by have := hends2_split x; omega
    obtain ⟨R', hR'sp, hR'len, hR'bag, hR'ends⟩ := ih P1' P2' hP1'_sub hP2'_sub hk1' hk2'
    let r : List V := L ++ x :: M
    have hr_len : 2 ≤ r.length := by
      have : 1 ≤ L.length := List.length_pos_iff.mpr hLne
      simp only [r, List.length_append, List.length_cons]; omega
    have hr_nd : r.Nodup := by
      rw [List.nodup_append]
      refine ⟨hLnd, List.nodup_cons.mpr ⟨hxM, hMnd⟩, fun a haL b hbM hab => ?_⟩
      subst hab
      rcases List.mem_cons.mp hbM with rfl | haM
      · exact hxL haL
      · have haA : a ∈ A := mem_side_of_simplePath hsplit.2.1 hsp (hLmem a haL)
        have haB : a ∈ B := mem_side_of_simplePath hsplit.2.2.1 hsq (hMmem a haM)
        have hax : a = x := mem_singleton.mp (hsplit.1 ▸ mem_inter.mpr ⟨haA, haB⟩)
        exact hxL (hax ▸ haL)
    have hr_steps : (↑(steps r) : Multiset (Sym2 V)) = ↑(steps p) + ↑(steps q) := by
      change (↑(steps (L ++ x :: M)) : Multiset (Sym2 V)) = _
      rw [steps_append_cons L x M, ← Multiset.coe_add, hLsteps, hMsteps]
    have hr_edges : ∀ e ∈ steps r, e ∈ G.edgeSet := by
      intro e he
      have hmem := iff_of_eq (congrArg (e ∈ ·) hr_steps)
      simp only [Multiset.mem_coe, Multiset.mem_add] at hmem
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      rcases hmem.mp he with hp_e | hq_e
      · exact (hsplit.2.2.2 u v).mpr (Or.inl (hsp.2.2 _ hp_e))
      · exact (hsplit.2.2.2 u v).mpr (Or.inr (hsq.2.2 _ hq_e))
    have hr_ends : ∀ v : V,
        (pathEnds r).count v + (if v = x then 2 else 0) = (pathEnds p).count v + (pathEnds q).count v := by
      intro v
      have hL_cnt : (pathEnds (L ++ [x])).count v = (pathEnds p).count v := by
        simpa only [Multiset.coe_count] using congrArg (Multiset.count v) hLends
      have hM_cnt : (pathEnds (x :: M)).count v = (pathEnds q).count v := by
        simpa only [Multiset.coe_count] using congrArg (Multiset.count v) hMends
      rw [← hL_cnt, ← hM_cnt]
      cases hL : L with
      | nil => exact (hLne hL).elim
      | cons a L' =>
        have h1 : pathEnds (a :: L' ++ [x]) = [a, x] := by
          have hne : L' ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil L' (List.cons_ne_nil x [])
          rw [List.cons_append,
            pathEnds_eq_head_last (by simp only [List.length_cons, List.length_append]; omega)
              (List.cons_ne_nil _ _),
            List.head_cons, List.getLast_cons hne, List.getLast_append_singleton]
        have h2 : pathEnds (x :: M) = [x, M.getLast hMne] := by
          have h2len : 2 ≤ (x :: M).length := by
            have : 1 ≤ M.length := List.length_pos_iff.mpr hMne
            simp only [List.length_cons]; omega
          rw [pathEnds_eq_head_last h2len (List.cons_ne_nil _ _), List.head_cons, List.getLast_cons hMne]
        have h3 : pathEnds r = [a, M.getLast hMne] := by
          have hr_eq : r = a :: (L' ++ x :: M) := by simp [r, hL]
          have htail_ne : L' ++ x :: M ≠ [] :=
            List.append_ne_nil_of_right_ne_nil L' (List.cons_ne_nil x M)
          rw [hr_eq, pathEnds_eq_head_last (hr_eq ▸ hr_len) (List.cons_ne_nil _ _),
            List.head_cons, List.getLast_cons htail_ne,
            getLast_append_cons_eq L' x M, List.getLast_cons hMne]
        rw [h1, h2, h3]
        simp only [List.count_cons, List.count_nil, beq_iff_eq]
        by_cases ha : a = v <;> by_cases hx' : x = v <;> by_cases hm : M.getLast hMne = v <;>
          simp [ha, hx', hm, show (v = x) ↔ (x = v) from eq_comm]
    refine ⟨r :: R', ?_, ?_, ?_, fun v => ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨hr_len, hr_nd, hr_edges⟩
      · exact hR'sp s hs'
    · rw [hP1eq, hP2eq] at *
      simp only [P1', P2', List.length_cons, List.length_append] at hR'len ⊢
      omega
    · have hbag1 : (↑(P1.flatMap steps) : Multiset (Sym2 V)) = ↑(P1'.flatMap steps) + ↑(steps p) := by
        rw [hP1eq]; simp only [P1', List.flatMap_append, List.flatMap_cons, ← Multiset.coe_add]; ac_rfl
      have hbag2 : (↑(P2.flatMap steps) : Multiset (Sym2 V)) = ↑(P2'.flatMap steps) + ↑(steps q) := by
        rw [hP2eq]; simp only [P2', List.flatMap_append, List.flatMap_cons, ← Multiset.coe_add]; ac_rfl
      simp only [List.flatMap_cons, ← Multiset.coe_add, hr_steps, hR'bag, hbag1, hbag2]
      ac_rfl
    · have h1 := hends1_split v
      have h2 := hends2_split v
      have h3 := hR'ends v
      have h4 := hr_ends v
      have hcons : ends (r :: R') v = (pathEnds r).count v + ends R' v := by
        simp only [ends, List.flatMap_cons, List.count_append]
      rw [hcons]
      split_ifs at h3 h4 ⊢ <;> omega

/-- **A1 Master Join Theorem (`two_side_join`):**
    Given a two-side split `A ∩ B = {x}`, path decompositions `P1` of `G1` and `P2` of `G2`,
    and `k ≤ min (ends P1 x) (ends P2 x)`, joining `k` endpoint pairs at `x` yields a
    `PathDecomposition G R` with `R.length + k = P1.length + P2.length` and exact endpoint counts. -/
theorem two_side_join {G G1 G2 : SimpleGraph V} {A B : Finset V} {x : V}
    (hsplit : TwoSideSplit G G1 G2 A B x)
    {P1 P2 : List (List V)} (hP1 : PathDecomposition G1 P1) (hP2 : PathDecomposition G2 P2)
    {k : ℕ} (hk1 : k ≤ ends P1 x) (hk2 : k ≤ ends P2 x) :
    ∃ R : List (List V),
      PathDecomposition G R ∧
      R.length + k = P1.length + P2.length ∧
      ∀ v : V, ends R v + (if v = x then 2 * k else 0) = ends P1 v + ends P2 v := by
  obtain ⟨R, hRsp, hRlen, hRbag, hRends⟩ := join_k_aux hsplit k P1 P2 hP1.1 hP2.1 hk1 hk2
  have hdisj_G12 : ∀ e : Sym2 V, e ∈ G1.edgeSet → e ∉ G2.edgeSet := by
    intro e h1 h2
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    have hu : u = x := mem_singleton.mp (hsplit.1 ▸ mem_inter.mpr ⟨(hsplit.2.1 u v h1).1, (hsplit.2.2.1 u v h2).1⟩)
    have hv : v = x := mem_singleton.mp (hsplit.1 ▸ mem_inter.mpr ⟨(hsplit.2.1 u v h1).2, (hsplit.2.2.1 u v h2).2⟩)
    exact h1.ne (hu.trans hv.symm)
  have hR_nd : (R.flatMap steps).Nodup := by
    apply Multiset.coe_nodup.mp
    rw [hRbag, Multiset.nodup_add]
    refine ⟨Multiset.coe_nodup.mpr hP1.2.1, Multiset.coe_nodup.mpr hP2.2.1,
      Multiset.disjoint_left.mpr fun {e} he1 he2 => ?_⟩
    exact hdisj_G12 e ((hP1.2.2 e).mp (Multiset.mem_coe.mp he1)) ((hP2.2.2 e).mp (Multiset.mem_coe.mp he2))
  have hR_mem : ∀ e, e ∈ R.flatMap steps ↔ e ∈ G.edgeSet := by
    intro e
    have hmem := iff_of_eq (congrArg (e ∈ ·) hRbag)
    simp only [Multiset.mem_coe, Multiset.mem_add, hP1.2.2, hP2.2.2] at hmem
    rw [hmem]
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    exact (hsplit.2.2.2 u v).symm
  exact ⟨R, ⟨hRsp, hR_nd, hR_mem⟩, hRlen, hRends⟩

/-- **A1 Split-on-A then Join-2 (`a1_splitA_join2`):**
    Covers table entries `EE (0, 2) -> 0` (saving 1) and `EO (0, 3) -> 1` (saving 1)
    whenever `0 < inside P1 x`. -/
theorem a1_splitA_join2 {G G1 G2 : SimpleGraph V} {A B : Finset V} {x : V}
    (hsplit : TwoSideSplit G G1 G2 A B x)
    {P1 P2 : List (List V)} (hP1 : PathDecomposition G1 P1) (hP2 : PathDecomposition G2 P2)
    (hins1 : 0 < inside P1 x) (h2 : 2 ≤ ends P2 x) :
    ∃ R : List (List V),
      PathDecomposition G R ∧
      R.length + 1 = P1.length + P2.length ∧
      ∀ v : V, ends R v + (if v = x then 2 else 0) = ends P1 v + ends P2 v := by
  obtain ⟨P1', hP1', hP1'len, hP1'ends⟩ := split_internal_at hP1 hins1
  have hk1 : 2 ≤ ends P1' x := by have := hP1'ends x; simp at this; omega
  obtain ⟨R, hR, hRlen, hRends⟩ := two_side_join hsplit hP1' hP2 hk1 h2
  refine ⟨R, hR, by omega, fun v => ?_⟩
  have h1 := hP1'ends v
  have h2' := hRends v
  split_ifs at h1 h2' ⊢ <;> omega

/-- **A1 Split-on-A then Join-3 (`a1_splitA_join3`):**
    Covers optional `OO (1, 3) -> 0` (saving 2) when `deg_G1 x ≥ 3` (`0 < inside P1 x`). -/
theorem a1_splitA_join3 {G G1 G2 : SimpleGraph V} {A B : Finset V} {x : V}
    (hsplit : TwoSideSplit G G1 G2 A B x)
    {P1 P2 : List (List V)} (hP1 : PathDecomposition G1 P1) (hP2 : PathDecomposition G2 P2)
    (hins1 : 0 < inside P1 x) (h1 : 1 ≤ ends P1 x) (h2 : 3 ≤ ends P2 x) :
    ∃ R : List (List V),
      PathDecomposition G R ∧
      R.length + 2 = P1.length + P2.length ∧
      ∀ v : V, ends R v + (if v = x then 4 else 0) = ends P1 v + ends P2 v := by
  obtain ⟨P1', hP1', hP1'len, hP1'ends⟩ := split_internal_at hP1 hins1
  have hk1 : 3 ≤ ends P1' x := by have := hP1'ends x; simp at this; omega
  obtain ⟨R, hR, hRlen, hRends⟩ := two_side_join hsplit hP1' hP2 hk1 h2
  refine ⟨R, hR, by omega, fun v => ?_⟩
  have h1' := hP1'ends v
  have h2' := hRends v
  split_ifs at h1' h2' ⊢ <;> omega

/-- **A1 Split-on-A Keep (`a1_splitA_keep`):**
    Covers table entry `EE (0, 0) -> 2` (saving `-1`) when `0 < inside P1 x`. -/
theorem a1_splitA_keep {G G1 G2 : SimpleGraph V} {A B : Finset V} {x : V}
    (hsplit : TwoSideSplit G G1 G2 A B x)
    {P1 P2 : List (List V)} (hP1 : PathDecomposition G1 P1) (hP2 : PathDecomposition G2 P2)
    (hins1 : 0 < inside P1 x) :
    ∃ R : List (List V),
      PathDecomposition G R ∧
      R.length = P1.length + P2.length + 1 ∧
      ∀ v : V, ends R v = ends P1 v + ends P2 v + (if v = x then 2 else 0) := by
  obtain ⟨P1', hP1', hP1'len, hP1'ends⟩ := split_internal_at hP1 hins1
  obtain ⟨R, hR, hRlen, hRends⟩ := two_side_join hsplit hP1' hP2 (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨R, hR, by omega, fun v => ?_⟩
  have h1 := hP1'ends v
  have h2 := hRends v
  simp only [mul_zero, ite_self, add_zero] at h2
  split_ifs at h1 ⊢ <;> omega

/-- **A1 Ceiling Price Identity (`delta_ceil`):**
    For two sides of orders `a, b ≥ 2` meeting at `x` (`n = a + b - 1`),
    `ceilHalf a + ceilHalf b = ceilHalf (a + b - 1) + (if a % 2 = 0 ∧ b % 2 = 0 then 0 else 1)`. -/
lemma delta_ceil {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ceilHalf a + ceilHalf b =
      ceilHalf (a + b - 1) + (if a % 2 = 0 ∧ b % 2 = 0 then 0 else 1) := by
  unfold ceilHalf
  split_ifs <;> omega

end SectionA1

/-! ## Section 3: `C5_1AB` §A2 Cut-Vertex Splits, Eligible Cuts & Pendant Cores -/

section SectionA2

variable {V : Type*} [Fintype V]

/-- A subset `S` avoiding `x` that has no edges to `(univ.erase x) \ S`. -/
def CutClosed (G : SimpleGraph V) (x : V) (S : Finset V) : Prop :=
  x ∉ S ∧ ∀ u ∈ S, ∀ v : V, v ≠ x → G.Adj u v → v ∈ S

/-- Reachability component of `u` inside `G - x`. -/
def cutComp (G : SimpleGraph V) (x u : V) : Finset V :=
  Finset.univ.filter fun v =>
    ∃ (hu : u ≠ x) (hv : v ≠ x),
      (G.induce {w : V | w ≠ x}).Reachable ⟨u, hu⟩ ⟨v, hv⟩

lemma mem_cutComp_self {G : SimpleGraph V} {x u : V} (hu : u ≠ x) : u ∈ cutComp G x u :=
  mem_filter.mpr ⟨mem_univ u, hu, hu, Reachable.refl _⟩

lemma cutClosed_cutComp (G : SimpleGraph V) (x u : V) : CutClosed G x (cutComp G x u) := by
  refine ⟨fun hx => ?_, fun a ha b hb hadj => ?_⟩
  · obtain ⟨_, hx', _⟩ := (mem_filter.mp hx).2
    exact hx' rfl
  · obtain ⟨hu, ha', hreach⟩ := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ b, hu, hb, hreach.trans ?_⟩
    exact SimpleGraph.Adj.reachable (G := G.induce {w : V | w ≠ x}) hadj

lemma cutClosed_compl {G : SimpleGraph V} {x : V} {S : Finset V} (hS : CutClosed G x S) :
    CutClosed G x ((Finset.univ.erase x) \ S) := by
  refine ⟨fun hx => (mem_erase.mp (mem_sdiff.mp hx).1).1 rfl, fun u hu v hv hadj => ?_⟩
  refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv, mem_univ v⟩, fun hvS => ?_⟩
  exact (mem_sdiff.mp hu).2 (hS.2 v hvS u (mem_erase.mp (mem_sdiff.mp hu).1).1 hadj.symm)

omit [Fintype V] in
/-- In a connected graph `G`, adjoining `x` to any `CutClosed G x S` yields a connected induced graph. -/
lemma connected_induceFin_insert_cutClosed {G : SimpleGraph V} (hG : G.Connected)
    {x : V} {S : Finset V} (hS : CutClosed G x S) :
    (induceFin G (insert x S)).Connected := by
  let A : Finset V := insert x S
  have hxA : x ∈ A := mem_insert_self x S
  have : Nonempty A := ⟨⟨x, hxA⟩⟩
  have hwalk : ∀ {a c : V} (p : G.Walk a c), c = x → ∀ (ha : a ∈ S),
      (induceFin G A).Reachable ⟨a, mem_insert_of_mem ha⟩ ⟨x, hxA⟩ := by
    intro a c p
    induction p with
    | nil => intro hcx ha; exact (hS.1 (hcx ▸ ha)).elim
    | @cons a b c hab _ ih =>
      intro hcx ha
      by_cases hbx : b = x
      · have hab' : G.Adj a x := hbx ▸ hab
        have h1 : (induceFin G A).Adj ⟨a, mem_insert_of_mem ha⟩ ⟨x, hxA⟩ := hab'
        exact h1.reachable
      · have hbS : b ∈ S := hS.2 a ha b hbx hab
        have h1 : (induceFin G A).Adj ⟨a, mem_insert_of_mem ha⟩ ⟨b, mem_insert_of_mem hbS⟩ := hab
        exact h1.reachable.trans (ih hcx hbS)
  have hreach_x : ∀ u : A, (induceFin G A).Reachable u ⟨x, hxA⟩ := by
    intro u
    by_cases hux : u.1 = x
    · have : u = ⟨x, hxA⟩ := Subtype.ext hux
      rw [this]
    · have huS : u.1 ∈ S := (mem_insert.mp u.2).resolve_left hux
      obtain ⟨w⟩ := hG u.1 x
      exact hwalk w rfl huS
  exact ⟨fun u v => (hreach_x u).trans (hreach_x v).symm⟩

/-- Induced side split produced by any `CutClosed G x S`. -/
lemma cut_side_split {G : SimpleGraph V} (hG : G.Connected) {x : V} {S : Finset V}
    (hS : CutClosed G x S) :
    let A : Finset V := insert x S
    let B : Finset V := insert x ((Finset.univ.erase x) \ S)
    A ∪ B = Finset.univ ∧
    A ∩ B = {x} ∧
    (∀ u ∈ A, ∀ v ∈ B, u ≠ x → v ≠ x → ¬ G.Adj u v) ∧
    (induceFin G A).Connected ∧
    (induceFin G B).Connected ∧
    TwoSideSplit G (restrictGraph G A) (restrictGraph G B) A B x := by
  intro A B
  have hAB_union : A ∪ B = Finset.univ := by
    ext v; simp only [A, B, mem_union, mem_insert, mem_sdiff, mem_erase, mem_univ, and_true]
    tauto
  have hAB_inter : A ∩ B = {x} := by
    ext v; simp only [A, B, mem_inter, mem_insert, mem_sdiff, mem_erase, mem_univ, and_true, mem_singleton]
    constructor
    · rintro ⟨hv | hvS, hv' | ⟨_, hvnot⟩⟩
      · exact hv
      · exact hv
      · exact hv'
      · exact (hvnot hvS).elim
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hno_cross : ∀ u ∈ A, ∀ v ∈ B, u ≠ x → v ≠ x → ¬ G.Adj u v := by
    intro u hu v hv hux hvx hadj
    have huS : u ∈ S := (mem_insert.mp hu).resolve_left hux
    have hvnot : v ∉ S := (mem_sdiff.mp ((mem_insert.mp hv).resolve_left hvx)).2
    exact hvnot (hS.2 u huS v hvx hadj)
  have hA_conn : (induceFin G A).Connected := connected_induceFin_insert_cutClosed hG hS
  have hB_conn : (induceFin G B).Connected :=
    connected_induceFin_insert_cutClosed hG (cutClosed_compl hS)
  have hsplit : TwoSideSplit G (restrictGraph G A) (restrictGraph G B) A B x := by
    refine ⟨hAB_inter, fun _ _ h => h.2, fun _ _ h => h.2, fun u v => ?_⟩
    constructor
    · intro hadj
      by_cases hu : u ∈ A
      · by_cases hv : v ∈ A
        · exact Or.inl ⟨hadj, hu, hv⟩
        · have hvB : v ∈ B := (mem_union.mp (hAB_union ▸ mem_univ v)).resolve_left hv
          have hvx : v ≠ x := fun h => hv (h ▸ mem_insert_self x S)
          by_cases hux : u = x
          · exact Or.inr ⟨hadj, hux ▸ mem_insert_self x _, hvB⟩
          · exact (hno_cross u hu v hvB hux hvx hadj).elim
      · have huB : u ∈ B := (mem_union.mp (hAB_union ▸ mem_univ u)).resolve_left hu
        have hux : u ≠ x := fun h => hu (h ▸ mem_insert_self x S)
        by_cases hv : v ∈ B
        · exact Or.inr ⟨hadj, huB, hv⟩
        · have hvA : v ∈ A := (mem_union.mp (hAB_union ▸ mem_univ v)).resolve_right hv
          have hvx : v ≠ x := fun h => hv (h ▸ mem_insert_self x _)
          exact (hno_cross v hvA u huB hvx hux hadj.symm).elim
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  exact ⟨hAB_union, hAB_inter, hno_cross, hA_conn, hB_conn, hsplit⟩

/-- Off-cut vertices keep their exact degree inside their induced side. -/
lemma card_nbr_induce_side {G : SimpleGraph V} {A B : Finset V} {x : V}
    (hunion : A ∪ B = Finset.univ) (hxA : x ∈ A)
    (hnocross : ∀ u ∈ A, ∀ v ∈ B, u ≠ x → v ≠ x → ¬ G.Adj u v)
    (u : A) (hux : u.1 ≠ x) :
    (nbr (induceFin G A) u).card = (nbr G u.1).card := by
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy; exact (mem_nbr G).mpr ((mem_nbr (induceFin G A)).mp hy)
  · intro y1 _ y2 _ hEq; exact Subtype.ext hEq
  · intro w hw
    have hadj : G.Adj u.1 w := (mem_nbr G).mp hw
    have hwA : w ∈ A := by
      by_contra hwNot
      have hwB : w ∈ B := (mem_union.mp (hunion ▸ mem_univ w)).resolve_left hwNot
      have hwx : w ≠ x := fun h => hwNot (h ▸ hxA)
      exact hnocross u.1 u.2 w hwB hux hwx hadj
    exact ⟨⟨w, hwA⟩, (mem_nbr (induceFin G A)).mpr hadj, rfl⟩

/-- If `G` is Eulerian, any no-cross induced side `A` containing `x` is also Eulerian. -/
lemma isEulerian_induce_side {G : SimpleGraph V} (hE : IsEulerian G)
    {A B : Finset V} {x : V} (hunion : A ∪ B = Finset.univ) (hxA : x ∈ A)
    (hnocross : ∀ u ∈ A, ∀ v ∈ B, u ≠ x → v ≠ x → ¬ G.Adj u v) :
    IsEulerian (induceFin G A) := by
  have hev_other : ∀ u : A, u.1 ≠ x → (nbr (induceFin G A) u).card % 2 = 0 := by
    intro u hux
    rw [card_nbr_induce_side hunion hxA hnocross u hux]
    exact hE u.1
  intro u
  by_cases hux : u.1 = x
  · have hev_odd := even_oddVertexCount (induceFin G A)
    by_contra hodd
    have hodd_u : (nbr (induceFin G A) u).card % 2 = 1 := by omega
    have hodd_eq : Finset.univ.filter (fun w : A => (nbr (induceFin G A) w).card % 2 = 1) = {u} := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hw
        by_contra hwu
        have hwx : w.1 ≠ x := fun h => hwu (Subtype.ext (h.trans hux.symm))
        have := hev_other w hwx; omega
      · rintro rfl; exact hodd_u
    have hcard1 : OddVertexCount (induceFin G A) = 1 := by
      unfold OddVertexCount; rw [hodd_eq, card_singleton]
    rw [hcard1] at hev_odd
    rcases hev_odd with ⟨k, hk⟩; omega
  · exact hev_other u hux

/-- **Eulerian Cut-or-2-Connected Dichotomy (§A3):**
    Every connected Eulerian graph `G` of order `≥ 3` is either `TwoConnected G`, or splits
    at a cut vertex `x` into two strictly smaller connected Eulerian induced sides `A, B`
    (`3 ≤ A.card < card V`, `3 ≤ B.card < card V`, `A ∪ B = univ`, `A ∩ B = {x}`). -/
theorem exists_eulerian_cut_or_twoConnected {G : SimpleGraph V}
    (hG : G.Connected) (hE : IsEulerian G) (hn : 3 ≤ Fintype.card V) :
    TwoConnected G ∨
      ∃ (x : V) (A B : Finset V),
        A ∪ B = Finset.univ ∧ A ∩ B = {x} ∧
        3 ≤ A.card ∧ A.card < Fintype.card V ∧
        3 ≤ B.card ∧ B.card < Fintype.card V ∧
        (∀ u ∈ A, ∀ v ∈ B, u ≠ x → v ≠ x → ¬ G.Adj u v) ∧
        (induceFin G A).Connected ∧ IsEulerian (induceFin G A) ∧
        (induceFin G B).Connected ∧ IsEulerian (induceFin G B) ∧
        TwoSideSplit G (restrictGraph G A) (restrictGraph G B) A B x := by
  by_cases h2c : TwoConnected G
  · exact Or.inl h2c
  · right
    have hnot_all : ¬ ∀ x : V, (G.induce {u : V | u ≠ x}).Connected := fun hall =>
      h2c ⟨hn, hG, hall⟩
    push Not at hnot_all
    obtain ⟨x, hx_disc⟩ := hnot_all
    have hex_pair : ∃ u v : {w : V | w ≠ x}, ¬ (G.induce {w : V | w ≠ x}).Reachable u v := by
      by_contra hall
      push Not at hall
      have hne_sub : Nonempty {w : V | w ≠ x} := by
        have hpos : 0 < (Finset.univ.erase x).card := by
          rw [card_erase_of_mem (mem_univ x), card_univ]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨⟨w, (mem_erase.mp hw).1⟩⟩
      exact hx_disc ⟨hall⟩
    obtain ⟨u, v, huv⟩ := hex_pair
    let S := cutComp G x u.1
    have hS : CutClosed G x S := cutClosed_cutComp G x u.1
    have huS : u.1 ∈ S := mem_cutComp_self u.2
    have hv_notS : v.1 ∉ S := fun hvS => by
      obtain ⟨_, _, hr⟩ := (mem_filter.mp hvS).2
      exact huv hr
    obtain ⟨hunion, hinter, hnocross, hAconn, hBconn, hsplit⟩ := cut_side_split hG hS
    let A := insert x S
    let B := insert x ((Finset.univ.erase x) \ S)
    have hxA : x ∈ A := mem_insert_self x S
    have hxB : x ∈ B := mem_insert_self x _
    have hAE : IsEulerian (induceFin G A) :=
      isEulerian_induce_side hE hunion hxA hnocross
    have hBE : IsEulerian (induceFin G B) :=
      isEulerian_induce_side hE (by rw [Finset.union_comm]; exact hunion) hxB
        (fun a ha b hb hax hbx hadj => hnocross b hb a ha hbx hax hadj.symm)
    have hA_ge2 : 2 ≤ A.card := by
      have : ({x, u.1} : Finset V) ⊆ A := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl; exact hxA; exact mem_insert_of_mem huS
      calc 2 = ({x, u.1} : Finset V).card := (card_pair u.2.symm).symm
        _ ≤ A.card := card_le_card this
    have hB_ge2 : 2 ≤ B.card := by
      have hvB : v.1 ∈ B := mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨v.2, mem_univ _⟩, hv_notS⟩)
      have : ({x, v.1} : Finset V) ⊆ B := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl; exact hxB; exact hvB
      calc 2 = ({x, v.1} : Finset V).card := (card_pair v.2.symm).symm
        _ ≤ B.card := card_le_card this
    have hA3 : 3 ≤ A.card := by
      have hcardA : Fintype.card A = A.card := Fintype.card_coe A
      have hAconn' : (induceFin G A).Connected := hAconn
      have hx2 : 2 ≤ (nbr (induceFin G A) ⟨x, hxA⟩).card :=
        eulerian_deg_ge_two_of_connected hAconn' hAE (by omega) ⟨x, hxA⟩
      have hne_self : (⟨x, hxA⟩ : A) ∉ nbr (induceFin G A) ⟨x, hxA⟩ := by simp [mem_nbr]
      have h3 : 3 ≤ Fintype.card A := by
        calc 3 ≤ (nbr (induceFin G A) ⟨x, hxA⟩).card + 1 := by omega
          _ = (insert ⟨x, hxA⟩ (nbr (induceFin G A) ⟨x, hxA⟩)).card :=
                (card_insert_of_notMem hne_self).symm
          _ ≤ Fintype.card A := card_le_univ _
      omega
    have hB3 : 3 ≤ B.card := by
      have hcardB : Fintype.card B = B.card := Fintype.card_coe B
      have hBconn' : (induceFin G B).Connected := hBconn
      have hx2 : 2 ≤ (nbr (induceFin G B) ⟨x, hxB⟩).card :=
        eulerian_deg_ge_two_of_connected hBconn' hBE (by omega) ⟨x, hxB⟩
      have hne_self : (⟨x, hxB⟩ : B) ∉ nbr (induceFin G B) ⟨x, hxB⟩ := by simp [mem_nbr]
      have h3 : 3 ≤ Fintype.card B := by
        calc 3 ≤ (nbr (induceFin G B) ⟨x, hxB⟩).card + 1 := by omega
          _ = (insert ⟨x, hxB⟩ (nbr (induceFin G B) ⟨x, hxB⟩)).card :=
                (card_insert_of_notMem hne_self).symm
          _ ≤ Fintype.card B := card_le_univ _
      omega
    have hsum : A.card + B.card = Fintype.card V + 1 := by
      have h := Finset.card_union_add_card_inter A B
      rw [hunion, hinter, card_univ, card_singleton] at h; omega
    exact ⟨x, A, B, hunion, hinter, hA3, by omega, hB3, by omega, hnocross, hAconn, hAE, hBconn, hBE, hsplit⟩

/-- Eligible cut predicate from `C5_1AB` §A2: both sides connected of order at least 3 (`≤ n - 2`). -/
def EligibleCut (G : SimpleGraph V) (x : V) (A B : Finset V) : Prop :=
  A ∪ B = Finset.univ ∧ A ∩ B = {x} ∧
  3 ≤ A.card ∧ 3 ≤ B.card ∧
  (∀ u ∈ A, ∀ v ∈ B, u ≠ x → v ≠ x → ¬ G.Adj u v) ∧
  (induceFin G A).Connected ∧
  (induceFin G B).Connected

/-- **§A2 Eligible-Cut or 2-Connected Pendant-Core Dichotomy (`exists_eligible_cut_or_pendant_core`):**
    For every connected graph `G` of order `n ≥ 5`, EITHER there is an eligible cut
    splitting `G` into two connected sides of orders `3 ≤ a, b ≤ n - 2`, OR deleting all
    degree-1 leaves `L` leaves a 2-connected core `induceFin G U` (`U = univ \ L`, `ceilHalf n ≤ U.card`)
    with every leaf having a distinct support in `U`. -/
theorem exists_eligible_cut_or_pendant_core {G : SimpleGraph V}
    (hG : G.Connected) (hn : 5 ≤ Fintype.card V) :
    (∃ (x : V) (A B : Finset V), EligibleCut G x A B) ∨
      let L : Finset V := Finset.univ.filter fun v => (nbr G v).card = 1
      let U : Finset V := Finset.univ \ L
      ceilHalf (Fintype.card V) ≤ U.card ∧
      TwoConnected (induceFin G U) ∧
      (∀ w ∈ L, ∃! u ∈ U, G.Adj w u) ∧
      (∀ w1 ∈ L, ∀ w2 ∈ L, ∀ u : V, G.Adj w1 u → G.Adj w2 u → w1 = w2) := by
  by_cases hcut : ∃ (x : V) (A B : Finset V), EligibleCut G x A B
  · exact Or.inl hcut
  · right
    intro L U
    have hno_mid : ∀ (x : V) (S : Finset V), CutClosed G x S →
        ¬ (2 ≤ S.card ∧ S.card ≤ Fintype.card V - 3) := by
      intro x S hS ⟨hge2, hle⟩
      obtain ⟨hunion, hinter, hnocross, hAconn, hBconn, _⟩ := cut_side_split hG hS
      let A := insert x S
      let B := insert x ((Finset.univ.erase x) \ S)
      have hA_card : A.card = S.card + 1 := card_insert_of_notMem hS.1
      have hsum : A.card + B.card = Fintype.card V + 1 := by
        have h := Finset.card_union_add_card_inter A B
        rw [hunion, hinter, card_univ, card_singleton] at h; omega
      exact hcut ⟨x, A, B, hunion, hinter, by omega, by omega, hnocross, hAconn, hBconn⟩
    have hleaf_nbr : ∀ w ∈ L, ∃! u : V, G.Adj w u := by
      intro w hw
      have h1 : (nbr G w).card = 1 := (mem_filter.mp hw).2
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      refine ⟨u, (mem_nbr G).mp (hu ▸ mem_singleton_self u), fun v hv => ?_⟩
      exact mem_singleton.mp (hu ▸ (mem_nbr G).mpr hv)
    have hleaf_sup_U : ∀ w ∈ L, ∀ u : V, G.Adj w u → u ∈ U := by
      intro w hwL u hwu
      refine mem_sdiff.mpr ⟨mem_univ u, fun huL => ?_⟩
      have h1w : nbr G w = {u} := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (mem_filter.mp hwL).2
        have huz : u = z := mem_singleton.mp (hz ▸ (mem_nbr G).mpr hwu)
        exact huz ▸ hz
      have h1u : nbr G u = {w} := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (mem_filter.mp huL).2
        have hwz : w = z := mem_singleton.mp (hz ▸ (mem_nbr G).mpr hwu.symm)
        exact hwz ▸ hz
      have hex_out : ∃ z : V, z ≠ w ∧ z ≠ u := by
        by_contra hall; push Not at hall
        have hle : Fintype.card V ≤ 2 := by
          calc Fintype.card V ≤ ({w, u} : Finset V).card :=
                Finset.card_le_card fun z _ => by
                  by_cases hzw : z = w
                  · simp [hzw]
                  · simp [hall z hzw]
            _ ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨z, hzw, hzu⟩ := hex_out
      obtain ⟨p⟩ := hG w z
      have hstay : ∀ {a b : V} (q : G.Walk a b), (a = w ∨ a = u) → (b = w ∨ b = u) := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a c _ hac _ ih =>
          rintro (rfl | rfl)
          · exact ih (Or.inr (mem_singleton.mp (h1w ▸ (mem_nbr G).mpr hac)))
          · exact ih (Or.inl (mem_singleton.mp (h1u ▸ (mem_nbr G).mpr hac)))
      rcases hstay p (Or.inl rfl) with h | h
      · exact hzw h
      · exact hzu h
    have hleaf_inj : ∀ w1 ∈ L, ∀ w2 ∈ L, ∀ u : V, G.Adj w1 u → G.Adj w2 u → w1 = w2 := by
      intro w1 hw1 w2 hw2 x h1 h2
      by_contra hne
      have hS : CutClosed G x {w1, w2} := by
        refine ⟨by simp [h1.ne.symm, h2.ne.symm], fun a ha b hb hab => ?_⟩
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · obtain ⟨_, _, hu_uniq⟩ := hleaf_nbr a hw1
          exact (hb ((hu_uniq b hab).trans (hu_uniq x h1).symm)).elim
        · obtain ⟨_, _, hu_uniq⟩ := hleaf_nbr a hw2
          exact (hb ((hu_uniq b hab).trans (hu_uniq x h2).symm)).elim
      exact hno_mid x {w1, w2} hS ⟨by rw [card_pair hne], by rw [card_pair hne]; omega⟩
    let sup : V → V := fun w => if h : w ∈ L then Classical.choose (hleaf_nbr w h) else w
    have hsup_adj : ∀ w (hw : w ∈ L), G.Adj w (sup w) := fun w hw => by
      dsimp only [sup]; rw [dif_pos hw]
      exact (Classical.choose_spec (hleaf_nbr w hw)).1
    have hL_le_U : L.card ≤ U.card := by
      refine Finset.card_le_card_of_injOn sup ?_ ?_
      · intro w hw; exact hleaf_sup_U w hw (sup w) (hsup_adj w hw)
      · intro w1 hw1 w2 hw2 hEq
        exact hleaf_inj w1 hw1 w2 hw2 (sup w1) (hsup_adj w1 hw1) (hEq ▸ hsup_adj w2 hw2)
    have hLU_sum : U.card + L.card = Fintype.card V :=
      Finset.card_sdiff_add_card_eq_card (subset_univ L)
    have hU_ceil : ceilHalf (Fintype.card V) ≤ U.card := by unfold ceilHalf; omega
    have hU_ge3 : 3 ≤ U.card := by unfold ceilHalf at hU_ceil; omega
    have hpath_in_U : ∀ {a b : V} (p : G.Walk a b), p.IsPath → b ∈ U → ∀ z ∈ p.support, z = a ∨ z ∈ U := by
      intro a b p
      induction p with
      | nil => intro _ _ z hz; left; exact List.mem_singleton.mp hz
      | @cons a c b hac rest ih =>
        intro hp hb z hz
        have hnd : (a :: rest.support).Nodup := by
          have := hp.support_nodup
          simpa [Walk.support_cons] using this
        obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnd
        have hrest_path : rest.IsPath := Walk.IsPath.mk' hrest_nd
        rcases List.mem_cons.mp hz with hza | hz_rest
        · exact Or.inl hza
        · rcases ih hrest_path hb z hz_rest with rfl | hzU
          · right
            cases rest with
            | nil => exact hb
            | @cons _ d _ hcd rest' =>
              have had : a ≠ d := by
                intro h; subst h; exact ha_not (List.mem_cons_of_mem z (Walk.start_mem_support rest'))
              have hpair : ({a, d} : Finset V) ⊆ nbr G z := by
                intro w hw; simp only [mem_insert, mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact (mem_nbr G).mpr hac.symm
                · exact (mem_nbr G).mpr hcd
              have hdeg2 : 2 ≤ (nbr G z).card := by
                calc 2 = ({a, d} : Finset V).card := (card_pair had).symm
                  _ ≤ (nbr G z).card := card_le_card hpair
              refine mem_sdiff.mpr ⟨mem_univ z, fun hcL => ?_⟩
              have := (mem_filter.mp hcL).2; omega
          · exact Or.inr hzU
    have lift_walk_induceFin : ∀ {a b : V} (p : G.Walk a b)
        (hall : ∀ z ∈ p.support, z ∈ U),
        (induceFin G U).Reachable
          ⟨a, hall a (Walk.start_mem_support p)⟩
          ⟨b, hall b (Walk.end_mem_support p)⟩ := by
      intro a b p
      induction p with
      | nil => intro _; exact Reachable.refl _
      | @cons a c b hac rest ih =>
        intro hall
        have hcU : c ∈ U := hall c (List.mem_cons_of_mem a (Walk.start_mem_support rest))
        have h1 : (induceFin G U).Adj ⟨a, hall a List.mem_cons_self⟩ ⟨c, hcU⟩ := hac
        exact h1.reachable.trans (ih (fun z hz => hall z (List.mem_cons_of_mem a hz)))
    have proj_walk : ∀ {S : Set V} {a b : {w : V // w ∈ S}} (q : (G.induce S).Walk a b),
        ∃ p : G.Walk a.1 b.1, p.support = q.support.map Subtype.val := by
      intro S a b q
      induction q with
      | nil => exact ⟨Walk.nil, rfl⟩
      | @cons x y z hxy rest ih =>
        obtain ⟨p, hp⟩ := ih
        have hxy' : G.Adj x.1 y.1 := hxy
        exact ⟨Walk.cons hxy' p, by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hp]⟩
    have hU_conn : (induceFin G U).Connected := by
      obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      have : Nonempty U := ⟨⟨u0, hu0⟩⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := hG a.1 b.1
      let p := w.toPath
      have hall : ∀ z ∈ p.1.support, z ∈ U := by
        intro z hz
        rcases hpath_in_U p.1 p.2 b.2 z hz with rfl | hzU
        · exact a.2
        · exact hzU
      exact lift_walk_induceFin p.1 hall
    have hU_2conn : TwoConnected (induceFin G U) := by
      refine ⟨by rw [Fintype.card_coe]; exact hU_ge3, hU_conn, fun v => ?_⟩
      have : Nonempty {u : U | u ≠ v} := by
        have hpos : 0 < (U.erase v.1).card := by rw [card_erase_of_mem v.2]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨⟨⟨w, mem_of_mem_erase hw⟩, fun h => (mem_erase.mp hw).1 (congrArg Subtype.val h)⟩⟩
      refine ⟨fun a b => ?_⟩
      have hav : a.1.1 ≠ v.1 := fun h => a.2 (Subtype.ext h)
      have hbv : b.1.1 ≠ v.1 := fun h => b.2 (Subtype.ext h)
      have hdeg_ge2 : ∀ u ∈ U, 2 ≤ (nbr G u).card := by
        intro u hu
        have hpos := card_nbr_pos_of_connected hG (by omega) u
        have hnot1 : (nbr G u).card ≠ 1 := fun h1 => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ u, h1⟩)
        omega
      have hreach_Gv : (G.induce {w : V | w ≠ v.1}).Reachable ⟨a.1.1, hav⟩ ⟨b.1.1, hbv⟩ := by
        by_contra hnr
        let S := cutComp G v.1 a.1.1
        have hS : CutClosed G v.1 S := cutClosed_cutComp G v.1 a.1.1
        have haS : a.1.1 ∈ S := mem_cutComp_self hav
        have hbnot : b.1.1 ∉ S := fun hbS => by
          obtain ⟨_, _, hr⟩ := (mem_filter.mp hbS).2
          exact hnr hr
        have hS_sub : S ⊆ Finset.univ.erase v.1 := fun z hz =>
          mem_erase.mpr ⟨fun hzv => hS.1 (hzv ▸ hz), mem_univ z⟩
        have hS_lt : S.card ≤ Fintype.card V - 2 := by
          have hsub' : S ⊆ (Finset.univ.erase v.1).erase b.1.1 := fun z hz =>
            mem_erase.mpr ⟨fun hzb => hbnot (hzb ▸ hz), hS_sub hz⟩
          have hc := card_le_card hsub'
          rw [card_erase_of_mem (mem_erase.mpr ⟨hbv, mem_univ _⟩), card_erase_of_mem (mem_univ v.1), card_univ] at hc
          exact hc
        have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a.1.1, haS⟩
        have hcases : S.card = 1 ∨ S.card = Fintype.card V - 2 := by
          by_contra hne
          exact hno_mid v.1 S hS ⟨by omega, by omega⟩
        rcases hcases with h1 | hmax
        · have hSeq : S = {a.1.1} := by
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
            have : a.1.1 = z := mem_singleton.mp (hz ▸ haS)
            exact this ▸ hz
          have hnbr_sub : nbr G a.1.1 ⊆ {v.1} := by
            intro w hw
            by_contra hwv
            have hwS : w ∈ S := hS.2 a.1.1 haS w (by simpa using hwv) ((mem_nbr G).mp hw)
            rw [hSeq, mem_singleton] at hwS
            exact ((mem_nbr G).mp hw).ne.symm hwS
          have hle1 : (nbr G a.1.1).card ≤ 1 := (card_le_card hnbr_sub).trans (by simp)
          have := hdeg_ge2 a.1.1 a.1.2; omega
        · let S' := (Finset.univ.erase v.1) \ S
          have hS' : CutClosed G v.1 S' := cutClosed_compl hS
          have hbS' : b.1.1 ∈ S' := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbv, mem_univ _⟩, hbnot⟩
          have hS'card : S'.card = 1 := by
            have hadd : S'.card + S.card = (Finset.univ.erase v.1).card :=
              Finset.card_sdiff_add_card_eq_card hS_sub
            have her : (Finset.univ.erase v.1).card = Fintype.card V - 1 := by
              rw [card_erase_of_mem (mem_univ v.1), card_univ]
            omega
          have hS'eq : S' = {b.1.1} := by
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hS'card
            have : b.1.1 = z := mem_singleton.mp (hz ▸ hbS')
            exact this ▸ hz
          have hnbr_sub : nbr G b.1.1 ⊆ {v.1} := by
            intro w hw
            by_contra hwv
            have hwS' : w ∈ S' := hS'.2 b.1.1 hbS' w (by simpa using hwv) ((mem_nbr G).mp hw)
            rw [hS'eq, mem_singleton] at hwS'
            exact ((mem_nbr G).mp hw).ne.symm hwS'
          have hle1 : (nbr G b.1.1).card ≤ 1 := (card_le_card hnbr_sub).trans (by simp)
          have := hdeg_ge2 b.1.1 b.1.2; omega
      obtain ⟨w⟩ := hreach_Gv
      let p0 := w.toPath
      obtain ⟨p, hp_supp⟩ := proj_walk p0.1
      have hp_path : p.IsPath := Walk.IsPath.mk' (by
        rw [hp_supp]; exact p0.2.support_nodup.map Subtype.val_injective)
      have hp_avoid : ∀ z ∈ p.support, z ≠ v.1 := by
        intro z hz
        rw [hp_supp] at hz
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
        exact u.2
      have hp_in_U : ∀ z ∈ p.support, z ∈ U := by
        intro z hz
        rcases hpath_in_U p hp_path b.1.2 z hz with rfl | hzU
        · exact a.1.2
        · exact hzU
      have hlift : ∀ {x y : V} (q : G.Walk x y)
          (hU : ∀ z ∈ q.support, z ∈ U) (hv : ∀ z ∈ q.support, z ≠ v.1),
          ((induceFin G U).induce {u : U | u ≠ v}).Reachable
            ⟨⟨x, hU x (Walk.start_mem_support q)⟩, fun h => hv x (Walk.start_mem_support q) (congrArg Subtype.val h)⟩
            ⟨⟨y, hU y (Walk.end_mem_support q)⟩, fun h => hv y (Walk.end_mem_support q) (congrArg Subtype.val h)⟩ := by
        intro x y q
        induction q with
        | nil => intro _ _; exact Reachable.refl _
        | @cons x c y hxc rest ih =>
          intro hU hv
          have hcU : c ∈ U := hU c (List.mem_cons_of_mem x (Walk.start_mem_support rest))
          have hcv : c ≠ v.1 := hv c (List.mem_cons_of_mem x (Walk.start_mem_support rest))
          have hadj_ind : ((induceFin G U).induce {u : U | u ≠ v}).Adj
              ⟨⟨x, hU x List.mem_cons_self⟩, fun h => hv x List.mem_cons_self (congrArg Subtype.val h)⟩
              ⟨⟨c, hcU⟩, fun h => hcv (congrArg Subtype.val h)⟩ := hxc
          exact hadj_ind.reachable.trans (ih (fun z hz => hU z (List.mem_cons_of_mem x hz))
            (fun z hz => hv z (List.mem_cons_of_mem x hz)))
      exact hlift p hp_in_U hp_avoid
    refine ⟨hU_ceil, hU_2conn, fun w hwL => ?_, hleaf_inj⟩
    obtain ⟨u, hwu, huniq⟩ := hleaf_nbr w hwL
    exact ⟨u, ⟨hleaf_sup_U w hwL u hwu, hwu⟩, fun y ⟨_, hwy⟩ => huniq y hwy⟩

end SectionA2

/-! ## Section 4: `C5_1AB` §A3 Pure Eulerian Block-Cut Reduction & Sharp Block Bounds -/

section SectionA3

/-- A vertex subset `S` whose induced subgraph `induceFin G S` is 2-connected. -/
def IsTwoConnSet {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  TwoConnected (induceFin G S)

/-- Intrinsic maximal 2-connected vertex subsets (the nonseparable blocks of an Eulerian graph). -/
def EulerianBlocks {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  (Finset.univ : Finset V).powerset.filter fun S =>
    IsTwoConnSet G S ∧ ∀ T : Finset V, S ⊆ T → IsTwoConnSet G T → T = S

/-- Number of even-order blocks in `EulerianBlocks G`. -/
def evenBlockCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ((EulerianBlocks G).filter fun S => S.card % 2 = 0).card

/-- Map a subset `T : Finset A` up to `Finset V`. -/
def liftSideSet {V : Type*} (A : Finset V) (T : Finset A) : Finset V :=
  T.map ⟨Subtype.val, Subtype.val_injective⟩

lemma card_liftSideSet {V : Type*} (A : Finset V) (T : Finset A) :
    (liftSideSet A T).card = T.card := Finset.card_map _

lemma liftSideSet_subset {V : Type*} (A : Finset V) (T : Finset A) :
    liftSideSet A T ⊆ A := by
  intro v hv
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
  exact u.2

lemma liftSideSet_injective {V : Type*} (A : Finset V) :
    Function.Injective (liftSideSet A) := by
  intro T1 T2 hEq
  ext u
  have hmem := iff_of_eq (congrArg (u.1 ∈ ·) hEq)
  simpa [liftSideSet] using hmem

/-- Canonical equivalence between vertices of `induceFin (induceFin G A) T` and `induceFin G (liftSideSet A T)`. -/
def liftSideEquiv {V : Type*} (A : Finset V) (T : Finset A) :
    T ≃ liftSideSet A T where
  toFun u := ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
  invFun v :=
    have hvA : v.1 ∈ A := liftSideSet_subset A T v.2
    ⟨⟨v.1, hvA⟩, by
      obtain ⟨w, hwT, hwEq⟩ := Finset.mem_map.mp v.2
      have : (⟨v.1, hvA⟩ : A) = w := Subtype.ext hwEq.symm
      exact this ▸ hwT⟩
  left_inv u := Subtype.ext (Subtype.ext rfl)
  right_inv v := Subtype.ext rfl

/-- Canonical equivalence between `↥(Finset.univ : Finset V)` and `V`. -/
def univSubtypeEquiv (V : Type*) [Fintype V] : (Finset.univ : Finset V) ≃ V where
  toFun u := u.1
  invFun v := ⟨v, mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma eulerianBlocks_of_twoConnected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h2c : TwoConnected G) : EulerianBlocks G = {Finset.univ} := by
  have huniv : IsTwoConnSet G Finset.univ :=
    transport_twoConnected (univSubtypeEquiv V).symm (fun _ _ => Iff.rfl) h2c
  ext S
  simp only [EulerianBlocks, mem_filter, mem_powerset, subset_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨_, hmax⟩
    exact (hmax Finset.univ (subset_univ S) huniv).symm
  · rintro rfl
    exact ⟨huniv, fun T hT _ => Finset.Subset.antisymm (subset_univ T) hT⟩

/-- Every 2-connected vertex subset `S` lies strictly inside one side of any cut split `A ∩ B = {x}`. -/
lemma twoConnSet_subset_side {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A B : Finset V} {x : V}
    (hunion : A ∪ B = Finset.univ) (hinter : A ∩ B = {x})
    (hnocross : ∀ u ∈ A, ∀ v ∈ B, u ≠ x → v ≠ x → ¬ G.Adj u v)
    {S : Finset V} (hS : IsTwoConnSet G S) :
    (S ⊆ A ∧ ¬ S ⊆ B) ∨ (S ⊆ B ∧ ¬ S ⊆ A) := by
  have hS3 : 3 ≤ S.card := by
    have := hS.1; rwa [Fintype.card_coe] at this
  have hnot_both : ¬ (S ⊆ A ∧ S ⊆ B) := by
    rintro ⟨hSA, hSB⟩
    have hsub : S ⊆ ({x} : Finset V) := hinter ▸ Finset.subset_inter hSA hSB
    have hle := card_le_card hsub
    rw [card_singleton] at hle; omega
  have hstayA : ∀ {u v : V} (p : G.Walk u v), (∀ z ∈ p.support, z ≠ x) → u ∈ A → v ∈ A := by
    intro u v p
    induction p with
    | nil => intro _ hu; exact hu
    | @cons u w v huw rest ih =>
      intro hno huA
      have hux : u ≠ x := hno u List.mem_cons_self
      have hwx : w ≠ x := hno w (List.mem_cons_of_mem u (Walk.start_mem_support rest))
      have hwA : w ∈ A := by
        by_contra hwNot
        have hwB : w ∈ B := (mem_union.mp (hunion ▸ mem_univ w)).resolve_left hwNot
        exact hnocross u huA w hwB hux hwx huw
      exact ih (fun z hz => hno z (List.mem_cons_of_mem u hz)) hwA
  have hproj_fin : ∀ {u v : S} (q : (induceFin G S).Walk u v),
      ∃ p : G.Walk u.1 v.1, p.support = q.support.map Subtype.val := by
    intro u v q
    induction q with
    | nil => exact ⟨Walk.nil, rfl⟩
    | @cons x' y' z' hxy rest ih =>
      obtain ⟨p, hp⟩ := ih
      have hxy' : G.Adj x'.1 y'.1 := hxy
      exact ⟨Walk.cons hxy' p, by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hp]⟩
  by_cases hSA : S ⊆ A
  · exact Or.inl ⟨hSA, fun hSB => hnot_both ⟨hSA, hSB⟩⟩
  · by_cases hSB : S ⊆ B
    · exact Or.inr ⟨hSB, fun hSA' => hnot_both ⟨hSA', hSB⟩⟩
    · exfalso
      obtain ⟨a, haS, haNotB⟩ := Finset.not_subset.mp hSB
      obtain ⟨b, hbS, hbNotA⟩ := Finset.not_subset.mp hSA
      have haA : a ∈ A := (mem_union.mp (hunion ▸ mem_univ a)).resolve_right haNotB
      have hax : a ≠ x := fun h => haNotB (h ▸ (mem_inter.mp (hinter ▸ mem_singleton_self x)).2)
      have hbx : b ≠ x := fun h => hbNotA (h ▸ (mem_inter.mp (hinter ▸ mem_singleton_self x)).1)
      by_cases hxS : x ∈ S
      · have hconn_del := hS.2.2 ⟨x, hxS⟩
        obtain ⟨w⟩ := hconn_del ⟨⟨a, haS⟩, fun h => hax (congrArg Subtype.val h)⟩
          ⟨⟨b, hbS⟩, fun h => hbx (congrArg Subtype.val h)⟩
        have hproj1 : ∀ {u v : {w : S | w ≠ ⟨x, hxS⟩}}
            (q : ((induceFin G S).induce {w : S | w ≠ ⟨x, hxS⟩}).Walk u v),
            ∃ p : (induceFin G S).Walk u.1 v.1, p.support = q.support.map Subtype.val := by
          intro u v q
          induction q with
          | nil => exact ⟨Walk.nil, rfl⟩
          | @cons x' y' z' hxy rest ih =>
            obtain ⟨p, hp⟩ := ih
            have hxy' : (induceFin G S).Adj x'.1 y'.1 := hxy
            exact ⟨Walk.cons hxy' p, by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hp]⟩
        obtain ⟨wS, hwS_supp⟩ := hproj1 w
        obtain ⟨wG, hwG_supp⟩ := hproj_fin wS
        have hno : ∀ z ∈ wG.support, z ≠ x := by
          intro z hz
          rw [hwG_supp, hwS_supp] at hz
          obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hz
          obtain ⟨u2, _, rfl⟩ := List.mem_map.mp hu1
          exact fun h => u2.2 (Subtype.ext h)
        exact hbNotA (hstayA wG hno haA)
      · obtain ⟨w⟩ := hS.2.1 ⟨a, haS⟩ ⟨b, hbS⟩
        obtain ⟨wG, hwG_supp⟩ := hproj_fin w
        have hno : ∀ z ∈ wG.support, z ≠ x := by
          intro z hz
          rw [hwG_supp] at hz
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
          exact fun h => hxS (h ▸ u.2)
        exact hbNotA (hstayA wG hno haA)

private lemma mem_eulerianBlocks {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} :
    S ∈ EulerianBlocks G ↔ IsTwoConnSet G S ∧ ∀ T : Finset V, S ⊆ T → IsTwoConnSet G T → T = S := by
  simp [EulerianBlocks]

/-- Under a cut split `A ∩ B = {x}`, `EulerianBlocks G` partitions disjointly into the lifted blocks
    of `induceFin G A` and `induceFin G B`. -/
lemma eulerianBlocks_split {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A B : Finset V} {x : V}
    (hunion : A ∪ B = Finset.univ) (hinter : A ∩ B = {x})
    (hnocross : ∀ u ∈ A, ∀ v ∈ B, u ≠ x → v ≠ x → ¬ G.Adj u v) :
    let LA := (EulerianBlocks (induceFin G A)).image (liftSideSet A)
    let LB := (EulerianBlocks (induceFin G B)).image (liftSideSet B)
    Disjoint LA LB ∧ EulerianBlocks G = LA ∪ LB := by
  intro LA LB
  have h2c_iff : ∀ (C : Finset V) (T : Finset C),
      IsTwoConnSet (induceFin G C) T ↔ IsTwoConnSet G (liftSideSet C T) := fun C T =>
    ⟨transport_twoConnected (liftSideEquiv C T) (fun _ _ => Iff.rfl),
     transport_twoConnected (liftSideEquiv C T).symm (fun _ _ => Iff.rfl)⟩
  have hpull : ∀ (C : Finset V) (S : Finset V), S ⊆ C → ∃ T : Finset C, liftSideSet C T = S := by
    intro C S hSC
    refine ⟨Finset.univ.filter fun u : C => u.1 ∈ S, ?_⟩
    ext v; simp only [liftSideSet, Finset.mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, huS, huv⟩ => huv ▸ huS, fun hvS => ⟨⟨v, hSC hvS⟩, hvS, rfl⟩⟩
  have hdisj : Disjoint LA LB := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    obtain ⟨TA, hTA, rfl⟩ := mem_image.mp hSA
    obtain ⟨TB, _, hEq⟩ := mem_image.mp hSB
    have h2c : IsTwoConnSet G (liftSideSet A TA) := (h2c_iff A TA).mp (mem_eulerianBlocks.mp hTA).1
    have hsubA : liftSideSet A TA ⊆ A := liftSideSet_subset A TA
    have hsubB : liftSideSet A TA ⊆ B := hEq ▸ liftSideSet_subset B TB
    rcases twoConnSet_subset_side hunion hinter hnocross h2c with ⟨_, hnB⟩ | ⟨_, hnA⟩
    · exact hnB hsubB
    · exact hnA hsubA
  refine ⟨hdisj, ?_⟩
  ext S
  simp only [mem_union, LA, LB, mem_image, mem_eulerianBlocks]
  constructor
  · rintro ⟨hS2c, hSmax⟩
    rcases twoConnSet_subset_side hunion hinter hnocross hS2c with ⟨hSA, _⟩ | ⟨hSB, _⟩
    · left
      obtain ⟨T, rfl⟩ := hpull A S hSA
      refine ⟨T, ⟨(h2c_iff A T).mpr hS2c, fun T' hTT' hT'2c => ?_⟩, rfl⟩
      have hsub : liftSideSet A T ⊆ liftSideSet A T' := Finset.map_subset_map.mpr hTT'
      exact liftSideSet_injective A (hSmax _ hsub ((h2c_iff A T').mp hT'2c))
    · right
      obtain ⟨T, rfl⟩ := hpull B S hSB
      refine ⟨T, ⟨(h2c_iff B T).mpr hS2c, fun T' hTT' hT'2c => ?_⟩, rfl⟩
      have hsub : liftSideSet B T ⊆ liftSideSet B T' := Finset.map_subset_map.mpr hTT'
      exact liftSideSet_injective B (hSmax _ hsub ((h2c_iff B T').mp hT'2c))
  · rintro (⟨T, ⟨hT2c, hTmax⟩, rfl⟩ | ⟨T, ⟨hT2c, hTmax⟩, rfl⟩)
    · have hS2c : IsTwoConnSet G (liftSideSet A T) := (h2c_iff A T).mp hT2c
      refine ⟨hS2c, fun U hSU hU2c => ?_⟩
      have hUA : U ⊆ A := by
        rcases twoConnSet_subset_side hunion hinter hnocross hU2c with ⟨h, _⟩ | ⟨hUB, _⟩
        · exact h
        · exfalso
          rcases twoConnSet_subset_side hunion hinter hnocross hS2c with ⟨_, hnB⟩ | ⟨_, hnA⟩
          · exact hnB (hSU.trans hUB)
          · exact hnA (liftSideSet_subset A T)
      obtain ⟨T', rfl⟩ := hpull A U hUA
      have hTT' : T ⊆ T' := fun u hu => by
        have hm : u.1 ∈ liftSideSet A T' := hSU (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
        obtain ⟨w, hwT', hwEq⟩ := Finset.mem_map.mp hm
        exact (Subtype.ext hwEq.symm : u = w) ▸ hwT'
      rw [hTmax T' hTT' ((h2c_iff A T').mpr hU2c)]
    · have hS2c : IsTwoConnSet G (liftSideSet B T) := (h2c_iff B T).mp hT2c
      refine ⟨hS2c, fun U hSU hU2c => ?_⟩
      have hUB : U ⊆ B := by
        rcases twoConnSet_subset_side hunion hinter hnocross hU2c with ⟨hUA, _⟩ | ⟨h, _⟩
        · exfalso
          rcases twoConnSet_subset_side hunion hinter hnocross hS2c with ⟨_, hnB⟩ | ⟨_, hnA⟩
          · exact hnB (liftSideSet_subset B T)
          · exact hnA (hSU.trans hUA)
        · exact h
      obtain ⟨T', rfl⟩ := hpull B U hUB
      have hTT' : T ⊆ T' := fun u hu => by
        have hm : u.1 ∈ liftSideSet B T' := hSU (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
        obtain ⟨w, hwT', hwEq⟩ := Finset.mem_map.mp hm
        exact (Subtype.ext hwEq.symm : u = w) ▸ hwT'
      rw [hTmax T' hTT' ((h2c_iff B T').mpr hU2c)]

/-- Exact additivity of block count, even-block count, and block sums under a cut split. -/
lemma eulerianBlocks_split_metrics {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A B : Finset V} {x : V}
    (hunion : A ∪ B = Finset.univ) (hinter : A ∩ B = {x})
    (hnocross : ∀ u ∈ A, ∀ v ∈ B, u ≠ x → v ≠ x → ¬ G.Adj u v)
    (f : Finset V → ℕ) :
    (EulerianBlocks G).card =
      (EulerianBlocks (induceFin G A)).card + (EulerianBlocks (induceFin G B)).card ∧
    evenBlockCount G =
      evenBlockCount (induceFin G A) + evenBlockCount (induceFin G B) ∧
    ∑ S ∈ EulerianBlocks G, f S =
      (∑ T ∈ EulerianBlocks (induceFin G A), f (liftSideSet A T)) +
      (∑ T ∈ EulerianBlocks (induceFin G B), f (liftSideSet B T)) := by
  obtain ⟨hdisj, hEq⟩ := eulerianBlocks_split hunion hinter hnocross
  have hsum : ∑ S ∈ EulerianBlocks G, f S =
      (∑ T ∈ EulerianBlocks (induceFin G A), f (liftSideSet A T)) +
      (∑ T ∈ EulerianBlocks (induceFin G B), f (liftSideSet B T)) := by
    rw [hEq, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => liftSideSet_injective A h),
      Finset.sum_image (fun _ _ _ _ h => liftSideSet_injective B h)]
  have hcard : (EulerianBlocks G).card =
      (EulerianBlocks (induceFin G A)).card + (EulerianBlocks (induceFin G B)).card := by
    rw [hEq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (liftSideSet_injective A),
      Finset.card_image_of_injective _ (liftSideSet_injective B)]
  have heven : evenBlockCount G =
      evenBlockCount (induceFin G A) + evenBlockCount (induceFin G B) := by
    simp only [evenBlockCount]
    rw [hEq, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
    have hflt : ∀ (C : Finset V),
        (((EulerianBlocks (induceFin G C)).image (liftSideSet C)).filter fun S => S.card % 2 = 0).card =
        ((EulerianBlocks (induceFin G C)).filter fun T => T.card % 2 = 0).card := by
      intro C
      have heq_f : (((EulerianBlocks (induceFin G C)).image (liftSideSet C)).filter fun S => S.card % 2 = 0) =
          ((EulerianBlocks (induceFin G C)).filter fun T => T.card % 2 = 0).image (liftSideSet C) := by
        ext S
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨⟨T, hT, rfl⟩, hpar⟩
          exact ⟨T, ⟨hT, by rwa [card_liftSideSet] at hpar⟩, rfl⟩
        · rintro ⟨T, ⟨hT, hpar⟩, rfl⟩
          exact ⟨⟨T, hT, rfl⟩, by rwa [card_liftSideSet]⟩
      rw [heq_f, Finset.card_image_of_injective _ (liftSideSet_injective C)]
    rw [hflt A, hflt B]
  exact ⟨hcard, heven, hsum⟩

/-- **Eulerian Block Structure Identity (§A3):**
    For every connected Eulerian graph `G` of order `≥ 3`:
    1. `1 ≤ (EulerianBlocks G).card`
    2. `∑ S ∈ EulerianBlocks G, S.card = Fintype.card V + (EulerianBlocks G).card - 1`
    3. Every block `S ∈ EulerianBlocks G` is itself Eulerian (`IsEulerian (induceFin G S)`)
    4. `TwoConnected G ↔ (EulerianBlocks G).card = 1`. -/
theorem eulerianBlocks_spec.{u} {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hE : IsEulerian G) (hn : 3 ≤ Fintype.card V) :
    1 ≤ (EulerianBlocks G).card ∧
    ∑ S ∈ EulerianBlocks G, S.card = Fintype.card V + (EulerianBlocks G).card - 1 ∧
    (∀ S ∈ EulerianBlocks G, IsEulerian (induceFin G S)) ∧
    (TwoConnected G ↔ (EulerianBlocks G).card = 1) := by
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.Connected → IsEulerian H → 3 ≤ n →
      1 ≤ (EulerianBlocks H).card ∧
      ∑ S ∈ EulerianBlocks H, S.card = n + (EulerianBlocks H).card - 1 ∧
      (∀ S ∈ EulerianBlocks H, IsEulerian (induceFin H S)) ∧
      (TwoConnected H ↔ (EulerianBlocks H).card = 1) from
    h (Fintype.card V) V G rfl hG hE hn
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H hcard hHconn hHE hn3
    rcases exists_eulerian_cut_or_twoConnected hHconn hHE (hcard ▸ hn3) with h2c | hcut
    · have hblk := eulerianBlocks_of_twoConnected h2c
      refine ⟨by rw [hblk]; simp, by rw [hblk]; simp [hcard], fun S hS => ?_, by rw [hblk]; simp [h2c]⟩
      rw [hblk, mem_singleton] at hS; subst hS
      exact transport_isEulerian (univSubtypeEquiv W).symm (fun _ _ => Iff.rfl) hHE
    · obtain ⟨x, A, B, hunion, hinter, hA3, hAlt, hB3, hBlt, hnocross, hAconn, hAE, hBconn, hBE, _⟩ := hcut
      have hcardA : Fintype.card A = A.card := Fintype.card_coe A
      have hcardB : Fintype.card B = B.card := Fintype.card_coe B
      obtain ⟨htA, hsumA, hEA_blk, _⟩ := ih A.card (hcard ▸ hAlt) A (induceFin H A) hcardA hAconn hAE hA3
      obtain ⟨htB, hsumB, hEB_blk, _⟩ := ih B.card (hcard ▸ hBlt) B (induceFin H B) hcardB hBconn hBE hB3
      obtain ⟨ht_add, _, hsum_add⟩ := eulerianBlocks_split_metrics hunion hinter hnocross Finset.card
      have hsum_AB : A.card + B.card = n + 1 := by
        have h := Finset.card_union_add_card_inter A B
        rw [hunion, hinter, card_univ, hcard, card_singleton] at h; omega
      have hsumA' : ∑ T ∈ EulerianBlocks (induceFin H A), (liftSideSet A T).card =
          ∑ T ∈ EulerianBlocks (induceFin H A), T.card :=
        Finset.sum_congr rfl fun T _ => card_liftSideSet A T
      have hsumB' : ∑ T ∈ EulerianBlocks (induceFin H B), (liftSideSet B T).card =
          ∑ T ∈ EulerianBlocks (induceFin H B), T.card :=
        Finset.sum_congr rfl fun T _ => card_liftSideSet B T
      have hblk_E : ∀ S ∈ EulerianBlocks H, IsEulerian (induceFin H S) := by
        obtain ⟨_, hEq⟩ := eulerianBlocks_split hunion hinter hnocross
        intro S hS
        rw [hEq, mem_union] at hS
        rcases hS with hSA | hSB
        · obtain ⟨T, hT, rfl⟩ := mem_image.mp hSA
          exact transport_isEulerian (liftSideEquiv A T) (fun _ _ => Iff.rfl) (hEA_blk T hT)
        · obtain ⟨T, hT, rfl⟩ := mem_image.mp hSB
          exact transport_isEulerian (liftSideEquiv B T) (fun _ _ => Iff.rfl) (hEB_blk T hT)
      have hnot2c : ¬ TwoConnected H := fun h2c => by
        have hblk := eulerianBlocks_of_twoConnected h2c
        rw [hblk, card_singleton] at ht_add; omega
      refine ⟨by omega, by rw [hsum_add, hsumA', hsumB']; omega, hblk_E, ?_⟩
      constructor
      · intro h; exact (hnot2c h).elim
      · intro h1; omega

/-- Helper: splice two rooted capped Eulerian side decompositions across a cut `x` (`r ∈ B`),
    always saving at least 1 path and honoring `r`. -/
private lemma splice_eulerian_sides_rooted {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x r : V} {A B : Finset V}
    (hinter : A ∩ B = {x}) (hxA : x ∈ A) (hxB : x ∈ B) (hrB : r ∈ B)
    (hsplit : TwoSideSplit G (restrictGraph G A) (restrictGraph G B) A B x)
    (hBconn : (induceFin G B).Connected) (hB3 : 3 ≤ B.card)
    {P_A : List (List A)} {P_B : List (List B)}
    (hPA : CappedDecomp (induceFin G A) P_A) (hPAx : ends P_A ⟨x, hxA⟩ = 2)
    (hPB : CappedDecomp (induceFin G B) P_B) (hPBr : ends P_B ⟨r, hrB⟩ = 2)
    (hBE : IsEulerian (induceFin G B)) :
    ∃ R : List (List V),
      CappedDecomp G R ∧ ends R r = 2 ∧ R.length + 1 ≤ P_A.length + P_B.length := by
  have hPA_pd : PathDecomposition (induceFin G A) P_A := (cappedDecomp_iff.mp hPA).1
  have hPA_cap : Capped P_A := (cappedDecomp_iff.mp hPA).2
  have hPB_pd : PathDecomposition (induceFin G B) P_B := (cappedDecomp_iff.mp hPB).1
  have hPB_cap : Capped P_B := (cappedDecomp_iff.mp hPB).2
  set Q_A := P_A.map (List.map Subtype.val)
  set Q_B := P_B.map (List.map Subtype.val)
  have hLA : PathDecomposition (restrictGraph G A) Q_A ∧ Q_A.length = P_A.length ∧
      (∀ v : A, ends Q_A v.1 = ends P_A v) ∧ (∀ v : V, v ∉ A → ends Q_A v = 0) :=
    lift_induce_pathDecomposition A hPA_pd
  obtain ⟨hQA_pd, hQA_len, hQA_in, hQA_out⟩ := hLA
  have hLB : PathDecomposition (restrictGraph G B) Q_B ∧ Q_B.length = P_B.length ∧
      (∀ v : B, ends Q_B v.1 = ends P_B v) ∧ (∀ v : V, v ∉ B → ends Q_B v = 0) :=
    lift_induce_pathDecomposition B hPB_pd
  obtain ⟨hQB_pd, hQB_len, hQB_in, hQB_out⟩ := hLB
  have hQAx : ends Q_A x = 2 := (hQA_in ⟨x, hxA⟩).trans hPAx
  have hQBr : ends Q_B r = 2 := (hQB_in ⟨r, hrB⟩).trans hPBr
  have hcap_other : ∀ v : V, v ≠ x → ends Q_A v + ends Q_B v ≤ 2 := by
    intro v hvx
    by_cases hvA : v ∈ A
    · have hvNotB : v ∉ B := fun hvB => hvx (mem_singleton.mp (hinter ▸ mem_inter.mpr ⟨hvA, hvB⟩))
      have h1 : ends Q_A v = ends P_A ⟨v, hvA⟩ := hQA_in ⟨v, hvA⟩
      have h2 := hQB_out v hvNotB
      have h3 := hPA_cap ⟨v, hvA⟩
      omega
    · have h1 := hQA_out v hvA
      by_cases hvB : v ∈ B
      · have h2 : ends Q_B v = ends P_B ⟨v, hvB⟩ := hQB_in ⟨v, hvB⟩
        have h3 := hPB_cap ⟨v, hvB⟩
        omega
      · have h2 := hQB_out v hvB
        omega
  by_cases hrx : r = x
  · subst hrx
    obtain ⟨R, hR_pd, hR_len, hR_ends⟩ := two_side_join hsplit hQA_pd hQB_pd (by omega : 1 ≤ ends Q_A r) (by omega)
    refine ⟨R, cappedDecomp_iff.mpr ⟨hR_pd, fun v => ?_⟩, ?_, by omega⟩
    · have hv := hR_ends v
      by_cases hvr : v = r
      · subst hvr; simp at hv; omega
      · simp [hvr] at hv; have := hcap_other v hvr; omega
    · have hv := hR_ends r; simp at hv; omega
  · have hrNotA : r ∉ A := fun hrA => hrx (mem_singleton.mp (hinter ▸ mem_inter.mpr ⟨hrA, hrB⟩))
    have hQAr : ends Q_A r = 0 := hQA_out r hrNotA
    have hQBx_par : ends Q_B x = 0 ∨ ends Q_B x = 2 := by
      have h := (hPB.2 ⟨x, hxB⟩).2 (hBE ⟨x, hxB⟩)
      have h2 := hQB_in ⟨x, hxB⟩
      change ends Q_B x = ends P_B ⟨x, hxB⟩ at h2
      rwa [← h2] at h
    rcases hQBx_par with h0 | h2
    · have hdegB : 0 < (nbr (restrictGraph G B) x).card := by
        rw [card_nbr_restrictGraph G B ⟨x, hxB⟩]
        exact card_nbr_pos_of_connected hBconn (by rw [Fintype.card_coe]; omega) ⟨x, hxB⟩
      have hinsB : 0 < inside Q_B x := inside_pos_of_ends_zero hQB_pd hdegB h0
      obtain ⟨R, hR_pd, hR_len, hR_ends⟩ :=
        a1_splitA_join2 (twoSideSplit_symm hsplit) hQB_pd hQA_pd hinsB (by omega : 2 ≤ ends Q_A x)
      refine ⟨R, cappedDecomp_iff.mpr ⟨hR_pd, fun v => ?_⟩, ?_, by omega⟩
      · have hv := hR_ends v
        by_cases hvx : v = x
        · subst hvx; simp at hv; omega
        · simp [hvx] at hv; have := hcap_other v hvx; omega
      · have hv := hR_ends r; simp [hrx] at hv; omega
    · obtain ⟨R, hR_pd, hR_len, hR_ends⟩ := two_side_join hsplit hQA_pd hQB_pd (by omega : 2 ≤ ends Q_A x) (by omega)
      refine ⟨R, cappedDecomp_iff.mpr ⟨hR_pd, fun v => ?_⟩, ?_, by omega⟩
      · have hv := hR_ends v
        by_cases hvx : v = x
        · subst hvx; simp at hv; omega
        · simp [hvx] at hv; have := hcap_other v hvx; omega
      · have hv := hR_ends r; simp [hrx] at hv; omega

/-- **Theorem A3.1 (General Per-Block Rooted Budget Reduction):**
    Let `G` be a connected Eulerian graph of order `≥ 3`, and let `p : Finset V → ℕ` be any
    per-block budget such that every block `S ∈ EulerianBlocks G` admits a capped decomposition
    of size `≤ p S` honoring any prescribed vertex `r : S`. Then for EVERY `r : V`, `G` admits
    a capped decomposition honoring `r` of size at most `(∑ S ∈ EulerianBlocks G, p S) - (t - 1)`. -/
theorem eulerian_block_budget_rooted.{u} {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hE : IsEulerian G) (hn : 3 ≤ Fintype.card V)
    (p : Finset V → ℕ)
    (hblk : ∀ S ∈ EulerianBlocks G, ∀ r : S,
      ∃ P : List (List S),
        CappedDecomp (induceFin G S) P ∧ ends P r = 2 ∧ P.length ≤ p S)
    (r : V) :
    ∃ P : List (List V),
      CappedDecomp G P ∧ ends P r = 2 ∧
      P.length + ((EulerianBlocks G).card - 1) ≤ ∑ S ∈ EulerianBlocks G, p S := by
  suffices h : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.Connected → IsEulerian H → 3 ≤ n →
      ∀ (q : Finset W → ℕ),
      (∀ S ∈ EulerianBlocks H, ∀ r : S,
        ∃ P, CappedDecomp (induceFin H S) P ∧ ends P r = 2 ∧ P.length ≤ q S) →
      ∀ r : W,
        ∃ P : List (List W),
          CappedDecomp H P ∧ ends P r = 2 ∧
          P.length + ((EulerianBlocks H).card - 1) ≤ ∑ S ∈ EulerianBlocks H, q S from
    h (Fintype.card V) V G rfl hG hE hn p hblk r
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H hcard hHconn hHE hn3 q hq r
    rcases exists_eulerian_cut_or_twoConnected hHconn hHE (hcard ▸ hn3) with h2c | hcut
    · have hblk_eq := eulerianBlocks_of_twoConnected h2c
      have huniv_mem : (Finset.univ : Finset W) ∈ EulerianBlocks H := by rw [hblk_eq]; simp
      obtain ⟨P0, hP0_cap, hP0_r, hP0_len⟩ := hq Finset.univ huniv_mem ⟨r, mem_univ r⟩
      obtain ⟨hP0_pd, hP0_le2⟩ := cappedDecomp_iff.mp hP0_cap
      obtain ⟨hQ_pd, hQ_len, hQ_ends⟩ :=
        transport_pathDecomposition (univSubtypeEquiv W) (fun _ _ => Iff.rfl) hP0_pd
      refine ⟨P0.map (List.map (univSubtypeEquiv W)), cappedDecomp_iff.mpr ⟨hQ_pd, fun v => ?_⟩, ?_, ?_⟩
      · have hv := hQ_ends ⟨v, mem_univ v⟩
        change ends (P0.map (List.map (univSubtypeEquiv W))) v = ends P0 ⟨v, mem_univ v⟩ at hv
        rw [hv]; exact hP0_le2 ⟨v, mem_univ v⟩
      · have hr := hQ_ends ⟨r, mem_univ r⟩
        change ends (P0.map (List.map (univSubtypeEquiv W))) r = ends P0 ⟨r, mem_univ r⟩ at hr
        exact hr.trans hP0_r
      · rw [hblk_eq, card_singleton, Finset.sum_singleton]; omega
    · obtain ⟨x, A, B, hunion, hinter, hA3, hAlt, hB3, hBlt, hnocross, hAconn, hAE, hBconn, hBE, hsplit⟩ := hcut
      have hcardA : Fintype.card A = A.card := Fintype.card_coe A
      have hcardB : Fintype.card B = B.card := Fintype.card_coe B
      obtain ⟨htA, _, _, _⟩ := eulerianBlocks_spec hAconn hAE (by omega)
      obtain ⟨htB, _, _, _⟩ := eulerianBlocks_spec hBconn hBE (by omega)
      obtain ⟨ht_add, _, hsum_add⟩ := eulerianBlocks_split_metrics hunion hinter hnocross q
      obtain ⟨_, hblk_eq⟩ := eulerianBlocks_split hunion hinter hnocross
      have hqA : ∀ T ∈ EulerianBlocks (induceFin H A), ∀ u : T,
          ∃ P, CappedDecomp (induceFin (induceFin H A) T) P ∧
            ends P u = 2 ∧ P.length ≤ q (liftSideSet A T) := by
        intro T hT u
        have hS_mem : liftSideSet A T ∈ EulerianBlocks H := by
          rw [hblk_eq]; exact mem_union_left _ (mem_image.mpr ⟨T, hT, rfl⟩)
        obtain ⟨P0, hP0_cap, hP0_r, hP0_len⟩ := hq (liftSideSet A T) hS_mem (liftSideEquiv A T u)
        obtain ⟨hP0_pd, hP0_le2⟩ := cappedDecomp_iff.mp hP0_cap
        obtain ⟨hQ_pd, hQ_len, hQ_ends⟩ :=
          transport_pathDecomposition (G₂ := induceFin (induceFin H A) T)
            (liftSideEquiv A T).symm (fun _ _ => Iff.rfl) hP0_pd
        refine ⟨_, cappedDecomp_iff.mpr ⟨hQ_pd, fun v => ?_⟩, ?_, by omega⟩
        · have := hQ_ends (liftSideEquiv A T v)
          simp only [Equiv.symm_apply_apply] at this
          rw [this]; exact hP0_le2 _
        · have := hQ_ends (liftSideEquiv A T u)
          simp only [Equiv.symm_apply_apply] at this
          exact this.trans hP0_r
      have hqB : ∀ T ∈ EulerianBlocks (induceFin H B), ∀ u : T,
          ∃ P, CappedDecomp (induceFin (induceFin H B) T) P ∧
            ends P u = 2 ∧ P.length ≤ q (liftSideSet B T) := by
        intro T hT u
        have hS_mem : liftSideSet B T ∈ EulerianBlocks H := by
          rw [hblk_eq]; exact mem_union_right _ (mem_image.mpr ⟨T, hT, rfl⟩)
        obtain ⟨P0, hP0_cap, hP0_r, hP0_len⟩ := hq (liftSideSet B T) hS_mem (liftSideEquiv B T u)
        obtain ⟨hP0_pd, hP0_le2⟩ := cappedDecomp_iff.mp hP0_cap
        obtain ⟨hQ_pd, hQ_len, hQ_ends⟩ :=
          transport_pathDecomposition (G₂ := induceFin (induceFin H B) T)
            (liftSideEquiv B T).symm (fun _ _ => Iff.rfl) hP0_pd
        refine ⟨_, cappedDecomp_iff.mpr ⟨hQ_pd, fun v => ?_⟩, ?_, by omega⟩
        · have := hQ_ends (liftSideEquiv B T v)
          simp only [Equiv.symm_apply_apply] at this
          rw [this]; exact hP0_le2 _
        · have := hQ_ends (liftSideEquiv B T u)
          simp only [Equiv.symm_apply_apply] at this
          exact this.trans hP0_r
      have hxA : x ∈ A := (mem_inter.mp (hinter ▸ mem_singleton_self x)).1
      have hxB : x ∈ B := (mem_inter.mp (hinter ▸ mem_singleton_self x)).2
      by_cases hrB : r ∈ B
      · obtain ⟨PA, hPA, hPAx, hPAlen⟩ :=
          ih A.card (hcard ▸ hAlt) A (induceFin H A) hcardA hAconn hAE hA3 (fun T => q (liftSideSet A T)) hqA ⟨x, hxA⟩
        obtain ⟨PB, hPB, hPBr, hPBlen⟩ :=
          ih B.card (hcard ▸ hBlt) B (induceFin H B) hcardB hBconn hBE hB3 (fun T => q (liftSideSet B T)) hqB ⟨r, hrB⟩
        obtain ⟨R, hR, hRr, hRlen⟩ :=
          splice_eulerian_sides_rooted hinter hxA hxB hrB hsplit hBconn hB3 hPA hPAx hPB hPBr hBE
        exact ⟨R, hR, hRr, by omega⟩
      · have hrA : r ∈ A := (mem_union.mp (hunion ▸ mem_univ r)).resolve_right hrB
        obtain ⟨PB, hPB, hPBx, hPBlen⟩ :=
          ih B.card (hcard ▸ hBlt) B (induceFin H B) hcardB hBconn hBE hB3 (fun T => q (liftSideSet B T)) hqB ⟨x, hxB⟩
        obtain ⟨PA, hPA, hPAr, hPAlen⟩ :=
          ih A.card (hcard ▸ hAlt) A (induceFin H A) hcardA hAconn hAE hA3 (fun T => q (liftSideSet A T)) hqA ⟨r, hrA⟩
        obtain ⟨R, hR, hRr, hRlen⟩ :=
          splice_eulerian_sides_rooted (by rw [Finset.inter_comm]; exact hinter) hxB hxA hrA
            (twoSideSplit_symm hsplit) hAconn hA3 hPB hPBx hPA hPAr hAE
        exact ⟨R, hR, hRr, by omega⟩

/-- **Theorem A3.2 (Unrooted Extra Saving for `t ≥ 2` Blocks):**
    Under the same local per-block hypothesis, whenever `G` has at least 2 blocks (`¬ TwoConnected G`),
    prescribing `x` on BOTH sides of a cut and joining `(2, 2) -> 0` saves 2 at the top cut,
    giving `P.length + (EulerianBlocks G).card ≤ ∑ S ∈ EulerianBlocks G, p S`. -/
theorem eulerian_block_budget_unrooted.{u} {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hE : IsEulerian G) (hn : 3 ≤ Fintype.card V)
    (ht2 : 2 ≤ (EulerianBlocks G).card)
    (p : Finset V → ℕ)
    (hblk : ∀ S ∈ EulerianBlocks G, ∀ r : S,
      ∃ P : List (List S),
        CappedDecomp (induceFin G S) P ∧ ends P r = 2 ∧ P.length ≤ p S) :
    ∃ P : List (List V),
      CappedDecomp G P ∧
      P.length + (EulerianBlocks G).card ≤ ∑ S ∈ EulerianBlocks G, p S := by
  have hnot2c : ¬ TwoConnected G := fun h2c => by
    have := eulerianBlocks_of_twoConnected h2c
    rw [this, card_singleton] at ht2; omega
  rcases exists_eulerian_cut_or_twoConnected hG hE hn with h2c | hcut
  · exact (hnot2c h2c).elim
  · obtain ⟨x, A, B, hunion, hinter, hA3, _, hB3, _, hnocross, hAconn, hAE, hBconn, hBE, hsplit⟩ := hcut
    have hcardA : Fintype.card A = A.card := Fintype.card_coe A
    have hcardB : Fintype.card B = B.card := Fintype.card_coe B
    obtain ⟨htA, _, _, _⟩ := eulerianBlocks_spec hAconn hAE (by omega)
    obtain ⟨htB, _, _, _⟩ := eulerianBlocks_spec hBconn hBE (by omega)
    obtain ⟨ht_add, _, hsum_add⟩ := eulerianBlocks_split_metrics hunion hinter hnocross p
    obtain ⟨_, hblk_eq⟩ := eulerianBlocks_split hunion hinter hnocross
    have hpA : ∀ T ∈ EulerianBlocks (induceFin G A), ∀ u : T,
        ∃ P, CappedDecomp (induceFin (induceFin G A) T) P ∧
          ends P u = 2 ∧ P.length ≤ p (liftSideSet A T) := by
      intro T hT u
      have hS_mem : liftSideSet A T ∈ EulerianBlocks G := by
        rw [hblk_eq]; exact mem_union_left _ (mem_image.mpr ⟨T, hT, rfl⟩)
      obtain ⟨P0, hP0_cap, hP0_r, hP0_len⟩ := hblk (liftSideSet A T) hS_mem (liftSideEquiv A T u)
      obtain ⟨hP0_pd, hP0_le2⟩ := cappedDecomp_iff.mp hP0_cap
      obtain ⟨hQ_pd, hQ_len, hQ_ends⟩ :=
        transport_pathDecomposition (G₂ := induceFin (induceFin G A) T)
          (liftSideEquiv A T).symm (fun _ _ => Iff.rfl) hP0_pd
      refine ⟨_, cappedDecomp_iff.mpr ⟨hQ_pd, fun v => ?_⟩, ?_, by omega⟩
      · have := hQ_ends (liftSideEquiv A T v)
        simp only [Equiv.symm_apply_apply] at this
        rw [this]; exact hP0_le2 _
      · have := hQ_ends (liftSideEquiv A T u)
        simp only [Equiv.symm_apply_apply] at this
        exact this.trans hP0_r
    have hpB : ∀ T ∈ EulerianBlocks (induceFin G B), ∀ u : T,
        ∃ P, CappedDecomp (induceFin (induceFin G B) T) P ∧
          ends P u = 2 ∧ P.length ≤ p (liftSideSet B T) := by
      intro T hT u
      have hS_mem : liftSideSet B T ∈ EulerianBlocks G := by
        rw [hblk_eq]; exact mem_union_right _ (mem_image.mpr ⟨T, hT, rfl⟩)
      obtain ⟨P0, hP0_cap, hP0_r, hP0_len⟩ := hblk (liftSideSet B T) hS_mem (liftSideEquiv B T u)
      obtain ⟨hP0_pd, hP0_le2⟩ := cappedDecomp_iff.mp hP0_cap
      obtain ⟨hQ_pd, hQ_len, hQ_ends⟩ :=
        transport_pathDecomposition (G₂ := induceFin (induceFin G B) T)
          (liftSideEquiv B T).symm (fun _ _ => Iff.rfl) hP0_pd
      refine ⟨_, cappedDecomp_iff.mpr ⟨hQ_pd, fun v => ?_⟩, ?_, by omega⟩
      · have := hQ_ends (liftSideEquiv B T v)
        simp only [Equiv.symm_apply_apply] at this
        rw [this]; exact hP0_le2 _
      · have := hQ_ends (liftSideEquiv B T u)
        simp only [Equiv.symm_apply_apply] at this
        exact this.trans hP0_r
    have hxA : x ∈ A := (mem_inter.mp (hinter ▸ mem_singleton_self x)).1
    have hxB : x ∈ B := (mem_inter.mp (hinter ▸ mem_singleton_self x)).2
    obtain ⟨PA, hPA, hPAx, hPAlen⟩ :=
      eulerian_block_budget_rooted hAconn hAE (by omega) (fun T => p (liftSideSet A T)) hpA ⟨x, hxA⟩
    obtain ⟨PB, hPB, hPBx, hPBlen⟩ :=
      eulerian_block_budget_rooted hBconn hBE (by omega) (fun T => p (liftSideSet B T)) hpB ⟨x, hxB⟩
    obtain ⟨hPA_pd, hPA_le2⟩ := cappedDecomp_iff.mp hPA
    obtain ⟨hPB_pd, hPB_le2⟩ := cappedDecomp_iff.mp hPB
    set QA := PA.map (List.map Subtype.val)
    set QB := PB.map (List.map Subtype.val)
    have hLA : PathDecomposition (restrictGraph G A) QA ∧ QA.length = PA.length ∧
        (∀ v : A, ends QA v.1 = ends PA v) ∧ (∀ v : V, v ∉ A → ends QA v = 0) :=
      lift_induce_pathDecomposition A hPA_pd
    obtain ⟨hQA_pd, hQA_len, hQA_in, hQA_out⟩ := hLA
    have hLB : PathDecomposition (restrictGraph G B) QB ∧ QB.length = PB.length ∧
        (∀ v : B, ends QB v.1 = ends PB v) ∧ (∀ v : V, v ∉ B → ends QB v = 0) :=
      lift_induce_pathDecomposition B hPB_pd
    obtain ⟨hQB_pd, hQB_len, hQB_in, hQB_out⟩ := hLB
    have hQAx : ends QA x = 2 := (hQA_in ⟨x, hxA⟩).trans hPAx
    have hQBx : ends QB x = 2 := (hQB_in ⟨x, hxB⟩).trans hPBx
    obtain ⟨R, hR_pd, hR_len, hR_ends⟩ := two_side_join hsplit hQA_pd hQB_pd (by omega : 2 ≤ ends QA x) (by omega)
    refine ⟨R, cappedDecomp_iff.mpr ⟨hR_pd, fun v => ?_⟩, by omega⟩
    have hv := hR_ends v
    by_cases hvx : v = x
    · subst hvx; simp at hv; omega
    · simp [hvx] at hv
      by_cases hvA : v ∈ A
      · have hvNotB : v ∉ B := fun hvB => hvx (mem_singleton.mp (hinter ▸ mem_inter.mpr ⟨hvA, hvB⟩))
        have h1 : ends QA v = ends PA ⟨v, hvA⟩ := hQA_in ⟨v, hvA⟩
        have h2 := hQB_out v hvNotB
        have h3 := hPA_le2 ⟨v, hvA⟩
        omega
      · have h1 := hQA_out v hvA
        by_cases hvB : v ∈ B
        · have h2 : ends QB v = ends PB ⟨v, hvB⟩ := hQB_in ⟨v, hvB⟩
          have h3 := hPB_le2 ⟨v, hvB⟩
          omega
        · have h2 := hQB_out v hvB
          omega

/-- Helper identity: `2 * ∑ S ∈ EulerianBlocks G, ceilHalf S.card = n + 2*t - 1 - e`. -/
lemma sum_ceilHalf_eulerianBlocks {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hE : IsEulerian G) (hn : 3 ≤ Fintype.card V) :
    2 * (∑ S ∈ EulerianBlocks G, ceilHalf S.card) + evenBlockCount G =
      Fintype.card V + 2 * (EulerianBlocks G).card - 1 := by
  obtain ⟨ht1, hsum, _, _⟩ := eulerianBlocks_spec hG hE hn
  have h2ceil : ∀ S : Finset V, 2 * ceilHalf S.card = S.card + (if S.card % 2 = 0 then 0 else 1) := by
    intro S; unfold ceilHalf; split_ifs <;> omega
  have hsum2 : 2 * (∑ S ∈ EulerianBlocks G, ceilHalf S.card) =
      (∑ S ∈ EulerianBlocks G, S.card) +
        ∑ S ∈ EulerianBlocks G, (if S.card % 2 = 0 then 0 else 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => h2ceil S
  have hodd_blks : ∑ S ∈ EulerianBlocks G, (if S.card % 2 = 0 then 0 else 1) + evenBlockCount G =
      (EulerianBlocks G).card := by
    have hsplit_sum :=
      (Finset.sum_filter_add_sum_filter_not (EulerianBlocks G) (fun S => S.card % 2 = 0) (fun _ => (1 : ℕ)))
    have h1 : ∑ _S ∈ (EulerianBlocks G).filter (fun S => S.card % 2 = 0), (1 : ℕ) = evenBlockCount G := by
      simp [evenBlockCount]
    have h2 : ∑ _S ∈ (EulerianBlocks G).filter (fun S => ¬ S.card % 2 = 0), (1 : ℕ) =
        ∑ S ∈ EulerianBlocks G, (if S.card % 2 = 0 then 0 else 1) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ => by split_ifs <;> rfl
    have htot : ∑ _S ∈ EulerianBlocks G, (1 : ℕ) = (EulerianBlocks G).card := by simp
    omega
  omega

/-- **Theorem A3.3a (Sharper Rooted Block Bound `(n + 1 - e) / 2`):**
    Assuming `C5_1b` locally on every block `S ∈ EulerianBlocks G`, for EVERY `r : V`, `G` admits
    a capped decomposition honoring `r` with `2 * P.length + evenBlockCount G ≤ Fintype.card V + 1`
    (equivalently `P.length ≤ (Fintype.card V + 1 - evenBlockCount G) / 2`). -/
theorem eulerian_sharper_rooted.{u} {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hE : IsEulerian G) (hn : 3 ≤ Fintype.card V)
    (hblk : ∀ S ∈ EulerianBlocks G, C5_1b (induceFin G S))
    (r : V) :
    ∃ P : List (List V),
      CappedDecomp G P ∧ ends P r = 2 ∧
      2 * P.length + evenBlockCount G ≤ Fintype.card V + 1 ∧
      P.length ≤ (Fintype.card V + 1 - evenBlockCount G) / 2 := by
  have hblk_p : ∀ S ∈ EulerianBlocks G, ∀ u : S,
      ∃ P, CappedDecomp (induceFin G S) P ∧ ends P u = 2 ∧ P.length ≤ ceilHalf S.card := by
    intro S hS u
    have hS2c : TwoConnected (induceFin G S) := (mem_filter.mp hS).2.1
    have hcardS : Fintype.card S = S.card := Fintype.card_coe S
    have hpos : 0 < (nbr (induceFin G S) u).card :=
      card_nbr_pos_of_connected hS2c.2.1 (by have := hS2c.1; omega) u
    obtain ⟨P, hP, hPu, hPlen⟩ := hblk S hS u hpos
    exact ⟨P, hP, hPu, hcardS ▸ hPlen⟩
  obtain ⟨P, hP, hPr, hPlen⟩ := eulerian_block_budget_rooted hG hE hn (fun S => ceilHalf S.card) hblk_p r
  have hsum := sum_ceilHalf_eulerianBlocks hG hE hn
  obtain ⟨ht1, _, _, _⟩ := eulerianBlocks_spec hG hE hn
  exact ⟨P, hP, hPr, by omega, by omega⟩

/-- **Theorem A3.3b (Sharper Unrooted Block Bound `(n - 1 - e) / 2` for `t ≥ 2`):**
    Assuming `C5_1b` locally on every block `S ∈ EulerianBlocks G`, whenever `2 ≤ (EulerianBlocks G).card`,
    `G` admits an unrooted capped decomposition with
    `2 * P.length + evenBlockCount G + 1 ≤ Fintype.card V`
    (equivalently `P.length ≤ (Fintype.card V - 1 - evenBlockCount G) / 2`). -/
theorem eulerian_sharper_unrooted.{u} {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hE : IsEulerian G) (hn : 3 ≤ Fintype.card V)
    (ht2 : 2 ≤ (EulerianBlocks G).card)
    (hblk : ∀ S ∈ EulerianBlocks G, C5_1b (induceFin G S)) :
    ∃ P : List (List V),
      CappedDecomp G P ∧
      2 * P.length + evenBlockCount G + 1 ≤ Fintype.card V ∧
      P.length ≤ (Fintype.card V - 1 - evenBlockCount G) / 2 := by
  have hblk_p : ∀ S ∈ EulerianBlocks G, ∀ u : S,
      ∃ P, CappedDecomp (induceFin G S) P ∧ ends P u = 2 ∧ P.length ≤ ceilHalf S.card := by
    intro S hS u
    have hS2c : TwoConnected (induceFin G S) := (mem_filter.mp hS).2.1
    have hcardS : Fintype.card S = S.card := Fintype.card_coe S
    have hpos : 0 < (nbr (induceFin G S) u).card :=
      card_nbr_pos_of_connected hS2c.2.1 (by have := hS2c.1; omega) u
    obtain ⟨P, hP, hPu, hPlen⟩ := hblk S hS u hpos
    exact ⟨P, hP, hPu, hcardS ▸ hPlen⟩
  obtain ⟨P, hP, hPlen⟩ := eulerian_block_budget_unrooted hG hE hn ht2 (fun S => ceilHalf S.card) hblk_p
  have hsum := sum_ceilHalf_eulerianBlocks hG hE hn
  exact ⟨P, hP, by omega, by omega⟩

/-- **Theorem A3.4 (Pure Eulerian `C5-1b` Reduction):**
    If every 2-connected Eulerian graph satisfies `C5_1b`, then every connected Eulerian graph
    satisfies `C5_1b` (and `C5_1a`). -/
theorem eulerian_c5_1b_of_twoConnected.{u}
    (hcore : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W), TwoConnected H → IsEulerian H → C5_1b H)
    {V : Type u} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (hE : IsEulerian G) :
    C5_1b G ∧ C5_1a G := by
  by_cases he : 0 < edgeCount G
  · have hn3 : 3 ≤ Fintype.card V := eulerian_card_ge_three_of_edge hG hE he
    obtain ⟨_, _, hblk_E, _⟩ := eulerianBlocks_spec hG hE hn3
    have hblk_c5 : ∀ S ∈ EulerianBlocks G, C5_1b (induceFin G S) := fun S hS =>
      hcore S (induceFin G S) (mem_filter.mp hS).2.1 (hblk_E S hS)
    have hc51b : C5_1b G := by
      intro r _
      obtain ⟨P, hP, hPr, hbound, _⟩ := eulerian_sharper_rooted hG hE hn3 hblk_c5 r
      exact ⟨P, hP, hPr, by unfold ceilHalf; omega⟩
    obtain ⟨v0⟩ := hG.nonempty
    have hv0 : 0 < (nbr G v0).card := card_nbr_pos_of_connected hG (by omega) v0
    obtain ⟨P0, hP0, _, hP0len⟩ := hc51b v0 hv0
    exact ⟨hc51b, ⟨P0, hP0, hP0len⟩⟩
  · have he0 : edgeCount G = 0 := by omega
    have hno := (edgeCount_eq_zero_iff G).mp he0
    have hpd0 : PathDecomposition G [] := pathDecomposition_empty_of_edgeCount_zero he0
    have hcap0 : CappedDecomp G [] := cappedDecomp_iff.mpr ⟨hpd0, fun _ => by simp [ends]⟩
    refine ⟨fun r hr => ?_, ⟨[], hcap0, by simp⟩⟩
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hr
    exact (hno r y ((mem_nbr G).mp hy)).elim

/-- **Theorem A3.5 (Verbatim Erdos #583 Reduction for All Connected Eulerian Graphs):**
    If every 2-connected Eulerian graph satisfies `C5_1b`, then every connected Eulerian graph
    (of any order `n ≥ 1`) satisfies the verbatim `Erdos583.erdos_583` path-decomposition bound
    with positive-length simple paths. -/
theorem erdos_583_eulerian_of_twoConnected.{u}
    (hcore : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W), TwoConnected H → IsEulerian H → C5_1b H)
    {V : Type u} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (hE : IsEulerian G) :
    ∃ D : Finset G.Subgraph,
      PositivePartition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨_, ⟨P, hP, hPlen⟩⟩ := eulerian_c5_1b_of_twoConnected hcore G hG hE
  exact toErdos583 (cappedDecomp_iff.mp hP).1 hPlen

end SectionA3

end
end Gallai
