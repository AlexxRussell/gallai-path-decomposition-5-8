import GallaiSeparatedPacking5_8

/-!
# GallaiBound5_8: Unconditional `5n/8` (`0.625000n`) World-Record Gallai Path-Decomposition Bound

Proves the unconditional Stage 2 potential theorem (`bound_5_8_internal`):
```
  16 * P.length + OddVertexCount G
    ≤ 10 * NonIsolatedCount G + 2 * K3ComponentCount G
```
for every finite simple graph `G`, and deduces the canonical Erdos #583 floor bound:
```
  D.card ≤ (5 * Fintype.card V) / 8
```
for every connected finite simple graph `G` on `n ≥ 4` vertices, bridged losslessly via
`GallaiBridge.toOfficial` to official `SimpleGraph.IsDecomposition` + `Walk.IsPath` +
`H.edgeSet.Nonempty`.

Architecture (strictly faithful to `papers/paper1-universal-5-8/MANUSCRIPT.md`, Part IV):
- Section 1 (`Theta5_8BaseAndSplit`): `scoreTheta5_8`, `vWeightT5_8`, base cases (`IsSET`,
  disconnected split), triangle-bridge exclusion (`HasTriangleBridge5_8` / `red_theta5_8_k3_bridge`
  via `lift_P1_triangle_bridge`), and `k3_zero_of_single_even_touched`.
- Section 2 (`Theta5_8DegreeCuts`): cost-1 restoration lemmas using `GallaiPacket9`
  (`restore_h1_le16`, `restore_hx2_nonedge_le12`, `restore_hx2_edge_le12`,
  `restore_hx3_nonedge_le9`, `restore_hx3_triangle_le9`) and Stage 2 degree cuts (`h = 0` for
  `D ∈ {10..18}`, `h = 1` for `D ∈ {10..16}`, `h = 2` for `D ∈ {10..14}`, `h = 3` for `D ∈ {10, 12}`).
- Section 3 (`Theta5_8SmallSETCuts`): small SET cuts `1 ≤ d ≤ 5` to even centres of degree `≥ 10`
  (`IsStage2SETCut5_8` / `red_theta5_8_small_set_cut` via `lift_remove_set_cut_le5`).
- Section 4 (`Theta5_8StarDeletionAndPay`): single-round even-star deletion (`k ≥ 9` via
  `star_batch9_lift`), disjoint reserve accounting `6 * s(F) + 6 * W(F) ≤ 3 * o(G) + L`, and
  invocation of Stage 1 (`bound_separated_packing_5_8 F`).
- Section 5 (`Theta5_8MainAndBridge`): lexicographic `(scoreTheta5_8, edgeCount)` induction,
  `bound_5_8_internal`, `main_5_8_bound`, and `connected_n_ge_4_5_8_bound`.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Stage 2 Potential (`scoreTheta5_8`), Base Cases, and Triangle-Bridge Exclusion -/

section Theta5_8BaseAndSplit

universe u
variable {V : Type u}

/-- Nonnegative Stage 2 potential `Theta_5_8(G) = 10 n(G) + 2 t_3(G) - o(G)`. -/
def scoreTheta5_8 [Fintype V] (G : SimpleGraph V) : ℕ :=
  10 * NonIsolatedCount G + 2 * K3ComponentCount G - OddVertexCount G

lemma scoreTheta5_8_add [Fintype V] (G : SimpleGraph V) :
    scoreTheta5_8 G + OddVertexCount G =
      10 * NonIsolatedCount G + 2 * K3ComponentCount G := by
  have := oddVertexCount_le_nonIsolatedCount G
  unfold scoreTheta5_8; omega

/-- Per-vertex contribution `10` (positive even), `9` (odd), `0` (isolated) to `10 n - o`. -/
def vWeightT5_8 (d : ℕ) : ℤ :=
  if d = 0 then 0 else if d % 2 = 0 then 10 else 9

lemma vWeightT5_8_zero : vWeightT5_8 0 = 0 := by simp [vWeightT5_8]
lemma vWeightT5_8_even_pos {d : ℕ} (hpos : 0 < d) (hev : d % 2 = 0) : vWeightT5_8 d = 10 := by
  unfold vWeightT5_8; rw [if_neg (by omega), if_pos hev]
lemma vWeightT5_8_odd {d : ℕ} (hodd : d % 2 = 1) : vWeightT5_8 d = 9 := by
  unfold vWeightT5_8; rw [if_neg (by omega), if_neg (by omega)]
lemma vWeightT5_8_even_sub_one {d : ℕ} (hpos : 0 < d) (hev : d % 2 = 0) :
    vWeightT5_8 (d - 1) + 1 = vWeightT5_8 d := by
  rw [vWeightT5_8_even_pos hpos hev, vWeightT5_8_odd (by omega)]; norm_num
lemma vWeightT5_8_odd_sub_one_le {d : ℕ} (hodd : d % 2 = 1) :
    vWeightT5_8 (d - 1) ≤ vWeightT5_8 d + 1 := by
  rw [vWeightT5_8_odd hodd]
  by_cases hd1 : d = 1
  · subst hd1; simp [vWeightT5_8]
  · rw [vWeightT5_8_even_pos (by omega) (by omega)]; norm_num
lemma vWeightT5_8_odd_sub_two_le {d : ℕ} (hodd : d % 2 = 1) :
    vWeightT5_8 (d - 2) ≤ vWeightT5_8 d := by
  rw [vWeightT5_8_odd hodd]
  by_cases h0 : d - 2 = 0
  · rw [h0, vWeightT5_8_zero]; norm_num
  · rw [vWeightT5_8_odd (by omega)]
lemma vWeightT5_8_le_10 (d : ℕ) : vWeightT5_8 d ≤ 10 := by
  unfold vWeightT5_8; split_ifs <;> norm_num

lemma scoreTheta5_8_eq_vWeight [Fintype V] (G : SimpleGraph V) :
    (scoreTheta5_8 G : ℤ) =
      (∑ v : V, vWeightT5_8 (nbr G v).card) + 2 * (K3ComponentCount G : ℤ) := by
  have h1 := scoreTheta5_8_add G
  have h2 : (scoreTheta5_8 G : ℤ) =
      10 * (NonIsolatedCount G : ℤ) - (OddVertexCount G : ℤ) +
        2 * (K3ComponentCount G : ℤ) := by omega
  rw [h2, nonIsolatedCount_eq_sum G, oddVertexCount_eq_sum G,
    Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold vWeightT5_8
  by_cases h0 : (nbr G v).card = 0
  · simp [h0]
  · by_cases hev : (nbr G v).card % 2 = 0
    · have hpos : 0 < (nbr G v).card := Nat.pos_of_ne_zero h0
      simp [h0, hpos, hev]
    · have hpos : 0 < (nbr G v).card := Nat.pos_of_ne_zero h0
      have hodd : (nbr G v).card % 2 = 1 := by omega
      simp [h0, hpos, hodd]

/-- Universe-polymorphic reduction witness for Stage 2 lexicographic `(scoreTheta5_8, edgeCount)` induction. -/
def ReductionTheta5_8 [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (b : ℕ),
    (scoreTheta5_8 H < scoreTheta5_8 G ∨ (scoreTheta5_8 H = scoreTheta5_8 G ∧ edgeCount H < edgeCount G)) ∧
    scoreTheta5_8 H + 16 * b ≤ scoreTheta5_8 G ∧
    Lift H G b

/-- In an active-connected non-SET graph `G`, `K3ComponentCount G = 0`. -/
private lemma k3_zero_of_connected_not_isSET_5_8 [Fintype V] {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) :
    K3ComponentCount G = 0 := by
  by_contra hne
  obtain ⟨S, hSmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  have hT : TriangleComponent G S := (mem_filter.mp hSmem).2
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [hT.1]; omega : 0 < S.card)
  obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hx0, hT.1]; omega : 0 < (S.erase x0).card)
  have hx0y0 : G.Adj x0 y0 := (hT.2 x0 hx0 y0).mpr ⟨mem_of_mem_erase hy0, (mem_erase.mp hy0).1⟩
  have hx0_act : x0 ∈ active G := (mem_active_iff G).mpr ⟨y0, hx0y0⟩
  have hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S := fun u hu w hadj => ((hT.2 u hu w).mp hadj).1
  have hact_eq : active G = S := by
    ext w; constructor
    · intro hw; obtain ⟨W⟩ := hconn x0 hx0_act w hw; exact walk_stays_in_closed_5_8 hclosed W hx0
    · intro hw
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hw, hT.1]; omega : 0 < (S.erase w).card)
      exact (mem_active_iff G).mpr ⟨z, (hT.2 w hw z).mpr ⟨mem_of_mem_erase hz, (mem_erase.mp hz).1⟩⟩
  have hdeg2 : ∀ w ∈ S, (nbr G w).card = 2 := fun w hw => by
    have hnbr : nbr G w = S.erase w := by
      ext z; simp only [mem_nbr, mem_erase]; rw [hT.2 w hw z]; exact and_comm
    rw [hnbr, card_erase_of_mem hw, hT.1]
  have hev_eq : evenActive G = S := by
    ext w; simp only [mem_evenActive_iff_bs]; constructor
    · intro hw; rw [← hact_eq]; exact mem_filter.mpr ⟨mem_univ w, hw.1⟩
    · intro hw; rw [hdeg2 w hw]; exact ⟨by omega, by omega⟩
  apply hnoSET
  refine ⟨hconn, by rw [hev_eq, hT.1], fun a ha b hb hab => ?_, fun u hu => ?_⟩
  · rw [hev_eq] at ha hb; exact (hT.2 a ha b).mpr ⟨hb, hab.symm⟩
  · have hu_act : u ∈ active G := mem_filter.mpr ⟨mem_univ u, by omega⟩
    rw [hact_eq] at hu_act; have := hdeg2 u hu_act; omega

/-- Every SET graph satisfies the Stage 2 `5n/8` bound (tight `32 = 32` at `K_3` and `50 = 50` at
    order `5`, strict slack for all orders `2m + 1 ≥ 7`). -/
private lemma isSET_bound_theta5_8 [Fintype V] {G : SimpleGraph V} (hSET : IsSET G) :
    ∃ P : List (List V), PathDecomposition G P ∧
      16 * P.length + OddVertexCount G ≤
        10 * NonIsolatedCount G + 2 * K3ComponentCount G := by
  have hn_odd := isSET_nonIsolatedCount_odd hSET
  obtain ⟨a, b, c, hab, hac, hbc, hE3, hGab, hGac, hGbc⟩ := isSET_exists_triangle hSET
  obtain ⟨P, hP, hPlen, _, _, _⟩ := set_special_even hSET
    (hE3.symm ▸ mem_insert_self a _) (hE3.symm ▸ mem_insert_of_mem (mem_insert_self b _)) hab
  have hodd_eq : OddVertexCount G + 3 = NonIsolatedCount G := by
    have hdisj : Disjoint (Finset.univ.filter fun v : V => (nbr G v).card % 2 = 1) (evenActive G) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_evenActive_iff_bs.mp h2).2; omega
    have hunion : (Finset.univ.filter fun v : V => (nbr G v).card % 2 = 1) ∪ evenActive G = active G := by
      ext v; simp only [mem_union, mem_filter, mem_univ, true_and, mem_evenActive_iff_bs, active]; omega
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, hSET.2.1] at hc
    exact hc.symm
  refine ⟨P, hP, ?_⟩
  by_cases hn3 : NonIsolatedCount G = 3
  · have hK3_ge1 : 1 ≤ K3ComponentCount G := by
      have hact_eq : active G = {a, b, c} := by
        have hsub : ({a, b, c} : Finset V) ⊆ active G := fun v hv => by
          have hvE : v ∈ evenActive G := hE3.symm ▸ hv
          exact mem_filter.mpr ⟨mem_univ v, (mem_evenActive_iff_bs.mp hvE).1⟩
        have hc3 : ({a, b, c} : Finset V).card = 3 := by
          rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3]; exact le_of_eq hn3)).symm
      have hT : TriangleComponent G (active G) := by
        refine ⟨hn3, fun u hu v => ?_⟩
        rw [hact_eq] at hu ⊢
        constructor
        · intro huv
          have hv_act : v ∈ active G := (mem_active_iff G).mpr ⟨u, huv.symm⟩
          exact ⟨hact_eq ▸ hv_act, huv.ne.symm⟩
        · rintro ⟨hv, hvu⟩
          simp only [mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact (hvu rfl).elim
          · exact hGab
          · exact hGac
          · exact hGab.symm
          · exact (hvu rfl).elim
          · exact hGbc
          · exact hGac.symm
          · exact hGbc.symm
          · exact (hvu rfl).elim
      exact Finset.card_pos.mpr ⟨active G, mem_filter.mpr ⟨mem_univ _, hT⟩⟩
    omega
  · omega

/-- Exact component split of `scoreTheta5_8` when `¬ ActiveConnected G`. -/
private lemma split_nonconnected_theta5_8 [Fintype V] {G : SimpleGraph V} (hnc : ¬ ActiveConnected G) :
    ∃ G1 G2 : SimpleGraph V,
      edgeCount G1 < edgeCount G ∧ edgeCount G2 < edgeCount G ∧
      scoreTheta5_8 G1 + scoreTheta5_8 G2 = scoreTheta5_8 G ∧
      (∀ P1 P2, PathDecomposition G1 P1 → PathDecomposition G2 P2 → PathDecomposition G (P1 ++ P2)) := by
  simp only [ActiveConnected, not_forall] at hnc
  obtain ⟨u0, hu0, v0, hv0, hnotreach⟩ := hnc
  let C1 : Finset V := Finset.univ.filter fun x => G.Reachable u0 x
  let G1 := restrictGraph G C1
  let G2 := restrictGraph G C1ᶜ
  have hclosed : ∀ x y : V, G.Adj x y → (x ∈ C1 ↔ y ∈ C1) := fun x y hadj => by
    simp only [C1, mem_filter, mem_univ, true_and]
    exact ⟨fun hr => hr.trans hadj.reachable, fun hr => hr.trans hadj.symm.reachable⟩
  have hnbr1 : ∀ x : V, nbr G1 x = if x ∈ C1 then nbr G x else ∅ := fun x => by
    ext y
    by_cases hx : x ∈ C1
    · rw [if_pos hx]; simp only [G1, restrictGraph, mem_nbr]; exact ⟨fun h => h.1, fun h => ⟨h, hx, (hclosed x y h).mp hx⟩⟩
    · rw [if_neg hx]; simp [G1, restrictGraph, mem_nbr, hx]
  have hnbr2 : ∀ x : V, nbr G2 x = if x ∉ C1 then nbr G x else ∅ := fun x => by
    ext y
    by_cases hx : x ∈ C1
    · rw [if_neg (not_not.mpr hx)]; simp [G2, restrictGraph, mem_nbr, hx]
    · rw [if_pos hx]; simp only [G2, restrictGraph, mem_nbr, mem_compl]; exact ⟨fun h => h.1, fun h => ⟨h, hx, fun hy => hx ((hclosed x y h).mpr hy)⟩⟩
  have hedge_part : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ G1.edgeSet ∨ e ∈ G2.edgeSet := fun e => by
    rcases sym2_exists_eq e with ⟨x, y, rfl⟩
    simp only [G1, G2, restrictGraph, mem_edgeSet, mem_compl]
    constructor
    · intro hG; by_cases hx : x ∈ C1
      · exact Or.inl ⟨hG, hx, (hclosed x y hG).mp hx⟩
      · exact Or.inr ⟨hG, hx, fun hy => hx ((hclosed x y hG).mpr hy)⟩
    · rintro (⟨hG, _, _⟩ | ⟨hG, _, _⟩) <;> exact hG
  have hedge_disj : ∀ e : Sym2 V, ¬ (e ∈ G1.edgeSet ∧ e ∈ G2.edgeSet) := fun e ⟨h1, h2⟩ => by
    rcases sym2_exists_eq e with ⟨x, y, rfl⟩; exact (mem_compl.mp h2.2.1) h1.2.1
  have hu0_C1 : u0 ∈ C1 := mem_filter.mpr ⟨mem_univ u0, Reachable.refl u0⟩
  have hv0_C2 : v0 ∉ C1 := fun h => hnotreach (mem_filter.mp h).2
  have he1_lt : edgeCount G1 < edgeCount G := by
    obtain ⟨w, hw⟩ := (mem_active_iff G).mp hv0
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun e he => ?_, fun hEq => ?_⟩)
    · exact mem_filter.mpr ⟨mem_univ e, (hedge_part e).mpr (Or.inl (mem_filter.mp he).2)⟩
    · have hmem : s(v0, w) ∈ (Finset.univ : Finset (Sym2 V)).filter (· ∈ G.edgeSet) := mem_filter.mpr ⟨mem_univ _, hw⟩
      rw [← hEq] at hmem; exact hv0_C2 (mem_filter.mp hmem).2.2.1
  have he2_lt : edgeCount G2 < edgeCount G := by
    obtain ⟨w, hw⟩ := (mem_active_iff G).mp hu0
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun e he => ?_, fun hEq => ?_⟩)
    · exact mem_filter.mpr ⟨mem_univ e, (hedge_part e).mpr (Or.inr (mem_filter.mp he).2)⟩
    · have hmem : s(u0, w) ∈ (Finset.univ : Finset (Sym2 V)).filter (· ∈ G.edgeSet) := mem_filter.mpr ⟨mem_univ _, hw⟩
      rw [← hEq] at hmem; exact (mem_compl.mp (mem_filter.mp hmem).2.2.1) hu0_C1
  have hk3_eq : K3ComponentCount G1 + K3ComponentCount G2 = K3ComponentCount G := by
    unfold K3ComponentCount
    have hdisj : Disjoint ((Finset.univ : Finset V).powerset.filter (TriangleComponent G1))
        ((Finset.univ : Finset V).powerset.filter (TriangleComponent G2)) :=
      Finset.disjoint_left.mpr fun S h1 h2 => by
        have hT1 := (mem_filter.mp h1).2; have hT2 := (mem_filter.mp h2).2
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hT1.1]; omega : 0 < S.card)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha, hT1.1]; omega : 0 < (S.erase a).card)
        have h1ab : G1.Adj a b := (hT1.2 a ha b).mpr ⟨mem_of_mem_erase hb, (mem_erase.mp hb).1⟩
        have h2ab : G2.Adj a b := (hT2.2 a ha b).mpr ⟨mem_of_mem_erase hb, (mem_erase.mp hb).1⟩
        exact (mem_compl.mp h2ab.2.1) h1ab.2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext S; simp only [mem_union, mem_filter, mem_powerset, subset_univ, true_and]
    constructor
    · rintro (hT1 | hT2)
      · refine ⟨hT1.1, fun u hu v => ?_⟩
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hu, hT1.1]; omega : 0 < (S.erase u).card)
        have huC1 : u ∈ C1 := ((hT1.2 u hu w).mpr ⟨mem_of_mem_erase hw, (mem_erase.mp hw).1⟩).2.1
        rw [← hT1.2 u hu v]; exact ⟨fun hG => ⟨hG, huC1, (hclosed u v hG).mp huC1⟩, fun h => h.1⟩
      · refine ⟨hT2.1, fun u hu v => ?_⟩
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hu, hT2.1]; omega : 0 < (S.erase u).card)
        have huC2 : u ∉ C1 := mem_compl.mp ((hT2.2 u hu w).mpr ⟨mem_of_mem_erase hw, (mem_erase.mp hw).1⟩).2.1
        rw [← hT2.2 u hu v]; exact ⟨fun hG => ⟨hG, mem_compl.mpr huC2, mem_compl.mpr fun hv1 => huC2 ((hclosed u v hG).mpr hv1)⟩, fun h => h.1⟩
    · intro hT
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hT.1]; omega : 0 < S.card)
      by_cases haC1 : a ∈ C1
      · left; refine ⟨hT.1, fun u hu v => ?_⟩
        have huC1 : u ∈ C1 := by
          by_cases hua : u = a; exact hua ▸ haC1
          exact (hclosed a u ((hT.2 a ha u).mpr ⟨hu, hua⟩)).mp haC1
        rw [← hT.2 u hu v]; exact ⟨fun h => h.1, fun hG => ⟨hG, huC1, (hclosed u v hG).mp huC1⟩⟩
      · right; refine ⟨hT.1, fun u hu v => ?_⟩
        have huC2 : u ∉ C1 := by
          by_cases hua : u = a; exact hua ▸ haC1
          exact fun h => haC1 ((hclosed a u ((hT.2 a ha u).mpr ⟨hu, hua⟩)).mpr h)
        rw [← hT.2 u hu v]
        exact ⟨fun h => h.1, fun hG => ⟨hG, mem_compl.mpr huC2, mem_compl.mpr fun hv1 => huC2 ((hclosed u v hG).mpr hv1)⟩⟩
  have hv_sum : (∑ v : V, vWeightT5_8 (nbr G1 v).card) + (∑ v : V, vWeightT5_8 (nbr G2 v).card) =
      ∑ v : V, vWeightT5_8 (nbr G v).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hnbr1 v, hnbr2 v]
    by_cases hv : v ∈ C1
    · rw [if_pos hv, if_neg (not_not.mpr hv), card_empty, vWeightT5_8_zero, add_zero]
    · rw [if_neg hv, if_pos hv, card_empty, vWeightT5_8_zero, zero_add]
  have hscore_eq : scoreTheta5_8 G1 + scoreTheta5_8 G2 = scoreTheta5_8 G := by
    have h1 := scoreTheta5_8_eq_vWeight G1; have h2 := scoreTheta5_8_eq_vWeight G2; have h0 := scoreTheta5_8_eq_vWeight G
    omega
  refine ⟨G1, G2, he1_lt, he2_lt, hscore_eq, fun P1 P2 hP1 hP2 => ?_⟩
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hp with h1 | h2
    · have hsp := hP1.1 p h1
      exact ⟨hsp.1, hsp.2.1, fun e he => (hedge_part e).mpr (Or.inl (hsp.2.2 e he))⟩
    · have hsp := hP2.1 p h2
      exact ⟨hsp.1, hsp.2.1, fun e he => (hedge_part e).mpr (Or.inr (hsp.2.2 e he))⟩
  · rw [List.flatMap_append, List.nodup_append]
    exact ⟨hP1.2.1, hP2.2.1, fun e1 he1 e2 he2 hEq =>
      hedge_disj e2 ⟨hEq ▸ (hP1.2.2 e1).mp he1, (hP2.2.2 e2).mp he2⟩⟩
  · intro e; rw [List.flatMap_append, List.mem_append, hP1.2.2 e, hP2.2.2 e, hedge_part e]

/-- Degree formula after deleting vertex `x` (`restrictGraph G {x}ᶜ`). -/
private lemma card_nbr_delete_vertex_5_8_T [Fintype V] {G : SimpleGraph V} (x v : V) :
    (nbr (restrictGraph G {x}ᶜ) v).card =
      if v = x then 0 else if v ∈ nbr G x then (nbr G v).card - 1 else (nbr G v).card := by
  by_cases hvx : v = x
  · subst hvx; rw [if_pos rfl, nbr_delete_vertex_self, card_empty]
  · rw [if_neg hvx]
    by_cases hvn : v ∈ nbr G x
    · rw [if_pos hvn]
      have hEq : nbr (restrictGraph G {x}ᶜ) v = (nbr G v).erase x := by
        ext w; simp only [restrictGraph, mem_nbr, mem_erase, mem_compl, mem_singleton]
        exact ⟨fun h => ⟨h.2.2, h.1⟩, fun ⟨hwx, hG⟩ => ⟨hG, hvx, hwx⟩⟩
      rw [hEq, card_erase_of_mem ((mem_nbr G).mpr ((mem_nbr G).mp hvn).symm)]
    · rw [if_neg hvn]; congr 1; ext w
      simp only [restrictGraph, mem_nbr, mem_compl, mem_singleton]
      refine ⟨fun h => h.1, fun hG => ⟨hG, hvx, fun hwx => hvn ((mem_nbr G).mpr (hwx ▸ hG).symm)⟩⟩

/-- If every vertex of `S_bad` has degree `≠ 2` in `H` and every vertex outside `S_bad` has
    unchanged neighbourhood, then `K3ComponentCount H = 0` whenever `K3ComponentCount G = 0`. -/
private lemma k3_zero_of_no_deg2_bad_5_8 [Fintype V] {G H : SimpleGraph V}
    (hK3G : K3ComponentCount G = 0) (S_bad : Finset V)
    (hbad_ne2 : ∀ u ∈ S_bad, (nbr H u).card ≠ 2)
    (hout_nbr : ∀ v ∉ S_bad, nbr H v = nbr G v) :
    K3ComponentCount H = 0 := by
  by_contra hne
  obtain ⟨S, hSmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  have hT : TriangleComponent H S := (mem_filter.mp hSmem).2
  have hS_out : ∀ v ∈ S, v ∉ S_bad := fun v hv hvB => by
    have hnbr : nbr H v = S.erase v := by
      ext w; simp only [mem_nbr, mem_erase]; rw [hT.2 v hv w]; exact and_comm
    have hd2 : (nbr H v).card = 2 := by rw [hnbr, card_erase_of_mem hv, hT.1]
    exact hbad_ne2 v hvB hd2
  have hTG : TriangleComponent G S := by
    refine ⟨hT.1, fun u hu v => ?_⟩
    have hEq : G.Adj u v ↔ H.Adj u v := by
      simpa [mem_nbr] using (congrArg (fun s => v ∈ s) (hout_nbr u (hS_out u hu))).symm
    rw [hEq]; exact hT.2 u hu v
  have hpos : 0 < K3ComponentCount G := Finset.card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ S, hTG⟩⟩
  omega

/-- A triangle `{a, b, c}` attached to the rest of `G` by a single bridge `s(a, x)` into an even vertex `x`. -/
def HasTriangleBridge5_8 [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ a b c x : V,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ x ∧ b ≠ x ∧ c ≠ x ∧
    G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ G.Adj a x ∧
    x ∈ evenActive G ∧
    (∀ v ∈ ({a, b, c} : Finset V), ∀ u ∉ ({a, b, c} : Finset V), G.Adj v u → v = a ∧ u = x)

/-- **Stage 2 Triangle-Bridge Reduction (`red_theta5_8_k3_bridge`):**
    Deleting a triangle bridge `{a, b, c}` attached to an even vertex `x` keeps `K3ComponentCount H = 0`,
    drops `scoreTheta5_8` by `30 > 16`, and lifts at cost `1` via `lift_P1_triangle_bridge`! -/
private lemma red_theta5_8_k3_bridge [Fintype V] {G : SimpleGraph V}
    (hK3G : K3ComponentCount G = 0) (hbr : HasTriangleBridge5_8 G) :
    ReductionTheta5_8 G := by
  obtain ⟨a, b, c, x, hab, hac, hbc, hax, hbx, hcx, hGab, hGac, hGbc, hGax, hxE, hcut⟩ := hbr
  let W : Finset V := {a, b, c}
  let H := restrictGraph G Wᶜ
  have hxW : x ∉ W := by simp [W, hax.symm, hbx.symm, hcx.symm]
  have hnbr_a : nbr G a = {b, c, x} := by
    ext u; simp only [mem_nbr, mem_insert, mem_singleton]
    constructor
    · intro hau
      by_cases huW : u ∈ W
      · simp only [W, mem_insert, mem_singleton] at huW
        rcases huW with rfl | rfl | rfl; exact (hau.ne rfl).elim; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hcut a (by simp) u huW hau).2)
    · rintro (rfl | rfl | rfl); exact hGab; exact hGac; exact hGax
  have hnbr_b : nbr G b = {a, c} := by
    ext u; simp only [mem_nbr, mem_insert, mem_singleton]
    constructor
    · intro hbu
      by_cases huW : u ∈ W
      · simp only [W, mem_insert, mem_singleton] at huW
        rcases huW with rfl | rfl | rfl; exact Or.inl rfl; exact (hbu.ne rfl).elim; exact Or.inr rfl
      · exact (hab.symm (hcut b (by simp) u huW hbu).1).elim
    · rintro (rfl | rfl); exact hGab.symm; exact hGbc
  have hnbr_c : nbr G c = {a, b} := by
    ext u; simp only [mem_nbr, mem_insert, mem_singleton]
    constructor
    · intro hcu
      by_cases huW : u ∈ W
      · simp only [W, mem_insert, mem_singleton] at huW
        rcases huW with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (hcu.ne rfl).elim
      · exact (hac.symm (hcut c (by simp) u huW hcu).1).elim
    · rintro (rfl | rfl); exact hGac.symm; exact hGbc.symm
  have hda3 : (nbr G a).card = 3 := by
    rw [hnbr_a, card_insert_of_notMem (by simp [hbc, hbx]), card_pair hcx]
  have hdb2 : (nbr G b).card = 2 := by rw [hnbr_b, card_pair hac]
  have hdc2 : (nbr G c).card = 2 := by rw [hnbr_c, card_pair hab]
  have hnbr_H_W : ∀ v ∈ W, nbr H v = ∅ := fun v hv => by
    ext u; simp [H, restrictGraph, mem_nbr, mem_compl, hv]
  have hnbr_H_x : nbr H x = (nbr G x).erase a := by
    ext u; simp only [H, restrictGraph, mem_nbr, mem_compl, mem_erase]
    constructor
    · rintro ⟨hG, _, huW⟩; exact ⟨fun hua => huW (hua ▸ by simp [W]), hG⟩
    · rintro ⟨hua, hG⟩
      refine ⟨hG, hxW, fun huW => hua (hcut u huW x hxW hG.symm).1⟩
  have hdeg_H_x : (nbr H x).card = (nbr G x).card - 1 := by
    rw [hnbr_H_x, card_erase_of_mem ((mem_nbr G).mpr hGax.symm)]
  have hx_ev := mem_evenActive_iff_bs.mp hxE
  have hx_oddH : (nbr H x).card % 2 = 1 := by omega
  have hout_nbr : ∀ v ∉ insert x W, nbr H v = nbr G v := fun v hv => by
    simp only [mem_insert, not_or] at hv
    ext u; simp only [H, restrictGraph, mem_nbr, mem_compl]
    exact ⟨fun h => h.1, fun hG => ⟨hG, hv.2, fun huW => hv.1 (hcut u huW v hv.2 hG.symm).2⟩⟩
  have hK3H : K3ComponentCount H = 0 := by
    refine k3_zero_of_no_deg2_bad_5_8 hK3G (insert x W) (fun u hu => ?_) hout_nbr
    rcases mem_insert.mp hu with rfl | huW
    · omega
    · rw [hnbr_H_W u huW, card_empty]; omega
  have hv_drop : (∑ v : V, vWeightT5_8 (nbr H v).card) + 30 ≤ ∑ v : V, vWeightT5_8 (nbr G v).card := by
    let d : V → ℤ := fun v => if v = a then 9 else if v = b then 10 else if v = c then 10 else if v = x then 1 else 0
    have hd_sum : ∑ v : V, d v = 30 := by
      have hsp : ∑ v : V, d v =
          (∑ v : V, if v = a then (9 : ℤ) else 0) +
          (∑ v : V, if v = b then (10 : ℤ) else 0) +
          (∑ v : V, if v = c then (10 : ℤ) else 0) +
          (∑ v : V, if v = x then (1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hva : v = a
        · subst hva; simp [d, hab, hac, hax]
        · by_cases hvb : v = b
          · subst hvb; simp [d, hab.symm, hbc, hbx]
          · by_cases hvc : v = c
            · subst hvc; simp [d, hac.symm, hbc.symm, hcx]
            · by_cases hvx : v = x
              · subst hvx; simp [d, hax.symm, hbx.symm, hcx.symm]
              · simp [d, hva, hvb, hvc, hvx]
      rw [hsp, Finset.sum_ite_eq' Finset.univ a, if_pos (mem_univ a),
        Finset.sum_ite_eq' Finset.univ b, if_pos (mem_univ b),
        Finset.sum_ite_eq' Finset.univ c, if_pos (mem_univ c),
        Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x)]
      norm_num
    rw [← hd_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hva : v = a
    · subst hva; simp only [d, ite_true]
      rw [hnbr_H_W v (by simp [W]), card_empty, vWeightT5_8_zero, hda3, vWeightT5_8_odd (by omega)]; norm_num
    · by_cases hvb : v = b
      · subst hvb; simp only [d, hva, ite_false, ite_true]
        rw [hnbr_H_W v (by simp [W]), card_empty, vWeightT5_8_zero, hdb2, vWeightT5_8_even_pos (by omega) (by omega)]; norm_num
      · by_cases hvc : v = c
        · subst hvc; simp only [d, hva, hvb, ite_false, ite_true]
          rw [hnbr_H_W v (by simp [W]), card_empty, vWeightT5_8_zero, hdc2, vWeightT5_8_even_pos (by omega) (by omega)]; norm_num
        · by_cases hvx : v = x
          · subst hvx; simp only [d, hva, hvb, hvc, ite_false, ite_true]
            rw [hdeg_H_x]; exact le_of_eq (vWeightT5_8_even_sub_one hx_ev.1 hx_ev.2)
          · have hv_out : v ∉ insert x W := by simp [W, hva, hvb, hvc, hvx]
            simp only [d, hva, hvb, hvc, hvx, ite_false, add_zero, hout_nbr v hv_out, le_refl]
  have h1 := scoreTheta5_8_eq_vWeight H; have h2 := scoreTheta5_8_eq_vWeight G
  rw [hK3H, Nat.cast_zero, mul_zero, add_zero] at h1
  rw [hK3G, Nat.cast_zero, mul_zero, add_zero] at h2
  exact ⟨V, inferInstance, H, 1, Or.inl (by omega), by omega,
    lift_P1_triangle_bridge hab hac hbc hax hbx hcx hGab hGac hGbc hGax hcut hx_oddH⟩

/-- If `G` has `K3ComponentCount G = 0` and no triangle bridge (`¬ HasTriangleBridge5_8 G`), and `H`
    only modifies `S_bad` (all `deg ≠ 2` in `H`, containing `x ∈ evenActive G`) plus one vertex
    `w ∉ S_bad` whose `H`-neighbourhood is `(nbr G w).erase x` (with `G.Adj x w`), then
    `K3ComponentCount H = 0`! -/
private lemma k3_zero_of_single_even_touched [Fintype V] {G H : SimpleGraph V}
    (hK3G : K3ComponentCount G = 0) (hnobr : ¬ HasTriangleBridge5_8 G)
    {x w : V} (hxE : x ∈ evenActive G) (hwx : w ≠ x) (hGxw : G.Adj x w)
    (S_bad : Finset V) (hx_in : x ∈ S_bad) (hw_out : w ∉ S_bad)
    (hbad_ne2 : ∀ y ∈ S_bad, (nbr H y).card ≠ 2)
    (hout_nbr : ∀ y ∉ insert w S_bad, nbr H y = nbr G y)
    (hw_nbr : nbr H w = (nbr G w).erase x) :
    K3ComponentCount H = 0 := by
  by_contra hne
  obtain ⟨S, hSmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  have hT : TriangleComponent H S := (mem_filter.mp hSmem).2
  have hnbr_S : ∀ y ∈ S, nbr H y = S.erase y := fun y hy => by
    ext z; simp only [mem_nbr, mem_erase]; rw [hT.2 y hy z]; exact and_comm
  have hS_not_bad : ∀ y ∈ S, y ∉ S_bad := fun y hy hyB => by
    have hd2 : (nbr H y).card = 2 := by rw [hnbr_S y hy, card_erase_of_mem hy, hT.1]
    exact hbad_ne2 y hyB hd2
  by_cases hwS : w ∈ S
  · -- `w ∈ S`: `S = {w, b, c}` forms a triangle bridge attached at `x` in `G`!
    have her2 : (S.erase w).card = 2 := by rw [card_erase_of_mem hwS, hT.1]
    obtain ⟨b, c, hbc, her_eq⟩ := Finset.card_eq_two.mp her2
    have hbS : b ∈ S := mem_of_mem_erase (her_eq ▸ mem_insert_self b {c})
    have hcS : c ∈ S := mem_of_mem_erase (her_eq ▸ mem_insert_of_mem (mem_singleton_self c))
    have hbw : b ≠ w := (mem_erase.mp (her_eq ▸ mem_insert_self b {c})).1
    have hcw : c ≠ w := (mem_erase.mp (her_eq ▸ mem_insert_of_mem (mem_singleton_self c))).1
    have hSeq : S = {w, b, c} := by
      have := (Finset.insert_erase hwS).symm
      rw [her_eq] at this; exact this
    have hb_out : b ∉ insert w S_bad := by simp [hbw, hS_not_bad b hbS]
    have hc_out : c ∉ insert w S_bad := by simp [hcw, hS_not_bad c hcS]
    have hbx : b ≠ x := fun h => hS_not_bad b hbS (h ▸ hx_in)
    have hcx : c ≠ x := fun h => hS_not_bad c hcS (h ▸ hx_in)
    have hnbr_G_b : nbr G b = {w, c} := by
      rw [← hout_nbr b hb_out, hnbr_S b hbS, hSeq]
      ext u; simp only [mem_erase, mem_insert, mem_singleton]; constructor
      · rintro ⟨hub, rfl | rfl | rfl⟩; exact Or.inl rfl; exact (hub rfl).elim; exact Or.inr rfl
      · rintro (rfl | rfl); exact ⟨hbw.symm, Or.inl rfl⟩; exact ⟨hbc.symm, Or.inr (Or.inr rfl)⟩
    have hnbr_G_c : nbr G c = {w, b} := by
      rw [← hout_nbr c hc_out, hnbr_S c hcS, hSeq]
      ext u; simp only [mem_erase, mem_insert, mem_singleton]; constructor
      · rintro ⟨huc, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact (huc rfl).elim
      · rintro (rfl | rfl); exact ⟨hcw.symm, Or.inl rfl⟩; exact ⟨hbc, Or.inr (Or.inl rfl)⟩
    have hnbr_G_w : nbr G w = {x, b, c} := by
      have h1 : (nbr G w).erase x = {b, c} := by rw [← hw_nbr, hnbr_S w hwS, her_eq]
      have hx_in_w : x ∈ nbr G w := (mem_nbr G).mpr hGxw.symm
      rw [← Finset.insert_erase hx_in_w, h1]
    have hGwb : G.Adj w b := (mem_nbr G).mp (hnbr_G_w.symm ▸ mem_insert_of_mem (mem_insert_self b {c}))
    have hGwc : G.Adj w c := (mem_nbr G).mp (hnbr_G_w.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))
    have hGbc : G.Adj b c := (mem_nbr G).mp (hnbr_G_b.symm ▸ mem_insert_of_mem (mem_singleton_self c))
    apply hnobr
    refine ⟨w, b, c, x, hbw.symm, hcw.symm, hbc, hwx, hbx, hcx, hGwb, hGwc, hGbc, hGxw.symm, hxE, ?_⟩
    intro v hv u hu hGvu
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · have hu_in : u ∈ ({x, b, c} : Finset V) := hnbr_G_w ▸ (mem_nbr G).mpr hGvu
      simp only [mem_insert, mem_singleton] at hu_in
      rcases hu_in with rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact (hu (by simp)).elim
      · exact (hu (by simp)).elim
    · have hu_in : u ∈ ({w, c} : Finset V) := hnbr_G_b ▸ (mem_nbr G).mpr hGvu
      simp only [mem_insert, mem_singleton] at hu_in
      rcases hu_in with rfl | rfl <;> exact (hu (by simp)).elim
    · have hu_in : u ∈ ({w, b} : Finset V) := hnbr_G_c ▸ (mem_nbr G).mpr hGvu
      simp only [mem_insert, mem_singleton] at hu_in
      rcases hu_in with rfl | rfl <;> exact (hu (by simp)).elim
  · -- `w ∉ S`: every vertex of `S` is completely untouched, so `TriangleComponent G S`, contradiction!
    have hTG : TriangleComponent G S := by
      refine ⟨hT.1, fun u hu v => ?_⟩
      have hu_out : u ∉ insert w S_bad := by
        simp only [mem_insert, not_or]; exact ⟨fun h => hwS (h ▸ hu), hS_not_bad u hu⟩
      have hEq : G.Adj u v ↔ H.Adj u v := by
        simpa [mem_nbr] using (congrArg (fun s => v ∈ s) (hout_nbr u hu_out)).symm
      rw [hEq]; exact hT.2 u hu v
    have hpos : 0 < K3ComponentCount G := Finset.card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ S, hTG⟩⟩
    omega

end Theta5_8BaseAndSplit

/-! ## Section 2: Stage 2 Cost-1 Restorations and Degree Cuts (`D ∈ {10..18}`, `h ∈ {0..3}`) -/

section Theta5_8DegreeCuts

universe u
variable {V : Type u} [Fintype V]

omit [Fintype V] in
private lemma pathEnds_eq_pair_5_8 {p : List V} (hne : p ≠ []) :
    pathEnds p = [p.head hne, p.getLast hne] := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons a t =>
    have hr : (a :: t).reverse.take 1 = [(a :: t).getLast (List.cons_ne_nil a t)] := by
      have hne' : (a :: t).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil a t)
      have h1 : ∀ (l : List V) (hl : l ≠ []), l.take 1 = [l.head hl] := fun l hl => by
        cases l with | nil => exact (hl rfl).elim | cons b s => rfl
      rw [h1 _ hne', List.head_reverse hne']
    simp only [pathEnds, hr, List.take_succ_cons, List.take_zero, List.singleton_append, List.head_cons]

omit [Fintype V] in
private lemma exists_path_end_of_ends_pos_5_8 {P : List (List V)}
    (hne_all : ∀ p ∈ P, p ≠ []) {w : V} (hw : 0 < ends P w) :
    ∃ (i : Fin P.length),
      (P[i]).head (hne_all _ (List.getElem_mem i.isLt)) = w ∨
      (P[i]).getLast (hne_all _ (List.getElem_mem i.isLt)) = w := by
  have hmem : w ∈ P.flatMap pathEnds := List.count_pos_iff.mp hw
  obtain ⟨p, hpP, hwp⟩ := List.mem_flatMap.mp hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpP
  refine ⟨⟨i, hi⟩, ?_⟩
  rw [pathEnds_eq_pair_5_8 (hne_all _ (List.getElem_mem hi))] at hwp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hwp
  exact hwp.imp Eq.symm Eq.symm

/-- Exact side-marking star attachment at an isolated vertex `x`: singly-marked paths extend by `x`,
    doubly-marked paths close into cycles through `x` (`C.length = D.card`). -/
private lemma isolated_star_from_sides_5_8 {H : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition H P) {x : V} (hx_iso : nbr H x = ∅)
    {S : Finset V} (hxS : x ∉ S)
    (M : Finset (Fin P.length × Bool))
    (hM_inj : ∀ a ∈ M, ∀ b ∈ M,
      (if a.2 then (P[a.1]).getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hP.1 _ (List.getElem_mem a.1.isLt)).1))
       else (P[a.1]).head (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hP.1 _ (List.getElem_mem a.1.isLt)).1))) =
      (if b.2 then (P[b.1]).getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hP.1 _ (List.getElem_mem b.1.isLt)).1))
       else (P[b.1]).head (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hP.1 _ (List.getElem_mem b.1.isLt)).1))) → a = b)
    (hM_img : M.image (fun a =>
      if a.2 then (P[a.1]).getLast (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hP.1 _ (List.getElem_mem a.1.isLt)).1))
      else (P[a.1]).head (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hP.1 _ (List.getElem_mem a.1.isLt)).1))) = S) :
    let D := (Finset.univ : Finset (Fin P.length)).filter fun i => (i, false) ∈ M ∧ (i, true) ∈ M
    ∃ R C : List (List V),
      Mixed (addStar H x S) R C ∧ Common x C ∧
      R.length + C.length = P.length ∧ C.length = D.card := by
  intro D
  have hne : ∀ i : Fin P.length, P[i] ≠ [] := fun i =>
    List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hP.1 _ (List.getElem_mem i.isLt)).1)
  have hx_not_p : ∀ i : Fin P.length, x ∉ P[i] := fun i hxp => by
    have hsp := hP.1 _ (List.getElem_mem i.isLt)
    have hstep_mem : ∀ (l : List V), 2 ≤ l.length → ∀ z ∈ l, ∃ w, s(z, w) ∈ steps l := by
      intro l; induction l with
      | nil => intro h; simp at h
      | cons c l' ihl =>
        cases l' with
        | nil => intro h; simp at h
        | cons d l'' =>
          intro _ z hz; rcases List.mem_cons.mp hz with rfl | hdl
          · exact ⟨d, by simp [steps_cons_cons]⟩
          · cases l'' with
            | nil => rw [List.mem_singleton.mp hdl]; exact ⟨c, by simp [steps_cons_cons, Sym2.eq_swap]⟩
            | cons e l''' => obtain ⟨w, hw⟩ := ihl (by simp) z hdl; exact ⟨w, List.mem_cons_of_mem _ hw⟩
    obtain ⟨w, hxw⟩ := hstep_mem _ hsp.1 x hxp
    have : w ∈ nbr H x := (mem_nbr H).mpr (hsp.2.2 s(x, w) hxw)
    rw [hx_iso] at this; simp at this
  let sideV : Fin P.length × Bool → V := fun a =>
    if a.2 then (P[a.1]).getLast (hne a.1) else (P[a.1]).head (hne a.1)
  have hsteps_x_cons : ∀ i : Fin P.length, steps (x :: P[i]) = s(x, sideV (i, false)) :: steps P[i] := fun i => by
    have haux : ∀ (l : List V) (hl : l ≠ []), steps (x :: l) = s(x, l.head hl) :: steps l := fun l hl => by
      cases l with
      | nil => exact (hl rfl).elim
      | cons a t => simp [steps]
    simpa [sideV] using haux P[i] (hne i)
  have hsteps_append_x : ∀ i : Fin P.length, steps (P[i] ++ [x]) = steps P[i] ++ [s(sideV (i, true), x)] := fun i => by
    have haux : ∀ (l : List V) (hl : l ≠ []), steps (l ++ [x]) = steps l ++ [s(l.getLast hl, x)] := by
      intro l; induction l with
      | nil => intro h; exact (h rfl).elim
      | cons a t ih =>
        intro _
        cases t with
        | nil => simp [steps]
        | cons b r =>
          have := ih (List.cons_ne_nil b r)
          simp only [List.cons_append, steps_cons_cons, List.getLast_cons (List.cons_ne_nil b r)] at this ⊢
          rw [this]
    simpa [sideV] using haux P[i] (hne i)
  have hcyc_x_cons : ∀ i : Fin P.length,
      (↑(cycleSteps (x :: P[i])) : Multiset (Sym2 V)) =
      s(x, sideV (i, false)) ::ₘ s(x, sideV (i, true)) ::ₘ ↑(steps P[i]) := fun i => by
    have hstep : cycleSteps (x :: P[i]) = steps (x :: (P[i] ++ [x])) := by simp [cycleSteps]
    rw [hstep]
    have hcons : steps (x :: (P[i] ++ [x])) = s(x, sideV (i, false)) :: steps (P[i] ++ [x]) := by
      have haux : ∀ (l : List V) (hl : l ≠ []), steps (x :: (l ++ [x])) = s(x, l.head hl) :: steps (l ++ [x]) := fun l hl => by
        cases l with | nil => exact (hl rfl).elim | cons a t => simp [steps_cons_cons]
      simpa [sideV] using haux P[i] (hne i)
    rw [hcons, hsteps_append_x i]
    simp only [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.coe_nil,
      Sym2.eq_swap (a := sideV (i, true)) (b := x), ← Multiset.singleton_add, add_zero]
    ac_rfl
  let idxList : List (Fin P.length) := List.finRange P.length
  let pathOf : Fin P.length → List (List V) := fun i =>
    if (i, false) ∈ M ∧ (i, true) ∈ M then []
    else if (i, false) ∈ M then [x :: P[i]]
    else if (i, true) ∈ M then [P[i] ++ [x]]
    else [P[i]]
  let cycOf : Fin P.length → List (List V) := fun i =>
    if (i, false) ∈ M ∧ (i, true) ∈ M then [x :: P[i]] else []
  let R := idxList.flatMap pathOf
  let C := idxList.flatMap cycOf
  have hlen_RC : R.length + C.length = P.length := by
    have h1 : ∀ l : List (Fin P.length), (l.flatMap pathOf).length + (l.flatMap cycOf).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons i t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hi : (pathOf i).length + (cycOf i).length = 1 := by
          dsimp only [pathOf, cycOf]; split_ifs <;> simp
        omega
    simpa [R, C, idxList] using h1 idxList
  have hlen_C : C.length = D.card := by
    have h1 : C.length = (idxList.filter fun i => decide ((i, false) ∈ M ∧ (i, true) ∈ M)).length := by
      have haux : ∀ l : List (Fin P.length),
          (l.flatMap cycOf).length = (l.filter fun i => decide ((i, false) ∈ M ∧ (i, true) ∈ M)).length := by
        intro l; induction l with
        | nil => simp
        | cons i t ih =>
          simp only [List.flatMap_cons, List.length_append, List.filter_cons]
          by_cases h : (i, false) ∈ M ∧ (i, true) ∈ M
          · rw [decide_eq_true_eq.mpr h, if_pos rfl, List.length_cons, ih]
            dsimp only [cycOf]; rw [if_pos h]; simp; omega
          · rw [decide_eq_false_iff_not.mpr h, if_neg Bool.false_ne_true, ih]
            dsimp only [cycOf]; rw [if_neg h]; simp
      exact haux idxList
    rw [h1]
    have hnd : idxList.Nodup := List.nodup_finRange P.length
    have hfilt : (idxList.filter fun i => decide ((i, false) ∈ M ∧ (i, true) ∈ M)).toFinset = D := by
      ext i; simp [D, idxList]
    rw [← hfilt, List.toFinset_card_of_nodup (hnd.filter _)]
  have hbag_i : ∀ i : Fin P.length,
      (↑((pathOf i).flatMap steps) : Multiset (Sym2 V)) + ↑((cycOf i).flatMap cycleSteps) =
      ↑(steps P[i]) + (if (i, false) ∈ M then {s(x, sideV (i, false))} else 0) +
        (if (i, true) ∈ M then {s(x, sideV (i, true))} else 0) := fun i => by
    dsimp only [pathOf, cycOf]
    by_cases hL : (i, false) ∈ M <;> by_cases hR : (i, true) ∈ M
    · simp only [hL, hR, and_self, ite_true, List.flatMap_nil, List.flatMap_cons, List.append_nil,
        Multiset.coe_nil, zero_add, hcyc_x_cons i, ← Multiset.singleton_add]
      ac_rfl
    · simp only [hL, hR, and_false, ite_false, ite_true, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Multiset.coe_nil, add_zero, hsteps_x_cons i, ← Multiset.cons_coe,
        ← Multiset.singleton_add]
      ac_rfl
    · simp only [hL, hR, false_and, ite_false, ite_true, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Multiset.coe_nil, add_zero, hsteps_append_x i, ← Multiset.coe_add,
        Sym2.eq_swap (a := sideV (i, true)) (b := x)]
      rfl
    · simp [hL, hR]
  have hbag_all : (↑(R.flatMap steps ++ C.flatMap cycleSteps) : Multiset (Sym2 V)) =
      ↑(P.flatMap steps) + (S.image fun z => s(x, z)).val := by
    have hsum_list : ∀ l : List (Fin P.length),
        (↑((l.flatMap pathOf).flatMap steps) : Multiset (Sym2 V)) + ↑((l.flatMap cycOf).flatMap cycleSteps) =
        (l.map fun i => (↑(steps P[i]) : Multiset (Sym2 V))).sum +
        (l.map fun i => (if (i, false) ∈ M then ({s(x, sideV (i, false))} : Multiset (Sym2 V)) else 0) +
          (if (i, true) ∈ M then {s(x, sideV (i, true))} else 0)).sum := by
      intro l; induction l with
      | nil => simp
      | cons i t ih =>
        simp only [List.flatMap_cons, List.flatMap_append, List.map_cons, List.sum_cons, ← Multiset.coe_add]
        calc (↑((pathOf i).flatMap steps) : Multiset (Sym2 V)) + ↑((t.flatMap pathOf).flatMap steps) +
              (↑((cycOf i).flatMap cycleSteps) + ↑((t.flatMap cycOf).flatMap cycleSteps))
            = (↑((pathOf i).flatMap steps) + ↑((cycOf i).flatMap cycleSteps)) +
              (↑((t.flatMap pathOf).flatMap steps) + ↑((t.flatMap cycOf).flatMap cycleSteps)) := by ac_rfl
          _ = _ := by rw [hbag_i i, ih]; ac_rfl
    have hP_sum : (idxList.map fun i => (↑(steps P[i]) : Multiset (Sym2 V))).sum = ↑(P.flatMap steps) := by
      have h1 : P = idxList.map fun i => P[i] := by simp [idxList]
      have haux : ∀ l : List (Fin P.length),
          (l.map fun i => (↑(steps P[i]) : Multiset (Sym2 V))).sum = ↑((l.map fun i => P[i]).flatMap steps) := by
        intro l; induction l with
        | nil => simp
        | cons i t ih => simp only [List.map_cons, List.flatMap_cons, List.sum_cons, ← Multiset.coe_add, ih]
      rw [haux idxList, ← h1]
    have hS_sum : (idxList.map fun i =>
        (if (i, false) ∈ M then ({s(x, sideV (i, false))} : Multiset (Sym2 V)) else 0) +
        (if (i, true) ∈ M then {s(x, sideV (i, true))} else 0)).sum = (S.image fun z => s(x, z)).val := by
      have hprod : ∑ i : Fin P.length, ((if (i, false) ∈ M then ({s(x, sideV (i, false))} : Multiset (Sym2 V)) else 0) +
          (if (i, true) ∈ M then {s(x, sideV (i, true))} else 0)) =
          ∑ a ∈ M, ({s(x, sideV a)} : Multiset (Sym2 V)) := by
        have h1 : ∀ i : Fin P.length,
            ((if (i, false) ∈ M then ({s(x, sideV (i, false))} : Multiset (Sym2 V)) else 0) +
             (if (i, true) ∈ M then {s(x, sideV (i, true))} else 0)) =
            ∑ b : Bool, if (i, b) ∈ M then ({s(x, sideV (i, b))} : Multiset (Sym2 V)) else 0 := fun i => by
          rw [Fintype.sum_bool, add_comm]
        simp_rw [h1]
        rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter]
      have hM_sum : ∑ a ∈ M, ({s(x, sideV a)} : Multiset (Sym2 V)) = (S.image fun z => s(x, z)).val := by
        have hEq_im : S.image (fun z => s(x, z)) = M.image (fun a => s(x, sideV a)) := by
          rw [← hM_img, Finset.image_image]; rfl
        rw [hEq_im]
        have hinj : Set.InjOn (fun a => s(x, sideV a)) M := fun a ha b hb hEq => by
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h1, _⟩
          · exact hM_inj a ha b hb h
          · exact (hxS (hM_img ▸ mem_image.mpr ⟨b, hb, h1.symm⟩)).elim
        rw [Finset.image_val_of_injOn hinj]
        have hsum_sing : ∀ (T : Finset (Fin P.length × Bool)) (f : Fin P.length × Bool → Sym2 V),
            ∑ a ∈ T, ({f a} : Multiset (Sym2 V)) = T.val.map f := fun T f => by
          induction T using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons, ih, Finset.cons_val, Multiset.map_cons, Multiset.singleton_add]
        exact hsum_sing M (fun a => s(x, sideV a))
      have hlist_eq_sum : ∀ (f : Fin P.length → Multiset (Sym2 V)),
          (idxList.map f).sum = ∑ i : Fin P.length, f i := fun f => by
        have haux : ∀ (l : List (Fin P.length)), l.Nodup → (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a t iht =>
            intro hnd
            obtain ⟨hat, htnd⟩ := List.nodup_cons.mp hnd
            rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hat), iht htnd]
        have hto : idxList.toFinset = Finset.univ := by ext i; simp [idxList]
        rw [haux idxList (List.nodup_finRange P.length), hto]
      rw [hlist_eq_sum, hprod, hM_sum]
    have hres := hsum_list idxList
    rw [hP_sum, hS_sum] at hres
    simpa [R, C, ← Multiset.coe_add] using hres
  have hnd_all : (R.flatMap steps ++ C.flatMap cycleSteps).Nodup := by
    rw [← Multiset.coe_nodup, hbag_all, Multiset.nodup_add]
    refine ⟨Multiset.coe_nodup.mpr hP.2.1, (S.image fun z => s(x, z)).nodup,
      Multiset.disjoint_left.mpr fun {e} heP heS => ?_⟩
    have heS' : e ∈ S.image fun z => s(x, z) := Finset.mem_val.mp heS
    obtain ⟨z, _, rfl⟩ := mem_image.mp heS'
    have hadj : H.Adj x z := (hP.2.2 s(x, z)).mp (Multiset.mem_coe.mp heP)
    have : z ∈ nbr H x := (mem_nbr H).mpr hadj
    rw [hx_iso] at this; simp at this
  have hmem_all : ∀ e : Sym2 V, e ∈ R.flatMap steps ++ C.flatMap cycleSteps ↔ e ∈ (addStar H x S).edgeSet := by
    intro e
    rw [← Multiset.mem_coe, hbag_all, Multiset.mem_add, Multiset.mem_coe, hP.2.2 e, Finset.mem_val, mem_image]
    rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [mem_edgeSet, addStar, addEdges]
    constructor
    · rintro (hH | ⟨z, hzS, hEq⟩)
      · exact Or.inl hH
      · right; refine ⟨?_, z, hzS, hEq.symm⟩
        rintro rfl; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hxS ((h1.trans h2.symm) ▸ hzS)
        · exact hxS ((h1.trans h2.symm) ▸ hzS)
    · rintro (hH | ⟨_, z, hzS, hEq⟩)
      · exact Or.inl hH
      · exact Or.inr ⟨z, hzS, hEq.symm⟩
  refine ⟨R, C, ⟨fun p hp => ?_, fun c hc => ?_, hnd_all, hmem_all⟩, fun c hc => ?_, hlen_RC, hlen_C⟩
  · have hpe : ∀ e ∈ steps p, e ∈ (addStar H x S).edgeSet := fun e he =>
      (hmem_all e).mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, he⟩))
    obtain ⟨i, _, hpi⟩ := List.mem_flatMap.mp hp
    have hsp := hP.1 _ (List.getElem_mem i.isLt)
    dsimp only [pathOf] at hpi
    split_ifs at hpi
    · simp at hpi
    · have hEq := List.mem_singleton.mp hpi; subst hEq
      have hlen_i : 2 ≤ P[i].length := hsp.1
      exact ⟨by simp only [List.length_cons]; omega, List.nodup_cons.mpr ⟨hx_not_p i, hsp.2.1⟩, hpe⟩
    · have hEq := List.mem_singleton.mp hpi; subst hEq
      have hlen_i : 2 ≤ P[i].length := hsp.1
      exact ⟨by simp only [List.length_append, List.length_singleton]; omega,
        List.nodup_append.mpr ⟨hsp.2.1, List.nodup_singleton x, fun u hu v hv hEq => by
          rw [List.mem_singleton.mp hv] at hEq; exact hx_not_p i (hEq ▸ hu)⟩, hpe⟩
    · have hEq := List.mem_singleton.mp hpi; subst hEq; exact ⟨hsp.1, hsp.2.1, hpe⟩
  · have hce : ∀ e ∈ cycleSteps c, e ∈ (addStar H x S).edgeSet := fun e he =>
      (hmem_all e).mp (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, he⟩))
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    have hsp := hP.1 _ (List.getElem_mem i.isLt)
    dsimp only [cycOf] at hci
    split_ifs at hci
    · have hEq := List.mem_singleton.mp hci; subst hEq
      have hlen_i : 2 ≤ P[i].length := hsp.1
      exact ⟨by simp only [List.length_cons]; omega, List.nodup_cons.mpr ⟨hx_not_p i, hsp.2.1⟩, hce⟩
    · simp at hci
  · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    dsimp only [cycOf] at hci; split_ifs at hci
    · have hEq := List.mem_singleton.mp hci; subst hEq; exact List.mem_cons_self
    · simp at hci

/-- Odd-leaf double-mark avoidance at isolated `x`: for odd `|Z| ≤ 9` and `u ≠ v`, there exists
    `y ∈ {u, v}` such that adding `x (insert y Z)` creates at most `|Z| / 2 ≤ 4` cycles through `x`! -/
private lemma isolated_star_avoid_double_odd_5_8 {H : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition H P) {x u v : V} {Z : Finset V}
    (hx_iso : nbr H x = ∅) (hZ_odd : Z.card % 2 = 1) (hZ_le9 : Z.card ≤ 9) (huv : u ≠ v)
    (hxZ : x ∉ Z) (hux : u ≠ x) (hvx : v ≠ x) (huZ : u ∉ Z) (hvZ : v ∉ Z)
    (hZ_ends : ∀ z ∈ Z, 0 < ends P z) (hu_end : 0 < ends P u) (hv_end : 0 < ends P v) :
    ∃ y : V, (y = u ∨ y = v) ∧ ∃ R C : List (List V),
      Mixed (addStar H x (insert y Z)) R C ∧ Common x C ∧
      R.length + C.length = P.length ∧ C.length ≤ 4 := by
  have hne_all : ∀ p ∈ P, p ≠ [] := fun p hp => List.ne_nil_of_length_pos (by have := (hP.1 p hp).1; omega)
  have hne : ∀ i : Fin P.length, P[i] ≠ [] := fun i => hne_all _ (List.getElem_mem i.isLt)
  let sideV : Fin P.length × Bool → V := fun a =>
    if a.2 then (P[a.1]).getLast (hne a.1) else (P[a.1]).head (hne a.1)
  have hex_side : ∀ w : V, 0 < ends P w → ∃ a : Fin P.length × Bool, sideV a = w := by
    intro w hw
    obtain ⟨i, hor⟩ := exists_path_end_of_ends_pos_5_8 hne_all hw
    rcases hor with hhd | hlt
    · exact ⟨(i, false), by simpa [sideV] using hhd⟩
    · exact ⟨(i, true), by simpa [sideV] using hlt⟩
  choose f hf using fun z (hz : z ∈ Z) => hex_side z (hZ_ends z hz)
  let M0 : Finset (Fin P.length × Bool) := Z.attach.image fun z => f z.1 z.2
  have hf_val : ∀ a ∈ M0, sideV a ∈ Z := fun a ha => by
    obtain ⟨z, _, rfl⟩ := mem_image.mp ha; rw [hf z.1 z.2]; exact z.2
  have hM0_inj : ∀ a ∈ M0, ∀ b ∈ M0, sideV a = sideV b → a = b := fun a ha b hb hEq => by
    obtain ⟨z1, _, rfl⟩ := mem_image.mp ha
    obtain ⟨z2, _, rfl⟩ := mem_image.mp hb
    rw [hf z1.1 z1.2, hf z2.1 z2.2] at hEq
    have : z1 = z2 := Subtype.ext hEq; rw [this]
  have hM0_img : M0.image sideV = Z := by
    ext z; simp only [mem_image, M0]
    constructor
    · rintro ⟨a, ⟨z', _, rfl⟩, rfl⟩; rw [hf z'.1 z'.2]; exact z'.2
    · intro hz; exact ⟨f z hz, ⟨⟨z, hz⟩, mem_attach _ _, rfl⟩, hf z hz⟩
  have hM0_card : M0.card = Z.card := by
    rw [← hM0_img, Finset.card_image_of_injOn (fun a ha b hb h => hM0_inj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) h)]
  let D0 := (Finset.univ : Finset (Fin P.length)).filter fun i => (i, false) ∈ M0 ∧ (i, true) ∈ M0
  let S0 := (Finset.univ : Finset (Fin P.length)).filter fun i =>
    ((i, false) ∈ M0 ∧ (i, true) ∉ M0) ∨ ((i, false) ∉ M0 ∧ (i, true) ∈ M0)
  have hM0_cnt : M0.card = 2 * D0.card + S0.card := by
    have hsum : M0.card = ∑ i : Fin P.length, ((if (i, false) ∈ M0 then 1 else 0) + (if (i, true) ∈ M0 then 1 else 0)) := by
      have h1 : ∀ i : Fin P.length,
          ((if (i, false) ∈ M0 then 1 else 0) + (if (i, true) ∈ M0 then 1 else 0)) =
          ∑ b : Bool, if (i, b) ∈ M0 then 1 else 0 := fun i => by rw [Fintype.sum_bool, add_comm]
      simp_rw [h1]; rw [← Fintype.sum_prod_type', Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    have hsplit : ∑ i : Fin P.length, ((if (i, false) ∈ M0 then 1 else 0) + (if (i, true) ∈ M0 then 1 else 0)) =
        ∑ i : Fin P.length, ((if (i, false) ∈ M0 ∧ (i, true) ∈ M0 then 2 else 0) +
          (if ((i, false) ∈ M0 ∧ (i, true) ∉ M0) ∨ ((i, false) ∉ M0 ∧ (i, true) ∈ M0) then 1 else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : (i, false) ∈ M0 <;> by_cases h2 : (i, true) ∈ M0 <;> simp [h1, h2]
    rw [hsum, hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
    simp [D0, S0, mul_comm]
  let k := Z.card / 2
  have hk_le4 : k ≤ 4 := by omega
  have hZ_eq_2k1 : M0.card = 2 * k + 1 := by omega
  have hex_y : ∃ (y : V) (ay : Fin P.length × Bool), (y = u ∨ y = v) ∧ sideV ay = y ∧
      ((Finset.univ : Finset (Fin P.length)).filter fun i =>
        (i, false) ∈ insert ay M0 ∧ (i, true) ∈ insert ay M0).card ≤ 4 := by
    by_cases hD0_k : D0.card = k
    · have hS0_1 : S0.card = 1 := by omega
      obtain ⟨i0, hS0_eq⟩ := Finset.card_eq_one.mp hS0_1
      let w0 := if (i0, false) ∈ M0 then sideV (i0, true) else sideV (i0, false)
      obtain ⟨y, hyuv, hy_ne_w0, hy_end⟩ : ∃ y, (y = u ∨ y = v) ∧ y ≠ w0 ∧ 0 < ends P y := by
        by_cases hu0 : u = w0
        · exact ⟨v, Or.inr rfl, fun h => huv (hu0.trans h.symm), hv_end⟩
        · exact ⟨u, Or.inl rfl, hu0, hu_end⟩
      obtain ⟨ay, hay⟩ := hex_side y hy_end
      have hay_notM0 : ay ∉ M0 := fun h => by
        have hyZ : y ∈ Z := hay ▸ hf_val ay h
        rcases hyuv with rfl | rfl; exact huZ hyZ; exact hvZ hyZ
      refine ⟨y, ay, hyuv, hay, (card_le_card (t := D0) fun i hi => ?_).trans (by omega)⟩
      obtain ⟨_, hL, hR⟩ := mem_filter.mp hi
      simp only [mem_insert] at hL hR
      refine mem_filter.mpr ⟨mem_univ i, ?_⟩
      rcases hL with h1 | h1 <;> rcases hR with h2 | h2
      · have : false = true := congrArg Prod.snd (h1.trans h2.symm); simp at this
      · have hi_in_S0 : i ∈ S0 := mem_filter.mpr ⟨mem_univ i, Or.inr ⟨fun h => hay_notM0 (h1 ▸ h), h2⟩⟩
        have hii0 : i = i0 := mem_singleton.mp (hS0_eq ▸ hi_in_S0)
        subst hii0
        have hnotL : (i, false) ∉ M0 := fun h => hay_notM0 (h1 ▸ h)
        have : y = w0 := by dsimp only [w0]; rw [if_neg hnotL, h1, hay]
        exact (hy_ne_w0 this).elim
      · have hi_in_S0 : i ∈ S0 := mem_filter.mpr ⟨mem_univ i, Or.inl ⟨h1, fun h => hay_notM0 (h2 ▸ h)⟩⟩
        have hii0 : i = i0 := mem_singleton.mp (hS0_eq ▸ hi_in_S0)
        subst hii0
        have : y = w0 := by dsimp only [w0]; rw [if_pos h1, h2, hay]
        exact (hy_ne_w0 this).elim
      · exact ⟨h1, h2⟩
    · obtain ⟨au, hau⟩ := hex_side u hu_end
      refine ⟨u, au, Or.inl rfl, hau, ?_⟩
      have hsub : ((Finset.univ : Finset (Fin P.length)).filter fun i =>
          (i, false) ∈ insert au M0 ∧ (i, true) ∈ insert au M0) ⊆ insert au.1 D0 := by
        intro i hi; obtain ⟨_, hL, hR⟩ := mem_filter.mp hi
        simp only [mem_insert] at hL hR ⊢
        rcases hL with h1 | h1
        · left; exact congrArg Prod.fst h1
        · rcases hR with h2 | h2
          · left; exact congrArg Prod.fst h2
          · right; exact mem_filter.mpr ⟨mem_univ i, h1, h2⟩
      have hle := (card_le_card hsub).trans (Finset.card_insert_le au.1 D0)
      omega
  obtain ⟨y, ay, hyuv, hay, hD1_le4⟩ := hex_y
  have hyZ : y ∉ Z := by rcases hyuv with rfl | rfl; exact huZ; exact hvZ
  have hyx : y ≠ x := by rcases hyuv with rfl | rfl; exact hux; exact hvx
  have hM1_inj : ∀ a ∈ insert ay M0, ∀ b ∈ insert ay M0, sideV a = sideV b → a = b := by
    intro a ha b hb hEq
    rcases mem_insert.mp ha with rfl | ha0 <;> rcases mem_insert.mp hb with rfl | hb0
    · rfl
    · exact (hyZ (hay ▸ hEq ▸ hf_val b hb0)).elim
    · exact (hyZ (hay ▸ hEq.symm ▸ hf_val a ha0)).elim
    · exact hM0_inj a ha0 b hb0 hEq
  have hM1_img : (insert ay M0).image sideV = insert y Z := by
    rw [Finset.image_insert, hay, hM0_img]
  obtain ⟨R, C, hm, hcom, hlen, hClen⟩ :=
    isolated_star_from_sides_5_8 hP hx_iso (by simp [hyx.symm, hxZ]) (insert ay M0) hM1_inj hM1_img
  exact ⟨y, hyuv, R, C, hm, hcom, hlen, hClen.trans_le hD1_le4⟩

/-- **Cost-1 `h_x = 1` Restoration (`D ≤ 16`, `|Z| ≤ 15`):**
    Deleting `x` with `≤ 15` even leaves `Z` and `1` odd neighbour `w` restores at cost `1` via
    `star` (`q ≤ 7`) + `edge_le7_cycles` on `[w, x]`! -/
theorem restore_h1_le16 {G : SimpleGraph V} {x w : V} {Z : Finset V}
    (hZ_le15 : Z.card ≤ 15) (hxZ : x ∉ Z) (hwZ : w ∉ Z) (hwx : w ≠ x)
    (hnbr : nbr G x = insert w Z)
    (hZ_odd : ∀ z ∈ Z, (nbr (restrictGraph G {x}ᶜ) z).card % 2 = 1) :
    Lift (restrictGraph G {x}ᶜ) G 1 := by
  let H := restrictGraph G {x}ᶜ
  intro P0 hP0
  have hx_iso : nbr H x = ∅ := nbr_delete_vertex_self G x
  have hfresh : FreshStar H x Z := ⟨hxZ, fun z _ hH => mem_compl.mp hH.2.1 (mem_singleton_self x)⟩
  have hends : ∀ v ∈ nbr H x ∪ Z, 0 < ends P0 v := fun v hv => by
    rw [hx_iso, empty_union] at hv; exact deg_odd_imp_ends_pos hP0 (hZ_odd v hv)
  obtain ⟨R, C, hm, hcom, hlen, hCle, _⟩ := star hP0 hfresh hends
  have hno_wx : ¬ (addStar H x Z).Adj w x := by
    rintro (hH | ⟨_, z, hzZ, hEq⟩)
    · exact mem_compl.mp hH.2.2 (mem_singleton_self x)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwx h1; exact hwZ (by rw [h1]; exact hzZ)
  have hG_iff : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ (addStar H x Z).edgeSet ∨ e ∈ steps [w, x] := by
    intro e; rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [mem_edgeSet, addStar, addEdges, H, restrictGraph, mem_compl, mem_singleton,
      steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · intro hG
      by_cases ha : a = x
      · subst ha
        have hb : b ∈ insert w Z := hnbr ▸ (mem_nbr G).mpr hG
        rcases mem_insert.mp hb with rfl | hbZ; exact Or.inr Sym2.eq_swap; exact Or.inl (Or.inr ⟨hG.ne, b, hbZ, rfl⟩)
      · by_cases hb : b = x
        · subst hb
          have ha' : a ∈ insert w Z := hnbr ▸ (mem_nbr G).mpr hG.symm
          rcases mem_insert.mp ha' with rfl | haZ; exact Or.inr rfl; exact Or.inl (Or.inr ⟨hG.ne, a, haZ, Sym2.eq_swap⟩)
        · exact Or.inl (Or.inl ⟨hG, ha, hb⟩)
    · rintro ((⟨hG, _, _⟩ | ⟨_, z, hzZ, hEq⟩) | hEq)
      · exact hG
      · have hGz : G.Adj x z := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_of_mem hzZ)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGz; exact hGz.symm
      · have hGw : G.Adj x w := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_self w Z)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGw.symm; exact hGw
  have hpnd : ([w, x] : List V).Nodup := by simp [hwx]
  have hdisj : ∀ e ∈ steps [w, x], e ∉ (addStar H x Z).edgeSet := fun e he => by
    simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he
    subst he; exact hno_wx
  have hpatch : Patch [w, x] C := patch_of_mixed hm (by simp) hpnd hdisj
  have hcov : PathCover (bag [w, x] C) (C.length + 1) := edge_le7_cycles hpatch hcom (by omega)
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_pathCover hm hpnd hcov hdisj hG_iff
  exact ⟨P, hP, by omega⟩

/-- **Cost-1 `h_x = 2` Nonedge Restoration (`D ≤ 14`, `|Z| ≤ 12`):**
    `H = addEdges (restrictGraph G {x}ᶜ) {s(u, v)}` restores at cost `1` via `subdivide_edge_on_decomp`
    + `star` (`q ≤ 6 ≤ 9`) + `packet9`! -/
theorem restore_hx2_nonedge_le12 {G : SimpleGraph V} {x u v : V} {Z : Finset V}
    (hZ_le12 : Z.card ≤ 12) (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x)
    (hxZ : x ∉ Z) (huZ : u ∉ Z) (hvZ : v ∉ Z)
    (hnbr : nbr G x = insert u (insert v Z))
    (hno_uv : ¬ G.Adj u v)
    (hodd : let H := addEdges (restrictGraph G {x}ᶜ) {s(u, v)}
      (nbr H u).card % 2 = 1 ∧ (nbr H v).card % 2 = 1 ∧ ∀ z ∈ Z, (nbr H z).card % 2 = 1) :
    Lift (addEdges (restrictGraph G {x}ᶜ) {s(u, v)}) G 1 := by
  let H := addEdges (restrictGraph G {x}ᶜ) {s(u, v)}
  intro P0 hP0
  have hx_iso : nbr H x = ∅ := by
    ext y; simp only [H, addEdges, restrictGraph, mem_nbr, mem_compl, mem_singleton, Set.mem_singleton_iff,
      notMem_empty, iff_false, not_or, not_and]
    refine ⟨fun _ h => (h trivial).elim, fun _ hEq => ?_⟩
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hux rfl; exact hvx rfl
  obtain ⟨P1, hP1, hP1len, hP1ends⟩ := subdivide_edge_on_decomp hP0 (Or.inr ⟨huv, rfl⟩ : H.Adj u v) hx_iso
  let H1 := addEdges (deleteEdges H {s(u, v)}) {s(u, x), s(x, v)}
  have hH1_del : deleteEdges H {s(u, v)} = restrictGraph G {x}ᶜ := by
    ext a b; simp only [H, deleteEdges, addEdges, restrictGraph, Set.mem_singleton_iff, mem_compl, mem_singleton]
    constructor
    · rintro ⟨hG | ⟨_, hEq⟩, hne⟩; exact hG; exact (hne hEq).elim
    · intro hG; refine ⟨Or.inl hG, fun hEq => ?_⟩
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hno_uv hG.1; exact hno_uv hG.1.symm
  have hnbr_H1_x : nbr H1 x = {u, v} := by
    ext y; simp only [H1, hH1_del, addEdges, restrictGraph, mem_nbr, mem_compl, mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, mem_insert]
    constructor
    · rintro (⟨_, h, _⟩ | ⟨_, hEq | hEq⟩)
      · exact (h trivial).elim
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact (hux h1.symm).elim; exact Or.inl h2
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact (hvx h1.symm).elim
    · rintro (rfl | rfl)
      · exact Or.inr ⟨hux.symm, Or.inl Sym2.eq_swap⟩
      · exact Or.inr ⟨hvx.symm, Or.inr rfl⟩
  have hfresh : FreshStar H1 x Z := ⟨hxZ, fun z hz h1 => by
    have : z ∈ ({u, v} : Finset V) := hnbr_H1_x ▸ (mem_nbr H1).mpr h1
    simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact huZ hz; exact hvZ hz⟩
  have hends : ∀ y ∈ nbr H1 x ∪ Z, 0 < ends P1 y := fun y hy => by
    rw [hP1ends y]; rw [hnbr_H1_x] at hy
    rcases mem_union.mp hy with h1 | h2
    · simp only [mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl; exact deg_odd_imp_ends_pos hP0 hodd.1; exact deg_odd_imp_ends_pos hP0 hodd.2.1
    · exact deg_odd_imp_ends_pos hP0 (hodd.2.2 y h2)
  obtain ⟨R, C, hm, hcom, hlen, hCle, _⟩ := star hP1 hfresh hends
  have hEqG : addStar H1 x Z = G := by
    ext a b; simp only [addStar, H1, hH1_del, addEdges, restrictGraph, mem_compl, mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((⟨hG, _, _⟩ | ⟨_, hEq | hEq⟩) | ⟨_, z, hzZ, hEq⟩)
      · exact hG
      · have hGu : G.Adj x u := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_self u _)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGu.symm; exact hGu
      · have hGv : G.Adj x v := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_of_mem (mem_insert_self v _))
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGv; exact hGv.symm
      · have hGz : G.Adj x z := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_of_mem (mem_insert_of_mem hzZ))
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGz; exact hGz.symm
    · intro hG
      by_cases ha : a = x
      · subst ha
        have hb : b ∈ insert u (insert v Z) := hnbr ▸ (mem_nbr G).mpr hG
        simp only [mem_insert] at hb
        rcases hb with rfl | rfl | hbZ
        · exact Or.inl (Or.inr ⟨hux.symm, Or.inl Sym2.eq_swap⟩)
        · exact Or.inl (Or.inr ⟨hvx.symm, Or.inr rfl⟩)
        · exact Or.inr ⟨hG.ne, b, hbZ, rfl⟩
      · by_cases hb : b = x
        · subst hb
          have ha' : a ∈ insert u (insert v Z) := hnbr ▸ (mem_nbr G).mpr hG.symm
          simp only [mem_insert] at ha'
          rcases ha' with rfl | rfl | haZ
          · exact Or.inl (Or.inr ⟨hux, Or.inl rfl⟩)
          · exact Or.inl (Or.inr ⟨hvx, Or.inr Sym2.eq_swap⟩)
          · exact Or.inr ⟨hG.ne, a, haZ, Sym2.eq_swap⟩
        · exact Or.inl (Or.inl ⟨hG, ha, hb⟩)
  rw [hEqG] at hm
  have hcov : PathCover (cyclesBag C) (C.length + 1) := by
    by_cases hC0 : C = []
    · subst hC0; exact ⟨[], by simp, by simp, by simp [cyclesBag]⟩
    · have hpos : 1 ≤ C.length := by cases C with | nil => exact (hC0 rfl).elim | cons _ _ => simp
      have hcp : CyclePatch C := ⟨fun c hc => ⟨(hm.2.1 c hc).1, (hm.2.1 c hc).2.1⟩,
        Multiset.coe_nodup.mpr (List.nodup_append.mp hm.2.2.1).2.1⟩
      exact packet9 hcp hcom hpos (by omega)
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_cycleCover hm hcov
  exact ⟨P, hP, by omega⟩

/-- **Cost-1 `h_x = 2` Edge Restoration (`D ≤ 14`, `|Z| ≤ 12`):**
    `H = deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}` restores at cost `1` via `star` on
    `insert u Z` (`q ≤ 6`) + `path3_le6_cycles` on `[u, v, x]`! -/
theorem restore_hx2_edge_le12 {G : SimpleGraph V} {x u v : V} {Z : Finset V}
    (hZ_le12 : Z.card ≤ 12) (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x)
    (hxZ : x ∉ Z) (huZ : u ∉ Z) (hvZ : v ∉ Z)
    (hnbr : nbr G x = insert u (insert v Z))
    (hadj_uv : G.Adj u v)
    (hodd : let H := deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}
      (nbr H u).card % 2 = 1 ∧ ∀ z ∈ Z, (nbr H z).card % 2 = 1) :
    Lift (deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}) G 1 := by
  let H := deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}
  intro P0 hP0
  have hx_iso : nbr H x = ∅ := by ext y; simp [H, deleteEdges, restrictGraph, mem_nbr]
  have hfresh : FreshStar H x (insert u Z) := ⟨by simp [hux.symm, hxZ], fun z _ hH => mem_compl.mp hH.1.2.1 (mem_singleton_self x)⟩
  have hends : ∀ y ∈ nbr H x ∪ insert u Z, 0 < ends P0 y := fun y hy => by
    rw [hx_iso, empty_union] at hy
    rcases mem_insert.mp hy with rfl | hyZ
    · exact deg_odd_imp_ends_pos hP0 hodd.1
    · exact deg_odd_imp_ends_pos hP0 (hodd.2 y hyZ)
  obtain ⟨R, C, hm, hcom, hlen, hCle, _⟩ := star hP0 hfresh hends
  have hcard_uZ : (insert u Z).card ≤ 13 := by rw [card_insert_of_notMem huZ]; omega
  have hpnd : ([u, v, x] : List V).Nodup := by simp [huv, hux, hvx]
  have hdisj : ∀ e ∈ steps [u, v, x], e ∉ (addStar H x (insert u Z)).edgeSet := by
    intro e he h1; simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · rcases h1 with hH | ⟨_, z, _, hEq⟩
      · exact hH.2 rfl
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hux h1; exact hvx h2
    · rcases h1 with hH | ⟨_, z, hz, hEq⟩
      · exact mem_compl.mp hH.1.2.2 (mem_singleton_self x)
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hvx h1
        · rcases mem_insert.mp hz with rfl | hzZ; exact huv h1.symm; dsimp only at h1; exact hvZ (h1 ▸ hzZ)
  have hG_iff : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ (addStar H x (insert u Z)).edgeSet ∨ e ∈ steps [u, v, x] := by
    intro e; rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [mem_edgeSet, addStar, addEdges, H, deleteEdges, restrictGraph, mem_compl, mem_singleton,
      Set.mem_singleton_iff, steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · intro hG
      by_cases ha : a = x
      · subst ha
        have hb : b ∈ insert u (insert v Z) := hnbr ▸ (mem_nbr G).mpr hG
        simp only [mem_insert] at hb
        rcases hb with rfl | rfl | hbZ
        · exact Or.inl (Or.inr ⟨hG.ne, b, mem_insert_self _ _, rfl⟩)
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact Or.inl (Or.inr ⟨hG.ne, b, mem_insert_of_mem hbZ, rfl⟩)
      · by_cases hb : b = x
        · subst hb
          have ha' : a ∈ insert u (insert v Z) := hnbr ▸ (mem_nbr G).mpr hG.symm
          simp only [mem_insert] at ha'
          rcases ha' with rfl | rfl | haZ
          · exact Or.inl (Or.inr ⟨hG.ne, a, mem_insert_self _ _, Sym2.eq_swap⟩)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inr ⟨hG.ne, a, mem_insert_of_mem haZ, Sym2.eq_swap⟩)
        · by_cases huv_e : s(a, b) = s(u, v)
          · exact Or.inr (Or.inl huv_e)
          · exact Or.inl (Or.inl ⟨⟨hG, ha, hb⟩, huv_e⟩)
    · rintro ((⟨⟨hG, _, _⟩, _⟩ | ⟨_, z, hz, hEq⟩) | hEq | hEq)
      · exact hG
      · have hGz : G.Adj x z := (mem_nbr G).mp (hnbr.symm ▸ by
          rcases mem_insert.mp hz with rfl | hzZ; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_insert_of_mem hzZ))
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGz; exact hGz.symm
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj_uv; exact hadj_uv.symm
      · have hGv : G.Adj x v := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_of_mem (mem_insert_self v _))
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGv.symm; exact hGv
  have hpatch : Patch [u, v, x] C := patch_of_mixed hm (by simp) hpnd hdisj
  have hcov : PathCover (bag [u, v, x] C) (C.length + 1) := path3_le6_cycles hpatch hcom (by omega)
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_pathCover hm hpnd hcov hdisj hG_iff
  exact ⟨P, hP, by omega⟩

/-- **Cost-1 `h_x = 3` Nonedge Restoration (`D ≤ 12`, `|Z| ≤ 9`):**
    `H = addEdges (restrictGraph G {x}ᶜ) {s(u, v)}` restores at cost `1` via `subdivide_edge_on_decomp`
    + `star` (`q ≤ 4 ≤ 7`) + `edge_le7_cycles` on `[w, x]`! -/
theorem restore_hx3_nonedge_le9 {G : SimpleGraph V} {x u v w : V} {Z : Finset V}
    (hZ_le9 : Z.card ≤ 9) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hux : u ≠ x) (hvx : v ≠ x) (hwx : w ≠ x)
    (hxZ : x ∉ Z) (huZ : u ∉ Z) (hvZ : v ∉ Z) (hwZ : w ∉ Z)
    (hnbr : nbr G x = insert u (insert v (insert w Z)))
    (hno_uv : ¬ G.Adj u v)
    (hodd : let H := addEdges (restrictGraph G {x}ᶜ) {s(u, v)}
      (nbr H u).card % 2 = 1 ∧ (nbr H v).card % 2 = 1 ∧ ∀ z ∈ Z, (nbr H z).card % 2 = 1) :
    Lift (addEdges (restrictGraph G {x}ᶜ) {s(u, v)}) G 1 := by
  let H := addEdges (restrictGraph G {x}ᶜ) {s(u, v)}
  intro P0 hP0
  have hx_iso : nbr H x = ∅ := by
    ext y; simp only [H, addEdges, restrictGraph, mem_nbr, mem_compl, mem_singleton, Set.mem_singleton_iff,
      notMem_empty, iff_false, not_or, not_and]
    refine ⟨fun _ h => (h trivial).elim, fun _ hEq => ?_⟩
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hux rfl; exact hvx rfl
  obtain ⟨P1, hP1, hP1len, hP1ends⟩ := subdivide_edge_on_decomp hP0 (Or.inr ⟨huv, rfl⟩ : H.Adj u v) hx_iso
  let H1 := addEdges (deleteEdges H {s(u, v)}) {s(u, x), s(x, v)}
  have hH1_del : deleteEdges H {s(u, v)} = restrictGraph G {x}ᶜ := by
    ext a b; simp only [H, deleteEdges, addEdges, restrictGraph, Set.mem_singleton_iff, mem_compl, mem_singleton]
    constructor
    · rintro ⟨hG | ⟨_, hEq⟩, hne⟩; exact hG; exact (hne hEq).elim
    · intro hG; refine ⟨Or.inl hG, fun hEq => ?_⟩
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hno_uv hG.1; exact hno_uv hG.1.symm
  have hnbr_H1_x : nbr H1 x = {u, v} := by
    ext y; simp only [H1, hH1_del, addEdges, restrictGraph, mem_nbr, mem_compl, mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, mem_insert]
    constructor
    · rintro (⟨_, h, _⟩ | ⟨_, hEq | hEq⟩)
      · exact (h trivial).elim
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact (hux h1.symm).elim; exact Or.inl h2
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact (hvx h1.symm).elim
    · rintro (rfl | rfl)
      · exact Or.inr ⟨hux.symm, Or.inl Sym2.eq_swap⟩
      · exact Or.inr ⟨hvx.symm, Or.inr rfl⟩
  have hfresh : FreshStar H1 x Z := ⟨hxZ, fun z hz h1 => by
    have : z ∈ ({u, v} : Finset V) := hnbr_H1_x ▸ (mem_nbr H1).mpr h1
    simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl; exact huZ hz; exact hvZ hz⟩
  have hends : ∀ y ∈ nbr H1 x ∪ Z, 0 < ends P1 y := fun y hy => by
    rw [hP1ends y]; rw [hnbr_H1_x] at hy
    rcases mem_union.mp hy with h1 | h2
    · simp only [mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl; exact deg_odd_imp_ends_pos hP0 hodd.1; exact deg_odd_imp_ends_pos hP0 hodd.2.1
    · exact deg_odd_imp_ends_pos hP0 (hodd.2.2 y h2)
  obtain ⟨R, C, hm, hcom, hlen, hCle, _⟩ := star hP1 hfresh hends
  have hno_wx : ¬ (addStar H1 x Z).Adj w x := by
    rintro (h1 | ⟨_, z, hzZ, hEq⟩)
    · have : w ∈ ({u, v} : Finset V) := hnbr_H1_x ▸ (mem_nbr H1).mpr h1.symm
      simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact huw h.symm; exact hvw h.symm
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwx h1; exact hwZ (by rw [h1]; exact hzZ)
  have hG_iff : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ (addStar H1 x Z).edgeSet ∨ e ∈ steps [w, x] := by
    intro e; rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [mem_edgeSet, addStar, H1, hH1_del, addEdges, restrictGraph, mem_compl, mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · intro hG
      by_cases ha : a = x
      · subst ha
        have hb : b ∈ insert u (insert v (insert w Z)) := hnbr ▸ (mem_nbr G).mpr hG
        simp only [mem_insert] at hb
        rcases hb with rfl | rfl | rfl | hbZ
        · exact Or.inl (Or.inl (Or.inr ⟨hux.symm, Or.inl Sym2.eq_swap⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hvx.symm, Or.inr rfl⟩))
        · exact Or.inr Sym2.eq_swap
        · exact Or.inl (Or.inr ⟨hG.ne, b, hbZ, rfl⟩)
      · by_cases hb : b = x
        · subst hb
          have ha' : a ∈ insert u (insert v (insert w Z)) := hnbr ▸ (mem_nbr G).mpr hG.symm
          simp only [mem_insert] at ha'
          rcases ha' with rfl | rfl | rfl | haZ
          · exact Or.inl (Or.inl (Or.inr ⟨hux, Or.inl rfl⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hvx, Or.inr Sym2.eq_swap⟩))
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨hG.ne, a, haZ, Sym2.eq_swap⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨hG, ha, hb⟩))
    · rintro (((⟨hG, _, _⟩ | ⟨_, hEq | hEq⟩) | ⟨_, z, hzZ, hEq⟩) | hEq)
      · exact hG
      · have hGu : G.Adj x u := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_self u _)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGu.symm; exact hGu
      · have hGv : G.Adj x v := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_of_mem (mem_insert_self v _))
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGv; exact hGv.symm
      · have hGz : G.Adj x z := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hzZ)))
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGz; exact hGz.symm
      · have hGw : G.Adj x w := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w Z)))
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGw.symm; exact hGw
  have hpnd : ([w, x] : List V).Nodup := by simp [hwx]
  have hdisj : ∀ e ∈ steps [w, x], e ∉ (addStar H1 x Z).edgeSet := fun e he => by
    simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he
    subst he; exact hno_wx
  have hpatch : Patch [w, x] C := patch_of_mixed hm (by simp) hpnd hdisj
  have hcov : PathCover (bag [w, x] C) (C.length + 1) := edge_le7_cycles hpatch hcom (by omega)
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_pathCover hm hpnd hcov hdisj hG_iff
  exact ⟨P, hP, by omega⟩

/-- **Cost-1 `h_x = 3` Triangle Restoration (`D ∈ {10, 12}`, odd `|Z| ≤ 9`):**
    `H = deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}` restores at cost `1` via
    `isolated_star_avoid_double_odd_5_8` (`q ≤ 4`) + `path4_le4_cycles` on `[y, y', x, w]`! -/
theorem restore_hx3_triangle_le9 {G : SimpleGraph V} {x u v w : V} {Z : Finset V}
    (hZ_odd : Z.card % 2 = 1) (hZ_le9 : Z.card ≤ 9)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hux : u ≠ x) (hvx : v ≠ x) (hwx : w ≠ x)
    (hxZ : x ∉ Z) (huZ : u ∉ Z) (hvZ : v ∉ Z) (hwZ : w ∉ Z)
    (hnbr : nbr G x = insert u (insert v (insert w Z)))
    (hadj_uv : G.Adj u v)
    (hodd : let H := deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}
      (nbr H u).card % 2 = 1 ∧ (nbr H v).card % 2 = 1 ∧ ∀ z ∈ Z, (nbr H z).card % 2 = 1) :
    Lift (deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}) G 1 := by
  let H := deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}
  intro P0 hP0
  have hx_iso : nbr H x = ∅ := by ext y; simp [H, deleteEdges, restrictGraph, mem_nbr]
  obtain ⟨y, hyuv, R, C, hm, hcom, hlen, hCle⟩ :=
    isolated_star_avoid_double_odd_5_8 hP0 hx_iso hZ_odd hZ_le9 huv hxZ hux hvx huZ hvZ
      (fun z hz => deg_odd_imp_ends_pos hP0 (hodd.2.2 z hz))
      (deg_odd_imp_ends_pos hP0 hodd.1) (deg_odd_imp_ends_pos hP0 hodd.2.1)
  let y' : V := if y = u then v else u
  have hyy' : y ≠ y' := by rcases hyuv with rfl | rfl; simp [y', huv]; simp [y', huv.symm]
  have hy'w : y' ≠ w := by rcases hyuv with rfl | rfl; simp [y', hvw]; simp [y', huv.symm, huw]
  have hyw : y ≠ w := by rcases hyuv with rfl | rfl; exact huw; exact hvw
  have hyx : y ≠ x := by rcases hyuv with rfl | rfl; exact hux; exact hvx
  have hy'x : y' ≠ x := by rcases hyuv with rfl | rfl; simp [y', hvx]; simp [y', huv.symm, hux]
  have hy'Z : y' ∉ Z := by rcases hyuv with rfl | rfl; simp [y', hvZ]; simp [y', huv.symm, huZ]
  have hsy : s(y, y') = s(u, v) := by
    rcases hyuv with rfl | rfl; simp [y']; simp [y', huv.symm, Sym2.eq_swap]
  have hpnd : ([y, y', x, w] : List V).Nodup := by
    simp [hyy', hyx, hyw, hy'x, hy'w, hwx.symm]
  have hdisj : ∀ e ∈ steps [y, y', x, w], e ∉ (addStar H x (insert y Z)).edgeSet := by
    intro e he h1
    simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl
    · rcases h1 with hH | ⟨_, z, _, hEq⟩
      · exact hH.2 (by simpa using hsy)
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hyx h1; exact hy'x h2
    · rcases h1 with hH | ⟨_, z, hz, hEq⟩
      · exact mem_compl.mp hH.1.2.2 (mem_singleton_self x)
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hy'x h1
        · rcases mem_insert.mp hz with rfl | hzZ; exact hyy' h1.symm; dsimp only at h1; exact hy'Z (h1 ▸ hzZ)
    · rcases h1 with hH | ⟨_, z, hz, hEq⟩
      · exact mem_compl.mp hH.1.2.1 (mem_singleton_self x)
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rcases mem_insert.mp hz with h | hzZ; exact hyw h.symm; exact hwZ hzZ
        · rcases mem_insert.mp hz with h | hzZ; exact hyx h.symm; exact hxZ hzZ
  have hG_iff : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ (addStar H x (insert y Z)).edgeSet ∨ e ∈ steps [y, y', x, w] := by
    intro e; rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [mem_edgeSet, addStar, addEdges, H, deleteEdges, restrictGraph, mem_compl, mem_singleton,
      Set.mem_singleton_iff, steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · intro hG
      by_cases ha : a = x
      · subst ha
        have hb : b ∈ insert u (insert v (insert w Z)) := hnbr ▸ (mem_nbr G).mpr hG
        simp only [mem_insert] at hb
        have hor : b = y ∨ b = y' ∨ b = w ∨ b ∈ Z := by
          rcases hyuv with rfl | rfl <;> (simp only [y', ite_true, ite_false, huv.symm]; tauto)
        rcases hor with rfl | rfl | rfl | hbZ
        · exact Or.inl (Or.inr ⟨hG.ne, b, mem_insert_self _ _, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl (Or.inr ⟨hG.ne, b, mem_insert_of_mem hbZ, rfl⟩)
      · by_cases hb : b = x
        · subst hb
          have ha' : a ∈ insert u (insert v (insert w Z)) := hnbr ▸ (mem_nbr G).mpr hG.symm
          simp only [mem_insert] at ha'
          have hor : a = y ∨ a = y' ∨ a = w ∨ a ∈ Z := by
            rcases hyuv with rfl | rfl <;> (simp only [y', ite_true, ite_false, huv.symm]; tauto)
          rcases hor with rfl | rfl | rfl | haZ
          · exact Or.inl (Or.inr ⟨hG.ne, a, mem_insert_self _ _, Sym2.eq_swap⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
          · exact Or.inl (Or.inr ⟨hG.ne, a, mem_insert_of_mem haZ, Sym2.eq_swap⟩)
        · by_cases huv_e : s(a, b) = s(u, v)
          · exact Or.inr (Or.inl (huv_e.trans hsy.symm))
          · exact Or.inl (Or.inl ⟨⟨hG, ha, hb⟩, huv_e⟩)
    · rintro ((⟨⟨hG, _, _⟩, _⟩ | ⟨_, z, hz, hEq⟩) | hEq | hEq | hEq)
      · exact hG
      · have hGz : G.Adj x z := (mem_nbr G).mp (hnbr.symm ▸ by
          rcases mem_insert.mp hz with rfl | hzZ
          · rcases hyuv with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hzZ)))
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGz; exact hGz.symm
      · have hEq' := hEq.trans hsy; rw [Sym2.eq_iff] at hEq'
        rcases hEq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj_uv; exact hadj_uv.symm
      · have hGy' : G.Adj x y' := (mem_nbr G).mp (hnbr.symm ▸ by
          rcases hyuv with rfl | rfl
          · simp only [y', ite_true]; exact mem_insert_of_mem (mem_insert_self _ _)
          · simp only [y', huv.symm, ite_false]; exact mem_insert_self _ _)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGy'.symm; exact hGy'
      · have hGw : G.Adj x w := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self w Z)))
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGw; exact hGw.symm
  have hpatch : Patch [y, y', x, w] C := patch_of_mixed hm (by simp) hpnd hdisj
  have hcov : PathCover (bag [y, y', x, w] C) (C.length + 1) :=
    path4_le4_cycles hpatch (Or.inr hcom) hCle
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_pathCover hm hpnd hcov hdisj hG_iff
  exact ⟨P, hP, by omega⟩

/-- **Stage 2 Degree Cut `h = 0` (`D ∈ {10, 12, 14, 16, 18}`):**
    Delete star at pure even vertex `x`, `K3 = 0`, cost `1` (`star_batch9_lift`), drop `10 + D ≥ 20 > 16`! -/
private lemma red_theta5_8_h0 {G : SimpleGraph V}
    (hK3G : K3ComponentCount G = 0)
    {x : V} (hxE : x ∈ evenActive G) (hd10 : 10 ≤ (nbr G x).card) (hd18 : (nbr G x).card ≤ 18)
    (hh0 : (nbr G x \ evenNbr G x).card = 0) :
    ReductionTheta5_8 G := by
  let Z := evenNbr G x
  have hZsub : Z ⊆ nbr G x := filter_subset _ _
  have hZeq : Z = nbr G x := by
    have h1 := Finset.card_sdiff_of_subset hZsub
    rw [hh0] at h1
    exact Finset.eq_of_subset_of_card_le hZsub (by omega)
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2
  have hXodd : ∀ y ∈ nbr G x, y ∉ Z → (nbr G y).card % 2 = 1 := fun y hy hyZ => (hyZ (hZeq ▸ hy)).elim
  let H := deleteStar G x Z
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then 0 else if v ∈ Z then (nbr G v).card - 1 else (nbr G v).card := fun v => by
    rw [card_nbr_deleteStar hZsub v, hZeq, Nat.sub_self]
  have hK3H : K3ComponentCount H = 0 := by
    refine k3_zero_of_no_deg2_bad_5_8 hK3G (insert x Z) (fun u hu => ?_) (fun v hv => ?_)
    · rcases mem_insert.mp hu with rfl | huZ
      · rw [hdegH u, if_pos rfl]; omega
      · rw [hdegH u, if_neg (fun h : u = x => hxZ (h ▸ huZ)), if_pos huZ]
        have := hZeven u huZ; omega
    · simp only [mem_insert, not_or] at hv
      ext w; simp only [H, deleteStar, deleteEdges, mem_nbr]
      refine ⟨fun h => h.1, fun hG => ⟨hG, fun ⟨z, _, hEq⟩ => ?_⟩⟩
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv.1 h1
      · exact hv.2 (by rw [hZeq]; exact (mem_nbr G).mpr (by rw [← h2]; exact hG.symm))
  have hv_drop : (∑ v : V, vWeightT5_8 (nbr H v).card) + (10 + (Z.card : ℤ)) ≤
      ∑ v : V, vWeightT5_8 (nbr G v).card := by
    let d : V → ℤ := fun v => if v = x then 10 else if v ∈ Z then 1 else 0
    have hd_sum : ∑ v : V, d v = 10 + (Z.card : ℤ) := by
      have hsp : ∑ v : V, d v = (∑ v : V, if v = x then (10 : ℤ) else 0) + (∑ v : V, if v ∈ Z then (1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvx : v = x; · subst hvx; simp [d, hxZ]
        · by_cases hvZ : v ∈ Z <;> simp [d, hvx, hvZ]
      rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hd_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hdegH v]
    by_cases hvx : v = x
    · subst hvx; simp only [d, ite_true, vWeightT5_8_zero, zero_add]
      have := mem_evenActive_iff_bs.mp hxE; rw [vWeightT5_8_even_pos this.1 this.2]
    · by_cases hvZ : v ∈ Z
      · simp only [d, hvx, hvZ, ite_false, ite_true]
        exact le_of_eq (vWeightT5_8_even_sub_one (hZeven v hvZ).1 (hZeven v hvZ).2)
      · simp only [d, hvx, hvZ, ite_false, add_zero, le_refl]
  have hZcard_ge10 : 10 ≤ Z.card := by rw [hZeq]; exact hd10
  have hZcard_le18 : Z.card ≤ 18 := by rw [hZeq]; exact hd18
  have hcost1 : (Z.card / 2 + 8) / 9 = 1 := by omega
  have h1 := scoreTheta5_8_eq_vWeight H; have h2 := scoreTheta5_8_eq_vWeight G
  rw [hK3H, Nat.cast_zero, mul_zero, add_zero] at h1
  rw [hK3G, Nat.cast_zero, mul_zero, add_zero] at h2
  exact ⟨V, inferInstance, H, 1, Or.inl (by omega), by omega,
    hcost1 ▸ star_batch9_lift hZsub hZeven hXodd⟩

/-- **Stage 2 Degree Cut `h = 1` (`D ∈ {10, 12, 14, 16}`):**
    Delete vertex `x`, `K3 = 0` by triangle-bridge exclusion, cost `1` (`restore_h1_le16`),
    drop `≥ 10 + (D - 1) - 1 = D + 8 ≥ 18 > 16`! -/
private lemma red_theta5_8_h1 {G : SimpleGraph V}
    (hK3G : K3ComponentCount G = 0) (hnobr : ¬ HasTriangleBridge5_8 G)
    {x : V} (hxE : x ∈ evenActive G) (hd10 : 10 ≤ (nbr G x).card) (hd16 : (nbr G x).card ≤ 16)
    (hh1 : (nbr G x \ evenNbr G x).card = 1) :
    ReductionTheta5_8 G := by
  let Z := evenNbr G x
  let Ox := nbr G x \ Z
  have hZsub : Z ⊆ nbr G x := filter_subset _ _
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2
  have hOx1 : Ox.card = 1 := hh1
  obtain ⟨w, hOx_eq⟩ := Finset.card_eq_one.mp hOx1
  have hwOx : w ∈ Ox := hOx_eq ▸ mem_singleton_self w
  have hw_nbr : w ∈ nbr G x := (mem_sdiff.mp hwOx).1
  have hwZ : w ∉ Z := (mem_sdiff.mp hwOx).2
  have hwx : w ≠ x := ((mem_nbr G).mp hw_nbr).ne.symm
  have hnbr_eq : nbr G x = insert w Z := by
    have h1 := (Finset.union_sdiff_of_subset hZsub).symm
    change nbr G x = Z ∪ Ox at h1
    rw [h1, hOx_eq, Finset.union_comm, Finset.singleton_union]
  have hw_odd : (nbr G w).card % 2 = 1 := by
    have hpos : 0 < (nbr G w).card := card_pos.mpr ⟨x, (mem_nbr G).mpr ((mem_nbr G).mp hw_nbr).symm⟩
    by_contra hne
    exact hwZ (mem_evenNbr_iff_bs.mpr ⟨(mem_nbr G).mp hw_nbr, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
  have hZcard : Z.card + 1 = (nbr G x).card := by
    have hsd := Finset.card_sdiff_of_subset hZsub
    change Ox.card = (nbr G x).card - Z.card at hsd
    have hle : Z.card ≤ (nbr G x).card := card_le_card hZsub
    omega
  let H := restrictGraph G {x}ᶜ
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then 0 else if v = w ∨ v ∈ Z then (nbr G v).card - 1 else (nbr G v).card := fun v => by
    rw [card_nbr_delete_vertex_5_8_T x v, hnbr_eq]; simp [mem_insert]
  have hZ_oddH : ∀ z ∈ Z, (nbr H z).card % 2 = 1 := fun z hz => by
    rw [hdegH z, if_neg (fun h : z = x => hxZ (h ▸ hz)), if_pos (Or.inr hz)]
    have := hZeven z hz; omega
  have hK3H : K3ComponentCount H = 0 := by
    refine k3_zero_of_single_even_touched hK3G hnobr hxE hwx ((mem_nbr G).mp hw_nbr) (insert x Z)
      (mem_insert_self x Z) (by simp [hwx, hwZ]) (fun y hy => ?_) (fun y hy => ?_) ?_
    · rcases mem_insert.mp hy with rfl | hyZ
      · rw [hdegH y, if_pos rfl]; omega
      · have := hZ_oddH y hyZ; omega
    · simp only [mem_insert, not_or] at hy
      ext t; simp only [H, restrictGraph, mem_nbr, mem_compl, mem_singleton]
      refine ⟨fun h => h.1, fun hG => ⟨hG, hy.2.1, fun htx => ?_⟩⟩
      have hy_in : y ∈ insert w Z := hnbr_eq ▸ (mem_nbr G).mpr (htx ▸ hG).symm
      rcases mem_insert.mp hy_in with h | h; exact hy.1 h; exact hy.2.2 h
    · ext t; simp only [H, restrictGraph, mem_nbr, mem_compl, mem_singleton, mem_erase]
      exact ⟨fun h => ⟨h.2.2, h.1⟩, fun ⟨htx, hG⟩ => ⟨hG, hwx, htx⟩⟩
  have hv_drop : (∑ v : V, vWeightT5_8 (nbr H v).card) + (10 + (Z.card : ℤ) - 1) ≤
      ∑ v : V, vWeightT5_8 (nbr G v).card := by
    let d : V → ℤ := fun v => if v = x then 10 else if v ∈ Z then 1 else if v = w then -1 else 0
    have hd_sum : ∑ v : V, d v = 10 + (Z.card : ℤ) - 1 := by
      have hsp : ∑ v : V, d v =
          (∑ v : V, if v = x then (10 : ℤ) else 0) +
          (∑ v : V, if v ∈ Z then (1 : ℤ) else 0) +
          (∑ v : V, if v = w then (-1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvx : v = x
        · subst hvx; simp [d, hxZ, hwx.symm]
        · by_cases hvZ : v ∈ Z
          · have hvw : v ≠ w := fun h => hwZ (h ▸ hvZ); simp [d, hvx, hvZ, hvw]
          · by_cases hvw : v = w
            · subst hvw; simp [d, hvx, hvZ]
            · simp [d, hvx, hvZ, hvw]
      rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' Finset.univ w, if_pos (mem_univ w)]; ring
    rw [← hd_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hdegH v]
    by_cases hvx : v = x
    · subst hvx; simp only [d, ite_true, vWeightT5_8_zero, zero_add]
      have := mem_evenActive_iff_bs.mp hxE; rw [vWeightT5_8_even_pos this.1 this.2]
    · by_cases hvZ : v ∈ Z
      · simp only [d, hvx, hvZ, ite_false, ite_true, or_true]
        exact le_of_eq (vWeightT5_8_even_sub_one (hZeven v hvZ).1 (hZeven v hvZ).2)
      · by_cases hvw : v = w
        · subst hvw; simp only [d, hvx, hvZ, ite_false, ite_true, true_or]
          have := vWeightT5_8_odd_sub_one_le hw_odd; omega
        · simp only [d, hvx, hvZ, hvw, ite_false, or_self, add_zero, le_refl]
  have h1 := scoreTheta5_8_eq_vWeight H; have h2 := scoreTheta5_8_eq_vWeight G
  rw [hK3H, Nat.cast_zero, mul_zero, add_zero] at h1
  rw [hK3G, Nat.cast_zero, mul_zero, add_zero] at h2
  exact ⟨V, inferInstance, H, 1, Or.inl (by omega), by omega,
    restore_h1_le16 (by omega) hxZ hwZ hwx hnbr_eq hZ_oddH⟩

/-- **Stage 2 Degree Cut `h = 2` (`D ∈ {10, 12, 14}`):**
    Delete `x` and toggle `s(u, v)`, `K3 = 0`, cost `1` (`restore_hx2_edge_le12` /
    `restore_hx2_nonedge_le12`), drop `≥ 10 + (D - 2) = D + 8 ≥ 18 > 16`! -/
private lemma red_theta5_8_h2 {G : SimpleGraph V}
    (hK3G : K3ComponentCount G = 0)
    {x : V} (hxE : x ∈ evenActive G) (hd10 : 10 ≤ (nbr G x).card) (hd14 : (nbr G x).card ≤ 14)
    (hh2 : (nbr G x \ evenNbr G x).card = 2) :
    ReductionTheta5_8 G := by
  let Z := evenNbr G x
  let Ox := nbr G x \ Z
  have hZsub : Z ⊆ nbr G x := filter_subset _ _
  have hOx2 : Ox.card = 2 := hh2
  have hZcard : Z.card + 2 = (nbr G x).card := by
    have hsd := Finset.card_sdiff_of_subset hZsub
    change Ox.card = (nbr G x).card - Z.card at hsd
    have hle : Z.card ≤ (nbr G x).card := card_le_card hZsub
    omega
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2
  obtain ⟨u, v, huv, hOx_eq⟩ := Finset.card_eq_two.mp hOx2
  have huOx : u ∈ Ox := hOx_eq ▸ mem_insert_self u {v}
  have hvOx : v ∈ Ox := hOx_eq ▸ mem_insert_of_mem (mem_singleton_self v)
  have hux : u ≠ x := ((mem_nbr G).mp (mem_sdiff.mp huOx).1).ne.symm
  have hvx : v ≠ x := ((mem_nbr G).mp (mem_sdiff.mp hvOx).1).ne.symm
  have huZ : u ∉ Z := (mem_sdiff.mp huOx).2
  have hvZ : v ∉ Z := (mem_sdiff.mp hvOx).2
  have hOx_odd : ∀ y ∈ Ox, (nbr G y).card % 2 = 1 := fun y hy => by
    have hGxy := (mem_nbr G).mp (mem_sdiff.mp hy).1
    have hpos : 0 < (nbr G y).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGxy.symm⟩
    by_contra hne; exact (mem_sdiff.mp hy).2 (mem_evenNbr_iff_bs.mpr ⟨hGxy, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
  have hnbr_eq : nbr G x = insert u (insert v Z) := by
    have h1 := (Finset.union_sdiff_of_subset hZsub).symm
    change nbr G x = Z ∪ Ox at h1
    rw [h1, hOx_eq, Finset.union_comm]; ext y; simp only [mem_union, mem_insert, mem_singleton]; tauto
  by_cases huv_adj : G.Adj u v
  · let H0 := restrictGraph G {x}ᶜ
    let H := deleteEdges H0 {s(u, v)}
    have hH0_uv : H0.Adj u v := ⟨huv_adj, mem_compl.mpr (by simpa using hux), mem_compl.mpr (by simpa using hvx)⟩
    have hdegH : ∀ y : V, (nbr H y).card =
        if y = x then 0
        else if y = u ∨ y = v then (nbr G y).card - 2
        else if y ∈ Z then (nbr G y).card - 1
        else (nbr G y).card := fun y => by
      change (nbr (deleteEdges H0 {s(u, v)}) y).card = _
      rw [card_nbr_deleteEdge hH0_uv y, card_nbr_delete_vertex_5_8_T x y]
      by_cases hyx : y = x
      · subst hyx; simp [hux.symm, hvx.symm]
      · by_cases hyuv : y = u ∨ y = v
        · rw [if_neg hyx, if_neg hyx, if_pos hyuv, if_pos hyuv,
            if_pos (by rcases hyuv with rfl | rfl; exact (mem_sdiff.mp huOx).1; exact (mem_sdiff.mp hvOx).1)]; omega
        · rw [if_neg hyx, if_neg hyx, if_neg hyuv, if_neg hyuv, Nat.sub_zero, hnbr_eq]
          push Not at hyuv; simp [hyuv.1, hyuv.2]
    have hu_ge2 : 2 ≤ (nbr G u).card := by
      have hsub : ({x, v} : Finset V) ⊆ nbr G u := fun y hy => by
        simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl
        · exact (mem_nbr G).mpr ((mem_nbr G).mp (mem_sdiff.mp huOx).1).symm
        · exact (mem_nbr G).mpr huv_adj
      calc 2 = ({x, v} : Finset V).card := (card_pair hvx.symm).symm
        _ ≤ (nbr G u).card := card_le_card hsub
    have hu_oddH : (nbr H u).card % 2 = 1 := by
      rw [hdegH u, if_neg hux, if_pos (Or.inl rfl)]; have := hOx_odd u huOx; omega
    have hZ_oddH : ∀ z ∈ Z, (nbr H z).card % 2 = 1 := fun z hz => by
      rw [hdegH z, if_neg (fun h : z = x => hxZ (h ▸ hz)), if_neg (fun h => by rcases h with rfl | rfl; exact huZ hz; exact hvZ hz),
        if_pos hz]; have := hZeven z hz; omega
    have hK3H : K3ComponentCount H = 0 := by
      refine k3_zero_of_no_deg2_bad_5_8 hK3G (insert x (insert u (insert v Z))) (fun y hy => ?_) (fun y hy => ?_)
      · simp only [mem_insert] at hy
        rcases hy with rfl | rfl | rfl | hyZ
        · rw [hdegH y, if_pos rfl]; omega
        · omega
        · rw [hdegH y, if_neg hvx, if_pos (Or.inr rfl)]; have := hOx_odd y hvOx; omega
        · have := hZ_oddH y hyZ; omega
      · simp only [mem_insert, not_or] at hy
        ext t; simp only [H, H0, deleteEdges, restrictGraph, mem_nbr, mem_compl, mem_singleton, Set.mem_singleton_iff]
        refine ⟨fun h => h.1.1, fun hG => ⟨⟨hG, hy.1, fun htx => ?_⟩, fun hEq => ?_⟩⟩
        · have hy_in : y ∈ insert u (insert v Z) := hnbr_eq ▸ (mem_nbr G).mpr (htx ▸ hG).symm
          simp only [mem_insert] at hy_in
          rcases hy_in with h | h | h; exact hy.2.1 h; exact hy.2.2.1 h; exact hy.2.2.2 h
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hy.2.1 h1; exact hy.2.2.1 h1
    have hv_drop : (∑ y : V, vWeightT5_8 (nbr H y).card) + (10 + (Z.card : ℤ)) ≤ ∑ y : V, vWeightT5_8 (nbr G y).card := by
      let d : V → ℤ := fun y => if y = x then 10 else if y ∈ Z then 1 else 0
      have hd_sum : ∑ y : V, d y = 10 + (Z.card : ℤ) := by
        have hsp : ∑ y : V, d y = (∑ y : V, if y = x then (10 : ℤ) else 0) + (∑ y : V, if y ∈ Z then (1 : ℤ) else 0) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hyx : y = x; · subst hyx; simp [d, hxZ]
          · by_cases hyZ : y ∈ Z <;> simp [d, hyx, hyZ]
        rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← hd_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [hdegH y]
      by_cases hyx : y = x
      · subst hyx; simp only [d, ite_true, vWeightT5_8_zero, zero_add]
        have := mem_evenActive_iff_bs.mp hxE; rw [vWeightT5_8_even_pos this.1 this.2]
      · by_cases hyuv : y = u ∨ y = v
        · have hyZ : y ∉ Z := by rcases hyuv with rfl | rfl; exact huZ; exact hvZ
          simp only [d, hyx, hyuv, hyZ, ite_false, ite_true, add_zero]
          rcases hyuv with rfl | rfl
          · exact vWeightT5_8_odd_sub_two_le (hOx_odd y huOx)
          · exact vWeightT5_8_odd_sub_two_le (hOx_odd y hvOx)
        · by_cases hyZ : y ∈ Z
          · simp only [d, hyx, hyuv, hyZ, ite_false, ite_true]
            exact le_of_eq (vWeightT5_8_even_sub_one (hZeven y hyZ).1 (hZeven y hyZ).2)
          · simp only [d, hyx, hyuv, hyZ, ite_false, add_zero, le_refl]
    have h1 := scoreTheta5_8_eq_vWeight H; have h2 := scoreTheta5_8_eq_vWeight G
    rw [hK3H, Nat.cast_zero, mul_zero, add_zero] at h1
    rw [hK3G, Nat.cast_zero, mul_zero, add_zero] at h2
    exact ⟨V, inferInstance, H, 1, Or.inl (by omega), by omega,
      restore_hx2_edge_le12 (by omega) huv hux hvx hxZ huZ hvZ hnbr_eq huv_adj ⟨hu_oddH, hZ_oddH⟩⟩
  · let H0 := restrictGraph G {x}ᶜ
    let H := addEdges H0 {s(u, v)}
    have hdegH : ∀ y : V, (nbr H y).card =
        if y = x then 0
        else if y = u ∨ y = v then (nbr G y).card
        else if y ∈ Z then (nbr G y).card - 1
        else (nbr G y).card := fun y => by
      have hEq : nbr H y = if y = u then insert v (nbr H0 u) else if y = v then insert u (nbr H0 v) else nbr H0 y := by
        ext t
        by_cases hyu : y = u
        · subst hyu; simp only [ite_true, mem_insert, H, addEdges, mem_nbr, Set.mem_singleton_iff]; constructor
          · rintro (h0 | ⟨_, hEq⟩); exact Or.inr h0
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact Or.inl rfl; exact (huv h1).elim
          · rintro (rfl | h0); exact Or.inr ⟨huv, rfl⟩; exact Or.inl h0
        · by_cases hyv : y = v
          · subst hyv; simp only [hyu, ite_false, ite_true, mem_insert, H, addEdges, mem_nbr, Set.mem_singleton_iff]; constructor
            · rintro (h0 | ⟨_, hEq⟩); exact Or.inr h0
              rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, rfl⟩; exact (huv h1.symm).elim; exact Or.inl rfl
            · rintro (rfl | h0); exact Or.inr ⟨huv.symm, Sym2.eq_swap⟩; exact Or.inl h0
          · simp only [hyu, hyv, ite_false, H, addEdges, mem_nbr, Set.mem_singleton_iff, or_iff_left_iff_imp]
            rintro ⟨_, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hyu h1).elim; exact (hyv h1).elim
      rw [hEq]
      by_cases hyx : y = x
      · subst hyx; simp [hux.symm, hvx.symm, H0, nbr_delete_vertex_self]
      · by_cases hyu : y = u
        · subst hyu; simp only [ite_true, hyx, ite_false, true_or]
          rw [card_insert_of_notMem (fun h => huv_adj ((mem_nbr H0).mp h).1), card_nbr_delete_vertex_5_8_T x y,
            if_neg hyx, if_pos (mem_sdiff.mp huOx).1]; have := hOx_odd y huOx; omega
        · by_cases hyv : y = v
          · subst hyv; simp only [hyu, ite_false, ite_true, hyx, or_true]
            rw [card_insert_of_notMem (fun h => huv_adj ((mem_nbr H0).mp h).1.symm), card_nbr_delete_vertex_5_8_T x y,
              if_neg hyx, if_pos (mem_sdiff.mp hvOx).1]; have := hOx_odd y hvOx; omega
          · simp only [hyu, hyv, ite_false, hyx, or_self]
            rw [card_nbr_delete_vertex_5_8_T x y, if_neg hyx, hnbr_eq]; simp [hyu, hyv]
    have hu_oddH : (nbr H u).card % 2 = 1 := by rw [hdegH u, if_neg hux, if_pos (Or.inl rfl)]; exact hOx_odd u huOx
    have hv_oddH : (nbr H v).card % 2 = 1 := by rw [hdegH v, if_neg hvx, if_pos (Or.inr rfl)]; exact hOx_odd v hvOx
    have hZ_oddH : ∀ z ∈ Z, (nbr H z).card % 2 = 1 := fun z hz => by
      rw [hdegH z, if_neg (fun h : z = x => hxZ (h ▸ hz)), if_neg (fun h => by rcases h with rfl | rfl; exact huZ hz; exact hvZ hz),
        if_pos hz]; have := hZeven z hz; omega
    have hK3H : K3ComponentCount H = 0 := by
      refine k3_zero_of_no_deg2_bad_5_8 hK3G (insert x (insert u (insert v Z))) (fun y hy => ?_) (fun y hy => ?_)
      · simp only [mem_insert] at hy
        rcases hy with rfl | rfl | rfl | hyZ
        · rw [hdegH y, if_pos rfl]; omega
        · omega
        · omega
        · have := hZ_oddH y hyZ; omega
      · simp only [mem_insert, not_or] at hy
        ext t; simp only [H, H0, addEdges, restrictGraph, mem_nbr, mem_compl, mem_singleton, Set.mem_singleton_iff]
        constructor
        · rintro (h0 | ⟨_, hEq⟩); exact h0.1
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hy.2.1 h1).elim; exact (hy.2.2.1 h1).elim
        · intro hG; refine Or.inl ⟨hG, hy.1, fun htx => ?_⟩
          have hy_in : y ∈ insert u (insert v Z) := hnbr_eq ▸ (mem_nbr G).mpr (htx ▸ hG).symm
          simp only [mem_insert] at hy_in
          rcases hy_in with h | h | h; exact hy.2.1 h; exact hy.2.2.1 h; exact hy.2.2.2 h
    have hv_drop : (∑ y : V, vWeightT5_8 (nbr H y).card) + (10 + (Z.card : ℤ)) ≤ ∑ y : V, vWeightT5_8 (nbr G y).card := by
      let d : V → ℤ := fun y => if y = x then 10 else if y ∈ Z then 1 else 0
      have hd_sum : ∑ y : V, d y = 10 + (Z.card : ℤ) := by
        have hsp : ∑ y : V, d y = (∑ y : V, if y = x then (10 : ℤ) else 0) + (∑ y : V, if y ∈ Z then (1 : ℤ) else 0) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hyx : y = x; · subst hyx; simp [d, hxZ]
          · by_cases hyZ : y ∈ Z <;> simp [d, hyx, hyZ]
        rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← hd_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [hdegH y]
      by_cases hyx : y = x
      · subst hyx; simp only [d, ite_true, vWeightT5_8_zero, zero_add]
        have := mem_evenActive_iff_bs.mp hxE; rw [vWeightT5_8_even_pos this.1 this.2]
      · by_cases hyuv : y = u ∨ y = v
        · have hyZ : y ∉ Z := by rcases hyuv with rfl | rfl; exact huZ; exact hvZ
          simp only [d, hyx, hyuv, hyZ, ite_false, ite_true, add_zero, le_refl]
        · by_cases hyZ : y ∈ Z
          · simp only [d, hyx, hyuv, hyZ, ite_false, ite_true]
            exact le_of_eq (vWeightT5_8_even_sub_one (hZeven y hyZ).1 (hZeven y hyZ).2)
          · simp only [d, hyx, hyuv, hyZ, ite_false, add_zero, le_refl]
    have h1 := scoreTheta5_8_eq_vWeight H; have h2 := scoreTheta5_8_eq_vWeight G
    rw [hK3H, Nat.cast_zero, mul_zero, add_zero] at h1
    rw [hK3G, Nat.cast_zero, mul_zero, add_zero] at h2
    exact ⟨V, inferInstance, H, 1, Or.inl (by omega), by omega,
      restore_hx2_nonedge_le12 (by omega) huv hux hvx hxZ huZ hvZ hnbr_eq huv_adj ⟨hu_oddH, hv_oddH, hZ_oddH⟩⟩

/-- **Stage 2 Degree Cut `h = 3` (`D ∈ {10, 12}`):**
    Pick nonedge `s(u, v)` among the `3` odd neighbours if one exists, else triangle `{u, v, w}`.
    Delete `x` and toggle `s(u, v)`: `K3 = 0` by triangle-bridge exclusion at `w`, cost `1`
    (`restore_hx3_nonedge_le9` / `restore_hx3_triangle_le9`), drop `≥ 10 + (D - 3) - 1 = D + 6 ≥ 16`! -/
private lemma red_theta5_8_h3 {G : SimpleGraph V}
    (hK3G : K3ComponentCount G = 0) (hnobr : ¬ HasTriangleBridge5_8 G)
    {x : V} (hxE : x ∈ evenActive G) (hd10 : 10 ≤ (nbr G x).card) (hd12 : (nbr G x).card ≤ 12)
    (hh3 : (nbr G x \ evenNbr G x).card = 3) :
    ReductionTheta5_8 G := by
  let Z := evenNbr G x
  let Ox := nbr G x \ Z
  have hZsub : Z ⊆ nbr G x := filter_subset _ _
  have hOx3 : Ox.card = 3 := hh3
  have hZcard : Z.card + 3 = (nbr G x).card := by
    have hsd := Finset.card_sdiff_of_subset hZsub
    change Ox.card = (nbr G x).card - Z.card at hsd
    have hle : Z.card ≤ (nbr G x).card := card_le_card hZsub
    omega
  have hx_ev := mem_evenActive_iff_bs.mp hxE
  have hZ_odd_card : Z.card % 2 = 1 := by omega
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2
  obtain ⟨a, b, c, hab, hac, hbc, hOx_eq0⟩ := Finset.card_eq_three.mp hOx3
  obtain ⟨u, v, w, huv, huw, hvw, hOx_eq, hcase⟩ :
      ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ Ox = {u, v, w} ∧
        (¬ G.Adj u v ∨ (G.Adj u v ∧ G.Adj u w ∧ G.Adj v w)) := by
    by_cases h1 : ¬ G.Adj a b
    · exact ⟨a, b, c, hab, hac, hbc, hOx_eq0, Or.inl h1⟩
    · by_cases h2 : ¬ G.Adj a c
      · exact ⟨a, c, b, hac, hab, hbc.symm, by rw [hOx_eq0]; ext y; simp; tauto, Or.inl h2⟩
      · by_cases h3 : ¬ G.Adj b c
        · exact ⟨b, c, a, hbc, hab.symm, hac.symm, by rw [hOx_eq0]; ext y; simp; tauto, Or.inl h3⟩
        · push Not at h1 h2 h3
          exact ⟨a, b, c, hab, hac, hbc, hOx_eq0, Or.inr ⟨h1, h2, h3⟩⟩
  have huOx : u ∈ Ox := hOx_eq ▸ mem_insert_self u _
  have hvOx : v ∈ Ox := hOx_eq ▸ mem_insert_of_mem (mem_insert_self v _)
  have hwOx : w ∈ Ox := hOx_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w))
  have hux : u ≠ x := ((mem_nbr G).mp (mem_sdiff.mp huOx).1).ne.symm
  have hvx : v ≠ x := ((mem_nbr G).mp (mem_sdiff.mp hvOx).1).ne.symm
  have hwx : w ≠ x := ((mem_nbr G).mp (mem_sdiff.mp hwOx).1).ne.symm
  have huZ : u ∉ Z := (mem_sdiff.mp huOx).2
  have hvZ : v ∉ Z := (mem_sdiff.mp hvOx).2
  have hwZ : w ∉ Z := (mem_sdiff.mp hwOx).2
  have hOx_odd : ∀ y ∈ Ox, (nbr G y).card % 2 = 1 := fun y hy => by
    have hGxy := (mem_nbr G).mp (mem_sdiff.mp hy).1
    have hpos : 0 < (nbr G y).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGxy.symm⟩
    by_contra hne; exact (mem_sdiff.mp hy).2 (mem_evenNbr_iff_bs.mpr ⟨hGxy, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
  have hnbr_eq : nbr G x = insert u (insert v (insert w Z)) := by
    have h1 := (Finset.union_sdiff_of_subset hZsub).symm
    change nbr G x = Z ∪ Ox at h1
    rw [h1, hOx_eq, Finset.union_comm]; ext y; simp only [mem_union, mem_insert, mem_singleton]; tauto
  rcases hcase with hno_uv | ⟨huv_adj, _, _⟩
  · -- Nonedge case `¬ G.Adj u v`: `H = addEdges (restrictGraph G {x}ᶜ) {s(u, v)}`!
    let H0 := restrictGraph G {x}ᶜ
    let H := addEdges H0 {s(u, v)}
    have hdegH : ∀ y : V, (nbr H y).card =
        if y = x then 0
        else if y = u ∨ y = v then (nbr G y).card
        else if y = w ∨ y ∈ Z then (nbr G y).card - 1
        else (nbr G y).card := fun y => by
      have hEq : nbr H y = if y = u then insert v (nbr H0 u) else if y = v then insert u (nbr H0 v) else nbr H0 y := by
        ext t
        by_cases hyu : y = u
        · subst hyu; simp only [ite_true, mem_insert, H, addEdges, mem_nbr, Set.mem_singleton_iff]; constructor
          · rintro (h0 | ⟨_, hEq⟩); exact Or.inr h0
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact Or.inl rfl; exact (huv h1).elim
          · rintro (rfl | h0); exact Or.inr ⟨huv, rfl⟩; exact Or.inl h0
        · by_cases hyv : y = v
          · subst hyv; simp only [hyu, ite_false, ite_true, mem_insert, H, addEdges, mem_nbr, Set.mem_singleton_iff]; constructor
            · rintro (h0 | ⟨_, hEq⟩); exact Or.inr h0
              rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, rfl⟩; exact (huv h1.symm).elim; exact Or.inl rfl
            · rintro (rfl | h0); exact Or.inr ⟨huv.symm, Sym2.eq_swap⟩; exact Or.inl h0
          · simp only [hyu, hyv, ite_false, H, addEdges, mem_nbr, Set.mem_singleton_iff, or_iff_left_iff_imp]
            rintro ⟨_, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hyu h1).elim; exact (hyv h1).elim
      rw [hEq]
      by_cases hyx : y = x
      · subst hyx; simp [hux.symm, hvx.symm, H0, nbr_delete_vertex_self]
      · by_cases hyu : y = u
        · subst hyu; simp only [ite_true, hyx, ite_false, true_or]
          rw [card_insert_of_notMem (fun h => hno_uv ((mem_nbr H0).mp h).1), card_nbr_delete_vertex_5_8_T x y,
            if_neg hyx, if_pos (mem_sdiff.mp huOx).1]; have := hOx_odd y huOx; omega
        · by_cases hyv : y = v
          · subst hyv; simp only [hyu, ite_false, ite_true, hyx, or_true]
            rw [card_insert_of_notMem (fun h => hno_uv ((mem_nbr H0).mp h).1.symm), card_nbr_delete_vertex_5_8_T x y,
              if_neg hyx, if_pos (mem_sdiff.mp hvOx).1]; have := hOx_odd y hvOx; omega
          · simp only [hyu, hyv, ite_false, hyx, or_self]
            rw [card_nbr_delete_vertex_5_8_T x y, if_neg hyx, hnbr_eq]; simp [hyu, hyv]
    have hu_oddH : (nbr H u).card % 2 = 1 := by rw [hdegH u, if_neg hux, if_pos (Or.inl rfl)]; exact hOx_odd u huOx
    have hv_oddH : (nbr H v).card % 2 = 1 := by rw [hdegH v, if_neg hvx, if_pos (Or.inr rfl)]; exact hOx_odd v hvOx
    have hZ_oddH : ∀ z ∈ Z, (nbr H z).card % 2 = 1 := fun z hz => by
      rw [hdegH z, if_neg (fun h : z = x => hxZ (h ▸ hz)),
        if_neg (fun h => by rcases h with rfl | rfl; exact huZ hz; exact hvZ hz), if_pos (Or.inr hz)]
      have := hZeven z hz; omega
    have hK3H : K3ComponentCount H = 0 := by
      refine k3_zero_of_single_even_touched hK3G hnobr hxE hwx ((mem_nbr G).mp (mem_sdiff.mp hwOx).1)
        (insert x (insert u (insert v Z))) (mem_insert_self _ _) (by simp [hwx, huw.symm, hvw.symm, hwZ])
        (fun y hy => ?_) (fun y hy => ?_) ?_
      · simp only [mem_insert] at hy
        rcases hy with rfl | rfl | rfl | hyZ
        · rw [hdegH y, if_pos rfl]; omega
        · omega
        · omega
        · have := hZ_oddH y hyZ; omega
      · simp only [mem_insert, not_or] at hy
        ext t; simp only [H, H0, addEdges, restrictGraph, mem_nbr, mem_compl, mem_singleton, Set.mem_singleton_iff]
        constructor
        · rintro (h0 | ⟨_, hEq⟩); exact h0.1
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hy.2.2.1 h1).elim; exact (hy.2.2.2.1 h1).elim
        · intro hG; refine Or.inl ⟨hG, hy.2.1, fun htx => ?_⟩
          have hy_in : y ∈ insert u (insert v (insert w Z)) := hnbr_eq ▸ (mem_nbr G).mpr (htx ▸ hG).symm
          simp only [mem_insert] at hy_in
          rcases hy_in with h | h | h | h
          · exact hy.2.2.1 h
          · exact hy.2.2.2.1 h
          · exact hy.1 h
          · exact hy.2.2.2.2 h
      · ext t; simp only [H, H0, addEdges, restrictGraph, mem_nbr, mem_compl, mem_singleton, Set.mem_singleton_iff, mem_erase]
        constructor
        · rintro (⟨hG, _, htx⟩ | ⟨_, hEq⟩); exact ⟨htx, hG⟩
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (huw h1.symm).elim; exact (hvw h1.symm).elim
        · rintro ⟨htx, hG⟩; exact Or.inl ⟨hG, hwx, htx⟩
    have hv_drop : (∑ y : V, vWeightT5_8 (nbr H y).card) + (10 + (Z.card : ℤ) - 1) ≤ ∑ y : V, vWeightT5_8 (nbr G y).card := by
      let d : V → ℤ := fun y => if y = x then 10 else if y ∈ Z then 1 else if y = w then -1 else 0
      have hd_sum : ∑ y : V, d y = 10 + (Z.card : ℤ) - 1 := by
        have hsp : ∑ y : V, d y =
            (∑ y : V, if y = x then (10 : ℤ) else 0) +
            (∑ y : V, if y ∈ Z then (1 : ℤ) else 0) +
            (∑ y : V, if y = w then (-1 : ℤ) else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hyx : y = x
          · subst hyx; simp [d, hxZ, hwx.symm]
          · by_cases hyZ : y ∈ Z
            · have hyw : y ≠ w := fun h => hwZ (h ▸ hyZ); simp [d, hyx, hyZ, hyw]
            · by_cases hyw : y = w
              · subst hyw; simp [d, hyx, hyZ]
              · simp [d, hyx, hyZ, hyw]
        rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_ite_eq' Finset.univ w, if_pos (mem_univ w)]; ring
      rw [← hd_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [hdegH y]
      by_cases hyx : y = x
      · subst hyx; simp only [d, ite_true, vWeightT5_8_zero, zero_add]
        rw [vWeightT5_8_even_pos hx_ev.1 hx_ev.2]
      · by_cases hyuv : y = u ∨ y = v
        · have hyZ : y ∉ Z := by rcases hyuv with rfl | rfl; exact huZ; exact hvZ
          have hyw : y ≠ w := by rcases hyuv with rfl | rfl; exact huw; exact hvw
          simp only [d, hyx, hyuv, hyZ, hyw, ite_false, ite_true, add_zero, le_refl]
        · by_cases hyZ : y ∈ Z
          · simp only [d, hyx, hyuv, hyZ, ite_false, ite_true, or_true]
            exact le_of_eq (vWeightT5_8_even_sub_one (hZeven y hyZ).1 (hZeven y hyZ).2)
          · by_cases hyw : y = w
            · subst hyw; simp only [d, hyx, hyuv, hyZ, ite_false, ite_true, true_or]
              have := vWeightT5_8_odd_sub_one_le (hOx_odd y hwOx); omega
            · simp only [d, hyx, hyuv, hyZ, hyw, ite_false, or_self, add_zero, le_refl]
    have h1 := scoreTheta5_8_eq_vWeight H; have h2 := scoreTheta5_8_eq_vWeight G
    rw [hK3H, Nat.cast_zero, mul_zero, add_zero] at h1
    rw [hK3G, Nat.cast_zero, mul_zero, add_zero] at h2
    exact ⟨V, inferInstance, H, 1, Or.inl (by omega), by omega,
      restore_hx3_nonedge_le9 (by omega) huv huw hvw hux hvx hwx hxZ huZ hvZ hwZ hnbr_eq hno_uv
        ⟨hu_oddH, hv_oddH, hZ_oddH⟩⟩
  · -- Triangle case (`G.Adj u v`): `H = deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}`!
    let H0 := restrictGraph G {x}ᶜ
    let H := deleteEdges H0 {s(u, v)}
    have hH0_uv : H0.Adj u v := ⟨huv_adj, mem_compl.mpr (by simpa using hux), mem_compl.mpr (by simpa using hvx)⟩
    have hdegH : ∀ y : V, (nbr H y).card =
        if y = x then 0
        else if y = u ∨ y = v then (nbr G y).card - 2
        else if y = w ∨ y ∈ Z then (nbr G y).card - 1
        else (nbr G y).card := fun y => by
      change (nbr (deleteEdges H0 {s(u, v)}) y).card = _
      rw [card_nbr_deleteEdge hH0_uv y, card_nbr_delete_vertex_5_8_T x y]
      by_cases hyx : y = x
      · subst hyx; simp [hux.symm, hvx.symm]
      · by_cases hyuv : y = u ∨ y = v
        · rw [if_neg hyx, if_neg hyx, if_pos hyuv, if_pos hyuv,
            if_pos (by rcases hyuv with rfl | rfl; exact (mem_sdiff.mp huOx).1; exact (mem_sdiff.mp hvOx).1)]; omega
        · rw [if_neg hyx, if_neg hyx, if_neg hyuv, if_neg hyuv, Nat.sub_zero, hnbr_eq]
          push Not at hyuv; simp [hyuv.1, hyuv.2]
    have hu_ge2 : 2 ≤ (nbr G u).card := by
      have hsub : ({x, v} : Finset V) ⊆ nbr G u := fun y hy => by
        simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl
        · exact (mem_nbr G).mpr ((mem_nbr G).mp (mem_sdiff.mp huOx).1).symm
        · exact (mem_nbr G).mpr huv_adj
      calc 2 = ({x, v} : Finset V).card := (card_pair hvx.symm).symm
        _ ≤ (nbr G u).card := card_le_card hsub
    have hv_ge2 : 2 ≤ (nbr G v).card := by
      have hsub : ({x, u} : Finset V) ⊆ nbr G v := fun y hy => by
        simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl
        · exact (mem_nbr G).mpr ((mem_nbr G).mp (mem_sdiff.mp hvOx).1).symm
        · exact (mem_nbr G).mpr huv_adj.symm
      calc 2 = ({x, u} : Finset V).card := (card_pair hux.symm).symm
        _ ≤ (nbr G v).card := card_le_card hsub
    have hu_oddH : (nbr H u).card % 2 = 1 := by
      rw [hdegH u, if_neg hux, if_pos (Or.inl rfl)]; have := hOx_odd u huOx; omega
    have hv_oddH : (nbr H v).card % 2 = 1 := by
      rw [hdegH v, if_neg hvx, if_pos (Or.inr rfl)]; have := hOx_odd v hvOx; omega
    have hZ_oddH : ∀ z ∈ Z, (nbr H z).card % 2 = 1 := fun z hz => by
      rw [hdegH z, if_neg (fun h : z = x => hxZ (h ▸ hz)),
        if_neg (fun h => by rcases h with rfl | rfl; exact huZ hz; exact hvZ hz), if_pos (Or.inr hz)]
      have := hZeven z hz; omega
    have hK3H : K3ComponentCount H = 0 := by
      refine k3_zero_of_single_even_touched hK3G hnobr hxE hwx ((mem_nbr G).mp (mem_sdiff.mp hwOx).1)
        (insert x (insert u (insert v Z))) (mem_insert_self _ _) (by simp [hwx, huw.symm, hvw.symm, hwZ])
        (fun y hy => ?_) (fun y hy => ?_) ?_
      · simp only [mem_insert] at hy
        rcases hy with rfl | rfl | rfl | hyZ
        · rw [hdegH y, if_pos rfl]; omega
        · omega
        · omega
        · have := hZ_oddH y hyZ; omega
      · simp only [mem_insert, not_or] at hy
        ext t; simp only [H, H0, deleteEdges, restrictGraph, mem_nbr, mem_compl, mem_singleton, Set.mem_singleton_iff]
        refine ⟨fun h => h.1.1, fun hG => ⟨⟨hG, hy.2.1, fun htx => ?_⟩, fun hEq => ?_⟩⟩
        · have hy_in : y ∈ insert u (insert v (insert w Z)) := hnbr_eq ▸ (mem_nbr G).mpr (htx ▸ hG).symm
          simp only [mem_insert] at hy_in
          rcases hy_in with h | h | h | h
          · exact hy.2.2.1 h
          · exact hy.2.2.2.1 h
          · exact hy.1 h
          · exact hy.2.2.2.2 h
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hy.2.2.1 h1
          · exact hy.2.2.2.1 h1
      · ext t; simp only [H, H0, deleteEdges, restrictGraph, mem_nbr, mem_compl, mem_singleton, Set.mem_singleton_iff, mem_erase]
        refine ⟨fun h => ⟨h.1.2.2, h.1.1⟩, fun ⟨htx, hG⟩ => ⟨⟨hG, hwx, htx⟩, fun hEq => ?_⟩⟩
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact huw h1.symm; exact hvw h1.symm
    have hv_drop : (∑ y : V, vWeightT5_8 (nbr H y).card) + (10 + (Z.card : ℤ) - 1) ≤ ∑ y : V, vWeightT5_8 (nbr G y).card := by
      let d : V → ℤ := fun y => if y = x then 10 else if y ∈ Z then 1 else if y = w then -1 else 0
      have hd_sum : ∑ y : V, d y = 10 + (Z.card : ℤ) - 1 := by
        have hsp : ∑ y : V, d y =
            (∑ y : V, if y = x then (10 : ℤ) else 0) +
            (∑ y : V, if y ∈ Z then (1 : ℤ) else 0) +
            (∑ y : V, if y = w then (-1 : ℤ) else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hyx : y = x
          · subst hyx; simp [d, hxZ, hwx.symm]
          · by_cases hyZ : y ∈ Z
            · have hyw : y ≠ w := fun h => hwZ (h ▸ hyZ); simp [d, hyx, hyZ, hyw]
            · by_cases hyw : y = w
              · subst hyw; simp [d, hyx, hyZ]
              · simp [d, hyx, hyZ, hyw]
        rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_ite_eq' Finset.univ w, if_pos (mem_univ w)]; ring
      rw [← hd_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [hdegH y]
      by_cases hyx : y = x
      · subst hyx; simp only [d, ite_true, vWeightT5_8_zero, zero_add]
        rw [vWeightT5_8_even_pos hx_ev.1 hx_ev.2]
      · by_cases hyuv : y = u ∨ y = v
        · have hyZ : y ∉ Z := by rcases hyuv with rfl | rfl; exact huZ; exact hvZ
          have hyw : y ≠ w := by rcases hyuv with rfl | rfl; exact huw; exact hvw
          simp only [d, hyx, hyuv, hyZ, hyw, ite_false, ite_true, add_zero]
          rcases hyuv with rfl | rfl
          · exact vWeightT5_8_odd_sub_two_le (hOx_odd y huOx)
          · exact vWeightT5_8_odd_sub_two_le (hOx_odd y hvOx)
        · by_cases hyZ : y ∈ Z
          · simp only [d, hyx, hyuv, hyZ, ite_false, ite_true, or_true]
            exact le_of_eq (vWeightT5_8_even_sub_one (hZeven y hyZ).1 (hZeven y hyZ).2)
          · by_cases hyw : y = w
            · subst hyw; simp only [d, hyx, hyuv, hyZ, ite_false, ite_true, true_or]
              have := vWeightT5_8_odd_sub_one_le (hOx_odd y hwOx); omega
            · simp only [d, hyx, hyuv, hyZ, hyw, ite_false, or_self, add_zero, le_refl]
    have h1 := scoreTheta5_8_eq_vWeight H; have h2 := scoreTheta5_8_eq_vWeight G
    rw [hK3H, Nat.cast_zero, mul_zero, add_zero] at h1
    rw [hK3G, Nat.cast_zero, mul_zero, add_zero] at h2
    exact ⟨V, inferInstance, H, 1, Or.inl (by omega), by omega,
      restore_hx3_triangle_le9 hZ_odd_card (by omega) huv huw hvw hux hvx hwx hxZ huZ hvZ hwZ hnbr_eq huv_adj
        ⟨hu_oddH, hv_oddH, hZ_oddH⟩⟩

end Theta5_8DegreeCuts

/-! ## Section 3: Stage 2 Small SET Cuts (`1 ≤ d ≤ 5` to Even Centres of Degree `≥ 10`) -/

section Theta5_8SmallSETCuts

universe u
variable {V : Type u} [Fintype V]

/-- A Stage 2 small SET cut `W` (`|W| = 2m + 1 ≥ 5`): `restrictGraph G W` is a SET graph,
    every cut edge leaves a distinct odd vertex of `W` to an even centre of degree `≥ 10`,
    and the total cut size satisfies `1 ≤ d ≤ 5`. -/
def IsStage2SETCut5_8 (G : SimpleGraph V) (W : Finset V) : Prop :=
  IsSET (restrictGraph G W) ∧
  (∀ v ∈ W, v ∈ active (restrictGraph G W)) ∧
  5 ≤ W.card ∧
  (∀ v ∈ W, ∀ u1 ∉ W, G.Adj v u1 →
    (nbr (restrictGraph G W) v).card % 2 = 1 ∧
    u1 ∈ evenActive G ∧ 10 ≤ (nbr G u1).card ∧
    ∀ u2 ∉ W, G.Adj v u2 → u2 = u1) ∧
  1 ≤ (W.filter fun v => ∃ u ∉ W, G.Adj v u).card ∧
  (W.filter fun v => ∃ u ∉ W, G.Adj v u).card ≤ 5

def NoStage2SETCut5_8 (G : SimpleGraph V) : Prop :=
  ∀ W : Finset V, ¬ IsStage2SETCut5_8 G W

/-- **Stage 2 Small SET Cut Reduction (`red_theta5_8_small_set_cut`):**
    Deleting `W` (`|W| = 2m + 1 ≥ 5`, `1 ≤ d ≤ 5`) keeps `K3ComponentCount H = 0`, drops
    `scoreTheta5_8` by `≥ 9 W.card + 3 + d > 16 * ((W.card + 1) / 2)`, and lifts at cost
    `(W.card + 1) / 2` via `lift_remove_set_cut_le5`! -/
private lemma red_theta5_8_small_set_cut {G : SimpleGraph V}
    (hK3G : K3ComponentCount G = 0) {W : Finset V} (hW : IsStage2SETCut5_8 G W) :
    ReductionTheta5_8 G := by
  obtain ⟨hSET, hW_act, hW5, hcut_spec, hcut_pos, hcut_le5⟩ := hW
  let C := restrictGraph G W
  let H := restrictGraph G Wᶜ
  let Scut := W.filter fun v => ∃ u ∉ W, G.Adj v u
  let U := Finset.univ.filter fun u => u ∉ W ∧ ∃ v ∈ W, G.Adj v u
  have hactC : active C = W := by
    ext v; constructor
    · intro hv; obtain ⟨z, hz⟩ := (mem_active_iff C).mp hv; exact hz.2.1
    · exact hW_act v
  have hScut_pos : 1 ≤ Scut.card := hcut_pos
  have hScut_le5 : Scut.card ≤ 5 := hcut_le5
  have hW_odd : W.card % 2 = 1 := by
    have := isSET_nonIsolatedCount_odd hSET
    unfold NonIsolatedCount at this; rw [hactC] at this; exact this.2
  have hK3H : K3ComponentCount H = 0 := by
    refine k3_zero_of_no_deg2_bad_5_8 hK3G (W ∪ U) (fun y hy => ?_) (fun y hy => ?_)
    · rcases mem_union.mp hy with hyW | hyU
      · have h0 : nbr H y = ∅ := by ext z; simp [H, restrictGraph, mem_nbr, mem_compl, hyW]
        rw [h0, card_empty]; omega
      · obtain ⟨_, hy_notW, v0, hv0W, hGv0y⟩ := mem_filter.mp hyU
        have hy_deg10 : 10 ≤ (nbr G y).card := (hcut_spec v0 hv0W y hy_notW hGv0y).2.2.1
        have hsub : nbr G y \ nbr H y ⊆ Scut := fun z hz => by
          obtain ⟨hzG, hzH⟩ := mem_sdiff.mp hz
          have hGyz : G.Adj y z := (mem_nbr G).mp hzG
          have hzW : z ∈ W := by
            by_contra hz_out
            exact hzH ((mem_nbr H).mpr ⟨hGyz, mem_compl.mpr hy_notW, mem_compl.mpr hz_out⟩)
          exact mem_filter.mpr ⟨hzW, y, hy_notW, hGyz.symm⟩
        have hH_sub : nbr H y ⊆ nbr G y := fun z hz => (mem_nbr G).mpr ((mem_nbr H).mp hz).1
        have hsd := Finset.card_sdiff_of_subset hH_sub
        have hle1 : (nbr G y \ nbr H y).card ≤ Scut.card := card_le_card hsub
        have hle2 : (nbr H y).card ≤ (nbr G y).card := card_le_card hH_sub
        omega
    · simp only [mem_union, not_or] at hy
      ext z; simp only [H, restrictGraph, mem_nbr, mem_compl]
      refine ⟨fun h => h.1, fun hG => ⟨hG, hy.1, fun hzW => ?_⟩⟩
      exact hy.2 (mem_filter.mpr ⟨mem_univ y, hy.1, z, hzW, hG.symm⟩)
  -- Per-vertex weight drop: `W` drops by `9 * W.card + 3 + Scut.card`, `U` drops `≥ 0`, rest `0`!
  have hevC_subW : evenActive C ⊆ W := fun v hv => hactC ▸ mem_filter.mpr ⟨mem_univ v, (mem_evenActive_iff_bs.mp hv).1⟩
  have hScut_subW : Scut ⊆ W := filter_subset _ _
  have hdisj_ES : Disjoint (evenActive C) Scut := Finset.disjoint_left.mpr fun v hvE hvS => by
    obtain ⟨hvW, u, huW, hGvu⟩ := mem_filter.mp hvS
    have hoddC : (nbr C v).card % 2 = 1 := (hcut_spec v hvW u huW hGvu).1
    have hevC := (mem_evenActive_iff_bs.mp hvE).2
    omega
  have hv_W_eq : ∀ v ∈ W, vWeightT5_8 (nbr G v).card =
      9 + (if v ∈ evenActive C then (1 : ℤ) else 0) + (if v ∈ Scut then (1 : ℤ) else 0) := by
    intro v hvW
    by_cases hvS : v ∈ Scut
    · have hv_notE : v ∉ evenActive C := Finset.disjoint_right.mp hdisj_ES hvS
      obtain ⟨_, u0, hu0W, hGvu0⟩ := mem_filter.mp hvS
      have hsp := hcut_spec v hvW u0 hu0W hGvu0
      have hnbr_eq : nbr G v = insert u0 (nbr C v) := by
        ext z; simp only [mem_nbr, mem_insert, C, restrictGraph]
        constructor
        · intro hGvz
          by_cases hzW : z ∈ W
          · exact Or.inr ⟨hGvz, hvW, hzW⟩
          · exact Or.inl (hsp.2.2.2 z hzW hGvz)
        · rintro (rfl | hC); exact hGvu0; exact hC.1
      have hu0_notC : u0 ∉ nbr C v := fun h => hu0W ((mem_nbr C).mp h).2.2
      have hd_eq : (nbr G v).card = (nbr C v).card + 1 := by
        rw [hnbr_eq, card_insert_of_notMem hu0_notC]
      have hoddC : (nbr C v).card % 2 = 1 := hsp.1
      rw [if_neg hv_notE, if_pos hvS, vWeightT5_8_even_pos (by omega) (by omega)]; norm_num
    · have hnbr_eq : nbr G v = nbr C v := by
        ext z; simp only [mem_nbr, C, restrictGraph]
        refine ⟨fun hGvz => ⟨hGvz, hvW, ?_⟩, fun h => h.1⟩
        by_contra hzW; exact hvS (mem_filter.mpr ⟨hvW, z, hzW, hGvz⟩)
      rw [hnbr_eq, if_neg hvS, add_zero]
      by_cases hvE : v ∈ evenActive C
      · rw [if_pos hvE]; have := mem_evenActive_iff_bs.mp hvE; rw [vWeightT5_8_even_pos this.1 this.2]; norm_num
      · rw [if_neg hvE, add_zero]
        have hpos : 0 < (nbr C v).card := (mem_filter.mp (hW_act v hvW)).2
        have hodd : (nbr C v).card % 2 = 1 := by
          by_contra hne; exact hvE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
        rw [vWeightT5_8_odd hodd]
  have hv_drop : (∑ v : V, vWeightT5_8 (nbr H v).card) + (9 * (W.card : ℤ) + 3 + (Scut.card : ℤ)) ≤
      ∑ v : V, vWeightT5_8 (nbr G v).card := by
    have hW_sum : ∑ v ∈ W, vWeightT5_8 (nbr G v).card = 9 * (W.card : ℤ) + 3 + (Scut.card : ℤ) := by
      calc ∑ v ∈ W, vWeightT5_8 (nbr G v).card
          = ∑ v ∈ W, ((9 : ℤ) + (if v ∈ evenActive C then (1 : ℤ) else 0) + (if v ∈ Scut then (1 : ℤ) else 0)) :=
              Finset.sum_congr rfl hv_W_eq
        _ = (∑ _v ∈ W, (9 : ℤ)) + (∑ v ∈ W, if v ∈ evenActive C then (1 : ℤ) else 0) +
              (∑ v ∈ W, if v ∈ Scut then (1 : ℤ) else 0) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = 9 * (W.card : ℤ) + ((evenActive C).card : ℤ) + (Scut.card : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm,
                Finset.sum_ite_mem, Finset.inter_eq_right.mpr hevC_subW, Finset.sum_const, nsmul_eq_mul, mul_one,
                Finset.sum_ite_mem, Finset.inter_eq_right.mpr hScut_subW, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = 9 * (W.card : ℤ) + 3 + (Scut.card : ℤ) := by rw [hSET.2.1]; norm_num
    let d : V → ℤ := fun v => if v ∈ W then vWeightT5_8 (nbr G v).card else 0
    have hd_sum : ∑ v : V, d v = 9 * (W.card : ℤ) + 3 + (Scut.card : ℤ) := by
      rw [← hW_sum, ← Finset.sum_filter]
      congr 1; ext v; simp
    rw [← hd_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hvW : v ∈ W
    · have h0 : nbr H v = ∅ := by ext z; simp [H, restrictGraph, mem_nbr, mem_compl, hvW]
      simp only [d, hvW, ite_true, h0, card_empty, vWeightT5_8_zero, zero_add, le_refl]
    · simp only [d, hvW, ite_false, add_zero]
      by_cases hvU : v ∈ U
      · obtain ⟨_, _, w0, hw0W, hGw0v⟩ := mem_filter.mp hvU
        have hvE : v ∈ evenActive G := (hcut_spec w0 hw0W v hvW hGw0v).2.1
        have hv_ev := mem_evenActive_iff_bs.mp hvE
        rw [vWeightT5_8_even_pos hv_ev.1 hv_ev.2]
        exact vWeightT5_8_le_10 _
      · have hnbr_eq : nbr H v = nbr G v := by
          ext z; simp only [H, restrictGraph, mem_nbr, mem_compl]
          refine ⟨fun h => h.1, fun hG => ⟨hG, hvW, fun hzW => ?_⟩⟩
          exact hvU (mem_filter.mpr ⟨mem_univ v, hvW, z, hzW, hG.symm⟩)
        rw [hnbr_eq]
  have h1 := scoreTheta5_8_eq_vWeight H; have h2 := scoreTheta5_8_eq_vWeight G
  rw [hK3H, Nat.cast_zero, mul_zero, add_zero] at h1
  rw [hK3G, Nat.cast_zero, mul_zero, add_zero] at h2
  have hstrict : 16 * ((W.card + 1) / 2) < 9 * W.card + 3 + Scut.card := by omega
  exact ⟨V, inferInstance, H, (W.card + 1) / 2, Or.inl (by omega), by omega,
    lift_remove_set_cut_le5 hSET hW_act
      (fun v hv u hu hG => ⟨(hcut_spec v hv u hu hG).1, (hcut_spec v hv u hu hG).2.2.2⟩)
      hcut_pos hcut_le5⟩

end Theta5_8SmallSETCuts

/-! ## Section 4: Single-Round Even-Star Deletion (`k ≥ 9`) and Disjoint Reserve Accounting -/

section Theta5_8StarDeletionAndPay

universe u
variable {V : Type u} [Fintype V]

/-- State invariant during Stage 2 single-round greedy even-star deletion (`k ≥ 9`). -/
private structure StarDelState (G F : SimpleGraph V) (C_sel L_used : Finset V) (R_cost : ℕ) : Prop where
  sub : F ≤ G
  disj : Disjoint C_sel L_used
  cent_spec : ∀ c ∈ C_sel, c ∈ evenActive G ∧ 10 ≤ (nbr G c).card ∧ evenNbr F c = ∅
  leaf_spec : ∀ l ∈ L_used, l ∈ evenActive G ∧ (nbr F l).card % 2 = 1
  untouched : ∀ v : V, v ∉ C_sel → v ∉ L_used → nbr F v = nbr G v
  del_spec : ∀ a b : V, G.Adj a b → ¬ F.Adj a b → (a ∈ C_sel ∧ b ∈ L_used) ∨ (b ∈ C_sel ∧ a ∈ L_used)
  leaf_uniq : ∀ l ∈ L_used, ∀ c1 c2 : V, G.Adj l c1 → ¬ F.Adj l c1 → G.Adj l c2 → ¬ F.Adj l c2 → c1 = c2
  lift : Lift F G R_cost
  budget : 6 * OddVertexCount G + 48 * R_cost + L_used.card ≤ 6 * OddVertexCount F

private lemma star_del_init (G : SimpleGraph V) : StarDelState G G ∅ ∅ 0 :=
  ⟨le_rfl, Finset.disjoint_empty_left _, fun _ h => by simp at h, fun _ h => by simp at h,
    fun _ _ _ => rfl, fun _ _ h1 h2 => (h2 h1).elim, fun _ h => by simp at h,
    fun P hP => ⟨P, hP, by omega⟩, by simp⟩

private lemma star_del_step {G F : SimpleGraph V} {C_sel L_used : Finset V} {R_cost : ℕ}
    (hs : StarDelState G F C_sel L_used R_cost)
    {c0 : V} (hc0E : c0 ∈ evenActive F) (hc0_out : c0 ∉ C_sel)
    (hc0_ge9 : 9 ≤ (evenNbr F c0).card) :
    let Z := evenNbr F c0
    StarDelState G (deleteStar F c0 Z) (insert c0 C_sel) (L_used ∪ Z) (R_cost + (Z.card / 2 + 8) / 9) := by
  let Z := evenNbr F c0
  let F' := deleteStar F c0 Z
  have hZsub : Z ⊆ nbr F c0 := filter_subset _ _
  have hc0Z : c0 ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hZeven : ∀ z ∈ Z, 0 < (nbr F z).card ∧ (nbr F z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2
  have hc0_notL : c0 ∉ L_used := fun h => by
    have := (hs.leaf_spec c0 h).2; have := (mem_evenActive_iff_bs.mp hc0E).2; omega
  have hdisj_CZ : Disjoint C_sel Z := Finset.disjoint_left.mpr fun c hcC hcZ => by
    have hFc0c : F.Adj c0 c := (mem_evenNbr_iff_bs.mp hcZ).1
    have hmem : c0 ∈ evenNbr F c := mem_evenNbr_iff_bs.mpr ⟨hFc0c.symm, hc0E⟩
    rw [(hs.cent_spec c hcC).2.2] at hmem; simp at hmem
  have hdisj_LZ : Disjoint L_used Z := Finset.disjoint_left.mpr fun l hlL hlZ => by
    have := (hs.leaf_spec l hlL).2; have := (hZeven l hlZ).2; omega
  have hdegF' : ∀ v : V, (nbr F' v).card =
      if v = c0 then (nbr F c0).card - Z.card else if v ∈ Z then (nbr F v).card - 1 else (nbr F v).card :=
    fun v => card_nbr_deleteStar hZsub v
  have hnbrF'_out : ∀ v : V, v ≠ c0 → v ∉ Z → nbr F' v = nbr F v := fun v hvc hvZ => by
    ext w; simp only [F', deleteStar, deleteEdges, mem_nbr]
    refine ⟨fun h => h.1, fun hF => ⟨hF, fun ⟨z, hzZ, hEq⟩ => ?_⟩⟩
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hvc h1
    · exact hvZ (h1 ▸ hzZ)
  have hF'_le : F' ≤ F := fun _ _ h => h.1
  have hev_sub : evenActive F' ⊆ evenActive F := fun v hv => by
    obtain ⟨hpos', hev'⟩ := mem_evenActive_iff_bs.mp hv
    by_cases hvc : v = c0
    · exact hvc ▸ hc0E
    · by_cases hvZ : v ∈ Z
      · rw [hdegF' v, if_neg hvc, if_pos hvZ] at hev'; have := hZeven v hvZ; omega
      · rw [hnbrF'_out v hvc hvZ] at hpos' hev'; exact mem_evenActive_iff_bs.mpr ⟨hpos', hev'⟩
  have hXodd : ∀ y ∈ nbr F c0, y ∉ Z → (nbr F y).card % 2 = 1 := fun y hy hyZ => by
    have hFc0y := (mem_nbr F).mp hy
    have hpos : 0 < (nbr F y).card := card_pos.mpr ⟨c0, (mem_nbr F).mpr hFc0y.symm⟩
    by_contra hne
    exact hyZ (mem_evenNbr_iff_bs.mpr ⟨hFc0y, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
  have hodd_step : OddVertexCount F' = OddVertexCount F + Z.card + Z.card % 2 := by
    have hF_sum := oddVertexCount_eq_sum F
    have hF'_sum := oddVertexCount_eq_sum F'
    let d : V → ℕ := fun v => if v = c0 then Z.card % 2 else if v ∈ Z then 1 else 0
    have hd_sum : ∑ v : V, d v = Z.card % 2 + Z.card := by
      have hsp : ∑ v : V, d v =
          (∑ v : V, if v = c0 then Z.card % 2 else 0) + (∑ v : V, if v ∈ Z then (1 : ℕ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvc : v = c0
        · subst hvc; simp [d, hc0Z]
        · by_cases hvZ : v ∈ Z <;> simp [d, hvc, hvZ]
      rw [hsp, Finset.sum_ite_eq' Finset.univ c0, if_pos (mem_univ c0),
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    have hpt : ∀ v : V,
        (if (nbr F' v).card % 2 = 1 then 1 else 0) =
          (if (nbr F v).card % 2 = 1 then 1 else 0) + d v := fun v => by
      rw [hdegF' v]
      by_cases hvc : v = c0
      · subst hvc
        have hc_ev := (mem_evenActive_iff_bs.mp hc0E).2
        have hle : Z.card ≤ (nbr F v).card := card_le_card hZsub
        simp only [d, ite_true]
        by_cases hpar : Z.card % 2 = 1
        · rw [if_pos (by omega), if_neg (by omega), hpar]
        · rw [if_neg (by omega), if_neg (by omega), show Z.card % 2 = 0 by omega]
      · by_cases hvZ : v ∈ Z
        · have hz_ev := hZeven v hvZ
          simp only [d, hvc, hvZ, ite_false, ite_true]
          rw [if_pos (by omega), if_neg (by omega)]
        · simp only [d, hvc, hvZ, ite_false, add_zero]
    have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun v _ => hpt v)
    rw [Finset.sum_add_distrib, ← hF'_sum, ← hF_sum, hd_sum] at htot
    omega
  refine ⟨fun _ _ h => hs.sub h.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `disj`
    rw [Finset.disjoint_insert_left, Finset.disjoint_union_right]
    exact ⟨by rw [mem_union, not_or]; exact ⟨hc0_notL, hc0Z⟩, hs.disj, hdisj_CZ⟩
  · -- `cent_spec`
    intro c hc
    rcases mem_insert.mp hc with hcc0 | hcC
    · rw [hcc0]
      have hc0_nbr : nbr F c0 = nbr G c0 := hs.untouched c0 hc0_out hc0_notL
      have hc0_evG : c0 ∈ evenActive G := mem_evenActive_iff_bs.mpr (hc0_nbr ▸ mem_evenActive_iff_bs.mp hc0E)
      have hc0_ge10 : 10 ≤ (nbr G c0).card := by
        have hle : Z.card ≤ (nbr F c0).card := card_le_card hZsub
        have hZ9 : 9 ≤ Z.card := hc0_ge9
        have hev := (mem_evenActive_iff_bs.mp hc0_evG).2
        rw [← hc0_nbr] at hev ⊢; omega
      refine ⟨hc0_evG, hc0_ge10, ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
      obtain ⟨hF'cw, hwE'⟩ := mem_evenNbr_iff_bs.mp hw
      exact hF'cw.2 ⟨w, mem_evenNbr_iff_bs.mpr ⟨hF'cw.1, hev_sub hwE'⟩, rfl⟩
    · have hsp := hs.cent_spec c hcC
      refine ⟨hsp.1, hsp.2.1, ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
      obtain ⟨hF'cw, hwE'⟩ := mem_evenNbr_iff_bs.mp hw
      have hmem : w ∈ evenNbr F c := mem_evenNbr_iff_bs.mpr ⟨hF'cw.1, hev_sub hwE'⟩
      rw [hsp.2.2] at hmem; simp at hmem
  · -- `leaf_spec`
    intro l hl
    rcases mem_union.mp hl with hlL | hlZ
    · have hl_nec0 : l ≠ c0 := fun h => hc0_notL (h ▸ hlL)
      have hl_notZ : l ∉ Z := Finset.disjoint_left.mp hdisj_LZ hlL
      have hsp := hs.leaf_spec l hlL
      exact ⟨hsp.1, by rw [hnbrF'_out l hl_nec0 hl_notZ]; exact hsp.2⟩
    · have hl_notC : l ∉ C_sel := Finset.disjoint_right.mp hdisj_CZ hlZ
      have hl_notL : l ∉ L_used := Finset.disjoint_right.mp hdisj_LZ hlZ
      have hl_nbr : nbr F l = nbr G l := hs.untouched l hl_notC hl_notL
      have hl_evF := hZeven l hlZ
      refine ⟨mem_evenActive_iff_bs.mpr (hl_nbr ▸ hl_evF), ?_⟩
      rw [hdegF' l, if_neg (fun h : l = c0 => hc0Z (h ▸ hlZ)), if_pos hlZ]; omega
  · -- `untouched`
    intro v hvC hvL
    simp only [mem_insert, mem_union, not_or] at hvC hvL
    exact (hnbrF'_out v hvC.1 hvL.2).trans (hs.untouched v hvC.2 hvL.1)
  · -- `del_spec`
    intro a b hGab hnoF'
    by_cases hFab : F.Adj a b
    · have hdel : ∃ z ∈ Z, s(a, b) = s(c0, z) := by
        by_contra hnone; exact hnoF' ⟨hFab, hnone⟩
      obtain ⟨z, hzZ, hEq⟩ := hdel
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨mem_insert_self _ _, mem_union_right _ hzZ⟩
      · exact Or.inr ⟨mem_insert_self _ _, mem_union_right _ hzZ⟩
    · rcases hs.del_spec a b hGab hFab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨mem_insert_of_mem h1, mem_union_left _ h2⟩
      · exact Or.inr ⟨mem_insert_of_mem h1, mem_union_left _ h2⟩
  · -- `leaf_uniq`
    intro l hl c1 c2 hG1 hno1 hG2 hno2
    rcases mem_union.mp hl with hlL | hlZ
    · have hl_nec0 : l ≠ c0 := fun h => hc0_notL (h ▸ hlL)
      have hl_notZ : l ∉ Z := Finset.disjoint_left.mp hdisj_LZ hlL
      have h1 : ¬ F.Adj l c1 := fun hF => hno1 ((mem_nbr F').mp (hnbrF'_out l hl_nec0 hl_notZ ▸ (mem_nbr F).mpr hF))
      have h2 : ¬ F.Adj l c2 := fun hF => hno2 ((mem_nbr F').mp (hnbrF'_out l hl_nec0 hl_notZ ▸ (mem_nbr F).mpr hF))
      exact hs.leaf_uniq l hlL c1 c2 hG1 h1 hG2 h2
    · have hl_notC : l ∉ C_sel := Finset.disjoint_right.mp hdisj_CZ hlZ
      have hl_notL : l ∉ L_used := Finset.disjoint_right.mp hdisj_LZ hlZ
      have hl_nbr : nbr F l = nbr G l := hs.untouched l hl_notC hl_notL
      have hF1 : F.Adj l c1 := (mem_nbr F).mp (hl_nbr ▸ (mem_nbr G).mpr hG1)
      have hF2 : F.Adj l c2 := (mem_nbr F).mp (hl_nbr ▸ (mem_nbr G).mpr hG2)
      have hdel1 : ∃ z ∈ Z, s(l, c1) = s(c0, z) := by by_contra h; exact hno1 ⟨hF1, h⟩
      have hdel2 : ∃ z ∈ Z, s(l, c2) = s(c0, z) := by by_contra h; exact hno2 ⟨hF2, h⟩
      obtain ⟨z1, _, hEq1⟩ := hdel1; obtain ⟨z2, _, hEq2⟩ := hdel2
      have hl_nec0 : l ≠ c0 := fun h => hc0Z (h ▸ hlZ)
      have hc1 : c1 = c0 := by rw [Sym2.eq_iff] at hEq1; rcases hEq1 with ⟨h, _⟩ | ⟨_, h⟩; exact (hl_nec0 h).elim; exact h
      have hc2 : c2 = c0 := by rw [Sym2.eq_iff] at hEq2; rcases hEq2 with ⟨h, _⟩ | ⟨_, h⟩; exact (hl_nec0 h).elim; exact h
      exact hc1.trans hc2.symm
  · -- `lift`
    intro P0 hP0
    obtain ⟨P1, hP1, hP1len⟩ := star_batch9_lift hZsub hZeven hXodd P0 hP0
    obtain ⟨P2, hP2, hP2len⟩ := hs.lift P1 hP1
    exact ⟨P2, hP2, by change P2.length ≤ P0.length + (R_cost + (Z.card / 2 + 8) / 9); omega⟩
  · -- `budget`: `6 * o(G) + 48 * R' + |L_used'| ≤ 6 * o(F')`!
    change 6 * OddVertexCount G + 48 * (R_cost + (Z.card / 2 + 8) / 9) + (L_used ∪ Z).card ≤ 6 * OddVertexCount F'
    have hZ9 : 9 ≤ Z.card := hc0_ge9
    have hLcard : (L_used ∪ Z).card = L_used.card + Z.card := Finset.card_union_of_disjoint hdisj_LZ
    have hstep_ineq : 48 * ((Z.card / 2 + 8) / 9) + Z.card ≤ 6 * (Z.card + Z.card % 2) := by omega
    have hbud := hs.budget
    omega

/-- Run single-round even-star deletion (`k ≥ 9`) to termination by induction on `(Finset.univ \ C_sel).card`. -/
private lemma star_del_loop {G : SimpleGraph V} :
    ∀ (m : ℕ) (F : SimpleGraph V) (C_sel L_used : Finset V) (R_cost : ℕ),
      (Finset.univ \ C_sel).card ≤ m →
      StarDelState G F C_sel L_used R_cost →
      ∃ (F' : SimpleGraph V) (C_sel' L_used' : Finset V) (R_cost' : ℕ),
        StarDelState G F' C_sel' L_used' R_cost' ∧
        (∀ c ∈ evenActive F', c ∉ C_sel' → (evenNbr F' c).card ≤ 8) := by
  intro m
  induction m with
  | zero =>
    intro F C_sel L_used R_cost hm hs
    refine ⟨F, C_sel, L_used, R_cost, hs, fun c _ hc => ?_⟩
    have hpos : 0 < (Finset.univ \ C_sel).card := Finset.card_pos.mpr ⟨c, mem_sdiff.mpr ⟨mem_univ c, hc⟩⟩
    omega
  | succ m ih =>
    intro F C_sel L_used R_cost hm hs
    by_cases hex : ∃ c ∈ evenActive F, c ∉ C_sel ∧ 9 ≤ (evenNbr F c).card
    · obtain ⟨c0, hc0E, hc0_out, hc0_ge9⟩ := hex
      have hcard_lt : (Finset.univ \ insert c0 C_sel).card ≤ m := by
        have hEq : Finset.univ \ insert c0 C_sel = (Finset.univ \ C_sel).erase c0 := by
          ext v; simp [mem_sdiff, mem_erase, mem_insert]
        rw [hEq, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ c0, hc0_out⟩)]; omega
      exact ih _ (insert c0 C_sel) _ _ hcard_lt (star_del_step hs hc0E hc0_out hc0_ge9)
    · push Not at hex
      exact ⟨F, C_sel, L_used, R_cost, hs, fun c hcE hc_out => by have := hex c hcE hc_out; omega⟩

/-- **Stage 2 Terminal Bound (`star_del_bound_theta5_8`):**
    When `G` is active-connected, non-SET, satisfies `NoStage2SETCut5_8 G`, and every even vertex of
    degree `D ≥ 10` satisfies the reserve lower bound `12 ≤ 3 * h + (D - h - 8)`, single-round
    even-star deletion + Stage 1 (`bound_separated_packing_5_8`) + disjoint reserve accounting yields
    `16 * P.length + OddVertexCount G ≤ 10 * NonIsolatedCount G`! -/
private lemma star_del_bound_theta5_8 {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoStage2SETCut5_8 G)
    (hres : ∀ v ∈ evenActive G, 10 ≤ (nbr G v).card →
      12 ≤ 3 * (nbr G v \ evenNbr G v).card + ((nbr G v).card - (nbr G v \ evenNbr G v).card - 8)) :
    ∃ P : List (List V), PathDecomposition G P ∧
      16 * P.length + OddVertexCount G ≤ 10 * NonIsolatedCount G := by
  obtain ⟨F, C_sel, L_used, R_cost, hs, hterm⟩ :=
    star_del_loop (Fintype.card V) G ∅ ∅ 0 (by simp) (star_del_init G)
  let pay : V → ℕ := fun v => if (nbr G v).card % 2 = 1 then 3 else if v ∈ L_used then 1 else 0
  have hpay_tot : ∑ v : V, pay v = 3 * OddVertexCount G + L_used.card := by
    have hsp : ∑ v : V, pay v =
        (∑ v : V, if (nbr G v).card % 2 = 1 then (3 : ℕ) else 0) +
        (∑ v : V, if v ∈ L_used then (1 : ℕ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hodd : (nbr G v).card % 2 = 1
      · have hv_notL : v ∉ L_used := fun hL => by
          have := (mem_evenActive_iff_bs.mp (hs.leaf_spec v hL).1).2; omega
        simp [pay, hodd, hv_notL]
      · by_cases hvL : v ∈ L_used <;> simp [pay, hodd, hvL]
    rw [hsp, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    rw [oddVertexCount_eq_sum G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  let F_set : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter (IsSETComp5_8 F)
  obtain ⟨A, hA_pack, hA_pos, hA_eq⟩ := exists_optimal_sep_packing F
  -- Helper: every vertex `x` inside a SET component `K` of `F` has `(evenNbr F x).card ≤ 3`!
  have hSET_ev_le3 : ∀ K ∈ F_set, ∀ x ∈ K, (evenNbr F x).card ≤ 3 := by
    intro K hK x hxK
    have hKC : IsSETComp5_8 F K := (mem_filter.mp hK).2
    have hsub : evenNbr F x ⊆ evenActive (restrictGraph F K) := fun y hy => by
      obtain ⟨hFxy, hyEF⟩ := mem_evenNbr_iff_bs.mp hy
      have hyK : y ∈ K := hKC.2.1 x hxK y hFxy
      exact mem_evenActive_iff_bs.mpr (by rw [isSETComp5_8_nbr_eq hKC hyK]; exact mem_evenActive_iff_bs.mp hyEF)
    exact (card_le_card hsub).trans (le_of_eq hKC.2.2.2.2.1)
  -- Claim A: every SET component `K ∈ F_set` has `6 ≤ ∑ v ∈ K, pay v`!
  have hpay_SET : ∀ K ∈ F_set, 6 ≤ ∑ v ∈ K, pay v := by
    intro K hK
    have hKC : IsSETComp5_8 F K := (mem_filter.mp hK).2
    have hK_notC : ∀ v ∈ K, v ∉ C_sel := fun v hvK hvC =>
      not_mem_isSETComp5_8_of_evenNbr_lt_two hKC (by rw [(hs.cent_spec v hvC).2.2, card_empty]; omega) hvK
    have hreq : restrictGraph G K = restrictGraph F K := by
      ext a b; simp only [restrictGraph]
      constructor
      · rintro ⟨hG, haK, hbK⟩
        refine ⟨?_, haK, hbK⟩
        by_contra hnoF
        rcases hs.del_spec a b hG hnoF with ⟨haC, _⟩ | ⟨hbC, _⟩
        · exact hK_notC a haK haC
        · exact hK_notC b hbK hbC
      · rintro ⟨hF, haK, hbK⟩; exact ⟨hs.sub hF, haK, hbK⟩
    have hK_actG : ∀ v ∈ K, v ∈ active (restrictGraph G K) := fun v hvK => by
      rw [hreq]; exact mem_filter.mpr ⟨mem_univ v, by rw [isSETComp5_8_nbr_eq hKC hvK]; exact (mem_filter.mp (hKC.2.2.1 v hvK)).2⟩
    have hcut_specK : ∀ v ∈ K, ∀ u1 ∉ K, G.Adj v u1 →
        (nbr (restrictGraph G K) v).card % 2 = 1 ∧
        u1 ∈ evenActive G ∧ 10 ≤ (nbr G u1).card ∧
        (∀ u2 ∉ K, G.Adj v u2 → u2 = u1) ∧ v ∈ L_used := by
      intro v hvK u1 hu1K hGvu1
      have hnoF1 : ¬ F.Adj v u1 := fun hF => hu1K (hKC.2.1 v hvK u1 hF)
      have hcu : u1 ∈ C_sel ∧ v ∈ L_used := by
        rcases hs.del_spec v u1 hGvu1 hnoF1 with ⟨hvC, _⟩ | h
        · exact (hK_notC v hvK hvC).elim
        · exact h
      have hcent := hs.cent_spec u1 hcu.1
      have hleaf := hs.leaf_spec v hcu.2
      refine ⟨by rw [hreq, isSETComp5_8_nbr_eq hKC hvK]; exact hleaf.2, hcent.1, hcent.2.1, ?_, hcu.2⟩
      intro u2 hu2K hGvu2
      have hnoF2 : ¬ F.Adj v u2 := fun hF => hu2K (hKC.2.1 v hvK u2 hF)
      exact hs.leaf_uniq v hcu.2 u2 u1 hGvu2 hnoF2 hGvu1 hnoF1
    let Scut := K.filter fun v => ∃ u ∉ K, G.Adj v u
    have hScut_pos : 1 ≤ Scut.card := by
      by_contra h0
      have hclosedG : ∀ v ∈ K, ∀ u : V, G.Adj v u → u ∈ K := fun v hvK u hGvu => by
        by_contra huK
        have : 0 < Scut.card := Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hvK, u, huK, hGvu⟩⟩
        omega
      obtain ⟨v0, hv0K⟩ := hKC.1
      have hv0_actG : v0 ∈ active G := by
        obtain ⟨z, hz⟩ := (mem_active_iff F).mp (hKC.2.2.1 v0 hv0K)
        exact (mem_active_iff G).mpr ⟨z, hs.sub hz⟩
      have hactG_eq : active G = K := by
        ext w; constructor
        · intro hw; obtain ⟨Wlk⟩ := hconn v0 hv0_actG w hw; exact walk_stays_in_closed_5_8 hclosedG Wlk hv0K
        · intro hwK; obtain ⟨z, hz⟩ := (mem_active_iff F).mp (hKC.2.2.1 w hwK)
          exact (mem_active_iff G).mpr ⟨z, hs.sub hz⟩
      have hGeq : restrictGraph G K = G := by
        ext a b; exact ⟨fun h => h.1, fun hG => ⟨hG, hactG_eq ▸ (mem_active_iff G).mpr ⟨b, hG⟩, hactG_eq ▸ (mem_active_iff G).mpr ⟨a, hG.symm⟩⟩⟩
      exact hnoSET (hGeq ▸ hreq.symm ▸ hKC.2.2.2)
    have hK_ge5 : 5 ≤ K.card := by
      obtain ⟨v0, hv0S⟩ := Finset.card_pos.mp (by omega : 0 < Scut.card)
      obtain ⟨hv0K, u0, hu0K, hGv0u0⟩ := mem_filter.mp hv0S
      have hv0_oddC : (nbr (restrictGraph G K) v0).card % 2 = 1 := (hcut_specK v0 hv0K u0 hu0K hGv0u0).1
      have hSETK : IsSET (restrictGraph G K) := hreq.symm ▸ hKC.2.2.2
      have hactK : active (restrictGraph G K) = K := by
        ext v; constructor
        · intro hv; obtain ⟨z, hz⟩ := (mem_active_iff _).mp hv; exact hz.2.1
        · exact hK_actG v
      have hK_odd : K.card % 2 = 1 := by
        have := isSET_nonIsolatedCount_odd hSETK
        unfold NonIsolatedCount at this; rw [hactK] at this; exact this.2
      have hev_ssub : evenActive (restrictGraph G K) ⊂ K := by
        rw [Finset.ssubset_iff_of_subset (fun v hv => hactK ▸ mem_filter.mpr ⟨mem_univ v, (mem_evenActive_iff_bs.mp hv).1⟩)]
        refine ⟨v0, hv0K, fun hv0E => ?_⟩
        have := (mem_evenActive_iff_bs.mp hv0E).2; omega
      have hlt : 3 < K.card := by rw [← hSETK.2.1]; exact Finset.card_lt_card hev_ssub
      omega
    have hScut_ge6 : 6 ≤ Scut.card := by
      by_contra hlt
      exact hnocut K ⟨hreq.symm ▸ hKC.2.2.2, hK_actG, hK_ge5,
        fun v hv u hu hG => let h := hcut_specK v hv u hu hG; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
        hScut_pos, by change Scut.card ≤ 5; omega⟩
    calc 6 ≤ Scut.card := hScut_ge6
      _ = ∑ _v ∈ Scut, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ v ∈ Scut, pay v := Finset.sum_congr rfl fun v hv => by
          obtain ⟨hvK, u, huK, hGvu⟩ := mem_filter.mp hv
          have hvL : v ∈ L_used := (hcut_specK v hvK u huK hGvu).2.2.2.2
          have hv_evG := (mem_evenActive_iff_bs.mp (hs.leaf_spec v hvL).1).2
          simp [pay, hvL, show (nbr G v).card % 2 ≠ 1 by omega]
      _ ≤ ∑ v ∈ K, pay v := Finset.sum_le_sum_of_subset (filter_subset _ _)
  -- Claim B: every packed clique `S ∈ A` has `6 * sepCliqueWeight F S ≤ ∑ u ∈ closedNbr F S, pay u`!
  have hpay_clq : ∀ S ∈ A, 6 * sepCliqueWeight F S ≤ ∑ u ∈ closedNbr F S, pay u := by
    intro S hSA
    have hSp := mem_of_sepCliqueWeight_pos (hA_pos S hSA)
    have hSne : S.Nonempty := Finset.card_pos.mp (by rcases hSp.1 with h | h <;> have := h.1 <;> omega)
    obtain ⟨v0, hv0S⟩ := hSne
    have hv0_sp := hSp.2 v0 hv0S
    have hv0_notC : v0 ∉ C_sel := fun h => by
      have := (hs.cent_spec v0 h).2.2; rw [this, card_empty] at hv0_sp; omega
    have hv0_notL : v0 ∉ L_used := fun h => by
      have := (hs.leaf_spec v0 h).2; have := (mem_evenActive_iff_bs.mp hv0_sp.1).2; omega
    have hv0_nbr : nbr F v0 = nbr G v0 := hs.untouched v0 hv0_notC hv0_notL
    have hv0_evG : v0 ∈ evenActive G := mem_evenActive_iff_bs.mpr (hv0_nbr ▸ mem_evenActive_iff_bs.mp hv0_sp.1)
    have hv0_ge10 : 10 ≤ (nbr G v0).card := hv0_nbr ▸ hv0_sp.2.2
    have hv0_evF8 : (evenNbr F v0).card ≤ 8 := hterm v0 hv0_sp.1 hv0_notC
    let O0 := nbr G v0 \ evenNbr G v0
    let E0 := evenNbr G v0 \ evenNbr F v0
    have hdisj_OE : Disjoint O0 E0 := Finset.disjoint_left.mpr fun u h1 h2 =>
      (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
    have hsub_closed : O0 ∪ E0 ⊆ closedNbr F S := fun u hu => by
      have huG : u ∈ nbr G v0 := by
        rcases mem_union.mp hu with h1 | h2
        · exact (mem_sdiff.mp h1).1
        · exact filter_subset _ _ (mem_sdiff.mp h2).1
      exact mem_closedNbr.mpr (Or.inr ⟨v0, hv0S, (mem_nbr F).mp (hv0_nbr.symm ▸ huG)⟩)
    have hO0_pay : ∀ u ∈ O0, pay u = 3 := fun u hu => by
      obtain ⟨huG, hu_notE⟩ := mem_sdiff.mp hu
      have hpos : 0 < (nbr G u).card := card_pos.mpr ⟨v0, (mem_nbr G).mpr ((mem_nbr G).mp huG).symm⟩
      have hodd : (nbr G u).card % 2 = 1 := by
        by_contra hne
        exact hu_notE (mem_evenNbr_iff_bs.mpr ⟨(mem_nbr G).mp huG, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
      simp [pay, hodd]
    have hE0_pay : ∀ u ∈ E0, pay u = 1 := fun u hu => by
      obtain ⟨huEG, hu_notEF⟩ := mem_sdiff.mp hu
      obtain ⟨hGv0u, hu_evG⟩ := mem_evenNbr_iff_bs.mp huEG
      have hFv0u : F.Adj v0 u := (mem_nbr F).mp (hv0_nbr.symm ▸ (mem_nbr G).mpr hGv0u)
      have hu_not_evF : u ∉ evenActive F := fun h => hu_notEF (mem_evenNbr_iff_bs.mpr ⟨hFv0u, h⟩)
      have hu_notC : u ∉ C_sel := fun huC => by
        have hmem : v0 ∈ evenNbr F u := mem_evenNbr_iff_bs.mpr ⟨hFv0u.symm, hv0_sp.1⟩
        rw [(hs.cent_spec u huC).2.2] at hmem; simp at hmem
      have huL : u ∈ L_used := by
        by_contra hu_notL
        exact hu_not_evF (mem_evenActive_iff_bs.mpr (hs.untouched u hu_notC hu_notL ▸ mem_evenActive_iff_bs.mp hu_evG))
      have hu_ev := (mem_evenActive_iff_bs.mp hu_evG).2
      simp [pay, huL, show (nbr G u).card % 2 ≠ 1 by omega]
    have hE0_card : (nbr G v0).card - O0.card - 8 ≤ E0.card := by
      have h1 : (evenNbr G v0).card = (nbr G v0).card - O0.card := by
        have hsd := Finset.card_sdiff_of_subset (filter_subset (· ∈ evenActive G) (nbr G v0))
        have hle : (evenNbr G v0).card ≤ (nbr G v0).card := card_le_card (filter_subset _ _)
        change O0.card = (nbr G v0).card - (evenNbr G v0).card at hsd
        omega
      have h2 : (evenNbr G v0).card - (evenNbr F v0).card ≤ E0.card := Finset.le_card_sdiff _ _
      omega
    have hw_le2 : sepCliqueWeight F S ≤ 2 := by unfold sepCliqueWeight; split_ifs <;> omega
    have h12 : 12 ≤ 3 * O0.card + E0.card := by
      have hr := hres v0 hv0_evG hv0_ge10
      change 12 ≤ 3 * O0.card + ((nbr G v0).card - O0.card - 8) at hr
      omega
    calc 6 * sepCliqueWeight F S ≤ 12 := by omega
      _ ≤ 3 * O0.card + E0.card := h12
      _ = (∑ u ∈ O0, pay u) + (∑ u ∈ E0, pay u) := by
          rw [Finset.sum_congr rfl hO0_pay, Finset.sum_const, smul_eq_mul, mul_comm,
            Finset.sum_congr rfl hE0_pay, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ u ∈ O0 ∪ E0, pay u := (Finset.sum_union hdisj_OE).symm
      _ ≤ ∑ u ∈ closedNbr F S, pay u := Finset.sum_le_sum_of_subset hsub_closed
  -- Claim C: pairwise disjointness of `F_set.biUnion id` and `A.biUnion (closedNbr F)`!
  have hdisj_FA : Disjoint (F_set.biUnion id) (A.biUnion (closedNbr F)) := by
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    obtain ⟨K, hK, huK⟩ := Finset.mem_biUnion.mp hu1
    obtain ⟨S, hS, huS⟩ := Finset.mem_biUnion.mp hu2
    have hKC : IsSETComp5_8 F K := (mem_filter.mp hK).2
    have hSp := mem_of_sepCliqueWeight_pos (hA_pos S hS)
    rcases mem_closedNbr.mp huS with hu_in_S | ⟨v, hvS, hFvu⟩
    · have h5 := (hSp.2 u hu_in_S).2.1; have h3 := hSET_ev_le3 K hK u huK; omega
    · have hvK : v ∈ K := hKC.2.1 u huK v hFvu.symm
      have h5 := (hSp.2 v hvS).2.1; have h3 := hSET_ev_le3 K hK v hvK; omega
  have hpay_bound : 6 * SETCompCount F + 6 * maxSepPackingWeight F ≤ 3 * OddVertexCount G + L_used.card := by
    rw [← hA_eq, ← hpay_tot]
    have hS_cnt : 6 * SETCompCount F = ∑ _K ∈ F_set, 6 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    have hW_cnt : 6 * sepPackingWeight F A = ∑ S ∈ A, 6 * sepCliqueWeight F S := by
      unfold sepPackingWeight; rw [Finset.mul_sum]
    calc 6 * SETCompCount F + 6 * sepPackingWeight F A
        = (∑ _K ∈ F_set, 6) + (∑ S ∈ A, 6 * sepCliqueWeight F S) := by rw [hS_cnt, hW_cnt]
      _ ≤ (∑ K ∈ F_set, ∑ v ∈ K, pay v) + (∑ S ∈ A, ∑ u ∈ closedNbr F S, pay u) :=
          add_le_add (Finset.sum_le_sum hpay_SET) (Finset.sum_le_sum hpay_clq)
      _ = (∑ v ∈ F_set.biUnion id, pay v) + (∑ u ∈ A.biUnion (closedNbr F), pay u) := by
          rw [← Finset.sum_biUnion (fun K1 h1 K2 h2 hne => isSETComp5_8_disjoint (mem_filter.mp h1).2 (mem_filter.mp h2).2 hne),
            ← Finset.sum_biUnion (fun S1 h1 S2 h2 hne => hA_pack S1 h1 S2 h2 hne)]; rfl
      _ = ∑ v ∈ (F_set.biUnion id) ∪ (A.biUnion (closedNbr F)), pay v := (Finset.sum_union hdisj_FA).symm
      _ ≤ ∑ v : V, pay v := Finset.sum_le_sum_of_subset (subset_univ _)
  -- Invoke Stage 1 (`bound_separated_packing_5_8 F`), lift via `hs.lift`, and close by `omega`!
  obtain ⟨P0, hP0, hP0_b⟩ := bound_separated_packing_5_8 F
  obtain ⟨P, hP, hPlen⟩ := hs.lift P0 hP0
  have hnF_le : NonIsolatedCount F ≤ NonIsolatedCount G := card_le_card fun v hv => by
    obtain ⟨w, hw⟩ := (mem_active_iff F).mp hv; exact (mem_active_iff G).mpr ⟨w, hs.sub hw⟩
  have hbud := hs.budget
  exact ⟨P, hP, by omega⟩

end Theta5_8StarDeletionAndPay

/-! ## Section 5: Stage 2 Main Lexicographic Induction (`bound_5_8_internal`) & Official Bridge -/

section Theta5_8MainAndBridge

universe u

private def BoundTheta5_8At (s e : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    scoreTheta5_8 G = s → edgeCount G = e →
    ∃ P : List (List V), PathDecomposition G P ∧ 16 * P.length ≤ scoreTheta5_8 G

private lemma bound_theta5_8_lex : ∀ s e : ℕ, BoundTheta5_8At.{u} s e := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ihs =>
    intro e
    induction e using Nat.strongRecOn with
    | ind e ihe =>
      intro V _ G hs he
      have apply_red : ReductionTheta5_8 G →
          ∃ P : List (List V), PathDecomposition G P ∧ 16 * P.length ≤ scoreTheta5_8 G := by
        rintro ⟨W, _, H, b, hprog, hdrop, hlift⟩
        have hH : ∃ P0 : List (List W), PathDecomposition H P0 ∧ 16 * P0.length ≤ scoreTheta5_8 H := by
          rcases hprog with hlt | ⟨heq_s, he_lt⟩
          · exact ihs (scoreTheta5_8 H) (hs ▸ hlt) (edgeCount H) W H rfl rfl
          · exact ihe (edgeCount H) (he ▸ he_lt) W H (heq_s.trans hs) rfl
        obtain ⟨P0, hP0, hP0_b⟩ := hH
        obtain ⟨P, hP, hPlen⟩ := hlift P0 hP0
        exact ⟨P, hP, by omega⟩
      -- 0. Empty graph.
      by_cases he0 : edgeCount G = 0
      · refine ⟨[], ⟨by simp, by simp, fun e' => ?_⟩, by simp⟩
        simp only [List.flatMap_nil, List.not_mem_nil, false_iff]
        intro hmem; have : 0 < edgeCount G := Finset.card_pos.mpr ⟨e', mem_filter.mpr ⟨mem_univ e', hmem⟩⟩; omega
      -- 1. Disconnected active graph: exact additive split!
      by_cases hconn : ActiveConnected G
      swap
      · obtain ⟨G1, G2, he1, he2, hsum_s, hjoin⟩ := split_nonconnected_theta5_8 hconn
        have h1 : ∃ P1 : List (List V), PathDecomposition G1 P1 ∧ 16 * P1.length ≤ scoreTheta5_8 G1 := by
          by_cases hlt : scoreTheta5_8 G1 < scoreTheta5_8 G
          · exact ihs (scoreTheta5_8 G1) (hs ▸ hlt) (edgeCount G1) V G1 rfl rfl
          · exact ihe (edgeCount G1) (he ▸ he1) V G1 (by omega) rfl
        have h2 : ∃ P2 : List (List V), PathDecomposition G2 P2 ∧ 16 * P2.length ≤ scoreTheta5_8 G2 := by
          by_cases hlt : scoreTheta5_8 G2 < scoreTheta5_8 G
          · exact ihs (scoreTheta5_8 G2) (hs ▸ hlt) (edgeCount G2) V G2 rfl rfl
          · exact ihe (edgeCount G2) (he ▸ he2) V G2 (by omega) rfl
        obtain ⟨P1, hP1, hb1⟩ := h1; obtain ⟨P2, hP2, hb2⟩ := h2
        refine ⟨P1 ++ P2, hjoin P1 P2 hP1 hP2, ?_⟩
        rw [List.length_append]; omega
      -- 2. SET graph (`K_3` tight `32 = 32`, order `5` tight `50 = 50`, orders `≥ 7` strict slack)!
      by_cases hSET : IsSET G
      · obtain ⟨P, hP, hb⟩ := isSET_bound_theta5_8 hSET
        have := scoreTheta5_8_add G; exact ⟨P, hP, by omega⟩
      have hK3G : K3ComponentCount G = 0 := k3_zero_of_connected_not_isSET_5_8 hconn hSET
      -- 3. Triangle-bridge exclusion (`HasTriangleBridge5_8 G`)!
      by_cases hbr : HasTriangleBridge5_8 G
      · exact apply_red (red_theta5_8_k3_bridge hK3G hbr)
      -- 4. Degree cuts (`h = 0` for `D ∈ {10..18}`, `h = 1` for `D ∈ {10..16}`,
      --    `h = 2` for `D ∈ {10..14}`, `h = 3` for `D ∈ {10, 12}`)!
      by_cases hexH0 : ∃ x ∈ evenActive G, 10 ≤ (nbr G x).card ∧ (nbr G x).card ≤ 18 ∧
          (nbr G x \ evenNbr G x).card = 0
      · obtain ⟨x, hxE, hd10, hd18, hh0⟩ := hexH0
        exact apply_red (red_theta5_8_h0 hK3G hxE hd10 hd18 hh0)
      push Not at hexH0
      by_cases hexH1 : ∃ x ∈ evenActive G, 10 ≤ (nbr G x).card ∧ (nbr G x).card ≤ 16 ∧
          (nbr G x \ evenNbr G x).card = 1
      · obtain ⟨x, hxE, hd10, hd16, hh1⟩ := hexH1
        exact apply_red (red_theta5_8_h1 hK3G hbr hxE hd10 hd16 hh1)
      push Not at hexH1
      by_cases hexH2 : ∃ x ∈ evenActive G, 10 ≤ (nbr G x).card ∧ (nbr G x).card ≤ 14 ∧
          (nbr G x \ evenNbr G x).card = 2
      · obtain ⟨x, hxE, hd10, hd14, hh2⟩ := hexH2
        exact apply_red (red_theta5_8_h2 hK3G hxE hd10 hd14 hh2)
      push Not at hexH2
      by_cases hexH3 : ∃ x ∈ evenActive G, 10 ≤ (nbr G x).card ∧ (nbr G x).card ≤ 12 ∧
          (nbr G x \ evenNbr G x).card = 3
      · obtain ⟨x, hxE, hd10, hd12, hh3⟩ := hexH3
        exact apply_red (red_theta5_8_h3 hK3G hbr hxE hd10 hd12 hh3)
      push Not at hexH3
      have hres : ∀ v ∈ evenActive G, 10 ≤ (nbr G v).card →
          12 ≤ 3 * (nbr G v \ evenNbr G v).card + ((nbr G v).card - (nbr G v \ evenNbr G v).card - 8) := by
        intro v hv hd10
        have hev := (mem_evenActive_iff_bs.mp hv).2
        have hle : (nbr G v \ evenNbr G v).card ≤ (nbr G v).card := card_le_card sdiff_subset
        have h0 := fun h => hexH0 v hv hd10 h
        have h1 := fun h => hexH1 v hv hd10 h
        have h2 := fun h => hexH2 v hv hd10 h
        have h3 := fun h => hexH3 v hv hd10 h
        by_cases hc0 : (nbr G v \ evenNbr G v).card = 0
        · have : ¬ (nbr G v).card ≤ 18 := fun h => h0 h hc0; omega
        · by_cases hc1 : (nbr G v \ evenNbr G v).card = 1
          · have : ¬ (nbr G v).card ≤ 16 := fun h => h1 h hc1; omega
          · by_cases hc2 : (nbr G v \ evenNbr G v).card = 2
            · have : ¬ (nbr G v).card ≤ 14 := fun h => h2 h hc2; omega
            · by_cases hc3 : (nbr G v \ evenNbr G v).card = 3
              · have : ¬ (nbr G v).card ≤ 12 := fun h => h3 h hc3; omega
              · omega
      -- 5. Small SET cuts (`1 ≤ d ≤ 5` to even centres of degree `≥ 10`)!
      by_cases hexCut : ∃ W : Finset V, IsStage2SETCut5_8 G W
      · obtain ⟨W, hW⟩ := hexCut
        exact apply_red (red_theta5_8_small_set_cut hK3G hW)
      have hnocut : NoStage2SETCut5_8 G := fun W hW => hexCut ⟨W, hW⟩
      -- 6. Single-round even-star deletion (`k ≥ 9`) + Stage 1 (`bound_separated_packing_5_8`)!
      obtain ⟨P, hP, hb⟩ := star_del_bound_theta5_8 hconn hSET hnocut hres
      have := scoreTheta5_8_add G
      exact ⟨P, hP, by omega⟩

/-- **Unconditional Internal `5n/8` Potential Theorem:**
    Every finite simple graph `G` admits a path decomposition `P` satisfying
    `16 * P.length + OddVertexCount G ≤ 10 * NonIsolatedCount G + 2 * K3ComponentCount G`. -/
theorem bound_5_8_internal {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ P : List (List V), PathDecomposition G P ∧
      16 * P.length + OddVertexCount G ≤
        10 * NonIsolatedCount G + 2 * K3ComponentCount G := by
  obtain ⟨P, hP, hb⟩ := bound_theta5_8_lex (scoreTheta5_8 G) (edgeCount G) V G rfl rfl
  have := scoreTheta5_8_add G
  exact ⟨P, hP, by omega⟩

private lemma k3_zero_of_connected_ge_four_5_8 {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 4 ≤ Fintype.card V) :
    K3ComponentCount G = 0 := by
  by_contra hne
  obtain ⟨S, hSmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  have hT : TriangleComponent G S := (mem_filter.mp hSmem).2
  obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by rw [hT.1]; omega : 0 < S.card)
  have hex_out : ∃ y : V, y ∉ S := by
    by_contra hall; push Not at hall
    have hle : Fintype.card V ≤ S.card := card_le_card (fun v _ => hall v)
    have hS3 : S.card = 3 := hT.1
    omega
  obtain ⟨y, hy_notS⟩ := hex_out
  obtain ⟨W⟩ := hG x y
  exact hy_notS (walk_stays_in_closed_5_8 (fun u hu w hadj => ((hT.2 u hu w).mp hadj).1) W hxS)

/-- **Official Additive `5n/8` Bound (Bridged to `SimpleGraph.IsDecomposition`):**
    Every finite simple graph `G` admits a positive path decomposition `D` with
    `16 * D.card + OddVertexCount G ≤ 10 * NonIsolatedCount G + 2 * K3ComponentCount G`. -/
theorem main_5_8_bound {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ H = w.toSubgraph) ∧
      SimpleGraph.IsDecomposition G D ∧
      (∀ H ∈ D, H.edgeSet.Nonempty) ∧
      16 * D.card + OddVertexCount G ≤
        10 * NonIsolatedCount G + 2 * K3ComponentCount G := by
  obtain ⟨P, hP, hb⟩ := bound_5_8_internal G
  obtain ⟨D, hpaths, hdecomp, hnonemp, hcard⟩ := toOfficial hP
  exact ⟨D, hpaths, hdecomp, hnonemp, hcard ▸ hb⟩

/-- **Headline Unconditional `5n/8` Corollary (Connected Graphs on `n ≥ 4` Vertices):**
    Every connected finite simple graph `G` on `n ≥ 4` vertices decomposes into at most
    `⌊5 * n / 8⌋` (`0.625000n`) edge-disjoint positive-length simple paths. -/
theorem connected_n_ge_4_5_8_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hn : 4 ≤ Fintype.card V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ H = w.toSubgraph) ∧
      SimpleGraph.IsDecomposition G D ∧
      (∀ H ∈ D, H.edgeSet.Nonempty) ∧
      D.card ≤ 5 * Fintype.card V / 8 := by
  have ht0 : K3ComponentCount G = 0 := k3_zero_of_connected_ge_four_5_8 hG hn
  obtain ⟨D, hpaths, hdecomp, hnonemp, hb⟩ := main_5_8_bound G
  have hn_le : NonIsolatedCount G ≤ Fintype.card V := card_le_univ _
  rw [ht0] at hb
  exact ⟨D, hpaths, hdecomp, hnonemp, by omega⟩

end Theta5_8MainAndBridge

end
end Gallai
