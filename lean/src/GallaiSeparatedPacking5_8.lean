import GallaiPacket9

/-!
# GallaiSeparatedPacking5_8: Separated Clique Packing Theorem (`8 * pn(G) + o(G) <= 5n + s + W`)

Formalizes Part I (extended SET attachments `A1 <= 6`, `A2 <= 4`, `set_attach_le5`, `A3`, universal
`K_6 / K_7` separation) and Part II (Closed-Neighbourhood Separated Clique Packing Theorem) of
`papers/paper1-universal-5-8/MANUSCRIPT.md` strictly in stock Lean `4.33.1`:

- Section 1 (`SETAttachmentsAndSep67`):
  * `set_attach_A1_le6`: SET graph + 1 new centre with `1 <= |S| <= 6` odd contacts -> `<= m + 1` paths.
  * `set_attach_A2_le4`: SET graph + 2 new nonadjacent centres with disjoint `1 <= |S_x|, |S_y| <= 4`
    odd contacts -> `<= m + 1` paths.
  * `set_attach_le5`: SET graph + `1 <= |S| <= 5` odd contacts to arbitrary outside centres -> `<= m + 1` paths.
  * `set_attach_le6_two_centres`: SET graph + `1 <= |S| <= 6` odd contacts to `<= 2` outside centres -> `<= m + 1` paths.
  * `lift_remove_set_cut_le5` and `lift_remove_set_cut_two_centres`: `Lift (restrictGraph G Wᶜ) G ((W.card + 1) / 2)`.
  * `lift_P1_triangle_bridge`: `K_3` attached by a single bridge to an even vertex -> `Lift` at cost `1`.
  * `restore_shared_odd_nbr_67`: Universal Separation lift for ALL pairs `(|X|, |Z|) ∈ {(5,5), (5,6), (6,6)}`.
- Section 2 (`SepPackingPotentialAndTransfer`):
  * `IsSETComp5_8`, `SETCompCount`, `closedNbr`, `IsEvenClique5_8`, `sepCliqueWeight`,
    `IsSepCliquePacking`, `maxSepPackingWeight`, `scoreLambda5_8`, `ReductionLambda5_8`.
  * Transfer 1 (`maxSepPackingWeight_le_of_untouched`), Transfer 2 (`maxSepPackingWeight_le_of_set_cut`),
    base cases (`isSET_bound_lambda5_8`, `split_nonconnected_lambda5_8`), and `SETCompCount_zero_of_even_cut`.
- Section 3 (`LocalAndCliqueReductions5_8`):
  * `IsEvenSETCut5_8` / `red_sep_even_set_cut` (covering `P2`, `P5`, `A3`, and `d <= 5` multi-centre cuts).
  * All local degree reductions (`k >= 7`, `k = 1`, pure `d = k = 4, 6`, `R9`, `Split4`, `1-leaf F`, `F`,
    `H4TwoLeaf`, `R10`, `Deg4C23`, `Deg4ThreeCentre`, `Deg4Twin`).
  * Universal Separation (`red_sep_shared_odd_nbr_67`), `K_7 h_x = 2`, and `K_6 h_x = 1, 3` with zero packing loss.
- Section 4 (`TerminalAndMain5_8`):
  * `terminal_bound_sep_5_8` and main theorem `bound_separated_packing_5_8`:
    `8 * P.length + OddVertexCount G <= 5 * NonIsolatedCount G + SETCompCount G + maxSepPackingWeight G`.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Extended SET Attachments (`A1 <= 6`, `A2 <= 4`, `<= 5` Cut) and Universal Separation -/

section SETAttachmentsAndSep67

variable {V : Type*} [Fintype V]

private lemma independent_even_floor (G : SimpleGraph V)
    (hind : ∀ u v : V, G.Adj u v → u ∈ evenActive G → v ∉ evenActive G) :
    ∃ P : List (List V), PathDecomposition G P ∧ 2 * P.length ≤ NonIsolatedCount G :=
  independent_even G fun x hx => Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
    have hy' := mem_evenNbr_iff_bs.mp hy; exact hind x y hy'.1 hx hy'.2

private lemma add_edge_towards_zero_miss {F : SimpleGraph V} {P : List (List V)} (hP : PathDecomposition F P)
    {a b : V} (hab : a ≠ b) (hnadj : ¬ F.Adj a b)
    (hb_pos : 0 < ends P b) (ha_nbrs : ∀ v ∈ nbr F a, 0 < ends P v) :
    ∃ R : List (List V),
      PathDecomposition (addEdges F {s(a, b)}) R ∧
      R.length = P.length ∧
      TransferEnd P R b a := by
  have hmiss0 : (Miss F P a).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have h := mem_filter.mp hv
    have hpos := ha_nbrs v h.1
    omega
  exact add_edge_towards hP hab hnadj (by omega)

/-- **Lemma A1 (`set_attach_A1_le6`, `MANUSCRIPT.md` Part I):**
    A SET graph `C` on `2m + 1` vertices plus a fresh outside vertex `x` joined to `S ⊆ O(C)`
    with `1 ≤ |S| ≤ 6` decomposes into at most `m + 1` paths (`2 * P.length ≤ NonIsolatedCount C + 1`). -/
theorem set_attach_A1_le6 {C : SimpleGraph V} (hS : IsSET C)
    {x : V} (hx_iso : nbr C x = ∅)
    {S : Finset V} (hS_pos : 1 ≤ S.card) (hS_le6 : S.card ≤ 6)
    (hS_odd : ∀ v ∈ S, (nbr C v).card % 2 = 1) :
    ∃ P : List (List V), PathDecomposition (addStar C x S) P ∧ 2 * P.length ≤ NonIsolatedCount C + 1 := by
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0, hE3, ha0b0, ha0c0, hb0c0⟩ := isSET_exists_triangle hS
  obtain ⟨w, hwS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hw_odd : (nbr C w).card % 2 = 1 := hS_odd w hwS
  have hw_act : w ∈ active C := mem_filter.mpr ⟨mem_univ w, by omega⟩
  have hw_ev2 : 2 ≤ (evenNbr C w).card := isSET_two_evenNbr_of_active hS hw_act
  obtain ⟨b, hb_w⟩ := Finset.card_pos.mp (by omega : 0 < (evenNbr C w).card)
  have hbw : C.Adj b w := (mem_evenNbr_iff_bs.mp hb_w).1.symm
  have hbE : b ∈ evenActive C := (mem_evenNbr_iff_bs.mp hb_w).2
  obtain ⟨a, c, hab, hac, hbc, hTabc, hCab, hCac, hCbc⟩ :
      ∃ a c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ evenActive C = {a, b, c} ∧ C.Adj a b ∧ C.Adj a c ∧ C.Adj b c := by
    have hb_in : b ∈ ({a0, b0, c0} : Finset V) := hE3 ▸ hbE
    simp only [mem_insert, mem_singleton] at hb_in
    rcases hb_in with rfl | rfl | rfl
    · exact ⟨b0, c0, hab0.symm, hbc0, hac0, by rw [hE3]; ext u; simp; tauto, ha0b0.symm, hb0c0, ha0c0⟩
    · exact ⟨a0, c0, hab0, hac0, hbc0, hE3, ha0b0, ha0c0, hb0c0⟩
    · exact ⟨a0, b0, hac0, hab0, hbc0.symm, by rw [hE3]; ext u; simp; tauto, ha0c0, ha0b0, hb0c0.symm⟩
  have hx_not_act : x ∉ active C := fun h => by have := (mem_filter.mp h).2; rw [hx_iso] at this; simp at this
  have haE : a ∈ evenActive C := hTabc.symm ▸ mem_insert_self a _
  have hcE : c ∈ evenActive C := hTabc.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))
  have hwa : w ≠ a := fun h => by rw [h] at hw_odd; have := (mem_evenActive_iff_bs.mp haE).2; omega
  have hwb : w ≠ b := hbw.ne.symm
  have hwc : w ≠ c := fun h => by rw [h] at hw_odd; have := (mem_evenActive_iff_bs.mp hcE).2; omega
  have hxa : x ≠ a := fun h => hx_not_act (mem_filter.mpr ⟨mem_univ x, h ▸ (mem_evenActive_iff_bs.mp haE).1⟩)
  have hxb : x ≠ b := fun h => hx_not_act (mem_filter.mpr ⟨mem_univ x, h ▸ (mem_evenActive_iff_bs.mp hbE).1⟩)
  have hxc : x ≠ c := fun h => hx_not_act (mem_filter.mpr ⟨mem_univ x, h ▸ (mem_evenActive_iff_bs.mp hcE).1⟩)
  have hxw : x ≠ w := fun h => hx_not_act (h ▸ hw_act)
  have hxS : x ∉ S := fun h => by have := hS_odd x h; rw [hx_iso] at this; simp at this
  -- Delete `{s(a, b), s(b, w), s(b, c)}` from `C` to get `F0` (at most 1 positive even vertex `w`)!
  let F1 := deleteEdges C {s(a, b)}
  let F := deleteEdges F1 {s(b, w)}
  let F0 := deleteEdges F {s(b, c)}
  have hF1_bw : F1.Adj b w := ⟨hbw, fun hEq => by
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1.symm; exact hwa h2⟩
  have hF_bc : F.Adj b c := ⟨⟨hCbc, fun hEq => by
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1.symm; exact hac h2.symm⟩,
    fun hEq => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact hwc h2.symm; exact hwb h1.symm⟩
  have hdegF0 : ∀ v : V, (nbr F0 v).card =
      (nbr C v).card - (if v = a ∨ v = b then 1 else 0) -
        (if v = b ∨ v = w then 1 else 0) - (if v = b ∨ v = c then 1 else 0) := fun v => by
    change (nbr (deleteEdges (deleteEdges (deleteEdges C {s(a, b)}) {s(b, w)}) {s(b, c)}) v).card = _
    rw [card_nbr_deleteEdge hF_bc v, card_nbr_deleteEdge hF1_bw v, card_nbr_deleteEdge hCab v]
  have hb_ge3 : 3 ≤ (nbr C b).card := by
    have hsub : ({a, c, w} : Finset V) ⊆ nbr C b := fun u hu => by
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (mem_nbr C).mpr hCab.symm
      · exact (mem_nbr C).mpr hCbc
      · exact (mem_nbr C).mpr hbw
    calc 3 = ({a, c, w} : Finset V).card := by rw [card_insert_of_notMem (by simp [hac, hwa.symm]), card_pair hwc.symm]
      _ ≤ (nbr C b).card := card_le_card hsub
  have hF0_only_w : ∀ v ∈ evenActive F0, v = w := by
    intro v hvE
    obtain ⟨hpos, hev⟩ := mem_evenActive_iff_bs.mp hvE
    by_contra hvw
    have hvC_pos : 0 < (nbr C v).card := by have := hdegF0 v; omega
    by_cases hvE_C : v ∈ evenActive C
    · have hvT : v ∈ ({a, b, c} : Finset V) := hTabc ▸ hvE_C
      have hv_evC := (mem_evenActive_iff_bs.mp hvE_C).2
      simp only [mem_insert, mem_singleton] at hvT
      rcases hvT with rfl | rfl | rfl
      · have := hdegF0 v; simp [hab, hac, hwa.symm] at this; omega
      · have := hdegF0 v; simp [hab.symm, hbc, hwb.symm] at this; omega
      · have := hdegF0 v; simp [hac.symm, hbc.symm, hwc.symm] at this; omega
    · have hv_oddC : (nbr C v).card % 2 = 1 := by
        by_contra h0; exact hvE_C (mem_evenActive_iff_bs.mpr ⟨hvC_pos, by omega⟩)
      have hva : v ≠ a := fun h => hvE_C (h ▸ haE)
      have hvb : v ≠ b := fun h => hvE_C (h ▸ hbE)
      have hvc : v ≠ c := fun h => hvE_C (h ▸ hcE)
      have := hdegF0 v; simp [hva, hvb, hvc, hvw] at this; omega
  have hF0_indep : ∀ u v : V, F0.Adj u v → u ∈ evenActive F0 → v ∉ evenActive F0 := fun u v huv huE hvE =>
    huv.ne ((hF0_only_w u huE).trans (hF0_only_w v hvE).symm)
  obtain ⟨P0, hP0, hP0_len⟩ := independent_even_floor F0 hF0_indep
  have hnF0_le : NonIsolatedCount F0 ≤ NonIsolatedCount C := card_le_card fun v hv => by
    obtain ⟨u, hu⟩ := (mem_active_iff F0).mp hv; exact (mem_active_iff C).mpr ⟨u, hu.1.1.1⟩
  have hF_eq : addEdges F0 {s(b, c)} = F := by
    ext u v; simp only [F0, addEdges, deleteEdges, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hF, _⟩ | ⟨_, hEq⟩)
      · exact hF
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hF_bc; exact hF_bc.symm
    · intro hF; by_cases hEq : s(u, v) = s(b, c); exact Or.inr ⟨hF.ne, hEq⟩; exact Or.inl ⟨hF, hEq⟩
  have hc_end0 : 0 < ends P0 c := deg_odd_imp_ends_pos hP0 (by
    rw [hdegF0 c]; simp [hac.symm, hbc.symm, hwc.symm]; have := (mem_evenActive_iff_bs.mp hcE).2; have := (mem_evenActive_iff_bs.mp hcE).1; omega)
  have hb_nbr_ends0 : ∀ v ∈ nbr F0 b, 0 < ends P0 v := fun v hv => by
    apply deg_odd_imp_ends_pos hP0
    have hF0_bv : F0.Adj b v := (mem_nbr F0).mp hv
    have hvw : v ≠ w := fun h => hF0_bv.1.2 (by rw [h]; rfl)
    by_contra hnot
    have hv_pos : 0 < (nbr F0 v).card := card_pos.mpr ⟨b, (mem_nbr F0).mpr hF0_bv.symm⟩
    exact hvw (hF0_only_w v (mem_evenActive_iff_bs.mpr ⟨hv_pos, by omega⟩))
  obtain ⟨P1, hP1_add, hP1_len, hP1_ends⟩ := add_edge_towards_zero_miss hP0 hbc (fun h => h.2 rfl) hc_end0 hb_nbr_ends0
  rw [hF_eq] at hP1_add
  have hdegF : ∀ v : V, (nbr F v).card =
      (nbr C v).card - (if v = a ∨ v = b then 1 else 0) - (if v = b ∨ v = w then 1 else 0) := fun v => by
    change (nbr (deleteEdges (deleteEdges C {s(a, b)}) {s(b, w)}) v).card = _
    rw [card_nbr_deleteEdge hF1_bw v, card_nbr_deleteEdge hCab v]
  -- Apply `star` at isolated `x` on `S' := S.erase w` (`|S'| <= 5` -> `<= 2` cycles!)!
  let S' := S.erase w
  have hx_nbrF : nbr F x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    have hCu : C.Adj x u := ((mem_nbr F).mp hu).1.1
    exact Finset.notMem_empty u (hx_iso ▸ (mem_nbr C).mpr hCu)
  have hfresh : FreshStar F x S' := ⟨fun h => hxS (mem_of_mem_erase h), fun v hv hF => by
    exact Finset.notMem_empty v (hx_nbrF ▸ (mem_nbr F).mpr hF)⟩
  have hends_S' : ∀ v ∈ nbr F x ∪ S', 0 < ends P1 v := fun v hv => by
    rw [hx_nbrF, empty_union] at hv
    apply deg_odd_imp_ends_pos hP1_add
    have hvS : v ∈ S := mem_of_mem_erase hv
    have hvw : v ≠ w := (mem_erase.mp hv).1
    have hv_odd := hS_odd v hvS
    have hva : v ≠ a := fun h => by rw [h] at hv_odd; have := (mem_evenActive_iff_bs.mp haE).2; omega
    have hvb : v ≠ b := fun h => by rw [h] at hv_odd; have := (mem_evenActive_iff_bs.mp hbE).2; omega
    rw [hdegF v]; simp [hva, hvb, hvw, hv_odd]
  obtain ⟨R, Cycs, hm, hcom, hlen_sum, hCycs_le, _⟩ := star hP1_add hfresh hends_S'
  have hS'_le5 : S'.card ≤ 5 := by rw [card_erase_of_mem hwS]; omega
  have hCycs_le2 : Cycs.length ≤ 2 := by omega
  -- Recombine reserved 4-path `[a, b, w, x]` + `Cycs` (`<= 2` cycles through `x`) via `short`!
  have hadd_eq : addEdges (addStar F x S') {s(a, b), s(b, w), s(w, x)} = addStar C x S := by
    ext u v
    simp only [addEdges, addStar, F, F1, deleteEdges, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ((⟨⟨hC, _⟩, _⟩ | ⟨hne, z, hzS', hEq⟩) | ⟨hne, h1 | h2 | h3⟩)
      · exact Or.inl hC
      · exact Or.inr ⟨hne, z, mem_of_mem_erase hzS', hEq⟩
      · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hCab; exact Or.inl hCab.symm
      · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hbw; exact Or.inl hbw.symm
      · exact Or.inr ⟨hne, w, hwS, by rw [h3, Sym2.eq_swap]⟩
    · rintro (hC | ⟨hne, z, hzS, hEq⟩)
      · by_cases h1 : s(u, v) = s(a, b)
        · exact Or.inr ⟨hC.ne, Or.inl h1⟩
        · by_cases h2 : s(u, v) = s(b, w)
          · exact Or.inr ⟨hC.ne, Or.inr (Or.inl h2)⟩
          · exact Or.inl (Or.inl ⟨⟨hC, h1⟩, h2⟩)
      · by_cases hzw : z = w
        · subst hzw; exact Or.inr ⟨hne, Or.inr (Or.inr (by rw [hEq, Sym2.eq_swap]))⟩
        · exact Or.inl (Or.inr ⟨hne, z, mem_erase.mpr ⟨hzw, hzS⟩, hEq⟩)
  have hp4_nd : ([a, b, w, x] : List V).Nodup := by
    simp [List.nodup_cons, hab, hwa.symm, hxa.symm, hwb.symm, hxb.symm, hxw.symm]
  have hp4_fresh : ∀ e ∈ steps [a, b, w, x], e ∉ (addStar F x S').edgeSet := by
    intro e he hmem
    simp only [steps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rcases hmem with ⟨⟨_, hno⟩, _⟩ | ⟨_, z, _, hEq⟩
      · exact hno rfl
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxa h1.symm; exact hxb h2.symm
    · rcases hmem with ⟨_, hno⟩ | ⟨_, z, _, hEq⟩
      · exact hno rfl
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxb h1.symm; exact hxw h2.symm
    · rcases hmem with ⟨⟨hC, _⟩, _⟩ | ⟨_, z, hzS', hEq⟩
      · exact Finset.notMem_empty w (hx_iso ▸ (mem_nbr C).mpr hC.symm)
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hxw h1.symm
        · exact (mem_erase.mp hzS').1 h1.symm
  have hpatch : Patch [a, b, w, x] Cycs := by
    refine ⟨by simp, hp4_nd, cyclePatch_of_mixed hm, ?_⟩
    rw [bag, Multiset.nodup_add]
    refine ⟨Multiset.coe_nodup.mpr (steps_nodup_of_nodup hp4_nd),
      (cyclePatch_of_mixed hm).2, Multiset.disjoint_left.mpr fun {e} he1 he2 => ?_⟩
    have he_mem : e ∈ (addStar F x S').edgeSet :=
      (hm.2.2.2 e).mp (List.mem_append_right _ (Multiset.mem_coe.mp he2))
    exact hp4_fresh e (Multiset.mem_coe.mp he1) he_mem
  have hcov : PathCover (bag [a, b, w, x] Cycs) (Cycs.length + 1) := by
    by_cases h0 : Cycs.length = 0
    · cases Cycs with
      | nil => exact ⟨[[a, b, w, x]], by simp, by simp [hp4_nd], by simp [bag, cyclesBag]⟩
      | cons _ _ => simp at h0
    · exact short hpatch (by simp) hcom (by omega) (by simp) (by simp; omega)
  obtain ⟨Q, hQlen, hQval, hQbag⟩ := hcov
  refine ⟨R ++ Q, ?_, ?_⟩
  · refine ⟨fun p hp => ?_, ?_, fun e => ?_⟩
    · rcases List.mem_append.mp hp with hpR | hpQ
      · exact ⟨(hm.1 p hpR).1, (hm.1 p hpR).2.1, fun e he => by
          rcases sym2_exists_eq e with ⟨p', q', rfl⟩
          exact hadd_eq ▸ Or.inl ((hm.1 p hpR).2.2 s(p', q') he)⟩
      · obtain ⟨h2, hnd⟩ := hQval p hpQ
        refine ⟨h2, hnd, fun e he => ?_⟩
        have hmem_bag : e ∈ bag [a, b, w, x] Cycs := by
          rw [← hQbag, Multiset.mem_coe, List.mem_flatMap]; exact ⟨p, hpQ, he⟩
        rw [← hadd_eq]
        rcases Multiset.mem_add.mp hmem_bag with heP | heC
        · have heP' := Multiset.mem_coe.mp heP
          simp only [steps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
            List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at heP'
          rcases heP' with rfl | rfl | rfl
          · exact Or.inr ⟨hab, Set.mem_insert _ _⟩
          · exact Or.inr ⟨hwb.symm, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
          · exact Or.inr ⟨hxw.symm, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
        · rcases sym2_exists_eq e with ⟨p', q', rfl⟩
          exact Or.inl ((hm.2.2.2 s(p', q')).mp (List.mem_append_right _ (Multiset.mem_coe.mp heC)))
    · rw [List.flatMap_append, ← Multiset.coe_nodup, ← Multiset.coe_add, hQbag, bag, ← add_assoc]
      have hnd_hm : (↑(R.flatMap steps) + cyclesBag Cycs : Multiset (Sym2 V)).Nodup := by
        simpa [cyclesBag, ← Multiset.coe_add] using Multiset.coe_nodup.mpr hm.2.2.1
      have hdisj : Disjoint (↑(R.flatMap steps) + cyclesBag Cycs) (↑(steps [a, b, w, x])) :=
        Multiset.disjoint_right.mpr fun {e} he hmem => by
          have heG : e ∈ (addStar F x S').edgeSet := (hm.2.2.2 e).mp (by
            rcases Multiset.mem_add.mp hmem with h1 | h2
            · exact List.mem_append_left _ (Multiset.mem_coe.mp h1)
            · exact List.mem_append_right _ (Multiset.mem_coe.mp h2))
          exact hp4_fresh e (Multiset.mem_coe.mp he) heG
      have hre : (↑(R.flatMap steps) : Multiset (Sym2 V)) + ↑(steps [a, b, w, x]) + cyclesBag Cycs =
          (↑(R.flatMap steps) + cyclesBag Cycs) + ↑(steps [a, b, w, x]) := by ac_rfl
      rw [hre, Multiset.nodup_add]
      exact ⟨hnd_hm, (Multiset.nodup_add.mp hpatch.2.2.2).1, hdisj⟩
    · rcases sym2_exists_eq e with ⟨p', q', rfl⟩
      rw [← hadd_eq, List.flatMap_append, List.mem_append]
      have hQmem : s(p', q') ∈ Q.flatMap steps ↔ s(p', q') ∈ steps [a, b, w, x] ∨ s(p', q') ∈ Cycs.flatMap cycleSteps := by
        rw [← Multiset.mem_coe, hQbag, bag, cyclesBag, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe]
      rw [hQmem]
      constructor
      · rintro (hR | hP | hCy)
        · exact Or.inl ((hm.2.2.2 s(p', q')).mp (List.mem_append_left _ hR))
        · simp only [steps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
            List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with h | h | h <;> rw [h]
          · exact Or.inr ⟨hab, Set.mem_insert _ _⟩
          · exact Or.inr ⟨hwb.symm, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
          · exact Or.inr ⟨hxw.symm, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
        · exact Or.inl ((hm.2.2.2 s(p', q')).mp (List.mem_append_right _ hCy))
      · rintro (hG | ⟨_, hE⟩)
        · rcases List.mem_append.mp ((hm.2.2.2 s(p', q')).mpr hG) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
          rcases hE with h | h | h <;> exact Or.inr (Or.inl (by rw [h]; simp [steps]))
  · rw [List.length_append]
    have hodd_C := isSET_nonIsolatedCount_odd hS
    omega

set_option maxHeartbeats 600000 in
/-- **Lemma A2 (`set_attach_A2_le4`, `MANUSCRIPT.md` Part I):**
    A SET graph `C` on `2m + 1` vertices plus two fresh nonadjacent vertices `x ≠ y` with disjoint
    nonempty neighbourhoods `S_x, S_y ⊆ O(C)` each of size `<= 4` decomposes into `<= m + 1` paths. -/
theorem set_attach_A2_le4 {C : SimpleGraph V} (hS : IsSET C)
    {x y : V} (hxy : x ≠ y) (hx_iso : nbr C x = ∅) (hy_iso : nbr C y = ∅)
    {Sx Sy : Finset V} (hdisj : Disjoint Sx Sy)
    (hSx_pos : 1 ≤ Sx.card) (hSx_le4 : Sx.card ≤ 4)
    (hSy_pos : 1 ≤ Sy.card) (hSy_le4 : Sy.card ≤ 4)
    (hSx_odd : ∀ v ∈ Sx, (nbr C v).card % 2 = 1)
    (hSy_odd : ∀ v ∈ Sy, (nbr C v).card % 2 = 1) :
    ∃ P : List (List V),
      PathDecomposition (addStar (addStar C x Sx) y Sy) P ∧ 2 * P.length ≤ NonIsolatedCount C + 1 := by
  obtain ⟨u, huSx⟩ := Finset.card_pos.mp (by omega : 0 < Sx.card)
  obtain ⟨v, hvSy⟩ := Finset.card_pos.mp (by omega : 0 < Sy.card)
  have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj huSx (h ▸ hvSy)
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0, hE3, ha0b0, ha0c0, hb0c0⟩ := isSET_exists_triangle hS
  have hu_odd := hSx_odd u huSx; have hv_odd := hSy_odd v hvSy
  have hu_ev2 : 2 ≤ (evenNbr C u).card := isSET_two_evenNbr_of_active hS (mem_filter.mpr ⟨mem_univ u, by omega⟩)
  have hv_ev2 : 2 ≤ (evenNbr C v).card := isSET_two_evenNbr_of_active hS (mem_filter.mpr ⟨mem_univ v, by omega⟩)
  -- Order the triangle `{a, c, b}` with `C.Adj u a`, `C.Adj b v`, and EITHER (`C.Adj u b ∧ C.Adj a v`) OR (`C.Adj u b ∧ C.Adj c v`)!
  have hT_sub_u : evenNbr C u ⊆ {a0, b0, c0} := fun z hz => hE3 ▸ (mem_evenNbr_iff_bs.mp hz).2
  have hT_sub_v : evenNbr C v ⊆ {a0, b0, c0} := fun z hz => hE3 ▸ (mem_evenNbr_iff_bs.mp hz).2
  have hx_not_act : x ∉ active C := fun h => by have := (mem_filter.mp h).2; rw [hx_iso] at this; simp at this
  have hy_not_act : y ∉ active C := fun h => by have := (mem_filter.mp h).2; rw [hy_iso] at this; simp at this
  have hxSx : x ∉ Sx := fun h => by have := hSx_odd x h; rw [hx_iso] at this; simp at this
  have hySy : y ∉ Sy := fun h => by have := hSy_odd y h; rw [hy_iso] at this; simp at this
  have hxSy : x ∉ Sy := fun h => by have := hSy_odd x h; rw [hx_iso] at this; simp at this
  have hySx : y ∉ Sx := fun h => by have := hSx_odd y h; rw [hy_iso] at this; simp at this
  -- Build `F = C - {s(u, a), s(a, c), s(c, b), s(b, v)}` with a `<= m`-path decomposition!
  have hbase_F : ∃ (a c b : V) (P0 : List (List V)),
      a ≠ c ∧ a ≠ b ∧ c ≠ b ∧ evenActive C = {a, c, b} ∧
      C.Adj u a ∧ C.Adj a c ∧ C.Adj c b ∧ C.Adj b v ∧
      let F := deleteEdges (deleteEdges (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}) {s(c, b)}) {s(b, v)}
      PathDecomposition F P0 ∧ 2 * P0.length ≤ NonIsolatedCount C := by
    by_cases hcomm2 : 2 ≤ (evenNbr C u ∩ evenNbr C v).card
    · obtain ⟨a, ha_in, b, hb_in, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (evenNbr C u ∩ evenNbr C v).card)
      have ha_T : a ∈ ({a0, b0, c0} : Finset V) := hT_sub_u (mem_inter.mp ha_in).1
      have hb_T : b ∈ ({a0, b0, c0} : Finset V) := hT_sub_u (mem_inter.mp hb_in).1
      obtain ⟨c, hac, hcb, hTacb, hCac, hCcb, hCab⟩ :
          ∃ c : V, a ≠ c ∧ c ≠ b ∧ evenActive C = {a, c, b} ∧ C.Adj a c ∧ C.Adj c b ∧ C.Adj a b := by
        simp only [mem_insert, mem_singleton] at ha_T hb_T
        rcases ha_T with rfl | rfl | rfl <;> rcases hb_T with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact ⟨c0, hac0, hbc0.symm, by rw [hE3]; ext z; simp; tauto, ha0c0, hb0c0.symm, ha0b0⟩
        · exact ⟨b0, hab0, hbc0, hE3, ha0b0, hb0c0, ha0c0⟩
        · exact ⟨c0, hbc0, hac0.symm, by rw [hE3]; ext z; simp; tauto, hb0c0, ha0c0.symm, ha0b0.symm⟩
        · exact (hab rfl).elim
        · exact ⟨a0, hab0.symm, hac0, by rw [hE3]; ext z; simp; tauto, ha0b0.symm, ha0c0, hb0c0⟩
        · exact ⟨b0, hbc0.symm, hab0.symm, by rw [hE3]; ext z; simp; tauto, hb0c0.symm, ha0b0.symm, ha0c0.symm⟩
        · exact ⟨a0, hac0.symm, hab0, by rw [hE3]; ext z; simp; tauto, ha0c0.symm, ha0b0, hb0c0.symm⟩
        · exact (hab rfl).elim
      have hua : C.Adj u a := (mem_evenNbr_iff_bs.mp (mem_inter.mp ha_in).1).1
      have hub : C.Adj u b := (mem_evenNbr_iff_bs.mp (mem_inter.mp hb_in).1).1
      have hav : C.Adj a v := (mem_evenNbr_iff_bs.mp (mem_inter.mp ha_in).2).1.symm
      have hbv : C.Adj b v := (mem_evenNbr_iff_bs.mp (mem_inter.mp hb_in).2).1.symm
      have haE : a ∈ evenActive C := hTacb.symm ▸ mem_insert_self a _
      have hcE : c ∈ evenActive C := hTacb.symm ▸ mem_insert_of_mem (mem_insert_self c _)
      have hbE : b ∈ evenActive C := hTacb.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b))
      have hua_ne : u ≠ a := hua.ne; have hub_ne : u ≠ b := hub.ne
      have huc_ne : u ≠ c := fun h => by rw [h] at hu_odd; have := (mem_evenActive_iff_bs.mp hcE).2; omega
      have hva_ne : v ≠ a := hav.ne.symm; have hvb_ne : v ≠ b := hbv.ne.symm
      have hvc_ne : v ≠ c := fun h => by rw [h] at hv_odd; have := (mem_evenActive_iff_bs.mp hcE).2; omega
      let F := deleteEdges (deleteEdges (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}) {s(c, b)}) {s(b, v)}
      let F1 := deleteEdges F {s(a, v)}
      let F0 := deleteEdges F1 {s(b, u)}
      have hF_av : F.Adj a v := by
        refine ⟨⟨⟨⟨hav, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩ <;>
          (rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hua_ne h1.symm
        · exact huv h2.symm
        · exact hvc_ne h2
        · exact hac h1
        · exact hac h1
        · exact hab h1
        · exact hab h1
        · exact hva_ne h1.symm
      have hF1_bu : F1.Adj b u := by
        refine ⟨⟨⟨⟨⟨hub.symm, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩ <;>
          (rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hub_ne h1.symm
        · exact hab h1.symm
        · exact hab h1.symm
        · exact hcb h1.symm
        · exact hcb h1.symm
        · exact huc_ne h2
        · exact huv h2
        · exact hvb_ne h1.symm
        · exact hab h1.symm
        · exact hvb_ne h1.symm
      -- Show every positive even vertex of `F0` equals `c`!
      have hdegF0 : ∀ z : V, (nbr F0 z).card =
          (nbr C z).card - (if z = u ∨ z = a then 1 else 0) - (if z = a ∨ z = c then 1 else 0) -
          (if z = c ∨ z = b then 1 else 0) - (if z = b ∨ z = v then 1 else 0) -
          (if z = a ∨ z = v then 1 else 0) - (if z = b ∨ z = u then 1 else 0) := by
        intro z
        have h1 : (deleteEdges C {s(u, a)}).Adj a c := ⟨hCac, fun h => by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hua_ne h1.symm; exact huc_ne h2.symm⟩
        have h2 : (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}).Adj c b := ⟨⟨hCcb, fun h => by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact huc_ne h1.symm; exact hub_ne h2.symm⟩,
          fun h => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hac h1.symm; exact hab h2.symm⟩
        have h3 : (deleteEdges (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}) {s(c, b)}).Adj b v :=
          ⟨⟨⟨hbv, fun h => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hub_ne h1.symm; exact huv h2.symm⟩,
            fun h => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1.symm; exact hva_ne h2⟩,
            fun h => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hcb h1.symm; exact hvc_ne h2⟩
        change (nbr (deleteEdges (deleteEdges F {s(a, v)}) {s(b, u)}) z).card = _
        rw [card_nbr_deleteEdge hF1_bu z, card_nbr_deleteEdge hF_av z]
        change (nbr (deleteEdges (deleteEdges (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}) {s(c, b)}) {s(b, v)}) z).card - _ - _ = _
        rw [card_nbr_deleteEdge h3 z, card_nbr_deleteEdge h2 z, card_nbr_deleteEdge h1 z, card_nbr_deleteEdge hua z]
      have ha_ge3 : 3 ≤ (nbr C a).card := by
        have hsub : ({u, c, v} : Finset V) ⊆ nbr C a := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl; exact (mem_nbr C).mpr hua.symm; exact (mem_nbr C).mpr hCac; exact (mem_nbr C).mpr hav
        calc 3 = ({u, c, v} : Finset V).card := by rw [card_insert_of_notMem (by simp [huc_ne, huv]), card_pair hvc_ne.symm]
          _ ≤ (nbr C a).card := card_le_card hsub
      have hb_ge3 : 3 ≤ (nbr C b).card := by
        have hsub : ({u, c, v} : Finset V) ⊆ nbr C b := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl; exact (mem_nbr C).mpr hub.symm; exact (mem_nbr C).mpr hCcb.symm; exact (mem_nbr C).mpr hbv
        calc 3 = ({u, c, v} : Finset V).card := by rw [card_insert_of_notMem (by simp [huc_ne, huv]), card_pair hvc_ne.symm]
          _ ≤ (nbr C b).card := card_le_card hsub
      have hu_ge3 : 3 ≤ (nbr C u).card := by
        have h2 : 2 ≤ (nbr C u).card := le_trans hu_ev2 (card_le_card (filter_subset _ _)); omega
      have hv_ge3 : 3 ≤ (nbr C v).card := by
        have h2 : 2 ≤ (nbr C v).card := le_trans hv_ev2 (card_le_card (filter_subset _ _)); omega
      have hF0_only_c : ∀ z ∈ evenActive F0, z = c := by
        intro z hzE; obtain ⟨hpos, hev⟩ := mem_evenActive_iff_bs.mp hzE
        by_contra hzc
        have hzC : 0 < (nbr C z).card := by have := hdegF0 z; omega
        by_cases hzT : z ∈ evenActive C
        · have hm : z ∈ ({a, c, b} : Finset V) := hTacb ▸ hzT
          have hevC := (mem_evenActive_iff_bs.mp hzT).2
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · have := hdegF0 z; simp [hua_ne.symm, hac, hab, hva_ne.symm] at this; omega
          · exact hzc rfl
          · have := hdegF0 z; simp [hub_ne.symm, hcb.symm, hab.symm, hvb_ne.symm] at this; omega
        · have hoddC : (nbr C z).card % 2 = 1 := by by_contra h0; exact hzT (mem_evenActive_iff_bs.mpr ⟨hzC, by omega⟩)
          have hza : z ≠ a := fun h => hzT (h ▸ haE)
          have hzb : z ≠ b := fun h => hzT (h ▸ hbE)
          by_cases hzu : z = u
          · subst hzu; have := hdegF0 z; simp [hua_ne, huc_ne, hub_ne, huv] at this; omega
          · by_cases hzv : z = v
            · subst hzv; have := hdegF0 z; simp [hva_ne, hvc_ne, hvb_ne, huv.symm] at this; omega
            · have := hdegF0 z; simp [hza, hzb, hzc, hzu, hzv] at this; omega
      obtain ⟨P_init, hP_init, hP_init_len⟩ := independent_even_floor F0 (fun p q hpq hpE hqE =>
        hpq.ne ((hF0_only_c p hpE).trans (hF0_only_c q hqE).symm))
      have hnF0 : NonIsolatedCount F0 ≤ NonIsolatedCount C := card_le_card fun z hz => by
        obtain ⟨w, hw⟩ := (mem_active_iff F0).mp hz; exact (mem_active_iff C).mpr ⟨w, hw.1.1.1.1.1.1⟩
      -- Restore `s(b, u)` toward `b`, then `s(a, v)` toward `a`!
      have hu_end0 : 0 < ends P_init u := deg_odd_imp_ends_pos hP_init (by
        rw [hdegF0 u]; simp [hua_ne, huc_ne, hub_ne, huv]; omega)
      have hb_nbr0 : ∀ z ∈ nbr F0 b, 0 < ends P_init z := fun z hz => by
        apply deg_odd_imp_ends_pos hP_init
        have hbz : F0.Adj b z := (mem_nbr F0).mp hz
        have hzc : z ≠ c := fun h => hbz.1.1.1.2 (by rw [h, Sym2.eq_swap]; rfl)
        by_contra h0; exact hzc (hF0_only_c z (mem_evenActive_iff_bs.mpr ⟨card_pos.mpr ⟨b, (mem_nbr F0).mpr hbz.symm⟩, by omega⟩))
      obtain ⟨P_mid, hP_mid, hP_mid_len, hP_mid_ends⟩ := add_edge_towards_zero_miss hP_init hub_ne.symm (fun h => h.2 rfl) hu_end0 hb_nbr0
      have hF1_eq : addEdges F0 {s(b, u)} = F1 := by
        ext p q; simp only [F0, addEdges, deleteEdges, Set.mem_singleton_iff]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, hEq⟩); exact h1
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hF1_bu; exact hF1_bu.symm
        · intro h1; by_cases hEq : s(p, q) = s(b, u); exact Or.inr ⟨h1.ne, hEq⟩; exact Or.inl ⟨h1, hEq⟩
      rw [hF1_eq] at hP_mid
      have hv_end1 : 0 < ends P_mid v := deg_odd_imp_ends_pos hP_mid (by
        have h1 : (nbr F1 v).card = (nbr F0 v).card := by
          have h := card_nbr_deleteEdge hF1_bu v; change (nbr F0 v).card = _ at h; simp [hvb_ne, huv.symm] at h; omega
        rw [h1, hdegF0 v]; simp [hva_ne, hvc_ne, hvb_ne, huv.symm]; omega)
      have ha_nbr1 : ∀ z ∈ nbr F1 a, 0 < ends P_mid z := fun z hz => by
        have haz : F1.Adj a z := (mem_nbr F1).mp hz
        by_cases hzb : z = b
        · subst hzb; have := hP_mid_ends z; simp [hub_ne.symm] at this; omega
        · apply deg_odd_imp_ends_pos hP_mid
          have hzc : z ≠ c := fun h => haz.1.1.1.2 (by rw [h]; rfl)
          have hzu : z ≠ u := fun h => haz.1.1.1.1.2 (by rw [h, Sym2.eq_swap]; rfl)
          have hdeg_same : (nbr F1 z).card = (nbr F0 z).card := by
            have h := card_nbr_deleteEdge hF1_bu z; change (nbr F0 z).card = _ at h; simp [hzb, hzu] at h; omega
          rw [hdeg_same]
          by_contra h0
          have hz_pos : 0 < (nbr F0 z).card := by rw [← hdeg_same]; exact card_pos.mpr ⟨a, (mem_nbr F1).mpr haz.symm⟩
          exact hzc (hF0_only_c z (mem_evenActive_iff_bs.mpr ⟨hz_pos, by omega⟩))
      obtain ⟨P_fin, hP_fin, hP_fin_len, _⟩ := add_edge_towards_zero_miss hP_mid hva_ne.symm (fun h => h.2 rfl) hv_end1 ha_nbr1
      have hF_eq : addEdges F1 {s(a, v)} = F := by
        ext p q; simp only [F1, addEdges, deleteEdges, Set.mem_singleton_iff]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, hEq⟩); exact h1
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hF_av; exact hF_av.symm
        · intro h1; by_cases hEq : s(p, q) = s(a, v); exact Or.inr ⟨h1.ne, hEq⟩; exact Or.inl ⟨h1, hEq⟩
      rw [hF_eq] at hP_fin
      exact ⟨a, c, b, P_fin, hac, hab, hcb, hTacb, hua, hCac, hCcb, hbv, hP_fin, by omega⟩
    · -- `|evenNbr C u ∩ evenNbr C v| = 1`: `evenNbr C u = {a, b}`, `evenNbr C v = {b, c}`!
      have hcard_u : (evenNbr C u).card = 2 := by
        have h3 : (evenNbr C u).card ≤ 3 := by
          calc (evenNbr C u).card ≤ ({a0, b0, c0} : Finset V).card := card_le_card hT_sub_u
            _ = 3 := by rw [card_insert_of_notMem (by simp [hab0, hac0]), card_pair hbc0]
        by_contra hne2
        have h3eq : (evenNbr C u).card = 3 := by omega
        have heq_u : evenNbr C u = {a0, b0, c0} := Finset.eq_of_subset_of_card_le hT_sub_u (by
          rw [card_insert_of_notMem (by simp [hab0, hac0]), card_pair hbc0, h3eq])
        have hinter : evenNbr C u ∩ evenNbr C v = evenNbr C v := Finset.inter_eq_right.mpr (heq_u.symm ▸ hT_sub_v)
        rw [hinter] at hcomm2; omega
      have hcard_v : (evenNbr C v).card = 2 := by
        have h3 : (evenNbr C v).card ≤ 3 := by
          calc (evenNbr C v).card ≤ ({a0, b0, c0} : Finset V).card := card_le_card hT_sub_v
            _ = 3 := by rw [card_insert_of_notMem (by simp [hab0, hac0]), card_pair hbc0]
        by_contra hne2
        have h3eq : (evenNbr C v).card = 3 := by omega
        have heq_v : evenNbr C v = {a0, b0, c0} := Finset.eq_of_subset_of_card_le hT_sub_v (by
          rw [card_insert_of_notMem (by simp [hab0, hac0]), card_pair hbc0, h3eq])
        have hinter : evenNbr C u ∩ evenNbr C v = evenNbr C u := Finset.inter_eq_left.mpr (heq_v.symm ▸ hT_sub_u)
        rw [hinter] at hcomm2; omega
      have hinter1 : (evenNbr C u ∩ evenNbr C v).card = 1 := by
        have hu_un : (evenNbr C u ∪ evenNbr C v).card ≤ 3 := by
          calc (evenNbr C u ∪ evenNbr C v).card ≤ ({a0, b0, c0} : Finset V).card := card_le_card (Finset.union_subset hT_sub_u hT_sub_v)
            _ = 3 := by rw [card_insert_of_notMem (by simp [hab0, hac0]), card_pair hbc0]
        have := Finset.card_union_add_card_inter (evenNbr C u) (evenNbr C v); omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hinter1
      have hb_u : b ∈ evenNbr C u := (mem_inter.mp (hb_eq ▸ mem_singleton_self b)).1
      have hb_v : b ∈ evenNbr C v := (mem_inter.mp (hb_eq ▸ mem_singleton_self b)).2
      obtain ⟨a, ha_er⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hb_u, hcard_u]; omega : 0 < ((evenNbr C u).erase b).card)
      obtain ⟨c, hc_er⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hb_v, hcard_v]; omega : 0 < ((evenNbr C v).erase b).card)
      have hab : a ≠ b := (mem_erase.mp ha_er).1
      have hcb : c ≠ b := (mem_erase.mp hc_er).1
      have ha_u : a ∈ evenNbr C u := mem_of_mem_erase ha_er
      have hc_v : c ∈ evenNbr C v := mem_of_mem_erase hc_er
      have hac : a ≠ c := fun h => by
        have hm : a ∈ evenNbr C u ∩ evenNbr C v := mem_inter.mpr ⟨ha_u, h ▸ hc_v⟩
        rw [hb_eq, mem_singleton] at hm; exact hab hm
      have hno_uc : ¬ C.Adj u c := fun h => by
        have hm : c ∈ evenNbr C u ∩ evenNbr C v := mem_inter.mpr ⟨mem_evenNbr_iff_bs.mpr ⟨h, (mem_evenNbr_iff_bs.mp hc_v).2⟩, hc_v⟩
        rw [hb_eq, mem_singleton] at hm; exact hcb hm
      have hTacb : evenActive C = {a, c, b} := by
        have hsub : ({a, c, b} : Finset V) ⊆ evenActive C := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact (mem_evenNbr_iff_bs.mp ha_u).2
          · exact (mem_evenNbr_iff_bs.mp hc_v).2
          · exact (mem_evenNbr_iff_bs.mp hb_u).2
        have h3 : ({a, c, b} : Finset V).card = 3 := by rw [card_insert_of_notMem (by simp [hac, hab]), card_pair hcb]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [h3, hS.2.1])).symm
      have hua : C.Adj u a := (mem_evenNbr_iff_bs.mp ha_u).1
      have hbv : C.Adj b v := (mem_evenNbr_iff_bs.mp hb_v).1.symm
      have hcv : C.Adj c v := (mem_evenNbr_iff_bs.mp hc_v).1.symm
      have haE : a ∈ evenActive C := hTacb.symm ▸ mem_insert_self a _
      have hcE : c ∈ evenActive C := hTacb.symm ▸ mem_insert_of_mem (mem_insert_self c _)
      have hbE : b ∈ evenActive C := hTacb.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b))
      have hCac : C.Adj a c := hS.2.2.1 a haE c hcE hac
      have hCcb : C.Adj c b := hS.2.2.1 c hcE b hbE hcb
      have hCab : C.Adj a b := hS.2.2.1 a haE b hbE hab
      have hua_ne : u ≠ a := hua.ne; have hub_ne : u ≠ b := (mem_evenNbr_iff_bs.mp hb_u).1.ne
      have huc_ne : u ≠ c := fun h => by rw [h] at hu_odd; have := (mem_evenActive_iff_bs.mp hcE).2; omega
      have hva_ne : v ≠ a := fun h => by rw [h] at hv_odd; have := (mem_evenActive_iff_bs.mp haE).2; omega
      have hvb_ne : v ≠ b := hbv.ne.symm; have hvc_ne : v ≠ c := hcv.ne.symm
      let F := deleteEdges (deleteEdges (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}) {s(c, b)}) {s(b, v)}
      let F1 := deleteEdges F {s(c, v)}
      let F0 := deleteEdges F1 {s(a, b)}
      have hF_cv : F.Adj c v := by
        refine ⟨⟨⟨⟨hcv, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩ <;>
          (rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact huc_ne h1.symm
        · exact hac h1.symm
        · exact hac h1.symm
        · exact hva_ne h2
        · exact hvb_ne h2
        · exact hcb h1
        · exact hcb h1
        · exact hvc_ne h1.symm
      have hF1_ab : F1.Adj a b := by
        refine ⟨⟨⟨⟨⟨hCab, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩ <;>
          (rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hua_ne h1.symm
        · exact hub_ne h2.symm
        · exact hcb h2.symm
        · exact hac h1
        · exact hac h1
        · exact hab h1
        · exact hab h1
        · exact hva_ne h1.symm
        · exact hac h1
        · exact hva_ne h1.symm
      have hdegF0 : ∀ z : V, (nbr F0 z).card =
          (nbr C z).card - (if z = u ∨ z = a then 1 else 0) - (if z = a ∨ z = c then 1 else 0) -
          (if z = c ∨ z = b then 1 else 0) - (if z = b ∨ z = v then 1 else 0) -
          (if z = c ∨ z = v then 1 else 0) - (if z = a ∨ z = b then 1 else 0) := by
        intro z
        have h1 : (deleteEdges C {s(u, a)}).Adj a c := ⟨hCac, fun h => by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hua_ne h1.symm; exact huc_ne h2.symm⟩
        have h2 : (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}).Adj c b := ⟨⟨hCcb, fun h => by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact huc_ne h1.symm; exact hub_ne h2.symm⟩,
          fun h => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hac h1.symm; exact hab h2.symm⟩
        have h3 : (deleteEdges (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}) {s(c, b)}).Adj b v :=
          ⟨⟨⟨hbv, fun h => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hub_ne h1.symm; exact huv h2.symm⟩,
            fun h => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1.symm; exact hva_ne h2⟩,
            fun h => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hcb h1.symm; exact hvc_ne h2⟩
        change (nbr (deleteEdges (deleteEdges F {s(c, v)}) {s(a, b)}) z).card = _
        rw [card_nbr_deleteEdge hF1_ab z, card_nbr_deleteEdge hF_cv z]
        change (nbr (deleteEdges (deleteEdges (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}) {s(c, b)}) {s(b, v)}) z).card - _ - _ = _
        rw [card_nbr_deleteEdge h3 z, card_nbr_deleteEdge h2 z, card_nbr_deleteEdge h1 z, card_nbr_deleteEdge hua z]
      have ha_ge3 : 3 ≤ (nbr C a).card := by
        have hsub : ({u, c, b} : Finset V) ⊆ nbr C a := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl; exact (mem_nbr C).mpr hua.symm; exact (mem_nbr C).mpr hCac; exact (mem_nbr C).mpr hCab
        calc 3 = ({u, c, b} : Finset V).card := by rw [card_insert_of_notMem (by simp [huc_ne, hub_ne]), card_pair hcb]
          _ ≤ (nbr C a).card := card_le_card hsub
      have hc_ge3 : 3 ≤ (nbr C c).card := by
        have hsub : ({a, b, v} : Finset V) ⊆ nbr C c := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl; exact (mem_nbr C).mpr hCac.symm; exact (mem_nbr C).mpr hCcb; exact (mem_nbr C).mpr hcv
        calc 3 = ({a, b, v} : Finset V).card := by rw [card_insert_of_notMem (by simp [hab, hva_ne.symm]), card_pair hvb_ne.symm]
          _ ≤ (nbr C c).card := card_le_card hsub
      have hb_ge3 : 3 ≤ (nbr C b).card := by
        have hsub : ({a, c, v} : Finset V) ⊆ nbr C b := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl; exact (mem_nbr C).mpr hCab.symm; exact (mem_nbr C).mpr hCcb.symm; exact (mem_nbr C).mpr hbv
        calc 3 = ({a, c, v} : Finset V).card := by rw [card_insert_of_notMem (by simp [hac, hva_ne.symm]), card_pair hvc_ne.symm]
          _ ≤ (nbr C b).card := card_le_card hsub
      have hv_ge3 : 3 ≤ (nbr C v).card := by
        have h2 : 2 ≤ (nbr C v).card := le_trans hv_ev2 (card_le_card (filter_subset _ _)); omega
      have hF0_only_u : ∀ z ∈ evenActive F0, z = u := by
        intro z hzE; obtain ⟨hpos, hev⟩ := mem_evenActive_iff_bs.mp hzE
        by_contra hzu
        have hzC : 0 < (nbr C z).card := by have := hdegF0 z; omega
        by_cases hzT : z ∈ evenActive C
        · have hm : z ∈ ({a, c, b} : Finset V) := hTacb ▸ hzT
          have hevC := (mem_evenActive_iff_bs.mp hzT).2
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · have := hdegF0 z; simp [hua_ne.symm, hac, hab, hva_ne.symm] at this; omega
          · have := hdegF0 z; simp [huc_ne.symm, hac.symm, hcb, hvc_ne.symm] at this; omega
          · have := hdegF0 z; simp [hub_ne.symm, hcb.symm, hab.symm, hvb_ne.symm] at this; omega
        · have hoddC : (nbr C z).card % 2 = 1 := by by_contra h0; exact hzT (mem_evenActive_iff_bs.mpr ⟨hzC, by omega⟩)
          have hza : z ≠ a := fun h => hzT (h ▸ haE)
          have hzb : z ≠ b := fun h => hzT (h ▸ hbE)
          have hzc : z ≠ c := fun h => hzT (h ▸ hcE)
          by_cases hzv : z = v
          · subst hzv; have := hdegF0 z; simp [hva_ne, hvc_ne, hvb_ne, huv.symm] at this; omega
          · have := hdegF0 z; simp [hza, hzb, hzc, hzu, hzv] at this; omega
      obtain ⟨P_init, hP_init, hP_init_len⟩ := independent_even_floor F0 (fun p q hpq hpE hqE =>
        hpq.ne ((hF0_only_u p hpE).trans (hF0_only_u q hqE).symm))
      have hnF0 : NonIsolatedCount F0 ≤ NonIsolatedCount C := card_le_card fun z hz => by
        obtain ⟨w, hw⟩ := (mem_active_iff F0).mp hz; exact (mem_active_iff C).mpr ⟨w, hw.1.1.1.1.1.1⟩
      -- Restore `s(a, b)` toward `a`, then `s(c, v)` toward `c`!
      have hb_end0 : 0 < ends P_init b := deg_odd_imp_ends_pos hP_init (by
        rw [hdegF0 b]; simp [hub_ne.symm, hcb.symm, hab.symm, hvb_ne.symm]; have := (mem_evenActive_iff_bs.mp hbE).2; omega)
      have ha_nbr0 : ∀ z ∈ nbr F0 a, 0 < ends P_init z := fun z hz => by
        apply deg_odd_imp_ends_pos hP_init
        have haz : F0.Adj a z := (mem_nbr F0).mp hz
        have hzu : z ≠ u := fun h => haz.1.1.1.1.1.2 (by rw [h, Sym2.eq_swap]; rfl)
        by_contra h0; exact hzu (hF0_only_u z (mem_evenActive_iff_bs.mpr ⟨card_pos.mpr ⟨a, (mem_nbr F0).mpr haz.symm⟩, by omega⟩))
      obtain ⟨P_mid, hP_mid, hP_mid_len, hP_mid_ends⟩ := add_edge_towards_zero_miss hP_init hab (fun h => h.2 rfl) hb_end0 ha_nbr0
      have hF1_eq : addEdges F0 {s(a, b)} = F1 := by
        ext p q; simp only [F0, addEdges, deleteEdges, Set.mem_singleton_iff]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, hEq⟩); exact h1
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hF1_ab; exact hF1_ab.symm
        · intro h1; by_cases hEq : s(p, q) = s(a, b); exact Or.inr ⟨h1.ne, hEq⟩; exact Or.inl ⟨h1, hEq⟩
      rw [hF1_eq] at hP_mid
      have hv_end1 : 0 < ends P_mid v := deg_odd_imp_ends_pos hP_mid (by
        have h1 : (nbr F1 v).card = (nbr F0 v).card := by
          have h := card_nbr_deleteEdge hF1_ab v; change (nbr F0 v).card = _ at h; simp [hva_ne, hvb_ne] at h; omega
        rw [h1, hdegF0 v]; simp [hva_ne, hvc_ne, hvb_ne, huv.symm]; omega)
      have hc_nbr1 : ∀ z ∈ nbr F1 c, 0 < ends P_mid z := fun z hz => by
        have hcz : F1.Adj c z := (mem_nbr F1).mp hz
        have hzb : z ≠ b := fun h => hcz.1.1.2 (by rw [h]; rfl)
        have hza : z ≠ a := fun h => hcz.1.1.1.2 (by rw [h, Sym2.eq_swap]; rfl)
        have hzu : z ≠ u := fun h => hno_uc (h ▸ hcz.1.1.1.1.1).symm
        apply deg_odd_imp_ends_pos hP_mid
        have hdeg_same : (nbr F1 z).card = (nbr F0 z).card := by
          have h := card_nbr_deleteEdge hF1_ab z; change (nbr F0 z).card = _ at h; simp [hza, hzb] at h; omega
        rw [hdeg_same]
        by_contra h0
        have hz_pos : 0 < (nbr F0 z).card := by rw [← hdeg_same]; exact card_pos.mpr ⟨c, (mem_nbr F1).mpr hcz.symm⟩
        exact hzu (hF0_only_u z (mem_evenActive_iff_bs.mpr ⟨hz_pos, by omega⟩))
      obtain ⟨P_fin, hP_fin, hP_fin_len, _⟩ := add_edge_towards_zero_miss hP_mid hvc_ne.symm (fun h => h.2 rfl) hv_end1 hc_nbr1
      have hF_eq : addEdges F1 {s(c, v)} = F := by
        ext p q; simp only [F1, addEdges, deleteEdges, Set.mem_singleton_iff]
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, hEq⟩); exact h1
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hF_cv; exact hF_cv.symm
        · intro h1; by_cases hEq : s(p, q) = s(c, v); exact Or.inr ⟨h1.ne, hEq⟩; exact Or.inl ⟨h1, hEq⟩
      rw [hF_eq] at hP_fin
      exact ⟨a, c, b, P_fin, hac, hab, hcb, hTacb, hua, hCac, hCcb, hbv, hP_fin, by omega⟩
  obtain ⟨a, c, b, P0, hac, hab, hcb, hTacb, hua, hCac, hCcb, hbv, hP0, hP0_len⟩ := hbase_F
  let F := deleteEdges (deleteEdges (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}) {s(c, b)}) {s(b, v)}
  have haE : a ∈ evenActive C := hTacb.symm ▸ mem_insert_self a _
  have hcE : c ∈ evenActive C := hTacb.symm ▸ mem_insert_of_mem (mem_insert_self c _)
  have hbE : b ∈ evenActive C := hTacb.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b))
  have hF_le : F ≤ C := fun _ _ h => h.1.1.1.1
  have hdegF_other : ∀ z : V, z ≠ u → z ≠ v → z ≠ a → z ≠ c → z ≠ b → (nbr F z).card = (nbr C z).card := by
    intro z hzu hzv hza hzc hzb
    have h1 : (deleteEdges C {s(u, a)}).Adj a c := ⟨hCac, fun h => by
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hua.ne h1.symm
      · rw [← h2] at hu_odd; have := (mem_evenActive_iff_bs.mp hcE).2; omega⟩
    have h2 : (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}).Adj c b := ⟨⟨hCcb, fun h => by
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← h1] at hu_odd; have := (mem_evenActive_iff_bs.mp hcE).2; omega
      · rw [← h2] at hu_odd; have := (mem_evenActive_iff_bs.mp hbE).2; omega⟩,
      fun h => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hac h1.symm; exact hab h2.symm⟩
    have h3 : (deleteEdges (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}) {s(c, b)}).Adj b v :=
      ⟨⟨⟨hbv, fun h => by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [← h1] at hu_odd; have := (mem_evenActive_iff_bs.mp hbE).2; omega
          · exact huv h2.symm⟩,
        fun h => by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hab h1.symm
          · rw [h2] at hv_odd; have := (mem_evenActive_iff_bs.mp haE).2; omega⟩,
        fun h => by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hcb h1.symm
          · rw [h2] at hv_odd; have := (mem_evenActive_iff_bs.mp hcE).2; omega⟩
    change (nbr (deleteEdges (deleteEdges (deleteEdges (deleteEdges C {s(u, a)}) {s(a, c)}) {s(c, b)}) {s(b, v)}) z).card = _
    rw [card_nbr_deleteEdge h3 z, card_nbr_deleteEdge h2 z, card_nbr_deleteEdge h1 z, card_nbr_deleteEdge hua z]
    simp [hzu, hzv, hza, hzc, hzb]
  -- Add `Sx' = Sx.erase u` at `x` (`|Sx'| <= 3` -> `qx <= 1` cycles), then `Sy' = Sy.erase v` at `y` (`|Sy'| <= 3` -> `qy <= 1` cycles)!
  let Sx' := Sx.erase u
  let Sy' := Sy.erase v
  have hm0 : Mixed F P0 [] := ⟨hP0.1, fun _ h => by simp at h, by simpa using hP0.2.1, fun e => by simpa using hP0.2.2 e⟩
  have hx_nbrF : nbr F x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw; exact Finset.notMem_empty w (hx_iso ▸ (mem_nbr C).mpr (hF_le ((mem_nbr F).mp hw)))
  have hfreshX : FreshStar F x Sx' := ⟨fun h => hxSx (mem_of_mem_erase h), fun w _ hF => Finset.notMem_empty w (hx_nbrF ▸ (mem_nbr F).mpr hF)⟩
  have hendsX : ∀ w ∈ nbr F x ∪ Sx', 0 < ends P0 w := fun w hw => by
    rw [hx_nbrF, empty_union] at hw
    have hwSx := mem_of_mem_erase hw
    have hwu : w ≠ u := (mem_erase.mp hw).1
    have hwv : w ≠ v := fun h => Finset.disjoint_left.mp hdisj hwSx (h ▸ hvSy)
    have hodd := hSx_odd w hwSx
    have hwa : w ≠ a := fun h => by rw [h] at hodd; have := (mem_evenActive_iff_bs.mp haE).2; omega
    have hwc : w ≠ c := fun h => by rw [h] at hodd; have := (mem_evenActive_iff_bs.mp hcE).2; omega
    have hwb : w ≠ b := fun h => by rw [h] at hodd; have := (mem_evenActive_iff_bs.mp hbE).2; omega
    exact deg_odd_imp_ends_pos hP0 (by rw [hdegF_other w hwu hwv hwa hwc hwb]; exact hodd)
  obtain ⟨R1, Cx, hm1, hcomX, hlen1, hCx_le, hse1⟩ := star_on_pathPart hm0 hfreshX hendsX
  simp only [List.append_nil] at hm1
  have hCx_le1 : Cx.length ≤ 1 := by
    have hcard : Sx'.card ≤ 3 := by rw [card_erase_of_mem huSx]; omega
    omega
  have hy_nbr1 : nbr (addStar F x Sx') y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    rcases (mem_nbr _).mp hw with hF | ⟨_, z, hzS', hEq⟩
    · exact Finset.notMem_empty w (hy_iso ▸ (mem_nbr C).mpr (hF_le hF))
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy h1.symm
      · exact hySx (h1 ▸ mem_of_mem_erase hzS')
  have hfreshY : FreshStar (addStar F x Sx') y Sy' :=
    ⟨fun h => hySy (mem_of_mem_erase h), fun w _ h1 => Finset.notMem_empty w (hy_nbr1 ▸ (mem_nbr _).mpr h1)⟩
  have hendsY : ∀ w ∈ nbr (addStar F x Sx') y ∪ Sy', 0 < ends R1 w := fun w hw => by
    rw [hy_nbr1, empty_union] at hw
    have hwSy := mem_of_mem_erase hw
    have hwv : w ≠ v := (mem_erase.mp hw).1
    have hwu : w ≠ u := fun h => Finset.disjoint_right.mp hdisj hwSy (h ▸ huSx)
    have hwx : w ≠ x := fun h => hxSy (h ▸ hwSy)
    have hw_notSx' : w ∉ Sx' := fun h => Finset.disjoint_right.mp hdisj hwSy (mem_of_mem_erase h)
    have hodd := hSy_odd w hwSy
    have hwa : w ≠ a := fun h => by rw [h] at hodd; have := (mem_evenActive_iff_bs.mp haE).2; omega
    have hwc : w ≠ c := fun h => by rw [h] at hodd; have := (mem_evenActive_iff_bs.mp hcE).2; omega
    have hwb : w ≠ b := fun h => by rw [h] at hodd; have := (mem_evenActive_iff_bs.mp hbE).2; omega
    have h0 : 0 < ends P0 w := deg_odd_imp_ends_pos hP0 (by rw [hdegF_other w hwu hwv hwa hwc hwb]; exact hodd)
    have hEq := hse1 w; simp [hwx, hw_notSx'] at hEq; omega
  obtain ⟨R2, Cy, hm2, hcomY, hlen2, hCy_le, _⟩ := star_on_pathPart hm1 hfreshY hendsY
  have hCy_le1 : Cy.length ≤ 1 := by
    have hcard : Sy'.card ≤ 3 := by rw [card_erase_of_mem hvSy]; omega
    omega
  -- Extend reserved path `P7 = [x, u, a, c, b, v, y]` at `x` (if `Cx = [cx]`) and at `y` (if `Cy = [cy]`)!
  have hP7_nd : ([x, u, a, c, b, v, y] : List V).Nodup := by
    have hxu : x ≠ u := fun h => hxSx (h ▸ huSx)
    have hxv : x ≠ v := fun h => hxSy (h ▸ hvSy)
    have hyu : y ≠ u := fun h => hySx (h ▸ huSx)
    have hyv : y ≠ v := fun h => hySy (h ▸ hvSy)
    have hxa : x ≠ a := fun h => hx_not_act (mem_filter.mpr ⟨mem_univ x, h ▸ (mem_evenActive_iff_bs.mp haE).1⟩)
    have hxc : x ≠ c := fun h => hx_not_act (mem_filter.mpr ⟨mem_univ x, h ▸ (mem_evenActive_iff_bs.mp hcE).1⟩)
    have hxb : x ≠ b := fun h => hx_not_act (mem_filter.mpr ⟨mem_univ x, h ▸ (mem_evenActive_iff_bs.mp hbE).1⟩)
    have hya : y ≠ a := fun h => hy_not_act (mem_filter.mpr ⟨mem_univ y, h ▸ (mem_evenActive_iff_bs.mp haE).1⟩)
    have hyc : y ≠ c := fun h => hy_not_act (mem_filter.mpr ⟨mem_univ y, h ▸ (mem_evenActive_iff_bs.mp hcE).1⟩)
    have hyb : y ≠ b := fun h => hy_not_act (mem_filter.mpr ⟨mem_univ y, h ▸ (mem_evenActive_iff_bs.mp hbE).1⟩)
    have hua_ne : u ≠ a := hua.ne
    have huc_ne : u ≠ c := fun h => by rw [h] at hu_odd; have := (mem_evenActive_iff_bs.mp hcE).2; omega
    have hub_ne : u ≠ b := fun h => by rw [h] at hu_odd; have := (mem_evenActive_iff_bs.mp hbE).2; omega
    have hva_ne : v ≠ a := fun h => by rw [h] at hv_odd; have := (mem_evenActive_iff_bs.mp haE).2; omega
    have hvc_ne : v ≠ c := fun h => by rw [h] at hv_odd; have := (mem_evenActive_iff_bs.mp hcE).2; omega
    have hvb_ne : v ≠ b := hbv.ne.symm
    simp [List.nodup_cons, hxu, hxa, hxc, hxb, hxv, hxy, hua_ne, huc_ne, hub_ne, huv, hyu.symm,
      hac, hab, hva_ne.symm, hya.symm, hcb, hvc_ne.symm, hyc.symm, hvb_ne.symm, hyb.symm, hyv.symm]
  -- Every neighbour of `x` on any `cx ∈ Cx` lies in `Sx'` (hence off `[x, u, a, c, b, v, y]`!),
  -- and every neighbour of `y` on any `cy ∈ Cy` lies in `Sy'` (hence off `[x, u, a, c, b, v, y]` and `≠ zx`!)!
  have hstep_X : ∃ (preX : List V) (extraX : List (List V)),
      (preX = [] ∨ ∃ zx ∈ Sx', preX = [zx]) ∧
      extraX.length = Cx.length ∧
      (∀ q ∈ extraX, 2 ≤ q.length ∧ q.Nodup) ∧
      (↑(steps (preX ++ [x])) : Multiset (Sym2 V)) + ↑(extraX.flatMap steps) = cyclesBag Cx := by
    cases Cx with
    | nil => exact ⟨[], [], Or.inl rfl, rfl, by simp, by simp [cyclesBag, steps]⟩
    | cons cx t =>
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hCx_le1; omega)
      subst ht
      have hcx : SimpleCycle (addStar (addStar F x Sx') y Sy') cx := hm2.2.1 cx (by simp)
      obtain ⟨zx, _, _, _, _, hzx, _, hznbr⟩ := cycle_two_nbrs hcx.1 hcx.2.1 (hcomX cx List.mem_cons_self)
      have hxzx : s(x, zx) ∈ cycleSteps cx := (hznbr zx).mpr (Or.inl rfl)
      have hzx_Sx' : zx ∈ Sx' := by
        have hadj := hcx.2.2 s(x, zx) hxzx
        rcases hadj with (hF | ⟨_, z, hzS', hEq⟩) | ⟨_, z, hzSy', hEq⟩
        · exact (Finset.notMem_empty zx (hx_nbrF ▸ (mem_nbr F).mpr hF)).elim
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact hzS'; dsimp only at h1; exact (hxSx (by rw [h1]; exact mem_of_mem_erase hzS')).elim
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hxy h1).elim; dsimp only at h1; exact (hxSy (by rw [h1]; exact mem_of_mem_erase hzSy')).elim
      obtain ⟨ox, hoxlen, hoxnd, _, _, hoxbag⟩ := open_cycle_at_edge hcx.1 hcx.2.1 hxzx
      refine ⟨[zx], [ox], Or.inr ⟨zx, hzx_Sx', rfl⟩, rfl, by simp [hoxnd, show 2 ≤ ox.length by have := hcx.1; omega], ?_⟩
      simp only [cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append,
        steps_cons_cons, steps_singleton, ← Multiset.cons_coe, Multiset.coe_nil, hoxbag,
        Sym2.eq_swap (a := zx) (b := x), Multiset.cons_add, Multiset.zero_add]
  have hstep_Y : ∃ (sufY : List V) (extraY : List (List V)),
      (sufY = [] ∨ ∃ zy ∈ Sy', sufY = [zy]) ∧
      extraY.length = Cy.length ∧
      (∀ q ∈ extraY, 2 ≤ q.length ∧ q.Nodup) ∧
      (↑(steps ([y] ++ sufY)) : Multiset (Sym2 V)) + ↑(extraY.flatMap steps) = cyclesBag Cy := by
    cases Cy with
    | nil => exact ⟨[], [], Or.inl rfl, rfl, by simp, by simp [cyclesBag, steps]⟩
    | cons cy t =>
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hCy_le1; omega)
      subst ht
      have hcy : SimpleCycle (addStar (addStar F x Sx') y Sy') cy := hm2.2.1 cy (by simp)
      obtain ⟨zy, _, _, _, _, hzy, _, hznbr⟩ := cycle_two_nbrs hcy.1 hcy.2.1 (hcomY cy List.mem_cons_self)
      have hyzy : s(y, zy) ∈ cycleSteps cy := (hznbr zy).mpr (Or.inl rfl)
      have hzy_Sy' : zy ∈ Sy' := by
        have hadj := hcy.2.2 s(y, zy) hyzy
        rcases hadj with h1 | ⟨_, z, hzSy', hEq⟩
        · exact (Finset.notMem_empty zy (hy_nbr1 ▸ (mem_nbr _).mpr h1)).elim
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact hzSy'; dsimp only at h1; exact (hySy (by rw [h1]; exact mem_of_mem_erase hzSy')).elim
      obtain ⟨oy, hoylen, hoynd, _, _, hoybag⟩ := open_cycle_at_edge hcy.1 hcy.2.1 hyzy
      refine ⟨[zy], [oy], Or.inr ⟨zy, hzy_Sy', rfl⟩, rfl, by simp [hoynd, show 2 ≤ oy.length by have := hcy.1; omega], ?_⟩
      simp only [cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append,
        steps_cons_cons, steps_singleton, ← Multiset.cons_coe, Multiset.coe_nil, hoybag,
        Multiset.cons_add, Multiset.zero_add]
  obtain ⟨preX, extraX, hpreX, hexX_len, hexX_val, hexX_bag⟩ := hstep_X
  obtain ⟨sufY, extraY, hsufY, hexY_len, hexY_val, hexY_bag⟩ := hstep_Y
  let Pbig : List V := preX ++ [x, u, a, c, b, v, y] ++ sufY
  have hzx_off : ∀ zx ∈ Sx', zx ∉ ([x, u, a, c, b, v, y] : List V) := fun zx hzx hmem => by
    have hzxSx := mem_of_mem_erase hzx
    have hodd := hSx_odd zx hzxSx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hxSx hzxSx
    · exact (mem_erase.mp hzx).1 rfl
    · have := (mem_evenActive_iff_bs.mp haE).2; omega
    · have := (mem_evenActive_iff_bs.mp hcE).2; omega
    · have := (mem_evenActive_iff_bs.mp hbE).2; omega
    · exact Finset.disjoint_left.mp hdisj hzxSx hvSy
    · exact hySx hzxSx
  have hzy_off : ∀ zy ∈ Sy', zy ∉ ([x, u, a, c, b, v, y] : List V) := fun zy hzy hmem => by
    have hzySy := mem_of_mem_erase hzy
    have hodd := hSy_odd zy hzySy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hxSy hzySy
    · exact Finset.disjoint_right.mp hdisj hzySy huSx
    · have := (mem_evenActive_iff_bs.mp haE).2; omega
    · have := (mem_evenActive_iff_bs.mp hcE).2; omega
    · have := (mem_evenActive_iff_bs.mp hbE).2; omega
    · exact (mem_erase.mp hzy).1 rfl
    · exact hySy hzySy
  have hPbig_nd : Pbig.Nodup := by
    dsimp only [Pbig]
    rcases hpreX with rfl | ⟨zx, hzx, rfl⟩ <;> rcases hsufY with rfl | ⟨zy, hzy, rfl⟩
    · simpa using hP7_nd
    · rw [List.nil_append, List.nodup_append]
      exact ⟨hP7_nd, List.nodup_singleton zy, fun p hp q hq hpq => hzy_off zy hzy (List.mem_singleton.mp hq ▸ hpq ▸ hp)⟩
    · rw [List.append_nil, List.singleton_append, List.nodup_cons]
      exact ⟨hzx_off zx hzx, hP7_nd⟩
    · have hzxzy : zx ≠ zy := fun h => Finset.disjoint_left.mp hdisj (mem_of_mem_erase hzx) (h ▸ mem_of_mem_erase hzy)
      simp only [List.cons_append, List.nodup_cons]
      refine ⟨fun h => by rcases List.mem_append.mp h with h1 | h2; exact hzx_off zx hzx h1; exact hzxzy (List.mem_singleton.mp h2), ?_⟩
      rw [List.nodup_append]
      exact ⟨hP7_nd, List.nodup_singleton zy, fun p hp q hq hpq => hzy_off zy hzy (List.mem_singleton.mp hq ▸ hpq ▸ hp)⟩
  have hPbig_steps : (↑(steps Pbig) : Multiset (Sym2 V)) =
      ↑(steps (preX ++ [x])) + ↑(steps [x, u, a, c, b, v, y]) + ↑(steps ([y] ++ sufY)) := by
    dsimp only [Pbig]
    rcases hpreX with rfl | ⟨zx, _, rfl⟩ <;> rcases hsufY with rfl | ⟨zy, _, rfl⟩
    · simp [steps]
    · simp only [List.nil_append, List.cons_append, steps, List.tail_cons, List.zip_cons_cons,
        List.zip_nil_right, List.map_cons, List.map_nil, ← Multiset.cons_coe, Multiset.coe_nil,
        ← Multiset.singleton_add, Multiset.zero_add, Multiset.add_zero]
      ac_rfl
    · simp only [List.append_nil, List.cons_append, List.nil_append, steps, List.tail_cons,
        List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, ← Multiset.cons_coe,
        Multiset.coe_nil, ← Multiset.singleton_add, Multiset.add_zero]
    · simp only [List.cons_append, List.nil_append, steps, List.tail_cons, List.zip_cons_cons,
        List.zip_nil_right, List.map_cons, List.map_nil, ← Multiset.cons_coe, Multiset.coe_nil,
        ← Multiset.singleton_add, Multiset.add_zero]
      ac_rfl
  have hadd_eq : addEdges (addStar (addStar F x Sx') y Sy') {s(x, u), s(u, a), s(a, c), s(c, b), s(b, v), s(v, y)} =
      addStar (addStar C x Sx) y Sy := by
    ext p q
    simp only [addEdges, addStar, F, deleteEdges, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (((⟨⟨⟨⟨hC, _⟩, _⟩, _⟩, _⟩ | ⟨hne, z, hzX, hEq⟩) | ⟨hne, z, hzY, hEq⟩) | ⟨hne, h1 | h2 | h3 | h4 | h5 | h6⟩)
      · exact Or.inl (Or.inl hC)
      · exact Or.inl (Or.inr ⟨hne, z, mem_of_mem_erase hzX, hEq⟩)
      · exact Or.inr ⟨hne, z, mem_of_mem_erase hzY, hEq⟩
      · exact Or.inl (Or.inr ⟨hne, u, huSx, h1⟩)
      · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl (Or.inl hua); exact Or.inl (Or.inl hua.symm)
      · rw [Sym2.eq_iff] at h3; rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl (Or.inl hCac); exact Or.inl (Or.inl hCac.symm)
      · rw [Sym2.eq_iff] at h4; rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl (Or.inl hCcb); exact Or.inl (Or.inl hCcb.symm)
      · rw [Sym2.eq_iff] at h5; rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl (Or.inl hbv); exact Or.inl (Or.inl hbv.symm)
      · exact Or.inr ⟨hne, v, hvSy, by rw [h6, Sym2.eq_swap]⟩
    · rintro ((hC | ⟨hne, z, hzX, hEq⟩) | ⟨hne, z, hzY, hEq⟩)
      · by_cases h2 : s(p, q) = s(u, a)
        · exact Or.inr ⟨hC.ne, Or.inr (Or.inl h2)⟩
        · by_cases h3 : s(p, q) = s(a, c)
          · exact Or.inr ⟨hC.ne, Or.inr (Or.inr (Or.inl h3))⟩
          · by_cases h4 : s(p, q) = s(c, b)
            · exact Or.inr ⟨hC.ne, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
            · by_cases h5 : s(p, q) = s(b, v)
              · exact Or.inr ⟨hC.ne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))⟩
              · exact Or.inl (Or.inl (Or.inl ⟨⟨⟨⟨hC, h2⟩, h3⟩, h4⟩, h5⟩))
      · by_cases hzu : z = u
        · subst hzu; exact Or.inr ⟨hne, Or.inl hEq⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hne, z, mem_erase.mpr ⟨hzu, hzX⟩, hEq⟩))
      · by_cases hzv : z = v
        · subst hzv; exact Or.inr ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hEq, Sym2.eq_swap])))))⟩
        · exact Or.inl (Or.inr ⟨hne, z, mem_erase.mpr ⟨hzv, hzY⟩, hEq⟩)
  have hP7_fresh : ∀ e ∈ steps [x, u, a, c, b, v, y], e ∉ (addStar (addStar F x Sx') y Sy').edgeSet := by
    intro e he hmem
    have hnot_xy : ∀ z ∈ Sx', s(x, z) ≠ s(x, u) ∧ s(x, z) ≠ s(u, a) ∧ s(x, z) ≠ s(a, c) ∧
        s(x, z) ≠ s(c, b) ∧ s(x, z) ≠ s(b, v) ∧ s(x, z) ≠ s(v, y) := fun z hz => by
      have hall : ∀ p q : V, p ∈ ([x, u, a, c, b, v, y] : List V) →
          q ∈ ([x, u, a, c, b, v, y] : List V) → s(x, z) ≠ s(p, q) := fun p q hp hq h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hzx_off z hz hq
        · exact hzx_off z hz hp
      exact ⟨hall x u (by simp) (by simp), hall u a (by simp) (by simp), hall a c (by simp) (by simp),
        hall c b (by simp) (by simp), hall b v (by simp) (by simp), hall v y (by simp) (by simp)⟩
    have hnot_yx : ∀ z ∈ Sy', s(y, z) ≠ s(x, u) ∧ s(y, z) ≠ s(u, a) ∧ s(y, z) ≠ s(a, c) ∧
        s(y, z) ≠ s(c, b) ∧ s(y, z) ≠ s(b, v) ∧ s(y, z) ≠ s(v, y) := fun z hz => by
      have hall : ∀ p q : V, p ∈ ([x, u, a, c, b, v, y] : List V) →
          q ∈ ([x, u, a, c, b, v, y] : List V) → s(y, z) ≠ s(p, q) := fun p q hp hq h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hzy_off z hz hq
        · exact hzy_off z hz hp
      exact ⟨hall x u (by simp) (by simp), hall u a (by simp) (by simp), hall a c (by simp) (by simp),
        hall c b (by simp) (by simp), hall b v (by simp) (by simp), hall v y (by simp) (by simp)⟩
    simp only [steps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hmem with (hF | ⟨_, z, hz, hEq⟩) | ⟨_, z, hz, hEq⟩
      · exact Finset.notMem_empty u (hx_nbrF ▸ (mem_nbr F).mpr hF)
      · exact (hnot_xy z hz).1 hEq.symm
      · exact (hnot_yx z hz).1 hEq.symm
    · rcases hmem with (⟨⟨⟨⟨_, hno⟩, _⟩, _⟩, _⟩ | ⟨_, z, hz, hEq⟩) | ⟨_, z, hz, hEq⟩
      · exact hno rfl
      · exact (hnot_xy z hz).2.1 hEq.symm
      · exact (hnot_yx z hz).2.1 hEq.symm
    · rcases hmem with (⟨⟨⟨_, hno⟩, _⟩, _⟩ | ⟨_, z, hz, hEq⟩) | ⟨_, z, hz, hEq⟩
      · exact hno rfl
      · exact (hnot_xy z hz).2.2.1 hEq.symm
      · exact (hnot_yx z hz).2.2.1 hEq.symm
    · rcases hmem with (⟨⟨_, hno⟩, _⟩ | ⟨_, z, hz, hEq⟩) | ⟨_, z, hz, hEq⟩
      · exact hno rfl
      · exact (hnot_xy z hz).2.2.2.1 hEq.symm
      · exact (hnot_yx z hz).2.2.2.1 hEq.symm
    · rcases hmem with (⟨_, hno⟩ | ⟨_, z, hz, hEq⟩) | ⟨_, z, hz, hEq⟩
      · exact hno rfl
      · exact (hnot_xy z hz).2.2.2.2.1 hEq.symm
      · exact (hnot_yx z hz).2.2.2.2.1 hEq.symm
    · rcases hmem with (hF | ⟨_, z, hz, hEq⟩) | ⟨_, z, hz, hEq⟩
      · exact Finset.notMem_empty v (hy_iso ▸ (mem_nbr C).mpr (hF_le hF.symm))
      · exact (hnot_xy z hz).2.2.2.2.2 hEq.symm
      · exact (hnot_yx z hz).2.2.2.2.2 hEq.symm
  let Q : List (List V) := Pbig :: (extraX ++ extraY)
  have hQ_bag : (↑(Q.flatMap steps) : Multiset (Sym2 V)) =
      ↑(steps [x, u, a, c, b, v, y]) + cyclesBag (Cy ++ Cx) := by
    simp only [Q, List.flatMap_cons, List.flatMap_append, ← Multiset.coe_add, hPbig_steps,
      cyclesBag, List.flatMap_append]
    change _ = ↑(steps [x, u, a, c, b, v, y]) + (cyclesBag Cy + cyclesBag Cx)
    rw [← hexX_bag, ← hexY_bag]; ac_rfl
  refine ⟨R2 ++ Q, ?_, ?_⟩
  · refine ⟨fun p hp => ?_, ?_, fun e => ?_⟩
    · rcases List.mem_append.mp hp with hpR | hpQ
      · exact ⟨(hm2.1 p hpR).1, (hm2.1 p hpR).2.1, fun e he => by
          rcases sym2_exists_eq e with ⟨p', q', rfl⟩
          exact hadd_eq ▸ Or.inl ((hm2.1 p hpR).2.2 s(p', q') he)⟩
      · have hp_v : 2 ≤ p.length ∧ p.Nodup := by
          rcases List.mem_cons.mp hpQ with rfl | hpXY
          · exact ⟨by simp [Pbig]; omega, hPbig_nd⟩
          · rcases List.mem_append.mp hpXY with h1 | h2; exact hexX_val p h1; exact hexY_val p h2
        refine ⟨hp_v.1, hp_v.2, fun e he => ?_⟩
        have hmem_bag : e ∈ (↑(steps [x, u, a, c, b, v, y]) : Multiset (Sym2 V)) + cyclesBag (Cy ++ Cx) := by
          rw [← hQ_bag, Multiset.mem_coe, List.mem_flatMap]; exact ⟨p, hpQ, he⟩
        rw [← hadd_eq]
        rcases Multiset.mem_add.mp hmem_bag with heP | heC
        · have heP' := Multiset.mem_coe.mp heP
          simp only [steps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
            List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at heP'
          have hnd := hP7_nd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
          rcases heP' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr ⟨hnd.1.1, by simp⟩
          · exact Or.inr ⟨hnd.2.1.1, by simp⟩
          · exact Or.inr ⟨hnd.2.2.1.1, by simp⟩
          · exact Or.inr ⟨hnd.2.2.2.1.1, by simp⟩
          · exact Or.inr ⟨hnd.2.2.2.2.1.1, by simp⟩
          · exact Or.inr ⟨hnd.2.2.2.2.2.1, by simp⟩
        · rcases sym2_exists_eq e with ⟨p', q', rfl⟩
          exact Or.inl ((hm2.2.2.2 s(p', q')).mp (List.mem_append_right _ (Multiset.mem_coe.mp heC)))
    · rw [List.flatMap_append, ← Multiset.coe_nodup, ← Multiset.coe_add, hQ_bag]
      have hnd_hm : (↑(R2.flatMap steps) + cyclesBag (Cy ++ Cx) : Multiset (Sym2 V)).Nodup := by
        simpa [cyclesBag, ← Multiset.coe_add] using Multiset.coe_nodup.mpr hm2.2.2.1
      have hnd_P7 : (↑(steps [x, u, a, c, b, v, y]) : Multiset (Sym2 V)).Nodup :=
        Multiset.coe_nodup.mpr (steps_nodup_of_nodup hP7_nd)
      have hdisj : Disjoint (↑(R2.flatMap steps) + cyclesBag (Cy ++ Cx)) (↑(steps [x, u, a, c, b, v, y])) :=
        Multiset.disjoint_right.mpr fun {e} he hmem => by
          have heG : e ∈ (addStar (addStar F x Sx') y Sy').edgeSet := (hm2.2.2.2 e).mp (by
            rcases Multiset.mem_add.mp hmem with h1 | h2
            · exact List.mem_append_left _ (Multiset.mem_coe.mp h1)
            · exact List.mem_append_right _ (Multiset.mem_coe.mp h2))
          exact hP7_fresh e (Multiset.mem_coe.mp he) heG
      have hre : (↑(R2.flatMap steps) : Multiset (Sym2 V)) + (↑(steps [x, u, a, c, b, v, y]) + cyclesBag (Cy ++ Cx)) =
          (↑(R2.flatMap steps) + cyclesBag (Cy ++ Cx)) + ↑(steps [x, u, a, c, b, v, y]) := by ac_rfl
      rw [hre, Multiset.nodup_add]; exact ⟨hnd_hm, hnd_P7, hdisj⟩
    · rcases sym2_exists_eq e with ⟨p', q', rfl⟩
      rw [← hadd_eq, List.flatMap_append, List.mem_append]
      have hQmem : s(p', q') ∈ Q.flatMap steps ↔ s(p', q') ∈ steps [x, u, a, c, b, v, y] ∨ s(p', q') ∈ (Cy ++ Cx).flatMap cycleSteps := by
        rw [← Multiset.mem_coe, hQ_bag, cyclesBag, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe]
      rw [hQmem]
      constructor
      · rintro (hR | hP | hCy)
        · exact Or.inl ((hm2.2.2.2 s(p', q')).mp (List.mem_append_left _ hR))
        · simp only [steps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
            List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hP
          have hnd := hP7_nd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
          rcases hP with h | h | h | h | h | h <;> rw [h]
          · exact Or.inr ⟨hnd.1.1, by simp⟩
          · exact Or.inr ⟨hnd.2.1.1, by simp⟩
          · exact Or.inr ⟨hnd.2.2.1.1, by simp⟩
          · exact Or.inr ⟨hnd.2.2.2.1.1, by simp⟩
          · exact Or.inr ⟨hnd.2.2.2.2.1.1, by simp⟩
          · exact Or.inr ⟨hnd.2.2.2.2.2.1, by simp⟩
        · exact Or.inl ((hm2.2.2.2 s(p', q')).mp (List.mem_append_right _ hCy))
      · rintro (hG | ⟨_, hE⟩)
        · rcases List.mem_append.mp ((hm2.2.2.2 s(p', q')).mpr hG) with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
          rcases hE with h | h | h | h | h | h <;> exact Or.inr (Or.inl (by rw [h]; simp [steps]))
  · simp only [List.length_append, Q, List.length_cons, hexX_len, hexY_len]
    have hodd_C := isSET_nonIsolatedCount_odd hS
    omega

/-- **Unified `<= 5`-Spoke SET Attachment (`MANUSCRIPT.md` Part IV):**
    A SET graph `C` on `2m + 1` vertices plus `1 <= |S| <= 5` edges from distinct `C`-odd vertices
    to arbitrary fresh outside centres `f v` decomposes into at most `m + 1` paths. -/
theorem set_attach_le5 {C : SimpleGraph V} (hS : IsSET C)
    {S : Finset V} (hS_pos : 1 ≤ S.card) (hS_le5 : S.card ≤ 5)
    (hS_odd : ∀ v ∈ S, (nbr C v).card % 2 = 1)
    (f : V → V) (hf_iso : ∀ v ∈ S, nbr C (f v) = ∅) :
    ∃ P : List (List V),
      PathDecomposition (addEdges C ((S.image fun v => s(v, f v)) : Set (Sym2 V))) P ∧
      2 * P.length ≤ NonIsolatedCount C + 1 := by
  let U : Finset V := S.image f
  let mult : Finset V := U.filter fun u => 2 ≤ (S.filter fun v => f v = u).card
  -- `mult.card <= 2` since each `u ∈ mult` owns `>= 2` disjoint vertices of `S` (`|S| <= 5`)!
  have hmult_le2 : mult.card ≤ 2 := by
    have hsum : ∑ u ∈ mult, (S.filter fun v => f v = u).card ≤ S.card := by
      have hdisj : Set.PairwiseDisjoint (mult : Set V) (fun u => S.filter fun v => f v = u) :=
        fun u1 _ u2 _ hne => Finset.disjoint_left.mpr fun v h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [← Finset.card_biUnion hdisj]
      exact card_le_card (Finset.biUnion_subset.mpr fun u _ => filter_subset _ _)
    have hge : 2 * mult.card ≤ ∑ u ∈ mult, (S.filter fun v => f v = u).card := by
      calc 2 * mult.card = ∑ _u ∈ mult, (2 : ℕ) := by simp [mul_comm]
        _ ≤ ∑ u ∈ mult, (S.filter fun v => f v = u).card := Finset.sum_le_sum fun u hu => (mem_filter.mp hu).2
    omega
  have hS_not_U : ∀ v ∈ S, ∀ u ∈ U, v ≠ u := fun v hv u hu hEq => by
    rcases mem_image.mp hu with ⟨w, hw, rfl⟩
    have h1 := hS_odd v hv; rw [hEq, hf_iso w hw] at h1; simp at h1
  -- Helper: extend any decomposition of `H_base` (which agrees with `C` outside `S_used`, leaving `S \ S_used`
  -- odd and `f(S \ S_used)` isolated and injective) by all singleton spokes in `S \ S_used`!
  have hextend_sing : ∀ (S_used : Finset V) (H_base : SimpleGraph V) (P_base : List (List V)),
      S_used ⊆ S →
      (∀ v ∈ S \ S_used, ∀ w ∈ S, f w = f v → w = v) →
      H_base = addEdges C ((S_used.image fun v => s(v, f v)) : Set (Sym2 V)) →
      PathDecomposition H_base P_base → 2 * P_base.length ≤ NonIsolatedCount C + 1 →
      ∃ P : List (List V),
        PathDecomposition (addEdges C ((S.image fun v => s(v, f v)) : Set (Sym2 V))) P ∧
        2 * P.length ≤ NonIsolatedCount C + 1 := by
    intro S_used H_base P_base hsub hsing hH_eq hPb hPb_len
    let Srem := S \ S_used
    have hSrem_odd : ∀ v ∈ Srem, (nbr H_base v).card % 2 = 1 := fun v hv => by
      have hvS := (mem_sdiff.mp hv).1; have hv_nu := (mem_sdiff.mp hv).2
      have hnbr_eq : nbr H_base v = nbr C v := by
        ext z; rw [hH_eq]; simp only [mem_nbr, addEdges, Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro (hC | ⟨_, w, hw, hEq⟩)
          · exact hC
          · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨_, h2⟩
            · exact (hv_nu hw).elim
            · exact (hS_not_U v hvS (f w) (mem_image_of_mem f (hsub hw)) h2.symm).elim
        · exact Or.inl
      rw [hnbr_eq]; exact hS_odd v hvS
    have hf_iso_rem : ∀ v ∈ Srem, nbr H_base (f v) = ∅ := fun v hv => by
      have hvS := (mem_sdiff.mp hv).1; have hv_nu := (mem_sdiff.mp hv).2
      rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
      rw [hH_eq] at hz
      simp only [mem_nbr, addEdges, Finset.mem_coe, Finset.mem_image] at hz
      rcases hz with hC | ⟨_, w, hw, hEq⟩
      · exact Finset.notMem_empty z (hf_iso v hvS ▸ (mem_nbr C).mpr hC)
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hS_not_U w (hsub hw) (f v) (mem_image_of_mem f hvS) h1
        · exact hv_nu (hsing v hv w (hsub hw) h2 ▸ hw)
    have hf_inj_rem : Set.InjOn f Srem := fun v1 hv1 v2 hv2 heq =>
      (hsing v1 hv1 v2 (mem_sdiff.mp hv2).1 heq.symm).symm
    obtain ⟨P', hP', hP'len⟩ := extend_paths_at_odd_vertices hPb Srem f hSrem_odd hf_iso_rem hf_inj_rem
    have hgraph_eq : addEdges H_base ((Srem.image fun v => s(v, f v)) : Set (Sym2 V)) =
        addEdges C ((S.image fun v => s(v, f v)) : Set (Sym2 V)) := by
      rw [hH_eq]; ext a b
      simp only [addEdges, Finset.mem_coe, Finset.mem_image, Srem, mem_sdiff]
      constructor
      · rintro ((hC | ⟨hne, w, hw, hEq⟩) | ⟨hne, w, ⟨hwS, _⟩, hEq⟩)
        · exact Or.inl hC
        · exact Or.inr ⟨hne, w, hsub hw, hEq⟩
        · exact Or.inr ⟨hne, w, hwS, hEq⟩
      · rintro (hC | ⟨hne, w, hwS, hEq⟩)
        · exact Or.inl (Or.inl hC)
        · by_cases hwu : w ∈ S_used
          · exact Or.inl (Or.inr ⟨hne, w, hwu, hEq⟩)
          · exact Or.inr ⟨hne, w, ⟨hwS, hwu⟩, hEq⟩
    exact ⟨P', hgraph_eq ▸ hP', by omega⟩
  by_cases hm0 : mult.card = 0
  · -- Every spoke has a distinct centre (`f` injective on `S`): `set_special_even` + `extend_paths_at_odd_vertices`!
    obtain ⟨a0, b0, _, hab0, _, _, hE3, _, _, _⟩ := isSET_exists_triangle hS
    obtain ⟨P0, hP0, hP0_len, _, _, _⟩ := set_special_even hS
      (hE3.symm ▸ mem_insert_self a0 _) (hE3.symm ▸ mem_insert_of_mem (mem_insert_self b0 _)) hab0
    have hsing_all : ∀ v ∈ S \ ∅, ∀ w ∈ S, f w = f v → w = v := fun v hv w hw hEq => by
      by_contra hne
      have hvS := (mem_sdiff.mp hv).1
      have h2 : 2 ≤ (S.filter fun z => f z = f v).card := by
        have hsub : ({v, w} : Finset V) ⊆ S.filter fun z => f z = f v := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact mem_filter.mpr ⟨hvS, rfl⟩; exact mem_filter.mpr ⟨hw, hEq⟩
        exact (Finset.card_pair (Ne.symm hne)) ▸ card_le_card hsub
      have hpos : 0 < mult.card := Finset.card_pos.mpr ⟨f v, mem_filter.mpr ⟨mem_image_of_mem f hvS, h2⟩⟩
      omega
    exact hextend_sing ∅ C P0 (empty_subset S) hsing_all (by ext a b; simp [addEdges]) hP0 hP0_len.le
  · by_cases hm1 : mult.card = 1
    · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hm1
      have hx_mult : x ∈ mult := hx_eq ▸ mem_singleton_self x
      let Sx := S.filter fun v => f v = x
      have hSx_ge2 : 2 ≤ Sx.card := (mem_filter.mp hx_mult).2
      have hSx_le6 : Sx.card ≤ 6 := le_trans (card_le_card (filter_subset _ _)) (by omega)
      have hx_iso : nbr C x = ∅ := by
        rcases mem_image.mp (mem_filter.mp hx_mult).1 with ⟨v, hvS, rfl⟩; exact hf_iso v hvS
      obtain ⟨P_base, hPb, hPb_len⟩ := set_attach_A1_le6 hS hx_iso (by omega) hSx_le6 (fun v hv => hS_odd v (mem_filter.mp hv).1)
      have hH_eq : addStar C x Sx = addEdges C ((Sx.image fun v => s(v, f v)) : Set (Sym2 V)) := by
        ext a b; simp only [addStar, addEdges, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro (h | ⟨hne, w, hw, hEq⟩); exact Or.inl h
          exact Or.inr ⟨hne, w, hw, by rw [(mem_filter.mp hw).2, Sym2.eq_swap]; exact hEq.symm⟩
        · rintro (h | ⟨hne, w, hw, hEq⟩); exact Or.inl h
          exact Or.inr ⟨hne, w, hw, by rw [← hEq, (mem_filter.mp hw).2, Sym2.eq_swap]⟩
      refine hextend_sing Sx (addStar C x Sx) P_base (filter_subset _ _) ?_ hH_eq hPb hPb_len
      intro v hv w hw hEq
      by_contra hne
      have hvS := (mem_sdiff.mp hv).1; have hv_nx : f v ≠ x := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvS, h⟩)
      have h2 : 2 ≤ (S.filter fun z => f z = f v).card := by
        have hsub : ({v, w} : Finset V) ⊆ S.filter fun z => f z = f v := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact mem_filter.mpr ⟨hvS, rfl⟩; exact mem_filter.mpr ⟨hw, hEq⟩
        exact (Finset.card_pair (Ne.symm hne)) ▸ card_le_card hsub
      have hm : f v ∈ mult := mem_filter.mpr ⟨mem_image_of_mem f hvS, h2⟩
      rw [hx_eq, mem_singleton] at hm; exact hv_nx hm
    · -- `mult.card = 2`: two centres `x ≠ y`, each with `2 <= |Sx|, |Sy| <= 3 <= 4`!
      have hm2 : mult.card = 2 := by omega
      obtain ⟨x, y, hxy, hmult_eq⟩ := Finset.card_eq_two.mp hm2
      let Sx := S.filter fun v => f v = x
      let Sy := S.filter fun v => f v = y
      have hx_mult : x ∈ mult := hmult_eq ▸ mem_insert_self x {y}
      have hy_mult : y ∈ mult := hmult_eq ▸ mem_insert_of_mem (mem_singleton_self y)
      have hdisj : Disjoint Sx Sy := Finset.disjoint_left.mpr fun v h1 h2 => hxy ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hSx_ge2 : 2 ≤ Sx.card := (mem_filter.mp hx_mult).2
      have hSy_ge2 : 2 ≤ Sy.card := (mem_filter.mp hy_mult).2
      have hsum_le5 : Sx.card + Sy.card ≤ 5 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact le_trans (card_le_card (Finset.union_subset (filter_subset _ _) (filter_subset _ _))) hS_le5
      have hx_iso : nbr C x = ∅ := by rcases mem_image.mp (mem_filter.mp hx_mult).1 with ⟨v, hvS, rfl⟩; exact hf_iso v hvS
      have hy_iso : nbr C y = ∅ := by rcases mem_image.mp (mem_filter.mp hy_mult).1 with ⟨v, hvS, rfl⟩; exact hf_iso v hvS
      obtain ⟨P_base, hPb, hPb_len⟩ := set_attach_A2_le4 hS hxy hx_iso hy_iso hdisj
        (by omega) (by omega) (by omega) (by omega)
        (fun v hv => hS_odd v (mem_filter.mp hv).1) (fun v hv => hS_odd v (mem_filter.mp hv).1)
      have hH_eq : addStar (addStar C x Sx) y Sy = addEdges C (((Sx ∪ Sy).image fun v => s(v, f v)) : Set (Sym2 V)) := by
        ext a b; simp only [addStar, addEdges, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, mem_union]
        constructor
        · rintro ((h | ⟨hne, w, hw, hEq⟩) | ⟨hne, w, hw, hEq⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hne, w, Or.inl hw, by rw [(mem_filter.mp hw).2, Sym2.eq_swap]; exact hEq.symm⟩
          · exact Or.inr ⟨hne, w, Or.inr hw, by rw [(mem_filter.mp hw).2, Sym2.eq_swap]; exact hEq.symm⟩
        · rintro (h | ⟨hne, w, hw | hw, hEq⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨hne, w, hw, by rw [← hEq, (mem_filter.mp hw).2, Sym2.eq_swap]⟩)
          · exact Or.inr ⟨hne, w, hw, by rw [← hEq, (mem_filter.mp hw).2, Sym2.eq_swap]⟩
      refine hextend_sing (Sx ∪ Sy) (addStar (addStar C x Sx) y Sy) P_base
        (Finset.union_subset (filter_subset _ _) (filter_subset _ _)) ?_ hH_eq hPb hPb_len
      intro v hv w hw hEq
      by_contra hne
      have hvS := (mem_sdiff.mp hv).1
      have hv_nxy : f v ≠ x ∧ f v ≠ y := ⟨fun h => (mem_sdiff.mp hv).2 (mem_union_left _ (mem_filter.mpr ⟨hvS, h⟩)),
        fun h => (mem_sdiff.mp hv).2 (mem_union_right _ (mem_filter.mpr ⟨hvS, h⟩))⟩
      have h2 : 2 ≤ (S.filter fun z => f z = f v).card := by
        have hsub : ({v, w} : Finset V) ⊆ S.filter fun z => f z = f v := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact mem_filter.mpr ⟨hvS, rfl⟩; exact mem_filter.mpr ⟨hw, hEq⟩
        exact (Finset.card_pair (Ne.symm hne)) ▸ card_le_card hsub
      have hm : f v ∈ mult := mem_filter.mpr ⟨mem_image_of_mem f hvS, h2⟩
      rw [hmult_eq, mem_insert, mem_singleton] at hm
      rcases hm with h | h; exact hv_nxy.1 h; exact hv_nxy.2 h

/-- **Unified `<= 6`-Spoke Two-Centre SET Attachment (`MANUSCRIPT.md` Part I, P2/P5):**
    A SET graph `C` on `2m + 1` vertices plus `1 <= |S| <= 6` edges from distinct `C`-odd vertices
    to at most `2` fresh outside centres decomposes into at most `m + 1` paths. -/
theorem set_attach_le6_two_centres {C : SimpleGraph V} (hS : IsSET C)
    {S : Finset V} (hS_pos : 1 ≤ S.card) (hS_le6 : S.card ≤ 6)
    (hS_odd : ∀ v ∈ S, (nbr C v).card % 2 = 1)
    (f : V → V) (hf_iso : ∀ v ∈ S, nbr C (f v) = ∅)
    (hU_le2 : (S.image f).card ≤ 2) :
    ∃ P : List (List V),
      PathDecomposition (addEdges C ((S.image fun v => s(v, f v)) : Set (Sym2 V))) P ∧
      2 * P.length ≤ NonIsolatedCount C + 1 := by
  by_cases h5 : S.card ≤ 5
  · exact set_attach_le5 hS hS_pos h5 hS_odd f hf_iso
  · have hS6 : S.card = 6 := by omega
    have hU_pos : 1 ≤ (S.image f).card := Finset.card_pos.mpr (Finset.Nonempty.image (Finset.card_pos.mp (by omega)) f)
    by_cases hU1 : (S.image f).card = 1
    · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hU1
      have hfx : ∀ v ∈ S, f v = x := fun v hv => mem_singleton.mp (hx_eq ▸ mem_image_of_mem f hv)
      obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hx_iso : nbr C x = ∅ := by rw [← hfx v0 hv0]; exact hf_iso v0 hv0
      obtain ⟨P, hP, hPlen⟩ := set_attach_A1_le6 hS hx_iso hS_pos hS_le6 hS_odd
      have hEq : addStar C x S = addEdges C ((S.image fun v => s(v, f v)) : Set (Sym2 V)) := by
        ext a b; simp only [addStar, addEdges, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro (h | ⟨hne, w, hw, hE⟩); exact Or.inl h; exact Or.inr ⟨hne, w, hw, by rw [hfx w hw, Sym2.eq_swap]; exact hE.symm⟩
        · rintro (h | ⟨hne, w, hw, hE⟩); exact Or.inl h; exact Or.inr ⟨hne, w, hw, by rw [← hE, hfx w hw, Sym2.eq_swap]⟩
      exact ⟨P, hEq ▸ hP, hPlen⟩
    · have hU2 : (S.image f).card = 2 := by omega
      obtain ⟨x, y, hxy, hUeq⟩ := Finset.card_eq_two.mp hU2
      let Sx := S.filter fun v => f v = x
      let Sy := S.filter fun v => f v = y
      have hdisj : Disjoint Sx Sy := Finset.disjoint_left.mpr fun v h1 h2 => hxy ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hunion : Sx ∪ Sy = S := by
        ext v; simp only [Sx, Sy, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hv; have hm : f v ∈ ({x, y} : Finset V) := hUeq ▸ mem_image_of_mem f hv
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, h⟩
      have hSx_pos : 1 ≤ Sx.card := by
        have hm : x ∈ S.image f := hUeq ▸ mem_insert_self x {y}
        rcases mem_image.mp hm with ⟨v, hv, rfl⟩; exact Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩
      have hSy_pos : 1 ≤ Sy.card := by
        have hm : y ∈ S.image f := hUeq ▸ mem_insert_of_mem (mem_singleton_self y)
        rcases mem_image.mp hm with ⟨v, hv, rfl⟩; exact Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩
      have hsum6 : Sx.card + Sy.card = 6 := by rw [← Finset.card_union_of_disjoint hdisj, hunion, hS6]
      have hx_iso : nbr C x = ∅ := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hSx_pos; rw [← (mem_filter.mp hv).2]; exact hf_iso v (mem_filter.mp hv).1
      have hy_iso : nbr C y = ∅ := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hSy_pos; rw [← (mem_filter.mp hv).2]; exact hf_iso v (mem_filter.mp hv).1
      have hadd_eq : addStar (addStar C x Sx) y Sy = addEdges C ((S.image fun v => s(v, f v)) : Set (Sym2 V)) := by
        rw [← hunion]; ext a b; simp only [addStar, addEdges, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, mem_union]
        constructor
        · rintro ((h | ⟨hne, w, hw, hE⟩) | ⟨hne, w, hw, hE⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hne, w, Or.inl hw, by rw [(mem_filter.mp hw).2, Sym2.eq_swap]; exact hE.symm⟩
          · exact Or.inr ⟨hne, w, Or.inr hw, by rw [(mem_filter.mp hw).2, Sym2.eq_swap]; exact hE.symm⟩
        · rintro (h | ⟨hne, w, hw | hw, hE⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨hne, w, hw, by rw [← hE, (mem_filter.mp hw).2, Sym2.eq_swap]⟩)
          · exact Or.inr ⟨hne, w, hw, by rw [← hE, (mem_filter.mp hw).2, Sym2.eq_swap]⟩
      by_cases hle4 : Sx.card ≤ 4 ∧ Sy.card ≤ 4
      · obtain ⟨P, hP, hPlen⟩ := set_attach_A2_le4 hS hxy hx_iso hy_iso hdisj hSx_pos hle4.1 hSy_pos hle4.2
          (fun v hv => hS_odd v (mem_filter.mp hv).1) (fun v hv => hS_odd v (mem_filter.mp hv).1)
        exact ⟨P, hadd_eq ▸ hP, hPlen⟩
      · -- Either `|Sx| = 5, |Sy| = 1` OR `|Sx| = 1, |Sy| = 5`: `set_attach_A1_le6` + 1 singleton extension!
        have h51 : ∀ (a b : V) (Sa Sb : Finset V), a ≠ b → Disjoint Sa Sb → Sa ∪ Sb = S →
            Sa.card = 5 → Sb.card = 1 → nbr C a = ∅ → nbr C b = ∅ →
            (∀ v ∈ Sa, f v = a) → (∀ v ∈ Sb, f v = b) →
            ∃ P : List (List V), PathDecomposition (addEdges C ((S.image fun v => s(v, f v)) : Set (Sym2 V))) P ∧
              2 * P.length ≤ NonIsolatedCount C + 1 := by
          intro a b Sa Sb hab hdj hun h5a h1b ha_iso hb_iso hfa hfb
          obtain ⟨P0, hP0, hP0_len⟩ := set_attach_A1_le6 hS ha_iso (by omega) (by omega)
            (fun v hv => hS_odd v (hun ▸ mem_union_left _ hv))
          have hSb_odd : ∀ v ∈ Sb, (nbr (addStar C a Sa) v).card % 2 = 1 := fun v hv => by
            have hnbr : nbr (addStar C a Sa) v = nbr C v := by
              ext z; simp only [mem_nbr, addStar, addEdges, Set.mem_ofPred_eq]
              constructor
              · rintro (h | ⟨_, w, hw, hE⟩); exact h
                rw [Sym2.eq_iff] at hE; rcases hE with ⟨h1, _⟩ | ⟨h1, _⟩
                · have h1' := hS_odd v (hun ▸ mem_union_right _ hv); rw [h1, ha_iso] at h1'; simp at h1'
                · exact (Finset.disjoint_right.mp hdj hv (h1 ▸ hw)).elim
              · exact Or.inl
            rw [hnbr]; exact hS_odd v (hun ▸ mem_union_right _ hv)
          have hb_iso1 : ∀ v ∈ Sb, nbr (addStar C a Sa) (f v) = ∅ := fun v hv => by
            rw [hfb v hv, Finset.eq_empty_iff_forall_notMem]; intro z hz
            rcases (mem_nbr _).mp hz with h | ⟨_, w, hw, hE⟩
            · exact Finset.notMem_empty z (hb_iso ▸ (mem_nbr C).mpr h)
            · rw [Sym2.eq_iff] at hE; rcases hE with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hab h1.symm
              · have h1' := hS_odd w (hun ▸ mem_union_left _ hw); rw [← h1, hb_iso] at h1'; simp at h1'
          have hfb_inj : Set.InjOn f Sb := fun v1 hv1 v2 hv2 _ => by
            obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp h1b
            exact (mem_singleton.mp (hv0 ▸ hv1)).trans (mem_singleton.mp (hv0 ▸ hv2)).symm
          obtain ⟨P', hP', hP'len⟩ := extend_paths_at_odd_vertices hP0 Sb f hSb_odd hb_iso1 hfb_inj
          have hEq : addEdges (addStar C a Sa) ((Sb.image fun v => s(v, f v)) : Set (Sym2 V)) =
              addEdges C ((S.image fun v => s(v, f v)) : Set (Sym2 V)) := by
            rw [← hun]; ext p q; simp only [addStar, addEdges, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, mem_union]
            constructor
            · rintro ((h | ⟨hne, w, hw, hE⟩) | ⟨hne, w, hw, hE⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hne, w, Or.inl hw, by rw [hfa w hw, Sym2.eq_swap]; exact hE.symm⟩
              · exact Or.inr ⟨hne, w, Or.inr hw, hE⟩
            · rintro (h | ⟨hne, w, hw | hw, hE⟩)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr ⟨hne, w, hw, by rw [← hE, hfa w hw, Sym2.eq_swap]⟩)
              · exact Or.inr ⟨hne, w, hw, hE⟩
          exact ⟨P', hEq ▸ hP', by omega⟩
        by_cases hx5 : Sx.card = 5
        · exact h51 x y Sx Sy hxy hdisj hunion hx5 (by omega) hx_iso hy_iso
            (fun v hv => (mem_filter.mp hv).2) (fun v hv => (mem_filter.mp hv).2)
        · exact h51 y x Sy Sx hxy.symm hdisj.symm (by rw [Finset.union_comm]; exact hunion) (by omega) (by omega)
            hy_iso hx_iso (fun v hv => (mem_filter.mp hv).2) (fun v hv => (mem_filter.mp hv).2)

/-- Common lift wrapper turning any SET attachment cover on `restrictGraph G W` into `Lift (restrictGraph G Wᶜ) G ((W.card + 1) / 2)`. -/
private lemma lift_of_set_attach_cover {G : SimpleGraph V} {W : Finset V}
    (hW_act : ∀ v ∈ W, v ∈ active (restrictGraph G W))
    (hcut_spec : ∀ v ∈ W, ∀ u1 ∉ W, G.Adj v u1 →
      (nbr (restrictGraph G W) v).card % 2 = 1 ∧ ∀ u2 ∉ W, G.Adj v u2 → u2 = u1)
    (hattach : let Scut := W.filter fun v => ∃ u ∉ W, G.Adj v u
      let f : V → V := fun v => if h : ∃ u ∉ W, G.Adj v u then h.choose else v
      ∃ P1 : List (List V),
        PathDecomposition (addEdges (restrictGraph G W) ((Scut.image fun v => s(v, f v)) : Set (Sym2 V))) P1 ∧
        2 * P1.length ≤ NonIsolatedCount (restrictGraph G W) + 1) :
    Lift (restrictGraph G Wᶜ) G ((W.card + 1) / 2) := by
  let Scut := W.filter fun v => ∃ u ∉ W, G.Adj v u
  let f : V → V := fun v => if h : ∃ u ∉ W, G.Adj v u then h.choose else v
  obtain ⟨P1, hP1, hP1_len⟩ := hattach
  have hnW : NonIsolatedCount (restrictGraph G W) = W.card := by
    have hact_eq : active (restrictGraph G W) = W := by
      ext v; constructor
      · intro hv; obtain ⟨z, hz⟩ := (mem_active_iff _).mp hv; exact hz.2.1
      · exact hW_act v
    unfold NonIsolatedCount; rw [hact_eq]
  intro P0 hP0
  let G1 := addEdges (restrictGraph G W) ((Scut.image fun v => s(v, f v)) : Set (Sym2 V))
  have hpart : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ (restrictGraph G Wᶜ).edgeSet ∨ e ∈ G1.edgeSet := by
    intro e; rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [G1, restrictGraph, addEdges, mem_edgeSet, mem_compl, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro hG
      by_cases ha : a ∈ W <;> by_cases hb : b ∈ W
      · exact Or.inr (Or.inl ⟨hG, ha, hb⟩)
      · have hex : ∃ u ∉ W, G.Adj a u := ⟨b, hb, hG⟩
        have hf_eq : f a = b := by
          have hch := hex.choose_spec
          have hspec := (hcut_spec a ha b hb hG).2 hex.choose hch.1 hch.2
          simpa [f, dif_pos hex] using hspec
        exact Or.inr (Or.inr ⟨hG.ne, a, mem_filter.mpr ⟨ha, hex⟩, by rw [hf_eq]⟩)
      · have hex : ∃ u ∉ W, G.Adj b u := ⟨a, ha, hG.symm⟩
        have hf_eq : f b = a := by
          have hch := hex.choose_spec
          have hspec := (hcut_spec b hb a ha hG.symm).2 hex.choose hch.1 hch.2
          simpa [f, dif_pos hex] using hspec
        exact Or.inr (Or.inr ⟨hG.ne, b, mem_filter.mpr ⟨hb, hex⟩, by rw [hf_eq, Sym2.eq_swap]⟩)
      · exact Or.inl ⟨hG, ha, hb⟩
    · rintro (⟨hG, _, _⟩ | (⟨hG, _, _⟩ | ⟨_, w, hw, hEq⟩))
      · exact hG
      · exact hG
      · have hex := (mem_filter.mp hw).2
        have hGw : G.Adj w (f w) := by simpa [f, dif_pos hex] using hex.choose_spec.2
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGw; exact hGw.symm
  have hdisj : ∀ e : Sym2 V, e ∈ (restrictGraph G Wᶜ).edgeSet → e ∉ G1.edgeSet := by
    intro e h0 h1; rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [restrictGraph, mem_edgeSet, mem_compl] at h0
    simp only [G1, restrictGraph, addEdges, mem_edgeSet, Finset.mem_coe, Finset.mem_image] at h1
    rcases h1 with ⟨_, ha, _⟩ | ⟨_, w, hw, hEq⟩
    · exact h0.2.1 ha
    · have hwW := (mem_filter.mp hw).1
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨h1, _⟩; exact h0.2.1 hwW; exact h0.2.2 (h1 ▸ hwW)
  refine ⟨P0 ++ P1, ⟨fun p hp => ?_, ?_, fun e => ?_⟩, ?_⟩
  · rcases List.mem_append.mp hp with h0 | h1
    · obtain ⟨h2, hnd, hadj⟩ := hP0.1 p h0
      exact ⟨h2, hnd, fun e he => (hpart e).mpr (Or.inl (hadj e he))⟩
    · obtain ⟨h2, hnd, hadj⟩ := hP1.1 p h1
      exact ⟨h2, hnd, fun e he => (hpart e).mpr (Or.inr (hadj e he))⟩
  · rw [List.flatMap_append, List.nodup_append]
    exact ⟨hP0.2.1, hP1.2.1, fun e1 h1 e2 h2 hEq =>
      hdisj e1 ((hP0.2.2 e1).mp h1) ((hP1.2.2 e1).mp (hEq ▸ h2))⟩
  · rw [List.flatMap_append, List.mem_append, hP0.2.2 e, hP1.2.2 e, hpart e]
  · rw [List.length_append]; omega

/-- **Lift for `<= 5`-Spoke SET Cuts (Part IV & Part II):** -/
theorem lift_remove_set_cut_le5 {G : SimpleGraph V} {W : Finset V}
    (hSET : IsSET (restrictGraph G W))
    (hW_act : ∀ v ∈ W, v ∈ active (restrictGraph G W))
    (hcut_spec : ∀ v ∈ W, ∀ u1 ∉ W, G.Adj v u1 →
      (nbr (restrictGraph G W) v).card % 2 = 1 ∧ ∀ u2 ∉ W, G.Adj v u2 → u2 = u1)
    (hcut_pos : 1 ≤ (W.filter fun v => ∃ u ∉ W, G.Adj v u).card)
    (hcut_le5 : (W.filter fun v => ∃ u ∉ W, G.Adj v u).card ≤ 5) :
    Lift (restrictGraph G Wᶜ) G ((W.card + 1) / 2) := by
  refine lift_of_set_attach_cover hW_act hcut_spec ?_
  let Scut := W.filter fun v => ∃ u ∉ W, G.Adj v u
  let f : V → V := fun v => if h : ∃ u ∉ W, G.Adj v u then h.choose else v
  refine set_attach_le5 hSET hcut_pos hcut_le5 (fun v hv => ?_) f (fun v hv => ?_)
  · obtain ⟨hvW, u, huW, hG⟩ := mem_filter.mp hv
    exact (hcut_spec v hvW u huW hG).1
  · have hex := (mem_filter.mp hv).2
    have hfv_out : f v ∉ W := by simpa [f, dif_pos hex] using hex.choose_spec.1
    rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
    exact hfv_out ((mem_nbr _).mp hz).2.1

/-- **Lift for `<= 6`-Spoke Two-Centre SET Cuts (`P2`, `P5` in Part II):** -/
theorem lift_remove_set_cut_two_centres {G : SimpleGraph V} {W : Finset V}
    (hSET : IsSET (restrictGraph G W))
    (hW_act : ∀ v ∈ W, v ∈ active (restrictGraph G W))
    (hcut_spec : ∀ v ∈ W, ∀ u1 ∉ W, G.Adj v u1 →
      (nbr (restrictGraph G W) v).card % 2 = 1 ∧ ∀ u2 ∉ W, G.Adj v u2 → u2 = u1)
    (hcut_pos : 1 ≤ (W.filter fun v => ∃ u ∉ W, G.Adj v u).card)
    (hcut_le6 : (W.filter fun v => ∃ u ∉ W, G.Adj v u).card ≤ 6)
    (hcent_le2 : (Finset.univ.filter fun u => u ∉ W ∧ ∃ v ∈ W, G.Adj v u).card ≤ 2) :
    Lift (restrictGraph G Wᶜ) G ((W.card + 1) / 2) := by
  refine lift_of_set_attach_cover hW_act hcut_spec ?_
  let Scut := W.filter fun v => ∃ u ∉ W, G.Adj v u
  let f : V → V := fun v => if h : ∃ u ∉ W, G.Adj v u then h.choose else v
  have himg_sub : Scut.image f ⊆ Finset.univ.filter fun u => u ∉ W ∧ ∃ v ∈ W, G.Adj v u := by
    intro u hu
    rcases mem_image.mp hu with ⟨v, hv, rfl⟩
    obtain ⟨hvW, hex⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_univ _, ?_, v, hvW, ?_⟩
    · simpa [f, dif_pos hex] using hex.choose_spec.1
    · simpa [f, dif_pos hex] using hex.choose_spec.2
  refine set_attach_le6_two_centres hSET hcut_pos hcut_le6 (fun v hv => ?_) f (fun v hv => ?_)
    (le_trans (card_le_card himg_sub) hcent_le2)
  · obtain ⟨hvW, u, huW, hG⟩ := mem_filter.mp hv
    exact (hcut_spec v hvW u huW hG).1
  · have hex := (mem_filter.mp hv).2
    have hfv_out : f v ∉ W := by simpa [f, dif_pos hex] using hex.choose_spec.1
    rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
    exact hfv_out ((mem_nbr _).mp hz).2.1

/-- **Triangle Bridge Lift (`P1` for `K_3`, Part IV):**
    A triangle `W = {a, b, c}` attached to `Wᶜ` by a single bridge `s(a, x)` (`x ∉ W`, positive odd in
    `restrictGraph G Wᶜ`) lifts from `restrictGraph G Wᶜ` to `G` at cost `1`! -/
theorem lift_P1_triangle_bridge {G : SimpleGraph V} {a b c x : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hax : a ≠ x) (hbx : b ≠ x) (hcx : c ≠ x)
    (hGab : G.Adj a b) (hGac : G.Adj a c) (hGbc : G.Adj b c) (hGax : G.Adj a x)
    (hcut : ∀ v ∈ ({a, b, c} : Finset V), ∀ u ∉ ({a, b, c} : Finset V), G.Adj v u → v = a ∧ u = x)
    (hx_odd : (nbr (restrictGraph G ({a, b, c} : Finset V)ᶜ) x).card % 2 = 1) :
    Lift (restrictGraph G ({a, b, c} : Finset V)ᶜ) G 1 := by
  let W : Finset V := {a, b, c}
  let H := restrictGraph G Wᶜ
  intro P0 hP0
  have hx_end : 0 < ends P0 x := deg_odd_imp_ends_pos hP0 hx_odd
  -- Find a path `p ∈ P0` ending at `x`, orient it to end at `x`, and extend by `[a, b, c]` + separate path `[c, a]`!
  obtain ⟨p, hpP0, hpx⟩ : ∃ p ∈ P0, x ∈ pathEnds p := by
    have hmem : x ∈ P0.flatMap pathEnds := List.count_pos_iff.mp hx_end
    exact List.mem_flatMap.mp hmem
  obtain ⟨L, R, hP0eq⟩ := List.append_of_mem hpP0
  have hp_val := hP0.1 p hpP0
  have hp_ne : p ≠ [] := by intro h0; have := hp_val.1; rw [h0] at this; simp at this
  let p_ord : List V := if p.getLast hp_ne = x then p else p.reverse
  have hp_ord_ne : p_ord ≠ [] := by dsimp only [p_ord]; split_ifs; exact hp_ne; simpa using hp_ne
  have hp_ord_nd : p_ord.Nodup := by dsimp only [p_ord]; split_ifs; exact hp_val.2.1; exact List.nodup_reverse.mpr hp_val.2.1
  have hp_ord_last : p_ord.getLast hp_ord_ne = x := by
    dsimp only [p_ord]
    split_ifs with h1
    · exact h1
    · rw [List.getLast_reverse]
      rcases List.exists_cons_of_ne_nil hp_ne with ⟨u, t, hp⟩
      cases t with
      | nil => have := hp_val.1; rw [hp] at this; simp at this
      | cons v s =>
        have hpx' : x ∈ pathEnds (u :: v :: s) := hp ▸ hpx
        have hhd_eq : p.head hp_ne = u := by simp [hp]
        have hlst_eq : p.getLast hp_ne = (u :: v :: s).getLast (by simp) := by congr 1
        simp only [pathEnds_cons_cons, List.mem_cons, List.mem_nil_iff, or_false] at hpx'
        rcases hpx' with rfl | hlast
        · exact hhd_eq
        · exact (h1 (hlst_eq.trans hlast.symm)).elim
  have hp_ord_steps : (↑(steps p_ord) : Multiset (Sym2 V)) = ↑(steps p) := by
    dsimp only [p_ord]; split_ifs; rfl; exact steps_reverse_multiset p
  have hp_ord_offW : ∀ v ∈ p_ord, v ∉ W := fun v hv hvW => by
    have hv_p : v ∈ p := by dsimp only [p_ord] at hv; split_ifs at hv; exact hv; exact List.mem_reverse.mp hv
    have hex_e : ∃ e ∈ steps p, v ∈ e := by
      have haux : ∀ (l : List V), 2 ≤ l.length → v ∈ l → ∃ e ∈ steps l, v ∈ e := fun l => by
        induction l with
        | nil => intro h; simp at h
        | cons u s ihs => intro hl hv'; cases s with
          | nil => simp at hl
          | cons w s' =>
            rcases List.mem_cons.mp hv' with rfl | hrest
            · exact ⟨s(v, w), by simp [steps], by simp⟩
            · cases s' with
              | nil => exact ⟨s(u, w), by simp [steps], by simp [List.mem_singleton.mp hrest]⟩
              | cons _ _ => obtain ⟨e, he, hve⟩ := ihs (by simp) hrest; exact ⟨e, List.mem_cons_of_mem _ he, hve⟩
      exact haux p hp_val.1 hv_p
    obtain ⟨e, he, hve⟩ := hex_e
    have heH : e ∈ H.edgeSet := hp_val.2.2 e he
    rcases sym2_exists_eq e with ⟨u, w, rfl⟩
    simp only [H, restrictGraph, mem_edgeSet, mem_compl] at heH
    rcases Sym2.mem_iff.mp hve with rfl | rfl; exact heH.2.1 hvW; exact heH.2.2 hvW
  let p_ext : List V := p_ord ++ [a, b, c]
  have hp_ext_nd : p_ext.Nodup :=
    List.nodup_append.mpr ⟨hp_ord_nd, by simp [List.nodup_cons, hab, hac, hbc],
      fun u hu w hw huw => hp_ord_offW u hu (by rw [huw]; simpa [W] using hw)⟩
  have hp_ext_steps : steps p_ext = steps p_ord ++ [s(x, a), s(a, b), s(b, c)] := by
    have h1 := p9_steps_append_of_end hp_ord_ne (List.cons_ne_nil x [a, b, c]) hp_ord_last rfl
    simpa [p_ext, steps] using h1
  let P' : List (List V) := p_ext :: [c, a] :: (L ++ R)
  have hpart : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ H.edgeSet ∨ e = s(x, a) ∨ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a) := by
    intro e; rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    simp only [H, restrictGraph, mem_edgeSet, mem_compl]
    constructor
    · intro hG
      by_cases hu : u ∈ W <;> by_cases hv : v ∈ W
      · simp only [W, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (hG.ne rfl).elim
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Sym2.eq_swap))))
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact (hG.ne rfl).elim
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        · exact (hG.ne rfl).elim
      · obtain ⟨rfl, rfl⟩ := hcut u hu v hv hG
        exact Or.inr (Or.inl Sym2.eq_swap)
      · obtain ⟨rfl, rfl⟩ := hcut v hv u hu hG.symm
        exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨hG, hu, hv⟩
    · rintro (⟨hG, _, _⟩ | h1 | h2 | h3 | h4)
      · exact hG
      · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGax.symm; exact hGax
      · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGab; exact hGab.symm
      · rw [Sym2.eq_iff] at h3; rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGbc; exact hGbc.symm
      · rw [Sym2.eq_iff] at h4; rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGac.symm; exact hGac
  have h4_fresh : ∀ e ∈ ([s(x, a), s(a, b), s(b, c), s(c, a)] : List (Sym2 V)), e ∉ H.edgeSet := by
    intro e he hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_compl.mp hH.2.2 (by simp [W])
    · exact mem_compl.mp hH.2.1 (by simp [W])
    · exact mem_compl.mp hH.2.1 (by simp [W])
    · exact mem_compl.mp hH.2.1 (by simp [W])
  have hP0_perm : P0.Perm (p :: (L ++ R)) := hP0eq ▸ List.perm_middle
  have hsteps_P' : (↑(P'.flatMap steps) : Multiset (Sym2 V)) =
      ↑(P0.flatMap steps) + ↑([s(x, a), s(a, b), s(b, c), s(c, a)] : List (Sym2 V)) := by
    have hP0_f : (↑(P0.flatMap steps) : Multiset (Sym2 V)) = ↑(steps p) + ↑((L ++ R).flatMap steps) := by
      simpa [List.flatMap_cons, ← Multiset.coe_add] using
        Multiset.coe_eq_coe.mpr (p9_list_perm_flatMap hP0_perm steps)
    simp only [P', List.flatMap_cons, ← Multiset.coe_add, hp_ext_steps, hp_ord_steps, hP0_f,
      steps_cons_cons, steps_singleton, ← Multiset.cons_coe, Multiset.coe_nil]
    simp only [← Multiset.singleton_add, Multiset.add_zero]; ac_rfl
  refine ⟨P', ⟨fun q hq => ?_, ?_, fun e => ?_⟩, ?_⟩
  · simp only [P', List.mem_cons] at hq
    rcases hq with rfl | rfl | hLR
    · refine ⟨by simp [p_ext], hp_ext_nd, fun e he => ?_⟩
      rw [hp_ext_steps, List.mem_append] at he
      rcases he with h1 | h2
      · have h1' : e ∈ steps p := Multiset.mem_coe.mp (hp_ord_steps ▸ Multiset.mem_coe.mpr h1)
        exact (hpart e).mpr (Or.inl (hp_val.2.2 e h1'))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · exact hGax.symm
        · exact hGab
        · exact hGbc
    · refine ⟨by simp, by simp [hac.symm], fun e he => ?_⟩
      simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact hGac.symm
    · have hqP0 : q ∈ P0 := hP0_perm.mem_iff.mpr (List.mem_cons_of_mem p hLR)
      obtain ⟨h2, hnd, hadj⟩ := hP0.1 q hqP0
      exact ⟨h2, hnd, fun e he => (hpart e).mpr (Or.inl (hadj e he))⟩
  · rw [← Multiset.coe_nodup, hsteps_P', Multiset.nodup_add]
    refine ⟨Multiset.coe_nodup.mpr hP0.2.1, Multiset.coe_nodup.mpr (by
      simp [hab, hac, hbc, hab.symm, hbx.symm, hcx.symm]),
      Multiset.disjoint_left.mpr fun {e} hmem he => h4_fresh e (Multiset.mem_coe.mp he) ((hP0.2.2 e).mp (Multiset.mem_coe.mp hmem))⟩
  · rw [← Multiset.mem_coe, hsteps_P', Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe, hP0.2.2 e, hpart e]
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rfl
  · simp only [P', List.length_cons, List.length_append]
    have := hP0_perm.length_eq; simp only [List.length_cons, List.length_append] at this; omega

/-- Helper for Universal Separation: restore a star of size `5` or `6` at `x` on the path part `R1`,
    creating at most `2` cycles through `x` and preserving `ends` of every vertex outside `insert x X`. -/
private lemma star_5or6_on_pathPart {G1 : SimpleGraph V} {R1 C1 : List (List V)} (hm1 : Mixed G1 R1 C1)
    {x : V} {X : Finset V} (hfresh : FreshStar G1 x X) (hX_le6 : X.card ≤ 6)
    (hends : ∀ v ∈ nbr G1 x ∪ X, 0 < ends R1 v)
    (h6_extra : X.card = 6 → 0 < ends R1 x ∧ ∃ w0 ∈ X, ∀ v ∈ nbr G1 w0, 0 < ends R1 v) :
    ∃ R2 C2 : List (List V),
      Mixed (addStar G1 x X) R2 (C2 ++ C1) ∧
      Common x C2 ∧
      R2.length + C2.length = R1.length ∧
      C2.length ≤ 2 ∧
      ∀ v : V, v ≠ x → v ∉ X → ends R2 v = ends R1 v := by
  by_cases h5 : X.card ≤ 5
  · obtain ⟨R2, C2, hm2, hcom, hlen, hC2, hse⟩ := star_on_pathPart hm1 hfresh hends
    refine ⟨R2, C2, hm2, hcom, hlen, by omega, fun v hvx hvX => ?_⟩
    have hEq := hse v; simp [hvx, hvX] at hEq; exact hEq
  · have hX6 : X.card = 6 := by omega
    obtain ⟨hx_pos, w0, hw0X, hw0_nbrs⟩ := h6_extra hX6
    have hw0x : w0 ≠ x := fun h => hfresh.1 (h ▸ hw0X)
    -- Extract the path-part subgraph `Gp` covered by `R1`, add `s(x, w0)` toward `w0`, then run `star_on_pathPart` on `X.erase w0` (card 5)!
    let Gp : SimpleGraph V :=
      { Adj := fun a b => s(a, b) ∈ R1.flatMap steps
        symm := ⟨fun _ _ h => by rw [Sym2.eq_swap]; exact h⟩
        loopless := ⟨fun a h => by
          obtain ⟨p, hpR, he⟩ := List.mem_flatMap.mp h
          exact SimpleGraph.not_isDiag_of_mem_edgeSet G1 ((hm1.1 p hpR).2.2 s(a, a) he) rfl⟩ }
    have hR1_pd : PathDecomposition Gp R1 := by
      refine ⟨fun p hp => ⟨(hm1.1 p hp).1, (hm1.1 p hp).2.1, fun e he => ?_⟩,
        (List.nodup_append.mp hm1.2.2.1).1, fun e => by rcases sym2_exists_eq e with ⟨a, b, rfl⟩; rfl⟩
      rcases sym2_exists_eq e with ⟨a, b, rfl⟩
      exact List.mem_flatMap.mpr ⟨p, hp, he⟩
    have hGp_le : Gp ≤ G1 := fun a b h => (hm1.2.2.2 s(a, b)).mp (List.mem_append_left _ h)
    have hno_Gp : ¬ Gp.Adj w0 x := fun h => hfresh.2 w0 hw0X (hGp_le h).symm
    have hw0_nbrs_Gp : ∀ v ∈ nbr Gp w0, 0 < ends R1 v := fun v hv =>
      hw0_nbrs v ((mem_nbr G1).mpr (hGp_le ((mem_nbr Gp).mp hv)))
    obtain ⟨R1', hR1'_pd, hR1'_len, hR1'_ends⟩ := add_edge_towards_zero_miss hR1_pd hw0x hno_Gp hx_pos hw0_nbrs_Gp
    have hm1' : Mixed (addEdges G1 {s(x, w0)}) R1' C1 := by
      refine ⟨fun p hp => ?_, fun c hc => ⟨(hm1.2.1 c hc).1, (hm1.2.1 c hc).2.1, fun e he => by
          rcases sym2_exists_eq e with ⟨a, b, rfl⟩
          exact Or.inl ((hm1.2.1 c hc).2.2 s(a, b) he)⟩, ?_, fun e => ?_⟩
      · obtain ⟨h2, hnd, hadj⟩ := hR1'_pd.1 p hp
        refine ⟨h2, hnd, fun e he => ?_⟩
        rcases sym2_exists_eq e with ⟨a, b, rfl⟩
        rcases hadj s(a, b) he with hGp_e | ⟨hne, hEq⟩
        · exact Or.inl (hGp_le hGp_e)
        · exact Or.inr ⟨hne, by rw [Set.mem_singleton_iff] at hEq ⊢; rw [hEq, Sym2.eq_swap]⟩
      · rw [List.nodup_append]
        refine ⟨hR1'_pd.2.1, (List.nodup_append.mp hm1.2.2.1).2.1, fun e1 h1 e2 h2 hEq => ?_⟩
        subst hEq
        rcases sym2_exists_eq e1 with ⟨a, b, rfl⟩
        rcases (hR1'_pd.2.2 s(a, b)).mp h1 with hGp_e | ⟨_, hEq⟩
        · exact (List.nodup_append.mp hm1.2.2.1).2.2 s(a, b) hGp_e s(a, b) h2 rfl
        · rw [Set.mem_singleton_iff] at hEq; rw [hEq] at h2
          exact hfresh.2 w0 hw0X ((hm1.2.2.2 s(w0, x)).mp (List.mem_append_right _ h2)).symm
      · rcases sym2_exists_eq e with ⟨a, b, rfl⟩
        rw [List.mem_append, hR1'_pd.2.2 s(a, b)]
        simp only [addEdges, mem_edgeSet, Set.mem_singleton_iff]
        constructor
        · rintro ((hGp_e | ⟨hne, hEq⟩) | hC)
          · exact Or.inl ((hm1.2.2.2 s(a, b)).mp (List.mem_append_left _ hGp_e))
          · exact Or.inr ⟨hne, by rw [hEq, Sym2.eq_swap]⟩
          · exact Or.inl ((hm1.2.2.2 s(a, b)).mp (List.mem_append_right _ hC))
        · rintro (hG1 | ⟨hne, hEq⟩)
          · rcases List.mem_append.mp ((hm1.2.2.2 s(a, b)).mpr hG1) with hR | hC
            · exact Or.inl (Or.inl hR)
            · exact Or.inr hC
          · exact Or.inl (Or.inr ⟨hne, by rw [hEq, Sym2.eq_swap]⟩)
    let X' := X.erase w0
    have hfresh' : FreshStar (addEdges G1 {s(x, w0)}) x X' := by
      refine ⟨fun h => hfresh.1 (mem_of_mem_erase h), fun w hw hAdj => ?_⟩
      rcases hAdj with hG1 | ⟨_, hEq⟩
      · exact hfresh.2 w (mem_of_mem_erase hw) hG1
      · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact (mem_erase.mp hw).1 rfl; exact hw0x h1.symm
    have hends' : ∀ v ∈ nbr (addEdges G1 {s(x, w0)}) x ∪ X', 0 < ends R1' v := fun v hv => by
      have hvx : v ≠ x := by
        rcases mem_union.mp hv with h1 | h2
        · exact ((mem_nbr _).mp h1).ne.symm
        · exact fun h => hfresh.1 (h ▸ mem_of_mem_erase h2)
      have hEq := hR1'_ends v
      by_cases hvw0 : v = w0
      · subst hvw0; simp only [hw0x, ite_true, ite_false] at hEq; omega
      · simp only [hvw0, hvx, ite_false, add_zero] at hEq
        rw [hEq]
        apply hends v
        rcases mem_union.mp hv with h1 | h2
        · apply mem_union_left
          rcases (mem_nbr _).mp h1 with hG1 | ⟨_, hEq2⟩
          · exact (mem_nbr G1).mpr hG1
          · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq2
            rcases hEq2 with ⟨_, h2⟩ | ⟨h1, _⟩; exact (hvw0 h2).elim; exact (hw0x h1.symm).elim
        · exact mem_union_right _ (mem_of_mem_erase h2)
    obtain ⟨R2, C2, hm2, hcom, hlen2, hC2, hse2⟩ := star_on_pathPart hm1' hfresh' hends'
    have hG_eq : addStar (addEdges G1 {s(x, w0)}) x X' = addStar G1 x X := by
      ext a b; simp only [addStar, addEdges, Set.mem_singleton_iff, Set.mem_ofPred_eq, X', mem_erase]
      constructor
      · rintro ((h | ⟨hne, hEq⟩) | ⟨hne, w, ⟨_, hwX⟩, hEq⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hne, w0, hw0X, hEq⟩
        · exact Or.inr ⟨hne, w, hwX, hEq⟩
      · rintro (h | ⟨hne, w, hwX, hEq⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hww0 : w = w0
          · subst hww0; exact Or.inl (Or.inr ⟨hne, hEq⟩)
          · exact Or.inr ⟨hne, w, ⟨hww0, hwX⟩, hEq⟩
    have hX'_card : X'.card = 5 := by rw [card_erase_of_mem hw0X, hX6]
    refine ⟨R2, C2, hG_eq ▸ hm2, hcom, by omega, by omega, fun v hvx hvX => ?_⟩
    have hvw0 : v ≠ w0 := fun h => hvX (h ▸ hw0X)
    have hvX' : v ∉ X' := fun h => hvX (mem_of_mem_erase h)
    have h1 := hse2 v; simp [hvx, hvX'] at h1
    have h2 := hR1'_ends v; simp [hvw0, hvx] at h2
    omega

set_option maxHeartbeats 600000 in
/-- **Universal Separation Lift (`restore_shared_odd_nbr_67`, `MANUSCRIPT.md` Part II):**
    Works for ALL THREE pairs `(|X|, |Z|) ∈ {(5, 5), (5, 6), (6, 6)}`!
    Restores `xuz + xX + zZ` from `H = G - {xu, uz} - xX - zZ` at cost `<= 1` via `star_5or6_on_pathPart`
    and `two_centre_cycles`. -/
theorem restore_shared_odd_nbr_67 {G : SimpleGraph V} {x z u : V} {X Z : Finset V}
    (hX_le6 : X.card ≤ 6) (hZ_le6 : Z.card ≤ 6) (hdisj : Disjoint X Z)
    (hxz : x ≠ z) (hno_xz : ¬ G.Adj x z) (hxu : G.Adj x u) (hzu : G.Adj z u)
    (hxX : x ∉ X) (hzZ : z ∉ Z) (hxZ : x ∉ Z) (hzX : z ∉ X)
    (huX : u ∉ X) (huZ : u ∉ Z)
    (hXsub : X ⊆ nbr G x) (hZsub : Z ⊆ nbr G z)
    (hno_xZ : ∀ w ∈ Z, ¬ G.Adj x w) (hno_zX : ∀ w ∈ X, ¬ G.Adj z w)
    (hodd : let H := deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}
      (∀ v ∈ X ∪ Z ∪ nbr H x ∪ nbr H z, (nbr H v).card % 2 = 1))
    (h6X : X.card = 6 → (nbr (deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}) x).card % 2 = 1 ∧
      ∃ w0 ∈ X, ∀ v ∈ nbr (deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}) w0,
        (nbr (deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}) v).card % 2 = 1)
    (h6Z : Z.card = 6 → (nbr (deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}) z).card % 2 = 1 ∧
      ∃ w1 ∈ Z, ∀ v ∈ nbr (deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}) w1,
        v ≠ x ∧ v ∉ X ∧
        (nbr (deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}) v).card % 2 = 1) :
    Lift (deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}) G 1 := by
  let H := deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}
  intro P0 hP0
  have hH_le : H ≤ G := fun _ _ h => h.1.1.1
  have hm0 : Mixed H P0 [] :=
    ⟨hP0.1, fun _ h => by simp at h, by simpa using hP0.2.1, fun e => by simpa using hP0.2.2 e⟩
  have hfreshX : FreshStar H x X := ⟨hxX, fun w hw hH => hH.1.1.2 ⟨w, hw, rfl⟩⟩
  have hendsX : ∀ v ∈ nbr H x ∪ X, 0 < ends P0 v := fun v hv => by
    apply deg_odd_imp_ends_pos hP0; apply hodd v
    rcases mem_union.mp hv with hv1 | hv2
    · exact mem_union_left _ (mem_union_right _ hv1)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hv2))
  obtain ⟨R1, Cx, hm1, hcomX, hlen1, hCx_le2, hpres1⟩ := star_5or6_on_pathPart hm0 hfreshX hX_le6 hendsX
    (fun h6 => by
      obtain ⟨hx_odd, w0, hw0X, hw0_odd⟩ := h6X h6
      exact ⟨deg_odd_imp_ends_pos hP0 hx_odd, w0, hw0X, fun v hv => deg_odd_imp_ends_pos hP0 (hw0_odd v hv)⟩)
  simp only [List.append_nil] at hm1
  have hG1_eq : addStar H x X = deleteEdges (deleteStar G z Z) {s(x, u), s(z, u)} := by
    ext a b
    simp only [addStar, addEdges, H, deleteEdges, deleteStar, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨⟨⟨hG, _⟩, hnotZ⟩, hnotu⟩ | ⟨_, w, hwX, hEq⟩)
      · exact ⟨⟨hG, hnotZ⟩, hnotu⟩
      · have hG : G.Adj a b := by
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (mem_nbr G).mp (hXsub hwX)
          · exact ((mem_nbr G).mp (hXsub hwX)).symm
        refine ⟨⟨hG, ?_⟩, ?_⟩
        · rintro ⟨w', hw'Z, hEq'⟩
          have := hEq.symm.trans hEq'; rw [Sym2.eq_iff] at this
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxz rfl; exact hxZ hw'Z
        · rintro (hEq' | hEq')
          · have := hEq.symm.trans hEq'; rw [Sym2.eq_iff] at this
            rcases this with ⟨_, rfl⟩ | ⟨rfl, rfl⟩; exact huX hwX; exact hxu.ne rfl
          · have := hEq.symm.trans hEq'; rw [Sym2.eq_iff] at this
            rcases this with ⟨rfl, _⟩ | ⟨rfl, rfl⟩; exact hxz rfl; exact hzX hwX
    · rintro ⟨⟨hG, hnotZ⟩, hnotu⟩
      by_cases hX : ∃ w ∈ X, s(a, b) = s(x, w)
      · obtain ⟨w, hwX, hEq⟩ := hX; exact Or.inr ⟨hG.ne, w, hwX, hEq⟩
      · exact Or.inl ⟨⟨⟨hG, hX⟩, hnotZ⟩, hnotu⟩
  have hfreshZ : FreshStar (addStar H x X) z Z := ⟨hzZ, fun w hw h1 => by rw [hG1_eq] at h1; exact h1.1.2 ⟨w, hw, rfl⟩⟩
  have hnbr_G1_z : nbr (addStar H x X) z = nbr H z := by
    ext w; simp only [mem_nbr, addStar, addEdges]
    constructor
    · rintro (hH | ⟨_, v, hvX, hEq⟩); exact hH
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hxz h1.symm).elim; exact (hzX (h1 ▸ hvX)).elim
    · exact Or.inl
  have hendsZ : ∀ v ∈ nbr (addStar H x X) z ∪ Z, 0 < ends R1 v := fun v hv => by
    rw [hnbr_G1_z] at hv
    have hv_notX : v ∉ X := by
      rcases mem_union.mp hv with h1 | h2
      · intro hvX; exact hno_zX v hvX (hH_le ((mem_nbr H).mp h1))
      · exact Finset.disjoint_right.mp hdisj h2
    have hv_nex : v ≠ x := by
      rcases mem_union.mp hv with h1 | h2
      · intro h; subst h; exact hno_xz (hH_le ((mem_nbr H).mp h1)).symm
      · exact fun h => hxZ (h ▸ h2)
    rw [hpres1 v hv_nex hv_notX]
    apply deg_odd_imp_ends_pos hP0; apply hodd v
    rcases mem_union.mp hv with h1 | h2
    · exact mem_union_right _ h1
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h2))
  obtain ⟨R2, Cz, hm2, hcomZ, hlen2, hCz_le2, _⟩ := star_5or6_on_pathPart hm1 hfreshZ hZ_le6 hendsZ
    (fun h6 => by
      obtain ⟨hz_odd, w1, hw1Z, hw1_odd⟩ := h6Z h6
      refine ⟨by rw [hpres1 z hxz.symm hzX]; exact deg_odd_imp_ends_pos hP0 hz_odd, w1, hw1Z, fun v hv => ?_⟩
      have hv_H : v ∈ nbr H w1 := by
        rcases (mem_nbr _).mp hv with hH | ⟨_, w, hwX, hEq⟩
        · exact (mem_nbr H).mpr hH
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hxZ (h1 ▸ hw1Z)).elim
          · exact (Finset.disjoint_right.mp hdisj hw1Z (h1 ▸ hwX)).elim
      obtain ⟨hvx, hvX, hv_odd⟩ := hw1_odd v hv_H
      rw [hpres1 v hvx hvX]; exact deg_odd_imp_ends_pos hP0 hv_odd)
  have hG2_eq : addStar (addStar H x X) z Z = deleteEdges G {s(x, u), s(z, u)} := by
    rw [hG1_eq]; ext a b
    simp only [addStar, addEdges, deleteEdges, deleteStar, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨⟨hG, _⟩, hnotu⟩ | ⟨_, w, hwZ, hEq⟩)
      · exact ⟨hG, hnotu⟩
      · have hG : G.Adj a b := by
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (mem_nbr G).mp (hZsub hwZ)
          · exact ((mem_nbr G).mp (hZsub hwZ)).symm
        refine ⟨hG, ?_⟩
        rintro (hEq' | hEq')
        · have := hEq.symm.trans hEq'; rw [Sym2.eq_iff] at this
          rcases this with ⟨rfl, _⟩ | ⟨rfl, rfl⟩; exact hxz rfl; exact hxZ hwZ
        · have := hEq.symm.trans hEq'; rw [Sym2.eq_iff] at this
          rcases this with ⟨_, rfl⟩ | ⟨rfl, rfl⟩; exact huZ hwZ; exact hzu.ne rfl
    · rintro ⟨hG, hnotu⟩
      by_cases hZ : ∃ w ∈ Z, s(a, b) = s(z, w)
      · obtain ⟨w, hwZ, hEq⟩ := hZ; exact Or.inr ⟨hG.ne, w, hwZ, hEq⟩
      · exact Or.inl ⟨⟨hG, hZ⟩, hnotu⟩
  rw [hG2_eq] at hm2
  -- Finish via `two_centre_cycles` on `[x, u, z]` + `Cx ++ Cz` (`Cx.length <= 2`, `Cz.length <= 2`)!
  have hm2_swap : Mixed (deleteEdges G {s(x, u), s(z, u)}) R2 (Cx ++ Cz) := by
    refine ⟨hm2.1, fun c hc => hm2.2.1 c (by simpa [List.mem_append, or_comm] using hc), ?_, fun e => ?_⟩
    · have hperm : (R2.flatMap steps ++ (Cx ++ Cz).flatMap cycleSteps).Perm
          (R2.flatMap steps ++ (Cz ++ Cx).flatMap cycleSteps) := by
        simp only [List.flatMap_append]
        exact List.Perm.append_left _ List.perm_append_comm
      exact hperm.nodup_iff.mpr hm2.2.2.1
    · rw [← hm2.2.2.2 e]; simp only [List.mem_append, List.flatMap_append]; rw [or_comm (a := e ∈ Cx.flatMap cycleSteps)]
  have hp3_nd : ([x, u, z] : List V).Nodup := by simp [List.nodup_cons, hxu.ne, hxz, hzu.ne.symm]
  have hp3_fresh : ∀ e ∈ steps [x, u, z], e ∉ (deleteEdges G {s(x, u), s(z, u)}).edgeSet := fun e he hmem => by
    simp only [steps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hmem.2 (Set.mem_insert _ _)
    · exact hmem.2 (Set.mem_insert_of_mem _ (by rw [Sym2.eq_swap]; exact Set.mem_singleton _))
  have hpatch : Patch [x, u, z] (Cx ++ Cz) := by
    refine ⟨by simp, hp3_nd, cyclePatch_of_mixed hm2_swap, ?_⟩
    rw [bag, Multiset.nodup_add]
    refine ⟨Multiset.coe_nodup.mpr (steps_nodup_of_nodup hp3_nd),
      (cyclePatch_of_mixed hm2_swap).2, Multiset.disjoint_left.mpr fun {e} he1 he2 => ?_⟩
    exact hp3_fresh e (Multiset.mem_coe.mp he1) ((hm2_swap.2.2.2 e).mp (List.mem_append_right _ (Multiset.mem_coe.mp he2)))
  have hno_xz_C : ∀ S ∈ Cx ++ Cz, s(x, z) ∉ cycleSteps S := fun S hS hmem =>
    hno_xz ((hm2_swap.2.1 S hS).2.2 s(x, z) hmem).1
  obtain ⟨Q, hQlen, hQval, hQbag⟩ := two_centre_cycles hpatch hCx_le2 hCz_le2 hcomX hcomZ hno_xz_C
  refine ⟨R2 ++ Q, ⟨fun p hp => ?_, ?_, fun e => ?_⟩, ?_⟩
  · rcases List.mem_append.mp hp with hpR | hpQ
    · exact ⟨(hm2_swap.1 p hpR).1, (hm2_swap.1 p hpR).2.1, fun e he => by
        rcases sym2_exists_eq e with ⟨a, b, rfl⟩
        exact ((hm2_swap.1 p hpR).2.2 s(a, b) he).1⟩
    · obtain ⟨h2, hnd⟩ := hQval p hpQ
      refine ⟨h2, hnd, fun e he => ?_⟩
      have hm_b : e ∈ bag [x, u, z] (Cx ++ Cz) := by rw [← hQbag, Multiset.mem_coe, List.mem_flatMap]; exact ⟨p, hpQ, he⟩
      rcases Multiset.mem_add.mp hm_b with heP | heC
      · have heP' := Multiset.mem_coe.mp heP
        simp only [steps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at heP'
        rcases heP' with rfl | rfl; exact hxu; exact hzu.symm
      · rcases sym2_exists_eq e with ⟨a, b, rfl⟩
        exact ((hm2_swap.2.2.2 s(a, b)).mp (List.mem_append_right _ (Multiset.mem_coe.mp heC))).1
  · rw [List.flatMap_append, ← Multiset.coe_nodup, ← Multiset.coe_add, hQbag, bag]
    have hnd_hm : (↑(R2.flatMap steps) + cyclesBag (Cx ++ Cz) : Multiset (Sym2 V)).Nodup := by
      simpa [cyclesBag, ← Multiset.coe_add] using Multiset.coe_nodup.mpr hm2_swap.2.2.1
    have hdisj_e : Disjoint (↑(R2.flatMap steps) + cyclesBag (Cx ++ Cz)) (↑(steps [x, u, z])) :=
      Multiset.disjoint_right.mpr fun {e} he hmem => hp3_fresh e (Multiset.mem_coe.mp he) ((hm2_swap.2.2.2 e).mp (by
        rcases Multiset.mem_add.mp hmem with h1 | h2
        · exact List.mem_append_left _ (Multiset.mem_coe.mp h1)
        · exact List.mem_append_right _ (Multiset.mem_coe.mp h2)))
    have hre : (↑(R2.flatMap steps) : Multiset (Sym2 V)) + (↑(steps [x, u, z]) + cyclesBag (Cx ++ Cz)) =
        (↑(R2.flatMap steps) + cyclesBag (Cx ++ Cz)) + ↑(steps [x, u, z]) := by ac_rfl
    rw [hre, Multiset.nodup_add]; exact ⟨hnd_hm, (Multiset.nodup_add.mp hpatch.2.2.2).1, hdisj_e⟩
  · rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    rw [List.flatMap_append, List.mem_append]
    have hQmem : s(a, b) ∈ Q.flatMap steps ↔ s(a, b) ∈ steps [x, u, z] ∨ s(a, b) ∈ (Cx ++ Cz).flatMap cycleSteps := by
      rw [← Multiset.mem_coe, hQbag, bag, cyclesBag, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe]
    rw [hQmem]
    constructor
    · rintro (hR | hP | hCy)
      · exact ((hm2_swap.2.2.2 s(a, b)).mp (List.mem_append_left _ hR)).1
      · simp only [steps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with h | h <;> rw [h]; exact hxu; exact hzu.symm
      · exact ((hm2_swap.2.2.2 s(a, b)).mp (List.mem_append_right _ hCy)).1
    · intro hG
      by_cases h1 : s(a, b) = s(x, u)
      · exact Or.inr (Or.inl (by simp [h1, steps]))
      · by_cases h2 : s(a, b) = s(z, u)
        · exact Or.inr (Or.inl (by simp [h2, steps, Sym2.eq_swap]))
        · rcases List.mem_append.mp ((hm2_swap.2.2.2 s(a, b)).mpr ⟨hG, by simp [h1, h2]⟩) with hR | hC
          · exact Or.inl hR
          · exact Or.inr (Or.inr hC)
  · rw [List.length_append]; omega

end SETAttachmentsAndSep67

/-! ## Section 2: Separated Packing Potential (`scoreLambda5_8`), Transfers, and Base Cases -/

section SepPackingPotentialAndTransfer

universe u
variable {V : Type u}

/-- A nonempty active connected component `S` of `G` inducing a SET graph (`IsSET`). -/
def IsSETComp5_8 [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧
  (∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S) ∧
  (∀ u ∈ S, u ∈ active G) ∧
  IsSET (restrictGraph G S)

/-- Total number `s(G)` of SET components of `G` (every SET order `2m + 1 >= 3` weighted `1`). -/
def SETCompCount [Fintype V] (G : SimpleGraph V) : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter (IsSETComp5_8 G)).card

/-- Closed neighbourhood `N_G[S] = S ∪ ⋃_{v ∈ S} N_G(v)` of a vertex set `S` in `G`. -/
def closedNbr [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset V :=
  S ∪ S.biUnion (nbr G)

lemma mem_closedNbr [Fintype V] {G : SimpleGraph V} {S : Finset V} {x : V} :
    x ∈ closedNbr G S ↔ x ∈ S ∨ ∃ v ∈ S, G.Adj v x := by
  simp [closedNbr, mem_nbr]

/-- A clique `S` of order `m` inside `J(G)`. -/
def IsEvenClique5_8 [Fintype V] (G : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  S.card = m ∧ (∀ v ∈ S, v ∈ evenActive G) ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b)

/-- Separated packing weight: `2` for `K_6` with whole deg `>= 10`, `1` for `K_7` with whole deg `>= 10`, `0` else. -/
def sepCliqueWeight [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  if IsEvenClique5_8 G S 6 ∧ ∀ v ∈ S, 10 ≤ (nbr G v).card then 2
  else if IsEvenClique5_8 G S 7 ∧ ∀ v ∈ S, 10 ≤ (nbr G v).card then 1
  else 0

/-- A family `A` of subsets is a closed-neighbourhood-disjoint packing in `G`. -/
def IsSepCliquePacking [Fintype V] (G : SimpleGraph V) (A : Finset (Finset V)) : Prop :=
  ∀ S1 ∈ A, ∀ S2 ∈ A, S1 ≠ S2 → Disjoint (closedNbr G S1) (closedNbr G S2)

/-- Total separated packing weight `W(A)` in `G`. -/
def sepPackingWeight [Fintype V] (G : SimpleGraph V) (A : Finset (Finset V)) : ℕ :=
  ∑ S ∈ A, sepCliqueWeight G S

/-- Maximum separated packing weight `W(G)` over all closed-neighbourhood-disjoint packings in `G`. -/
def maxSepPackingWeight [Fintype V] (G : SimpleGraph V) : ℕ :=
  ((Finset.univ : Finset (Finset (Finset V))).filter (IsSepCliquePacking G)).sup (sepPackingWeight G)

/-- Nonnegative Stage 1 potential `Lambda_5_8(G) = 5 n(G) + s(G) + W(G) - o(G)`. -/
def scoreLambda5_8 [Fintype V] (G : SimpleGraph V) : ℕ :=
  5 * NonIsolatedCount G + SETCompCount G + maxSepPackingWeight G - OddVertexCount G

lemma scoreLambda5_8_add [Fintype V] (G : SimpleGraph V) :
    scoreLambda5_8 G + OddVertexCount G =
      5 * NonIsolatedCount G + SETCompCount G + maxSepPackingWeight G := by
  have := oddVertexCount_le_nonIsolatedCount G
  unfold scoreLambda5_8; omega

/-- Per-vertex weight `5` (positive even), `4` (odd), `0` (isolated) for `5 n - o`. -/
def vWeight5_8 (d : ℕ) : ℤ :=
  if d = 0 then 0 else if d % 2 = 0 then 5 else 4

lemma vWeight5_8_zero : vWeight5_8 0 = 0 := by simp [vWeight5_8]
lemma vWeight5_8_one : vWeight5_8 1 = 4 := by simp [vWeight5_8]
lemma vWeight5_8_even_pos {d : ℕ} (hpos : 0 < d) (hev : d % 2 = 0) : vWeight5_8 d = 5 := by
  unfold vWeight5_8; rw [if_neg (by omega), if_pos hev]
lemma vWeight5_8_odd {d : ℕ} (hodd : d % 2 = 1) : vWeight5_8 d = 4 := by
  unfold vWeight5_8; rw [if_neg (by omega), if_neg (by omega)]
lemma vWeight5_8_le_5 (d : ℕ) : vWeight5_8 d ≤ 5 := by
  unfold vWeight5_8; split_ifs <;> norm_num
lemma vWeight5_8_even_sub_one {d : ℕ} (hpos : 0 < d) (hev : d % 2 = 0) :
    vWeight5_8 (d - 1) + 1 = vWeight5_8 d := by
  rw [vWeight5_8_even_pos hpos hev, vWeight5_8_odd (by omega)]; rfl
lemma vWeight5_8_even_add_one {d : ℕ} (hpos : 0 < d) (hev : d % 2 = 0) :
    vWeight5_8 (d + 1) + 1 = vWeight5_8 d := by
  rw [vWeight5_8_even_pos hpos hev, vWeight5_8_odd (by omega)]; rfl
lemma vWeight5_8_odd_sub_one_le {d : ℕ} (hodd : d % 2 = 1) :
    vWeight5_8 (d - 1) ≤ vWeight5_8 d + 1 := by
  rw [vWeight5_8_odd hodd]
  by_cases hd1 : d = 1
  · subst hd1; simp [vWeight5_8]
  · rw [vWeight5_8_even_pos (by omega) (by omega)]; norm_num
lemma vWeight5_8_odd_sub_two_le {d : ℕ} (hodd : d % 2 = 1) :
    vWeight5_8 (d - 2) ≤ vWeight5_8 d := by
  rw [vWeight5_8_odd hodd]
  by_cases h0 : d - 2 = 0
  · rw [h0, vWeight5_8_zero]; norm_num
  · rw [vWeight5_8_odd (by omega)]

lemma scoreLambda5_8_eq_vWeight [Fintype V] (G : SimpleGraph V) :
    (scoreLambda5_8 G : ℤ) =
      (∑ v : V, vWeight5_8 (nbr G v).card) + (SETCompCount G : ℤ) + (maxSepPackingWeight G : ℤ) := by
  have h1 := scoreLambda5_8_add G
  have h2 : (scoreLambda5_8 G : ℤ) =
      5 * (NonIsolatedCount G : ℤ) - (OddVertexCount G : ℤ) +
        (SETCompCount G : ℤ) + (maxSepPackingWeight G : ℤ) := by omega
  rw [h2, nonIsolatedCount_eq_sum G, oddVertexCount_eq_sum G,
    Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold vWeight5_8
  by_cases h0 : (nbr G v).card = 0
  · simp [h0]
  · by_cases hev : (nbr G v).card % 2 = 0
    · have hpos : 0 < (nbr G v).card := Nat.pos_of_ne_zero h0
      simp [h0, hpos, hev]
    · have hpos : 0 < (nbr G v).card := Nat.pos_of_ne_zero h0
      have hodd : (nbr G v).card % 2 = 1 := by omega
      simp [h0, hpos, hodd]

/-- Universe-polymorphic reduction witness for lexicographic `(scoreLambda5_8, edgeCount)` induction. -/
def ReductionLambda5_8 [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (b : ℕ),
    (scoreLambda5_8 H < scoreLambda5_8 G ∨ (scoreLambda5_8 H = scoreLambda5_8 G ∧ edgeCount H < edgeCount G)) ∧
    scoreLambda5_8 H + 8 * b ≤ scoreLambda5_8 G ∧
    (∀ P0 : List (List W), PathDecomposition H P0 →
      ∃ P : List (List V), PathDecomposition G P ∧ P.length ≤ P0.length + b)

lemma walk_stays_in_closed_5_8 {G : SimpleGraph V}
    {S : Finset V} (hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S)
    {u v : V} (w : G.Walk u v) (hu : u ∈ S) : v ∈ S := by
  induction w with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)

lemma sepPackingWeight_le_max [Fintype V] {G : SimpleGraph V}
    {A : Finset (Finset V)} (hA : IsSepCliquePacking G A) :
    sepPackingWeight G A ≤ maxSepPackingWeight G :=
  Finset.le_sup (f := sepPackingWeight G) (mem_filter.mpr ⟨mem_univ A, hA⟩)

lemma exists_optimal_sep_packing [Fintype V] (G : SimpleGraph V) :
    ∃ A : Finset (Finset V), IsSepCliquePacking G A ∧
      (∀ S ∈ A, 0 < sepCliqueWeight G S) ∧ sepPackingWeight G A = maxSepPackingWeight G := by
  have hne : ((Finset.univ : Finset (Finset (Finset V))).filter (IsSepCliquePacking G)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ ∅, fun _ h => by simp at h⟩⟩
  obtain ⟨A0, hA0m, hA0eq⟩ := Finset.exists_mem_eq_sup _ hne (sepPackingWeight G)
  have hA0 := (mem_filter.mp hA0m).2
  let A := A0.filter fun S => 0 < sepCliqueWeight G S
  refine ⟨A, fun S1 h1 S2 h2 hne => hA0 S1 (mem_filter.mp h1).1 S2 (mem_filter.mp h2).1 hne,
    fun S hS => (mem_filter.mp hS).2, ?_⟩
  unfold maxSepPackingWeight at *; rw [hA0eq]; unfold sepPackingWeight; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hp : 0 < sepCliqueWeight G S
  · rw [if_pos hp]
  · rw [if_neg hp]; omega

lemma mem_of_sepCliqueWeight_pos [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hpos : 0 < sepCliqueWeight G S) :
    (IsEvenClique5_8 G S 6 ∨ IsEvenClique5_8 G S 7) ∧
    (∀ v ∈ S, v ∈ evenActive G ∧ 5 ≤ (evenNbr G v).card ∧ 10 ≤ (nbr G v).card) := by
  unfold sepCliqueWeight at hpos
  split_ifs at hpos with h6 h7
  · refine ⟨Or.inl h6.1, fun v hv => ⟨h6.1.2.1 v hv, ?_, h6.2 v hv⟩⟩
    have hsub : S.erase v ⊆ evenNbr G v := fun w hw =>
      mem_evenNbr_iff_bs.mpr ⟨h6.1.2.2 v hv w (mem_of_mem_erase hw) (mem_erase.mp hw).1.symm,
        h6.1.2.1 w (mem_of_mem_erase hw)⟩
    have hc := card_le_card hsub; rw [card_erase_of_mem hv, h6.1.1] at hc; exact hc
  · refine ⟨Or.inr h7.1, fun v hv => ⟨h7.1.2.1 v hv, ?_, h7.2 v hv⟩⟩
    have hsub : S.erase v ⊆ evenNbr G v := fun w hw =>
      mem_evenNbr_iff_bs.mpr ⟨h7.1.2.2 v hv w (mem_of_mem_erase hw) (mem_erase.mp hw).1.symm,
        h7.1.2.1 w (mem_of_mem_erase hw)⟩
    have hc := card_le_card hsub; rw [card_erase_of_mem hv, h7.1.1] at hc; omega
  · simp at hpos

/-- **Transfer 1a (`maxSepPackingWeight_le_of_untouched_clique`):**
    If every vertex `w` lying in a positive-weight packed clique `S` of `H` lies in `ι(V)` and has
    its ENTIRE neighbourhood unchanged (`nbr H (ι v) = (nbr G v).image ι`), then
    `maxSepPackingWeight H ≤ maxSepPackingWeight G`! -/
lemma maxSepPackingWeight_le_of_untouched_clique {W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (ι : V → W) (hι : Function.Injective ι)
    (huntouched : ∀ S : Finset W, 0 < sepCliqueWeight H S → ∀ w ∈ S,
      ∃ v : V, ι v = w ∧ nbr H (ι v) = (nbr G v).image ι) :
    maxSepPackingWeight H ≤ maxSepPackingWeight G := by
  obtain ⟨A, hA_pack, hA_pos, hA_eq⟩ := exists_optimal_sep_packing H
  rw [← hA_eq]
  let pull : Finset W → Finset V := fun S => Finset.univ.filter fun v => ι v ∈ S
  have hpull_img : ∀ S ∈ A, (pull S).image ι = S := fun S hSA => by
    ext w; simp only [mem_image, pull, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hw; obtain ⟨v, rfl, _⟩ := huntouched S (hA_pos S hSA) w hw; exact ⟨v, hw, rfl⟩
  have hpull_nbr : ∀ S ∈ A, ∀ v ∈ pull S, nbr H (ι v) = (nbr G v).image ι := fun S hSA v hv => by
    have hvS : ι v ∈ S := (mem_filter.mp hv).2
    obtain ⟨v', hv'eq, hnbr⟩ := huntouched S (hA_pos S hSA) (ι v) hvS
    rw [← hι hv'eq]; exact hnbr
  have hpull_closed : ∀ S ∈ A, (closedNbr G (pull S)).image ι ⊆ closedNbr H S := fun S hSA w hw => by
    rcases mem_image.mp hw with ⟨u, hu, rfl⟩
    rw [mem_closedNbr] at hu ⊢
    rcases hu with huP | ⟨v, hvP, hGvu⟩
    · exact Or.inl (mem_filter.mp huP).2
    · right; refine ⟨ι v, (mem_filter.mp hvP).2, ?_⟩
      have hmem : ι u ∈ nbr H (ι v) := by
        rw [hpull_nbr S hSA v hvP]; exact mem_image_of_mem ι ((mem_nbr G).mpr hGvu)
      exact (mem_nbr H).mp hmem
  have hpull_inj : Set.InjOn pull A := fun S1 h1 S2 h2 hEq => by
    rw [← hpull_img S1 h1, ← hpull_img S2 h2, hEq]
  have hA'_pack : IsSepCliquePacking G (A.image pull) := by
    intro T1 hT1 T2 hT2 hne
    rcases mem_image.mp hT1 with ⟨S1, hS1, rfl⟩
    rcases mem_image.mp hT2 with ⟨S2, hS2, rfl⟩
    have hS12 : S1 ≠ S2 := fun h => hne (by rw [h])
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    exact Finset.disjoint_left.mp (hA_pack S1 hS1 S2 hS2 hS12)
      (hpull_closed S1 hS1 (mem_image_of_mem ι hu1)) (hpull_closed S2 hS2 (mem_image_of_mem ι hu2))
  have hw_le : ∀ S ∈ A, sepCliqueWeight H S ≤ sepCliqueWeight G (pull S) := fun S hSA => by
    have hdeg_eq : ∀ v ∈ pull S, (nbr G v).card = (nbr H (ι v)).card := fun v hv => by
      rw [← Finset.card_image_of_injective _ hι, ← hpull_nbr S hSA v hv]
    have hcard_eq : (pull S).card = S.card := by
      rw [← Finset.card_image_of_injective (pull S) hι, hpull_img S hSA]
    have hclq : ∀ m, IsEvenClique5_8 H S m → IsEvenClique5_8 G (pull S) m := fun m hC => by
      refine ⟨hcard_eq.trans hC.1, fun v hv => ?_, fun a ha b hb hab => ?_⟩
      · have hE := hC.2.1 (ι v) (mem_filter.mp hv).2
        exact mem_evenActive_iff_bs.mpr (by rw [hdeg_eq v hv]; exact mem_evenActive_iff_bs.mp hE)
      · have hH := hC.2.2 (ι a) (mem_filter.mp ha).2 (ι b) (mem_filter.mp hb).2 (fun h => hab (hι h))
        have hmem : ι b ∈ (nbr G a).image ι := hpull_nbr S hSA a ha ▸ (mem_nbr H).mpr hH
        rcases mem_image.mp hmem with ⟨b', hb', hbeq⟩
        rw [hι hbeq] at hb'; exact (mem_nbr G).mp hb'
    unfold sepCliqueWeight
    by_cases h6 : IsEvenClique5_8 H S 6 ∧ ∀ v ∈ S, 10 ≤ (nbr H v).card
    · have h6G : IsEvenClique5_8 G (pull S) 6 ∧ ∀ v ∈ pull S, 10 ≤ (nbr G v).card :=
        ⟨hclq 6 h6.1, fun v hv => by rw [hdeg_eq v hv]; exact h6.2 (ι v) (mem_filter.mp hv).2⟩
      rw [if_pos h6, if_pos h6G]
    · rw [if_neg h6]
      by_cases h7 : IsEvenClique5_8 H S 7 ∧ ∀ v ∈ S, 10 ≤ (nbr H v).card
      · have h7G : IsEvenClique5_8 G (pull S) 7 ∧ ∀ v ∈ pull S, 10 ≤ (nbr G v).card :=
          ⟨hclq 7 h7.1, fun v hv => by rw [hdeg_eq v hv]; exact h7.2 (ι v) (mem_filter.mp hv).2⟩
        rw [if_pos h7]
        by_cases h6G : IsEvenClique5_8 G (pull S) 6 ∧ ∀ v ∈ pull S, 10 ≤ (nbr G v).card
        · rw [if_pos h6G]; omega
        · rw [if_neg h6G, if_pos h7G]
      · rw [if_neg h7]; exact Nat.zero_le _
  calc sepPackingWeight H A = ∑ S ∈ A, sepCliqueWeight H S := rfl
    _ ≤ ∑ S ∈ A, sepCliqueWeight G (pull S) := Finset.sum_le_sum hw_le
    _ = ∑ T ∈ A.image pull, sepCliqueWeight G T := (Finset.sum_image hpull_inj).symm
    _ ≤ maxSepPackingWeight G := sepPackingWeight_le_max hA'_pack

/-- **Transfer 1 (`maxSepPackingWeight_le_of_untouched`):**
    For any injection `ι : V → W` and graphs `G` on `V`, `H` on `W`: if every vertex `w` in `H` with
    `w ∈ evenActive H` and `5 ≤ (evenNbr H w).card` lies in `ι(V)` and has its ENTIRE neighbourhood
    unchanged (`nbr H (ι v) = (nbr G v).image ι`), then `maxSepPackingWeight H ≤ maxSepPackingWeight G`! -/
lemma maxSepPackingWeight_le_of_untouched {W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (ι : V → W) (hι : Function.Injective ι)
    (huntouched : ∀ w : W, w ∈ evenActive H → 5 ≤ (evenNbr H w).card →
      ∃ v : V, ι v = w ∧ nbr H (ι v) = (nbr G v).image ι) :
    maxSepPackingWeight H ≤ maxSepPackingWeight G :=
  maxSepPackingWeight_le_of_untouched_clique ι hι fun _S hpos w hw =>
    huntouched w ((mem_of_sepCliqueWeight_pos hpos).2 w hw).1 ((mem_of_sepCliqueWeight_pos hpos).2 w hw).2.1

/-- **Transfer 2 (`maxSepPackingWeight_le_of_set_cut`):**
    Deleting an induced SET `W` where every `w ∈ W` has at most `1` neighbour in `Wᶜ` and every
    `H`-even vertex in `Wᶜ` was `G`-even preserves closed-neighbourhood separation (`W(H) <= W(G)`). -/
lemma maxSepPackingWeight_le_of_set_cut [Fintype V] {G : SimpleGraph V} {W : Finset V}
    (huniq : ∀ w ∈ W, ∀ u1 ∉ W, ∀ u2 ∉ W, G.Adj w u1 → G.Adj w u2 → u1 = u2)
    (heven_up : ∀ u ∉ W, u ∈ evenActive (restrictGraph G Wᶜ) → u ∈ evenActive G) :
    maxSepPackingWeight (restrictGraph G Wᶜ) ≤ maxSepPackingWeight G := by
  let H := restrictGraph G Wᶜ
  obtain ⟨A, hA_pack, hA_pos, hA_eq⟩ := exists_optimal_sep_packing H
  rw [← hA_eq]
  have hS_out : ∀ S ∈ A, ∀ u ∈ S, u ∉ W := fun S hSA u huS => by
    have hE := (mem_of_sepCliqueWeight_pos (hA_pos S hSA)).2 u huS
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (mem_evenActive_iff_bs.mp hE.1).1
    exact mem_compl.mp ((mem_nbr H).mp hv).2.1
  have hA_pack_G : IsSepCliquePacking G A := by
    intro S1 h1 S2 h2 hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    by_cases hxW : x ∈ W
    · rcases mem_closedNbr.mp hx1 with h1' | ⟨u1, hu1, hG1⟩
      · exact hS_out S1 h1 x h1' hxW
      · rcases mem_closedNbr.mp hx2 with h2' | ⟨u2, hu2, hG2⟩
        · exact hS_out S2 h2 x h2' hxW
        · have hu12 : u1 = u2 := huniq x hxW u1 (hS_out S1 h1 u1 hu1) u2 (hS_out S2 h2 u2 hu2) hG1.symm hG2.symm
          exact Finset.disjoint_left.mp (hA_pack S1 h1 S2 h2 hne)
            (mem_closedNbr.mpr (Or.inl hu1)) (mem_closedNbr.mpr (Or.inl (hu12 ▸ hu2)))
    · have hH1 : x ∈ closedNbr H S1 := by
        rcases mem_closedNbr.mp hx1 with h | ⟨u, hu, hG⟩
        · exact mem_closedNbr.mpr (Or.inl h)
        · exact mem_closedNbr.mpr (Or.inr ⟨u, hu, ⟨hG, mem_compl.mpr (hS_out S1 h1 u hu), mem_compl.mpr hxW⟩⟩)
      have hH2 : x ∈ closedNbr H S2 := by
        rcases mem_closedNbr.mp hx2 with h | ⟨u, hu, hG⟩
        · exact mem_closedNbr.mpr (Or.inl h)
        · exact mem_closedNbr.mpr (Or.inr ⟨u, hu, ⟨hG, mem_compl.mpr (hS_out S2 h2 u hu), mem_compl.mpr hxW⟩⟩)
      exact Finset.disjoint_left.mp (hA_pack S1 h1 S2 h2 hne) hH1 hH2
  have hw_le : ∀ S ∈ A, sepCliqueWeight H S ≤ sepCliqueWeight G S := fun S hSA => by
    have hclq : ∀ m, IsEvenClique5_8 H S m → IsEvenClique5_8 G S m := fun m hC =>
      ⟨hC.1, fun u hu => heven_up u (hS_out S hSA u hu) (hC.2.1 u hu), fun a ha b hb hab => (hC.2.2 a ha b hb hab).1⟩
    have hdeg_le : ∀ u ∈ S, (nbr H u).card ≤ (nbr G u).card := fun u _ =>
      card_le_card fun z hz => (mem_nbr G).mpr ((mem_nbr H).mp hz).1
    unfold sepCliqueWeight
    by_cases h6 : IsEvenClique5_8 H S 6 ∧ ∀ u ∈ S, 10 ≤ (nbr H u).card
    · have h6G : IsEvenClique5_8 G S 6 ∧ ∀ u ∈ S, 10 ≤ (nbr G u).card :=
        ⟨hclq 6 h6.1, fun u hu => le_trans (h6.2 u hu) (hdeg_le u hu)⟩
      rw [if_pos h6, if_pos h6G]
    · rw [if_neg h6]
      by_cases h7 : IsEvenClique5_8 H S 7 ∧ ∀ u ∈ S, 10 ≤ (nbr H u).card
      · have h7G : IsEvenClique5_8 G S 7 ∧ ∀ u ∈ S, 10 ≤ (nbr G u).card :=
          ⟨hclq 7 h7.1, fun u hu => le_trans (h7.2 u hu) (hdeg_le u hu)⟩
        rw [if_pos h7]
        by_cases h6G : IsEvenClique5_8 G S 6 ∧ ∀ u ∈ S, 10 ≤ (nbr G u).card
        · rw [if_pos h6G]; omega
        · rw [if_neg h6G, if_pos h7G]
      · rw [if_neg h7]; exact Nat.zero_le _
  calc sepPackingWeight H A ≤ sepPackingWeight G A := Finset.sum_le_sum hw_le
    _ ≤ maxSepPackingWeight G := sepPackingWeight_le_max hA_pack_G

/-- Basic properties of `IsSETComp5_8`. -/
lemma isSETComp5_8_nbr_eq [Fintype V] {G : SimpleGraph V} {C : Finset V}
    (hC : IsSETComp5_8 G C) {v : V} (hv : v ∈ C) :
    nbr (restrictGraph G C) v = nbr G v := by
  ext w; simp only [mem_nbr, restrictGraph]
  exact ⟨fun h => h.1, fun h => ⟨h, hv, hC.2.1 v hv w h⟩⟩

lemma isSETComp5_8_disjoint [Fintype V] {G : SimpleGraph V} {C1 C2 : Finset V}
    (h1 : IsSETComp5_8 G C1) (h2 : IsSETComp5_8 G C2) (hne : C1 ≠ C2) : Disjoint C1 C2 := by
  refine Finset.disjoint_left.mpr fun v hv1 hv2 => hne ?_
  ext w; constructor
  · intro hw1
    obtain ⟨Wlk⟩ := h1.2.2.2.1 v (mem_filter.mpr ⟨mem_univ v, by rw [isSETComp5_8_nbr_eq h1 hv1]; exact (mem_filter.mp (h1.2.2.1 v hv1)).2⟩)
      w (mem_filter.mpr ⟨mem_univ w, by rw [isSETComp5_8_nbr_eq h1 hw1]; exact (mem_filter.mp (h1.2.2.1 w hw1)).2⟩)
    exact walk_stays_in_closed_5_8 (G := restrictGraph G C1) (fun a ha b hab => h2.2.1 a ha b hab.1) Wlk hv2
  · intro hw2
    obtain ⟨Wlk⟩ := h2.2.2.2.1 v (mem_filter.mpr ⟨mem_univ v, by rw [isSETComp5_8_nbr_eq h2 hv2]; exact (mem_filter.mp (h2.2.2.1 v hv2)).2⟩)
      w (mem_filter.mpr ⟨mem_univ w, by rw [isSETComp5_8_nbr_eq h2 hw2]; exact (mem_filter.mp (h2.2.2.1 w hw2)).2⟩)
    exact walk_stays_in_closed_5_8 (G := restrictGraph G C2) (fun a ha b hab => h1.2.1 a ha b hab.1) Wlk hv1

lemma not_mem_isSETComp5_8_of_evenNbr_lt_two [Fintype V] {G : SimpleGraph V} {C : Finset V}
    (hC : IsSETComp5_8 G C) {v : V} (hlt : (evenNbr G v).card < 2) : v ∉ C := by
  intro hvC
  have hv_act : v ∈ active (restrictGraph G C) :=
    mem_filter.mpr ⟨mem_univ v, by rw [isSETComp5_8_nbr_eq hC hvC]; exact (mem_filter.mp (hC.2.2.1 v hvC)).2⟩
  have h2 := isSET_two_evenNbr_of_active hC.2.2.2 hv_act
  have hsub : evenNbr (restrictGraph G C) v ⊆ evenNbr G v := fun w hw => by
    obtain ⟨hvw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    exact mem_evenNbr_iff_bs.mpr ⟨hvw.1, mem_evenActive_iff_bs.mpr (by rw [← isSETComp5_8_nbr_eq hC hvw.2.2]; exact mem_evenActive_iff_bs.mp hwE)⟩
  have := card_le_card hsub; omega

lemma SETCompCount_eq_zero_of_connected_not_isSET [Fintype V] {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) : SETCompCount G = 0 := by
  rw [SETCompCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro C hC
  have hSC := (mem_filter.mp hC).2
  obtain ⟨v0, hv0C⟩ := hSC.1
  have hact_eq : active G = C := by
    ext w; constructor
    · intro hw; obtain ⟨Wlk⟩ := hconn v0 (hSC.2.2.1 v0 hv0C) w hw; exact walk_stays_in_closed_5_8 hSC.2.1 Wlk hv0C
    · exact hSC.2.2.1 w
  have hG_eq : restrictGraph G C = G := by
    ext a b; exact ⟨fun h => h.1, fun hG => ⟨hG, hact_eq ▸ (mem_active_iff G).mpr ⟨b, hG⟩, hact_eq ▸ (mem_active_iff G).mpr ⟨a, hG.symm⟩⟩⟩
  exact hnoSET (hG_eq ▸ hSC.2.2.2)

/-- Bound `SETCompCount H <= k` when every SET component of `H` contains a vertex from a `k`-set `T`. -/
lemma SETCompCount_le_card_hitting [Fintype V] {H : SimpleGraph V} {T : Finset V}
    (hhit : ∀ C : Finset V, IsSETComp5_8 H C → ∃ v ∈ T, v ∈ C) :
    SETCompCount H ≤ T.card := by
  let Fset := (Finset.univ : Finset (Finset V)).filter (IsSETComp5_8 H)
  change Fset.card ≤ T.card
  by_cases hF : Fset.Nonempty
  · obtain ⟨C0, hC0⟩ := hF
    have hpick_ex : ∀ C ∈ Fset, ∃ v ∈ T, v ∈ C := fun C hC => hhit C (mem_filter.mp hC).2
    let f : (C : Finset V) → C ∈ Fset → V := fun C hC => (hpick_ex C hC).choose
    have hf_mem : ∀ C (hC : C ∈ Fset), f C hC ∈ T := fun C hC => (hpick_ex C hC).choose_spec.1
    have hf_inj : ∀ C1 (h1 : C1 ∈ Fset) C2 (h2 : C2 ∈ Fset), f C1 h1 = f C2 h2 → C1 = C2 := by
      intro C1 h1 C2 h2 hEq
      by_contra hne
      have hmem1 : f C1 h1 ∈ C1 := (hpick_ex C1 h1).choose_spec.2
      have hmem2 : f C2 h2 ∈ C2 := (hpick_ex C2 h2).choose_spec.2
      exact Finset.disjoint_left.mp (isSETComp5_8_disjoint (mem_filter.mp h1).2 (mem_filter.mp h2).2 hne)
        hmem1 (hEq ▸ hmem2)
    exact Finset.card_le_card_of_injOn (fun C => if h : C ∈ Fset then f C h else f C0 hC0)
      (fun C hC => by have hC' : C ∈ Fset := Finset.mem_coe.mp hC; dsimp only; rw [dif_pos hC']; exact hf_mem C hC')
      (fun C1 h1 C2 h2 hEq => by
        have h1' : C1 ∈ Fset := Finset.mem_coe.mp h1; have h2' : C2 ∈ Fset := Finset.mem_coe.mp h2
        dsimp only at hEq; rw [dif_pos h1', dif_pos h2'] at hEq; exact hf_inj C1 h1' C2 h2' hEq)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
    exact Nat.zero_le _

/-- Exact bound for any `IsSET G`: `8 * P.length + o(G) = 5 n(G) + s(G)` (`W(G) = 0`)! -/
lemma isSET_bound_lambda5_8 [Fintype V] {G : SimpleGraph V} (hSET : IsSET G) :
    ∃ P : List (List V), PathDecomposition G P ∧
      8 * P.length + OddVertexCount G ≤ 5 * NonIsolatedCount G + SETCompCount G + maxSepPackingWeight G := by
  have hn_odd := isSET_nonIsolatedCount_odd hSET
  obtain ⟨a, b, _, hab, _, _, hE3, _, _, _⟩ := isSET_exists_triangle hSET
  obtain ⟨P, hP, hPlen, _, _, _⟩ := set_special_even hSET
    (hE3.symm ▸ mem_insert_self a _) (hE3.symm ▸ mem_insert_of_mem (mem_insert_self b _)) hab
  have hS1 : 1 ≤ SETCompCount G := by
    have hact_ne : (active G).Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ a, (mem_evenActive_iff_bs.mp (hE3.symm ▸ mem_insert_self a _)).1⟩⟩
    have hG_eq : restrictGraph G (active G) = G := by
      ext u v; exact ⟨fun h => h.1, fun hG => ⟨hG, (mem_active_iff G).mpr ⟨v, hG⟩, (mem_active_iff G).mpr ⟨u, hG.symm⟩⟩⟩
    have hComp : IsSETComp5_8 G (active G) :=
      ⟨hact_ne, fun _ _ w h => (mem_active_iff G).mpr ⟨_, h.symm⟩, fun _ h => h, hG_eq.symm ▸ hSET⟩
    exact Finset.card_pos.mpr ⟨active G, mem_filter.mpr ⟨mem_univ _, hComp⟩⟩
  exact ⟨P, hP, by omega⟩

/-- Exact component split of `scoreLambda5_8` (including `SETCompCount` and `maxSepPackingWeight`)! -/
lemma split_nonconnected_lambda5_8 [Fintype V] {G : SimpleGraph V} (hnc : ¬ ActiveConnected G) :
    ∃ G1 G2 : SimpleGraph V,
      edgeCount G1 < edgeCount G ∧ edgeCount G2 < edgeCount G ∧
      scoreLambda5_8 G1 + scoreLambda5_8 G2 = scoreLambda5_8 G ∧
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
    ext y; by_cases hx : x ∈ C1
    · rw [if_pos hx]; simp only [G1, restrictGraph, mem_nbr]; exact ⟨fun h => h.1, fun h => ⟨h, hx, (hclosed x y h).mp hx⟩⟩
    · rw [if_neg hx]; simp [G1, restrictGraph, mem_nbr, hx]
  have hnbr2 : ∀ x : V, nbr G2 x = if x ∉ C1 then nbr G x else ∅ := fun x => by
    ext y; by_cases hx : x ∈ C1
    · rw [if_neg (not_not.mpr hx)]; simp [G2, restrictGraph, mem_nbr, hx]
    · rw [if_pos hx]; simp only [G2, restrictGraph, mem_nbr, mem_compl]; exact ⟨fun h => h.1, fun h => ⟨h, hx, fun hy => hx ((hclosed x y h).mpr hy)⟩⟩
  have hedge_part : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ G1.edgeSet ∨ e ∈ G2.edgeSet := fun e => by
    rcases sym2_exists_eq e with ⟨x, y, rfl⟩
    simp only [G1, G2, restrictGraph, mem_edgeSet, mem_compl]
    constructor
    · intro h; by_cases hx : x ∈ C1
      · exact Or.inl ⟨h, hx, (hclosed x y h).mp hx⟩
      · exact Or.inr ⟨h, hx, fun hy => hx ((hclosed x y h).mpr hy)⟩
    · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact h
  have hedge_disj : ∀ e : Sym2 V, e ∈ G1.edgeSet → e ∉ G2.edgeSet := fun e h1 h2 => by
    rcases sym2_exists_eq e with ⟨x, y, rfl⟩; exact (mem_compl.mp h2.2.1) h1.2.1
  have hu0_C1 : u0 ∈ C1 := mem_filter.mpr ⟨mem_univ u0, SimpleGraph.Reachable.refl u0⟩
  have hv0_C1 : v0 ∉ C1 := fun h => hnotreach (mem_filter.mp h).2
  have he1_lt : edgeCount G1 < edgeCount G := by
    obtain ⟨w, hw⟩ := (mem_active_iff G).mp hv0
    have hsub : (Finset.univ.filter fun e : Sym2 V => e ∈ G1.edgeSet) ⊂
        (Finset.univ.filter fun e : Sym2 V => e ∈ G.edgeSet) := by
      rw [Finset.ssubset_iff_of_subset (fun e he => mem_filter.mpr ⟨mem_univ e, (hedge_part e).mpr (Or.inl (mem_filter.mp he).2)⟩)]
      exact ⟨s(v0, w), mem_filter.mpr ⟨mem_univ _, hw⟩, fun h => hv0_C1 (mem_filter.mp h).2.2.1⟩
    exact Finset.card_lt_card hsub
  have he2_lt : edgeCount G2 < edgeCount G := by
    obtain ⟨w, hw⟩ := (mem_active_iff G).mp hu0
    have hsub : (Finset.univ.filter fun e : Sym2 V => e ∈ G2.edgeSet) ⊂
        (Finset.univ.filter fun e : Sym2 V => e ∈ G.edgeSet) := by
      rw [Finset.ssubset_iff_of_subset (fun e he => mem_filter.mpr ⟨mem_univ e, (hedge_part e).mpr (Or.inr (mem_filter.mp he).2)⟩)]
      exact ⟨s(u0, w), mem_filter.mpr ⟨mem_univ _, hw⟩, fun h => (mem_compl.mp (mem_filter.mp h).2.2.1) hu0_C1⟩
    exact Finset.card_lt_card hsub
  have hv_sum : (∑ v : V, vWeight5_8 (nbr G1 v).card) + (∑ v : V, vWeight5_8 (nbr G2 v).card) =
      ∑ v : V, vWeight5_8 (nbr G v).card := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
    rw [hnbr1 v, hnbr2 v]; by_cases hv : v ∈ C1 <;> simp [hv, vWeight5_8_zero]
  -- Exact additivity of `SETCompCount`:
  have hS_sum : SETCompCount G1 + SETCompCount G2 = SETCompCount G := by
    let F1 := (Finset.univ : Finset (Finset V)).filter (IsSETComp5_8 G1)
    let F2 := (Finset.univ : Finset (Finset V)).filter (IsSETComp5_8 G2)
    let FG := (Finset.univ : Finset (Finset V)).filter (IsSETComp5_8 G)
    have hsub_C1 : ∀ S : Finset V, IsSETComp5_8 G S → S ⊆ C1 ∨ S ⊆ C1ᶜ := fun S hS => by
      obtain ⟨x0, hx0⟩ := hS.1
      by_cases hx : x0 ∈ C1
      · left; intro w hw
        obtain ⟨Wlk⟩ := hS.2.2.2.1 x0 (mem_filter.mpr ⟨mem_univ x0, by rw [isSETComp5_8_nbr_eq hS hx0]; exact (mem_filter.mp (hS.2.2.1 x0 hx0)).2⟩)
          w (mem_filter.mpr ⟨mem_univ w, by rw [isSETComp5_8_nbr_eq hS hw]; exact (mem_filter.mp (hS.2.2.1 w hw)).2⟩)
        exact walk_stays_in_closed_5_8 (G := restrictGraph G S) (fun a ha b hab => (hclosed a b hab.1).mp ha) Wlk hx
      · right; intro w hw; rw [mem_compl]
        obtain ⟨Wlk⟩ := hS.2.2.2.1 x0 (mem_filter.mpr ⟨mem_univ x0, by rw [isSETComp5_8_nbr_eq hS hx0]; exact (mem_filter.mp (hS.2.2.1 x0 hx0)).2⟩)
          w (mem_filter.mpr ⟨mem_univ w, by rw [isSETComp5_8_nbr_eq hS hw]; exact (mem_filter.mp (hS.2.2.1 w hw)).2⟩)
        exact mem_compl.mp (walk_stays_in_closed_5_8 (G := restrictGraph G S) (S := C1ᶜ)
          (fun a ha b hab => mem_compl.mpr fun hb => mem_compl.mp ha ((hclosed a b hab.1).mpr hb)) Wlk (mem_compl.mpr hx))
    have h1_iff : ∀ S : Finset V, IsSETComp5_8 G1 S ↔ IsSETComp5_8 G S ∧ S ⊆ C1 := fun S => by
      constructor
      · intro h1
        have hsub : S ⊆ C1 := fun x hx => by obtain ⟨y, hy⟩ := (mem_active_iff G1).mp (h1.2.2.1 x hx); exact hy.2.1
        have hreq : restrictGraph G1 S = restrictGraph G S := by
          ext a b; exact ⟨fun h => ⟨h.1.1, h.2.1, h.2.2⟩, fun h => ⟨⟨h.1, hsub h.2.1, hsub h.2.2⟩, h.2.1, h.2.2⟩⟩
        exact ⟨⟨h1.1, fun u hu w hG => h1.2.1 u hu w ⟨hG, hsub hu, (hclosed u w hG).mp (hsub hu)⟩,
          fun u hu => by obtain ⟨w, hw⟩ := (mem_active_iff G1).mp (h1.2.2.1 u hu); exact (mem_active_iff G).mpr ⟨w, hw.1⟩,
          hreq ▸ h1.2.2.2⟩, hsub⟩
      · rintro ⟨hG, hsub⟩
        have hreq : restrictGraph G1 S = restrictGraph G S := by
          ext a b; exact ⟨fun h => ⟨h.1.1, h.2.1, h.2.2⟩, fun h => ⟨⟨h.1, hsub h.2.1, hsub h.2.2⟩, h.2.1, h.2.2⟩⟩
        exact ⟨hG.1, fun u hu w h1 => hG.2.1 u hu w h1.1,
          fun u hu => by obtain ⟨w, hw⟩ := (mem_active_iff G).mp (hG.2.2.1 u hu); exact (mem_active_iff G1).mpr ⟨w, hw, hsub hu, (hclosed u w hw).mp (hsub hu)⟩,
          hreq.symm ▸ hG.2.2.2⟩
    have h2_iff : ∀ S : Finset V, IsSETComp5_8 G2 S ↔ IsSETComp5_8 G S ∧ S ⊆ C1ᶜ := fun S => by
      constructor
      · intro h2
        have hsub : S ⊆ C1ᶜ := fun x hx => by obtain ⟨y, hy⟩ := (mem_active_iff G2).mp (h2.2.2.1 x hx); exact hy.2.1
        have hreq : restrictGraph G2 S = restrictGraph G S := by
          ext a b; exact ⟨fun h => ⟨h.1.1, h.2.1, h.2.2⟩, fun h => ⟨⟨h.1, hsub h.2.1, hsub h.2.2⟩, h.2.1, h.2.2⟩⟩
        exact ⟨⟨h2.1, fun u hu w hG => h2.2.1 u hu w ⟨hG, hsub hu, mem_compl.mpr fun hw => (mem_compl.mp (hsub hu)) ((hclosed u w hG).mpr hw)⟩,
          fun u hu => by obtain ⟨w, hw⟩ := (mem_active_iff G2).mp (h2.2.2.1 u hu); exact (mem_active_iff G).mpr ⟨w, hw.1⟩,
          hreq ▸ h2.2.2.2⟩, hsub⟩
      · rintro ⟨hG, hsub⟩
        have hreq : restrictGraph G2 S = restrictGraph G S := by
          ext a b; exact ⟨fun h => ⟨h.1.1, h.2.1, h.2.2⟩, fun h => ⟨⟨h.1, hsub h.2.1, hsub h.2.2⟩, h.2.1, h.2.2⟩⟩
        exact ⟨hG.1, fun u hu w h2 => hG.2.1 u hu w h2.1,
          fun u hu => by obtain ⟨w, hw⟩ := (mem_active_iff G).mp (hG.2.2.1 u hu); exact (mem_active_iff G2).mpr ⟨w, hw, hsub hu, mem_compl.mpr fun hw1 => (mem_compl.mp (hsub hu)) ((hclosed u w hw).mpr hw1)⟩,
          hreq.symm ▸ hG.2.2.2⟩
    have hdisjF : Disjoint F1 F2 := Finset.disjoint_left.mpr fun S h1 h2 => by
      obtain ⟨x0, hx0⟩ := (mem_filter.mp h1).2.1
      exact (mem_compl.mp (((h2_iff S).mp (mem_filter.mp h2).2).2 hx0)) (((h1_iff S).mp (mem_filter.mp h1).2).2 hx0)
    have hunionF : F1 ∪ F2 = FG := by
      ext S; simp only [F1, F2, FG, mem_union, mem_filter, mem_univ, true_and, h1_iff, h2_iff]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h => (hsub_C1 S h).elim (fun hs => Or.inl ⟨h, hs⟩) (fun hs => Or.inr ⟨h, hs⟩)⟩
    change F1.card + F2.card = FG.card
    rw [← Finset.card_union_of_disjoint hdisjF, hunionF]
  -- Exact additivity of `maxSepPackingWeight`:
  have hW_sum : maxSepPackingWeight G1 + maxSepPackingWeight G2 = maxSepPackingWeight G := by
    have hclq_split : ∀ S : Finset V, 0 < sepCliqueWeight G S → S ⊆ C1 ∨ S ⊆ C1ᶜ := fun S hpos => by
      have hS := mem_of_sepCliqueWeight_pos hpos
      have hne : S.Nonempty := Finset.card_pos.mp (by rcases hS.1 with h | h <;> have := h.1 <;> omega)
      obtain ⟨x0, hx0⟩ := hne
      by_cases hx : x0 ∈ C1
      · left; intro y hy
        by_cases hyx : y = x0
        · exact hyx ▸ hx
        · have hadj : G.Adj x0 y := by rcases hS.1 with h | h; exact h.2.2 x0 hx0 y hy (Ne.symm hyx); exact h.2.2 x0 hx0 y hy (Ne.symm hyx)
          exact (hclosed x0 y hadj).mp hx
      · right; intro y hy; rw [mem_compl]
        by_cases hyx : y = x0
        · exact hyx ▸ hx
        · have hadj : G.Adj x0 y := by rcases hS.1 with h | h; exact h.2.2 x0 hx0 y hy (Ne.symm hyx); exact h.2.2 x0 hx0 y hy (Ne.symm hyx)
          exact fun hy1 => hx ((hclosed x0 y hadj).mpr hy1)
    have hclosed_C1 : ∀ S : Finset V, S ⊆ C1 → closedNbr G1 S = closedNbr G S ∧ closedNbr G S ⊆ C1 := fun S hsub => by
      refine ⟨?_, ?_⟩
      · ext z; simp only [mem_closedNbr]; constructor
        · rintro (h | ⟨v, hv, h1⟩); exact Or.inl h; exact Or.inr ⟨v, hv, h1.1⟩
        · rintro (h | ⟨v, hv, hG⟩); exact Or.inl h; exact Or.inr ⟨v, hv, ⟨hG, hsub hv, (hclosed v z hG).mp (hsub hv)⟩⟩
      · intro z hz; rcases mem_closedNbr.mp hz with h | ⟨v, hv, hG⟩; exact hsub h; exact (hclosed v z hG).mp (hsub hv)
    have hclosed_C2 : ∀ S : Finset V, S ⊆ C1ᶜ → closedNbr G2 S = closedNbr G S ∧ closedNbr G S ⊆ C1ᶜ := fun S hsub => by
      refine ⟨?_, ?_⟩
      · ext z; simp only [mem_closedNbr]; constructor
        · rintro (h | ⟨v, hv, h2⟩); exact Or.inl h; exact Or.inr ⟨v, hv, h2.1⟩
        · rintro (h | ⟨v, hv, hG⟩); exact Or.inl h
          exact Or.inr ⟨v, hv, ⟨hG, hsub hv, mem_compl.mpr fun hz1 => (mem_compl.mp (hsub hv)) ((hclosed v z hG).mpr hz1)⟩⟩
      · intro z hz; rcases mem_closedNbr.mp hz with h | ⟨v, hv, hG⟩; exact hsub h
        exact mem_compl.mpr fun hz1 => (mem_compl.mp (hsub hv)) ((hclosed v z hG).mpr hz1)
    have hw1_eq : ∀ S : Finset V, S ⊆ C1 → sepCliqueWeight G1 S = sepCliqueWeight G S := fun S hsub => by
      have hclq : ∀ m, IsEvenClique5_8 G1 S m ↔ IsEvenClique5_8 G S m := fun m => by
        refine ⟨fun h => ⟨h.1, fun v hv => by have := h.2.1 v hv; rw [mem_evenActive_iff_bs, hnbr1 v, if_pos (hsub hv)] at this; exact mem_evenActive_iff_bs.mpr this,
          fun a ha b hb hab => (h.2.2 a ha b hb hab).1⟩,
          fun h => ⟨h.1, fun v hv => by rw [mem_evenActive_iff_bs, hnbr1 v, if_pos (hsub hv)]; exact mem_evenActive_iff_bs.mp (h.2.1 v hv),
          fun a ha b hb hab => ⟨h.2.2 a ha b hb hab, hsub ha, hsub hb⟩⟩⟩
      unfold sepCliqueWeight
      have hd : ∀ v ∈ S, (nbr G1 v).card = (nbr G v).card := fun v hv => by rw [hnbr1 v, if_pos (hsub hv)]
      simp only [hclq 6, hclq 7]
      have h10 : (∀ v ∈ S, 10 ≤ (nbr G1 v).card) ↔ (∀ v ∈ S, 10 ≤ (nbr G v).card) :=
        forall₂_congr fun v hv => by rw [hd v hv]
      simp only [h10]
    have hw2_eq : ∀ S : Finset V, S ⊆ C1ᶜ → sepCliqueWeight G2 S = sepCliqueWeight G S := fun S hsub => by
      have hclq : ∀ m, IsEvenClique5_8 G2 S m ↔ IsEvenClique5_8 G S m := fun m => by
        refine ⟨fun h => ⟨h.1, fun v hv => by have := h.2.1 v hv; rw [mem_evenActive_iff_bs, hnbr2 v, if_pos (mem_compl.mp (hsub hv))] at this; exact mem_evenActive_iff_bs.mpr this,
          fun a ha b hb hab => (h.2.2 a ha b hb hab).1⟩,
          fun h => ⟨h.1, fun v hv => by rw [mem_evenActive_iff_bs, hnbr2 v, if_pos (mem_compl.mp (hsub hv))]; exact mem_evenActive_iff_bs.mp (h.2.1 v hv),
          fun a ha b hb hab => ⟨h.2.2 a ha b hb hab, hsub ha, hsub hb⟩⟩⟩
      unfold sepCliqueWeight
      have hd : ∀ v ∈ S, (nbr G2 v).card = (nbr G v).card := fun v hv => by rw [hnbr2 v, if_pos (mem_compl.mp (hsub hv))]
      simp only [hclq 6, hclq 7]
      have h10 : (∀ v ∈ S, 10 ≤ (nbr G2 v).card) ↔ (∀ v ∈ S, 10 ≤ (nbr G v).card) :=
        forall₂_congr fun v hv => by rw [hd v hv]
      simp only [h10]
    apply le_antisymm
    · obtain ⟨A1, hA1, hA1pos, hA1eq⟩ := exists_optimal_sep_packing G1
      obtain ⟨A2, hA2, hA2pos, hA2eq⟩ := exists_optimal_sep_packing G2
      have hA1_sub : ∀ S ∈ A1, S ⊆ C1 := fun S hS v hv => by
        have hpos := (mem_evenActive_iff_bs.mp ((mem_of_sepCliqueWeight_pos (hA1pos S hS)).2 v hv).1).1
        rw [hnbr1 v] at hpos; by_contra hnot; rw [if_neg hnot] at hpos; simp at hpos
      have hA2_sub : ∀ S ∈ A2, S ⊆ C1ᶜ := fun S hS v hv => by
        have hpos := (mem_evenActive_iff_bs.mp ((mem_of_sepCliqueWeight_pos (hA2pos S hS)).2 v hv).1).1
        rw [hnbr2 v] at hpos; rw [mem_compl]; intro hc; rw [if_neg (not_not.mpr hc)] at hpos; simp at hpos
      have hdisjA : Disjoint A1 A2 := Finset.disjoint_left.mpr fun S h1 h2 => by
        have hS := mem_of_sepCliqueWeight_pos (hA1pos S h1)
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rcases hS.1 with h | h <;> have := h.1 <;> omega : 0 < S.card)
        exact (mem_compl.mp (hA2_sub S h2 hx0)) (hA1_sub S h1 hx0)
      have hun_pack : IsSepCliquePacking G (A1 ∪ A2) := by
        intro S1 h1 S2 h2 hne
        rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_union.mp h2 with h2a | h2b
        · rw [← (hclosed_C1 S1 (hA1_sub S1 h1a)).1, ← (hclosed_C1 S2 (hA1_sub S2 h2a)).1]; exact hA1 S1 h1a S2 h2a hne
        · exact Finset.disjoint_left.mpr fun z hz1 hz2 =>
            (mem_compl.mp ((hclosed_C2 S2 (hA2_sub S2 h2b)).2 hz2)) ((hclosed_C1 S1 (hA1_sub S1 h1a)).2 hz1)
        · exact Finset.disjoint_left.mpr fun z hz1 hz2 =>
            (mem_compl.mp ((hclosed_C2 S1 (hA2_sub S1 h1b)).2 hz1)) ((hclosed_C1 S2 (hA1_sub S2 h2a)).2 hz2)
        · rw [← (hclosed_C2 S1 (hA2_sub S1 h1b)).1, ← (hclosed_C2 S2 (hA2_sub S2 h2b)).1]; exact hA2 S1 h1b S2 h2b hne
      calc maxSepPackingWeight G1 + maxSepPackingWeight G2
          = sepPackingWeight G1 A1 + sepPackingWeight G2 A2 := by rw [hA1eq, hA2eq]
        _ = sepPackingWeight G A1 + sepPackingWeight G A2 := by
            congr 1
            · exact Finset.sum_congr rfl fun S hS => hw1_eq S (hA1_sub S hS)
            · exact Finset.sum_congr rfl fun S hS => hw2_eq S (hA2_sub S hS)
        _ = sepPackingWeight G (A1 ∪ A2) := (Finset.sum_union hdisjA).symm
        _ ≤ maxSepPackingWeight G := sepPackingWeight_le_max hun_pack
    · obtain ⟨A, hA, hApos, hAeq⟩ := exists_optimal_sep_packing G
      let A1 := A.filter fun S => S ⊆ C1
      let A2 := A.filter fun S => S ⊆ C1ᶜ
      have hdisjA : Disjoint A1 A2 := Finset.disjoint_left.mpr fun S h1 h2 => by
        have hS := mem_of_sepCliqueWeight_pos (hApos S (mem_filter.mp h1).1)
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rcases hS.1 with h | h <;> have := h.1 <;> omega : 0 < S.card)
        exact (mem_compl.mp ((mem_filter.mp h2).2 hx0)) ((mem_filter.mp h1).2 hx0)
      have hunA : A1 ∪ A2 = A := by
        ext S; simp only [A1, A2, mem_union, mem_filter]
        exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
          fun h => (hclq_split S (hApos S h)).elim (fun hs => Or.inl ⟨h, hs⟩) (fun hs => Or.inr ⟨h, hs⟩)⟩
      have hA1_pack : IsSepCliquePacking G1 A1 := fun S1 h1 S2 h2 hne => by
        rw [(hclosed_C1 S1 (mem_filter.mp h1).2).1, (hclosed_C1 S2 (mem_filter.mp h2).2).1]
        exact hA S1 (mem_filter.mp h1).1 S2 (mem_filter.mp h2).1 hne
      have hA2_pack : IsSepCliquePacking G2 A2 := fun S1 h1 S2 h2 hne => by
        rw [(hclosed_C2 S1 (mem_filter.mp h1).2).1, (hclosed_C2 S2 (mem_filter.mp h2).2).1]
        exact hA S1 (mem_filter.mp h1).1 S2 (mem_filter.mp h2).1 hne
      calc maxSepPackingWeight G = sepPackingWeight G (A1 ∪ A2) := by rw [hunA, hAeq]
        _ = sepPackingWeight G A1 + sepPackingWeight G A2 := Finset.sum_union hdisjA
        _ = sepPackingWeight G1 A1 + sepPackingWeight G2 A2 := by
            congr 1
            · exact (Finset.sum_congr rfl fun S hS => hw1_eq S (mem_filter.mp hS).2).symm
            · exact (Finset.sum_congr rfl fun S hS => hw2_eq S (mem_filter.mp hS).2).symm
        _ ≤ maxSepPackingWeight G1 + maxSepPackingWeight G2 :=
            Nat.add_le_add (sepPackingWeight_le_max hA1_pack) (sepPackingWeight_le_max hA2_pack)
  have hscore_sum : scoreLambda5_8 G1 + scoreLambda5_8 G2 = scoreLambda5_8 G := by
    have h1 := scoreLambda5_8_eq_vWeight G1
    have h2 := scoreLambda5_8_eq_vWeight G2
    have hG := scoreLambda5_8_eq_vWeight G
    omega
  refine ⟨G1, G2, he1_lt, he2_lt, hscore_sum, fun P1 P2 hP1 hP2 => ⟨fun p hp => ?_, ?_, fun e => ?_⟩⟩
  · rcases List.mem_append.mp hp with hp1 | hp2
    · obtain ⟨h2, hnd, hadj⟩ := hP1.1 p hp1
      exact ⟨h2, hnd, fun e he => (hedge_part e).mpr (Or.inl (hadj e he))⟩
    · obtain ⟨h2, hnd, hadj⟩ := hP2.1 p hp2
      exact ⟨h2, hnd, fun e he => (hedge_part e).mpr (Or.inr (hadj e he))⟩
  · rw [List.flatMap_append, List.nodup_append]
    exact ⟨hP1.2.1, hP2.2.1, fun e1 h1 e2 h2 hEq =>
      hedge_disj e1 ((hP1.2.2 e1).mp h1) ((hP2.2.2 e1).mp (hEq ▸ h2))⟩
  · rw [List.flatMap_append, List.mem_append, hP1.2.2 e, hP2.2.2 e, hedge_part e]

/-- Predicate for an even-centred SET cut excluded before local degree reductions (`P2`, `P5`, `A3`,
    and `d <= 5` multi-centre cuts). -/
def IsEvenSETCut5_8 [Fintype V] (G : SimpleGraph V) (W : Finset V) : Prop :=
  IsSET (restrictGraph G W) ∧
  (∀ v ∈ W, v ∈ active (restrictGraph G W)) ∧
  (∀ v ∈ W, ∀ u1 ∉ W, G.Adj v u1 →
    (nbr (restrictGraph G W) v).card % 2 = 1 ∧ u1 ∈ evenActive G ∧
    ∀ u2 ∉ W, G.Adj v u2 → u2 = u1) ∧
  1 ≤ (W.filter fun v => ∃ u ∉ W, G.Adj v u).card ∧
  ((Finset.univ.filter fun u => u ∉ W ∧ ∃ v ∈ W, G.Adj v u).card ≤ 2 ∨
   (W.filter fun v => ∃ u ∉ W, G.Adj v u).card ≤ 5 ∨
   7 ≤ (W.filter fun v => ∃ u ∉ W, G.Adj v u).card)

def NoEvenSETCut5_8 [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ W : Finset V, ¬ IsEvenSETCut5_8 G W

/-- Master immunity lemma: if every SET component of `H` avoids a bad set `S_bad` and every cut edge
    leaving it hits an even centre of `G` with `<= 2` centres OR `<= 5` edges OR `>= 7` edges,
    then `SETCompCount H = 0` under `NoEvenSETCut5_8 G`! -/
lemma SETCompCount_zero_of_even_cut {W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoEvenSETCut5_8 G)
    (ι : V → W) (hι : Function.Injective ι) (S_bad : Finset W)
    (hbad_out : ∀ C : Finset W, IsSETComp5_8 H C → Disjoint C S_bad)
    (himg : ∀ t : W, t ∉ S_bad → ∃ v : V, ι v = t)
    (hedge : ∀ u v : V, ι u ∉ S_bad → ι v ∉ S_bad → (H.Adj (ι u) (ι v) ↔ G.Adj u v))
    (hcut_unique : ∀ v : V, ι v ∉ S_bad → ∀ u1 : V, ι u1 ∈ S_bad → G.Adj v u1 → ¬ H.Adj (ι v) (ι u1) →
      (nbr H (ι v)).card % 2 = 1 ∧ u1 ∈ evenActive G ∧
      ∀ u2 : V, ι u2 ∈ S_bad → G.Adj v u2 → ¬ H.Adj (ι v) (ι u2) → u2 = u1)
    (hcut_shape : ∀ W0 : Finset V,
      IsSET (restrictGraph G W0) →
      (∀ v ∈ W0, ι v ∉ S_bad) →
      (∀ v ∈ W0, ∀ u ∉ W0, G.Adj v u → ι u ∈ S_bad) →
      (∀ v ∈ W0, ∀ u ∉ W0, ¬ H.Adj (ι v) (ι u)) →
      (Finset.univ.filter fun u => u ∉ W0 ∧ ∃ v ∈ W0, G.Adj v u).card ≤ 2 ∨
      (W0.filter fun v => ∃ u ∉ W0, G.Adj v u).card ≤ 5 ∨
      7 ≤ (W0.filter fun v => ∃ u ∉ W0, G.Adj v u).card) :
    SETCompCount H = 0 := by
  rw [SETCompCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro C hC
  have hSC := (mem_filter.mp hC).2
  have hdisj_bad : Disjoint C S_bad := hbad_out C hSC
  let W0 : Finset V := Finset.univ.filter fun v => ι v ∈ C
  have hW0_img : W0.image ι = C := by
    ext t; simp only [mem_image, W0, mem_filter, mem_univ, true_and]
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun ht => by obtain ⟨v, rfl⟩ := himg t (Finset.disjoint_left.mp hdisj_bad ht); exact ⟨v, ht, rfl⟩⟩
  have hW0_notbad : ∀ v ∈ W0, ι v ∉ S_bad := fun v hv => Finset.disjoint_left.mp hdisj_bad (mem_filter.mp hv).2
  have hW0_adj : ∀ a ∈ W0, ∀ b ∈ W0, (G.Adj a b ↔ H.Adj (ι a) (ι b)) := fun a ha b hb =>
    (hedge a b (hW0_notbad a ha) (hW0_notbad b hb)).symm
  have hnbr_iso : ∀ v ∈ W0, (nbr (restrictGraph G W0) v).image ι = nbr (restrictGraph H C) (ι v) := fun v hv => by
    ext t; simp only [mem_image, mem_nbr, restrictGraph]
    constructor
    · rintro ⟨u, ⟨hG, _, huW0⟩, rfl⟩; exact ⟨(hW0_adj v hv u huW0).mp hG, (mem_filter.mp hv).2, (mem_filter.mp huW0).2⟩
    · rintro ⟨hH, _, htC⟩
      obtain ⟨u, rfl⟩ := himg t (Finset.disjoint_left.mp hdisj_bad htC)
      have huW0 : u ∈ W0 := mem_filter.mpr ⟨mem_univ u, htC⟩
      exact ⟨u, ⟨(hW0_adj v hv u huW0).mpr hH, hv, huW0⟩, rfl⟩
  have hdeg_iso : ∀ v ∈ W0, (nbr (restrictGraph G W0) v).card = (nbr H (ι v)).card := fun v hv => by
    rw [← Finset.card_image_of_injective _ hι, hnbr_iso v hv, isSETComp5_8_nbr_eq hSC (mem_filter.mp hv).2]
  have hW0_act : ∀ v ∈ W0, v ∈ active (restrictGraph G W0) := fun v hv => by
    refine mem_filter.mpr ⟨mem_univ v, ?_⟩
    rw [hdeg_iso v hv]; exact (mem_filter.mp (hSC.2.2.1 (ι v) (mem_filter.mp hv).2)).2
  have hSET_W0 : IsSET (restrictGraph G W0) := by
    have hE_img : (evenActive (restrictGraph G W0)).image ι = evenActive (restrictGraph H C) := by
      ext t; simp only [mem_image, mem_evenActive_iff_bs]
      constructor
      · rintro ⟨v, ⟨hpos, hev⟩, rfl⟩
        have hvW0 : v ∈ W0 := by obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos; exact ((mem_nbr _).mp hu).2.1
        rw [isSETComp5_8_nbr_eq hSC (mem_filter.mp hvW0).2, ← hdeg_iso v hvW0]; exact ⟨hpos, hev⟩
      · intro ⟨hpos, hev⟩
        have htC : t ∈ C := by obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos; exact ((mem_nbr _).mp hu).2.1
        obtain ⟨v, rfl⟩ := himg t (Finset.disjoint_left.mp hdisj_bad htC)
        have hvW0 : v ∈ W0 := mem_filter.mpr ⟨mem_univ v, htC⟩
        refine ⟨v, ?_, rfl⟩
        rw [hdeg_iso v hvW0, ← isSETComp5_8_nbr_eq hSC htC]; exact ⟨hpos, hev⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu w hw
      have huW0 : u ∈ W0 := by obtain ⟨z, hz⟩ := Finset.card_pos.mp (mem_filter.mp hu).2; exact ((mem_nbr _).mp hz).2.1
      have hwW0 : w ∈ W0 := by obtain ⟨z, hz⟩ := Finset.card_pos.mp (mem_filter.mp hw).2; exact ((mem_nbr _).mp hz).2.1
      have huC : ι u ∈ active (restrictGraph H C) := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩; rw [isSETComp5_8_nbr_eq hSC (mem_filter.mp huW0).2, ← hdeg_iso u huW0]; exact (mem_filter.mp hu).2
      have hwC : ι w ∈ active (restrictGraph H C) := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩; rw [isSETComp5_8_nbr_eq hSC (mem_filter.mp hwW0).2, ← hdeg_iso w hwW0]; exact (mem_filter.mp hw).2
      obtain ⟨Wlk⟩ := hSC.2.2.2.1 (ι u) huC (ι w) hwC
      have hback : ∀ {t1 t2 : W} (p : (restrictGraph H C).Walk t1 t2) (a1 a2 : V),
          ι a1 = t1 → ι a2 = t2 → (restrictGraph G W0).Reachable a1 a2 := by
        intro t1 t2 p; induction p with
        | nil => intro a1 a2 h1 h2; rw [hι (h1.trans h2.symm)]
        | @cons x y z hxy rest ih =>
          intro a1 a2 h1 h2
          obtain ⟨ay, rfl⟩ := himg y (Finset.disjoint_left.mp hdisj_bad hxy.2.2)
          have ha1W0 : a1 ∈ W0 := mem_filter.mpr ⟨mem_univ a1, h1 ▸ hxy.2.1⟩
          have hayW0 : ay ∈ W0 := mem_filter.mpr ⟨mem_univ ay, hxy.2.2⟩
          exact (SimpleGraph.Adj.reachable (G := restrictGraph G W0)
            ⟨(hW0_adj a1 ha1W0 ay hayW0).mpr (h1 ▸ hxy.1), ha1W0, hayW0⟩).trans (ih ay a2 rfl h2)
      exact hback Wlk u w rfl rfl
    · rw [← Finset.card_image_of_injective _ hι, hE_img, hSC.2.2.2.2.1]
    · intro a ha b hb hab
      have haW0 : a ∈ W0 := by obtain ⟨z, hz⟩ := Finset.card_pos.mp (mem_evenActive_iff_bs.mp ha).1; exact ((mem_nbr _).mp hz).2.1
      have hbW0 : b ∈ W0 := by obtain ⟨z, hz⟩ := Finset.card_pos.mp (mem_evenActive_iff_bs.mp hb).1; exact ((mem_nbr _).mp hz).2.1
      have hH := hSC.2.2.2.2.2.1 (ι a) (hE_img ▸ mem_image_of_mem ι ha) (ι b) (hE_img ▸ mem_image_of_mem ι hb) (fun h => hab (hι h))
      exact ⟨(hW0_adj a haW0 b hbW0).mpr hH.1, haW0, hbW0⟩
    · intro u hodd
      have huW0 : u ∈ W0 := by obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (nbr (restrictGraph G W0) u).card); exact ((mem_nbr _).mp hz).2.1
      have hoddH : (nbr (restrictGraph H C) (ι u)).card % 2 = 1 := by
        rw [isSETComp5_8_nbr_eq hSC (mem_filter.mp huW0).2, ← hdeg_iso u huW0]; exact hodd
      have h2 := hSC.2.2.2.2.2.2 (ι u) hoddH
      have himg_ev : (evenNbr (restrictGraph G W0) u).image ι = evenNbr (restrictGraph H C) (ι u) := by
        ext t; simp only [mem_image, mem_evenNbr_iff_bs]
        constructor
        · rintro ⟨w, ⟨huw, hwE⟩, rfl⟩
          exact ⟨⟨(hW0_adj u huW0 w huw.2.2).mp huw.1, (mem_filter.mp huW0).2, (mem_filter.mp huw.2.2).2⟩, hE_img ▸ mem_image_of_mem ι hwE⟩
        · rintro ⟨huw, htE⟩
          obtain ⟨w, hwE, rfl⟩ := mem_image.mp (hE_img.symm ▸ htE)
          have hwW0 : w ∈ W0 := mem_filter.mpr ⟨mem_univ w, huw.2.2⟩
          exact ⟨w, ⟨⟨(hW0_adj u huW0 w hwW0).mpr huw.1, huW0, hwW0⟩, hwE⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ hι, himg_ev]; exact h2
  have hcut_in_bad : ∀ v ∈ W0, ∀ u ∉ W0, G.Adj v u → ι u ∈ S_bad := fun v hvW0 u huW0 hG => by
    by_contra hu_nb
    have hH := (hedge v u (hW0_notbad v hvW0) hu_nb).mpr hG
    exact huW0 (mem_filter.mpr ⟨mem_univ u, hSC.2.1 (ι v) (mem_filter.mp hvW0).2 (ι u) hH⟩)
  have hcut_ex : ∃ v ∈ W0, ∃ u ∉ W0, G.Adj v u := by
    by_contra hno; push Not at hno
    obtain ⟨v0, hv0C⟩ := hSC.1
    obtain ⟨a0, rfl⟩ := himg v0 (Finset.disjoint_left.mp hdisj_bad hv0C)
    have ha0W0 : a0 ∈ W0 := mem_filter.mpr ⟨mem_univ a0, hv0C⟩
    have hclosed : ∀ v ∈ W0, ∀ u, G.Adj v u → u ∈ W0 := fun v hv u hG => by by_contra hu; exact hno v hv u hu hG
    have ha0_act : a0 ∈ active G := by obtain ⟨z, hz⟩ := (mem_active_iff _).mp (hW0_act a0 ha0W0); exact (mem_active_iff G).mpr ⟨z, hz.1⟩
    have hact_eq : active G = W0 := by
      ext u; constructor
      · intro hu; obtain ⟨Wlk⟩ := hconn a0 ha0_act u hu; exact walk_stays_in_closed_5_8 hclosed Wlk ha0W0
      · intro huW0; obtain ⟨z, hz⟩ := (mem_active_iff _).mp (hW0_act u huW0); exact (mem_active_iff G).mpr ⟨z, hz.1⟩
    have hEqG : restrictGraph G W0 = G := by
      ext a b; exact ⟨fun h => h.1, fun hG => ⟨hG, hact_eq ▸ (mem_active_iff G).mpr ⟨b, hG⟩, hact_eq ▸ (mem_active_iff G).mpr ⟨a, hG.symm⟩⟩⟩
    exact hnoSET (hEqG ▸ hSET_W0)
  have hcut_notH : ∀ v ∈ W0, ∀ u ∉ W0, ¬ H.Adj (ι v) (ι u) := fun v hvW0 u huW0 hH =>
    huW0 (mem_filter.mpr ⟨mem_univ u, hSC.2.1 (ι v) (mem_filter.mp hvW0).2 (ι u) hH⟩)
  have hcut_spec : ∀ v ∈ W0, ∀ u1 ∉ W0, G.Adj v u1 →
      (nbr (restrictGraph G W0) v).card % 2 = 1 ∧ u1 ∈ evenActive G ∧
      ∀ u2 ∉ W0, G.Adj v u2 → u2 = u1 := fun v hvW0 u1 hu1W0 hG1 => by
    have hspec := hcut_unique v (hW0_notbad v hvW0) u1 (hcut_in_bad v hvW0 u1 hu1W0 hG1) hG1 (hcut_notH v hvW0 u1 hu1W0)
    refine ⟨by rw [hdeg_iso v hvW0]; exact hspec.1, hspec.2.1, fun u2 hu2W0 hG2 =>
      hspec.2.2 u2 (hcut_in_bad v hvW0 u2 hu2W0 hG2) hG2 (hcut_notH v hvW0 u2 hu2W0)⟩
  have hScut_pos : 1 ≤ (W0.filter fun v => ∃ u ∉ W0, G.Adj v u).card := by
    obtain ⟨v, hvW0, u, huW0, hG⟩ := hcut_ex
    exact Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hvW0, u, huW0, hG⟩⟩
  exact hnocut W0 ⟨hSET_W0, hW0_act, hcut_spec, hScut_pos, hcut_shape W0 hSET_W0 hW0_notbad hcut_in_bad hcut_notH⟩

end SepPackingPotentialAndTransfer


/-! ## Section 3: Stage 1 Local Degree and Clique Reductions for `Lambda5_8` -/

section SepLocalAndCliqueReductions

universe u
variable {V : Type u} [Fintype V]

lemma not_mem_isSETComp5_8_of_adj_not_mem {W : Type u} [Fintype W] {H : SimpleGraph W}
    {C : Finset W} (hC : IsSETComp5_8 H C) {u v : W} (huv : H.Adj u v) (hv : v ∉ C) :
    u ∉ C := fun hu => hv (hC.2.1 u hu v huv)

private def xStarDelta5_8 (d k : ℕ) : ℤ :=
  if d = k then 5 else if k % 2 = 1 then 1 else 0

private lemma card_nbr_delete_vertex_5_8 {G : SimpleGraph V} (x v : V) :
    (nbr (restrictGraph G {x}ᶜ) v).card =
      if v = x then 0 else if v ∈ nbr G x then (nbr G v).card - 1 else (nbr G v).card := by
  by_cases hvx : v = x
  · subst hvx; rw [if_pos rfl, nbr_delete_vertex_self, card_empty]
  · rw [if_neg hvx]
    have hEq : nbr (restrictGraph G {x}ᶜ) v = (nbr G v).erase x := by
      ext w; simp only [restrictGraph, mem_nbr, mem_erase, mem_compl, mem_singleton]
      exact ⟨fun ⟨hG, _, hwx⟩ => ⟨hwx, hG⟩, fun ⟨hwx, hG⟩ => ⟨hG, hvx, hwx⟩⟩
    rw [hEq]
    by_cases hvn : v ∈ nbr G x
    · rw [if_pos hvn, card_erase_of_mem ((mem_nbr G).mpr ((mem_nbr G).mp hvn).symm)]
    · rw [if_neg hvn, Finset.erase_eq_of_notMem (fun h => hvn ((mem_nbr G).mpr ((mem_nbr G).mp h).symm))]

private lemma evenNbr_subset_of_cliqueComp_5_8 {G : SimpleGraph V} {x : V} {m : ℕ}
    (hK : IsEvenCliqueComp G (insert x (evenNbr G x)) m) {z : V} (hz : z ∈ evenNbr G x) :
    evenNbr G z ⊆ insert x (evenNbr G x) := by
  have hz_in : z ∈ insert x (evenNbr G x) := mem_insert_of_mem hz
  have hEq := (hK.2 z hz_in).2.1
  intro w hw; rw [← hEq]; exact mem_insert_of_mem hw

/-- **Reduction 0 (`red_sep_even_set_cut`):**
    Handles ALL even-centred SET cuts `IsEvenSETCut5_8 G W`:
    - `d >= 7` (`A3`): internal star deletion at a triangle vertex `z ∈ T` with `k_z >= 7`,
      leaving `H - z` connected (`SETCompCount H <= ι`), transferring `maxSepPackingWeight`
      unchanged, and paying `r = ceil(floor(k_z/2)/7)`.
    - `d <= 5` OR `|U| <= 2` (`P1/P2/P5` + multi-centre `d <= 5`): removes `W`, lifts at cost
      `(W.card + 1) / 2` via `lift_remove_set_cut_le5` / `lift_remove_set_cut_two_centres`,
      transfers `maxSepPackingWeight` via `maxSepPackingWeight_le_of_set_cut`, and drops
      `scoreLambda5_8` by at least `8 * ((W.card + 1) / 2) > 0`! -/
private lemma red_sep_even_set_cut {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G)
    {W : Finset V} (hcut : IsEvenSETCut5_8 G W) :
    ReductionLambda5_8 G := by
  obtain ⟨hSET, hW_act, hcut_spec, hcut_pos, hcut_shape⟩ := hcut
  let C := restrictGraph G W
  let S := W.filter fun v => ∃ u ∉ W, G.Adj v u
  let U := (Finset.univ : Finset V).filter fun u => u ∉ W ∧ ∃ v ∈ W, G.Adj v u
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  by_cases hd7 : 7 ≤ S.card
  · -- **Subcase `A3` (`7 <= S.card`):** internal high-degree star at `z ∈ evenActive C`!
    let T := evenActive C
    have hT3 : T.card = 3 := hSET.2.1
    have hT_sub_W : T ⊆ W := fun t ht => by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (mem_evenActive_iff_bs.mp ht).1
      exact ((mem_nbr C).mp hw).2.1
    have hT_nbr_W : ∀ t ∈ T, ∀ w : V, G.Adj t w → w ∈ W := fun t ht w htw => by
      by_contra hwW
      have hodd : (nbr C t).card % 2 = 1 := (hcut_spec t (hT_sub_W ht) w hwW htw).1
      have hev := (mem_evenActive_iff_bs.mp ht).2; omega
    have hT_nbr_eq : ∀ t ∈ T, nbr G t = nbr C t := fun t ht => by
      ext w; simp only [mem_nbr, C, restrictGraph]
      exact ⟨fun hG => ⟨hG, hT_sub_W ht, hT_nbr_W t ht w hG⟩, fun h => h.1⟩
    have hT_evG : ∀ t ∈ T, t ∈ evenActive G := fun t ht => by
      rw [mem_evenActive_iff_bs, hT_nbr_eq t ht]; exact mem_evenActive_iff_bs.mp ht
    have hS_evG : ∀ v ∈ S, v ∈ evenActive G := fun v hv => by
      obtain ⟨hvW, u0, hu0W, hvu0⟩ := mem_filter.mp hv
      have hnbr_v : nbr G v = insert u0 (nbr C v) := by
        ext w; simp only [mem_nbr, mem_insert, C, restrictGraph]
        constructor
        · intro hG; by_cases hwW : w ∈ W; exact Or.inr ⟨hG, hvW, hwW⟩
          exact Or.inl ((hcut_spec v hvW u0 hu0W hvu0).2.2 w hwW hG)
        · rintro (rfl | hC); exact hvu0; exact hC.1
      have hu0_not : u0 ∉ nbr C v := fun h => hu0W ((mem_nbr C).mp h).2.2
      have hoddC : (nbr C v).card % 2 = 1 := (hcut_spec v hvW u0 hu0W hvu0).1
      rw [mem_evenActive_iff_bs, hnbr_v, card_insert_of_notMem hu0_not]; omega
    have hdisj_TS : Disjoint T S := Finset.disjoint_left.mpr fun v hvT hvS => by
      obtain ⟨hvW, u0, hu0W, hvu0⟩ := mem_filter.mp hvS
      have h1 : (nbr C v).card % 2 = 1 := (hcut_spec v hvW u0 hu0W hvu0).1
      have h0 := (mem_evenActive_iff_bs.mp hvT).2; omega
    have hsum_ge20 : 20 ≤ ∑ t ∈ T, (evenNbr G t).card := by
      have hper_t : ∀ t ∈ T, 2 + (S.filter fun v => G.Adj t v).card ≤ (evenNbr G t).card := fun t ht => by
        have hsub : T.erase t ∪ (S.filter fun v => G.Adj t v) ⊆ evenNbr G t := fun w hw => by
          rcases mem_union.mp hw with h1 | h2
          · exact mem_evenNbr_iff_bs.mpr ⟨(hSET.2.2.1 t ht w (mem_of_mem_erase h1) (mem_erase.mp h1).1.symm).1,
              hT_evG w (mem_of_mem_erase h1)⟩
          · exact mem_evenNbr_iff_bs.mpr ⟨(mem_filter.mp h2).2, hS_evG w (mem_filter.mp h2).1⟩
        have hdisj_t : Disjoint (T.erase t) (S.filter fun v => G.Adj t v) :=
          hdisj_TS.mono (erase_subset t T) (filter_subset _ _)
        have hc := card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_t, card_erase_of_mem ht, hT3] at hc; omega
      have hdbl : ∑ t ∈ T, (S.filter fun v => G.Adj t v).card = ∑ v ∈ S, (T.filter fun t => G.Adj v t).card := by
        have h1 : ∀ t ∈ T, (S.filter fun v => G.Adj t v).card = ∑ v ∈ S, (if G.Adj t v then 1 else 0) :=
          fun t _ => by rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        have h2 : ∀ v ∈ S, (T.filter fun t => G.Adj v t).card = ∑ t ∈ T, (if G.Adj t v then 1 else 0) :=
          fun v _ => by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            refine Finset.sum_congr (by ext t; simp [adj_comm]) (fun _ _ => rfl)
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
      have hper_v : ∀ v ∈ S, 2 ≤ (T.filter fun t => G.Adj v t).card := fun v hv => by
        obtain ⟨hvW, u0, hu0W, hvu0⟩ := mem_filter.mp hv
        have h2 := hSET.2.2.2 v (hcut_spec v hvW u0 hu0W hvu0).1
        refine h2.trans (card_le_card fun t ht => ?_)
        obtain ⟨hvt, htT⟩ := mem_evenNbr_iff_bs.mp ht
        exact mem_filter.mpr ⟨htT, hvt.1⟩
      calc 20 ≤ 6 + 2 * S.card := by omega
        _ = (∑ _t ∈ T, 2) + ∑ _v ∈ S, 2 := by simp [hT3, mul_comm]
        _ ≤ (∑ _t ∈ T, 2) + ∑ v ∈ S, (T.filter fun t => G.Adj v t).card :=
            Nat.add_le_add_left (Finset.sum_le_sum hper_v) _
        _ = ∑ t ∈ T, (2 + (S.filter fun v => G.Adj t v).card) := by rw [← hdbl, Finset.sum_add_distrib]
        _ ≤ ∑ t ∈ T, (evenNbr G t).card := Finset.sum_le_sum hper_t
    have hex_z : ∃ z ∈ T, 7 ≤ (evenNbr G z).card := by
      by_contra hno; push Not at hno
      have hle18 : ∑ t ∈ T, (evenNbr G t).card ≤ 18 := by
        calc ∑ t ∈ T, (evenNbr G t).card ≤ ∑ _t ∈ T, 6 := Finset.sum_le_sum fun t ht => by have := hno t ht; omega
          _ = 18 := by simp [hT3]
      omega
    obtain ⟨z, hzT, hz7⟩ := hex_z
    let Z := evenNbr G z
    have hZ7 : 7 ≤ Z.card := hz7
    let H := deleteStar G z Z
    have hZsub : Z ⊆ nbr G z := filter_subset _ _
    have hzZ : z ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
    have hzE : z ∈ evenActive G := hT_evG z hzT
    have hZeven : ∀ w ∈ Z, 0 < (nbr G w).card ∧ (nbr G w).card % 2 = 0 :=
      fun w hw => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hw).2
    have hXodd : ∀ y ∈ nbr G z, y ∉ Z → (nbr G y).card % 2 = 1 := fun y hy hyZ => by
      have hpos : 0 < (nbr G y).card := card_pos.mpr ⟨z, (mem_nbr G).mpr ((mem_nbr G).mp hy).symm⟩
      by_contra hne; exact hyZ (mem_evenNbr_iff_bs.mpr ⟨(mem_nbr G).mp hy, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
    have hdegH : ∀ v : V, (nbr H v).card =
        if v = z then (nbr G z).card - Z.card else if v ∈ Z then (nbr G v).card - 1 else (nbr G v).card :=
      fun v => card_nbr_deleteStar hZsub v
    have hz_ev0 : evenNbr H z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
      obtain ⟨hzw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
      have hwZ : w ∉ Z := fun h => hzw.2 ⟨w, h, rfl⟩
      have hwz : w ≠ z := hzw.1.ne.symm
      have hoddG := hXodd w ((mem_nbr G).mpr hzw.1) hwZ
      have hevH := (mem_evenActive_iff_bs.mp hwE).2
      rw [hdegH w, if_neg hwz, if_neg hwZ] at hevH; omega
    -- Show `H - z` is connected: pick `a ∈ T.erase z`; every active `u ≠ z` reaches `a` in `H`!
    obtain ⟨a, ha_er⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hzT, hT3]; omega : 0 < (T.erase z).card)
    have haz : a ≠ z := (mem_erase.mp ha_er).1
    have haT : a ∈ T := mem_of_mem_erase ha_er
    have hH_adj_notz : ∀ u v : V, u ≠ z → v ≠ z → G.Adj u v → H.Adj u v := fun u v huz hvz hG =>
      ⟨hG, fun ⟨w, _, hEq⟩ => by rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact huz h1; exact hvz h2⟩
    have hW_reach_a : ∀ w ∈ W, w ≠ z → H.Reachable w a := fun w hwW hwz => by
      by_cases hwT : w ∈ T
      · by_cases hwa : w = a
        · rw [hwa]
        · exact (hH_adj_notz w a hwz haz (hSET.2.2.1 w hwT a haT hwa).1).reachable
      · have hposW : 0 < (nbr C w).card := (mem_filter.mp (hW_act w hwW)).2
        have hoddW : (nbr C w).card % 2 = 1 := by
          by_contra hne; exact hwT (mem_evenActive_iff_bs.mpr ⟨hposW, by omega⟩)
        have h2 : 2 ≤ (evenNbr C w).card := hSET.2.2.2 w hoddW
        have hsub_ev : evenNbr C w ⊆ T := fun t ht => (mem_evenNbr_iff_bs.mp ht).2
        have hpos_er : 0 < ((evenNbr C w).erase z).card := by
          by_cases hzm : z ∈ evenNbr C w
          · rw [card_erase_of_mem hzm]; omega
          · rw [Finset.erase_eq_of_notMem hzm]; omega
        obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos_er
        have htz : t ≠ z := (mem_erase.mp ht).1
        have hwtC : C.Adj w t := (mem_evenNbr_iff_bs.mp (mem_of_mem_erase ht)).1
        have htT : t ∈ T := (mem_evenNbr_iff_bs.mp (mem_of_mem_erase ht)).2
        have hwtH : H.Reachable w t := (hH_adj_notz w t hwz htz hwtC.1).reachable
        by_cases hta : t = a
        · exact hta ▸ hwtH
        · exact hwtH.trans (hH_adj_notz t a htz haz (hSET.2.2.1 t htT a haT hta).1).reachable
    have hwalk_reach_a : ∀ {y : V} (p : G.Walk y a), y ≠ z → H.Reachable y a := by
      suffices h : ∀ {y t : V} (p : G.Walk y t), t = a → y ≠ z → H.Reachable y a from fun {y} p => h p rfl
      intro y t p; induction p with
      | nil => intro ht _; subst ht; exact SimpleGraph.Reachable.refl _
      | @cons u v _ huv rest ih =>
        intro ht huz
        by_cases huW : u ∈ W
        · exact hW_reach_a u huW huz
        · have hvz : v ≠ z := fun h => huW (hT_nbr_W z hzT u (h ▸ huv.symm))
          exact (hH_adj_notz u v huz hvz huv).reachable.trans (ih ht hvz)
    have hall_reach_a : ∀ u ∈ active H, u ≠ z → H.Reachable u a := fun u hu huz => by
      have huG : u ∈ active G := by
        obtain ⟨w, hw⟩ := (mem_active_iff H).mp hu; exact (mem_active_iff G).mpr ⟨w, hw.1⟩
      have haG : a ∈ active G := by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (mem_evenActive_iff_bs.mp haT).1
        exact (mem_active_iff G).mpr ⟨w, ((mem_nbr C).mp hw).1⟩
      obtain ⟨p⟩ := hconn u huG a haG
      exact hwalk_reach_a p huz
    have hSH_le : SETCompCount H ≤ if (nbr G z).card = Z.card then 1 else 0 := by
      by_cases hdk : (nbr G z).card = Z.card
      · rw [if_pos hdk]
        have hhit : ∀ K : Finset V, IsSETComp5_8 H K → ∃ v ∈ ({a} : Finset V), v ∈ K := fun K hK => by
          obtain ⟨v0, hv0K⟩ := hK.1
          have hv0z : v0 ≠ z := fun h => by
            subst h; have := (mem_filter.mp (hK.2.2.1 v0 hv0K)).2; rw [hdegH v0, if_pos rfl, hdk, Nat.sub_self] at this; omega
          obtain ⟨p⟩ := hall_reach_a v0 (hK.2.2.1 v0 hv0K) hv0z
          exact ⟨a, mem_singleton_self a, walk_stays_in_closed_5_8 hK.2.1 p hv0K⟩
        exact (SETCompCount_le_card_hitting hhit).trans (by simp)
      · rw [if_neg hdk]
        rw [Nat.le_zero, SETCompCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro K hK
        have hSK := (mem_filter.mp hK).2
        have hleZ : Z.card ≤ (nbr G z).card := card_le_card hZsub
        have hz_pos : 0 < (nbr H z).card := by rw [hdegH z, if_pos rfl]; omega
        obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hz_pos
        have hzw0 : H.Adj z w0 := (mem_nbr H).mp hw0
        have hw0_act : w0 ∈ active H := (mem_active_iff H).mpr ⟨z, hzw0.symm⟩
        have hza : H.Reachable z a := hzw0.reachable.trans (hall_reach_a w0 hw0_act hzw0.ne.symm)
        obtain ⟨v0, hv0K⟩ := hSK.1
        have hv0z_reach : H.Reachable v0 z := by
          by_cases hv0z : v0 = z
          · rw [hv0z]
          · exact (hall_reach_a v0 (hSK.2.2.1 v0 hv0K) hv0z).trans hza.symm
        obtain ⟨p⟩ := hv0z_reach
        have hzK : z ∈ K := walk_stays_in_closed_5_8 hSK.2.1 p hv0K
        exact not_mem_isSETComp5_8_of_evenNbr_lt_two hSK (by rw [hz_ev0, card_empty]; omega) hzK
    have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
      refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) id Function.injective_id fun w hw h5 => ?_
      have hwz : w ≠ z := fun h => by subst h; rw [hz_ev0, card_empty] at h5; omega
      have hwZ : w ∉ Z := fun h => by
        have := (mem_evenActive_iff_bs.mp hw).2; rw [hdegH w, if_neg hwz, if_pos h] at this; have := hZeven w h; omega
      refine ⟨w, rfl, ?_⟩
      ext u; simp only [id, Finset.image_id, mem_nbr, H, deleteStar, deleteEdges, Set.mem_ofPred_eq]
      refine ⟨fun h => h.1, fun hG => ⟨hG, fun ⟨t, ht, hEq⟩ => ?_⟩⟩
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hwz h1; exact hwZ ht
    let r := (Z.card / 2 + 6) / 7
    have hr_pos : 1 ≤ r := by change 1 ≤ (Z.card / 2 + 6) / 7; omega
    have hscore_drop : scoreLambda5_8 H + 8 * r ≤ scoreLambda5_8 G := by
      have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
      rw [hSG0, Nat.cast_zero, add_zero] at h2
      let d_fn : V → ℤ := fun v => if v = z then xStarDelta5_8 (nbr G z).card Z.card else if v ∈ Z then 1 else 0
      have hd_sum : ∑ v : V, d_fn v = xStarDelta5_8 (nbr G z).card Z.card + (Z.card : ℤ) := by
        have hsp : ∑ v : V, d_fn v =
            (∑ v : V, if v = z then xStarDelta5_8 (nbr G z).card Z.card else 0) +
            (∑ v : V, if v ∈ Z then (1 : ℤ) else 0) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hvz : v = z; subst hvz; simp [d_fn, hzZ]; simp [d_fn, hvz]
        rw [hsp, Finset.sum_ite_eq' Finset.univ z, if_pos (mem_univ z),
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle : (∑ v : V, vWeight5_8 (nbr H v).card) + ∑ v : V, d_fn v ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [hdegH v]
        by_cases hvz : v = z
        · subst hvz; simp only [d_fn, ite_true]
          have hze := mem_evenActive_iff_bs.mp hzE
          have hkle : Z.card ≤ (nbr G v).card := card_le_card hZsub
          rw [vWeight5_8_even_pos hze.1 hze.2]; unfold xStarDelta5_8 vWeight5_8; split_ifs <;> omega
        · by_cases hvZ : v ∈ Z
          · simp only [d_fn, hvz, hvZ, ite_false, ite_true]
            exact le_of_eq (vWeight5_8_even_sub_one (hZeven v hvZ).1 (hZeven v hvZ).2)
          · simp only [d_fn, hvz, hvZ, ite_false, add_zero, le_refl]
      have harith : 8 * (r : ℤ) + (SETCompCount H : ℤ) ≤ xStarDelta5_8 (nbr G z).card Z.card + (Z.card : ℤ) := by
        have hr_def : r = (Z.card / 2 + 6) / 7 := rfl
        unfold xStarDelta5_8
        by_cases hdk : (nbr G z).card = Z.card
        · rw [if_pos hdk] at hSH_le ⊢; omega
        · rw [if_neg hdk] at hSH_le ⊢
          by_cases hodd : Z.card % 2 = 1
          · rw [if_pos hodd]; omega
          · rw [if_neg hodd]; omega
      omega
    exact ⟨V, inferInstance, H, r, Or.inl (by omega), hscore_drop, star_batch7_lift hZsub hZeven hXodd⟩
  · -- **Subcase `P1/P2/P5` + `d <= 5` (`S.card <= 6` and `U.card <= 2 ∨ S.card <= 5`):**
    have hS_le6 : S.card ≤ 6 := by omega
    have hU2_or_S5 : U.card ≤ 2 ∨ S.card ≤ 5 := by
      rcases hcut_shape with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hd7 h).elim
    let H := restrictGraph G Wᶜ
    have hlift : Lift H G ((W.card + 1) / 2) := by
      rcases hU2_or_S5 with hU2 | hS5
      · exact lift_remove_set_cut_two_centres hSET hW_act
          (fun v hv u1 hu1 hadj => ⟨(hcut_spec v hv u1 hu1 hadj).1, (hcut_spec v hv u1 hu1 hadj).2.2⟩)
          hcut_pos hS_le6 hU2
      · exact lift_remove_set_cut_le5 hSET hW_act
          (fun v hv u1 hu1 hadj => ⟨(hcut_spec v hv u1 hu1 hadj).1, (hcut_spec v hv u1 hu1 hadj).2.2⟩)
          hcut_pos hS5
    have hU_evenG : ∀ u ∈ U, u ∈ evenActive G := fun u hu => by
      obtain ⟨_, huW, v, hvW, hvu⟩ := mem_filter.mp hu
      exact (hcut_spec v hvW u huW hvu).2.1
    let kU : V → ℕ := fun u => ((nbr G u).filter fun v => v ∈ W).card
    have hkU_pos : ∀ u ∈ U, 1 ≤ kU u := fun u hu => by
      obtain ⟨_, _, v, hvW, hvu⟩ := mem_filter.mp hu
      exact Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨(mem_nbr G).mpr hvu.symm, hvW⟩⟩
    have hkU_sum : ∑ u ∈ U, kU u = S.card := by
      have h1 : ∑ u ∈ U, kU u = ∑ u ∈ U, ∑ v ∈ W, (if G.Adj v u then 1 else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold kU; rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v; simp [mem_nbr, adj_comm, and_comm]
      rw [h1, Finset.sum_comm]
      have h2 : ∀ v ∈ W, (∑ u ∈ U, if G.Adj v u then 1 else 0) = if v ∈ S then 1 else 0 := fun v hv => by
        by_cases hvS : v ∈ S
        · rw [if_pos hvS]
          obtain ⟨_, u0, hu0W, hvu0⟩ := mem_filter.mp hvS
          have hu0U : u0 ∈ U := mem_filter.mpr ⟨mem_univ u0, hu0W, v, hv, hvu0⟩
          rw [Finset.sum_eq_single u0]
          · rw [if_pos hvu0]
          · intro u hu hne; rw [if_neg]; intro hvu
            exact hne ((hcut_spec v hv u0 hu0W hvu0).2.2 u (mem_filter.mp hu).2.1 hvu)
          · intro h; exact (h hu0U).elim
        · rw [if_neg hvS]; refine Finset.sum_eq_zero fun u hu => ?_
          rw [if_neg]; intro hvu; exact hvS (mem_filter.mpr ⟨hv, u, (mem_filter.mp hu).2.1, hvu⟩)
      rw [Finset.sum_congr rfl h2, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (filter_subset _ _),
        Finset.sum_const, smul_eq_mul, mul_one]
    have hdegH_W : ∀ v ∈ W, (nbr H v).card = 0 := fun v hv => by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
      exact (mem_compl.mp ((mem_nbr H).mp hw).2.1) hv
    have hdegH_out : ∀ u ∉ W, (nbr H u).card = (nbr G u).card - kU u := fun u huW => by
      have hEq : nbr H u = nbr G u \ (nbr G u).filter (· ∈ W) := by
        ext w; simp only [H, restrictGraph, mem_nbr, mem_sdiff, mem_filter, mem_compl]
        exact ⟨fun ⟨hG, _, hwW⟩ => ⟨hG, fun ⟨_, hw⟩ => hwW hw⟩, fun ⟨hG, hno⟩ => ⟨hG, huW, fun hw => hno ⟨hG, hw⟩⟩⟩
      rw [hEq, Finset.card_sdiff_of_subset (filter_subset _ _)]
    have hkU_zero_notU : ∀ u ∉ W, u ∉ U → kU u = 0 := fun u huW huU => by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨huv, hvW⟩ := mem_filter.mp hv
      exact huU (mem_filter.mpr ⟨mem_univ u, huW, v, hvW, ((mem_nbr G).mp huv).symm⟩)
    -- Every SET component of `H` hits `U_act = U.filter (fun u => 0 < (nbr H u).card)`!
    let U_act := U.filter fun u => 0 < (nbr H u).card
    have hSH_le : SETCompCount H ≤ U_act.card := by
      refine SETCompCount_le_card_hitting fun K hK => ?_
      by_contra hno; push Not at hno
      obtain ⟨v0, hv0K⟩ := hK.1
      have hK_notW : ∀ u ∈ K, u ∉ W := fun u huK huW => by
        have := (mem_filter.mp (hK.2.2.1 u huK)).2; rw [hdegH_W u huW] at this; omega
      have hK_closedG : ∀ u ∈ K, ∀ w, G.Adj u w → w ∈ K := fun u huK w huw => by
        have huW : u ∉ W := hK_notW u huK
        have hwW : w ∉ W := fun hwW =>
          hno u (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ u, huW, w, hwW, huw.symm⟩,
            (mem_filter.mp (hK.2.2.1 u huK)).2⟩) huK
        exact hK.2.1 u huK w ⟨huw, mem_compl.mpr huW, mem_compl.mpr hwW⟩
      have hv0_actG : v0 ∈ active G := by
        obtain ⟨w, hw⟩ := (mem_active_iff H).mp (hK.2.2.1 v0 hv0K); exact (mem_active_iff G).mpr ⟨w, hw.1⟩
      have hactG_eq : active G = K := by
        ext w; constructor
        · intro hw; obtain ⟨p⟩ := hconn v0 hv0_actG w hw; exact walk_stays_in_closed_5_8 hK_closedG p hv0K
        · intro hwK; obtain ⟨z, hz⟩ := (mem_active_iff H).mp (hK.2.2.1 w hwK); exact (mem_active_iff G).mpr ⟨z, hz.1⟩
      have hEqG : restrictGraph H K = G := by
        ext a b; constructor
        · exact fun h => h.1.1
        · intro hG
          have haK : a ∈ K := hactG_eq ▸ (mem_active_iff G).mpr ⟨b, hG⟩
          have hbK : b ∈ K := hactG_eq ▸ (mem_active_iff G).mpr ⟨a, hG.symm⟩
          exact ⟨⟨hG, mem_compl.mpr (hK_notW a haK), mem_compl.mpr (hK_notW b hbK)⟩, haK, hbK⟩
      exact hnoSET (hEqG ▸ hK.2.2.2)
    -- Packing transfer via Transfer 2 (`maxSepPackingWeight_le_of_set_cut`)!
    have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
      refine maxSepPackingWeight_le_of_set_cut (G := G) (W := W)
        (fun w hw u1 hu1 u2 hu2 h1 h2 => ((hcut_spec w hw u1 hu1 h1).2.2 u2 hu2 h2).symm)
        (fun u huW huEH => ?_)
      by_cases huU : u ∈ U
      · exact hU_evenG u huU
      · have hd : (nbr H u).card = (nbr G u).card := by rw [hdegH_out u huW, hkU_zero_notU u huW huU, Nat.sub_zero]
        exact mem_evenActive_iff_bs.mpr (hd ▸ mem_evenActive_iff_bs.mp huEH)
    -- Exact `vWeight5_8` sum on `W` (`4 * W.card + 3 + S.card`)!
    have hW_sum : ∑ v ∈ W, vWeight5_8 (nbr G v).card = 4 * (W.card : ℤ) + 3 + (S.card : ℤ) := by
      let E_C := evenActive C
      have hEC_sub : E_C ⊆ W := fun v hv => by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (mem_evenActive_iff_bs.mp hv).1; exact ((mem_nbr C).mp hw).2.1
      have hEC_3 : E_C.card = 3 := hSET.2.1
      have hdisj_ES : Disjoint E_C S := Finset.disjoint_left.mpr fun v hvE hvS => by
        obtain ⟨hvW, u, huW, hvu⟩ := mem_filter.mp hvS
        have h1 : (nbr C v).card % 2 = 1 := (hcut_spec v hvW u huW hvu).1
        have h0 := (mem_evenActive_iff_bs.mp hvE).2; omega
      have hv_val : ∀ v ∈ W, vWeight5_8 (nbr G v).card = 4 + (if v ∈ E_C ∪ S then 1 else 0) := fun v hvW => by
        by_cases hvS : v ∈ S
        · obtain ⟨_, u0, hu0W, hvu0⟩ := mem_filter.mp hvS
          have hEq_n : nbr G v = insert u0 (nbr C v) := by
            ext w; simp only [mem_nbr, mem_insert, C, restrictGraph]
            constructor
            · intro hG; by_cases hwW : w ∈ W; exact Or.inr ⟨hG, hvW, hwW⟩
              exact Or.inl ((hcut_spec v hvW u0 hu0W hvu0).2.2 w hwW hG)
            · rintro (rfl | hC); exact hvu0; exact hC.1
          have hu0_not : u0 ∉ nbr C v := fun h => hu0W ((mem_nbr C).mp h).2.2
          have hdeg : (nbr G v).card = (nbr C v).card + 1 := by rw [hEq_n, card_insert_of_notMem hu0_not]
          have hodd : (nbr C v).card % 2 = 1 := (hcut_spec v hvW u0 hu0W hvu0).1
          rw [if_pos (mem_union_right _ hvS), vWeight5_8_even_pos (by omega) (by omega)]; norm_num
        · have hEq_n : nbr G v = nbr C v := by
            ext w; simp only [mem_nbr, C, restrictGraph]
            exact ⟨fun hG => ⟨hG, hvW, by by_contra hwW; exact hvS (mem_filter.mpr ⟨hvW, w, hwW, hG⟩)⟩, fun h => h.1⟩
          have hpos : 0 < (nbr C v).card := (mem_filter.mp (hW_act v hvW)).2
          by_cases hvE : v ∈ E_C
          · rw [if_pos (mem_union_left _ hvE), hEq_n, vWeight5_8_even_pos hpos (mem_evenActive_iff_bs.mp hvE).2]; norm_num
          · have hodd : (nbr C v).card % 2 = 1 := by by_contra h; exact hvE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
            rw [if_neg (by simp [hvE, hvS]), hEq_n, vWeight5_8_odd hodd]; norm_num
      rw [Finset.sum_congr rfl hv_val, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.union_subset hEC_sub (filter_subset _ _)),
        Finset.sum_const, nsmul_eq_mul, Finset.card_union_of_disjoint hdisj_ES, hEC_3]
      push_cast; ring
    have hU_drop : (U.card : ℤ) + (U_act.card : ℤ) + ∑ u ∈ U, vWeight5_8 (nbr H u).card ≤
        (S.card : ℤ) + ∑ u ∈ U, vWeight5_8 (nbr G u).card := by
      have hS_eq : (S.card : ℤ) = ∑ u ∈ U, (kU u : ℤ) := by rw [← hkU_sum, Nat.cast_sum]
      have hUact_eq : (U_act.card : ℤ) = ∑ u ∈ U, (if 0 < (nbr H u).card then (1 : ℤ) else 0) := by
        rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
      have hU_eq : (U.card : ℤ) = ∑ _u ∈ U, (1 : ℤ) := by simp
      rw [hS_eq, hUact_eq, hU_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u hu => ?_
      have huW : u ∉ W := (mem_filter.mp hu).2.1
      have huEG := mem_evenActive_iff_bs.mp (hU_evenG u hu)
      have hku1 := hkU_pos u hu
      have hdH := hdegH_out u huW
      rw [vWeight5_8_even_pos huEG.1 huEG.2]
      by_cases h0 : (nbr H u).card = 0
      · rw [if_neg (by omega), h0, vWeight5_8_zero]; omega
      · rw [if_pos (by omega)]
        by_cases hevH : (nbr H u).card % 2 = 0
        · have hku2 : 2 ≤ kU u := by omega
          rw [vWeight5_8_even_pos (by omega) hevH]; omega
        · rw [vWeight5_8_odd (by omega)]; omega
    have hU_pos : 1 ≤ U.card := by
      obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by change 1 ≤ S.card at hcut_pos; omega : 0 < S.card)
      obtain ⟨hv0W, u0, hu0W, hv0u0⟩ := mem_filter.mp hv0
      exact Finset.card_pos.mpr ⟨u0, mem_filter.mpr ⟨mem_univ u0, hu0W, v0, hv0W, hv0u0⟩⟩
    have hW_odd : W.card % 2 = 1 := by
      have hact_eq : active C = W := by
        ext v; exact ⟨fun hv => by obtain ⟨w, hw⟩ := (mem_active_iff C).mp hv; exact hw.2.1, fun hv => hW_act v hv⟩
      have := isSET_nonIsolatedCount_odd hSET; unfold NonIsolatedCount at this; rw [hact_eq] at this; exact this.2
    have hW_pos : 1 ≤ W.card := by omega
    have hdisj_WU : Disjoint W U := Finset.disjoint_left.mpr fun v hvW hvU => (mem_filter.mp hvU).2.1 hvW
    have hdiff_v : (∑ v : V, vWeight5_8 (nbr H v).card) + (4 * (W.card : ℤ) + 3 + (S.card : ℤ)) +
        (∑ u ∈ U, (vWeight5_8 (nbr G u).card - vWeight5_8 (nbr H u).card)) = ∑ v : V, vWeight5_8 (nbr G v).card := by
      have huniv : (Finset.univ : Finset V) = W ∪ (U ∪ (Wᶜ \ U)) := by
        ext v; simp only [mem_univ, mem_union, mem_sdiff, mem_compl, true_iff]
        by_cases h1 : v ∈ W; exact Or.inl h1; by_cases h2 : v ∈ U; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr ⟨h1, h2⟩)
      have hd1 : Disjoint W (U ∪ (Wᶜ \ U)) := Finset.disjoint_union_right.mpr
        ⟨hdisj_WU, Finset.disjoint_left.mpr fun v hv h => (mem_compl.mp (mem_sdiff.mp h).1) hv⟩
      have hd2 : Disjoint U (Wᶜ \ U) := disjoint_sdiff_self_right
      have hH_W0 : ∑ v ∈ W, vWeight5_8 (nbr H v).card = 0 := Finset.sum_eq_zero fun v hv => by rw [hdegH_W v hv, vWeight5_8_zero]
      have hH_rest : ∑ v ∈ Wᶜ \ U, vWeight5_8 (nbr H v).card = ∑ v ∈ Wᶜ \ U, vWeight5_8 (nbr G v).card :=
        Finset.sum_congr rfl fun v hv => by
          rw [hdegH_out v (mem_compl.mp (mem_sdiff.mp hv).1),
            hkU_zero_notU v (mem_compl.mp (mem_sdiff.mp hv).1) (mem_sdiff.mp hv).2, Nat.sub_zero]
      conv_lhs => rw [huniv, Finset.sum_union hd1, Finset.sum_union hd2, hH_W0, hH_rest]
      conv_rhs => rw [huniv, Finset.sum_union hd1, Finset.sum_union hd2, hW_sum]
      rw [Finset.sum_sub_distrib]; ring
    have hscore_drop : scoreLambda5_8 H + 8 * ((W.card + 1) / 2) ≤ scoreLambda5_8 G := by
      have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
      rw [hSG0, Nat.cast_zero, add_zero] at h2
      rw [Finset.sum_sub_distrib] at hdiff_v
      have hSH_z : (SETCompCount H : ℤ) ≤ (U_act.card : ℤ) := by exact_mod_cast hSH_le
      have hWH_z : (maxSepPackingWeight H : ℤ) ≤ (maxSepPackingWeight G : ℤ) := by exact_mod_cast hWH_le
      have hcost_eq : 8 * (((W.card + 1) / 2 : ℕ) : ℤ) = 4 * (W.card : ℤ) + 4 := by omega
      omega
    exact ⟨V, inferInstance, H, (W.card + 1) / 2, Or.inl (by omega), hscore_drop, hlift⟩

/-- **Local Reduction 1 (`red_sep_star_even`):**
    Even star deletion `H = deleteStar G x (evenNbr G x)` at an even centre `x`.
    Handles `k >= 7`, `k = 1`, pure `d = k = 4`, and pure `d = k = 6` in one shot! -/
private lemma red_sep_star_even {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoEvenSETCut5_8 G)
    {x : V} (hxE : x ∈ evenActive G) (hZpos : 1 ≤ (evenNbr G x).card)
    (hdrop : 8 * ((((evenNbr G x).card / 2 + 6) / 7 : ℕ) : ℤ) ≤
      xStarDelta5_8 (nbr G x).card (evenNbr G x).card + ((evenNbr G x).card : ℤ))
    (hpos : 0 < xStarDelta5_8 (nbr G x).card (evenNbr G x).card + ((evenNbr G x).card : ℤ)) :
    ReductionLambda5_8 G := by
  let Z := evenNbr G x
  let H := deleteStar G x Z
  have hZsub : Z ⊆ nbr G x := filter_subset _ _
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2
  have hXodd : ∀ y ∈ nbr G x, y ∉ Z → (nbr G y).card % 2 = 1 := fun y hy hyZ => by
    have hpos_y : 0 < (nbr G y).card := card_pos.mpr ⟨x, (mem_nbr G).mpr ((mem_nbr G).mp hy).symm⟩
    by_contra hne; exact hyZ (mem_evenNbr_iff_bs.mpr ⟨(mem_nbr G).mp hy, mem_evenActive_iff_bs.mpr ⟨hpos_y, by omega⟩⟩)
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then (nbr G x).card - Z.card else if v ∈ Z then (nbr G v).card - 1 else (nbr G v).card :=
    fun v => card_nbr_deleteStar hZsub v
  have hx_ev0 : evenNbr H x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hxw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    have hwZ : w ∉ Z := fun h => hxw.2 ⟨w, h, rfl⟩
    have hwx : w ≠ x := hxw.1.ne.symm
    have hoddG := hXodd w ((mem_nbr G).mpr hxw.1) hwZ
    have hevH := (mem_evenActive_iff_bs.mp hwE).2
    rw [hdegH w, if_neg hwx, if_neg hwZ] at hevH; omega
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  have hSH0 : SETCompCount H = 0 := by
    refine SETCompCount_zero_of_even_cut hconn hnoSET hnocut id Function.injective_id {x}
      (fun C hC => Finset.disjoint_singleton_right.mpr
        (not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hx_ev0, card_empty]; omega)))
      (fun t _ => ⟨t, rfl⟩)
      (fun u v hu hv => by
        simp only [mem_singleton] at hu hv
        refine ⟨fun h => h.1, fun hG => ⟨hG, fun ⟨z, _, hEq⟩ => ?_⟩⟩
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu h1; exact hv h2)
      (fun v hv u1 hu1 hG hnotH => by
        obtain rfl : x = u1 := by simpa [eq_comm] using hu1
        have hvx : v ≠ x := by simpa using hv
        have hvZ : v ∈ Z := by
          by_contra hnot; exact hnotH ⟨hG, fun ⟨z, hz, hEq⟩ => by
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hvx h1; exact hnot hz⟩
        refine ⟨by dsimp only [id]; rw [hdegH v, if_neg hvx, if_pos hvZ]; have := hZeven v hvZ; omega, hxE,
          fun u2 hu2 _ _ => by simpa using hu2⟩)
      (fun W0 _ _ hbad _ => Or.inl (by
        have hsub : (Finset.univ.filter fun u => u ∉ W0 ∧ ∃ v ∈ W0, G.Adj v u) ⊆ {x} := fun u hu => by
          obtain ⟨_, huW0, v, hvW0, hvu⟩ := mem_filter.mp hu; exact hbad v hvW0 u huW0 hvu
        exact (card_le_card hsub).trans (by simp)))
  have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
    refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) id Function.injective_id fun w hw h5 => ?_
    have hwx : w ≠ x := fun h => by subst h; rw [hx_ev0, card_empty] at h5; omega
    have hwZ : w ∉ Z := fun h => by
      have := (mem_evenActive_iff_bs.mp hw).2; rw [hdegH w, if_neg hwx, if_pos h] at this; have := hZeven w h; omega
    refine ⟨w, rfl, ?_⟩
    ext u; simp only [id, Finset.image_id, mem_nbr, H, deleteStar, deleteEdges, Set.mem_ofPred_eq]
    refine ⟨fun h => h.1, fun hG => ⟨hG, fun ⟨t, ht, hEq⟩ => ?_⟩⟩
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hwx h1; exact hwZ ht
  have hv_drop : (∑ v : V, vWeight5_8 (nbr H v).card) +
      (xStarDelta5_8 (nbr G x).card Z.card + (Z.card : ℤ)) ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
    let d_fn : V → ℤ := fun v => if v = x then xStarDelta5_8 (nbr G x).card Z.card else if v ∈ Z then 1 else 0
    have hd_sum : ∑ v : V, d_fn v = xStarDelta5_8 (nbr G x).card Z.card + (Z.card : ℤ) := by
      have hsp : ∑ v : V, d_fn v =
          (∑ v : V, if v = x then xStarDelta5_8 (nbr G x).card Z.card else 0) +
          (∑ v : V, if v ∈ Z then (1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvx : v = x; subst hvx; simp [d_fn, hxZ]; simp [d_fn, hvx]
      rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hd_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hdegH v]
    by_cases hvx : v = x
    · subst hvx; simp only [d_fn, ite_true]
      have hx_ev := mem_evenActive_iff_bs.mp hxE
      have hkle : Z.card ≤ (nbr G v).card := card_le_card hZsub
      rw [vWeight5_8_even_pos hx_ev.1 hx_ev.2]; unfold xStarDelta5_8 vWeight5_8; split_ifs <;> omega
    · by_cases hvZ : v ∈ Z
      · simp only [d_fn, hvx, hvZ, ite_false, ite_true]
        exact le_of_eq (vWeight5_8_even_sub_one (hZeven v hvZ).1 (hZeven v hvZ).2)
      · simp only [d_fn, hvx, hvZ, ite_false, add_zero, le_refl]
  have hscore1 := scoreLambda5_8_eq_vWeight H; have hscore2 := scoreLambda5_8_eq_vWeight G
  rw [hSH0, Nat.cast_zero, add_zero] at hscore1; rw [hSG0, Nat.cast_zero, add_zero] at hscore2
  change 8 * (((Z.card / 2 + 6) / 7 : ℕ) : ℤ) ≤ xStarDelta5_8 (nbr G x).card Z.card + (Z.card : ℤ) at hdrop
  change 0 < xStarDelta5_8 (nbr G x).card Z.card + (Z.card : ℤ) at hpos
  exact ⟨V, inferInstance, H, (Z.card / 2 + 6) / 7, Or.inl (by omega), by omega,
    star_batch7_lift hZsub hZeven hXodd⟩

/-- **Local Reduction 2 (`red_sep_F_unaug`):**
    Unaugmented `(F)` crossing reduction at `k_x = 5` (cost `0`, drop `+6 > 0`)! -/
private lemma red_sep_F_unaug {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoEvenSETCut5_8 G)
    {x : V} (hxE : x ∈ evenActive G) (hx5 : (evenNbr G x).card = 5)
    (hcross : CrossingTest G (evenNbr G x) (fun z => (evenNbr G z).erase x)) :
    ReductionLambda5_8 G := by
  let Z := evenNbr G x
  let H := deleteStar G x Z
  have hZsub : Z ⊆ nbr G x := filter_subset _ _
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then (nbr G x).card - 5 else if v ∈ Z then (nbr G v).card - 1 else (nbr G v).card :=
    fun v => by rw [card_nbr_deleteStar hZsub v, hx5]
  have hx_ev0 : evenNbr H x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hxw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    have hwZ : w ∉ Z := fun h => hxw.2 ⟨w, h, rfl⟩
    have hwx : w ≠ x := hxw.1.ne.symm
    have hevH := (mem_evenActive_iff_bs.mp hwE).2
    rw [hdegH w, if_neg hwx, if_neg hwZ] at hevH
    exact hwZ (mem_evenNbr_iff_bs.mpr ⟨hxw.1, mem_evenActive_iff_bs.mpr ⟨card_pos.mpr ⟨x, (mem_nbr G).mpr hxw.1.symm⟩, hevH⟩⟩)
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  have hSH0 : SETCompCount H = 0 := by
    refine SETCompCount_zero_of_even_cut hconn hnoSET hnocut id Function.injective_id {x}
      (fun C hC => Finset.disjoint_singleton_right.mpr
        (not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hx_ev0, card_empty]; omega)))
      (fun t _ => ⟨t, rfl⟩)
      (fun u v hu hv => by
        simp only [mem_singleton] at hu hv
        refine ⟨fun h => h.1, fun hG => ⟨hG, fun ⟨z, _, hEq⟩ => ?_⟩⟩
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu h1; exact hv h2)
      (fun v hv u1 hu1 hG hnotH => by
        obtain rfl : x = u1 := by simpa [eq_comm] using hu1
        have hvx : v ≠ x := by simpa using hv
        have hvZ : v ∈ Z := by
          by_contra hnot; exact hnotH ⟨hG, fun ⟨z, hz, hEq⟩ => by
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hvx h1; exact hnot hz⟩
        refine ⟨by dsimp only [id]; rw [hdegH v, if_neg hvx, if_pos hvZ]; have := hZeven v hvZ; omega, hxE,
          fun u2 hu2 _ _ => by simpa using hu2⟩)
      (fun W0 _ _ hbad _ => Or.inl (by
        have hsub : (Finset.univ.filter fun u => u ∉ W0 ∧ ∃ v ∈ W0, G.Adj v u) ⊆ {x} := fun u hu => by
          obtain ⟨_, huW0, v, hvW0, hvu⟩ := mem_filter.mp hu; exact hbad v hvW0 u huW0 hvu
        exact (card_le_card hsub).trans (by simp)))
  have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
    refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) id Function.injective_id fun w hw h5 => ?_
    have hwx : w ≠ x := fun h => by subst h; rw [hx_ev0, card_empty] at h5; omega
    have hwZ : w ∉ Z := fun h => by
      have := (mem_evenActive_iff_bs.mp hw).2; rw [hdegH w, if_neg hwx, if_pos h] at this; have := hZeven w h; omega
    refine ⟨w, rfl, ?_⟩
    ext u; simp only [id, Finset.image_id, mem_nbr, H, deleteStar, deleteEdges, Set.mem_ofPred_eq]
    refine ⟨fun h => h.1, fun hG => ⟨hG, fun ⟨t, ht, hEq⟩ => ?_⟩⟩
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hwx h1; exact hwZ ht
  have hv_drop : (∑ v : V, vWeight5_8 (nbr H v).card) + 6 ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
    let d_fn : V → ℤ := fun v => if v = x ∨ v ∈ Z then 1 else 0
    have hd_sum : ∑ v : V, d_fn v = 6 := by
      have hU : (Finset.univ.filter fun v : V => v = x ∨ v ∈ Z) = insert x Z := by ext v; simp
      calc ∑ v : V, d_fn v = ∑ _v ∈ Finset.univ.filter (fun v : V => v = x ∨ v ∈ Z), (1 : ℤ) := by rw [Finset.sum_filter]
        _ = 6 := by rw [hU, Finset.sum_const, nsmul_eq_mul, card_insert_of_notMem hxZ, hx5]; norm_num
    rw [← hd_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hdegH v]
    by_cases hvx : v = x
    · subst hvx; simp only [d_fn, true_or, ite_true]
      have hx_ev := mem_evenActive_iff_bs.mp hxE
      have h5 : 5 ≤ (nbr G v).card := hx5 ▸ card_le_card hZsub
      rw [vWeight5_8_even_pos hx_ev.1 hx_ev.2, vWeight5_8_odd (by omega)]; norm_num
    · by_cases hvZ : v ∈ Z
      · simp only [d_fn, hvx, hvZ, or_true, ite_false, ite_true]
        exact le_of_eq (vWeight5_8_even_sub_one (hZeven v hvZ).1 (hZeven v hvZ).2)
      · simp only [d_fn, hvx, hvZ, or_self, ite_false, add_zero, le_refl]
  have hscore1 := scoreLambda5_8_eq_vWeight H; have hscore2 := scoreLambda5_8_eq_vWeight G
  rw [hSH0, Nat.cast_zero, add_zero] at hscore1; rw [hSG0, Nat.cast_zero, add_zero] at hscore2
  refine ⟨V, inferInstance, H, 0, Or.inl (by omega), by omega, fun P0 hP0 => ?_⟩
  have hfresh : FreshStar H x Z := ⟨hxZ, fun z hz h => h.2 ⟨z, hz, rfl⟩⟩
  have hx_odd : (nbr H x).card % 2 = 1 := by
    rw [hdegH x, if_pos rfl]; have := mem_evenActive_iff_bs.mp hxE; have : 5 ≤ (nbr G x).card := hx5 ▸ card_le_card hZsub; omega
  have hends : ∀ u ∈ nbr H x ∪ Z, 0 < ends P0 u := fun u hu => by
    apply deg_odd_imp_ends_pos hP0
    rcases mem_union.mp hu with h1 | h2
    · have hxu := (mem_nbr H).mp h1
      have huZ : u ∉ Z := fun h => hxu.2 ⟨u, h, rfl⟩
      rw [hdegH u, if_neg hxu.1.ne.symm, if_neg huZ]
      have hpos : 0 < (nbr G u).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hxu.1.symm⟩
      by_contra hne; exact huZ (mem_evenNbr_iff_bs.mpr ⟨hxu.1, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
    · rw [hdegH u, if_neg (fun h : u = x => hxZ (h ▸ h2)), if_pos h2]; have := hZeven u h2; omega
  have hB_cov : ∀ u ∈ Z, ∀ t, H.Adj u t → (ends P0 t = 0 ∨ t ∈ Z) → t ∈ (evenNbr G u).erase x := by
    intro u hu t hut ht
    have htx : t ≠ x := fun h => hut.2 ⟨u, hu, h ▸ Sym2.eq_swap⟩
    refine mem_erase.mpr ⟨htx, mem_evenNbr_iff_bs.mpr ⟨hut.1, ?_⟩⟩
    rcases ht with h0 | htZ
    · by_cases htZ : t ∈ Z
      · exact (mem_evenNbr_iff_bs.mp htZ).2
      · have hm := mixed_degree_eq ((pathDecomposition_iff_mixed_nil H P0).mp hP0) t
        rw [hdegH t, if_neg htx, if_neg htZ, h0] at hm
        exact mem_evenActive_iff_bs.mpr ⟨card_pos.mpr ⟨u, (mem_nbr G).mpr hut.1.symm⟩, by omega⟩
    · exact (mem_evenNbr_iff_bs.mp htZ).2
  have hcrossH : ∀ u1 u2 v1 v2 : V, u1 ∈ Z → u2 ∈ Z → v1 ∈ Z → v2 ∈ Z →
      u1 ≠ u2 → u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 → v1 ≠ v2 →
      ∃ a b : V, ((a ∈ ({u1, u2} : Finset V) ∧ b ∈ ({v1, v2} : Finset V)) ∨
         (a ∈ ({v1, v2} : Finset V) ∧ b ∈ ({u1, u2} : Finset V))) ∧
        ((evenNbr G a).erase x).card ≤ 3 + (if H.Adj a b then 1 else 0) ∧
        ((evenNbr G b).erase x).card ≤ 2 + (if H.Adj a b then 1 else 0) := by
    intro u1 u2 v1 v2 hu1 hu2 hv1 hv2 h1 h2 h3 h4 h5 h6
    obtain ⟨a, b, hside, hBa, hBb⟩ := hcross u1 u2 v1 v2 hu1 hu2 hv1 hv2 h1 h2 h3 h4 h5 h6
    have hax : a ≠ x := by
      rcases hside with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases mem_insert.mp ha with rfl | h'
      · exact fun h => hxZ (h ▸ hu1)
      · rw [mem_singleton.mp h']; exact fun h => hxZ (h ▸ hu2)
      · exact fun h => hxZ (h ▸ hv1)
      · rw [mem_singleton.mp h']; exact fun h => hxZ (h ▸ hv2)
    have hbx : b ≠ x := by
      rcases hside with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rcases mem_insert.mp hb with rfl | h'
      · exact fun h => hxZ (h ▸ hv1)
      · rw [mem_singleton.mp h']; exact fun h => hxZ (h ▸ hv2)
      · exact fun h => hxZ (h ▸ hu1)
      · rw [mem_singleton.mp h']; exact fun h => hxZ (h ▸ hu2)
    have hiff : H.Adj a b ↔ G.Adj a b := ⟨fun h => h.1, fun h => ⟨h, fun ⟨z, _, hEq⟩ => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h', _⟩ | ⟨_, h'⟩; exact hax h'; exact hbx h'⟩⟩
    exact ⟨a, b, hside, by rwa [if_congr hiff rfl rfl], by rwa [if_congr hiff rfl rfl]⟩
  obtain ⟨P, hP, hPlen⟩ := restore_five_crossing hP0 hfresh hx5 (deg_odd_imp_ends_pos hP0 hx_odd) hends hB_cov hcrossH
  rw [addStar_deleteStar_eq hZsub] at hP
  exact ⟨P, hP, by omega⟩

/-- **Local Reduction 3 (`red_sep_R9`):**
    Adjacent even pair `R9Pair G x y` (`|D| >= 8`, cost `1`, drop `>= 8`)! -/
private lemma red_sep_R9 {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoEvenSETCut5_8 G)
    (hmax6 : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 6)
    {x y : V} (hR9 : R9Pair G x y) :
    ReductionLambda5_8 G := by
  obtain ⟨hxE, hyE, hxy, hD8⟩ := hR9
  let X := (evenNbr G x).erase y
  let Y := ((evenNbr G y) \ evenNbr G x).erase x
  let H := deleteEdges (deleteStar (deleteStar G y Y) x X) {s(x, y)}
  have hy_Ax : y ∈ evenNbr G x := mem_evenNbr_iff_bs.mpr ⟨hxy, hyE⟩
  have hx_Ay : x ∈ evenNbr G y := mem_evenNbr_iff_bs.mpr ⟨hxy.symm, hxE⟩
  have hx_not_Ax : x ∉ evenNbr G x := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hy_not_Ay : y ∉ evenNbr G y := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hXc : X.card = (evenNbr G x).card - 1 := card_erase_of_mem hy_Ax
  have hYc : Y.card = (evenNbr G y).card - (evenNbr G x ∩ evenNbr G y).card - 1 := by
    have hx_in : x ∈ evenNbr G y \ evenNbr G x := mem_sdiff.mpr ⟨hx_Ay, hx_not_Ax⟩
    rw [card_erase_of_mem hx_in, Finset.card_sdiff]
  have hxX : x ∉ X := fun h => hx_not_Ax (mem_of_mem_erase h)
  have hyX : y ∉ X := notMem_erase y _
  have hxY : x ∉ Y := notMem_erase x _
  have hyY : y ∉ Y := fun h => hy_not_Ay (mem_sdiff.mp (mem_of_mem_erase h)).1
  have hdisjXY : Disjoint X Y := Finset.disjoint_left.mpr fun z hzX hzY =>
    (mem_sdiff.mp (mem_of_mem_erase hzY)).2 (mem_of_mem_erase hzX)
  have hXsub : X ⊆ nbr G x := (erase_subset _ _).trans (filter_subset _ _)
  have hYsub : Y ⊆ nbr G y := ((erase_subset _ _).trans sdiff_subset).trans (filter_subset _ _)
  have hno_xY : ∀ z ∈ Y, ¬ G.Adj x z := fun z hz hxz =>
    (mem_sdiff.mp (mem_of_mem_erase hz)).2 (mem_evenNbr_iff_bs.mpr ⟨hxz, (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase hz)).1).2⟩)
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then (nbr G x).card - (evenNbr G x).card
      else if v = y then (nbr G y).card - (Y.card + 1)
      else if v ∈ X ∨ v ∈ Y then (nbr G v).card - 1
      else (nbr G v).card := by
    intro v
    have hX_in_x : X ⊆ nbr (deleteStar G y Y) x := fun z hz => by
      rw [mem_nbr]; refine ⟨(mem_nbr G).mp (hXsub hz), ?_⟩
      rintro ⟨u, huY, hEq⟩; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxy.ne h1; exact hxY (h1 ▸ huY)
    have hxy_in : (deleteStar (deleteStar G y Y) x X).Adj x y := by
      refine ⟨⟨hxy, ?_⟩, ?_⟩
      · rintro ⟨u, huY, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        exact hxy.ne h1; exact hxY (h1 ▸ huY)
      · rintro ⟨u, huX, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩
        exact hyX huX; exact hxy.ne h2.symm
    change (nbr (deleteEdges (deleteStar (deleteStar G y Y) x X) {s(x, y)}) v).card = _
    rw [card_nbr_deleteEdge hxy_in v, card_nbr_deleteStar hX_in_x v, card_nbr_deleteStar hYsub x, card_nbr_deleteStar hYsub v]
    have hcle_x : (evenNbr G x).card ≤ (nbr G x).card := card_le_card (filter_subset _ _)
    have hcle_y : Y.card + 1 ≤ (nbr G y).card := by
      have : insert x Y ⊆ nbr G y := insert_subset ((mem_nbr G).mpr hxy.symm) hYsub
      have := card_le_card this; rwa [card_insert_of_notMem hxY] at this
    by_cases hvx : v = x
    · rw [hvx]; simp only [hxX, hxY, hxy.ne, ite_true, ite_false, true_or, hXc]
      have : 1 ≤ (evenNbr G x).card := Finset.card_pos.mpr ⟨y, hy_Ax⟩; omega
    · by_cases hvy : v = y
      · rw [hvy]; simp only [hxy.ne.symm, hyX, hyY, ite_true, ite_false, or_true]; omega
      · by_cases hvX : v ∈ X
        · simp only [hvx, hvy, hvX, Finset.disjoint_left.mp hdisjXY hvX, ite_false, ite_true, or_self, true_or, Nat.sub_zero]
        · by_cases hvY : v ∈ Y
          · simp only [hvx, hvy, hvX, hvY, ite_false, ite_true, or_self, or_true, Nat.sub_zero]
          · simp only [hvx, hvy, hvX, hvY, ite_false, or_self, Nat.sub_zero]
  have hodd_all : ∀ v ∈ nbr H y ∪ Y ∪ nbr H x ∪ X, (nbr H v).card % 2 = 1 := by
    intro v hv
    have hvx : v ≠ x := by
      rcases mem_union.mp hv with h1 | hvX
      · rcases mem_union.mp h1 with h2 | hvx'
        · rcases mem_union.mp h2 with hvy' | hvY
          · exact fun h => ((mem_nbr H).mp (h ▸ hvy')).2 Sym2.eq_swap
          · exact fun h => hxY (h ▸ hvY)
        · exact fun h => ((mem_nbr H).mp (h ▸ hvx')).1.1.1.ne rfl
      · exact fun h => hxX (h ▸ hvX)
    have hvy : v ≠ y := by
      rcases mem_union.mp hv with h1 | hvX
      · rcases mem_union.mp h1 with h2 | hvx'
        · rcases mem_union.mp h2 with hvy' | hvY
          · exact fun h => ((mem_nbr H).mp (h ▸ hvy')).1.1.1.ne rfl
          · exact fun h => hyY (h ▸ hvY)
        · exact fun h => ((mem_nbr H).mp (h ▸ hvx')).2 rfl
      · exact fun h => hyX (h ▸ hvX)
    rw [hdegH v, if_neg hvx, if_neg hvy]
    by_cases hvXY : v ∈ X ∨ v ∈ Y
    · rw [if_pos hvXY]
      have hvE : v ∈ evenActive G := by
        rcases hvXY with h | h
        · exact (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).2
        · exact (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase h)).1).2
      have := mem_evenActive_iff_bs.mp hvE; omega
    · rw [if_neg hvXY]; push Not at hvXY
      rcases mem_union.mp hv with h1 | hvX
      · rcases mem_union.mp h1 with h2 | hvx'
        · rcases mem_union.mp h2 with hvy' | hvY
          · have hGyv : G.Adj y v := ((mem_nbr H).mp hvy').1.1.1
            have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨y, (mem_nbr G).mpr hGyv.symm⟩
            by_contra hne
            have hv_Ay : v ∈ evenNbr G y := mem_evenNbr_iff_bs.mpr ⟨hGyv, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩
            by_cases hv_Ax : v ∈ evenNbr G x
            · exact hvXY.1 (mem_erase.mpr ⟨hvy, hv_Ax⟩)
            · exact hvXY.2 (mem_erase.mpr ⟨hvx, mem_sdiff.mpr ⟨hv_Ay, hv_Ax⟩⟩)
          · exact (hvXY.2 hvY).elim
        · have hGxv : G.Adj x v := ((mem_nbr H).mp hvx').1.1.1
          have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGxv.symm⟩
          by_contra hne
          exact hvXY.1 (mem_erase.mpr ⟨hvy, mem_evenNbr_iff_bs.mpr ⟨hGxv, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩⟩)
      · exact (hvXY.1 hvX).elim
  have hx_ev0 : evenNbr H x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hxw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    have := hodd_all w (mem_union_left _ (mem_union_right _ ((mem_nbr H).mpr hxw)))
    have := (mem_evenActive_iff_bs.mp hwE).2; omega
  have hy_ev0 : evenNbr H y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hyw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    have := hodd_all w (mem_union_left _ (mem_union_left _ (mem_union_left _ ((mem_nbr H).mpr hyw))))
    have := (mem_evenActive_iff_bs.mp hwE).2; omega
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  have hSH0 : SETCompCount H = 0 := by
    refine SETCompCount_zero_of_even_cut hconn hnoSET hnocut id Function.injective_id {x, y}
      (fun C hC => Finset.disjoint_right.mpr fun t ht => by
        simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
        · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hx_ev0, card_empty]; omega)
        · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hy_ev0, card_empty]; omega))
      (fun t _ => ⟨t, rfl⟩)
      (fun u v hu hv => by
        simp only [mem_insert, mem_singleton, not_or] at hu hv
        refine ⟨fun h => h.1.1.1, fun hG => ⟨⟨⟨hG, fun ⟨z, _, hEq⟩ => ?_⟩, fun ⟨z, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu.2 h1; exact hv.2 h2
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu.1 h1; exact hv.1 h2
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu.1 h1; exact hu.2 h1)
      (fun v hv u1 hu1 hG hnotH => by
        simp only [mem_insert, mem_singleton, not_or] at hv; simp only [mem_insert, mem_singleton] at hu1
        have hdel : ∀ u, u = x ∨ u = y → G.Adj v u → ¬ H.Adj v u → (u = x ∧ v ∈ X) ∨ (u = y ∧ v ∈ Y) := by
          intro u hu hGu hno
          rcases hu with rfl | rfl
          · left; refine ⟨rfl, ?_⟩; by_contra hvX; apply hno
            refine ⟨⟨⟨hGu, fun ⟨z, _, hEq⟩ => ?_⟩, fun ⟨z, hz, hEq⟩ => ?_⟩, fun hEq => ?_⟩
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.2 h1; exact hxy.ne h2
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hv.1 h1; exact hvX hz
            · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv.1 h1; exact hv.2 h1
          · right; refine ⟨rfl, ?_⟩; by_contra hvY; apply hno
            refine ⟨⟨⟨hGu, fun ⟨z, hz, hEq⟩ => ?_⟩, fun ⟨z, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hv.2 h1; exact hvY hz
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.1 h1; exact hxy.ne h2.symm
            · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv.1 h1; exact hv.2 h1
        rcases hdel u1 hu1 hG hnotH with ⟨rfl, hvX⟩ | ⟨rfl, hvY⟩
        · refine ⟨hodd_all v (mem_union_right _ hvX), hxE, fun u2 hu2 hG2 hno2 => ?_⟩
          simp only [mem_insert, mem_singleton] at hu2
          rcases hdel u2 hu2 hG2 hno2 with ⟨rfl, _⟩ | ⟨rfl, hvY⟩; rfl
          exact (Finset.disjoint_left.mp hdisjXY hvX hvY).elim
        · refine ⟨hodd_all v (mem_union_left _ (mem_union_left _ (mem_union_right _ hvY))), hyE, fun u2 hu2 hG2 hno2 => ?_⟩
          simp only [mem_insert, mem_singleton] at hu2
          rcases hdel u2 hu2 hG2 hno2 with ⟨rfl, hvX⟩ | ⟨rfl, _⟩
          exact (Finset.disjoint_left.mp hdisjXY hvX hvY).elim; rfl)
      (fun W0 _ _ hbad _ => Or.inl (by
        have hsub : (Finset.univ.filter fun u => u ∉ W0 ∧ ∃ v ∈ W0, G.Adj v u) ⊆ {x, y} := fun u hu => by
          obtain ⟨_, huW0, v, hvW0, hvu⟩ := mem_filter.mp hu; exact hbad v hvW0 u huW0 hvu
        exact (card_le_card hsub).trans (Finset.card_le_two)))
  have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
    refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) id Function.injective_id fun w hw h5 => ?_
    have hwx : w ≠ x := fun h => by subst h; rw [hx_ev0, card_empty] at h5; omega
    have hwy : w ≠ y := fun h => by subst h; rw [hy_ev0, card_empty] at h5; omega
    have hwXY : ¬ (w ∈ X ∨ w ∈ Y) := fun h => by
      have := (mem_evenActive_iff_bs.mp hw).2
      have := hodd_all w (by rcases h with h | h; exact mem_union_right _ h; exact mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
      omega
    refine ⟨w, rfl, ?_⟩
    ext u; simp only [id, Finset.image_id, mem_nbr, H, deleteStar, deleteEdges, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun h => h.1.1.1, fun hG => ⟨⟨⟨hG, fun ⟨t, ht, hEq⟩ => ?_⟩, fun ⟨t, ht, hEq⟩ => ?_⟩, fun hEq => ?_⟩⟩
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hwy h1; exact hwXY (Or.inr ht)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hwx h1; exact hwXY (Or.inl ht)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hwx h1; exact hwy h1
  have hscore_lt : scoreLambda5_8 H + 8 ≤ scoreLambda5_8 G := by
    have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
    rw [hSH0, Nat.cast_zero, add_zero] at h1; rw [hSG0, Nat.cast_zero, add_zero] at h2
    let p := (evenNbr G x).card
    let qc := (evenNbr G y).card - (evenNbr G x ∩ evenNbr G y).card
    have hYc' : Y.card + 1 = qc := by
      have hsub : evenNbr G x ∩ evenNbr G y ⊆ (evenNbr G y).erase x := fun w hw =>
        mem_erase.mpr ⟨fun h => hx_not_Ax (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
      have := (card_le_card hsub).trans (le_of_eq (card_erase_of_mem hx_Ay))
      have hpos : 0 < (evenNbr G y).card := Finset.card_pos.mpr ⟨x, hx_Ay⟩; omega
    let d_fn : V → ℤ := fun v =>
      if v = x then ((p % 2 : ℕ) : ℤ)
      else if v = y then ((qc % 2 : ℕ) : ℤ)
      else if v ∈ X ∨ v ∈ Y then 1 else 0
    have hd_sum : ∑ v : V, d_fn v = ((p + qc - 2 + p % 2 + qc % 2 : ℕ) : ℤ) := by
      have hsp : ∑ v : V, d_fn v =
          (∑ v : V, if v = x then ((p % 2 : ℕ) : ℤ) else 0) +
          (∑ v : V, if v = y then ((qc % 2 : ℕ) : ℤ) else 0) +
          (∑ v : V, if v ∈ X ∪ Y then (1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvx : v = x; subst hvx; simp [d_fn, hxX, hxY, hxy.ne]
        by_cases hvy : v = y; subst hvy; simp [d_fn, hvx, hyX, hyY]
        simp [d_fn, hvx, hvy, mem_union]
      rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
        Finset.sum_ite_eq' Finset.univ y, if_pos (mem_univ y),
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_union_of_disjoint hdisjXY]
      have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨y, hy_Ax⟩; omega
    have hle : (∑ v : V, vWeight5_8 (nbr H v).card) + ∑ v : V, d_fn v ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [hdegH v]
      by_cases hvx : v = x
      · subst hvx; simp only [d_fn, ite_true]
        have hdx := mem_evenActive_iff_bs.mp hxE
        have hp_le : p ≤ (nbr G v).card := card_le_card (filter_subset _ _)
        rw [vWeight5_8_even_pos hdx.1 hdx.2]; unfold vWeight5_8; split_ifs <;> omega
      · by_cases hvy : v = y
        · subst hvy; simp only [d_fn, hvx, ite_false, ite_true, hYc']
          have hdy := mem_evenActive_iff_bs.mp hyE
          have hqc_le : qc ≤ (nbr G v).card := by
            have : insert x Y ⊆ nbr G v := insert_subset ((mem_nbr G).mpr hxy.symm) hYsub
            have := card_le_card this; rw [card_insert_of_notMem hxY, hYc'] at this; exact this
          rw [vWeight5_8_even_pos hdy.1 hdy.2]; unfold vWeight5_8; split_ifs <;> omega
        · by_cases hvXY : v ∈ X ∨ v ∈ Y
          · simp only [d_fn, hvx, hvy, hvXY, ite_false, ite_true]
            have hvE : v ∈ evenActive G := by
              rcases hvXY with h | h
              · exact (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).2
              · exact (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase h)).1).2
            have := mem_evenActive_iff_bs.mp hvE
            exact le_of_eq (vWeight5_8_even_sub_one this.1 this.2)
          · simp only [d_fn, hvx, hvy, hvXY, ite_false, add_zero, le_refl]
    omega
  have hpx6 := hmax6 x hxE; have hqy6 := hmax6 y hyE
  exact ⟨V, inferInstance, H, 1, Or.inl (by omega), hscore_lt,
    restore_R9 hxy hxX hyX hxY hyY hdisjXY hXsub hYsub hno_xY (Or.inr (Or.inl ⟨by omega, by omega⟩)) hodd_all⟩

/-- **Local Reduction 4 (`red_sep_Split4`):**
    Adjacent `k = 6` vertices with `4` common even neighbors (cost `1`, drop `>= 8`)! -/
private lemma red_sep_Split4 {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoEvenSETCut5_8 G)
    {x y : V} (hxE : x ∈ evenActive G) (hyE : y ∈ evenActive G) (hxy : G.Adj x y)
    (hx6 : (evenNbr G x).card = 6) (hy6 : (evenNbr G y).card = 6)
    (hc4 : (evenNbr G x ∩ evenNbr G y).card = 4) :
    ReductionLambda5_8 G := by
  let C := evenNbr G x ∩ evenNbr G y
  obtain ⟨w, hwC⟩ := Finset.card_pos.mp (by change 0 < (evenNbr G x ∩ evenNbr G y).card; omega : 0 < C.card)
  let X := (evenNbr G x).erase y |>.erase w
  let Y := insert w (((evenNbr G y) \ evenNbr G x).erase x)
  let H := deleteEdges (deleteStar (deleteStar G y Y) x X) {s(x, y)}
  have hy_Ax : y ∈ evenNbr G x := mem_evenNbr_iff_bs.mpr ⟨hxy, hyE⟩
  have hx_Ay : x ∈ evenNbr G y := mem_evenNbr_iff_bs.mpr ⟨hxy.symm, hxE⟩
  have hwx : w ≠ x := fun h => (mem_evenNbr_iff_bs.mp (mem_inter.mp hwC).1).1.ne h.symm
  have hwy : w ≠ y := fun h => (mem_evenNbr_iff_bs.mp (mem_inter.mp hwC).2).1.ne h.symm
  have hxw : G.Adj x w := (mem_evenNbr_iff_bs.mp (mem_inter.mp hwC).1).1
  have hyw : G.Adj y w := (mem_evenNbr_iff_bs.mp (mem_inter.mp hwC).2).1
  have hX4 : X.card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hwy, (mem_inter.mp hwC).1⟩), card_erase_of_mem hy_Ax, hx6]
  have hw_not_sd : w ∉ ((evenNbr G y) \ evenNbr G x).erase x := fun h =>
    (mem_sdiff.mp (mem_of_mem_erase h)).2 (mem_inter.mp hwC).1
  have hY2 : Y.card = 2 := by
    have hx_in_sd : x ∈ evenNbr G y \ evenNbr G x :=
      mem_sdiff.mpr ⟨hx_Ay, fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl⟩
    dsimp only [Y]; rw [card_insert_of_notMem hw_not_sd, card_erase_of_mem hx_in_sd, Finset.card_sdiff, hc4, hy6]
  have hwY : w ∈ Y := mem_insert_self w _
  have hxX : x ∉ X := fun h => (mem_evenNbr_iff_bs.mp (mem_of_mem_erase (mem_of_mem_erase h))).1.ne rfl
  have hyX : y ∉ X := fun h => notMem_erase y _ (mem_of_mem_erase h)
  have hxY : x ∉ Y := by simp [Y, hwx.symm]
  have hyY : y ∉ Y := by
    simp only [Y, mem_insert, not_or]; refine ⟨hwy.symm, fun h => ?_⟩
    exact (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase h)).1).1.ne rfl
  have hdisjXY : Disjoint X Y := Finset.disjoint_left.mpr fun v hvX hvY => by
    rcases mem_insert.mp hvY with hvw | hvY'
    · rw [hvw] at hvX; exact notMem_erase w _ hvX
    · exact (mem_sdiff.mp (mem_of_mem_erase hvY')).2 (mem_of_mem_erase (mem_of_mem_erase hvX))
  have hXsub : X ⊆ nbr G x := ((erase_subset _ _).trans (erase_subset _ _)).trans (filter_subset _ _)
  have hYsub : Y ⊆ nbr G y := insert_subset ((mem_nbr G).mpr hyw) (((erase_subset _ _).trans sdiff_subset).trans (filter_subset _ _))
  have hno_xY_other : ∀ z ∈ Y, z ≠ w → ¬ G.Adj x z := fun z hz hzw hxz => by
    rcases mem_insert.mp hz with rfl | hz'
    · exact hzw rfl
    · exact (mem_sdiff.mp (mem_of_mem_erase hz')).2 (mem_evenNbr_iff_bs.mpr ⟨hxz, (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase hz')).1).2⟩)
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then (nbr G x).card - 5
      else if v = y then (nbr G y).card - 3
      else if v ∈ X ∨ v ∈ Y then (nbr G v).card - 1
      else (nbr G v).card := by
    intro v
    have hX_in_x : X ⊆ nbr (deleteStar G y Y) x := fun z hz => by
      rw [mem_nbr]; refine ⟨(mem_nbr G).mp (hXsub hz), ?_⟩
      rintro ⟨u, huY, hEq⟩; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxy.ne h1; exact hxY (h1 ▸ huY)
    have hxy_in : (deleteStar (deleteStar G y Y) x X).Adj x y := by
      refine ⟨⟨hxy, ?_⟩, ?_⟩
      · rintro ⟨u, huY, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        exact hxy.ne h1; exact hxY (h1 ▸ huY)
      · rintro ⟨u, huX, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩
        exact hyX huX; exact hxy.ne h2.symm
    change (nbr (deleteEdges (deleteStar (deleteStar G y Y) x X) {s(x, y)}) v).card = _
    rw [card_nbr_deleteEdge hxy_in v, card_nbr_deleteStar hX_in_x v, card_nbr_deleteStar hYsub x, card_nbr_deleteStar hYsub v, hX4, hY2]
    by_cases hvx : v = x
    · rw [hvx]; simp only [hxX, hxY, hxy.ne, ite_true, ite_false, true_or]; omega
    · by_cases hvy : v = y
      · rw [hvy]; simp only [hxy.ne.symm, hyX, hyY, ite_true, ite_false, or_true]; omega
      · by_cases hvX : v ∈ X
        · simp only [hvx, hvy, hvX, Finset.disjoint_left.mp hdisjXY hvX, ite_false, ite_true, or_self, true_or, Nat.sub_zero]
        · by_cases hvY : v ∈ Y
          · simp only [hvx, hvy, hvX, hvY, ite_false, ite_true, or_self, or_true, Nat.sub_zero]
          · simp only [hvx, hvy, hvX, hvY, ite_false, or_self, Nat.sub_zero]
  have hXY_ev : ∀ v, v ∈ X ∨ v ∈ Y → v ∈ evenActive G := fun v hv => by
    rcases hv with h | h
    · exact (mem_evenNbr_iff_bs.mp (mem_of_mem_erase (mem_of_mem_erase h))).2
    · rcases mem_insert.mp h with rfl | h'
      · exact (mem_evenNbr_iff_bs.mp (mem_inter.mp hwC).1).2
      · exact (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase h')).1).2
  have hodd_all : ∀ v ∈ nbr H y ∪ Y ∪ (nbr H x \ {w}) ∪ X, (nbr H v).card % 2 = 1 := by
    intro v hv
    have hvx : v ≠ x := by
      rcases mem_union.mp hv with h1 | hvX
      · rcases mem_union.mp h1 with h2 | hvx'
        · rcases mem_union.mp h2 with hvy' | hvY
          · exact fun h => ((mem_nbr H).mp (h ▸ hvy')).2 Sym2.eq_swap
          · exact fun h => hxY (h ▸ hvY)
        · exact fun h => ((mem_nbr H).mp (h ▸ (mem_sdiff.mp hvx').1)).1.1.1.ne rfl
      · exact fun h => hxX (h ▸ hvX)
    have hvy : v ≠ y := by
      rcases mem_union.mp hv with h1 | hvX
      · rcases mem_union.mp h1 with h2 | hvx'
        · rcases mem_union.mp h2 with hvy' | hvY
          · exact fun h => ((mem_nbr H).mp (h ▸ hvy')).1.1.1.ne rfl
          · exact fun h => hyY (h ▸ hvY)
        · exact fun h => ((mem_nbr H).mp (h ▸ (mem_sdiff.mp hvx').1)).2 rfl
      · exact fun h => hyX (h ▸ hvX)
    rw [hdegH v, if_neg hvx, if_neg hvy]
    by_cases hvXY : v ∈ X ∨ v ∈ Y
    · rw [if_pos hvXY]; have := mem_evenActive_iff_bs.mp (hXY_ev v hvXY); omega
    · rw [if_neg hvXY]; push Not at hvXY
      rcases mem_union.mp hv with h1 | hvX
      · rcases mem_union.mp h1 with h2 | hvx'
        · rcases mem_union.mp h2 with hvy' | hvY
          · have hGyv : G.Adj y v := ((mem_nbr H).mp hvy').1.1.1
            have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨y, (mem_nbr G).mpr hGyv.symm⟩
            by_contra hne
            have hv_Ay : v ∈ evenNbr G y := mem_evenNbr_iff_bs.mpr ⟨hGyv, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩
            by_cases hvw : v = w
            · exact hvXY.2 (hvw ▸ hwY)
            · by_cases hv_Ax : v ∈ evenNbr G x
              · exact hvXY.1 (mem_erase.mpr ⟨hvw, mem_erase.mpr ⟨hvy, hv_Ax⟩⟩)
              · exact hvXY.2 (mem_insert_of_mem (mem_erase.mpr ⟨hvx, mem_sdiff.mpr ⟨hv_Ay, hv_Ax⟩⟩))
          · exact (hvXY.2 hvY).elim
        · obtain ⟨hvx_n, hvw⟩ := mem_sdiff.mp hvx'
          have hGxv : G.Adj x v := ((mem_nbr H).mp hvx_n).1.1.1
          have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGxv.symm⟩
          by_contra hne
          exact hvXY.1 (mem_erase.mpr ⟨by simpa using hvw, mem_erase.mpr ⟨hvy, mem_evenNbr_iff_bs.mpr ⟨hGxv, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩⟩⟩)
      · exact (hvXY.1 hvX).elim
  have hx_ev0 : evenNbr H x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    obtain ⟨hxu, huE⟩ := mem_evenNbr_iff_bs.mp hu
    have := (mem_evenActive_iff_bs.mp huE).2
    by_cases huw : u = w
    · subst huw; have := hodd_all u (mem_union_left _ (mem_union_left _ (mem_union_right _ hwY))); omega
    · have := hodd_all u (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨(mem_nbr H).mpr hxu, by simpa using huw⟩))); omega
  have hy_ev0 : evenNbr H y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    obtain ⟨hyu, huE⟩ := mem_evenNbr_iff_bs.mp hu
    have := hodd_all u (mem_union_left _ (mem_union_left _ (mem_union_left _ ((mem_nbr H).mpr hyu))))
    have := (mem_evenActive_iff_bs.mp huE).2; omega
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  have hSH0 : SETCompCount H = 0 := by
    refine SETCompCount_zero_of_even_cut hconn hnoSET hnocut id Function.injective_id {x, y}
      (fun K hK => Finset.disjoint_right.mpr fun t ht => by
        simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
        · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hK (by rw [hx_ev0, card_empty]; omega)
        · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hK (by rw [hy_ev0, card_empty]; omega))
      (fun t _ => ⟨t, rfl⟩)
      (fun u v hu hv => by
        simp only [mem_insert, mem_singleton, not_or] at hu hv
        refine ⟨fun h => h.1.1.1, fun hG => ⟨⟨⟨hG, fun ⟨z, _, hEq⟩ => ?_⟩, fun ⟨z, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu.2 h1; exact hv.2 h2
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu.1 h1; exact hv.1 h2
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu.1 h1; exact hu.2 h1)
      (fun v hv u1 hu1 hG hnotH => by
        simp only [mem_insert, mem_singleton, not_or] at hv; simp only [mem_insert, mem_singleton] at hu1
        have hdel : ∀ u, u = x ∨ u = y → G.Adj v u → ¬ H.Adj v u → (u = x ∧ v ∈ X) ∨ (u = y ∧ v ∈ Y) := by
          intro u hu hGu hno
          rcases hu with rfl | rfl
          · left; refine ⟨rfl, ?_⟩; by_contra hvX; apply hno
            refine ⟨⟨⟨hGu, fun ⟨z, _, hEq⟩ => ?_⟩, fun ⟨z, hz, hEq⟩ => ?_⟩, fun hEq => ?_⟩
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.2 h1; exact hxy.ne h2
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hv.1 h1; exact hvX hz
            · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv.1 h1; exact hv.2 h1
          · right; refine ⟨rfl, ?_⟩; by_contra hvY; apply hno
            refine ⟨⟨⟨hGu, fun ⟨z, hz, hEq⟩ => ?_⟩, fun ⟨z, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hv.2 h1; exact hvY hz
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.1 h1; exact hxy.ne h2.symm
            · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv.1 h1; exact hv.2 h1
        rcases hdel u1 hu1 hG hnotH with ⟨rfl, hvX⟩ | ⟨rfl, hvY⟩
        · refine ⟨hodd_all v (mem_union_right _ hvX), hxE, fun u2 hu2 hG2 hno2 => ?_⟩
          simp only [mem_insert, mem_singleton] at hu2
          rcases hdel u2 hu2 hG2 hno2 with ⟨rfl, _⟩ | ⟨rfl, hvY⟩; rfl
          exact (Finset.disjoint_left.mp hdisjXY hvX hvY).elim
        · refine ⟨hodd_all v (mem_union_left _ (mem_union_left _ (mem_union_right _ hvY))), hyE, fun u2 hu2 hG2 hno2 => ?_⟩
          simp only [mem_insert, mem_singleton] at hu2
          rcases hdel u2 hu2 hG2 hno2 with ⟨rfl, hvX⟩ | ⟨rfl, _⟩
          exact (Finset.disjoint_left.mp hdisjXY hvX hvY).elim; rfl)
      (fun W0 _ _ hbad _ => Or.inl (by
        have hsub : (Finset.univ.filter fun u => u ∉ W0 ∧ ∃ v ∈ W0, G.Adj v u) ⊆ {x, y} := fun u hu => by
          obtain ⟨_, huW0, v, hvW0, hvu⟩ := mem_filter.mp hu; exact hbad v hvW0 u huW0 hvu
        exact (card_le_card hsub).trans (Finset.card_le_two)))
  have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
    refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) id Function.injective_id fun u hu h5 => ?_
    have hux : u ≠ x := fun h => by subst h; rw [hx_ev0, card_empty] at h5; omega
    have huy : u ≠ y := fun h => by subst h; rw [hy_ev0, card_empty] at h5; omega
    have huXY : ¬ (u ∈ X ∨ u ∈ Y) := fun h => by
      have := (mem_evenActive_iff_bs.mp hu).2
      have := hodd_all u (by rcases h with h | h; exact mem_union_right _ h; exact mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
      omega
    refine ⟨u, rfl, ?_⟩
    ext t; simp only [id, Finset.image_id, mem_nbr, H, deleteStar, deleteEdges, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun h => h.1.1.1, fun hG => ⟨⟨⟨hG, fun ⟨z, hz, hEq⟩ => ?_⟩, fun ⟨z, hz, hEq⟩ => ?_⟩, fun hEq => ?_⟩⟩
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact huy h1; exact huXY (Or.inr hz)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hux h1; exact huXY (Or.inl hz)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hux h1; exact huy h1
  have hscore_lt : scoreLambda5_8 H + 8 ≤ scoreLambda5_8 G := by
    have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
    rw [hSH0, Nat.cast_zero, add_zero] at h1; rw [hSG0, Nat.cast_zero, add_zero] at h2
    let d_fn : V → ℤ := fun v => if v = x ∨ v = y ∨ v ∈ X ∨ v ∈ Y then 1 else 0
    have hd_sum : ∑ v : V, d_fn v = 8 := by
      have hU : (Finset.univ.filter fun v : V => v = x ∨ v = y ∨ v ∈ X ∨ v ∈ Y) = insert x (insert y (X ∪ Y)) := by
        ext v; simp
      have hcard8 : (insert x (insert y (X ∪ Y))).card = 8 := by
        rw [card_insert_of_notMem (by simp [hxy.ne, hxX, hxY]),
          card_insert_of_notMem (by simp [hyX, hyY]), Finset.card_union_of_disjoint hdisjXY, hX4, hY2]
      calc ∑ v : V, d_fn v = ∑ _v ∈ Finset.univ.filter (fun v : V => v = x ∨ v = y ∨ v ∈ X ∨ v ∈ Y), (1 : ℤ) := by rw [Finset.sum_filter]
        _ = 8 := by rw [hU, Finset.sum_const, nsmul_eq_mul, mul_one, hcard8]; norm_num
    have hle : (∑ v : V, vWeight5_8 (nbr H v).card) + ∑ v : V, d_fn v ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [hdegH v]
      by_cases hvx : v = x
      · subst hvx; simp only [d_fn, ite_true, true_or]
        have hev := mem_evenActive_iff_bs.mp hxE; have : 6 ≤ (nbr G v).card := hx6 ▸ card_le_card (filter_subset _ _)
        rw [vWeight5_8_even_pos hev.1 hev.2, vWeight5_8_odd (by omega)]; norm_num
      · by_cases hvy : v = y
        · subst hvy; simp only [d_fn, hvx, ite_false, ite_true, true_or, or_true]
          have hev := mem_evenActive_iff_bs.mp hyE; have : 6 ≤ (nbr G v).card := hy6 ▸ card_le_card (filter_subset _ _)
          rw [vWeight5_8_even_pos hev.1 hev.2, vWeight5_8_odd (by omega)]; norm_num
        · by_cases hvXY : v ∈ X ∨ v ∈ Y
          · simp only [d_fn, hvx, hvy, hvXY, ite_false, ite_true, or_true]
            have := mem_evenActive_iff_bs.mp (hXY_ev v hvXY)
            exact le_of_eq (vWeight5_8_even_sub_one this.1 this.2)
          · simp only [d_fn, hvx, hvy, hvXY, ite_false, or_self, add_zero, le_refl]
    omega
  exact ⟨V, inferInstance, H, 1, Or.inl (by omega), hscore_lt,
    restore_split4 hxy hxw ((mem_nbr G).mp (hYsub hwY)) hX4 hY2 hwY hxX hyX hxY hyY hdisjXY hXsub hYsub hno_xY_other hodd_all⟩

/-- **Local Reduction 5 (`red_sep_deg4_3centre`):**
    Three-centre `k = 4` path `x - y - z` (cost `1`, drop `>= 8`).
    Uses `Delta(J) <= 4` on the SET component to bound its cut size `<= 3 <= 5`! -/
private lemma red_sep_deg4_3centre {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoEvenSETCut5_8 G)
    (hno_pure4 : ∀ v ∈ evenActive G, (evenNbr G v).card = 4 → 6 ≤ (nbr G v).card)
    (hmax6 : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 6)
    (hK7 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → IsEvenCliqueComp G (insert v (evenNbr G v)) 7)
    (hK6 : ∀ v ∈ evenActive G, (evenNbr G v).card = 5 → IsEvenCliqueComp G (insert v (evenNbr G v)) 6)
    (h3C : Deg4ThreeCentreConfig G) :
    ReductionLambda5_8 G := by
  obtain ⟨x, y, z, hxE, hyE, hzE, hx4, hy4, hz4, hxy, hyz, hxz, hno_xz, hAxz, hAxy1, hAzy1⟩ := h3C
  let X := (evenNbr G x \ evenNbr G y).erase y
  let Z := (evenNbr G z \ evenNbr G y).erase y
  let Y := ((evenNbr G y).erase x).erase z
  let H := deleteEdges (deleteStar (deleteStar (deleteStar G x X) z Z) y Y) {s(x, y), s(y, z)}
  have hy_Ax : y ∈ evenNbr G x := mem_evenNbr_iff_bs.mpr ⟨hxy, hyE⟩
  have hx_Ay : x ∈ evenNbr G y := mem_evenNbr_iff_bs.mpr ⟨hxy.symm, hxE⟩
  have hy_Az : y ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨hyz.symm, hyE⟩
  have hz_Ay : z ∈ evenNbr G y := mem_evenNbr_iff_bs.mpr ⟨hyz, hzE⟩
  have hy_not_Ay : y ∉ evenNbr G y := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hx_not_Ax : x ∉ evenNbr G x := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hz_not_Az : z ∉ evenNbr G z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hY2 : Y.card = 2 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hxz.symm, hz_Ay⟩), card_erase_of_mem hx_Ay, hy4]
  have hXc : X.card = 3 - (evenNbr G x ∩ evenNbr G y).card := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hy_Ax, hy_not_Ay⟩), Finset.card_sdiff, Finset.inter_comm, hx4]; omega
  have hZc : Z.card = 3 - (evenNbr G z ∩ evenNbr G y).card := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hy_Az, hy_not_Ay⟩), Finset.card_sdiff, Finset.inter_comm, hz4]; omega
  have hXsub : X ⊆ nbr G x := ((erase_subset _ _).trans sdiff_subset).trans (filter_subset _ _)
  have hYsub : Y ⊆ nbr G y := ((erase_subset _ _).trans (erase_subset _ _)).trans (filter_subset _ _)
  have hZsub : Z ⊆ nbr G z := ((erase_subset _ _).trans sdiff_subset).trans (filter_subset _ _)
  have hX_out : x ∉ X ∧ y ∉ X ∧ z ∉ X :=
    ⟨fun h => hx_not_Ax (mem_sdiff.mp (mem_of_mem_erase h)).1, notMem_erase y _,
     fun h => hno_xz (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase h)).1).1⟩
  have hY_out : x ∉ Y ∧ y ∉ Y ∧ z ∉ Y :=
    ⟨fun h => notMem_erase x _ (mem_of_mem_erase h),
     fun h => hy_not_Ay (mem_of_mem_erase (mem_of_mem_erase h)), notMem_erase z _⟩
  have hZ_out : x ∉ Z ∧ y ∉ Z ∧ z ∉ Z :=
    ⟨fun h => hno_xz (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase h)).1).1.symm,
     notMem_erase y _, fun h => hz_not_Az (mem_sdiff.mp (mem_of_mem_erase h)).1⟩
  have hdisjXY : Disjoint X Y := Finset.disjoint_left.mpr fun u huX huY =>
    (mem_sdiff.mp (mem_of_mem_erase huX)).2 (mem_of_mem_erase (mem_of_mem_erase huY))
  have hdisjYZ : Disjoint Y Z := Finset.disjoint_left.mpr fun u huY huZ =>
    (mem_sdiff.mp (mem_of_mem_erase huZ)).2 (mem_of_mem_erase (mem_of_mem_erase huY))
  have hdisjXZ : Disjoint X Z := Finset.disjoint_left.mpr fun u huX huZ => by
    have hm : u ∈ evenNbr G x ∩ evenNbr G z :=
      mem_inter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase huX)).1, (mem_sdiff.mp (mem_of_mem_erase huZ)).1⟩
    rw [hAxz, mem_singleton] at hm; exact (mem_erase.mp huX).1 hm
  have hno_xZ : ∀ u ∈ Z, ¬ G.Adj x u := fun u hu hxu => by
    have hm : u ∈ evenNbr G x ∩ evenNbr G z :=
      mem_inter.mpr ⟨mem_evenNbr_iff_bs.mpr ⟨hxu, (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase hu)).1).2⟩,
        (mem_sdiff.mp (mem_of_mem_erase hu)).1⟩
    rw [hAxz, mem_singleton] at hm; exact (mem_erase.mp hu).1 hm
  have hno_zX : ∀ u ∈ X, ¬ G.Adj z u := fun u hu hzu => by
    have hm : u ∈ evenNbr G x ∩ evenNbr G z :=
      mem_inter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase hu)).1,
        mem_evenNbr_iff_bs.mpr ⟨hzu, (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase hu)).1).2⟩⟩
    rw [hAxz, mem_singleton] at hm; exact (mem_erase.mp hu).1 hm
  have hno_yX : ∀ u ∈ X, ¬ G.Adj y u := fun u hu hyu =>
    (mem_sdiff.mp (mem_of_mem_erase hu)).2
      (mem_evenNbr_iff_bs.mpr ⟨hyu, (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase hu)).1).2⟩)
  have hno_yZ : ∀ u ∈ Z, ¬ G.Adj y u := fun u hu hyu =>
    (mem_sdiff.mp (mem_of_mem_erase hu)).2
      (mem_evenNbr_iff_bs.mpr ⟨hyu, (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase hu)).1).2⟩)
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then (nbr G x).card - (X.card + 1)
      else if v = y then (nbr G y).card - 4
      else if v = z then (nbr G z).card - (Z.card + 1)
      else if v ∈ X ∨ v ∈ Y ∨ v ∈ Z then (nbr G v).card - 1
      else (nbr G v).card := by
    intro v
    let H1 := deleteStar G x X
    let H2 := deleteStar H1 z Z
    let H3 := deleteStar H2 y Y
    have hZ_H1 : Z ⊆ nbr H1 z := fun u hu => by
      rw [mem_nbr]; refine ⟨(mem_nbr G).mp (hZsub hu), ?_⟩
      rintro ⟨t, _, hEq⟩; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxz h1.symm; exact hZ_out.1 (h2 ▸ hu)
    have hY_H2 : Y ⊆ nbr H2 y := fun u hu => by
      rw [mem_nbr]; refine ⟨⟨(mem_nbr G).mp (hYsub hu), ?_⟩, ?_⟩
      · rintro ⟨t, _, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        exact hxy.ne h1.symm; exact hY_out.1 (h2 ▸ hu)
      · rintro ⟨t, _, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        exact hyz.ne h1; exact hY_out.2.2 (h2 ▸ hu)
    have hH_eq : H = deleteEdges (deleteEdges H3 {s(x, y)}) {s(y, z)} := by
      ext a b; simp only [H, H3, H2, H1, deleteEdges, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hxy_H3 : H3.Adj x y := by
      refine ⟨⟨⟨hxy, ?_⟩, ?_⟩, ?_⟩
      · rintro ⟨t, htX, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩
        exact hX_out.2.1 htX; exact hxy.ne h2.symm
      · rintro ⟨t, _, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        exact hxz h1; exact hyz.ne h2
      · rintro ⟨t, htY, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        exact hxy.ne h1; exact hY_out.1 (h1 ▸ htY)
    have hyz_H3' : (deleteEdges H3 {s(x, y)}).Adj y z := by
      refine ⟨⟨⟨⟨hyz, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rintro ⟨t, _, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        exact hxy.ne h1.symm; exact hxz h2.symm
      · rintro ⟨t, htZ, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        exact hyz.ne h1; exact hZ_out.2.1 (h1 ▸ htZ)
      · rintro ⟨t, htY, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩
        exact hY_out.2.2 htY; exact hyz.ne h2.symm
      · intro hEq; rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        exact hxy.ne h1.symm; exact hxz h2.symm
    rw [hH_eq, card_nbr_deleteEdge hyz_H3' v, card_nbr_deleteEdge hxy_H3 v,
      card_nbr_deleteStar hY_H2 v, card_nbr_deleteStar hZ_H1 y, card_nbr_deleteStar hZ_H1 v,
      card_nbr_deleteStar hXsub y, card_nbr_deleteStar hXsub z, card_nbr_deleteStar hXsub v, hY2]
    by_cases hvx : v = x
    · rw [hvx]; simp only [hX_out.1, hY_out.1, hZ_out.1, hxy.ne, hxz, ite_true, ite_false, true_or, or_self, Nat.sub_zero]; omega
    · by_cases hvy : v = y
      · rw [hvy]; simp only [hxy.ne.symm, hX_out.2.1, hY_out.2.1, hZ_out.2.1, hyz.ne, ite_true, ite_false, true_or, or_true]; omega
      · by_cases hvz : v = z
        · rw [hvz]; simp only [hxz.symm, hyz.ne.symm, hX_out.2.2, hY_out.2.2, hZ_out.2.2, ite_true, ite_false, or_true, or_self, Nat.sub_zero]; omega
        · by_cases hvX : v ∈ X
          · simp only [hvx, hvy, hvz, hvX, Finset.disjoint_left.mp hdisjXY hvX, Finset.disjoint_left.mp hdisjXZ hvX,
              ite_false, ite_true, or_self, true_or, Nat.sub_zero]
          · by_cases hvY : v ∈ Y
            · simp only [hvx, hvy, hvz, hvX, hvY, Finset.disjoint_left.mp hdisjYZ hvY,
                ite_false, ite_true, or_self, true_or, or_true, Nat.sub_zero]
            · by_cases hvZ : v ∈ Z
              · simp only [hvx, hvy, hvz, hvX, hvY, hvZ, ite_false, ite_true, or_self, or_true, Nat.sub_zero]
              · simp only [hvx, hvy, hvz, hvX, hvY, hvZ, ite_false, or_self, Nat.sub_zero]
  have hXYZ_ev : ∀ v, v ∈ X ∨ v ∈ Y ∨ v ∈ Z → v ∈ evenActive G := fun v hv => by
    rcases hv with h | h | h
    · exact (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase h)).1).2
    · exact (mem_evenNbr_iff_bs.mp (mem_of_mem_erase (mem_of_mem_erase h))).2
    · exact (mem_evenNbr_iff_bs.mp (mem_sdiff.mp (mem_of_mem_erase h)).1).2
  have hodd_all : ∀ v ∈ nbr H x ∪ nbr H y ∪ nbr H z ∪ X ∪ Y ∪ Z, (nbr H v).card % 2 = 1 := by
    intro v hv
    have hv_not_xyz : v ≠ x ∧ v ≠ y ∧ v ≠ z := by
      refine ⟨?_, ?_, ?_⟩
      · intro rfl; rcases mem_union.mp hv with h1 | hZ
        · rcases mem_union.mp h1 with h2 | hY
          · rcases mem_union.mp h2 with h3 | hX
            · rcases mem_union.mp h3 with h4 | hnz
              · rcases mem_union.mp h4 with hnx | hny
                · exact ((mem_nbr H).mp hnx).1.1.1.1.ne rfl
                · exact ((mem_nbr H).mp hny).2 (Set.mem_insert_iff.mpr (Or.inl Sym2.eq_swap))
              · exact hno_xz ((mem_nbr H).mp hnz).1.1.1.1.symm
            · exact hX_out.1 hX
          · exact hY_out.1 hY
        · exact hZ_out.1 hZ
      · intro rfl; rcases mem_union.mp hv with h1 | hZ
        · rcases mem_union.mp h1 with h2 | hY
          · rcases mem_union.mp h2 with h3 | hX
            · rcases mem_union.mp h3 with h4 | hnz
              · rcases mem_union.mp h4 with hnx | hny
                · exact ((mem_nbr H).mp hnx).2 (Set.mem_insert _ _)
                · exact ((mem_nbr H).mp hny).1.1.1.1.ne rfl
              · exact ((mem_nbr H).mp hnz).2 (Set.mem_insert_of_mem _ Sym2.eq_swap)
            · exact hX_out.2.1 hX
          · exact hY_out.2.1 hY
        · exact hZ_out.2.1 hZ
      · intro rfl; rcases mem_union.mp hv with h1 | hZ
        · rcases mem_union.mp h1 with h2 | hY
          · rcases mem_union.mp h2 with h3 | hX
            · rcases mem_union.mp h3 with h4 | hnz
              · rcases mem_union.mp h4 with hnx | hny
                · exact hno_xz ((mem_nbr H).mp hnx).1.1.1.1
                · exact ((mem_nbr H).mp hny).2 (Set.mem_insert_of_mem _ rfl)
              · exact ((mem_nbr H).mp hnz).1.1.1.1.ne rfl
            · exact hX_out.2.2 hX
          · exact hY_out.2.2 hY
        · exact hZ_out.2.2 hZ
    rw [hdegH v, if_neg hv_not_xyz.1, if_neg hv_not_xyz.2.1, if_neg hv_not_xyz.2.2]
    by_cases hvXYZ : v ∈ X ∨ v ∈ Y ∨ v ∈ Z
    · rw [if_pos hvXYZ]; have := mem_evenActive_iff_bs.mp (hXYZ_ev v hvXYZ); omega
    · rw [if_neg hvXYZ]; push Not at hvXYZ
      rcases mem_union.mp hv with h1 | hZ
      · rcases mem_union.mp h1 with h2 | hY
        · rcases mem_union.mp h2 with h3 | hX
          · rcases mem_union.mp h3 with h4 | hnz
            · rcases mem_union.mp h4 with hnx | hny
              · have hGxv : G.Adj x v := ((mem_nbr H).mp hnx).1.1.1.1
                have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGxv.symm⟩
                by_contra hne
                have hvAx : v ∈ evenNbr G x := mem_evenNbr_iff_bs.mpr ⟨hGxv, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩
                by_cases hvAy : v ∈ evenNbr G y
                · exact hvXYZ.2.1 (mem_erase.mpr ⟨hv_not_xyz.2.2, mem_erase.mpr ⟨hv_not_xyz.1, hvAy⟩⟩)
                · exact hvXYZ.1 (mem_erase.mpr ⟨hv_not_xyz.2.1, mem_sdiff.mpr ⟨hvAx, hvAy⟩⟩)
              · have hGyv : G.Adj y v := ((mem_nbr H).mp hny).1.1.1.1
                have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨y, (mem_nbr G).mpr hGyv.symm⟩
                by_contra hne
                exact hvXYZ.2.1 (mem_erase.mpr ⟨hv_not_xyz.2.2, mem_erase.mpr ⟨hv_not_xyz.1,
                  mem_evenNbr_iff_bs.mpr ⟨hGyv, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩⟩⟩)
            · have hGzv : G.Adj z v := ((mem_nbr H).mp hnz).1.1.1.1
              have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨z, (mem_nbr G).mpr hGzv.symm⟩
              by_contra hne
              have hvAz : v ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨hGzv, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩
              by_cases hvAy : v ∈ evenNbr G y
              · exact hvXYZ.2.1 (mem_erase.mpr ⟨hv_not_xyz.2.2, mem_erase.mpr ⟨hv_not_xyz.1, hvAy⟩⟩)
              · exact hvXYZ.2.2 (mem_erase.mpr ⟨hv_not_xyz.2.1, mem_sdiff.mpr ⟨hvAz, hvAy⟩⟩)
          · exact (hvXYZ.1 hX).elim
        · exact (hvXYZ.2.1 hY).elim
      · exact (hvXYZ.2.2 hZ).elim
  have hx_ev0 : evenNbr H x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hxw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    have := hodd_all w (by simp [(mem_nbr H).mpr hxw]); have := (mem_evenActive_iff_bs.mp hwE).2; omega
  have hy_ev0 : evenNbr H y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hyw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    have := hodd_all w (by simp [(mem_nbr H).mpr hyw]); have := (mem_evenActive_iff_bs.mp hwE).2; omega
  have hz_ev0 : evenNbr H z = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hzw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    have := hodd_all w (by simp [(mem_nbr H).mpr hzw]); have := (mem_evenActive_iff_bs.mp hwE).2; omega
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  have hSH0 : SETCompCount H = 0 := by
    have hdel : ∀ v : V, v ≠ x ∧ v ≠ y ∧ v ≠ z → ∀ u, (u = x ∨ u = y ∨ u = z) → G.Adj v u → ¬ H.Adj v u →
        (u = x ∧ v ∈ X) ∨ (u = y ∧ v ∈ Y) ∨ (u = z ∧ v ∈ Z) := by
      intro v hv u hu hGu hno
      rcases hu with rfl | rfl | rfl
      · left; refine ⟨rfl, ?_⟩; by_contra hvX; apply hno
        refine ⟨⟨⟨⟨hGu, fun ⟨t, ht, hEq⟩ => ?_⟩, fun ⟨t, _, hEq⟩ => ?_⟩, fun ⟨t, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hv.1 h1; exact hvX ht
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.2.2 h1; exact hxz h2
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.2.1 h1; exact hxy.ne h2
        · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hEq
          rcases hEq with hEq | hEq <;> rw [Sym2.eq_iff] at hEq <;> rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv.1 h1
          · exact hv.2.1 h1
          · exact hv.2.1 h1
          · exact hv.2.2 h1
      · right; left; refine ⟨rfl, ?_⟩; by_contra hvY; apply hno
        refine ⟨⟨⟨⟨hGu, fun ⟨t, _, hEq⟩ => ?_⟩, fun ⟨t, _, hEq⟩ => ?_⟩, fun ⟨t, ht, hEq⟩ => ?_⟩, fun hEq => ?_⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.1 h1; exact hxy.ne h2.symm
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.2.2 h1; exact hyz.ne h2
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hv.2.1 h1; exact hvY ht
        · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hEq
          rcases hEq with hEq | hEq <;> rw [Sym2.eq_iff] at hEq <;> rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv.1 h1
          · exact hv.2.1 h1
          · exact hv.2.1 h1
          · exact hv.2.2 h1
      · right; right; refine ⟨rfl, ?_⟩; by_contra hvZ; apply hno
        refine ⟨⟨⟨⟨hGu, fun ⟨t, _, hEq⟩ => ?_⟩, fun ⟨t, ht, hEq⟩ => ?_⟩, fun ⟨t, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.1 h1; exact hxz h2.symm
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hv.2.2 h1; exact hvZ ht
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.2.1 h1; exact hyz.ne h2.symm
        · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hEq
          rcases hEq with hEq | hEq <;> rw [Sym2.eq_iff] at hEq <;> rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv.1 h1
          · exact hv.2.1 h1
          · exact hv.2.1 h1
          · exact hv.2.2 h1
    refine SETCompCount_zero_of_even_cut hconn hnoSET hnocut id Function.injective_id {x, y, z}
      (fun K hK => Finset.disjoint_right.mpr fun t ht => by
        simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl
        · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hK (by rw [hx_ev0, card_empty]; omega)
        · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hK (by rw [hy_ev0, card_empty]; omega)
        · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hK (by rw [hz_ev0, card_empty]; omega))
      (fun t _ => ⟨t, rfl⟩)
      (fun u v hu hv => by
        simp only [mem_insert, mem_singleton, not_or] at hu hv
        refine ⟨fun h => h.1.1.1.1, fun hG => ⟨⟨⟨⟨hG, fun ⟨t, _, hEq⟩ => ?_⟩, fun ⟨t, _, hEq⟩ => ?_⟩, fun ⟨t, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu.1 h1; exact hv.1 h2
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu.2.2 h1; exact hv.2.2 h2
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu.2.1 h1; exact hv.2.1 h2
        · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hEq
          rcases hEq with hEq | hEq <;> rw [Sym2.eq_iff] at hEq <;> rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu.1 h1
          · exact hu.2.1 h1
          · exact hu.2.1 h1
          · exact hu.2.2 h1)
      (fun v hv u1 hu1 hG hnotH => by
        simp only [mem_insert, mem_singleton, not_or] at hv; simp only [mem_insert, mem_singleton] at hu1
        rcases hdel v hv u1 hu1 hG hnotH with ⟨rfl, hvX⟩ | ⟨rfl, hvY⟩ | ⟨rfl, hvZ⟩
        · refine ⟨hodd_all v (by simp [hvX]), hxE, fun u2 hu2 hG2 hno2 => ?_⟩
          simp only [mem_insert, mem_singleton] at hu2
          rcases hdel v hv u2 hu2 hG2 hno2 with ⟨rfl, _⟩ | ⟨rfl, hvY⟩ | ⟨rfl, hvZ⟩; rfl
          · exact (Finset.disjoint_left.mp hdisjXY hvX hvY).elim
          · exact (Finset.disjoint_left.mp hdisjXZ hvX hvZ).elim
        · refine ⟨hodd_all v (by simp [hvY]), hyE, fun u2 hu2 hG2 hno2 => ?_⟩
          simp only [mem_insert, mem_singleton] at hu2
          rcases hdel v hv u2 hu2 hG2 hno2 with ⟨rfl, hvX⟩ | ⟨rfl, _⟩ | ⟨rfl, hvZ⟩
          · exact (Finset.disjoint_left.mp hdisjXY hvX hvY).elim
          · rfl
          · exact (Finset.disjoint_left.mp hdisjYZ hvY hvZ).elim
        · refine ⟨hodd_all v (by simp [hvZ]), hzE, fun u2 hu2 hG2 hno2 => ?_⟩
          simp only [mem_insert, mem_singleton] at hu2
          rcases hdel v hv u2 hu2 hG2 hno2 with ⟨rfl, hvX⟩ | ⟨rfl, hvY⟩ | ⟨rfl, _⟩
          · exact (Finset.disjoint_left.mp hdisjXZ hvX hvZ).elim
          · exact (Finset.disjoint_left.mp hdisjYZ hvY hvZ).elim
          · rfl)
      (fun W0 hSET0 hW0_nb hbad hnotH => by
        -- Prove `Scut.card <= 3 <= 5` since `k_t <= 4` on `T0 = evenActive (restrictGraph G W0)`!
        right; left
        let Scut := W0.filter fun v => ∃ u ∉ W0, G.Adj v u
        by_cases hSc0 : Scut.card = 0
        · change Scut.card ≤ 5; omega
        · obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < Scut.card)
          obtain ⟨hv0W0, u0, hu0W0, hv0u0⟩ := mem_filter.mp hv0
          have hv0_nb : v0 ≠ x ∧ v0 ≠ y ∧ v0 ≠ z := by simpa [mem_insert, mem_singleton, not_or] using hW0_nb v0 hv0W0
          have hu0_in : u0 = x ∨ u0 = y ∨ u0 = z := by simpa [mem_insert, mem_singleton] using hbad v0 hv0W0 u0 hu0W0 hv0u0
          have hv0_XYZ : v0 ∈ X ∨ v0 ∈ Y ∨ v0 ∈ Z := by
            rcases hdel v0 hv0_nb u0 hu0_in hv0u0 (hnotH v0 hv0W0 u0 hu0W0) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have hu0_4 : u0 ∈ evenActive G ∧ (evenNbr G u0).card = 4 := by
            rcases hu0_in with rfl | rfl | rfl; exact ⟨hxE, hx4⟩; exact ⟨hyE, hy4⟩; exact ⟨hzE, hz4⟩
          let T0 := evenActive (restrictGraph G W0)
          have hT0_3 : T0.card = 3 := hSET0.2.1
          have hT0_sub : T0 ⊆ W0 := fun t ht => by
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (mem_evenActive_iff_bs.mp ht).1; exact ((mem_nbr _).mp hw).2.1
          have hT0_evG : ∀ t ∈ T0, t ∈ evenActive G := fun t ht => by
            have htW0 := hT0_sub ht
            have ht_nb : t ≠ x ∧ t ≠ y ∧ t ≠ z := by simpa [mem_insert, mem_singleton, not_or] using hW0_nb t htW0
            have hnbr_eq : nbr G t = nbr (restrictGraph G W0) t := by
              ext w; simp only [mem_nbr, restrictGraph]
              refine ⟨fun hG => ⟨hG, htW0, ?_⟩, fun h => h.1⟩
              by_contra hwW0
              have hw_in : w = x ∨ w = y ∨ w = z := by simpa [mem_insert, mem_singleton] using hbad t htW0 w hwW0 hG
              have ht_XYZ : t ∈ X ∨ t ∈ Y ∨ t ∈ Z := by
                rcases hdel t ht_nb w hw_in hG (hnotH t htW0 w hwW0) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
              -- If `t ∈ X ∪ Y ∪ Z`, then `(nbr (restrictGraph G W0) t).card = (nbr H t).card` is odd, impossible!
              have ht_odd : (nbr H t).card % 2 = 1 := hodd_all t (by rcases ht_XYZ with h | h | h <;> simp [h])
              -- Actually even simpler: `t` has `>= 1` edge to `{x, y, z}` not in `W0`, wait: `nbr G t` is even and `(nbr (restrictGraph G W0) t).card` is even,
              -- AND `t` has `<= 1` edge leaving `W0` because `X, Y, Z` are pairwise disjoint!
              have hdeg_G_ev := (mem_evenActive_iff_bs.mp (hXYZ_ev t ht_XYZ)).2
              have huniq_out : ∀ w2 ∉ W0, G.Adj t w2 → w2 = w := fun w2 hw2 hG2 => by
                have hw2_in : w2 = x ∨ w2 = y ∨ w2 = z := by simpa [mem_insert, mem_singleton] using hbad t htW0 w2 hw2 hG2
                rcases hdel t ht_nb w hw_in hG (hnotH t htW0 w hwW0) with ⟨rfl, hX⟩ | ⟨rfl, hY⟩ | ⟨rfl, hZ⟩ <;>
                rcases hdel t ht_nb w2 hw2_in hG2 (hnotH t htW0 w2 hw2) with ⟨rfl, hX2⟩ | ⟨rfl, hY2⟩ | ⟨rfl, hZ2⟩
                · rfl
                · exact (Finset.disjoint_left.mp hdisjXY hX hY2).elim
                · exact (Finset.disjoint_left.mp hdisjXZ hX hZ2).elim
                · exact (Finset.disjoint_left.mp hdisjXY hX2 hY).elim
                · rfl
                · exact (Finset.disjoint_left.mp hdisjYZ hY hZ2).elim
                · exact (Finset.disjoint_left.mp hdisjXZ hX2 hZ).elim
                · exact (Finset.disjoint_left.mp hdisjYZ hY2 hZ).elim
                · rfl
              have hnbr_ins : nbr G t = insert w (nbr (restrictGraph G W0) t) := by
                ext q; simp only [mem_nbr, mem_insert, restrictGraph]
                exact ⟨fun hq => by by_cases hqW : q ∈ W0; exact Or.inr ⟨hq, htW0, hqW⟩; exact Or.inl (huniq_out q hqW hq),
                  by rintro (rfl | h); exact hG; exact h.1⟩
              have hw_not : w ∉ nbr (restrictGraph G W0) t := fun h => hwW0 ((mem_nbr _).mp h).2.2
              have hc : (nbr G t).card = (nbr (restrictGraph G W0) t).card + 1 := by rw [hnbr_ins, card_insert_of_notMem hw_not]
              have ht_evC := (mem_evenActive_iff_bs.mp ht).2; omega
            rw [mem_evenActive_iff_bs, hnbr_eq]; exact mem_evenActive_iff_bs.mp ht
          have hSc_evG : ∀ v ∈ Scut, v ∈ evenActive G ∧ (nbr (restrictGraph G W0) v).card % 2 = 1 := fun v hv => by
            obtain ⟨hvW0, u, huW0, hvu⟩ := mem_filter.mp hv
            have hv_nb : v ≠ x ∧ v ≠ y ∧ v ≠ z := by simpa [mem_insert, mem_singleton, not_or] using hW0_nb v hvW0
            have hu_in : u = x ∨ u = y ∨ u = z := by simpa [mem_insert, mem_singleton] using hbad v hvW0 u huW0 hvu
            have hv_XYZ : v ∈ X ∨ v ∈ Y ∨ v ∈ Z := by
              rcases hdel v hv_nb u hu_in hvu (hnotH v hvW0 u huW0) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            have huniq_out : ∀ w2 ∉ W0, G.Adj v w2 → w2 = u := fun w2 hw2 hG2 => by
              have hw2_in : w2 = x ∨ w2 = y ∨ w2 = z := by simpa [mem_insert, mem_singleton] using hbad v hvW0 w2 hw2 hG2
              rcases hdel v hv_nb u hu_in hvu (hnotH v hvW0 u huW0) with ⟨rfl, hX⟩ | ⟨rfl, hY⟩ | ⟨rfl, hZ⟩ <;>
              rcases hdel v hv_nb w2 hw2_in hG2 (hnotH v hvW0 w2 hw2) with ⟨rfl, hX2⟩ | ⟨rfl, hY2⟩ | ⟨rfl, hZ2⟩
              · rfl
              · exact (Finset.disjoint_left.mp hdisjXY hX hY2).elim
              · exact (Finset.disjoint_left.mp hdisjXZ hX hZ2).elim
              · exact (Finset.disjoint_left.mp hdisjXY hX2 hY).elim
              · rfl
              · exact (Finset.disjoint_left.mp hdisjYZ hY hZ2).elim
              · exact (Finset.disjoint_left.mp hdisjXZ hX2 hZ).elim
              · exact (Finset.disjoint_left.mp hdisjYZ hY2 hZ).elim
              · rfl
            have hnbr_ins : nbr G v = insert u (nbr (restrictGraph G W0) v) := by
              ext q; simp only [mem_nbr, mem_insert, restrictGraph]
              exact ⟨fun hq => by by_cases hqW : q ∈ W0; exact Or.inr ⟨hq, hvW0, hqW⟩; exact Or.inl (huniq_out q hqW hq),
                by rintro (rfl | h); exact hvu; exact h.1⟩
            have hu_not : u ∉ nbr (restrictGraph G W0) v := fun h => huW0 ((mem_nbr _).mp h).2.2
            have hc : (nbr G v).card = (nbr (restrictGraph G W0) v).card + 1 := by rw [hnbr_ins, card_insert_of_notMem hu_not]
            have hvEG := hXYZ_ev v hv_XYZ
            exact ⟨hvEG, by have := (mem_evenActive_iff_bs.mp hvEG).2; omega⟩
          -- No `t ∈ T0` can have `(evenNbr G t).card ∈ {5, 6}` since `t` connects in `J(G)` to `u0` (`k = 4`)!
          have hT0_le4 : ∀ t ∈ T0, (evenNbr G t).card ≤ 4 := fun t ht => by
            have htEG := hT0_evG t ht
            have h6 := hmax6 t htEG
            obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by have := hSET0.2.2.2 v0 (hSc_evG v0 hv0).2; omega : 0 < (evenNbr (restrictGraph G W0) v0).card)
            obtain ⟨hv0t0, ht0T0⟩ := mem_evenNbr_iff_bs.mp ht0
            have hnot_comp : ∀ m, (m = 6 ∨ m = 7) → ¬ IsEvenCliqueComp G (insert t (evenNbr G t)) m := fun m hm hK => by
              have ht_in : t ∈ insert t (evenNbr G t) := mem_insert_self t _
              have ht0_in : t0 ∈ insert t (evenNbr G t) := by
                by_cases htt0 : t = t0; exact htt0 ▸ ht_in
                exact mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨(hSET0.2.2.1 t ht t0 ht0T0 htt0).1, hT0_evG t0 ht0T0⟩)
              have hv0_in : v0 ∈ insert t (evenNbr G t) := by
                rw [← (hK.2 t0 ht0_in).2.1]; exact mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hv0t0.1.symm, (hSc_evG v0 hv0).1⟩)
              have hu0_in : u0 ∈ insert t (evenNbr G t) := by
                rw [← (hK.2 v0 hv0_in).2.1]; exact mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hv0u0, hu0_4.1⟩)
              have hEq := congrArg Finset.card (hK.2 u0 hu0_in).2.1
              rw [card_insert_of_notMem (fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl), hK.1, hu0_4.2] at hEq
              rcases hm with rfl | rfl <;> omega
            have hne6 : (evenNbr G t).card ≠ 6 := fun h => hnot_comp 7 (Or.inr rfl) (hK7 t htEG h)
            have hne5 : (evenNbr G t).card ≠ 5 := fun h => hnot_comp 6 (Or.inl rfl) (hK6 t htEG h)
            omega
          have hdisj_TS : Disjoint T0 Scut := Finset.disjoint_left.mpr fun v hvT hvS => by
            have := (hSc_evG v hvS).2; have := (mem_evenActive_iff_bs.mp hvT).2; omega
          have hsum_le12 : ∑ t ∈ T0, (evenNbr G t).card ≤ 12 := by
            calc ∑ t ∈ T0, (evenNbr G t).card ≤ ∑ _t ∈ T0, 4 := Finset.sum_le_sum hT0_le4
              _ = 12 := by simp [hT0_3]
          have hsum_ge : 6 + 2 * Scut.card ≤ ∑ t ∈ T0, (evenNbr G t).card := by
            have hper_t : ∀ t ∈ T0, 2 + (Scut.filter fun v => G.Adj t v).card ≤ (evenNbr G t).card := fun t ht => by
              have hsub : T0.erase t ∪ (Scut.filter fun v => G.Adj t v) ⊆ evenNbr G t := fun w hw => by
                rcases mem_union.mp hw with h1 | h2
                · exact mem_evenNbr_iff_bs.mpr ⟨(hSET0.2.2.1 t ht w (mem_of_mem_erase h1) (mem_erase.mp h1).1.symm).1,
                    hT0_evG w (mem_of_mem_erase h1)⟩
                · exact mem_evenNbr_iff_bs.mpr ⟨(mem_filter.mp h2).2, (hSc_evG w (mem_filter.mp h2).1).1⟩
              have hdisj_t := hdisj_TS.mono (erase_subset t T0) (filter_subset (fun v => G.Adj t v) Scut)
              have hc := card_le_card hsub
              rw [Finset.card_union_of_disjoint hdisj_t, card_erase_of_mem ht, hT0_3] at hc; omega
            have hdbl : ∑ t ∈ T0, (Scut.filter fun v => G.Adj t v).card = ∑ v ∈ Scut, (T0.filter fun t => G.Adj v t).card := by
              have h1 : ∀ t ∈ T0, (Scut.filter fun v => G.Adj t v).card = ∑ v ∈ Scut, (if G.Adj t v then 1 else 0) :=
                fun t _ => by rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
              have h2 : ∀ v ∈ Scut, (T0.filter fun t => G.Adj v t).card = ∑ t ∈ T0, (if G.Adj t v then 1 else 0) :=
                fun v _ => by
                  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
                  refine Finset.sum_congr (by ext t; simp [adj_comm]) (fun _ _ => rfl)
              rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
            have hper_v : ∀ v ∈ Scut, 2 ≤ (T0.filter fun t => G.Adj v t).card := fun v hv => by
              have h2 := hSET0.2.2.2 v (hSc_evG v hv).2
              refine h2.trans (card_le_card fun t ht => ?_)
              obtain ⟨hvt, htT⟩ := mem_evenNbr_iff_bs.mp ht; exact mem_filter.mpr ⟨htT, hvt.1⟩
            calc 6 + 2 * Scut.card = (∑ _t ∈ T0, 2) + ∑ _v ∈ Scut, 2 := by simp [hT0_3, mul_comm]
              _ ≤ (∑ _t ∈ T0, 2) + ∑ v ∈ Scut, (T0.filter fun t => G.Adj v t).card :=
                  Nat.add_le_add_left (Finset.sum_le_sum hper_v) _
              _ = ∑ t ∈ T0, (2 + (Scut.filter fun v => G.Adj t v).card) := by rw [← hdbl, Finset.sum_add_distrib]
              _ ≤ ∑ t ∈ T0, (evenNbr G t).card := Finset.sum_le_sum hper_t
          change Scut.card ≤ 5; omega)
  have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
    refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) id Function.injective_id fun u hu h5 => ?_
    have hux : u ≠ x := fun h => by subst h; rw [hx_ev0, card_empty] at h5; omega
    have huy : u ≠ y := fun h => by subst h; rw [hy_ev0, card_empty] at h5; omega
    have huz : u ≠ z := fun h => by subst h; rw [hz_ev0, card_empty] at h5; omega
    have huXYZ : ¬ (u ∈ X ∨ u ∈ Y ∨ u ∈ Z) := fun h => by
      have := (mem_evenActive_iff_bs.mp hu).2
      have := hodd_all u (by rcases h with h | h | h <;> simp [h]); omega
    refine ⟨u, rfl, ?_⟩
    ext t; simp only [id, Finset.image_id, mem_nbr, H, deleteStar, deleteEdges, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun h => h.1.1.1.1, fun hG => ⟨⟨⟨⟨hG, fun ⟨q, hq, hEq⟩ => ?_⟩, fun ⟨q, hq, hEq⟩ => ?_⟩, fun ⟨q, hq, hEq⟩ => ?_⟩, fun hEq => ?_⟩⟩
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hux h1; exact huXYZ (Or.inl hq)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact huz h1; exact huXYZ (Or.inr (Or.inr hq))
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact huy h1; exact huXYZ (Or.inr (Or.inl hq))
    · rcases hEq with hEq | hEq <;> rw [Sym2.eq_iff] at hEq <;> rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hux h1
      · exact huy h1
      · exact huy h1
      · exact huz h1
  have hscore_lt : scoreLambda5_8 H + 8 ≤ scoreLambda5_8 G := by
    have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
    rw [hSH0, Nat.cast_zero, add_zero] at h1; rw [hSG0, Nat.cast_zero, add_zero] at h2
    let i := (evenNbr G x ∩ evenNbr G y).card
    let j := (evenNbr G z ∩ evenNbr G y).card
    let d_fn : V → ℤ := fun v =>
      if v = x then (i : ℤ)
      else if v = z then (j : ℤ)
      else if v ∈ X ∨ v ∈ Y ∨ v ∈ Z then 1 else 0
    have hd_sum : ∑ v : V, d_fn v = 8 := by
      have hsp : ∑ v : V, d_fn v =
          (∑ v : V, if v = x then (i : ℤ) else 0) +
          (∑ v : V, if v = z then (j : ℤ) else 0) +
          (∑ v : V, if v ∈ X ∪ (Y ∪ Z) then (1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvx : v = x; subst hvx; simp [d_fn, hxz, hX_out.1, hY_out.1, hZ_out.1]
        by_cases hvz : v = z; subst hvz; simp [d_fn, hvx, hX_out.2.2, hY_out.2.2, hZ_out.2.2]
        simp [d_fn, hvx, hvz, mem_union]
      rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
        Finset.sum_ite_eq' Finset.univ z, if_pos (mem_univ z),
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisjXY, hdisjXZ⟩),
        Finset.card_union_of_disjoint hdisjYZ, hXc, hZc, hY2]
      omega
    have hle : (∑ v : V, vWeight5_8 (nbr H v).card) + ∑ v : V, d_fn v ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [hdegH v]
      by_cases hvx : v = x
      · subst hvx; simp only [d_fn, ite_true]
        have h6 := hno_pure4 v hxE hx4; have hev := mem_evenActive_iff_bs.mp hxE
        rw [vWeight5_8_even_pos hev.1 hev.2]; unfold vWeight5_8; split_ifs <;> omega
      · by_cases hvy : v = y
        · subst hvy; simp only [d_fn, hvx, hX_out.2.1, hY_out.2.1, hZ_out.2.1, hyz.ne, ite_false, ite_true, or_self, add_zero]
          have h6 := hno_pure4 v hyE hy4; have hev := mem_evenActive_iff_bs.mp hyE
          rw [vWeight5_8_even_pos hev.1 hev.2, vWeight5_8_even_pos (by omega) (by omega)]
        · by_cases hvz : v = z
          · subst hvz; simp only [d_fn, hvx, hvy, ite_false, ite_true]
            have h6 := hno_pure4 v hzE hz4; have hev := mem_evenActive_iff_bs.mp hzE
            rw [vWeight5_8_even_pos hev.1 hev.2]; unfold vWeight5_8; split_ifs <;> omega
          · by_cases hvXYZ : v ∈ X ∨ v ∈ Y ∨ v ∈ Z
            · simp only [d_fn, hvx, hvy, hvz, hvXYZ, ite_false, ite_true]
              have := mem_evenActive_iff_bs.mp (hXYZ_ev v hvXYZ)
              exact le_of_eq (vWeight5_8_even_sub_one this.1 this.2)
            · simp only [d_fn, hvx, hvy, hvz, hvXYZ, ite_false, add_zero, le_refl]
    omega
  exact ⟨V, inferInstance, H, 1, Or.inl (by omega), hscore_lt,
    restore_three_centre_path hxy hyz hxz hno_xz (by omega) (by omega) (by omega)
      hXsub hYsub hZsub hX_out hY_out hZ_out hdisjXY hdisjXZ hdisjYZ hno_xZ hno_zX hno_yX hno_yZ hodd_all⟩

/-- **Local Reduction 6 (`red_sep_deg4_twin`):**
    Adjacent `k = 4` twins (cost `0`, drop `+8 > 0`)! -/
private lemma red_sep_deg4_twin {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoEvenSETCut5_8 G)
    (hmax6 : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 6)
    (hK7 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → IsEvenCliqueComp G (insert v (evenNbr G v)) 7)
    (hK6 : ∀ v ∈ evenActive G, (evenNbr G v).card = 5 → IsEvenCliqueComp G (insert v (evenNbr G v)) 6)
    (hTwin : Deg4TwinConfig G) :
    ReductionLambda5_8 G := by
  obtain ⟨x, y, hxE, hyE, hxy, hx4, hy4, hdisj, hX_sees, hY_sees⟩ := hTwin
  let X := (evenNbr G x).erase y
  let Y := (evenNbr G y).erase x
  let H := deleteStar (deleteStar G y Y) x X
  have hy_Ax : y ∈ evenNbr G x := mem_evenNbr_iff_bs.mpr ⟨hxy, hyE⟩
  have hx_Ay : x ∈ evenNbr G y := mem_evenNbr_iff_bs.mpr ⟨hxy.symm, hxE⟩
  have hX3 : X.card = 3 := by rw [card_erase_of_mem hy_Ax, hx4]
  have hY3 : Y.card = 3 := by rw [card_erase_of_mem hx_Ay, hy4]
  have hxX : x ∉ X := fun h => (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).1.ne rfl
  have hyX : y ∉ X := notMem_erase y _
  have hxY : x ∉ Y := notMem_erase x _
  have hyY : y ∉ Y := fun h => (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).1.ne rfl
  have hXsub : X ⊆ nbr G x := (erase_subset _ _).trans (filter_subset _ _)
  have hYsub : Y ⊆ nbr G y := (erase_subset _ _).trans (filter_subset _ _)
  have hno_xY : ∀ u ∈ Y, ¬ G.Adj x u := fun u hu hxu =>
    Finset.disjoint_left.mp hdisj
      (mem_erase.mpr ⟨fun h => hyY (h ▸ hu), mem_evenNbr_iff_bs.mpr ⟨hxu, (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hu)).2⟩⟩) hu
  have hno_yX : ∀ u ∈ X, ¬ G.Adj y u := fun u hu hyu =>
    Finset.disjoint_right.mp hdisj
      (mem_erase.mpr ⟨fun h => hxX (h ▸ hu), mem_evenNbr_iff_bs.mpr ⟨hyu, (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hu)).2⟩⟩) hu
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then (nbr G x).card - 3
      else if v = y then (nbr G y).card - 3
      else if v ∈ X ∨ v ∈ Y then (nbr G v).card - 1
      else (nbr G v).card := by
    intro v
    have hX_H1 : X ⊆ nbr (deleteStar G y Y) x := fun u hu => by
      rw [mem_nbr]; refine ⟨(mem_nbr G).mp (hXsub hu), ?_⟩
      rintro ⟨t, htY, hEq⟩; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxy.ne h1; exact hxY (h1 ▸ htY)
    change (nbr (deleteStar (deleteStar G y Y) x X) v).card = _
    rw [card_nbr_deleteStar hX_H1 v, card_nbr_deleteStar hYsub x, card_nbr_deleteStar hYsub v, hX3, hY3]
    by_cases hvx : v = x; rw [hvx]; simp only [hxX, hxY, hxy.ne, ite_true, ite_false]
    by_cases hvy : v = y; rw [hvy]; simp only [hxy.ne.symm, hyX, hyY, ite_true, ite_false]
    by_cases hvX : v ∈ X
    · have hvY : v ∉ Y := Finset.disjoint_left.mp hdisj hvX; simp only [hvx, hvy, hvX, hvY, ite_false, ite_true, true_or]
    · by_cases hvY : v ∈ Y <;> simp only [hvx, hvy, hvX, hvY, ite_false, ite_true, or_true, or_self]
  have hXY_ev : ∀ v, v ∈ X ∨ v ∈ Y → v ∈ evenActive G := fun v hv => by
    rcases hv with h | h <;> exact (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).2
  have hodd_x : (nbr H x).card % 2 = 1 := by
    rw [hdegH x, if_pos rfl]; have := mem_evenActive_iff_bs.mp hxE
    have : 4 ≤ (nbr G x).card := hx4 ▸ card_le_card (filter_subset _ _); omega
  have hodd_y : (nbr H y).card % 2 = 1 := by
    rw [hdegH y, if_neg hxy.ne.symm, if_pos rfl]; have := mem_evenActive_iff_bs.mp hyE
    have : 4 ≤ (nbr G y).card := hy4 ▸ card_le_card (filter_subset _ _); omega
  have hodd_nbr : ∀ v ∈ nbr H x ∪ nbr H y ∪ X ∪ Y, (nbr H v).card % 2 = 1 := by
    intro v hv
    by_cases hvx : v = x; rw [hvx]; exact hodd_x
    by_cases hvy : v = y; rw [hvy]; exact hodd_y
    rw [hdegH v, if_neg hvx, if_neg hvy]
    by_cases hvXY : v ∈ X ∨ v ∈ Y
    · rw [if_pos hvXY]; have := mem_evenActive_iff_bs.mp (hXY_ev v hvXY); omega
    · rw [if_neg hvXY]; push Not at hvXY
      rcases mem_union.mp hv with h1 | hY
      · rcases mem_union.mp h1 with h2 | hX
        · rcases mem_union.mp h2 with hnx | hny
          · have hGxv : G.Adj x v := ((mem_nbr H).mp hnx).1.1
            have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGxv.symm⟩
            by_contra hne
            exact hvXY.1 (mem_erase.mpr ⟨hvy, mem_evenNbr_iff_bs.mpr ⟨hGxv, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩⟩)
          · have hGyv : G.Adj y v := ((mem_nbr H).mp hny).1.1
            have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨y, (mem_nbr G).mpr hGyv.symm⟩
            by_contra hne
            exact hvXY.2 (mem_erase.mpr ⟨hvx, mem_evenNbr_iff_bs.mpr ⟨hGyv, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩⟩)
        · exact (hvXY.1 hX).elim
      · exact (hvXY.2 hY).elim
  have hx_ev0 : evenNbr H x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hxw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    have := hodd_nbr w (by simp [(mem_nbr H).mpr hxw]); have := (mem_evenActive_iff_bs.mp hwE).2; omega
  have hy_ev0 : evenNbr H y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hyw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    have := hodd_nbr w (by simp [(mem_nbr H).mpr hyw]); have := (mem_evenActive_iff_bs.mp hwE).2; omega
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  have hSH0 : SETCompCount H = 0 := by
    refine SETCompCount_zero_of_even_cut hconn hnoSET hnocut id Function.injective_id {x, y}
      (fun K hK => Finset.disjoint_right.mpr fun t ht => by
        simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
        · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hK (by rw [hx_ev0, card_empty]; omega)
        · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hK (by rw [hy_ev0, card_empty]; omega))
      (fun t _ => ⟨t, rfl⟩)
      (fun u v hu hv => by
        simp only [mem_insert, mem_singleton, not_or] at hu hv
        refine ⟨fun h => h.1.1, fun hG => ⟨⟨hG, fun ⟨z, _, hEq⟩ => ?_⟩, fun ⟨z, _, hEq⟩ => ?_⟩⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu.2 h1; exact hv.2 h2
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu.1 h1; exact hv.1 h2)
      (fun v hv u1 hu1 hG hnotH => by
        simp only [mem_insert, mem_singleton, not_or] at hv; simp only [mem_insert, mem_singleton] at hu1
        have hdel : ∀ u, u = x ∨ u = y → G.Adj v u → ¬ H.Adj v u → (u = x ∧ v ∈ X) ∨ (u = y ∧ v ∈ Y) := by
          intro u hu hGu hno
          rcases hu with rfl | rfl
          · left; refine ⟨rfl, ?_⟩; by_contra hvX; apply hno
            refine ⟨⟨hGu, fun ⟨z, _, hEq⟩ => ?_⟩, fun ⟨z, hz, hEq⟩ => ?_⟩
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.2 h1; exact hxy.ne h2
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hv.1 h1; exact hvX hz
          · right; refine ⟨rfl, ?_⟩; by_contra hvY; apply hno
            refine ⟨⟨hGu, fun ⟨z, hz, hEq⟩ => ?_⟩, fun ⟨z, _, hEq⟩ => ?_⟩
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hv.2 h1; exact hvY hz
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.1 h1; exact hxy.ne h2.symm
        rcases hdel u1 hu1 hG hnotH with ⟨rfl, hvX⟩ | ⟨rfl, hvY⟩
        · refine ⟨hodd_nbr v (by simp [hvX]), hxE, fun u2 hu2 hG2 hno2 => ?_⟩
          simp only [mem_insert, mem_singleton] at hu2
          rcases hdel u2 hu2 hG2 hno2 with ⟨rfl, _⟩ | ⟨rfl, hvY⟩; rfl
          exact (Finset.disjoint_left.mp hdisj hvX hvY).elim
        · refine ⟨hodd_nbr v (by simp [hvY]), hyE, fun u2 hu2 hG2 hno2 => ?_⟩
          simp only [mem_insert, mem_singleton] at hu2
          rcases hdel u2 hu2 hG2 hno2 with ⟨rfl, hvX⟩ | ⟨rfl, _⟩
          exact (Finset.disjoint_left.mp hdisj hvX hvY).elim; rfl)
      (fun W0 _ _ hbad _ => Or.inl (by
        have hsub : (Finset.univ.filter fun u => u ∉ W0 ∧ ∃ v ∈ W0, G.Adj v u) ⊆ {x, y} := fun u hu => by
          obtain ⟨_, huW0, v, hvW0, hvu⟩ := mem_filter.mp hu; exact hbad v hvW0 u huW0 hvu
        exact (card_le_card hsub).trans (Finset.card_le_two)))
  have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
    refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) id Function.injective_id fun u hu h5 => ?_
    have hux : u ≠ x := fun h => by subst h; rw [hx_ev0, card_empty] at h5; omega
    have huy : u ≠ y := fun h => by subst h; rw [hy_ev0, card_empty] at h5; omega
    have huXY : ¬ (u ∈ X ∨ u ∈ Y) := fun h => by
      have := (mem_evenActive_iff_bs.mp hu).2; have := hodd_nbr u (by rcases h with h | h <;> simp [h]); omega
    refine ⟨u, rfl, ?_⟩
    ext t; simp only [id, Finset.image_id, mem_nbr, H, deleteStar, deleteEdges, Set.mem_ofPred_eq]
    refine ⟨fun h => h.1.1, fun hG => ⟨⟨hG, fun ⟨z, hz, hEq⟩ => ?_⟩, fun ⟨z, hz, hEq⟩ => ?_⟩⟩
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact huy h1; exact huXY (Or.inr hz)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hux h1; exact huXY (Or.inl hz)
  have hscore_lt : scoreLambda5_8 H + 8 ≤ scoreLambda5_8 G := by
    have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
    rw [hSH0, Nat.cast_zero, add_zero] at h1; rw [hSG0, Nat.cast_zero, add_zero] at h2
    let d_fn : V → ℤ := fun v => if v = x ∨ v = y ∨ v ∈ X ∨ v ∈ Y then 1 else 0
    have hd_sum : ∑ v : V, d_fn v = 8 := by
      have hU : (Finset.univ.filter fun v : V => v = x ∨ v = y ∨ v ∈ X ∨ v ∈ Y) = insert x (insert y (X ∪ Y)) := by ext v; simp
      have hcard8 : (insert x (insert y (X ∪ Y))).card = 8 := by
        rw [card_insert_of_notMem (by simp [hxy.ne, hxX, hxY]),
          card_insert_of_notMem (by simp [hyX, hyY]), Finset.card_union_of_disjoint hdisj, hX3, hY3]
      calc ∑ v : V, d_fn v = ∑ _v ∈ Finset.univ.filter (fun v : V => v = x ∨ v = y ∨ v ∈ X ∨ v ∈ Y), (1 : ℤ) := by rw [Finset.sum_filter]
        _ = 8 := by rw [hU, Finset.sum_const, nsmul_eq_mul, mul_one, hcard8]; norm_num
    have hle : (∑ v : V, vWeight5_8 (nbr H v).card) + ∑ v : V, d_fn v ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [hdegH v]
      by_cases hvx : v = x
      · subst hvx; simp only [d_fn, ite_true, true_or]
        have hev := mem_evenActive_iff_bs.mp hxE; have : 4 ≤ (nbr G v).card := hx4 ▸ card_le_card (filter_subset _ _)
        rw [vWeight5_8_even_pos hev.1 hev.2, vWeight5_8_odd (by omega)]; norm_num
      · by_cases hvy : v = y
        · subst hvy; simp only [d_fn, hvx, ite_false, ite_true, true_or, or_true]
          have hev := mem_evenActive_iff_bs.mp hyE; have : 4 ≤ (nbr G v).card := hy4 ▸ card_le_card (filter_subset _ _)
          rw [vWeight5_8_even_pos hev.1 hev.2, vWeight5_8_odd (by omega)]; norm_num
        · by_cases hvXY : v ∈ X ∨ v ∈ Y
          · simp only [d_fn, hvx, hvy, hvXY, ite_false, ite_true, or_true]
            have := mem_evenActive_iff_bs.mp (hXY_ev v hvXY)
            exact le_of_eq (vWeight5_8_even_sub_one this.1 this.2)
          · simp only [d_fn, hvx, hvy, hvXY, ite_false, or_self, add_zero, le_refl]
    omega
  have hXY_le4 : ∀ u ∈ X ∪ Y, (evenNbr G u).card ≤ 4 := fun u hu => by
    have huE : u ∈ evenActive G := by rcases mem_union.mp hu with h | h <;> exact (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).2
    have h6 := hmax6 u huE
    have hne_c : ∀ c ∈ ({x, y} : Finset V), u ∈ evenNbr G c → (evenNbr G u).card ≠ 6 ∧ (evenNbr G u).card ≠ 5 := by
      intro c hc huc
      have hcE : c ∈ evenActive G := by rcases mem_insert.mp hc with rfl | h'; exact hxE; rw [mem_singleton.mp h']; exact hyE
      have hc4 : (evenNbr G c).card = 4 := by rcases mem_insert.mp hc with rfl | h'; exact hx4; rw [mem_singleton.mp h']; exact hy4
      have hcu : c ∈ evenNbr G u := mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp huc).1.symm, hcE⟩
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hEq := ((hK7 u huE h).2 c (mem_insert_of_mem hcu)).2.1
        have := congrArg Finset.card hEq
        rw [card_insert_of_notMem (fun h' => (mem_evenNbr_iff_bs.mp h').1.ne rfl), (hK7 u huE h).1, hc4] at this; omega
      · have hEq := ((hK6 u huE h).2 c (mem_insert_of_mem hcu)).2.1
        have := congrArg Finset.card hEq
        rw [card_insert_of_notMem (fun h' => (mem_evenNbr_iff_bs.mp h').1.ne rfl), (hK6 u huE h).1, hc4] at this; omega
    rcases mem_union.mp hu with h | h
    · have := hne_c x (mem_insert_self _ _) (mem_of_mem_erase h); omega
    · have := hne_c y (mem_insert_of_mem (mem_singleton_self _)) (mem_of_mem_erase h); omega
  have hsub_ev : ∀ a : V, ∀ w : V, w ∈ nbr G a → w ≠ x → w ≠ y →
      ((nbr H w).card % 2 = 0 ∨ w ∈ X ∨ w ∈ Y) → w ∈ evenNbr G a := by
    intro a w hw hwx hwy hcond
    refine mem_evenNbr_iff_bs.mpr ⟨(mem_nbr G).mp hw, ?_⟩
    rcases hcond with h0 | hwX | hwY
    · by_cases hwXY : w ∈ X ∨ w ∈ Y
      · exact hXY_ev w hwXY
      · rw [hdegH w, if_neg hwx, if_neg hwy, if_neg hwXY] at h0
        exact mem_evenActive_iff_bs.mpr ⟨card_pos.mpr ⟨a, (mem_nbr G).mpr ((mem_nbr G).mp hw).symm⟩, h0⟩
    · exact hXY_ev w (Or.inl hwX)
    · exact hXY_ev w (Or.inr hwY)
  have hdegX : ∀ a ∈ X, ∀ b ∈ Y,
      ((nbr G a).filter fun w => w ≠ x ∧ w ≠ b ∧ ((nbr H w).card % 2 = 0 ∨ w ∈ X ∨ w ∈ Y)).card ≤ 2 := by
    intro a ha b hb
    have hsub : ((nbr G a).filter fun w => w ≠ x ∧ w ≠ b ∧ ((nbr H w).card % 2 = 0 ∨ w ∈ X ∨ w ∈ Y)) ⊆
        ((evenNbr G a).erase x).erase b := fun w hw => by
      obtain ⟨hwn, hwx, hwb, hcond⟩ := mem_filter.mp hw
      have hwy : w ≠ y := fun h => hno_yX a ha (h ▸ ((mem_nbr G).mp hwn).symm)
      exact mem_erase.mpr ⟨hwb, mem_erase.mpr ⟨hwx, hsub_ev a w hwn hwx hwy hcond⟩⟩
    have hx_in_a : x ∈ evenNbr G a := mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp (mem_of_mem_erase ha)).1.symm, hxE⟩
    have hka4 := hXY_le4 a (mem_union_left _ ha)
    by_cases h4 : (evenNbr G a).card = 4
    · have hb_in_a : b ∈ (evenNbr G a).erase x := mem_erase.mpr ⟨fun h => hxY (h ▸ hb), hX_sees a ha h4 hb⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hb_in_a, card_erase_of_mem hx_in_a, h4])
    · exact (card_le_card hsub).trans ((card_erase_le).trans (by rw [card_erase_of_mem hx_in_a]; omega))
  have hdegY : ∀ b ∈ Y, ∀ a ∈ X,
      ((nbr G b).filter fun w => w ≠ y ∧ w ≠ a ∧ ((nbr H w).card % 2 = 0 ∨ w ∈ X ∨ w ∈ Y)).card ≤ 2 := by
    intro b hb a ha
    have hsub : ((nbr G b).filter fun w => w ≠ y ∧ w ≠ a ∧ ((nbr H w).card % 2 = 0 ∨ w ∈ X ∨ w ∈ Y)) ⊆
        ((evenNbr G b).erase y).erase a := fun w hw => by
      obtain ⟨hwn, hwy, hwa, hcond⟩ := mem_filter.mp hw
      have hwx : w ≠ x := fun h => hno_xY b hb (h ▸ ((mem_nbr G).mp hwn).symm)
      exact mem_erase.mpr ⟨hwa, mem_erase.mpr ⟨hwy, hsub_ev b w hwn hwx hwy hcond⟩⟩
    have hy_in_b : y ∈ evenNbr G b := mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp (mem_of_mem_erase hb)).1.symm, hyE⟩
    have hkb4 := hXY_le4 b (mem_union_right _ hb)
    by_cases h4 : (evenNbr G b).card = 4
    · have ha_in_b : a ∈ (evenNbr G b).erase y := mem_erase.mpr ⟨fun h => hyX (h ▸ ha), hY_sees b hb h4 ha⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem ha_in_b, card_erase_of_mem hy_in_b, h4])
    · exact (card_le_card hsub).trans ((card_erase_le).trans (by rw [card_erase_of_mem hy_in_b]; omega))
  exact ⟨V, inferInstance, H, 0, Or.inl (by omega), by omega,
    restore_deg4_twin hxy hX3 hY3 hxX hyX hxY hyY hdisj hXsub hYsub hno_xY hno_yX
      ⟨hodd_x, hodd_y, hodd_nbr⟩ hdegX hdegY⟩

/-- **Local Reduction 7 (`red_sep_1leaf_F`):**
    1-leaf `(F)` crossing reduction (cost `0`, drop `+3 > 0`)! -/
private lemma red_sep_1leaf_F {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoEvenSETCut5_8 G)
    {x f : V} {Z : Finset V}
    (hxE : x ∈ evenActive G) (hfE : f ∈ evenActive G)
    (hZ5 : Z.card = 5) (hZsub : Z ⊆ evenNbr G x)
    (hfx : f ≠ x) (hfZ : f ∉ Z)
    (hAx_sub : evenNbr G x ⊆ insert f Z)
    (hcross : CrossingTest G Z (fun z => ((evenNbr G z).erase x).erase f)) :
    ReductionLambda5_8 G := by
  let G1 := attachLeaf G f
  let Z1 : Finset (Option V) := Z.image some
  let H := deleteStar G1 (some x) Z1
  have hZ_nbr : Z ⊆ nbr G x := hZsub.trans (filter_subset _ _)
  have hxZ : x ∉ Z := fun h => ((mem_nbr G).mp (hZ_nbr h)).ne rfl
  have hZ1_5 : Z1.card = 5 := by rw [card_image_of_injective _ (Option.some_injective V), hZ5]
  have hZ1_sub : Z1 ⊆ nbr G1 (some x) := fun u hu => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu; exact (mem_nbr G1).mpr ((mem_nbr G).mp (hZ_nbr hz))
  have hx_not_Z1 : some x ∉ Z1 := fun h => by obtain ⟨z, hz, hEq⟩ := mem_image.mp h; exact hxZ (Option.some.inj hEq ▸ hz)
  have hdegH_none : (nbr H none).card = 1 := by
    change (nbr (deleteStar G1 (some x) Z1) none).card = 1
    rw [card_nbr_deleteStar hZ1_sub none, if_neg (by simp), if_neg (by simp [Z1]), card_nbr_attachLeaf_none]
  have hdegH_some : ∀ v : V, (nbr H (some v)).card =
      if v = x then (nbr G x).card - 5
      else if v = f then (nbr G f).card + 1
      else if v ∈ Z then (nbr G v).card - 1
      else (nbr G v).card := fun v => by
    change (nbr (deleteStar G1 (some x) Z1) (some v)).card = _
    rw [card_nbr_deleteStar hZ1_sub (some v), card_nbr_attachLeaf_some G f x, card_nbr_attachLeaf_some G f v, hZ1_5]
    have hm : some v ∈ Z1 ↔ v ∈ Z := by simp [Z1]
    by_cases hvx : v = x; rw [hvx]; simp [hfx.symm]
    by_cases hvf : v = f; subst hvf; simp [hfx, hm, hfZ]
    by_cases hvZ : v ∈ Z <;> simp [hvx, hvf, hm, hvZ]
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp (hZsub hz)).2
  have hH_none_f : H.Adj (some f) none := ⟨rfl, fun ⟨t, _, hEq⟩ => by
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hfx (Option.some.inj h1); cases h2⟩
  have hx_ev0 : evenNbr H (some x) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    obtain ⟨hxu, huE⟩ := mem_evenNbr_iff_bs.mp hu
    cases u with
    | none => have := (mem_evenActive_iff_bs.mp huE).2; rw [hdegH_none] at this; omega
    | some v =>
      have hvx : v ≠ x := fun h => hxu.1.ne (congrArg some h.symm)
      have hvZ : v ∉ Z := fun h => hxu.2 ⟨some v, mem_image.mpr ⟨v, h, rfl⟩, rfl⟩
      have hev := (mem_evenActive_iff_bs.mp huE).2
      rw [hdegH_some v, if_neg hvx] at hev
      by_cases hvf : v = f
      · subst hvf; rw [if_pos rfl] at hev; have := (mem_evenActive_iff_bs.mp hfE).2; omega
      · rw [if_neg hvf, if_neg hvZ] at hev
        have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hxu.1.symm⟩
        rcases mem_insert.mp (hAx_sub (mem_evenNbr_iff_bs.mpr ⟨hxu.1, mem_evenActive_iff_bs.mpr ⟨hpos, hev⟩⟩)) with h | h
        · exact hvf h
        · exact hvZ h
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  have hSH0 : SETCompCount H = 0 := by
    refine SETCompCount_zero_of_even_cut hconn hnoSET hnocut Option.some (Option.some_injective V)
      {none, some x, some f}
      (fun C hC => Finset.disjoint_right.mpr fun t ht => by
        have hnone_out : none ∉ C := not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by
          have : (evenNbr H none).card ≤ (nbr H none).card :=
            card_le_card fun w hw => (mem_nbr H).mpr (mem_evenNbr_iff_bs.mp hw).1
          rw [hdegH_none] at this; omega)
        simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl
        · exact hnone_out
        · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hx_ev0, card_empty]; omega)
        · exact not_mem_isSETComp5_8_of_adj_not_mem hC hH_none_f hnone_out)
      (fun t ht => by cases t with | none => exact (ht (by simp)).elim | some v => exact ⟨v, rfl⟩)
      (fun u v hu hv => by
        simp only [mem_insert, mem_singleton, Option.some.injEq, not_or] at hu hv
        refine ⟨fun h => h.1, fun hG => ⟨hG, fun ⟨z, _, hEq⟩ => ?_⟩⟩
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hu.2.1 (Option.some.inj h1)
        · exact hv.2.1 (Option.some.inj h2))
      (fun v hv u1 hu1 hG hnotH => by
        simp only [mem_insert, mem_singleton, Option.some.injEq, not_or] at hv
        simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or] at hu1
        rcases hu1 with rfl | rfl
        · have hvZ : v ∈ Z := by
            by_contra hnot; exact hnotH ⟨hG, fun ⟨z, hz, hEq⟩ => by
              rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hv.2.1 (Option.some.inj h1)
              · obtain ⟨w, hw, hEq2⟩ := mem_image.mp hz; exact hnot (Option.some.inj (h1.trans hEq2.symm) ▸ hw)⟩
          refine ⟨by rw [hdegH_some v, if_neg hv.2.1, if_neg hv.2.2, if_pos hvZ]; have := hZeven v hvZ; omega, hxE,
            fun u2 hu2 hG2 hnotH2 => by
              simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or] at hu2
              rcases hu2 with rfl | rfl; rfl
              exfalso; apply hnotH2; refine ⟨hG2, fun ⟨z, _, hEq⟩ => ?_⟩
              rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hv.2.1 (Option.some.inj h1)
              · exact hfx (Option.some.inj h2)⟩
        · exfalso; apply hnotH; refine ⟨hG, fun ⟨z, _, hEq⟩ => ?_⟩
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hv.2.1 (Option.some.inj h1)
          · exact hfx (Option.some.inj h2))
      (fun W0 _ hnb hbad hnotH => Or.inl (by
        have hsub : (Finset.univ.filter fun u => u ∉ W0 ∧ ∃ v ∈ W0, G.Adj v u) ⊆ {x} := fun u hu => by
          obtain ⟨_, huW0, v, hvW0, hvu⟩ := mem_filter.mp hu
          have hv' : v ≠ x ∧ v ≠ f := by
            have := hnb v hvW0; simp only [mem_insert, mem_singleton, Option.some.injEq, not_or] at this; exact this.2
          have hu' : u = x ∨ u = f := by
            have := hbad v hvW0 u huW0 hvu
            simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or] at this; exact this
          rcases hu' with h1 | h1
          · rw [h1]; exact mem_singleton_self x
          · rw [h1] at huW0 hvu; exfalso; apply hnotH v hvW0 f huW0; refine ⟨hvu, fun ⟨z, _, hEq⟩ => ?_⟩
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1', _⟩ | ⟨_, h2⟩
            · exact hv'.1 (Option.some.inj h1')
            · exact hfx (Option.some.inj h2)
        exact (card_le_card hsub).trans (by simp)))
  have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
    refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) Option.some (Option.some_injective V) fun w hw h5 => ?_
    cases w with
    | none => have := (mem_evenActive_iff_bs.mp hw).2; rw [hdegH_none] at this; omega
    | some v =>
      have hvx : v ≠ x := fun h => by subst h; rw [hx_ev0, card_empty] at h5; omega
      have hvf : v ≠ f := fun h => by
        subst h; have := (mem_evenActive_iff_bs.mp hw).2; rw [hdegH_some v, if_neg hvx, if_pos rfl] at this
        have := (mem_evenActive_iff_bs.mp hfE).2; omega
      have hvZ : v ∉ Z := fun h => by
        have := (mem_evenActive_iff_bs.mp hw).2; rw [hdegH_some v, if_neg hvx, if_neg hvf, if_pos h] at this
        have := hZeven v h; omega
      refine ⟨v, rfl, ?_⟩
      ext t; cases t with
      | none =>
        simp only [mem_nbr, mem_image, reduceCtorEq, and_false, exists_false, iff_false]
        intro hH; exact hvf (by simpa [G1, attachLeaf] using hH.1)
      | some u =>
        simp only [mem_nbr, mem_image, Option.some.injEq, exists_eq_right, H, deleteStar, deleteEdges,
          Set.mem_ofPred_eq, G1, attachLeaf]
        refine ⟨fun h => h.1, fun hG => ⟨hG, fun ⟨z, hz, hEq⟩ => ?_⟩⟩
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hvx (Option.some.inj h1)
        · obtain ⟨z', hz', hEq2⟩ := mem_image.mp hz; exact hvZ (Option.some.inj (h1.trans hEq2.symm) ▸ hz')
  have hscore_lt : scoreLambda5_8 H + 3 ≤ scoreLambda5_8 G := by
    have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
    rw [hSH0, Nat.cast_zero, add_zero] at h1; rw [hSG0, Nat.cast_zero, add_zero] at h2
    rw [Fintype.sum_option, hdegH_none, vWeight5_8_one] at h1
    let d_fn : V → ℤ := fun v => if v = x ∨ v = f ∨ v ∈ Z then 1 else 0
    have hd_sum : ∑ v : V, d_fn v = 7 := by
      have hU : (Finset.univ.filter fun v : V => v = x ∨ v = f ∨ v ∈ Z) = insert x (insert f Z) := by ext v; simp
      have hc7 : (insert x (insert f Z)).card = 7 := by
        rw [card_insert_of_notMem (by simp [hfx.symm, hxZ]), card_insert_of_notMem hfZ, hZ5]
      calc ∑ v : V, d_fn v = ∑ _v ∈ Finset.univ.filter (fun v : V => v = x ∨ v = f ∨ v ∈ Z), (1 : ℤ) := by rw [Finset.sum_filter]
        _ = 7 := by rw [hU, Finset.sum_const, nsmul_eq_mul, mul_one, hc7]; norm_num
    have hle : (∑ v : V, vWeight5_8 (nbr H (some v)).card) + ∑ v : V, d_fn v ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [hdegH_some v]
      by_cases hvx : v = x
      · subst hvx; simp only [d_fn, ite_true, true_or]
        have hev := mem_evenActive_iff_bs.mp hxE; have : 5 ≤ (nbr G v).card := hZ5 ▸ card_le_card hZ_nbr
        rw [vWeight5_8_even_pos hev.1 hev.2, vWeight5_8_odd (by omega)]; norm_num
      · by_cases hvf : v = f
        · subst hvf; simp only [d_fn, hvx, ite_false, ite_true, true_or, or_true]
          exact le_of_eq (vWeight5_8_even_add_one (mem_evenActive_iff_bs.mp hfE).1 (mem_evenActive_iff_bs.mp hfE).2)
        · by_cases hvZ : v ∈ Z
          · simp only [d_fn, hvx, hvf, hvZ, ite_false, ite_true, or_true]
            exact le_of_eq (vWeight5_8_even_sub_one (hZeven v hvZ).1 (hZeven v hvZ).2)
          · simp only [d_fn, hvx, hvf, hvZ, ite_false, or_self, add_zero, le_refl]
    omega
  refine ⟨Option V, inferInstance, H, 0, Or.inl (by omega), by omega, fun P0 hP0 => ?_⟩
  have hfresh : FreshStar H (some x) Z1 := ⟨hx_not_Z1, fun u hu h => h.2 ⟨u, hu, rfl⟩⟩
  have hx_oddH : (nbr H (some x)).card % 2 = 1 := by
    rw [hdegH_some x, if_pos rfl]
    have := mem_evenActive_iff_bs.mp hxE; have : 5 ≤ (nbr G x).card := hZ5 ▸ card_le_card hZ_nbr; omega
  have hends : ∀ u ∈ nbr H (some x) ∪ Z1, 0 < ends P0 u := fun u hu => by
    apply deg_odd_imp_ends_pos hP0
    cases u with
    | none => rw [hdegH_none]
    | some v =>
      rcases mem_union.mp hu with hvH | hvZ1
      · have hv_adj : H.Adj (some x) (some v) := (mem_nbr H).mp hvH
        have hvx : v ≠ x := fun h => hv_adj.1.ne (congrArg some h.symm)
        have hvZ : v ∉ Z := fun h => hv_adj.2 ⟨some v, mem_image.mpr ⟨v, h, rfl⟩, rfl⟩
        rw [hdegH_some v, if_neg hvx]
        by_cases hvf : v = f
        · subst hvf; rw [if_pos rfl]; have := mem_evenActive_iff_bs.mp hfE; omega
        · rw [if_neg hvf, if_neg hvZ]
          have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hv_adj.1.symm⟩
          by_contra hne
          rcases mem_insert.mp (hAx_sub (mem_evenNbr_iff_bs.mpr ⟨hv_adj.1, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)) with h | h
          · exact hvf h
          · exact hvZ h
      · obtain ⟨z, hz, hEq⟩ := mem_image.mp hvZ1
        have hzv : z = v := Option.some.inj hEq; subst hzv
        rw [hdegH_some z, if_neg (fun h : z = x => hxZ (h ▸ hz)), if_neg (fun h : z = f => hfZ (h ▸ hz)), if_pos hz]
        have := hZeven z hz; omega
  let B1 : Option V → Finset (Option V) := fun u =>
    match u with | some z => (((evenNbr G z).erase x).erase f).image some | none => ∅
  have hB1_cover : ∀ u ∈ Z1, ∀ t, H.Adj u t → (ends P0 t = 0 ∨ t ∈ Z1) → t ∈ B1 u := by
    intro u hu t hut ht
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    cases t with
    | none =>
      rcases ht with h0 | hZ1
      · have := deg_odd_imp_ends_pos hP0 (by rw [hdegH_none]); omega
      · obtain ⟨_, _, hEq⟩ := mem_image.mp hZ1; cases hEq
    | some w =>
      have hwx : w ≠ x := fun h => hut.2 ⟨some z, mem_image.mpr ⟨z, hz, rfl⟩, h ▸ Sym2.eq_swap⟩
      have hwf : w ≠ f := by
        rcases ht with h0 | hZ1
        · intro h; subst h
          have := deg_odd_imp_ends_pos hP0 (by rw [hdegH_some w, if_neg hfx, if_pos rfl]; have := mem_evenActive_iff_bs.mp hfE; omega)
          omega
        · obtain ⟨w', hw', hEq⟩ := mem_image.mp hZ1; rw [← Option.some.inj hEq]; exact fun h => hfZ (h ▸ hw')
      have hwE : w ∈ evenActive G := by
        rcases ht with h0 | hZ1
        · by_cases hwZ : w ∈ Z
          · exact (mem_evenNbr_iff_bs.mp (hZsub hwZ)).2
          · have hm := mixed_degree_eq ((pathDecomposition_iff_mixed_nil H P0).mp hP0) (some w)
            rw [hdegH_some w, if_neg hwx, if_neg hwf, if_neg hwZ, h0] at hm
            exact mem_evenActive_iff_bs.mpr ⟨card_pos.mpr ⟨z, (mem_nbr G).mpr hut.1.symm⟩, by omega⟩
        · obtain ⟨w', hw', hEq⟩ := mem_image.mp hZ1; rw [← Option.some.inj hEq]; exact (mem_evenNbr_iff_bs.mp (hZsub hw')).2
      exact mem_image.mpr ⟨w, mem_erase.mpr ⟨hwf, mem_erase.mpr ⟨hwx, mem_evenNbr_iff_bs.mpr ⟨hut.1, hwE⟩⟩⟩, rfl⟩
  have hcross1 : ∀ u1 u2 v1 v2 : Option V, u1 ∈ Z1 → u2 ∈ Z1 → v1 ∈ Z1 → v2 ∈ Z1 →
      u1 ≠ u2 → u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 → v1 ≠ v2 →
      ∃ a b : Option V,
        ((a ∈ ({u1, u2} : Finset (Option V)) ∧ b ∈ ({v1, v2} : Finset (Option V))) ∨
         (a ∈ ({v1, v2} : Finset (Option V)) ∧ b ∈ ({u1, u2} : Finset (Option V)))) ∧
        (B1 a).card ≤ 3 + (if H.Adj a b then 1 else 0) ∧
        (B1 b).card ≤ 2 + (if H.Adj a b then 1 else 0) := by
    intro u1 u2 v1 v2 hu1 hu2 hv1 hv2 h1 h2 h3 h4 h5 h6
    obtain ⟨u1', hu1', rfl⟩ := mem_image.mp hu1; obtain ⟨u2', hu2', rfl⟩ := mem_image.mp hu2
    obtain ⟨v1', hv1', rfl⟩ := mem_image.mp hv1; obtain ⟨v2', hv2', rfl⟩ := mem_image.mp hv2
    obtain ⟨a, b, hside, hBa, hBb⟩ := hcross u1' u2' v1' v2' hu1' hu2' hv1' hv2'
      (fun h => h1 (congrArg some h)) (fun h => h2 (congrArg some h)) (fun h => h3 (congrArg some h))
      (fun h => h4 (congrArg some h)) (fun h => h5 (congrArg some h)) (fun h => h6 (congrArg some h))
    have hax : a ≠ x := by
      rcases hside with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases mem_insert.mp ha with rfl | h'
      · exact fun h => hxZ (h ▸ hu1')
      · rw [mem_singleton.mp h']; exact fun h => hxZ (h ▸ hu2')
      · exact fun h => hxZ (h ▸ hv1')
      · rw [mem_singleton.mp h']; exact fun h => hxZ (h ▸ hv2')
    have hbx : b ≠ x := by
      rcases hside with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rcases mem_insert.mp hb with rfl | h'
      · exact fun h => hxZ (h ▸ hv1')
      · rw [mem_singleton.mp h']; exact fun h => hxZ (h ▸ hv2')
      · exact fun h => hxZ (h ▸ hu1')
      · rw [mem_singleton.mp h']; exact fun h => hxZ (h ▸ hu2')
    have hiff : H.Adj (some a) (some b) ↔ G.Adj a b := ⟨fun h => h.1, fun h => ⟨h, fun ⟨t, _, hEq⟩ => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h', _⟩ | ⟨_, h'⟩
      · exact hax (Option.some.inj h')
      · exact hbx (Option.some.inj h')⟩⟩
    refine ⟨some a, some b, ?_, ?_, ?_⟩
    · rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; exact ⟨by rcases mem_insert.mp ha with rfl | h; simp; rw [mem_singleton.mp h]; simp,
          by rcases mem_insert.mp hb with rfl | h; simp; rw [mem_singleton.mp h]; simp⟩
      · right; exact ⟨by rcases mem_insert.mp ha with rfl | h; simp; rw [mem_singleton.mp h]; simp,
          by rcases mem_insert.mp hb with rfl | h; simp; rw [mem_singleton.mp h]; simp⟩
    · simp only [B1, card_image_of_injective _ (Option.some_injective V), if_congr hiff rfl rfl]; exact hBa
    · simp only [B1, card_image_of_injective _ (Option.some_injective V), if_congr hiff rfl rfl]; exact hBb
  obtain ⟨R, hR, hRlen⟩ :=
    restore_five_crossing hP0 hfresh hZ1_5 (deg_odd_imp_ends_pos hP0 hx_oddH)
      (fun u hu => hends u (by convert hu)) hB1_cover
      (fun u1 u2 v1 v2 hu1 hu2 hv1 hv2 h1 h2 h3 h4 h5 h6 => by
        obtain ⟨a, b, hside, hBa, hBb⟩ := hcross1 u1 u2 v1 v2 hu1 hu2 hv1 hv2 h1 h2 h3 h4 h5 h6
        exact ⟨a, b, by convert hside, hBa, hBb⟩)
  rw [addStar_deleteStar_eq hZ1_sub] at hR
  obtain ⟨P, hP, hPlen⟩ := clip_leaf G f R hR
  exact ⟨P, hP, by omega⟩

/-- Shared ambient lift + SET-count/packing helper for `H4TwoLeafConfig` (`l = 1` or `l = 2`). -/
private lemma h4_ambient_sep {W : Type u} [Fintype W] {G : SimpleGraph V} {Gaug : SimpleGraph W}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoEvenSETCut5_8 G)
    (ι : V → W) (hι : Function.Injective ι)
    {x b w : V} {L : Finset V}
    (hxE : x ∈ evenActive G) (hx5 : (evenNbr G x).card = 5)
    (hbE : b ∈ evenActive G) (hwE : w ∈ evenActive G) (hbw : G.Adj b w)
    (hb_out : b ∉ insert x (evenNbr G x)) (hw_out : w ∉ insert x (evenNbr G x))
    (hL_spec : ∀ f ∈ L, f ∈ evenActive G ∧ f ∉ insert x (evenNbr G x) ∧ f ≠ b ∧ f ≠ w)
    (hb_nbrs : ∀ u ∈ evenNbr G b, u ∈ evenNbr G x ∨ u = w ∨ u ∈ L)
    (hcross : CrossingTest G (evenNbr G x) (fun z => (((evenNbr G z).erase x).erase b) \ L))
    (haug_adj : ∀ u v : V, Gaug.Adj (ι u) (ι v) ↔ G.Adj u v)
    (haug_no_leaf_outside : ∀ u : V, u ∉ L → ∀ t : W, Gaug.Adj (ι u) t → ∃ v : V, t = ι v)
    (haug_leaf_of_L : ∀ f ∈ L, ∃ t : W, (∀ u : V, t ≠ ι u) ∧ Gaug.Adj (ι f) t)
    (haug_degL : ∀ f ∈ L, (nbr Gaug (ι f)).card = (nbr G f).card + 1)
    (haug_degOther : ∀ u : V, u ∉ L → (nbr Gaug (ι u)).card = (nbr G u).card)
    (haug_degNew : ∀ t : W, (∀ u : V, t ≠ ι u) → (nbr Gaug t).card = 1) :
    let H := deleteEdges (deleteStar Gaug (ι x) ((evenNbr G x).image ι)) {s(ι b, ι w)}
    SETCompCount H = 0 ∧ maxSepPackingWeight H ≤ maxSepPackingWeight G ∧ Lift H Gaug 0 := by
  let Z := evenNbr G x
  let Z1 := Z.image ι
  let F := deleteStar Gaug (ι x) Z1
  let H := deleteEdges F {s(ι b, ι w)}
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hbx : b ≠ x := fun h => hb_out (h.symm ▸ mem_insert_self x _)
  have hwx : w ≠ x := fun h => hw_out (h.symm ▸ mem_insert_self x _)
  have hbZ : b ∉ Z := fun h => hb_out (mem_insert_of_mem h)
  have hwZ : w ∉ Z := fun h => hw_out (mem_insert_of_mem h)
  have hx_notL : x ∉ L := fun h => (hL_spec x h).2.1 (mem_insert_self x _)
  have hb_notL : b ∉ L := fun h => (hL_spec b h).2.2.1 rfl
  have hw_notL : w ∉ L := fun h => (hL_spec w h).2.2.2 rfl
  have hZ1_5 : Z1.card = 5 := by rw [card_image_of_injective _ hι, hx5]
  have hZ1_sub : Z1 ⊆ nbr Gaug (ι x) := fun t ht => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    exact (mem_nbr Gaug).mpr ((haug_adj x z).mpr (mem_evenNbr_iff_bs.mp hz).1)
  have hF_bw : F.Adj (ι b) (ι w) := ⟨(haug_adj b w).mpr hbw, fun ⟨t, _, hEq⟩ => by
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h1⟩; exact hbx (hι h1); exact hwx (hι h1)⟩
  have hdegF : ∀ t : W, (nbr F t).card =
      if t = ι x then (nbr Gaug (ι x)).card - 5
      else if t ∈ Z1 then (nbr Gaug t).card - 1
      else (nbr Gaug t).card := fun t => by
    change (nbr (deleteStar Gaug (ι x) Z1) t).card = _; rw [card_nbr_deleteStar hZ1_sub t, hZ1_5]
  have hdegH : ∀ t : W, (nbr H t).card =
      if t = ι x then (nbr G x).card - 5
      else if t = ι b then (nbr G b).card - 1
      else if t = ι w then (nbr G w).card - 1
      else if t ∈ Z1 then (nbr Gaug t).card - 1
      else (nbr Gaug t).card := fun t => by
    change (nbr (deleteEdges F {s(ι b, ι w)}) t).card = _
    rw [card_nbr_deleteEdge hF_bw t, hdegF t]
    by_cases htx : t = ι x
    · subst htx; simp [hι.ne hbx.symm, hι.ne hwx.symm, haug_degOther x hx_notL]
    · by_cases htb : t = ι b
      · subst htb; have hbZ1 : ι b ∉ Z1 := fun h => by obtain ⟨z, hz, hEq⟩ := mem_image.mp h; exact hbZ (hι hEq ▸ hz)
        simp [htx, hbZ1, haug_degOther b hb_notL]
      · by_cases htw : t = ι w
        · subst htw; have hwZ1 : ι w ∉ Z1 := fun h => by obtain ⟨z, hz, hEq⟩ := mem_image.mp h; exact hwZ (hι hEq ▸ hz)
          simp [htx, htb, hwZ1, haug_degOther w hw_notL]
        · by_cases htZ1 : t ∈ Z1 <;> simp [htx, htb, htw, htZ1]
  have hZ_oddH : ∀ t ∈ Z1, (nbr H t).card % 2 = 1 := fun t ht => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    have hz_notL : z ∉ L := fun h => (hL_spec z h).2.1 (mem_insert_of_mem hz)
    have hzx : z ≠ x := fun h => hxZ (h ▸ hz)
    have hzb : z ≠ b := fun h => hbZ (h ▸ hz)
    have hzw : z ≠ w := fun h => hwZ (h ▸ hz)
    rw [hdegH (ι z), if_neg (hι.ne hzx), if_neg (hι.ne hzb),
      if_neg (hι.ne hzw), if_pos ht, haug_degOther z hz_notL]
    have := mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2; omega
  have hx_oddH : (nbr H (ι x)).card % 2 = 1 := by
    rw [hdegH (ι x), if_pos rfl]; have := mem_evenActive_iff_bs.mp hxE
    have : 5 ≤ (nbr G x).card := hx5 ▸ card_le_card (filter_subset _ _); omega
  have hb_oddH : (nbr H (ι b)).card % 2 = 1 := by
    rw [hdegH (ι b), if_neg (hι.ne hbx), if_pos rfl]; have := mem_evenActive_iff_bs.mp hbE; omega
  have hw_oddH : (nbr H (ι w)).card % 2 = 1 := by
    rw [hdegH (ι w), if_neg (hι.ne hwx), if_neg (hι.ne hbw.ne.symm), if_pos rfl]; have := mem_evenActive_iff_bs.mp hwE; omega
  have hbnbr_odd : ∀ t ∈ nbr H (ι b), (nbr H t).card % 2 = 1 := fun t ht => by
    have hHt : H.Adj (ι b) t := (mem_nbr H).mp ht
    obtain ⟨u, rfl⟩ := haug_no_leaf_outside b hb_notL t hHt.1.1
    have hGbu : G.Adj b u := (haug_adj b u).mp hHt.1.1
    have huw : u ≠ w := fun h => hHt.2 (h ▸ rfl)
    have hux : u ≠ x := fun h => hb_out (mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨(h ▸ hGbu).symm, hbE⟩))
    by_cases huZ : u ∈ Z
    · exact hZ_oddH (ι u) (mem_image.mpr ⟨u, huZ, rfl⟩)
    · have huZ1 : ι u ∉ Z1 := fun h => by obtain ⟨z, hz, hEq⟩ := mem_image.mp h; exact huZ (hι hEq ▸ hz)
      rw [hdegH (ι u), if_neg (hι.ne hux), if_neg (hι.ne hGbu.ne.symm), if_neg (hι.ne huw), if_neg huZ1]
      by_cases huL : u ∈ L
      · rw [haug_degL u huL]; have := mem_evenActive_iff_bs.mp (hL_spec u huL).1; omega
      · rw [haug_degOther u huL]
        have hpos : 0 < (nbr G u).card := card_pos.mpr ⟨b, (mem_nbr G).mpr hGbu.symm⟩
        by_contra hne
        rcases hb_nbrs u (mem_evenNbr_iff_bs.mpr ⟨hGbu, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩) with h | h | h
        · exact huZ h
        · exact huw h
        · exact huL h
  have hxnbr_odd : ∀ t ∈ nbr H (ι x), (nbr H t).card % 2 = 1 := fun t ht => by
    have hHt : H.Adj (ι x) t := (mem_nbr H).mp ht
    obtain ⟨u, rfl⟩ := haug_no_leaf_outside x hx_notL t hHt.1.1
    have hGxu : G.Adj x u := (haug_adj x u).mp hHt.1.1
    have huZ : u ∉ Z := fun h => hHt.1.2 ⟨ι u, mem_image.mpr ⟨u, h, rfl⟩, rfl⟩
    have hub : u ≠ b := fun h => hb_out (mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨h ▸ hGxu, hbE⟩))
    have huw : u ≠ w := fun h => hw_out (mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨h ▸ hGxu, hwE⟩))
    have huL : u ∉ L := fun h => (hL_spec u h).2.1 (mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hGxu, (hL_spec u h).1⟩))
    have huZ1 : ι u ∉ Z1 := fun h => by obtain ⟨z, hz, hEq⟩ := mem_image.mp h; exact huZ (hι hEq ▸ hz)
    rw [hdegH (ι u), if_neg (hι.ne hGxu.ne.symm), if_neg (hι.ne hub), if_neg (hι.ne huw), if_neg huZ1, haug_degOther u huL]
    have hpos : 0 < (nbr G u).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGxu.symm⟩
    by_contra hne
    exact huZ (mem_evenNbr_iff_bs.mpr ⟨hGxu, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
  have hx_ev0 : evenNbr H (ι x) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
    obtain ⟨hxt, htE⟩ := mem_evenNbr_iff_bs.mp ht
    have := hxnbr_odd t ((mem_nbr H).mpr hxt); have := (mem_evenActive_iff_bs.mp htE).2; omega
  have hb_ev0 : evenNbr H (ι b) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
    obtain ⟨hbt, htE⟩ := mem_evenNbr_iff_bs.mp ht
    have := hbnbr_odd t ((mem_nbr H).mpr hbt); have := (mem_evenActive_iff_bs.mp htE).2; omega
  have hSH0 : SETCompCount H = 0 := by
    let S_new : Finset W := Finset.univ.filter fun t => ∀ u : V, t ≠ ι u
    let S_bad : Finset W := S_new ∪ insert (ι x) (insert (ι b) (L.image ι))
    have hdel : ∀ v : V, ι v ∉ S_bad → ∀ u : V, ι u ∈ S_bad → G.Adj v u → ¬ H.Adj (ι v) (ι u) →
        (u = x ∧ v ∈ Z) ∨ (u = b ∧ v = w) := by
      intro v hv u hu hGu hno
      have hv' : v ≠ x ∧ v ≠ b ∧ v ∉ L :=
        ⟨fun h => hv (mem_union_right _ (by simp [h])), fun h => hv (mem_union_right _ (by simp [h])),
         fun h => hv (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem ι h))))⟩
      rcases mem_union.mp hu with hnew | hrest
      · exact ((mem_filter.mp hnew).2 u rfl).elim
      · rcases mem_insert.mp hrest with hux | hrest2
        · have hux' := hι hux; subst hux'
          left; refine ⟨rfl, ?_⟩; by_contra hvZ; apply hno
          refine ⟨⟨(haug_adj v u).mpr hGu, fun ⟨z, hz, hEq⟩ => ?_⟩, fun hEq => ?_⟩
          · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hv'.1 (hι h1)
            · obtain ⟨z', hz', hEq2⟩ := mem_image.mp hz; exact hvZ (hι (h1.trans hEq2.symm) ▸ hz')
          · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hv'.2.1 (hι h1)
            · exact hbx (hι h2).symm
        · rcases mem_insert.mp hrest2 with hub | hLimg
          · have hub' := hι hub; subst hub'
            right; refine ⟨rfl, ?_⟩; by_contra hvw; apply hno
            refine ⟨⟨(haug_adj v u).mpr hGu, fun ⟨z, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv'.1 (hι h1); exact hbx (hι h2)
            · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv'.2.1 (hι h1); exact hvw (hι h1)
          · exfalso; obtain ⟨f, hfL, hfEq⟩ := mem_image.mp hLimg
            have huf := (hι hfEq).symm; subst huf; apply hno
            refine ⟨⟨(haug_adj v u).mpr hGu, fun ⟨z, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩
            · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hv'.1 (hι h1)
              · exact (hL_spec u hfL).2.1 ((hι h2).symm ▸ mem_insert_self x _)
            · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hv'.2.1 (hι h1)
              · exact (hL_spec u hfL).2.2.1 (hι h2)
    refine SETCompCount_zero_of_even_cut hconn hnoSET hnocut ι hι S_bad
      (fun C hC => Finset.disjoint_right.mpr fun t ht => by
        have hnew_out : ∀ q : W, (∀ u : V, q ≠ ι u) → q ∉ C := fun q hq => by
          apply not_mem_isSETComp5_8_of_evenNbr_lt_two hC
          have h1 : (evenNbr H q).card ≤ (nbr H q).card := card_le_card (filter_subset _ _)
          have hqZ1 : q ∉ Z1 := fun h => by obtain ⟨z, _, hEq⟩ := mem_image.mp h; exact hq z hEq.symm
          rw [hdegH q, if_neg (hq x), if_neg (hq b), if_neg (hq w), if_neg hqZ1, haug_degNew q hq] at h1; omega
        rcases mem_union.mp ht with hnew | hrest
        · exact hnew_out t (mem_filter.mp hnew).2
        · rcases mem_insert.mp hrest with rfl | hrest2
          · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hx_ev0, card_empty]; omega)
          · rcases mem_insert.mp hrest2 with rfl | hLimg
            · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hb_ev0, card_empty]; omega)
            · obtain ⟨f, hfL, rfl⟩ := mem_image.mp hLimg
              obtain ⟨q, hq_new, hfq⟩ := haug_leaf_of_L f hfL
              have hHfq : H.Adj (ι f) q := ⟨⟨hfq, fun ⟨z, _, hEq⟩ => by
                rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact (hL_spec f hfL).2.1 ((hι h1).symm ▸ mem_insert_self x _)
                · exact hq_new x h2⟩, fun hEq => by
                rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact (hL_spec f hfL).2.2.1 (hι h1)
                · exact (hL_spec f hfL).2.2.2 (hι h1)⟩
              exact not_mem_isSETComp5_8_of_adj_not_mem hC hHfq (hnew_out q hq_new))
      (fun t ht => by
        by_contra hno; push Not at hno
        exact ht (mem_union_left _ (mem_filter.mpr ⟨mem_univ t, fun u h => hno u h.symm⟩)))
      (fun u v hu hv => by
        have hu' : u ≠ x ∧ u ≠ b ∧ u ∉ L :=
          ⟨fun h => hu (mem_union_right _ (by simp [h])), fun h => hu (mem_union_right _ (by simp [h])),
           fun h => hu (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem ι h))))⟩
        have hv' : v ≠ x ∧ v ≠ b ∧ v ∉ L :=
          ⟨fun h => hv (mem_union_right _ (by simp [h])), fun h => hv (mem_union_right _ (by simp [h])),
           fun h => hv (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem ι h))))⟩
        refine ⟨fun h => (haug_adj u v).mp h.1.1, fun hG => ⟨⟨(haug_adj u v).mpr hG, fun ⟨z, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu'.1 (hι h1); exact hv'.1 (hι h2)
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu'.2.1 (hι h1); exact hv'.2.1 (hι h2))
      (fun v hv u1 hu1 hG hnotH => by
        rcases hdel v hv u1 hu1 hG hnotH with ⟨rfl, hvZ⟩ | ⟨rfl, rfl⟩
        · refine ⟨hZ_oddH (ι v) (mem_image.mpr ⟨v, hvZ, rfl⟩), hxE, fun u2 hu2 hG2 hno2 => ?_⟩
          rcases hdel v hv u2 hu2 hG2 hno2 with ⟨rfl, _⟩ | ⟨rfl, rfl⟩; rfl; exact (hwZ hvZ).elim
        · refine ⟨hw_oddH, hbE, fun u2 hu2 hG2 hno2 => ?_⟩
          rcases hdel v hv u2 hu2 hG2 hno2 with ⟨rfl, hwZ'⟩ | ⟨rfl, _⟩; exact (hwZ hwZ').elim; rfl)
      (fun W0 _ hnb hbad hnotH => Or.inl (by
        have hsub : (Finset.univ.filter fun u => u ∉ W0 ∧ ∃ v ∈ W0, G.Adj v u) ⊆ {x, b} := fun u hu => by
          obtain ⟨_, huW0, v, hvW0, hvu⟩ := mem_filter.mp hu
          rcases hdel v (hnb v hvW0) u (hbad v hvW0 u huW0 hvu) hvu (hnotH v hvW0 u huW0) with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]; exact mem_insert_self x {b}
          · rw [h1]; exact mem_insert_of_mem (mem_singleton_self b)
        exact (card_le_card hsub).trans (Finset.card_le_two)))
  have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
    refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) ι hι fun t ht h5 => ?_
    by_cases hnew : ∀ u : V, t ≠ ι u
    · have htZ1 : t ∉ Z1 := fun h => by obtain ⟨z, _, hEq⟩ := mem_image.mp h; exact hnew z hEq.symm
      have := (mem_evenActive_iff_bs.mp ht).2
      rw [hdegH t, if_neg (hnew x), if_neg (hnew b), if_neg (hnew w), if_neg htZ1, haug_degNew t hnew] at this; omega
    · push Not at hnew; obtain ⟨v, rfl⟩ := hnew
      have hvx : v ≠ x := fun h => by subst h; rw [hx_ev0, card_empty] at h5; omega
      have hvb : v ≠ b := fun h => by subst h; rw [hb_ev0, card_empty] at h5; omega
      have hvw : v ≠ w := fun h => by subst h; have := (mem_evenActive_iff_bs.mp ht).2; omega
      have hvZ1 : ι v ∉ Z1 := fun h => by have := (mem_evenActive_iff_bs.mp ht).2; have := hZ_oddH (ι v) h; omega
      have hvL : v ∉ L := fun h => by
        have := (mem_evenActive_iff_bs.mp ht).2
        rw [hdegH (ι v), if_neg (hι.ne hvx), if_neg (hι.ne hvb), if_neg (hι.ne hvw), if_neg hvZ1, haug_degL v h] at this
        have := (mem_evenActive_iff_bs.mp (hL_spec v h).1).2; omega
      refine ⟨v, rfl, ?_⟩
      ext q; simp only [mem_nbr, mem_image]; constructor
      · intro hH
        obtain ⟨u, rfl⟩ := haug_no_leaf_outside v hvL q hH.1.1
        exact ⟨u, (haug_adj v u).mp hH.1.1, rfl⟩
      · rintro ⟨u, hGvu, rfl⟩
        refine ⟨⟨(haug_adj v u).mpr hGvu, fun ⟨z, hz, hEq⟩ => ?_⟩, fun hEq => ?_⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvx (hι h1)
          · exact hvZ1 (h1 ▸ hz)
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvb (hι h1)
          · exact hvw (hι h1)
  refine ⟨hSH0, hWH_le, ?_⟩
  let B1 : W → Finset W := fun t =>
    if h : ∃ z, t = ι z then ((((evenNbr G h.choose).erase x).erase b) \ L).image ι else ∅
  have hB1_eq : ∀ z : V, B1 (ι z) = ((((evenNbr G z).erase x).erase b) \ L).image ι := fun z => by
    dsimp only [B1]; rw [dif_pos ⟨z, rfl⟩]
    have hch : (⟨z, rfl⟩ : ∃ z', ι z = ι z').choose = z := (hι (Exists.choose_spec (⟨z, rfl⟩ : ∃ z', ι z = ι z'))).symm
    rw [hch]
  have hno_xw : ¬ Gaug.Adj (ι x) (ι w) := fun h =>
    hw_out (mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨(haug_adj x w).mp h, hwE⟩))
  have hB1_cov : ∀ t ∈ Z1, ∀ q, F.Adj t q → q ≠ ι b → ((nbr F q).card % 2 = 0 ∨ q ∈ Z1) → q ∈ B1 t := by
    intro t ht q htq hqb hcond
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    have hz_notL : z ∉ L := fun h => (hL_spec z h).2.1 (mem_insert_of_mem hz)
    obtain ⟨u, rfl⟩ := haug_no_leaf_outside z hz_notL q htq.1
    rw [hB1_eq z]
    have hux : u ≠ x := fun h => htq.2 ⟨ι z, mem_image.mpr ⟨z, hz, rfl⟩, h ▸ Sym2.eq_swap⟩
    have hub : u ≠ b := fun h => hqb (congrArg ι h)
    have hGzu : G.Adj z u := (haug_adj z u).mp htq.1
    have hu_notL : u ∉ L := by
      rcases hcond with h0 | huZ1
      · intro huL
        have huZ1 : ι u ∉ Z1 := fun h => by obtain ⟨z', hz', hEq⟩ := mem_image.mp h; exact (hL_spec u huL).2.1 (mem_insert_of_mem (hι hEq ▸ hz'))
        rw [hdegF (ι u), if_neg (hι.ne hux), if_neg huZ1, haug_degL u huL] at h0
        have := mem_evenActive_iff_bs.mp (hL_spec u huL).1; omega
      · obtain ⟨z', hz', hEq⟩ := mem_image.mp huZ1; rw [← hι hEq]
        exact fun h => (hL_spec z' h).2.1 (mem_insert_of_mem hz')
    have huE : u ∈ evenActive G := by
      rcases hcond with h0 | huZ1
      · by_cases huZ : u ∈ Z
        · exact (mem_evenNbr_iff_bs.mp huZ).2
        · have huZ1 : ι u ∉ Z1 := fun h => by obtain ⟨z', hz', hEq⟩ := mem_image.mp h; exact huZ (hι hEq ▸ hz')
          rw [hdegF (ι u), if_neg (hι.ne hux), if_neg huZ1, haug_degOther u hu_notL] at h0
          exact mem_evenActive_iff_bs.mpr ⟨card_pos.mpr ⟨z, (mem_nbr G).mpr hGzu.symm⟩, h0⟩
      · obtain ⟨z', hz', hEq⟩ := mem_image.mp huZ1; rw [← hι hEq]; exact (mem_evenNbr_iff_bs.mp hz').2
    exact mem_image.mpr ⟨u, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hub, mem_erase.mpr ⟨hux, mem_evenNbr_iff_bs.mpr ⟨hGzu, huE⟩⟩⟩, hu_notL⟩, rfl⟩
  have hcross1 : ∀ u1 u2 v1 v2 : W, u1 ∈ Z1 → u2 ∈ Z1 → v1 ∈ Z1 → v2 ∈ Z1 →
      u1 ≠ u2 → u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 → v1 ≠ v2 →
      ∃ a c : W, ((a ∈ ({u1, u2} : Finset W) ∧ c ∈ ({v1, v2} : Finset W)) ∨
        (a ∈ ({v1, v2} : Finset W) ∧ c ∈ ({u1, u2} : Finset W))) ∧
        (B1 a).card ≤ 3 + (if F.Adj a c then 1 else 0) ∧
        (B1 c).card ≤ 2 + (if F.Adj a c then 1 else 0) := by
    intro u1 u2 v1 v2 hu1 hu2 hv1 hv2 h1 h2 h3 h4 h5 h6
    obtain ⟨u1', hu1', rfl⟩ := mem_image.mp hu1; obtain ⟨u2', hu2', rfl⟩ := mem_image.mp hu2
    obtain ⟨v1', hv1', rfl⟩ := mem_image.mp hv1; obtain ⟨v2', hv2', rfl⟩ := mem_image.mp hv2
    obtain ⟨a, c, hside, hBa, hBc⟩ := hcross u1' u2' v1' v2' hu1' hu2' hv1' hv2'
      (fun h => h1 (congrArg ι h)) (fun h => h2 (congrArg ι h)) (fun h => h3 (congrArg ι h))
      (fun h => h4 (congrArg ι h)) (fun h => h5 (congrArg ι h)) (fun h => h6 (congrArg ι h))
    have hax : a ≠ x := by
      rcases hside with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases mem_insert.mp ha with rfl | h'
      · exact fun h => hxZ (h ▸ hu1')
      · rw [mem_singleton.mp h']; exact fun h => hxZ (h ▸ hu2')
      · exact fun h => hxZ (h ▸ hv1')
      · rw [mem_singleton.mp h']; exact fun h => hxZ (h ▸ hv2')
    have hcx : c ≠ x := by
      rcases hside with ⟨_, hc⟩ | ⟨_, hc⟩ <;> rcases mem_insert.mp hc with rfl | h'
      · exact fun h => hxZ (h ▸ hv1')
      · rw [mem_singleton.mp h']; exact fun h => hxZ (h ▸ hv2')
      · exact fun h => hxZ (h ▸ hu1')
      · rw [mem_singleton.mp h']; exact fun h => hxZ (h ▸ hu2')
    have hiff : F.Adj (ι a) (ι c) ↔ G.Adj a c := ⟨fun h => (haug_adj a c).mp h.1, fun h => ⟨(haug_adj a c).mpr h, fun ⟨t, _, hEq⟩ => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h', _⟩ | ⟨_, h'⟩; exact hax (hι h'); exact hcx (hι h')⟩⟩
    refine ⟨ι a, ι c, ?_, ?_, ?_⟩
    · rcases hside with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · left; exact ⟨by rcases mem_insert.mp ha with rfl | h; simp; rw [mem_singleton.mp h]; simp,
          by rcases mem_insert.mp hc with rfl | h; simp; rw [mem_singleton.mp h]; simp⟩
      · right; exact ⟨by rcases mem_insert.mp ha with rfl | h; simp; rw [mem_singleton.mp h]; simp,
          by rcases mem_insert.mp hc with rfl | h; simp; rw [mem_singleton.mp h]; simp⟩
    · rw [hB1_eq a, card_image_of_injective _ hι, if_congr hiff rfl rfl]; exact hBa
    · rw [hB1_eq c, card_image_of_injective _ hι, if_congr hiff rfl rfl]; exact hBc
  exact restore_five_with_edge_core hZ1_5
    (fun h => by obtain ⟨z, hz, hEq⟩ := mem_image.mp h; exact hxZ (hι hEq ▸ hz))
    hZ1_sub ((haug_adj b w).mpr hbw) (hι.ne hbx) (hι.ne hwx)
    (fun h => by obtain ⟨z, hz, hEq⟩ := mem_image.mp h; exact hbZ (hι hEq ▸ hz))
    (fun h => by obtain ⟨z, hz, hEq⟩ := mem_image.mp h; exact hwZ (hι hEq ▸ hz))
    hno_xw ⟨hx_oddH, hb_oddH, hw_oddH, hbnbr_odd, hxnbr_odd, hZ_oddH⟩ hB1_cov hcross1

/-- **Local Reduction 8 (`red_sep_h4_two_leaf`):**
    `H4TwoLeafConfig` (`l = 1`: drop `+5 > 0`; `l = 2`: drop `+2 > 0`; cost `0`)! -/
private lemma red_sep_h4_two_leaf {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoEvenSETCut5_8 G)
    (hH4 : H4TwoLeafConfig G) :
    ReductionLambda5_8 G := by
  obtain ⟨x, b, w, L, hxE, hx5, hbE, hwE, hbw, hb_out, hw_out, hL1, hL2, hL_spec, hb_nbrs, hcross⟩ := hH4
  let Z := evenNbr G x
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hbx : b ≠ x := fun h => hb_out (h.symm ▸ mem_insert_self x _)
  have hwx : w ≠ x := fun h => hw_out (h.symm ▸ mem_insert_self x _)
  have hbZ : b ∉ Z := fun h => hb_out (mem_insert_of_mem h)
  have hwZ : w ∉ Z := fun h => hw_out (mem_insert_of_mem h)
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  by_cases hL_eq1 : L.card = 1
  · obtain ⟨f1, hL_eq⟩ := Finset.card_eq_one.mp hL_eq1
    have hf1 := hL_spec f1 (hL_eq ▸ mem_singleton_self f1)
    let G1 := attachLeaf G f1
    let H := deleteEdges (deleteStar G1 (some x) (Z.image some)) {s(some b, some w)}
    obtain ⟨hSH0, hWH_le, hlift1⟩ := h4_ambient_sep hconn hnoSET hnocut (Gaug := G1)
      Option.some (Option.some_injective V) hxE hx5 hbE hwE hbw hb_out hw_out hL_spec hb_nbrs hcross
      (fun _ _ => Iff.rfl)
      (fun u hu t ht => by
        cases t with
        | some v => exact ⟨v, rfl⟩
        | none =>
          have huf1 : u = f1 := by simpa [G1, attachLeaf] using ht
          exact (hu (hL_eq ▸ huf1 ▸ mem_singleton_self f1)).elim)
      (fun f hf => by rw [hL_eq, mem_singleton] at hf; subst hf; exact ⟨none, (fun u h => by cases h), rfl⟩)
      (fun f hf => by rw [hL_eq, mem_singleton] at hf; subst hf; rw [card_nbr_attachLeaf_some, if_pos rfl])
      (fun u hu => by
        have huf : u ≠ f1 := fun h => hu (by rw [hL_eq, h]; exact mem_singleton_self f1)
        rw [card_nbr_attachLeaf_some, if_neg huf, add_zero])
      (fun t ht => by cases t with | none => exact card_nbr_attachLeaf_none G f1 | some u => exact (ht u rfl).elim)
    have hSH0 : SETCompCount H = 0 := by convert hSH0
    have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by convert hWH_le
    have hlift1 : Lift H G1 0 := by convert hlift1
    have hscore_lt : scoreLambda5_8 H + 5 ≤ scoreLambda5_8 G := by
      have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
      rw [hSH0, Nat.cast_zero, add_zero] at h1; rw [hSG0, Nat.cast_zero, add_zero] at h2
      rw [Fintype.sum_option] at h1
      have hZ1_sub : Z.image some ⊆ nbr G1 (some x) := fun t ht => by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp ht; exact (mem_nbr G1).mpr (mem_evenNbr_iff_bs.mp hz).1
      have hF_bw : (deleteStar G1 (some x) (Z.image some)).Adj (some b) (some w) := ⟨hbw, fun ⟨t, _, hEq⟩ => by
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h', _⟩ | ⟨_, h'⟩; exact hbx (Option.some.inj h'); exact hwx (Option.some.inj h')⟩
      have hdeg_none : (nbr H none).card = 1 := by
        change (nbr (deleteEdges (deleteStar G1 (some x) (Z.image some)) {s(some b, some w)}) none).card = 1
        rw [card_nbr_deleteEdge hF_bw none, if_neg (by simp), card_nbr_deleteStar hZ1_sub none,
          if_neg (by simp), if_neg (by simp), card_nbr_attachLeaf_none]
      rw [hdeg_none, vWeight5_8_one] at h1
      let S9 : Finset V := insert x (insert b (insert w (insert f1 Z)))
      have hf1x : f1 ≠ x := fun h => hf1.2.1 (h.symm ▸ mem_insert_self x _)
      have hf1Z : f1 ∉ Z := fun h => hf1.2.1 (mem_insert_of_mem h)
      have hS9_c : S9.card = 9 := by
        rw [card_insert_of_notMem (by simp [hbx.symm, hwx.symm, hf1x.symm, hxZ]),
          card_insert_of_notMem (by simp [hbw.ne, hf1.2.2.1.symm, hbZ]),
          card_insert_of_notMem (by simp [hf1.2.2.2.symm, hwZ]),
          card_insert_of_notMem hf1Z, hx5]
      let d_fn : V → ℤ := fun v => if v ∈ S9 then 1 else 0
      have hd_sum : ∑ v : V, d_fn v = 9 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hS9_c]; norm_num
      have hle : (∑ v : V, vWeight5_8 (nbr H (some v)).card) + ∑ v : V, d_fn v ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        change vWeight5_8 (nbr (deleteEdges (deleteStar G1 (some x) (Z.image some)) {s(some b, some w)}) (some v)).card + d_fn v ≤ _
        rw [card_nbr_deleteEdge hF_bw (some v), card_nbr_deleteStar hZ1_sub (some v),
          card_nbr_attachLeaf_some G f1 x, card_nbr_attachLeaf_some G f1 v,
          card_image_of_injective _ (Option.some_injective V), hx5]
        have hmemZ : some v ∈ Z.image some ↔ v ∈ Z := by simp
        by_cases hvx : v = x
        · subst hvx; simp only [d_fn, S9, mem_insert, true_or, ite_true, hbx.symm, hwx.symm,
            hf1x.symm, Option.some.injEq, or_self, ite_false, add_zero, Nat.sub_zero]
          have hev := mem_evenActive_iff_bs.mp hxE; have : 5 ≤ (nbr G v).card := hx5 ▸ card_le_card (filter_subset _ _)
          rw [vWeight5_8_even_pos hev.1 hev.2, vWeight5_8_odd (by omega)]; norm_num
        · by_cases hvb : v = b
          · subst hvb; simp only [d_fn, S9, mem_insert, hvx, hmemZ, hbZ, hbw.ne, hf1.2.2.1.symm,
              Option.some.injEq, true_or, or_true, ite_true, ite_false, add_zero]
            exact le_of_eq (vWeight5_8_even_sub_one (mem_evenActive_iff_bs.mp hbE).1 (mem_evenActive_iff_bs.mp hbE).2)
          · by_cases hvw : v = w
            · subst hvw; simp only [d_fn, S9, mem_insert, hvx, hvb, hmemZ, hwZ, hf1.2.2.2.symm,
                Option.some.injEq, true_or, or_true, ite_true, ite_false, add_zero]
              exact le_of_eq (vWeight5_8_even_sub_one (mem_evenActive_iff_bs.mp hwE).1 (mem_evenActive_iff_bs.mp hwE).2)
            · by_cases hvf1 : v = f1
              · subst hvf1; simp only [d_fn, S9, mem_insert, hvx, hvb, hvw, hmemZ, hf1Z,
                  Option.some.injEq, true_or, or_true, or_self, ite_true, ite_false, Nat.sub_zero]
                exact le_of_eq (vWeight5_8_even_add_one (mem_evenActive_iff_bs.mp hf1.1).1 (mem_evenActive_iff_bs.mp hf1.1).2)
              · by_cases hvZ : v ∈ Z
                · simp only [d_fn, S9, mem_insert, hvx, hvb, hvw, hvf1, hmemZ, hvZ, Option.some.injEq,
                    or_true, or_self, ite_true, ite_false, add_zero, Nat.sub_zero]
                  exact le_of_eq (vWeight5_8_even_sub_one (hZeven v hvZ).1 (hZeven v hvZ).2)
                · simp only [d_fn, S9, mem_insert, hvx, hvb, hvw, hvf1, hmemZ, hvZ, Option.some.injEq,
                    or_self, ite_false, add_zero, Nat.sub_zero, le_refl]
      omega
    refine ⟨Option V, inferInstance, H, 0, Or.inl (by omega), by omega, fun P0 hP0 => ?_⟩
    obtain ⟨R, hR, hRlen⟩ := hlift1 P0 hP0
    obtain ⟨P, hP, hPlen⟩ := clip_leaf G f1 R hR
    exact ⟨P, hP, by omega⟩
  · have hL_eq2 : L.card = 2 := by omega
    obtain ⟨f1, f2, hf12, hL_eq⟩ := Finset.card_eq_two.mp hL_eq2
    have hf1 := hL_spec f1 (hL_eq ▸ mem_insert_self f1 {f2})
    have hf2 := hL_spec f2 (hL_eq ▸ mem_insert_of_mem (mem_singleton_self f2))
    let G1 := attachLeaf G f1
    let G2 := attachLeaf G1 (some f2)
    let ι : V → Option (Option V) := fun v => some (some v)
    have hι : Function.Injective ι := (Option.some_injective (Option V)).comp (Option.some_injective V)
    let H := deleteEdges (deleteStar G2 (ι x) (Z.image ι)) {s(ι b, ι w)}
    obtain ⟨hSH0, hWH_le, hlift2⟩ := h4_ambient_sep hconn hnoSET hnocut (Gaug := G2) ι hι
      hxE hx5 hbE hwE hbw hb_out hw_out hL_spec hb_nbrs hcross
      (fun _ _ => Iff.rfl)
      (fun u hu t ht => by
        cases t with
        | none =>
          have huf2 : u = f2 := by simpa [G2, attachLeaf, ι] using ht
          exact (hu (by rw [hL_eq, huf2]; exact mem_insert_of_mem (mem_singleton_self f2))).elim
        | some t1 =>
          cases t1 with
          | some v => exact ⟨v, rfl⟩
          | none =>
            have huf1 : u = f1 := by simpa [G2, G1, attachLeaf, ι] using ht
            exact (hu (hL_eq ▸ huf1 ▸ mem_insert_self f1 {f2})).elim)
      (fun f hf => by
        rw [hL_eq, mem_insert, mem_singleton] at hf; rcases hf with rfl | rfl
        · exact ⟨some none, (fun u h => by cases h), rfl⟩
        · exact ⟨none, (fun u h => by cases h), rfl⟩)
      (fun f hf => by
        rw [card_nbr_attachLeaf_some G1 (some f2) (some f), card_nbr_attachLeaf_some G f1 f]
        rw [hL_eq, mem_insert, mem_singleton] at hf; rcases hf with rfl | rfl
        · simp [hf12]
        · simp [hf12.symm])
      (fun u hu => by
        rw [hL_eq, mem_insert, mem_singleton, not_or] at hu
        rw [card_nbr_attachLeaf_some G1 (some f2) (some u), card_nbr_attachLeaf_some G f1 u]; simp [hu.1, hu.2])
      (fun t ht => by
        cases t with
        | none => exact card_nbr_attachLeaf_none G1 (some f2)
        | some t1 =>
          cases t1 with
          | none => rw [card_nbr_attachLeaf_some G1 (some f2) none, if_neg (by simp), add_zero]; exact card_nbr_attachLeaf_none G f1
          | some u => exact (ht u rfl).elim)
    have hSH0 : SETCompCount H = 0 := by convert hSH0
    have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by convert hWH_le
    have hlift2 : Lift H G2 0 := by convert hlift2
    have hscore_lt : scoreLambda5_8 H + 2 ≤ scoreLambda5_8 G := by
      have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
      rw [hSH0, Nat.cast_zero, add_zero] at h1; rw [hSG0, Nat.cast_zero, add_zero] at h2
      rw [Fintype.sum_option, Fintype.sum_option] at h1
      have hZ1_sub : Z.image ι ⊆ nbr G2 (ι x) := fun t ht => by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp ht; exact (mem_nbr G2).mpr (mem_evenNbr_iff_bs.mp hz).1
      have hF_bw : (deleteStar G2 (ι x) (Z.image ι)).Adj (ι b) (ι w) := ⟨hbw, fun ⟨t, _, hEq⟩ => by
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h', _⟩ | ⟨_, h'⟩; exact hbx (hι h'); exact hwx (hι h')⟩
      have hdeg_n1 : (nbr H none).card = 1 := by
        change (nbr (deleteEdges (deleteStar G2 (ι x) (Z.image ι)) {s(ι b, ι w)}) none).card = 1
        rw [card_nbr_deleteEdge hF_bw none, if_neg (by simp [ι]), card_nbr_deleteStar hZ1_sub none,
          if_neg (by simp [ι]), if_neg (by simp [ι]), card_nbr_attachLeaf_none]
      have hdeg_n2 : (nbr H (some none)).card = 1 := by
        change (nbr (deleteEdges (deleteStar G2 (ι x) (Z.image ι)) {s(ι b, ι w)}) (some none)).card = 1
        rw [card_nbr_deleteEdge hF_bw (some none), if_neg (by simp [ι]), card_nbr_deleteStar hZ1_sub (some none),
          if_neg (by simp [ι]), if_neg (by simp [ι]), card_nbr_attachLeaf_some G1 (some f2) none,
          if_neg (by simp), add_zero, card_nbr_attachLeaf_none]
      rw [hdeg_n1, hdeg_n2, vWeight5_8_one] at h1
      let S10 : Finset V := insert x (insert b (insert w (insert f1 (insert f2 Z))))
      have hf1x : f1 ≠ x := fun h => hf1.2.1 (h.symm ▸ mem_insert_self x _)
      have hf2x : f2 ≠ x := fun h => hf2.2.1 (h.symm ▸ mem_insert_self x _)
      have hf1Z : f1 ∉ Z := fun h => hf1.2.1 (mem_insert_of_mem h)
      have hf2Z : f2 ∉ Z := fun h => hf2.2.1 (mem_insert_of_mem h)
      have hS10_c : S10.card = 10 := by
        rw [card_insert_of_notMem (by simp [hbx.symm, hwx.symm, hf1x.symm, hf2x.symm, hxZ]),
          card_insert_of_notMem (by simp [hbw.ne, hf1.2.2.1.symm, hf2.2.2.1.symm, hbZ]),
          card_insert_of_notMem (by simp [hf1.2.2.2.symm, hf2.2.2.2.symm, hwZ]),
          card_insert_of_notMem (by simp [hf12, hf1Z]), card_insert_of_notMem hf2Z, hx5]
      let d_fn : V → ℤ := fun v => if v ∈ S10 then 1 else 0
      have hd_sum : ∑ v : V, d_fn v = 10 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hS10_c]; norm_num
      have hle : (∑ v : V, vWeight5_8 (nbr H (ι v)).card) + ∑ v : V, d_fn v ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        change vWeight5_8 (nbr (deleteEdges (deleteStar G2 (ι x) (Z.image ι)) {s(ι b, ι w)}) (ι v)).card + d_fn v ≤ _
        rw [card_nbr_deleteEdge hF_bw (ι v), card_nbr_deleteStar hZ1_sub (ι v),
          card_nbr_attachLeaf_some G1 (some f2) (some x), card_nbr_attachLeaf_some G f1 x,
          card_nbr_attachLeaf_some G1 (some f2) (some v), card_nbr_attachLeaf_some G f1 v,
          card_image_of_injective _ hι, hx5]
        have hmemZ : ι v ∈ Z.image ι ↔ v ∈ Z := by simp [hι.eq_iff]
        have hEq_ι : ∀ a : V, ι v = ι a ↔ v = a := fun a => hι.eq_iff
        by_cases hvx : v = x
        · subst hvx; simp only [d_fn, S10, mem_insert, true_or, ite_true, hEq_ι, Option.some.injEq,
            hbx.symm, hwx.symm, hf1x.symm, hf2x.symm, or_self, ite_false, add_zero, Nat.sub_zero]
          have hev := mem_evenActive_iff_bs.mp hxE; have : 5 ≤ (nbr G v).card := hx5 ▸ card_le_card (filter_subset _ _)
          rw [vWeight5_8_even_pos hev.1 hev.2, vWeight5_8_odd (by omega)]; norm_num
        · by_cases hvb : v = b
          · subst hvb; simp only [d_fn, S10, mem_insert, hvx, hmemZ, hbZ, hEq_ι, Option.some.injEq,
              hbw.ne, hf1.2.2.1.symm, hf2.2.2.1.symm, true_or, or_true, ite_true, ite_false, add_zero]
            exact le_of_eq (vWeight5_8_even_sub_one (mem_evenActive_iff_bs.mp hbE).1 (mem_evenActive_iff_bs.mp hbE).2)
          · by_cases hvw : v = w
            · subst hvw; simp only [d_fn, S10, mem_insert, hvx, hvb, hmemZ, hwZ, hEq_ι, Option.some.injEq,
                hf1.2.2.2.symm, hf2.2.2.2.symm, true_or, or_true, ite_true, ite_false, add_zero]
              exact le_of_eq (vWeight5_8_even_sub_one (mem_evenActive_iff_bs.mp hwE).1 (mem_evenActive_iff_bs.mp hwE).2)
            · by_cases hvf1 : v = f1
              · subst hvf1; simp only [d_fn, S10, mem_insert, hvx, hvb, hvw, hmemZ, hEq_ι, Option.some.injEq,
                  hf12, hf1Z, true_or, or_true, or_self, ite_true, ite_false, add_zero, Nat.sub_zero]
                exact le_of_eq (vWeight5_8_even_add_one (mem_evenActive_iff_bs.mp hf1.1).1 (mem_evenActive_iff_bs.mp hf1.1).2)
              · by_cases hvf2 : v = f2
                · subst hvf2; simp only [d_fn, S10, mem_insert, hvx, hvb, hvw, hvf1, hmemZ, hEq_ι,
                    hf2Z, true_or, or_true, or_self, ite_true, ite_false, add_zero, Nat.sub_zero]
                  exact le_of_eq (vWeight5_8_even_add_one (mem_evenActive_iff_bs.mp hf2.1).1 (mem_evenActive_iff_bs.mp hf2.1).2)
                · by_cases hvZ : v ∈ Z
                  · simp only [d_fn, S10, mem_insert, hvx, hvb, hvw, hvf1, hvf2, hmemZ, hvZ, hEq_ι, Option.some.injEq,
                      or_true, or_self, ite_true, ite_false, add_zero, Nat.sub_zero]
                    exact le_of_eq (vWeight5_8_even_sub_one (hZeven v hvZ).1 (hZeven v hvZ).2)
                  · simp only [d_fn, S10, mem_insert, hvx, hvb, hvw, hvf1, hvf2, hmemZ, hvZ, hEq_ι, Option.some.injEq,
                      or_self, ite_false, add_zero, Nat.sub_zero, le_refl]
      dsimp only [ι] at hle; omega
    refine ⟨Option (Option V), inferInstance, H, 0, Or.inl (by omega), by omega, fun P0 hP0 => ?_⟩
    obtain ⟨R2, hR2, hR2len⟩ := hlift2 P0 hP0
    obtain ⟨R1, hR1, hR1len⟩ := clip_leaf G1 (some f2) R2 hR2
    obtain ⟨P, hP, hPlen⟩ := clip_leaf G f1 R1 hR1
    exact ⟨P, hP, by omega⟩

/-- **Local Reduction 9 (`red_sep_R10`):**
    1-leaf `R10Config` at `k_x = 4` (cost `0`, drop `+1 > 0`)! -/
private lemma red_sep_R10 {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoEvenSETCut5_8 G)
    (hR10 : R10Config G) :
    ReductionLambda5_8 G := by
  obtain ⟨x, hxE, hx4, f, hfA, h2good⟩ := hR10
  let Z := (evenNbr G x).erase f
  let G1 := attachLeaf G f
  let Z1 : Finset (Option V) := Z.image some
  let H := deleteStar G1 (some x) Z1
  have hZ3 : Z.card = 3 := by rw [card_erase_of_mem hfA, hx4]
  have hZ1_3 : Z1.card = 3 := by rw [card_image_of_injective _ (Option.some_injective V), hZ3]
  have hfx : f ≠ x := (mem_evenNbr_iff_bs.mp hfA).1.ne.symm
  have hfE : f ∈ evenActive G := (mem_evenNbr_iff_bs.mp hfA).2
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).1.ne rfl
  have hfZ : f ∉ Z := notMem_erase f _
  have hZ_nbr : Z ⊆ nbr G x := (erase_subset _ _).trans (filter_subset _ _)
  have hZ1_sub : Z1 ⊆ nbr G1 (some x) := fun u hu => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu; exact (mem_nbr G1).mpr ((mem_nbr G).mp (hZ_nbr hz))
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hz)).2
  have hdegH_none : (nbr H none).card = 1 := by
    change (nbr (deleteStar G1 (some x) Z1) none).card = 1
    rw [card_nbr_deleteStar hZ1_sub none, if_neg (by simp), if_neg (by simp [Z1]), card_nbr_attachLeaf_none]
  have hdegH_some : ∀ v : V, (nbr H (some v)).card =
      if v = x then (nbr G x).card - 3
      else if v = f then (nbr G f).card + 1
      else if v ∈ Z then (nbr G v).card - 1
      else (nbr G v).card := fun v => by
    change (nbr (deleteStar G1 (some x) Z1) (some v)).card = _
    rw [card_nbr_deleteStar hZ1_sub (some v), card_nbr_attachLeaf_some G f x, card_nbr_attachLeaf_some G f v, hZ1_3]
    have hm : some v ∈ Z1 ↔ v ∈ Z := by simp [Z1]
    by_cases hvx : v = x; rw [hvx]; simp [hfx.symm]
    by_cases hvf : v = f; subst hvf; simp [hfx, hm, hfZ]
    by_cases hvZ : v ∈ Z <;> simp [hvx, hvf, hm, hvZ]
  have hH_none_f : H.Adj (some f) none := ⟨rfl, fun ⟨t, _, hEq⟩ => by
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hfx (Option.some.inj h1); cases h2⟩
  have hx_ev0 : evenNbr H (some x) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    obtain ⟨hxu, huE⟩ := mem_evenNbr_iff_bs.mp hu
    cases u with
    | none => have := (mem_evenActive_iff_bs.mp huE).2; rw [hdegH_none] at this; omega
    | some v =>
      have hvx : v ≠ x := fun h => hxu.1.ne (congrArg some h.symm)
      have hvZ : v ∉ Z := fun h => hxu.2 ⟨some v, mem_image.mpr ⟨v, h, rfl⟩, rfl⟩
      have hev := (mem_evenActive_iff_bs.mp huE).2
      rw [hdegH_some v, if_neg hvx] at hev
      by_cases hvf : v = f
      · subst hvf; rw [if_pos rfl] at hev; have := (mem_evenActive_iff_bs.mp hfE).2; omega
      · rw [if_neg hvf, if_neg hvZ] at hev
        have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hxu.1.symm⟩
        exact hvZ (mem_erase.mpr ⟨hvf, mem_evenNbr_iff_bs.mpr ⟨hxu.1, mem_evenActive_iff_bs.mpr ⟨hpos, hev⟩⟩⟩)
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  have hSH0 : SETCompCount H = 0 := by
    refine SETCompCount_zero_of_even_cut hconn hnoSET hnocut Option.some (Option.some_injective V)
      {none, some x, some f}
      (fun C hC => Finset.disjoint_right.mpr fun t ht => by
        have hnone_out : none ∉ C := not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by
          have : (evenNbr H none).card ≤ (nbr H none).card :=
            card_le_card fun w hw => (mem_nbr H).mpr (mem_evenNbr_iff_bs.mp hw).1
          rw [hdegH_none] at this; omega)
        simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl
        · exact hnone_out
        · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hx_ev0, card_empty]; omega)
        · exact not_mem_isSETComp5_8_of_adj_not_mem hC hH_none_f hnone_out)
      (fun t ht => by cases t with | none => exact (ht (by simp)).elim | some v => exact ⟨v, rfl⟩)
      (fun u v hu hv => by
        simp only [mem_insert, mem_singleton, Option.some.injEq, not_or] at hu hv
        refine ⟨fun h => h.1, fun hG => ⟨hG, fun ⟨z, _, hEq⟩ => ?_⟩⟩
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hu.2.1 (Option.some.inj h1)
        · exact hv.2.1 (Option.some.inj h2))
      (fun v hv u1 hu1 hG hnotH => by
        simp only [mem_insert, mem_singleton, Option.some.injEq, not_or] at hv
        simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or] at hu1
        rcases hu1 with rfl | rfl
        · have hvZ : v ∈ Z := by
            by_contra hnot; exact hnotH ⟨hG, fun ⟨z, hz, hEq⟩ => by
              rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hv.2.1 (Option.some.inj h1)
              · obtain ⟨w, hw, hEq2⟩ := mem_image.mp hz; exact hnot (Option.some.inj (h1.trans hEq2.symm) ▸ hw)⟩
          refine ⟨by rw [hdegH_some v, if_neg hv.2.1, if_neg hv.2.2, if_pos hvZ]; have := hZeven v hvZ; omega, hxE,
            fun u2 hu2 hG2 hnotH2 => by
              simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or] at hu2
              rcases hu2 with rfl | rfl; rfl
              exfalso; apply hnotH2; refine ⟨hG2, fun ⟨z, _, hEq⟩ => ?_⟩
              rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hv.2.1 (Option.some.inj h1)
              · exact hfx (Option.some.inj h2)⟩
        · exfalso; apply hnotH; refine ⟨hG, fun ⟨z, _, hEq⟩ => ?_⟩
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hv.2.1 (Option.some.inj h1)
          · exact hfx (Option.some.inj h2))
      (fun W0 _ hnb hbad hnotH => Or.inl (by
        have hsub : (Finset.univ.filter fun u => u ∉ W0 ∧ ∃ v ∈ W0, G.Adj v u) ⊆ {x} := fun u hu => by
          obtain ⟨_, huW0, v, hvW0, hvu⟩ := mem_filter.mp hu
          have hv' : v ≠ x ∧ v ≠ f := by
            have := hnb v hvW0; simp only [mem_insert, mem_singleton, Option.some.injEq, not_or] at this; exact this.2
          have hu' : u = x ∨ u = f := by
            have := hbad v hvW0 u huW0 hvu
            simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or] at this; exact this
          rcases hu' with h1 | h1
          · rw [h1]; exact mem_singleton_self x
          · rw [h1] at huW0 hvu; exfalso; apply hnotH v hvW0 f huW0; refine ⟨hvu, fun ⟨z, _, hEq⟩ => ?_⟩
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1', _⟩ | ⟨_, h2⟩
            · exact hv'.1 (Option.some.inj h1')
            · exact hfx (Option.some.inj h2)
        exact (card_le_card hsub).trans (by simp)))
  have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
    refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) Option.some (Option.some_injective V) fun w hw h5 => ?_
    cases w with
    | none => have := (mem_evenActive_iff_bs.mp hw).2; rw [hdegH_none] at this; omega
    | some v =>
      have hvx : v ≠ x := fun h => by subst h; rw [hx_ev0, card_empty] at h5; omega
      have hvf : v ≠ f := fun h => by
        subst h; have := (mem_evenActive_iff_bs.mp hw).2; rw [hdegH_some v, if_neg hvx, if_pos rfl] at this
        have := (mem_evenActive_iff_bs.mp hfE).2; omega
      have hvZ : v ∉ Z := fun h => by
        have := (mem_evenActive_iff_bs.mp hw).2; rw [hdegH_some v, if_neg hvx, if_neg hvf, if_pos h] at this
        have := hZeven v h; omega
      refine ⟨v, rfl, ?_⟩
      ext t; cases t with
      | none =>
        simp only [mem_nbr, mem_image, reduceCtorEq, and_false, exists_false, iff_false]
        intro hH; exact hvf (by simpa [G1, attachLeaf] using hH.1)
      | some u =>
        simp only [mem_nbr, mem_image, Option.some.injEq, exists_eq_right, H, deleteStar, deleteEdges,
          Set.mem_ofPred_eq, G1, attachLeaf]
        refine ⟨fun h => h.1, fun hG => ⟨hG, fun ⟨z, hz, hEq⟩ => ?_⟩⟩
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hvx (Option.some.inj h1)
        · obtain ⟨z', hz', hEq2⟩ := mem_image.mp hz; exact hvZ (Option.some.inj (h1.trans hEq2.symm) ▸ hz')
  have hscore_lt : scoreLambda5_8 H + 1 ≤ scoreLambda5_8 G := by
    have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
    rw [hSH0, Nat.cast_zero, add_zero] at h1; rw [hSG0, Nat.cast_zero, add_zero] at h2
    rw [Fintype.sum_option, hdegH_none, vWeight5_8_one] at h1
    let S5 : Finset V := insert x (insert f Z)
    have hS5_c : S5.card = 5 := by rw [card_insert_of_notMem (by simp [hfx.symm, hxZ]), card_insert_of_notMem hfZ, hZ3]
    let d_fn : V → ℤ := fun v => if v ∈ S5 then 1 else 0
    have hd_sum : ∑ v : V, d_fn v = 5 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hS5_c]; norm_num
    have hle : (∑ v : V, vWeight5_8 (nbr H (some v)).card) + ∑ v : V, d_fn v ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [hdegH_some v]
      by_cases hvx : v = x
      · subst hvx; simp only [d_fn, S5, mem_insert, true_or, ite_true]
        have hev := mem_evenActive_iff_bs.mp hxE; have : 4 ≤ (nbr G v).card := hx4 ▸ card_le_card (filter_subset _ _)
        rw [vWeight5_8_even_pos hev.1 hev.2, vWeight5_8_odd (by omega)]; norm_num
      · by_cases hvf : v = f
        · subst hvf; simp only [d_fn, S5, mem_insert, hvx, true_or, or_true, ite_false, ite_true]
          exact le_of_eq (vWeight5_8_even_add_one (mem_evenActive_iff_bs.mp hfE).1 (mem_evenActive_iff_bs.mp hfE).2)
        · by_cases hvZ : v ∈ Z
          · simp only [d_fn, S5, mem_insert, hvx, hvf, hvZ, or_true, ite_false, ite_true]
            exact le_of_eq (vWeight5_8_even_sub_one (hZeven v hvZ).1 (hZeven v hvZ).2)
          · simp only [d_fn, S5, mem_insert, hvx, hvf, hvZ, or_self, ite_false, add_zero, le_refl]
    omega
  have hTR : TripleReady G1 (some x) Z1 := by
    refine ⟨by rw [card_nbr_attachLeaf_some, if_neg hfx.symm, add_zero]; exact (mem_evenActive_iff_bs.mp hxE).1,
      by rw [card_nbr_attachLeaf_some, if_neg hfx.symm, add_zero]; exact (mem_evenActive_iff_bs.mp hxE).2,
      hZ1_3, hZ1_sub, ?_, ?_, ?_⟩
    · intro u hu; obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
      have hzf : z ≠ f := fun h => hfZ (h ▸ hz)
      rw [card_nbr_attachLeaf_some, if_neg hzf, add_zero]; exact hZeven z hz
    · intro u hu huZ1
      cases u with
      | none => exact absurd ((mem_nbr G1).mp hu) (by simp [G1, attachLeaf, hfx.symm])
      | some v =>
        rw [card_nbr_attachLeaf_some G f v]
        by_cases hvf : v = f
        · subst hvf; rw [if_pos rfl]; have := mem_evenActive_iff_bs.mp hfE; omega
        · rw [if_neg hvf, add_zero]
          have hGxv : G.Adj x v := (mem_nbr G1).mp hu
          have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGxv.symm⟩
          by_contra hne
          exact huZ1 (mem_image.mpr ⟨v, mem_erase.mpr ⟨hvf, mem_evenNbr_iff_bs.mpr ⟨hGxv, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩⟩, rfl⟩)
    · have hbad_sub : (Z1.filter fun u => 3 < ((nbr G1 u).filter fun w => 0 < (nbr G1 w).card ∧ (nbr G1 w).card % 2 = 0).card) ⊆
          (Z.filter fun z => ¬ ((evenNbr G z).erase f).card ≤ 3).image some := by
        intro u hu; obtain ⟨huZ1, hgt3⟩ := mem_filter.mp hu; obtain ⟨z, hz, rfl⟩ := mem_image.mp huZ1
        refine mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, fun hle3 => ?_⟩, rfl⟩
        have hsub : ((nbr G1 (some z)).filter fun w => 0 < (nbr G1 w).card ∧ (nbr G1 w).card % 2 = 0) ⊆
            ((evenNbr G z).erase f).image some := by
          intro w hw; obtain ⟨hwn, hwpos, hwev⟩ := mem_filter.mp hw
          cases w with
          | none => rw [card_nbr_attachLeaf_none] at hwev; omega
          | some w0 =>
            have hwf : w0 ≠ f := fun h => by
              subst h; rw [card_nbr_attachLeaf_some, if_pos rfl] at hwev
              have := mem_evenActive_iff_bs.mp hfE; omega
            rw [card_nbr_attachLeaf_some, if_neg hwf, add_zero] at hwpos hwev
            exact mem_image.mpr ⟨w0, mem_erase.mpr ⟨hwf, mem_evenNbr_iff_bs.mpr ⟨(mem_nbr G1).mp hwn,
              mem_evenActive_iff_bs.mpr ⟨hwpos, hwev⟩⟩⟩, rfl⟩
        have h1 := card_le_card hsub; rw [card_image_of_injective _ (Option.some_injective V)] at h1; omega
      have hflt : (Z.filter fun z => ((evenNbr G z).erase f).card ≤ 3).card +
          (Z.filter fun z => ¬ ((evenNbr G z).erase f).card ≤ 3).card = Z.card := by
        have hdisj_f : Disjoint (Z.filter fun z => ((evenNbr G z).erase f).card ≤ 3)
            (Z.filter fun z => ¬ ((evenNbr G z).erase f).card ≤ 3) :=
          Finset.disjoint_left.mpr fun z h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
        rw [← Finset.card_union_of_disjoint hdisj_f]
        congr 1; ext z; simp only [mem_union, mem_filter]; by_cases h : ((evenNbr G z).erase f).card ≤ 3 <;> simp [h]
      have h2g : 2 ≤ (Z.filter fun z => ((evenNbr G z).erase f).card ≤ 3).card := h2good
      have := (card_le_card hbad_sub).trans Finset.card_image_le; omega
  refine ⟨Option V, inferInstance, H, 0, Or.inl (by omega), by omega, fun P0 hP0 => ?_⟩
  obtain ⟨R, hR, hRlen⟩ := triple hTR P0 hP0
  obtain ⟨P, hP, hPlen⟩ := clip_leaf G f R hR
  exact ⟨P, hP, by omega⟩

/-- **Local Reduction 10 (`red_sep_deg4_c23`):**
    Nonadjacent `k = 4` centres with `c ∈ {2, 3}`:
    - `c = 2`: toggle `s(d, h)` via `restore_deg4_c23_toggle`, cost `1`, drop `>= 8`!
    - `c = 3`: 1 leaf at `d`, cost `0`, drop `+3 > 0` via `restore_deg4_c23_core` + `clip_leaf`! -/
private lemma red_sep_deg4_c23 {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G) (hnocut : NoEvenSETCut5_8 G)
    (hmax6 : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 6)
    (hK7 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → IsEvenCliqueComp G (insert v (evenNbr G v)) 7)
    (hK6 : ∀ v ∈ evenActive G, (evenNbr G v).card = 5 → IsEvenCliqueComp G (insert v (evenNbr G v)) 6)
    (hC23 : Deg4C23Config G) :
    ReductionLambda5_8 G := by
  obtain ⟨x, z, hxE, hzE, hxz, hno_xz, hx4, hz4, hc23⟩ := hC23
  have hsd_x_pos : 0 < (evenNbr G x \ evenNbr G z).card := by
    rw [Finset.card_sdiff, Finset.inter_comm, hx4]; rcases hc23 with h | h <;> omega
  have hsd_z_pos : 0 < (evenNbr G z \ evenNbr G x).card := by
    rw [Finset.card_sdiff, hz4]; rcases hc23 with h | h <;> omega
  obtain ⟨d, hd_sd⟩ := Finset.card_pos.mp hsd_x_pos
  obtain ⟨g, hg_sd⟩ := Finset.card_pos.mp hsd_z_pos
  obtain ⟨hd_Ax, hd_notAz⟩ := mem_sdiff.mp hd_sd
  obtain ⟨hg_Az, hg_notAx⟩ := mem_sdiff.mp hg_sd
  let Z := (evenNbr G x).erase d
  have hZ3 : Z.card = 3 := by rw [card_erase_of_mem hd_Ax, hx4]
  have hdE : d ∈ evenActive G := (mem_evenNbr_iff_bs.mp hd_Ax).2
  have hgE : g ∈ evenActive G := (mem_evenNbr_iff_bs.mp hg_Az).2
  have hdx : d ≠ x := (mem_evenNbr_iff_bs.mp hd_Ax).1.ne.symm
  have hdz : d ≠ z := fun h => hno_xz (h ▸ (mem_evenNbr_iff_bs.mp hd_Ax).1)
  have hgx : g ≠ x := fun h => hno_xz (h ▸ (mem_evenNbr_iff_bs.mp hg_Az).1.symm)
  have hgz : g ≠ z := (mem_evenNbr_iff_bs.mp hg_Az).1.ne.symm
  have hdg : d ≠ g := fun h => hg_notAx (h ▸ hd_Ax)
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).1.ne rfl
  have hzZ : z ∉ Z := fun h => hno_xz (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).1
  have hgZ : g ∉ Z := fun h => hg_notAx (mem_of_mem_erase h)
  have hdZ : d ∉ Z := notMem_erase d _
  have hZeven : ∀ a ∈ Z, 0 < (nbr G a).card ∧ (nbr G a).card % 2 = 0 :=
    fun a ha => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp (mem_of_mem_erase ha)).2
  have hZ_le4 : ∀ a ∈ Z, (evenNbr G a).card ≤ 4 := fun a ha => by
    have haA := mem_of_mem_erase ha; have haE := (mem_evenNbr_iff_bs.mp haA).2; have h6 := hmax6 a haE
    have hne6 : (evenNbr G a).card ≠ 6 := fun h => by
      have hEq := ((hK7 a haE h).2 x (mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp haA).1.symm, hxE⟩))).2.1
      have := congrArg Finset.card hEq
      rw [card_insert_of_notMem (fun h' => (mem_evenNbr_iff_bs.mp h').1.ne rfl), (hK7 a haE h).1, hx4] at this; omega
    have hne5 : (evenNbr G a).card ≠ 5 := fun h => by
      have hEq := ((hK6 a haE h).2 x (mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp haA).1.symm, hxE⟩))).2.1
      have := congrArg Finset.card hEq
      rw [card_insert_of_notMem (fun h' => (mem_evenNbr_iff_bs.mp h').1.ne rfl), (hK6 a haE h).1, hx4] at this; omega
    omega
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  rcases hc23 with hc2 | hc3
  · -- **Case `c = 2`: Toggle `s(d, h)` (cost `1`, drop `>= 8`)!**
    have hsd_z2 : (evenNbr G z \ evenNbr G x).card = 2 := by rw [Finset.card_sdiff, hz4, hc2]
    obtain ⟨h, hh_er⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hg_sd, hsd_z2]; omega : 0 < ((evenNbr G z \ evenNbr G x).erase g).card)
    obtain ⟨hhg, hh_sd⟩ := mem_erase.mp hh_er
    obtain ⟨hh_Az, hh_notAx⟩ := mem_sdiff.mp hh_sd
    have hhE : h ∈ evenActive G := (mem_evenNbr_iff_bs.mp hh_Az).2
    have hhx : h ≠ x := fun h' => hno_xz (h' ▸ (mem_evenNbr_iff_bs.mp hh_Az).1.symm)
    have hhz : h ≠ z := (mem_evenNbr_iff_bs.mp hh_Az).1.ne.symm
    have hhd : h ≠ d := fun h' => hh_notAx (h' ▸ hd_Ax)
    have hhZ : h ∉ Z := fun h' => hh_notAx (mem_of_mem_erase h')
    have hsd_z_eq : evenNbr G z \ evenNbr G x = {g, h} :=
      (Finset.eq_of_subset_of_card_le
        (fun t ht => by rcases mem_insert.mp ht with rfl | h'; exact hg_sd; rw [mem_singleton.mp h']; exact hh_sd)
        (by rw [card_pair hhg.symm, hsd_z2])).symm
    let Gtog := if G.Adj d h then deleteEdges G {s(d, h)} else addEdges G {s(d, h)}
    let F := deleteStar Gtog x Z
    let H := deleteEdges F {s(z, g)}
    have hGtog_adj : ∀ a b : V, s(a, b) ≠ s(d, h) → (Gtog.Adj a b ↔ G.Adj a b) := fun a b hne => by
      dsimp only [Gtog]; split_ifs
      · simp only [deleteEdges, Set.mem_singleton_iff, and_iff_left_iff_imp]; intro _; exact hne
      · simp only [addEdges, Set.mem_singleton_iff, or_iff_left_iff_imp]; rintro ⟨_, hEq⟩; exact (hne hEq).elim
    have hZsub_tog : Z ⊆ nbr Gtog x := fun u hu => by
      rw [mem_nbr, hGtog_adj x u (fun hEq => by
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hdx h1.symm; exact hhx h1.symm)]
      exact (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hu)).1
    have hF_zg : F.Adj z g := ⟨(hGtog_adj z g (fun hEq => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hdz h1.symm; exact hhz h1.symm)).mpr
        (mem_evenNbr_iff_bs.mp hg_Az).1, fun ⟨u, _, hEq⟩ => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxz h1.symm; exact hgx h2⟩
    have hdeg_tog : ∀ v : V, (nbr Gtog v).card =
        if v = d ∨ v = h then (if G.Adj d h then (nbr G v).card - 1 else (nbr G v).card + 1)
        else (nbr G v).card := fun v => by
      dsimp only [Gtog]; by_cases hadj : G.Adj d h
      · rw [if_pos hadj, card_nbr_deleteEdge hadj v]; split_ifs <;> omega
      · rw [if_neg hadj]; by_cases hv : v = d ∨ v = h
        · rw [if_pos hv, if_neg hadj]
          have hEq : nbr (addEdges G {s(d, h)}) v = insert (if v = d then h else d) (nbr G v) := by
            ext w; simp only [mem_nbr, addEdges, Set.mem_singleton_iff, mem_insert]
            rcases hv with rfl | rfl
            · simp only [ite_true]; constructor
              · rintro (hG | ⟨_, hEq⟩); exact Or.inr hG
                rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact Or.inl rfl; exact (hhd h1.symm).elim
              · rintro (rfl | hG); exact Or.inr ⟨hhd.symm, rfl⟩; exact Or.inl hG
            · simp only [hhd, ite_false]; constructor
              · rintro (hG | ⟨_, hEq⟩); exact Or.inr hG
                rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, rfl⟩; exact (hhd h1).elim; exact Or.inl rfl
              · rintro (rfl | hG); exact Or.inr ⟨hhd, Sym2.eq_swap⟩; exact Or.inl hG
          rw [hEq, card_insert_of_notMem (by rcases hv with rfl | rfl; simpa [mem_nbr] using hadj; simpa [hhd, mem_nbr] using fun h' => hadj h'.symm)]
        · rw [if_neg hv]; congr 1; ext w; simp only [mem_nbr, addEdges, Set.mem_singleton_iff, or_iff_left_iff_imp]
          rintro ⟨_, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hv (Or.inl h1)).elim
          · exact (hv (Or.inr h1)).elim
    have hdegH : ∀ v : V, (nbr H v).card =
        if v = x then (nbr G x).card - 3
        else if v = z then (nbr G z).card - 1
        else if v = g then (nbr G g).card - 1
        else if v ∈ Z then (nbr G v).card - 1
        else (nbr Gtog v).card := fun v => by
      change (nbr (deleteEdges (deleteStar Gtog x Z) {s(z, g)}) v).card = _
      rw [card_nbr_deleteEdge hF_zg v, card_nbr_deleteStar hZsub_tog v, hZ3]
      by_cases hvx : v = x; subst hvx; simp [hxz, hgx.symm, hdeg_tog v, hdx.symm, hhx.symm]
      by_cases hvz : v = z; subst hvz; simp [hvx, hzZ, hdeg_tog v, hdz.symm, hhz.symm]
      by_cases hvg : v = g; subst hvg; simp [hvx, hvz, hgZ, hdeg_tog v, hdg.symm, hhg.symm]
      by_cases hvZ : v ∈ Z
      · have hvd : v ≠ d := fun h' => hdZ (h' ▸ hvZ)
        have hvh : v ≠ h := fun h' => hhZ (h' ▸ hvZ)
        simp [hvx, hvz, hvg, hvZ, hdeg_tog v, hvd, hvh]
      · simp [hvx, hvz, hvg, hvZ]
    have hd_oddH : (nbr H d).card % 2 = 1 := by
      rw [hdegH d, if_neg hdx, if_neg hdz, if_neg hdg, if_neg hdZ, hdeg_tog d, if_pos (Or.inl rfl)]
      have := mem_evenActive_iff_bs.mp hdE; split_ifs <;> omega
    have hh_oddH : (nbr H h).card % 2 = 1 := by
      rw [hdegH h, if_neg hhx, if_neg hhz, if_neg hhg, if_neg hhZ, hdeg_tog h, if_pos (Or.inr rfl)]
      have := mem_evenActive_iff_bs.mp hhE; split_ifs <;> omega
    have hx_ev0 : evenNbr H x = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
      obtain ⟨hxu, huE⟩ := mem_evenNbr_iff_bs.mp hu
      have hGxu : G.Adj x u := (hGtog_adj x u (fun hEq => by
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hdx h1.symm; exact hhx h1.symm)).mp hxu.1.1
      have huZ : u ∉ Z := fun hm => hxu.1.2 ⟨u, hm, rfl⟩
      have hux : u ≠ x := hGxu.ne.symm
      have huz : u ≠ z := fun h' => hno_xz (h' ▸ hGxu)
      have hug : u ≠ g := fun h' => hg_notAx (mem_evenNbr_iff_bs.mpr ⟨h' ▸ hGxu, hgE⟩)
      have hev := (mem_evenActive_iff_bs.mp huE).2
      by_cases hud : u = d; subst hud; omega
      by_cases huh : u = h; subst huh; omega
      rw [hdegH u, if_neg hux, if_neg huz, if_neg hug, if_neg huZ, hdeg_tog u, if_neg (by simp [hud, huh])] at hev
      exact huZ (mem_erase.mpr ⟨hud, mem_evenNbr_iff_bs.mpr ⟨hGxu, mem_evenActive_iff_bs.mpr ⟨card_pos.mpr ⟨x, (mem_nbr G).mpr hGxu.symm⟩, hev⟩⟩⟩)
    have hz_ev0 : evenNbr H z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
      obtain ⟨hzu, huE⟩ := mem_evenNbr_iff_bs.mp hu
      have hGzu : G.Adj z u := (hGtog_adj z u (fun hEq => by
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hdz h1.symm; exact hhz h1.symm)).mp hzu.1.1
      have hug : u ≠ g := fun h' => hzu.2 (h' ▸ rfl)
      have hux : u ≠ x := fun h' => hno_xz (h' ▸ hGzu).symm
      have huz : u ≠ z := hGzu.ne.symm
      have hev := (mem_evenActive_iff_bs.mp huE).2
      by_cases huZ : u ∈ Z
      · rw [hdegH u, if_neg hux, if_neg huz, if_neg hug, if_pos huZ] at hev; have := hZeven u huZ; omega
      by_cases hud : u = d; subst hud; omega
      by_cases huh : u = h; subst huh; omega
      rw [hdegH u, if_neg hux, if_neg huz, if_neg hug, if_neg huZ, hdeg_tog u, if_neg (by simp [hud, huh])] at hev
      have huAz : u ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨hGzu, mem_evenActive_iff_bs.mpr ⟨card_pos.mpr ⟨z, (mem_nbr G).mpr hGzu.symm⟩, hev⟩⟩
      by_cases huAx : u ∈ evenNbr G x
      · exact huZ (mem_erase.mpr ⟨hud, huAx⟩)
      · have hm : u ∈ ({g, h} : Finset V) := hsd_z_eq ▸ mem_sdiff.mpr ⟨huAz, huAx⟩
        rcases mem_insert.mp hm with h1 | h2; exact hug h1; exact huh (mem_singleton.mp h2)
    have hH_xd : H.Adj x d := ⟨⟨(hGtog_adj x d (fun hEq => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hdx h1.symm; exact hhx h1.symm)).mpr
        (mem_evenNbr_iff_bs.mp hd_Ax).1, fun ⟨u, hu, hEq⟩ => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact hdZ hu; exact hxZ (h1 ▸ hu)⟩, fun hEq => by
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxz h1; exact hgx h1.symm⟩
    have hH_zh : H.Adj z h := ⟨⟨(hGtog_adj z h (fun hEq => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hdz h1.symm; exact hhz h1.symm)).mpr
        (mem_evenNbr_iff_bs.mp hh_Az).1, fun ⟨u, _, hEq⟩ => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxz h1.symm; exact hhx h2⟩, fun hEq => by
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩; exact hhg h2; exact hgz h1.symm⟩
    have hdel : ∀ v : V, v ≠ x ∧ v ≠ z ∧ v ≠ d ∧ v ≠ h → ∀ u, (u = x ∨ u = z ∨ u = d ∨ u = h) →
        G.Adj v u → ¬ H.Adj v u → (u = x ∧ v ∈ Z) ∨ (u = z ∧ v = g) := by
      intro v hv u hu hGu hno
      have hne_dh : s(v, u) ≠ s(d, h) := fun hEq => by
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv.2.2.1 h1; exact hv.2.2.2 h1
      rcases hu with hu | hu | hu | hu
      · left; refine ⟨hu, ?_⟩; subst hu; by_contra hvZ; apply hno
        refine ⟨⟨(hGtog_adj v u hne_dh).mpr hGu, fun ⟨t, ht, hEq⟩ => ?_⟩, fun hEq => ?_⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hv.1 h1; exact hvZ ht
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.2.1 h1; exact hxz h2
      · right; refine ⟨hu, ?_⟩; subst hu; by_contra hvg; apply hno
        refine ⟨⟨(hGtog_adj v u hne_dh).mpr hGu, fun ⟨t, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.1 h1; exact hxz h2.symm
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv.2.1 h1; exact hvg h1
      · exfalso; subst hu; apply hno; refine ⟨⟨(hGtog_adj v u hne_dh).mpr hGu, fun ⟨t, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.1 h1; exact hdx h2
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.2.1 h1; exact hdz h2
      · exfalso; subst hu; apply hno; refine ⟨⟨(hGtog_adj v u hne_dh).mpr hGu, fun ⟨t, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.1 h1; exact hhx h2
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv.2.1 h1; exact hhz h2
    have hSH0 : SETCompCount H = 0 := by
      refine SETCompCount_zero_of_even_cut hconn hnoSET hnocut id Function.injective_id {x, z, d, h}
        (fun C hC => Finset.disjoint_right.mpr fun t ht => by
          have hx_out : x ∉ C := not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hx_ev0, card_empty]; omega)
          have hz_out : z ∉ C := not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hz_ev0, card_empty]; omega)
          simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl
          · exact hx_out
          · exact hz_out
          · exact not_mem_isSETComp5_8_of_adj_not_mem hC hH_xd.symm hx_out
          · exact not_mem_isSETComp5_8_of_adj_not_mem hC hH_zh.symm hz_out)
        (fun t _ => ⟨t, rfl⟩)
        (fun u v hu hv => by
          simp only [mem_insert, mem_singleton, not_or] at hu hv
          have hne_dh : s(u, v) ≠ s(d, h) := fun hEq => by
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu.2.2.1 h1; exact hu.2.2.2 h1
          refine ⟨fun h1 => (hGtog_adj u v hne_dh).mp h1.1.1, fun hG => ⟨⟨(hGtog_adj u v hne_dh).mpr hG, fun ⟨t, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩⟩
          · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu.1 h1; exact hv.1 h2
          · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hu.2.1 h1; exact hv.2.1 h2)
        (fun v hv u1 hu1 hG hnotH => by
          simp only [mem_insert, mem_singleton, not_or] at hv; simp only [mem_insert, mem_singleton] at hu1
          rcases hdel v hv u1 hu1 hG hnotH with ⟨hu1x, hvZ⟩ | ⟨hu1z, hvg⟩
          · dsimp only [id] at hv
            refine ⟨by dsimp only [id]; rw [hdegH v, if_neg hv.1, if_neg hv.2.1, if_neg (fun h' : v = g => hgZ (h' ▸ hvZ)), if_pos hvZ]; have := hZeven v hvZ; omega,
              hu1x ▸ hxE, fun u2 hu2 hG2 hno2 => ?_⟩
            simp only [mem_insert, mem_singleton] at hu2
            rcases hdel v hv u2 hu2 hG2 hno2 with ⟨hu2x, _⟩ | ⟨_, hvg⟩; exact hu2x.trans hu1x.symm; exact (hgZ (hvg ▸ hvZ)).elim
          · refine ⟨by dsimp only [id]; rw [hvg, hdegH g, if_neg hgx, if_neg hgz, if_pos rfl]; have := mem_evenActive_iff_bs.mp hgE; omega,
              hu1z ▸ hzE, fun u2 hu2 hG2 hno2 => ?_⟩
            simp only [mem_insert, mem_singleton] at hu2
            rcases hdel v hv u2 hu2 hG2 hno2 with ⟨_, hgZ'⟩ | ⟨hu2z, _⟩; exact (hgZ (hvg ▸ hgZ')).elim; exact hu2z.trans hu1z.symm)
        (fun W0 _ hnb hbad hnotH => Or.inl (by
          have hsub : (Finset.univ.filter fun u => u ∉ W0 ∧ ∃ v ∈ W0, G.Adj v u) ⊆ {x, z} := fun u hu => by
            obtain ⟨_, huW0, v, hvW0, hvu⟩ := mem_filter.mp hu
            have hv' : v ≠ x ∧ v ≠ z ∧ v ≠ d ∧ v ≠ h := by simpa [mem_insert, mem_singleton, not_or] using hnb v hvW0
            have hu' : u = x ∨ u = z ∨ u = d ∨ u = h := by simpa [mem_insert, mem_singleton] using hbad v hvW0 u huW0 hvu
            rcases hdel v hv' u hu' hvu (hnotH v hvW0 u huW0) with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [h1]; exact mem_insert_self x {z}
            · rw [h1]; exact mem_insert_of_mem (mem_singleton_self z)
          exact (card_le_card hsub).trans (Finset.card_le_two)))
    have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
      refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) id Function.injective_id fun u hu h5 => ?_
      have hux : u ≠ x := fun h' => by subst h'; rw [hx_ev0, card_empty] at h5; omega
      have huz : u ≠ z := fun h' => by subst h'; rw [hz_ev0, card_empty] at h5; omega
      have hug : u ≠ g := fun h' => by
        rw [h'] at hu; have := (mem_evenActive_iff_bs.mp hu).2; rw [hdegH g, if_neg hgx, if_neg hgz, if_pos rfl] at this
        have := mem_evenActive_iff_bs.mp hgE; omega
      have huZ : u ∉ Z := fun h' => by
        have := (mem_evenActive_iff_bs.mp hu).2; rw [hdegH u, if_neg hux, if_neg huz, if_neg hug, if_pos h'] at this
        have := hZeven u h'; omega
      have hud : u ≠ d := fun h' => by rw [h'] at hu; have := (mem_evenActive_iff_bs.mp hu).2; omega
      have huh : u ≠ h := fun h' => by rw [h'] at hu; have := (mem_evenActive_iff_bs.mp hu).2; omega
      refine ⟨u, rfl, ?_⟩
      ext t; simp only [id, Finset.image_id, mem_nbr, H, F, deleteStar, deleteEdges, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      have hne_dh : s(u, t) ≠ s(d, h) := fun hEq => by
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hud h1; exact huh h1
      refine ⟨fun h1 => (hGtog_adj u t hne_dh).mp h1.1.1, fun hG => ⟨⟨(hGtog_adj u t hne_dh).mpr hG, fun ⟨q, hq, hEq⟩ => ?_⟩, fun hEq => ?_⟩⟩
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hux h1; exact huZ hq
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact huz h1; exact hug h1
    have hscore_lt : scoreLambda5_8 H + 8 ≤ scoreLambda5_8 G := by
      have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
      rw [hSH0, Nat.cast_zero, add_zero] at h1; rw [hSG0, Nat.cast_zero, add_zero] at h2
      let S8 : Finset V := insert x (insert z (insert g (insert d (insert h Z))))
      have hS8_c : S8.card = 8 := by
        rw [card_insert_of_notMem (by simp [hxz, hgx.symm, hdx.symm, hhx.symm, hxZ]),
          card_insert_of_notMem (by simp [hgz.symm, hdz.symm, hhz.symm, hzZ]),
          card_insert_of_notMem (by simp [hdg.symm, hhg.symm, hgZ]),
          card_insert_of_notMem (by simp [hhd.symm, hdZ]),
          card_insert_of_notMem hhZ, hZ3]
      let d_fn : V → ℤ := fun v => if v ∈ S8 then 1 else 0
      have hd_sum : ∑ v : V, d_fn v = 8 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hS8_c]; norm_num
      have hle : (∑ v : V, vWeight5_8 (nbr H v).card) + ∑ v : V, d_fn v ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [hdegH v]
        by_cases hvx : v = x
        · subst hvx; simp only [d_fn, S8, mem_insert, true_or, ite_true]
          have hev := mem_evenActive_iff_bs.mp hxE; have : 4 ≤ (nbr G v).card := hx4 ▸ card_le_card (filter_subset _ _)
          rw [vWeight5_8_even_pos hev.1 hev.2, vWeight5_8_odd (by omega)]; norm_num
        · by_cases hvz : v = z
          · subst hvz; simp only [d_fn, S8, mem_insert, hvx, true_or, or_true, ite_false, ite_true]
            exact le_of_eq (vWeight5_8_even_sub_one (mem_evenActive_iff_bs.mp hzE).1 (mem_evenActive_iff_bs.mp hzE).2)
          · by_cases hvg : v = g
            · subst hvg; simp only [d_fn, S8, mem_insert, hvx, hvz, true_or, or_true, ite_false, ite_true]
              exact le_of_eq (vWeight5_8_even_sub_one (mem_evenActive_iff_bs.mp hgE).1 (mem_evenActive_iff_bs.mp hgE).2)
            · by_cases hvZ : v ∈ Z
              · simp only [d_fn, S8, mem_insert, hvx, hvz, hvg, hvZ, or_true, ite_false, ite_true]
                exact le_of_eq (vWeight5_8_even_sub_one (hZeven v hvZ).1 (hZeven v hvZ).2)
              · by_cases hvd : v = d
                · subst hvd; simp only [d_fn, S8, mem_insert, hvx, hvz, hvg, hvZ, true_or, or_true, ite_false, ite_true]
                  rw [hdeg_tog v, if_pos (Or.inl rfl)]
                  have hev := mem_evenActive_iff_bs.mp hdE
                  split_ifs
                  · exact le_of_eq (vWeight5_8_even_sub_one hev.1 hev.2)
                  · exact le_of_eq (vWeight5_8_even_add_one hev.1 hev.2)
                · by_cases hvh : v = h
                  · subst hvh; simp only [d_fn, S8, mem_insert, hvx, hvz, hvg, hvZ, hvd, true_or, or_true, ite_false, ite_true]
                    rw [hdeg_tog v, if_pos (Or.inr rfl)]
                    have hev := mem_evenActive_iff_bs.mp hhE
                    split_ifs
                    · exact le_of_eq (vWeight5_8_even_sub_one hev.1 hev.2)
                    · exact le_of_eq (vWeight5_8_even_add_one hev.1 hev.2)
                  · simp only [d_fn, S8, mem_insert, hvx, hvz, hvg, hvZ, hvd, hvh, or_self, ite_false, add_zero]
                    rw [hdeg_tog v, if_neg (by simp [hvd, hvh])]
      omega
    exact ⟨V, inferInstance, H, 1, Or.inl (by omega), hscore_lt,
      restore_deg4_c23_toggle hxE hzE hxz hno_xz hx4 hz4 hc2 hd_Ax hd_notAz hg_Az hg_notAx hh_Az hh_notAx hhg.symm hhd.symm
        (fun a ha => hZ_le4 a (mem_erase.mpr ⟨fun h' : a = d => hd_notAz (h' ▸ (mem_inter.mp ha).2), (mem_inter.mp ha).1⟩))⟩
  · -- **Case `c = 3`: 1 leaf at `d`, cost `0`, drop `+3 > 0`!**
    have hZ_eq_inter : Z = evenNbr G x ∩ evenNbr G z :=
      (Finset.eq_of_subset_of_card_le
        (fun a ha => mem_erase.mpr ⟨fun h' : a = d => hd_notAz (h' ▸ (mem_inter.mp ha).2), (mem_inter.mp ha).1⟩)
        (by rw [hZ3, hc3])).symm
    have hsd_z_eq : evenNbr G z \ evenNbr G x = {g} :=
      (Finset.eq_of_subset_of_card_le (fun t ht => by rw [mem_singleton.mp ht]; exact hg_sd)
        (by rw [card_singleton, Finset.card_sdiff, hz4, hc3])).symm
    let G1 := attachLeaf G d
    let Z1 : Finset (Option V) := Z.image some
    let F := deleteStar G1 (some x) Z1
    let H := deleteEdges F {s(some z, some g)}
    have hZ1_3 : Z1.card = 3 := by rw [card_image_of_injective _ (Option.some_injective V), hZ3]
    have hZ1_sub : Z1 ⊆ nbr G1 (some x) := fun t ht => by
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht; exact (mem_nbr G1).mpr (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hu)).1
    have hF_zg : F.Adj (some z) (some g) := ⟨(mem_evenNbr_iff_bs.mp hg_Az).1, fun ⟨t, _, hEq⟩ => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxz (Option.some.inj h1).symm; exact hgx (Option.some.inj h2)⟩
    have hdeg_none : (nbr H none).card = 1 := by
      change (nbr (deleteEdges (deleteStar G1 (some x) Z1) {s(some z, some g)}) none).card = 1
      rw [card_nbr_deleteEdge hF_zg none, if_neg (by simp), card_nbr_deleteStar hZ1_sub none,
        if_neg (by simp), if_neg (by simp [Z1]), card_nbr_attachLeaf_none]
    have hdegH_some : ∀ v : V, (nbr H (some v)).card =
        if v = x then (nbr G x).card - 3
        else if v = z then (nbr G z).card - 1
        else if v = g then (nbr G g).card - 1
        else if v = d then (nbr G d).card + 1
        else if v ∈ Z then (nbr G v).card - 1
        else (nbr G v).card := fun v => by
      change (nbr (deleteEdges (deleteStar G1 (some x) Z1) {s(some z, some g)}) (some v)).card = _
      rw [card_nbr_deleteEdge hF_zg (some v), card_nbr_deleteStar hZ1_sub (some v),
        card_nbr_attachLeaf_some G d x, card_nbr_attachLeaf_some G d v, hZ1_3]
      have hm : some v ∈ Z1 ↔ v ∈ Z := by simp [Z1]
      by_cases hvx : v = x; subst hvx; simp [hxz, hgx.symm, hdx.symm]
      by_cases hvz : v = z; subst hvz; simp [hvx, hzZ, hm, hdz.symm]
      by_cases hvg : v = g; subst hvg; simp [hvx, hvz, hgZ, hm, hdg.symm]
      by_cases hvd : v = d; subst hvd; simp [hvx, hvz, hvg, hdZ, hm]
      by_cases hvZ : v ∈ Z <;> simp [hvx, hvz, hvg, hvd, hm, hvZ]
    have hZ_oddH : ∀ t ∈ Z1, (nbr H t).card % 2 = 1 := fun t ht => by
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      rw [hdegH_some u, if_neg (fun h' : u = x => hxZ (h' ▸ hu)), if_neg (fun h' : u = z => hzZ (h' ▸ hu)),
        if_neg (fun h' : u = g => hgZ (h' ▸ hu)), if_neg (fun h' : u = d => hdZ (h' ▸ hu)), if_pos hu]
      have := hZeven u hu; omega
    have hx_oddH : (nbr H (some x)).card % 2 = 1 := by
      rw [hdegH_some x, if_pos rfl]; have := mem_evenActive_iff_bs.mp hxE
      have : 4 ≤ (nbr G x).card := hx4 ▸ card_le_card (filter_subset _ _); omega
    have hz_oddH : (nbr H (some z)).card % 2 = 1 := by
      rw [hdegH_some z, if_neg hxz.symm, if_pos rfl]; have := mem_evenActive_iff_bs.mp hzE; omega
    have hg_oddH : (nbr H (some g)).card % 2 = 1 := by
      rw [hdegH_some g, if_neg hgx, if_neg hgz, if_pos rfl]; have := mem_evenActive_iff_bs.mp hgE; omega
    have hxnbr_odd : ∀ t ∈ nbr H (some x), (nbr H t).card % 2 = 1 := fun t ht => by
      have hHt : H.Adj (some x) t := (mem_nbr H).mp ht
      cases t with
      | none => exact absurd hHt.1.1 (by simp [G1, attachLeaf, hdx.symm])
      | some u =>
        have hGxu : G.Adj x u := hHt.1.1
        have huZ : u ∉ Z := fun h' => hHt.1.2 ⟨some u, mem_image.mpr ⟨u, h', rfl⟩, rfl⟩
        have huz : u ≠ z := fun h' => hno_xz (h' ▸ hGxu)
        have hug : u ≠ g := fun h' => hg_notAx (mem_evenNbr_iff_bs.mpr ⟨h' ▸ hGxu, hgE⟩)
        rw [hdegH_some u, if_neg hGxu.ne.symm, if_neg huz, if_neg hug]
        by_cases hud : u = d
        · subst hud; rw [if_pos rfl]; have := mem_evenActive_iff_bs.mp hdE; omega
        · rw [if_neg hud, if_neg huZ]
          have hpos : 0 < (nbr G u).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGxu.symm⟩
          by_contra hne
          exact huZ (mem_erase.mpr ⟨hud, mem_evenNbr_iff_bs.mpr ⟨hGxu, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩⟩)
    have hznbr_odd : ∀ t ∈ nbr H (some z), (nbr H t).card % 2 = 1 := fun t ht => by
      have hHt : H.Adj (some z) t := (mem_nbr H).mp ht
      cases t with
      | none => exact absurd hHt.1.1 (by simp [G1, attachLeaf, hdz.symm])
      | some u =>
        have hGzu : G.Adj z u := hHt.1.1
        have hug : u ≠ g := fun h' => hHt.2 (h' ▸ rfl)
        have hux : u ≠ x := fun h' => hno_xz (h' ▸ hGzu).symm
        by_cases huZ : u ∈ Z
        · exact hZ_oddH (some u) (mem_image.mpr ⟨u, huZ, rfl⟩)
        · rw [hdegH_some u, if_neg hux, if_neg hGzu.ne.symm, if_neg hug]
          by_cases hud : u = d
          · subst hud; rw [if_pos rfl]; have := mem_evenActive_iff_bs.mp hdE; omega
          · rw [if_neg hud, if_neg huZ]
            have hpos : 0 < (nbr G u).card := card_pos.mpr ⟨z, (mem_nbr G).mpr hGzu.symm⟩
            by_contra hne
            have huAz : u ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨hGzu, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩
            by_cases huAx : u ∈ evenNbr G x
            · exact huZ (mem_erase.mpr ⟨hud, huAx⟩)
            · have : u ∈ ({g} : Finset V) := hsd_z_eq ▸ mem_sdiff.mpr ⟨huAz, huAx⟩
              exact hug (mem_singleton.mp this)
    have hx_ev0 : evenNbr H (some x) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      obtain ⟨hxt, htE⟩ := mem_evenNbr_iff_bs.mp ht
      have := hxnbr_odd t ((mem_nbr H).mpr hxt); have := (mem_evenActive_iff_bs.mp htE).2; omega
    have hz_ev0 : evenNbr H (some z) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      obtain ⟨hzt, htE⟩ := mem_evenNbr_iff_bs.mp ht
      have := hznbr_odd t ((mem_nbr H).mpr hzt); have := (mem_evenActive_iff_bs.mp htE).2; omega
    have hH_none_d : H.Adj (some d) none := ⟨⟨rfl, fun ⟨t, _, hEq⟩ => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hdx (Option.some.inj h1); cases h2⟩, fun hEq => by
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hdz (Option.some.inj h1); cases h2⟩
    have hdel : ∀ v : V, v ≠ d ∧ v ≠ x ∧ v ≠ z → ∀ u, (u = d ∨ u = x ∨ u = z) → G.Adj v u →
        ¬ H.Adj (some v) (some u) → (u = x ∧ v ∈ Z) ∨ (u = z ∧ v = g) := by
      intro v hv u hu hGu hno
      rcases hu with rfl | rfl | rfl
      · exfalso; apply hno; refine ⟨⟨hGu, fun ⟨t, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hv.2.1 (Option.some.inj h1)
          · exact hdx (Option.some.inj h2)
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hv.2.2 (Option.some.inj h1)
          · exact hdz (Option.some.inj h2)
      · left; refine ⟨rfl, ?_⟩; by_contra hvZ; apply hno
        refine ⟨⟨hGu, fun ⟨t, ht, hEq⟩ => ?_⟩, fun hEq => ?_⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv.2.1 (Option.some.inj h1)
          · obtain ⟨w, hw, hEq2⟩ := mem_image.mp ht; exact hvZ (Option.some.inj (h1.trans hEq2.symm) ▸ hw)
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hv.2.2 (Option.some.inj h1)
          · exact hxz (Option.some.inj h2)
      · right; refine ⟨rfl, ?_⟩; by_contra hvg; apply hno
        refine ⟨⟨hGu, fun ⟨t, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hv.2.1 (Option.some.inj h1)
          · exact hxz (Option.some.inj h2).symm
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv.2.2 (Option.some.inj h1)
          · exact hvg (Option.some.inj h1)
    have hSH0 : SETCompCount H = 0 := by
      refine SETCompCount_zero_of_even_cut hconn hnoSET hnocut Option.some (Option.some_injective V)
        {none, some d, some x, some z}
        (fun C hC => Finset.disjoint_right.mpr fun t ht => by
          have hnone_out : none ∉ C := not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by
            have : (evenNbr H none).card ≤ (nbr H none).card :=
              card_le_card fun w hw => (mem_nbr H).mpr (mem_evenNbr_iff_bs.mp hw).1
            rw [hdeg_none] at this; omega)
          simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl
          · exact hnone_out
          · exact not_mem_isSETComp5_8_of_adj_not_mem hC hH_none_d hnone_out
          · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hx_ev0, card_empty]; omega)
          · exact not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hz_ev0, card_empty]; omega))
        (fun t ht => by cases t with | none => exact (ht (by simp)).elim | some v => exact ⟨v, rfl⟩)
        (fun u v hu hv => by
          simp only [mem_insert, mem_singleton, Option.some.injEq, not_or] at hu hv
          refine ⟨fun h => h.1.1, fun hG => ⟨⟨hG, fun ⟨t, _, hEq⟩ => ?_⟩, fun hEq => ?_⟩⟩
          · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hu.2.2.1 (Option.some.inj h1)
            · exact hv.2.2.1 (Option.some.inj h2)
          · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hu.2.2.2 (Option.some.inj h1)
            · exact hv.2.2.2 (Option.some.inj h2))
        (fun v hv u1 hu1 hG hnotH => by
          simp only [mem_insert, mem_singleton, Option.some.injEq, not_or] at hv
          simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or] at hu1
          rcases hdel v hv.2 u1 hu1 hG hnotH with ⟨rfl, hvZ⟩ | ⟨rfl, rfl⟩
          · refine ⟨hZ_oddH (some v) (mem_image.mpr ⟨v, hvZ, rfl⟩), hxE, fun u2 hu2 hG2 hno2 => ?_⟩
            simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or] at hu2
            rcases hdel v hv.2 u2 hu2 hG2 hno2 with ⟨rfl, _⟩ | ⟨rfl, rfl⟩; rfl; exact (hgZ hvZ).elim
          · refine ⟨hg_oddH, hzE, fun u2 hu2 hG2 hno2 => ?_⟩
            simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or] at hu2
            rcases hdel v hv.2 u2 hu2 hG2 hno2 with ⟨rfl, hgZ'⟩ | ⟨rfl, _⟩; exact (hgZ hgZ').elim; rfl)
        (fun W0 _ hnb hbad hnotH => Or.inl (by
          have hsub : (Finset.univ.filter fun u => u ∉ W0 ∧ ∃ v ∈ W0, G.Adj v u) ⊆ {x, z} := fun u hu => by
            obtain ⟨_, huW0, v, hvW0, hvu⟩ := mem_filter.mp hu
            have hv' : v ≠ d ∧ v ≠ x ∧ v ≠ z := by
              have := hnb v hvW0; simp only [mem_insert, mem_singleton, Option.some.injEq, not_or] at this; exact this.2
            have hu' : u = d ∨ u = x ∨ u = z := by
              have := hbad v hvW0 u huW0 hvu
              simp only [mem_insert, mem_singleton, Option.some.injEq, reduceCtorEq, false_or] at this; exact this
            rcases hdel v hv' u hu' hvu (hnotH v hvW0 u huW0) with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [h1]; exact mem_insert_self x {z}
            · rw [h1]; exact mem_insert_of_mem (mem_singleton_self z)
          exact (card_le_card hsub).trans (Finset.card_le_two)))
    have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
      refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) Option.some (Option.some_injective V) fun w hw h5 => ?_
      cases w with
      | none => have := (mem_evenActive_iff_bs.mp hw).2; rw [hdeg_none] at this; omega
      | some v =>
        have hvx : v ≠ x := fun h' => by subst h'; rw [hx_ev0, card_empty] at h5; omega
        have hvz : v ≠ z := fun h' => by subst h'; rw [hz_ev0, card_empty] at h5; omega
        have hvg : v ≠ g := fun h' => by subst h'; have := (mem_evenActive_iff_bs.mp hw).2; omega
        have hvd : v ≠ d := fun h' => by
          subst h'; have := (mem_evenActive_iff_bs.mp hw).2
          rw [hdegH_some v, if_neg hvx, if_neg hvz, if_neg hvg, if_pos rfl] at this
          have := (mem_evenActive_iff_bs.mp hdE).2; omega
        have hvZ : v ∉ Z := fun h' => by
          have := (mem_evenActive_iff_bs.mp hw).2; have := hZ_oddH (some v) (mem_image.mpr ⟨v, h', rfl⟩); omega
        refine ⟨v, rfl, ?_⟩
        ext t; cases t with
        | none =>
          simp only [mem_nbr, mem_image, reduceCtorEq, and_false, exists_false, iff_false]
          intro hH; exact hvd (by simpa [G1, attachLeaf] using hH.1.1)
        | some u =>
          simp only [mem_nbr, mem_image, Option.some.injEq, exists_eq_right, H, F, deleteStar, deleteEdges,
            Set.mem_singleton_iff, Set.mem_ofPred_eq, G1, attachLeaf]
          refine ⟨fun h => h.1.1, fun hG => ⟨⟨hG, fun ⟨q, hq, hEq⟩ => ?_⟩, fun hEq => ?_⟩⟩
          · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hvx (Option.some.inj h1)
            · obtain ⟨q', hq', hEq2⟩ := mem_image.mp hq; exact hvZ (Option.some.inj (h1.trans hEq2.symm) ▸ hq')
          · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hvz (Option.some.inj h1)
            · exact hvg (Option.some.inj h1)
    have hscore_lt : scoreLambda5_8 H + 3 ≤ scoreLambda5_8 G := by
      have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
      rw [hSH0, Nat.cast_zero, add_zero] at h1; rw [hSG0, Nat.cast_zero, add_zero] at h2
      rw [Fintype.sum_option, hdeg_none, vWeight5_8_one] at h1
      let S7 : Finset V := insert x (insert z (insert g (insert d Z)))
      have hS7_c : S7.card = 7 := by
        rw [card_insert_of_notMem (by simp [hxz, hgx.symm, hdx.symm, hxZ]),
          card_insert_of_notMem (by simp [hgz.symm, hdz.symm, hzZ]),
          card_insert_of_notMem (by simp [hdg.symm, hgZ]),
          card_insert_of_notMem hdZ, hZ3]
      let d_fn : V → ℤ := fun v => if v ∈ S7 then 1 else 0
      have hd_sum : ∑ v : V, d_fn v = 7 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hS7_c]; norm_num
      have hle : (∑ v : V, vWeight5_8 (nbr H (some v)).card) + ∑ v : V, d_fn v ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [hdegH_some v]
        by_cases hvx : v = x
        · subst hvx; simp only [d_fn, S7, mem_insert, true_or, ite_true]
          have hev := mem_evenActive_iff_bs.mp hxE; have : 4 ≤ (nbr G v).card := hx4 ▸ card_le_card (filter_subset _ _)
          rw [vWeight5_8_even_pos hev.1 hev.2, vWeight5_8_odd (by omega)]; norm_num
        · by_cases hvz : v = z
          · subst hvz; simp only [d_fn, S7, mem_insert, hvx, true_or, or_true, ite_false, ite_true]
            exact le_of_eq (vWeight5_8_even_sub_one (mem_evenActive_iff_bs.mp hzE).1 (mem_evenActive_iff_bs.mp hzE).2)
          · by_cases hvg : v = g
            · subst hvg; simp only [d_fn, S7, mem_insert, hvx, hvz, true_or, or_true, ite_false, ite_true]
              exact le_of_eq (vWeight5_8_even_sub_one (mem_evenActive_iff_bs.mp hgE).1 (mem_evenActive_iff_bs.mp hgE).2)
            · by_cases hvd : v = d
              · subst hvd; simp only [d_fn, S7, mem_insert, hvx, hvz, hvg, true_or, or_true, ite_false, ite_true]
                exact le_of_eq (vWeight5_8_even_add_one (mem_evenActive_iff_bs.mp hdE).1 (mem_evenActive_iff_bs.mp hdE).2)
              · by_cases hvZ : v ∈ Z
                · simp only [d_fn, S7, mem_insert, hvx, hvz, hvg, hvd, hvZ, or_true, ite_false, ite_true]
                  exact le_of_eq (vWeight5_8_even_sub_one (hZeven v hvZ).1 (hZeven v hvZ).2)
                · simp only [d_fn, S7, mem_insert, hvx, hvz, hvg, hvd, hvZ, or_self, ite_false, add_zero, le_refl]
      omega
    have hdegF : ∀ t : Option V, (nbr F t).card =
        if t = some x then (nbr G1 t).card - 3
        else if t ∈ Z1 then (nbr G1 t).card - 1
        else (nbr G1 t).card := fun t => by
      change (nbr (deleteStar G1 (some x) Z1) t).card = _; rw [card_nbr_deleteStar hZ1_sub t, hZ1_3]
      by_cases htx : t = some x
      · subst htx; simp
      · simp [htx]
    have hlast : ∀ a ∈ Z1, (∀ t, (none : Option (Option V)) = some t → a ≠ t) →
        ((nbr G1 a).filter fun t => t ≠ some x ∧ t ≠ some z ∧ ((nbr (deleteStar G1 (some x) Z1) t).card % 2 = 0 ∨ t ∈ Z1)).card ≤ 2 := by
      intro a ha _
      obtain ⟨a0, ha0Z, rfl⟩ := mem_image.mp ha
      have ha0_Az : a0 ∈ evenNbr G z := (mem_inter.mp (hZ_eq_inter ▸ ha0Z)).2
      have hsub : ((nbr G1 (some a0)).filter fun t => t ≠ some x ∧ t ≠ some z ∧ ((nbr (deleteStar G1 (some x) Z1) t).card % 2 = 0 ∨ t ∈ Z1)) ⊆
          (((evenNbr G a0).erase x).erase z).image some := by
        intro t ht; obtain ⟨htn, htx, htz, hcond⟩ := mem_filter.mp ht
        cases t with
        | none =>
          have ha0d : a0 ≠ d := fun h' => hdZ (h' ▸ ha0Z)
          exact absurd ((mem_nbr G1).mp htn) (by simp [G1, attachLeaf, ha0d])
        | some u =>
          have hux : u ≠ x := fun h' => htx (congrArg some h')
          have huz : u ≠ z := fun h' => htz (congrArg some h')
          have hGa0u : G.Adj a0 u := (mem_nbr G1).mp htn
          have huE : u ∈ evenActive G := by
            rcases hcond with h0 | huZ1
            · by_cases huZ : u ∈ Z
              · exact (mem_evenNbr_iff_bs.mp (mem_of_mem_erase huZ)).2
              · have huZ1 : some u ∉ Z1 := fun h' => by obtain ⟨w, hw, hEq⟩ := mem_image.mp h'; exact huZ (Option.some.inj hEq ▸ hw)
                rw [hdegF (some u), if_neg htx, if_neg huZ1, card_nbr_attachLeaf_some] at h0
                by_cases hud : u = d
                · subst hud; rw [if_pos rfl] at h0; have := (mem_evenActive_iff_bs.mp hdE).2; omega
                · rw [if_neg hud, add_zero] at h0
                  exact mem_evenActive_iff_bs.mpr ⟨card_pos.mpr ⟨a0, (mem_nbr G).mpr hGa0u.symm⟩, h0⟩
            · obtain ⟨w, hw, hEq⟩ := mem_image.mp huZ1; rw [← Option.some.inj hEq]
              exact (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hw)).2
          exact mem_image.mpr ⟨u, mem_erase.mpr ⟨huz, mem_erase.mpr ⟨hux, mem_evenNbr_iff_bs.mpr ⟨hGa0u, huE⟩⟩⟩, rfl⟩
      have hx_in : x ∈ evenNbr G a0 := mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp (mem_of_mem_erase ha0Z)).1.symm, hxE⟩
      have hz_in : z ∈ (evenNbr G a0).erase x := mem_erase.mpr ⟨hxz.symm, mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp ha0_Az).1.symm, hzE⟩⟩
      have hka4 := hZ_le4 a0 ha0Z
      exact (card_le_card hsub).trans (by rw [card_image_of_injective _ (Option.some_injective V), card_erase_of_mem hz_in, card_erase_of_mem hx_in]; omega)
    have hlift1 : Lift H G1 0 :=
      restore_deg4_c23_core (G := G1) hZ1_3
        (fun h' => by obtain ⟨u, hu, hEq⟩ := mem_image.mp h'; exact hxZ (Option.some.inj hEq ▸ hu))
        hZ1_sub (mem_evenNbr_iff_bs.mp hg_Az).1 (Option.some_injective V |>.ne hxz.symm) (Option.some_injective V |>.ne hgx)
        (fun h' => by obtain ⟨u, hu, hEq⟩ := mem_image.mp h'; exact hzZ (Option.some.inj hEq ▸ hu))
        (fun h' => by obtain ⟨u, hu, hEq⟩ := mem_image.mp h'; exact hgZ (Option.some.inj hEq ▸ hu))
        (fun h' => hg_notAx (mem_evenNbr_iff_bs.mpr ⟨h', hgE⟩))
        ⟨hx_oddH, hz_oddH, hg_oddH, hznbr_odd, hxnbr_odd, hZ_oddH⟩ none (fun _ h' => by cases h')
        (fun a ha hau => by convert hlast a ha hau)
    refine ⟨Option V, inferInstance, H, 0, Or.inl (by omega), by omega, fun P0 hP0 => ?_⟩
    obtain ⟨R, hR, hRlen⟩ := hlift1 P0 hP0
    obtain ⟨P, hP, hPlen⟩ := clip_leaf G d R hR
    exact ⟨P, hP, by omega⟩

set_option maxHeartbeats 400000 in
/-- **Clique Reduction 1 (`red_sep_shared_odd_nbr_67`, Universal Separation):**
    Two disjoint `K_6`/`K_7` components `insert x X` and `insert z Z` (all 3 pairs `(5,5)`, `(5,6)`, `(6,6)`)
    sharing an odd neighbor `u` (after `hno_pure6`, so `deg >= 8` on `K_7` and `deg >= 6` on `K_6`):
    cost `1`, drop `>= 10 - 1 = 9 >= 8`, lifting via `restore_shared_odd_nbr_67`! -/
private lemma red_sep_shared_odd_nbr_67 {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G)
    {x z u : V} (hxE : x ∈ evenActive G) (hzE : z ∈ evenActive G)
    (hx56 : (evenNbr G x).card = 5 ∨ (evenNbr G x).card = 6)
    (hz56 : (evenNbr G z).card = 5 ∨ (evenNbr G z).card = 6)
    (hKx : IsEvenCliqueComp G (insert x (evenNbr G x)) ((evenNbr G x).card + 1))
    (hKz : IsEvenCliqueComp G (insert z (evenNbr G z)) ((evenNbr G z).card + 1))
    (hdisjC : Disjoint (insert x (evenNbr G x)) (insert z (evenNbr G z)))
    (hxu : G.Adj x u) (hzu : G.Adj z u) (hu_odd : (nbr G u).card % 2 = 1)
    (hdx_ok : (evenNbr G x).card = 6 → 8 ≤ (nbr G x).card)
    (hdz_ok : (evenNbr G z).card = 6 → 8 ≤ (nbr G z).card) :
    ReductionLambda5_8 G := by
  let X := evenNbr G x
  let Z := evenNbr G z
  let H := deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}
  have hdisjXZ : Disjoint X Z := hdisjC.mono (subset_insert x X) (subset_insert z Z)
  have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hdisjC (mem_insert_self x X) (h.symm ▸ mem_insert_self z Z)
  have hno_xz : ¬ G.Adj x z := fun h =>
    Finset.disjoint_left.mp hdisjC (mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨h, hzE⟩)) (mem_insert_self z Z)
  have hxX : x ∉ X := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hzZ : z ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hxZ : x ∉ Z := fun h => Finset.disjoint_left.mp hdisjC (mem_insert_self x X) (mem_insert_of_mem h)
  have hzX : z ∉ X := fun h => Finset.disjoint_left.mp hdisjC (mem_insert_of_mem h) (mem_insert_self z Z)
  have huX : u ∉ X := fun h => by have := (mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp h).2).2; omega
  have huZ : u ∉ Z := fun h => by have := (mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp h).2).2; omega
  have hXsub : X ⊆ nbr G x := filter_subset _ _
  have hZsub : Z ⊆ nbr G z := filter_subset _ _
  have hno_xZ : ∀ w ∈ Z, ¬ G.Adj x w := fun w hw hxw =>
    Finset.disjoint_left.mp hdisjC (mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hxw, (mem_evenNbr_iff_bs.mp hw).2⟩)) (mem_insert_of_mem hw)
  have hno_zX : ∀ w ∈ X, ¬ G.Adj z w := fun w hw hzw =>
    Finset.disjoint_left.mp hdisjC (mem_insert_of_mem hw) (mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hzw, (mem_evenNbr_iff_bs.mp hw).2⟩))
  have hno_XZ : ∀ a ∈ X, ∀ b ∈ Z, ¬ G.Adj a b := fun a ha b hb hab => by
    have hb_in : b ∈ insert x X := evenNbr_subset_of_cliqueComp_5_8 hKx ha
      (mem_evenNbr_iff_bs.mpr ⟨hab, (mem_evenNbr_iff_bs.mp hb).2⟩)
    exact Finset.disjoint_left.mp hdisjC hb_in (mem_insert_of_mem hb)
  have hdeg_u3 : 3 ≤ (nbr G u).card := by
    have hsub : ({x, z} : Finset V) ⊆ nbr G u := fun w hw => by
      simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
      · exact (mem_nbr G).mpr hxu.symm
      · exact (mem_nbr G).mpr hzu.symm
    have h2 : 2 ≤ (nbr G u).card := (card_pair hxz) ▸ card_le_card hsub
    omega
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then (nbr G x).card - (X.card + 1)
      else if v = z then (nbr G z).card - (Z.card + 1)
      else if v = u then (nbr G u).card - 2
      else if v ∈ X ∨ v ∈ Z then (nbr G v).card - 1
      else (nbr G v).card := by
    intro v
    let H1 := deleteStar G x X
    let H2 := deleteStar H1 z Z
    have hZ_H1 : Z ⊆ nbr H1 z := fun w hw => by
      rw [mem_nbr]; refine ⟨(mem_nbr G).mp (hZsub hw), ?_⟩
      rintro ⟨t, _, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxz h1.symm
      · exact hxZ (h2 ▸ hw)
    have hxu_H2 : H2.Adj x u := ⟨⟨hxu, fun ⟨t, ht, hEq⟩ => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact huX ht; exact hxX (h1 ▸ ht)⟩,
      fun ⟨t, _, hEq⟩ => by rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxz h1; exact hzu.ne h2.symm⟩
    have hzu_H2' : (deleteEdges H2 {s(x, u)}).Adj z u := ⟨⟨⟨hzu, fun ⟨t, _, hEq⟩ => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxz h1.symm; exact hxu.ne h2.symm⟩,
      fun ⟨t, ht, hEq⟩ => by rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact huZ ht; exact hzZ (h1 ▸ ht)⟩,
      fun hEq => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxz h1.symm; exact hzu.ne h1⟩
    have hH_eq : H = deleteEdges (deleteEdges H2 {s(x, u)}) {s(z, u)} := by
      ext a b; simp only [H, H2, H1, deleteEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h, hno⟩ => ⟨⟨h, fun h1 => hno (Or.inl h1)⟩, fun h2 => hno (Or.inr h2)⟩,
        fun ⟨⟨h, h1⟩, h2⟩ => ⟨h, fun h' => h'.elim h1 h2⟩⟩
    rw [hH_eq, card_nbr_deleteEdge hzu_H2' v, card_nbr_deleteEdge hxu_H2 v,
      card_nbr_deleteStar hZ_H1 v, card_nbr_deleteStar hXsub z, card_nbr_deleteStar hXsub v]
    by_cases hvx : v = x
    · subst hvx; simp only [ite_true, hxz, hxu.ne, hxZ, ite_false, true_or, or_self, Nat.sub_zero]; omega
    · by_cases hvz : v = z
      · subst hvz; simp only [hvx, ite_false, ite_true, hzu.ne, hzX, true_or, or_self, Nat.sub_zero]; omega
      · by_cases hvu : v = u
        · subst hvu; simp only [hvx, hvz, ite_false, ite_true, huX, huZ, or_self, or_true]; omega
        · by_cases hvX : v ∈ X
          · simp only [hvx, hvz, hvu, hvX, Finset.disjoint_left.mp hdisjXZ hvX, ite_false, ite_true, true_or, or_self, Nat.sub_zero]
          · by_cases hvZ : v ∈ Z <;> simp only [hvx, hvz, hvu, hvX, hvZ, ite_false, ite_true, or_true, or_self, Nat.sub_zero]
  have hXZ_even : ∀ v, v ∈ X ∨ v ∈ Z → 0 < (nbr G v).card ∧ (nbr G v).card % 2 = 0 := fun v hv => by
    rcases hv with h | h <;> exact mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp h).2
  have hu_oddH : (nbr H u).card % 2 = 1 := by
    rw [hdegH u, if_neg hxu.ne.symm, if_neg hzu.ne.symm, if_pos rfl]; omega
  have hodd_all : ∀ v ∈ X ∪ Z ∪ nbr H x ∪ nbr H z, (nbr H v).card % 2 = 1 := by
    intro v hv
    have hvx : v ≠ x := by
      rcases mem_union.mp hv with h1 | hnz
      · rcases mem_union.mp h1 with h2 | hnx
        · rcases mem_union.mp h2 with hvX | hvZ; exact fun h => hxX (h ▸ hvX); exact fun h => hxZ (h ▸ hvZ)
        · exact ((mem_nbr H).mp hnx).1.1.1.ne.symm
      · exact fun h => hno_xz ((mem_nbr H).mp (h ▸ hnz)).1.1.1.symm
    have hvz : v ≠ z := by
      rcases mem_union.mp hv with h1 | hnz
      · rcases mem_union.mp h1 with h2 | hnx
        · rcases mem_union.mp h2 with hvX | hvZ; exact fun h => hzX (h ▸ hvX); exact fun h => hzZ (h ▸ hvZ)
        · exact fun h => hno_xz ((mem_nbr H).mp (h ▸ hnx)).1.1.1
      · exact ((mem_nbr H).mp hnz).1.1.1.ne.symm
    have hvu : v ≠ u := by
      rcases mem_union.mp hv with h1 | hnz
      · rcases mem_union.mp h1 with h2 | hnx
        · rcases mem_union.mp h2 with hvX | hvZ; exact fun h => huX (h ▸ hvX); exact fun h => huZ (h ▸ hvZ)
        · exact fun h => ((mem_nbr H).mp (h ▸ hnx)).2 (Set.mem_insert _ _)
      · exact fun h => ((mem_nbr H).mp (h ▸ hnz)).2 (Set.mem_insert_of_mem _ rfl)
    rw [hdegH v, if_neg hvx, if_neg hvz, if_neg hvu]
    by_cases hvXZ : v ∈ X ∨ v ∈ Z
    · rw [if_pos hvXZ]; have := hXZ_even v hvXZ; omega
    · rw [if_neg hvXZ]; push Not at hvXZ
      rcases mem_union.mp hv with h1 | hnz
      · rcases mem_union.mp h1 with h2 | hnx
        · rcases mem_union.mp h2 with hvX | hvZ; exact (hvXZ.1 hvX).elim; exact (hvXZ.2 hvZ).elim
        · have hGxv := ((mem_nbr H).mp hnx).1.1.1
          have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGxv.symm⟩
          by_contra hne; exact hvXZ.1 (mem_evenNbr_iff_bs.mpr ⟨hGxv, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
      · have hGzv := ((mem_nbr H).mp hnz).1.1.1
        have hpos : 0 < (nbr G v).card := card_pos.mpr ⟨z, (mem_nbr G).mpr hGzv.symm⟩
        by_contra hne; exact hvXZ.2 (mem_evenNbr_iff_bs.mpr ⟨hGzv, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
  have hx_ev0 : evenNbr H x = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hxw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    have := hodd_all w (by simp [(mem_nbr H).mpr hxw]); have := (mem_evenActive_iff_bs.mp hwE).2; omega
  have hz_ev0 : evenNbr H z = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hzw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    have := hodd_all w (by simp [(mem_nbr H).mpr hzw]); have := (mem_evenActive_iff_bs.mp hwE).2; omega
  have hX_nbr_odd : ∀ a ∈ X, ∀ t ∈ nbr H a, (nbr H t).card % 2 = 1 := fun a ha t ht => by
    have hat := (mem_nbr H).mp ht
    have htx : t ≠ x := fun h => hat.1.1.2 ⟨a, ha, h ▸ Sym2.eq_swap⟩
    have htz : t ≠ z := fun h => hno_zX a ha (h ▸ hat.1.1.1).symm
    by_cases htu : t = u; subst htu; exact hu_oddH
    by_cases htXZ : t ∈ X ∨ t ∈ Z
    · exact hodd_all t (by rcases htXZ with h | h <;> simp [h])
    · rw [hdegH t, if_neg htx, if_neg htz, if_neg htu, if_neg htXZ]
      have hpos : 0 < (nbr G t).card := card_pos.mpr ⟨a, (mem_nbr G).mpr hat.1.1.1.symm⟩
      by_contra hne
      have ht_evG : t ∈ evenNbr G a := mem_evenNbr_iff_bs.mpr ⟨hat.1.1.1, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩
      rcases mem_insert.mp (evenNbr_subset_of_cliqueComp_5_8 hKx ha ht_evG) with rfl | h
      · exact htx rfl
      · exact htXZ (Or.inl h)
  have hZ_nbr_odd : ∀ b ∈ Z, ∀ t ∈ nbr H b, t ≠ x ∧ t ∉ X ∧ (nbr H t).card % 2 = 1 := fun b hb t ht => by
    have hbt := (mem_nbr H).mp ht
    have htx : t ≠ x := fun h => hno_xZ b hb (h ▸ hbt.1.1.1).symm
    have htX : t ∉ X := fun h => hno_XZ t h b hb hbt.1.1.1.symm
    have htz : t ≠ z := fun h => hbt.1.2 ⟨b, hb, h ▸ Sym2.eq_swap⟩
    refine ⟨htx, htX, ?_⟩
    by_cases htu : t = u; subst htu; exact hu_oddH
    by_cases htZ : t ∈ Z
    · exact hodd_all t (by simp [htZ])
    · rw [hdegH t, if_neg htx, if_neg htz, if_neg htu, if_neg (by simp [htX, htZ])]
      have hpos : 0 < (nbr G t).card := card_pos.mpr ⟨b, (mem_nbr G).mpr hbt.1.1.1.symm⟩
      by_contra hne
      have ht_evG : t ∈ evenNbr G b := mem_evenNbr_iff_bs.mpr ⟨hbt.1.1.1, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩
      rcases mem_insert.mp (evenNbr_subset_of_cliqueComp_5_8 hKz hb ht_evG) with rfl | h
      · exact htz rfl
      · exact htZ h
  have hX_ev0 : ∀ a ∈ X, evenNbr H a = ∅ := fun a ha => by
    rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
    obtain ⟨hat, htE⟩ := mem_evenNbr_iff_bs.mp ht
    have := hX_nbr_odd a ha t ((mem_nbr H).mpr hat); have := (mem_evenActive_iff_bs.mp htE).2; omega
  have hZ_ev0 : ∀ b ∈ Z, evenNbr H b = ∅ := fun b hb => by
    rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
    obtain ⟨hbt, htE⟩ := mem_evenNbr_iff_bs.mp ht
    have := (hZ_nbr_odd b hb t ((mem_nbr H).mpr hbt)).2.2; have := (mem_evenActive_iff_bs.mp htE).2; omega
  have hSH_le1 : SETCompCount H ≤ 1 := by
    have hhit : ∀ C : Finset V, IsSETComp5_8 H C → ∃ y ∈ ({u} : Finset V), y ∈ C := fun C hC => by
      by_contra hno; push Not at hno
      have hu_out : u ∉ C := hno u (mem_singleton_self u)
      have hx_out : x ∉ C := not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hx_ev0, card_empty]; omega)
      have hz_out : z ∉ C := not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hz_ev0, card_empty]; omega)
      have hX_out : ∀ a ∈ X, a ∉ C := fun a ha => not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hX_ev0 a ha, card_empty]; omega)
      have hZ_out : ∀ b ∈ Z, b ∉ C := fun b hb => not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hZ_ev0 b hb, card_empty]; omega)
      have hC_closedG : ∀ p ∈ C, ∀ q, G.Adj p q → q ∈ C := fun p hpC q hpq => by
        have hpx : p ≠ x := fun h => hx_out (h ▸ hpC); have hpz : p ≠ z := fun h => hz_out (h ▸ hpC)
        have hpu : p ≠ u := fun h => hu_out (h ▸ hpC)
        have hpX : p ∉ X := fun h => hX_out p h hpC; have hpZ : p ∉ Z := fun h => hZ_out p h hpC
        apply hC.2.1 p hpC q
        refine ⟨⟨⟨hpq, fun ⟨t, ht, hEq⟩ => ?_⟩, fun ⟨t, ht, hEq⟩ => ?_⟩, fun hEq => ?_⟩
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hpx h1; exact hpX ht
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hpz h1; exact hpZ ht
        · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hEq
          rcases hEq with hEq | hEq <;> rw [Sym2.eq_iff] at hEq <;> rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hpx h1
          · exact hpu h1
          · exact hpz h1
          · exact hpu h1
      obtain ⟨p0, hp0C⟩ := hC.1
      have hp0_actG : p0 ∈ active G := by
        obtain ⟨q, hq⟩ := (mem_active_iff H).mp (hC.2.2.1 p0 hp0C); exact (mem_active_iff G).mpr ⟨q, hq.1.1.1⟩
      have hact_eq : active G = C := by
        ext q; constructor
        · intro hq; obtain ⟨Wlk⟩ := hconn p0 hp0_actG q hq; exact walk_stays_in_closed_5_8 hC_closedG Wlk hp0C
        · intro hqC; obtain ⟨r, hr⟩ := (mem_active_iff H).mp (hC.2.2.1 q hqC); exact (mem_active_iff G).mpr ⟨r, hr.1.1.1⟩
      have hEqG : restrictGraph H C = G := by
        ext p q; constructor
        · exact fun h => h.1.1.1.1
        · intro hG
          have hpC : p ∈ C := hact_eq ▸ (mem_active_iff G).mpr ⟨q, hG⟩
          have hqC : q ∈ C := hact_eq ▸ (mem_active_iff G).mpr ⟨p, hG.symm⟩
          refine ⟨⟨⟨⟨hG, fun ⟨t, ht, hEq⟩ => ?_⟩, fun ⟨t, ht, hEq⟩ => ?_⟩, fun hEq => ?_⟩, hpC, hqC⟩
          · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hx_out hpC; exact hX_out p ht hpC
          · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hz_out hpC; exact hZ_out p ht hpC
          · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hEq
            rcases hEq with hEq | hEq <;> rw [Sym2.eq_iff] at hEq <;> rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hx_out hpC
            · exact hu_out hpC
            · exact hz_out hpC
            · exact hu_out hpC
      exact hnoSET (hEqG ▸ hC.2.2.2)
    exact (SETCompCount_le_card_hitting hhit).trans (by simp)
  have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
    refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) id Function.injective_id fun y hy h5 => ?_
    have hyx : y ≠ x := fun h => by subst h; rw [hx_ev0, card_empty] at h5; omega
    have hyz : y ≠ z := fun h => by subst h; rw [hz_ev0, card_empty] at h5; omega
    have hyu : y ≠ u := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hy).2; omega
    have hyXZ : ¬ (y ∈ X ∨ y ∈ Z) := fun h => by
      have := (mem_evenActive_iff_bs.mp hy).2; have := hodd_all y (by rcases h with h | h <;> simp [h]); omega
    refine ⟨y, rfl, ?_⟩
    ext t; simp only [id, Finset.image_id, mem_nbr, H, deleteStar, deleteEdges, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun h => h.1.1.1, fun hG => ⟨⟨⟨hG, fun ⟨q, hq, hEq⟩ => ?_⟩, fun ⟨q, hq, hEq⟩ => ?_⟩, fun hEq => ?_⟩⟩
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hyx h1; exact hyXZ (Or.inl hq)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hyz h1; exact hyXZ (Or.inr hq)
    · rcases hEq with hEq | hEq <;> rw [Sym2.eq_iff] at hEq <;> rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hyx h1
      · exact hyu h1
      · exact hyz h1
      · exact hyu h1
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  have hscore_lt : scoreLambda5_8 H + 9 ≤ scoreLambda5_8 G := by
    have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
    rw [hSG0, Nat.cast_zero, add_zero] at h2
    let d_fn : V → ℤ := fun y => if y ∈ X ∪ Z then 1 else 0
    have hX56 : X.card = 5 ∨ X.card = 6 := hx56
    have hZ56 : Z.card = 5 ∨ Z.card = 6 := hz56
    have hd_sum : (10 : ℤ) ≤ ∑ y : V, d_fn y := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_union_of_disjoint hdisjXZ]
      rcases hX56 with h1 | h1 <;> rcases hZ56 with h2 | h2 <;> omega
    have hle : (∑ y : V, vWeight5_8 (nbr H y).card) + ∑ y : V, d_fn y ≤ ∑ y : V, vWeight5_8 (nbr G y).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [hdegH y]
      by_cases hyx : y = x
      · subst hyx; simp only [d_fn, mem_union, hxX, hxZ, or_self, ite_true, ite_false, add_zero]
        have := mem_evenActive_iff_bs.mp hxE; rw [vWeight5_8_even_pos this.1 this.2]; exact vWeight5_8_le_5 _
      · by_cases hyz : y = z
        · subst hyz; simp only [d_fn, mem_union, hzX, hzZ, or_self, hyx, ite_true, ite_false, add_zero]
          have := mem_evenActive_iff_bs.mp hzE; rw [vWeight5_8_even_pos this.1 this.2]; exact vWeight5_8_le_5 _
        · by_cases hyu : y = u
          · subst hyu; simp only [d_fn, mem_union, huX, huZ, or_self, hyx, hyz, ite_true, ite_false, add_zero]
            exact vWeight5_8_odd_sub_two_le hu_odd
          · by_cases hyXZ : y ∈ X ∨ y ∈ Z
            · simp only [d_fn, mem_union, hyx, hyz, hyu, hyXZ, ite_false, ite_true]
              exact le_of_eq (vWeight5_8_even_sub_one (hXZ_even y hyXZ).1 (hXZ_even y hyXZ).2)
            · simp only [d_fn, mem_union, hyx, hyz, hyu, hyXZ, ite_false, add_zero, le_refl]
    omega
  have hX56' : X.card = 5 ∨ X.card = 6 := hx56
  have hZ56' : Z.card = 5 ∨ Z.card = 6 := hz56
  refine ⟨V, inferInstance, H, 1, Or.inl (by omega), by omega,
    restore_shared_odd_nbr_67 (by rcases hX56' with h | h <;> omega) (by rcases hZ56' with h | h <;> omega)
      hdisjXZ hxz hno_xz hxu hzu hxX hzZ hxZ hzX huX huZ hXsub hZsub hno_xZ hno_zX hodd_all ?_ ?_⟩
  · intro h6
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    have hdx8 := hdx_ok h6
    have hx_ev := mem_evenActive_iff_bs.mp hxE
    refine ⟨by change (nbr H x).card % 2 = 1; rw [hdegH x, if_pos rfl, h6]; omega, w0, hw0, hX_nbr_odd w0 hw0⟩
  · intro h6
    obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
    have hdz8 := hdz_ok h6
    have hz_ev := mem_evenActive_iff_bs.mp hzE
    refine ⟨by change (nbr H z).card % 2 = 1; rw [hdegH z, if_neg hxz.symm, if_pos rfl, h6]; omega, w1, hw1, hZ_nbr_odd w1 hw1⟩

/-- **Clique Reduction 2 (`red_sep_k7_hx2`):**
    `K_7` vertex `x` with `h_x = 2` (`deg_G(x) = 8`): cost `1`, drop `>= 5 + 6 - 2 = 9 >= 8`! -/
private lemma red_sep_k7_hx2 {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G)
    {x : V} (hxE : x ∈ evenActive G) (hx6 : (evenNbr G x).card = 6)
    (hK7 : IsEvenCliqueComp G (insert x (evenNbr G x)) 7)
    (hd8 : (nbr G x).card = 8) :
    ReductionLambda5_8 G := by
  let Z := evenNbr G x
  let Ox := nbr G x \ Z
  have hZsub : Z ⊆ nbr G x := filter_subset _ _
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2
  have hOx2 : Ox.card = 2 := by rw [Finset.card_sdiff_of_subset hZsub, hd8, hx6]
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
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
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
      rw [card_nbr_deleteEdge hH0_uv y, card_nbr_delete_vertex_5_8 x y]
      by_cases hyx : y = x; subst hyx; simp [hux.symm, hvx.symm]
      by_cases hyuv : y = u ∨ y = v
      · rw [if_neg hyx, if_neg hyx, if_pos hyuv, if_pos hyuv, if_pos (by rcases hyuv with rfl | rfl; exact (mem_sdiff.mp huOx).1; exact (mem_sdiff.mp hvOx).1)]; omega
      · rw [if_neg hyx, if_neg hyx, if_neg hyuv, if_neg hyuv, Nat.sub_zero, hnbr_eq]; push Not at hyuv; simp [hyuv.1, hyuv.2]
    have hu_ge2 : 2 ≤ (nbr G u).card := by
      have hsub : ({x, v} : Finset V) ⊆ nbr G u := fun y hy => by
        simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl
        · exact (mem_nbr G).mpr ((mem_nbr G).mp (mem_sdiff.mp huOx).1).symm
        · exact (mem_nbr G).mpr huv_adj
      calc 2 = ({x, v} : Finset V).card := (card_pair hvx.symm).symm
        _ ≤ (nbr G u).card := card_le_card hsub
    have hu_oddH : (nbr H u).card % 2 = 1 := by
      rw [hdegH u, if_neg hux, if_pos (Or.inl rfl)]; have := hOx_odd u huOx; omega
    have hu_notEH : u ∉ evenActive H := fun h => by have := (mem_evenActive_iff_bs.mp h).2; omega
    have hv_notEH : v ∉ evenActive H := fun h => by
      have h1 := (mem_evenActive_iff_bs.mp h).1; have h2 := (mem_evenActive_iff_bs.mp h).2
      rw [hdegH v, if_neg hvx, if_pos (Or.inr rfl)] at h1 h2; have := hOx_odd v hvOx; omega
    have hZ_oddH : ∀ z ∈ Z, (nbr H z).card % 2 = 1 := fun z hz => by
      rw [hdegH z, if_neg (fun h : z = x => hxZ (h ▸ hz)), if_neg (fun h => by rcases h with rfl | rfl; exact huZ hz; exact hvZ hz),
        if_pos hz]; have := hZeven z hz; omega
    have hZ_ev0 : ∀ z ∈ Z, evenNbr H z = ∅ := fun z hz => by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      obtain ⟨hzt, htE⟩ := mem_evenNbr_iff_bs.mp ht
      have htx : t ≠ x := by simpa using mem_compl.mp hzt.1.2.2
      have htu : t ≠ u := fun h => hu_notEH (h ▸ htE)
      have htv : t ≠ v := fun h => hv_notEH (h ▸ htE)
      have htZ : t ∉ Z := fun h => by have := (mem_evenActive_iff_bs.mp htE).2; have := hZ_oddH t h; omega
      have hdt : (nbr H t).card = (nbr G t).card := by rw [hdegH t, if_neg htx, if_neg (by simp [htu, htv]), if_neg htZ]
      have ht_evG : t ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨hzt.1.1, mem_evenActive_iff_bs.mpr (hdt ▸ mem_evenActive_iff_bs.mp htE)⟩
      rcases mem_insert.mp (evenNbr_subset_of_cliqueComp_5_8 hK7 hz ht_evG) with rfl | h; exact htx rfl; exact htZ h
    have hSH_le2 : SETCompCount H ≤ 2 := by
      have hhit : ∀ C : Finset V, IsSETComp5_8 H C → ∃ y ∈ ({u, v} : Finset V), y ∈ C := fun C hC => by
        by_contra hno; push Not at hno
        have hu_out : u ∉ C := hno u (mem_insert_self u {v})
        have hv_out : v ∉ C := hno v (mem_insert_of_mem (mem_singleton_self v))
        have hx_out : x ∉ C := fun hxC => by have := (mem_filter.mp (hC.2.2.1 x hxC)).2; rw [hdegH x, if_pos rfl] at this; omega
        have hZ_out : ∀ z ∈ Z, z ∉ C := fun z hz => not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hZ_ev0 z hz, card_empty]; omega)
        have hC_closedG : ∀ p ∈ C, ∀ q, G.Adj p q → q ∈ C := fun p hpC q hpq => by
          have hpx : p ≠ x := fun h => hx_out (h ▸ hpC)
          have hqx : q ≠ x := fun h => by
            subst h; have hp_in : p ∈ insert u (insert v Z) := hnbr_eq ▸ (mem_nbr G).mpr hpq.symm
            simp only [mem_insert] at hp_in; rcases hp_in with rfl | rfl | hpZ
            · exact hu_out hpC
            · exact hv_out hpC
            · exact hZ_out p hpZ hpC
          have hne_uv : s(p, q) ≠ s(u, v) := fun hEq => by
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hu_out hpC; exact hv_out hpC
          exact hC.2.1 p hpC q ⟨⟨hpq, mem_compl.mpr (by simpa using hpx), mem_compl.mpr (by simpa using hqx)⟩, hne_uv⟩
        obtain ⟨p0, hp0C⟩ := hC.1
        have hp0_actG : p0 ∈ active G := by
          obtain ⟨q, hq⟩ := (mem_active_iff H).mp (hC.2.2.1 p0 hp0C); exact (mem_active_iff G).mpr ⟨q, hq.1.1⟩
        have hact_eq : active G = C := by
          ext q; constructor
          · intro hq; obtain ⟨Wlk⟩ := hconn p0 hp0_actG q hq; exact walk_stays_in_closed_5_8 hC_closedG Wlk hp0C
          · intro hqC; obtain ⟨r, hr⟩ := (mem_active_iff H).mp (hC.2.2.1 q hqC); exact (mem_active_iff G).mpr ⟨r, hr.1.1⟩
        have hEqG : restrictGraph H C = G := by
          ext p q; constructor
          · exact fun h => h.1.1.1
          · intro hG
            have hpC : p ∈ C := hact_eq ▸ (mem_active_iff G).mpr ⟨q, hG⟩
            have hqC : q ∈ C := hact_eq ▸ (mem_active_iff G).mpr ⟨p, hG.symm⟩
            have hne_uv : s(p, q) ≠ s(u, v) := fun hEq => by
              rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hu_out hpC; exact hv_out hpC
            exact ⟨⟨⟨hG, mem_compl.mpr (by simpa using fun h : p = x => hx_out (h ▸ hpC)),
              mem_compl.mpr (by simpa using fun h : q = x => hx_out (h ▸ hqC))⟩, hne_uv⟩, hpC, hqC⟩
        exact hnoSET (hEqG ▸ hC.2.2.2)
      exact (SETCompCount_le_card_hitting hhit).trans (Finset.card_le_two)
    have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
      refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) id Function.injective_id fun y hy _ => ?_
      have hyx : y ≠ x := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hy).1; rw [hdegH y, if_pos rfl] at this; omega
      have hyu : y ≠ u := fun h => hu_notEH (h ▸ hy)
      have hyv : y ≠ v := fun h => hv_notEH (h ▸ hy)
      have hyZ : y ∉ Z := fun h => by have := (mem_evenActive_iff_bs.mp hy).2; have := hZ_oddH y h; omega
      refine ⟨y, rfl, ?_⟩
      ext t; simp only [id, Finset.image_id, mem_nbr, H, H0, restrictGraph, deleteEdges, Set.mem_singleton_iff, mem_compl, mem_singleton]
      refine ⟨fun h => h.1.1, fun hG => ?_⟩
      have htx : t ≠ x := fun h => by
        subst h; have hy_in : y ∈ insert u (insert v Z) := hnbr_eq ▸ (mem_nbr G).mpr hG.symm
        simp only [mem_insert] at hy_in; rcases hy_in with rfl | rfl | hyZ'; exact hyu rfl; exact hyv rfl; exact hyZ hyZ'
      refine ⟨⟨hG, hyx, htx⟩, fun hEq => ?_⟩
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hyu h1; exact hyv h1
    have hscore_lt : scoreLambda5_8 H + 9 ≤ scoreLambda5_8 G := by
      have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
      rw [hSG0, Nat.cast_zero, add_zero] at h2
      let d_fn : V → ℤ := fun y => if y = x then 5 else if y ∈ Z then 1 else 0
      have hd_sum : ∑ y : V, d_fn y = 11 := by
        have hsp : ∑ y : V, d_fn y = (∑ y : V, if y = x then (5 : ℤ) else 0) + (∑ y : V, if y ∈ Z then (1 : ℤ) else 0) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hyx : y = x; subst hyx; simp [d_fn, hxZ]; simp [d_fn, hyx]
        rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hx6]; norm_num
      have hle : (∑ y : V, vWeight5_8 (nbr H y).card) + ∑ y : V, d_fn y ≤ ∑ y : V, vWeight5_8 (nbr G y).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [hdegH y]
        by_cases hyx : y = x
        · subst hyx; simp only [d_fn, ite_true, vWeight5_8_zero, zero_add]
          have := mem_evenActive_iff_bs.mp hxE; rw [vWeight5_8_even_pos this.1 this.2]
        · by_cases hyuv : y = u ∨ y = v
          · have hyZ : y ∉ Z := by rcases hyuv with rfl | rfl; exact huZ; exact hvZ
            simp only [d_fn, hyx, hyuv, hyZ, ite_false, ite_true, add_zero]
            rcases hyuv with rfl | rfl; exact vWeight5_8_odd_sub_two_le (hOx_odd y huOx); exact vWeight5_8_odd_sub_two_le (hOx_odd y hvOx)
          · by_cases hyZ : y ∈ Z
            · simp only [d_fn, hyx, hyuv, hyZ, ite_false, ite_true]
              exact le_of_eq (vWeight5_8_even_sub_one (hZeven y hyZ).1 (hZeven y hyZ).2)
            · simp only [d_fn, hyx, hyuv, hyZ, ite_false, add_zero, le_refl]
      omega
    exact ⟨V, inferInstance, H, 1, Or.inl (by omega), by omega,
      restore_hx2_edge (by change (evenNbr G x).card ≤ 8; omega) huv hux hvx hxZ huZ hvZ hnbr_eq huv_adj ⟨hu_oddH, hZ_oddH⟩⟩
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
      by_cases hyx : y = x; subst hyx; simp [hux.symm, hvx.symm, H0, nbr_delete_vertex_self]
      by_cases hyu : y = u
      · subst hyu; simp only [ite_true, hyx, ite_false, true_or]
        rw [card_insert_of_notMem (fun h => huv_adj ((mem_nbr H0).mp h).1), card_nbr_delete_vertex_5_8 x y,
          if_neg hyx, if_pos (mem_sdiff.mp huOx).1]; have := hOx_odd y huOx; omega
      · by_cases hyv : y = v
        · subst hyv; simp only [hyu, ite_false, ite_true, hyx, or_true]
          rw [card_insert_of_notMem (fun h => huv_adj ((mem_nbr H0).mp h).1.symm), card_nbr_delete_vertex_5_8 x y,
            if_neg hyx, if_pos (mem_sdiff.mp hvOx).1]; have := hOx_odd y hvOx; omega
        · simp only [hyu, hyv, ite_false, hyx, or_self]
          rw [card_nbr_delete_vertex_5_8 x y, if_neg hyx, hnbr_eq]; simp [hyu, hyv]
    have hu_oddH : (nbr H u).card % 2 = 1 := by rw [hdegH u, if_neg hux, if_pos (Or.inl rfl)]; exact hOx_odd u huOx
    have hv_oddH : (nbr H v).card % 2 = 1 := by rw [hdegH v, if_neg hvx, if_pos (Or.inr rfl)]; exact hOx_odd v hvOx
    have hu_notEH : u ∉ evenActive H := fun h => by have := (mem_evenActive_iff_bs.mp h).2; omega
    have hv_notEH : v ∉ evenActive H := fun h => by have := (mem_evenActive_iff_bs.mp h).2; omega
    have hZ_oddH : ∀ z ∈ Z, (nbr H z).card % 2 = 1 := fun z hz => by
      rw [hdegH z, if_neg (fun h : z = x => hxZ (h ▸ hz)), if_neg (fun h => by rcases h with rfl | rfl; exact huZ hz; exact hvZ hz),
        if_pos hz]; have := hZeven z hz; omega
    have hZ_ev0 : ∀ z ∈ Z, evenNbr H z = ∅ := fun z hz => by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      obtain ⟨hzt, htE⟩ := mem_evenNbr_iff_bs.mp ht
      have htu : t ≠ u := fun h => hu_notEH (h ▸ htE)
      have htv : t ≠ v := fun h => hv_notEH (h ▸ htE)
      have hGzt : G.Adj z t := by
        rcases hzt with h0 | ⟨_, hEq⟩; exact h0.1
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact (htv rfl).elim; exact (htu rfl).elim
      have htx : t ≠ x := by
        rcases hzt with h0 | ⟨_, hEq⟩; exact by simpa using mem_compl.mp h0.2.2
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hvx; exact hux
      have htZ : t ∉ Z := fun h => by have := (mem_evenActive_iff_bs.mp htE).2; have := hZ_oddH t h; omega
      have hdt : (nbr H t).card = (nbr G t).card := by rw [hdegH t, if_neg htx, if_neg (by simp [htu, htv]), if_neg htZ]
      have ht_evG : t ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨hGzt, mem_evenActive_iff_bs.mpr (hdt ▸ mem_evenActive_iff_bs.mp htE)⟩
      rcases mem_insert.mp (evenNbr_subset_of_cliqueComp_5_8 hK7 hz ht_evG) with rfl | h; exact htx rfl; exact htZ h
    have hH_uv : H.Adj u v := Or.inr ⟨huv, rfl⟩
    have hSH_le1 : SETCompCount H ≤ 1 := by
      have hhit : ∀ C : Finset V, IsSETComp5_8 H C → ∃ y ∈ ({u} : Finset V), y ∈ C := fun C hC => by
        by_contra hno; push Not at hno
        have hu_out : u ∉ C := hno u (mem_singleton_self u)
        have hv_out : v ∉ C := not_mem_isSETComp5_8_of_adj_not_mem hC hH_uv.symm hu_out
        have hx_out : x ∉ C := fun hxC => by have := (mem_filter.mp (hC.2.2.1 x hxC)).2; rw [hdegH x, if_pos rfl] at this; omega
        have hZ_out : ∀ z ∈ Z, z ∉ C := fun z hz => not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by rw [hZ_ev0 z hz, card_empty]; omega)
        have hC_closedG : ∀ p ∈ C, ∀ q, G.Adj p q → q ∈ C := fun p hpC q hpq => by
          have hpx : p ≠ x := fun h => hx_out (h ▸ hpC)
          have hqx : q ≠ x := fun h => by
            subst h; have hp_in : p ∈ insert u (insert v Z) := hnbr_eq ▸ (mem_nbr G).mpr hpq.symm
            simp only [mem_insert] at hp_in; rcases hp_in with rfl | rfl | hpZ
            · exact hu_out hpC
            · exact hv_out hpC
            · exact hZ_out p hpZ hpC
          exact hC.2.1 p hpC q (Or.inl ⟨hpq, mem_compl.mpr (by simpa using hpx), mem_compl.mpr (by simpa using hqx)⟩)
        obtain ⟨p0, hp0C⟩ := hC.1
        have hp0_actG : p0 ∈ active G := by
          obtain ⟨q, hq⟩ := (mem_active_iff H).mp (hC.2.2.1 p0 hp0C)
          rcases hq with h0 | ⟨_, hEq⟩; exact (mem_active_iff G).mpr ⟨q, h0.1⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact (hu_out hp0C).elim; exact (hv_out hp0C).elim
        have hact_eq : active G = C := by
          ext q; constructor
          · intro hq; obtain ⟨Wlk⟩ := hconn p0 hp0_actG q hq; exact walk_stays_in_closed_5_8 hC_closedG Wlk hp0C
          · intro hqC; obtain ⟨r, hr⟩ := (mem_active_iff H).mp (hC.2.2.1 q hqC)
            rcases hr with h0 | ⟨_, hEq⟩; exact (mem_active_iff G).mpr ⟨r, h0.1⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact (hu_out hqC).elim; exact (hv_out hqC).elim
        have hEqG : restrictGraph H C = G := by
          ext p q; constructor
          · rintro ⟨h0 | ⟨_, hEq⟩, hpC, _⟩; exact h0.1
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact (hu_out hpC).elim; exact (hv_out hpC).elim
          · intro hG
            have hpC : p ∈ C := hact_eq ▸ (mem_active_iff G).mpr ⟨q, hG⟩
            have hqC : q ∈ C := hact_eq ▸ (mem_active_iff G).mpr ⟨p, hG.symm⟩
            exact ⟨Or.inl ⟨hG, mem_compl.mpr (by simpa using fun h : p = x => hx_out (h ▸ hpC)),
              mem_compl.mpr (by simpa using fun h : q = x => hx_out (h ▸ hqC))⟩, hpC, hqC⟩
        exact hnoSET (hEqG ▸ hC.2.2.2)
      exact (SETCompCount_le_card_hitting hhit).trans (by simp)
    have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
      refine maxSepPackingWeight_le_of_untouched (G := G) (H := H) id Function.injective_id fun y hy _ => ?_
      have hyx : y ≠ x := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hy).1; rw [hdegH y, if_pos rfl] at this; omega
      have hyu : y ≠ u := fun h => hu_notEH (h ▸ hy)
      have hyv : y ≠ v := fun h => hv_notEH (h ▸ hy)
      have hyZ : y ∉ Z := fun h => by have := (mem_evenActive_iff_bs.mp hy).2; have := hZ_oddH y h; omega
      refine ⟨y, rfl, ?_⟩
      ext t; simp only [id, Finset.image_id, mem_nbr, H, H0, restrictGraph, addEdges, Set.mem_singleton_iff, mem_compl, mem_singleton]
      constructor
      · rintro (h0 | ⟨_, hEq⟩); exact h0.1
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hyu h1).elim; exact (hyv h1).elim
      · intro hG
        have htx : t ≠ x := fun h => by
          subst h; have hy_in : y ∈ insert u (insert v Z) := hnbr_eq ▸ (mem_nbr G).mpr hG.symm
          simp only [mem_insert] at hy_in; rcases hy_in with rfl | rfl | hyZ'; exact hyu rfl; exact hyv rfl; exact hyZ hyZ'
        exact Or.inl ⟨hG, hyx, htx⟩
    have hscore_lt : scoreLambda5_8 H + 10 ≤ scoreLambda5_8 G := by
      have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
      rw [hSG0, Nat.cast_zero, add_zero] at h2
      let d_fn : V → ℤ := fun y => if y = x then 5 else if y ∈ Z then 1 else 0
      have hd_sum : ∑ y : V, d_fn y = 11 := by
        have hsp : ∑ y : V, d_fn y = (∑ y : V, if y = x then (5 : ℤ) else 0) + (∑ y : V, if y ∈ Z then (1 : ℤ) else 0) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hyx : y = x; subst hyx; simp [d_fn, hxZ]; simp [d_fn, hyx]
        rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hx6]; norm_num
      have hle : (∑ y : V, vWeight5_8 (nbr H y).card) + ∑ y : V, d_fn y ≤ ∑ y : V, vWeight5_8 (nbr G y).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [hdegH y]
        by_cases hyx : y = x
        · subst hyx; simp only [d_fn, ite_true, vWeight5_8_zero, zero_add]
          have := mem_evenActive_iff_bs.mp hxE; rw [vWeight5_8_even_pos this.1 this.2]
        · by_cases hyuv : y = u ∨ y = v
          · have hyZ : y ∉ Z := by rcases hyuv with rfl | rfl; exact huZ; exact hvZ
            simp only [d_fn, hyx, hyuv, hyZ, ite_false, ite_true, add_zero, le_refl]
          · by_cases hyZ : y ∈ Z
            · simp only [d_fn, hyx, hyuv, hyZ, ite_false, ite_true]
              exact le_of_eq (vWeight5_8_even_sub_one (hZeven y hyZ).1 (hZeven y hyZ).2)
            · simp only [d_fn, hyx, hyuv, hyZ, ite_false, add_zero, le_refl]
      omega
    exact ⟨V, inferInstance, H, 1, Or.inl (by omega), by omega,
      restore_hx2_nonedge (by change (evenNbr G x).card ≤ 8; omega) huv hux hvx hxZ huZ hvZ hnbr_eq huv_adj ⟨hu_oddH, hv_oddH, hZ_oddH⟩⟩

/-- **Universal Separation Exclusion Helper (`not_mem_packed_of_sep67`):**
    Under `hmax6`, `hno4`, `hK7`, `hK6`, and universal separation `hno_shared_67`,
    the unpaired odd neighbor `w` of a `K_6` component `insert x Z` CANNOT belong to any
    positive-weight packed clique `S` of `H`, so `maxSepPackingWeight H ≤ maxSepPackingWeight G`! -/
private lemma maxSepPackingWeight_le_of_k6_edit {G H : SimpleGraph V}
    (hmax6 : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 6)
    (hno4 : ∀ v ∈ evenActive G, (evenNbr G v).card ≠ 4)
    (hK7 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → IsEvenCliqueComp G (insert v (evenNbr G v)) 7)
    (hK6 : ∀ v ∈ evenActive G, (evenNbr G v).card = 5 → IsEvenCliqueComp G (insert v (evenNbr G v)) 6)
    (hno_shared_67 : ∀ a ∈ evenActive G, ∀ b ∈ evenActive G,
      ((evenNbr G a).card = 5 ∨ (evenNbr G a).card = 6) →
      ((evenNbr G b).card = 5 ∨ (evenNbr G b).card = 6) →
      Disjoint (insert a (evenNbr G a)) (insert b (evenNbr G b)) →
      ∀ u : V, (nbr G u).card % 2 = 1 → ¬ (G.Adj a u ∧ G.Adj b u))
    {x w : V} (hxE : x ∈ evenActive G) (hx5 : (evenNbr G x).card = 5)
    (hK6x : IsEvenCliqueComp G (insert x (evenNbr G x)) 6)
    (hGxw : G.Adj x w) (hw_odd : (nbr G w).card % 2 = 1)
    (huntouched : ∀ y : V, y ∈ evenActive H → y ≠ w → y ∉ insert x (evenNbr G x) ∧ nbr H y = nbr G y) :
    maxSepPackingWeight H ≤ maxSepPackingWeight G := by
  refine maxSepPackingWeight_le_of_untouched_clique (G := G) (H := H) id Function.injective_id fun S hpos u hu => ?_
  have hw_not_S : w ∉ S := by
    intro hwS
    obtain ⟨hS67, hS_mem⟩ := mem_of_sepCliqueWeight_pos hpos
    have hS_ge6 : 6 ≤ S.card := by rcases hS67 with h | h <;> have := h.1 <;> omega
    have hS_cliq : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → H.Adj a b := fun a ha b hb hab => by
      rcases hS67 with h | h; exact h.2.2 a ha b hb hab; exact h.2.2 a ha b hb hab
    obtain ⟨y, hy_er⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hwS]; omega : 0 < (S.erase w).card)
    have hyw : y ≠ w := (mem_erase.mp hy_er).1
    have hyS : y ∈ S := mem_of_mem_erase hy_er
    obtain ⟨hy_notKx, hynbr⟩ := huntouched y (hS_mem y hyS).1 hyw
    have hyEG : y ∈ evenActive G := by rw [mem_evenActive_iff_bs, ← hynbr]; exact mem_evenActive_iff_bs.mp (hS_mem y hyS).1
    have hGyw : G.Adj y w := (mem_nbr G).mp (hynbr ▸ (mem_nbr H).mpr (hS_cliq y hyS w hwS hyw))
    have hsub_ev : (S.erase w).erase y ⊆ evenNbr G y := fun t ht => by
      have hty : t ≠ y := (mem_erase.mp ht).1
      have htw : t ≠ w := (mem_erase.mp (mem_of_mem_erase ht)).1
      have htS : t ∈ S := mem_of_mem_erase (mem_of_mem_erase ht)
      have htnbr := (huntouched t (hS_mem t htS).1 htw).2
      have htEG : t ∈ evenActive G := by rw [mem_evenActive_iff_bs, ← htnbr]; exact mem_evenActive_iff_bs.mp (hS_mem t htS).1
      have hGyt : G.Adj y t := (mem_nbr G).mp (hynbr ▸ (mem_nbr H).mpr (hS_cliq y hyS t htS hty.symm))
      exact mem_evenNbr_iff_bs.mpr ⟨hGyt, htEG⟩
    have h4le : 4 ≤ (evenNbr G y).card := by
      have hc := card_le_card hsub_ev
      rw [card_erase_of_mem hy_er, card_erase_of_mem hwS] at hc; omega
    have hy56 : (evenNbr G y).card = 5 ∨ (evenNbr G y).card = 6 := by
      have := hmax6 y hyEG; have := hno4 y hyEG; omega
    have hKy : IsEvenCliqueComp G (insert y (evenNbr G y)) ((evenNbr G y).card + 1) := by
      rcases hy56 with h | h; rw [h]; exact hK6 y hyEG h; rw [h]; exact hK7 y hyEG h
    have hdisj : Disjoint (insert x (evenNbr G x)) (insert y (evenNbr G y)) := by
      refine Finset.disjoint_left.mpr fun q hqx hqy => hy_notKx ?_
      have h1 := (hK6x.2 q hqx).2.1
      have h2 := (hKy.2 q hqy).2.1
      have hEq : insert y (evenNbr G y) = insert x (evenNbr G x) := h2.symm.trans h1
      exact hEq ▸ mem_insert_self y _
    exact hno_shared_67 x hxE y hyEG (Or.inl hx5) hy56 hdisj w hw_odd ⟨hGxw, hGyw⟩
  have huw : u ≠ w := fun h => hw_not_S (h ▸ hu)
  exact ⟨u, rfl, by simpa using (huntouched u ((mem_of_sepCliqueWeight_pos hpos).2 u hu).1 huw).2⟩

/-- **Clique Reduction 3 (`red_sep_k6_hx1`):**
    `K_6` vertex `x` with `h_x = 1` (`deg_G(x) = 6`), AFTER universal separation:
    cost `1`, drop `>= 5 + 5 - 1 - 1 = 8`, zero packing loss via `maxSepPackingWeight_le_of_k6_edit`! -/
private lemma red_sep_k6_hx1 {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G)
    (hmax6 : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 6)
    (hno4 : ∀ v ∈ evenActive G, (evenNbr G v).card ≠ 4)
    (hK7 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → IsEvenCliqueComp G (insert v (evenNbr G v)) 7)
    (hK6 : ∀ v ∈ evenActive G, (evenNbr G v).card = 5 → IsEvenCliqueComp G (insert v (evenNbr G v)) 6)
    (hno_shared_67 : ∀ a ∈ evenActive G, ∀ b ∈ evenActive G,
      ((evenNbr G a).card = 5 ∨ (evenNbr G a).card = 6) →
      ((evenNbr G b).card = 5 ∨ (evenNbr G b).card = 6) →
      Disjoint (insert a (evenNbr G a)) (insert b (evenNbr G b)) →
      ∀ u : V, (nbr G u).card % 2 = 1 → ¬ (G.Adj a u ∧ G.Adj b u))
    {x : V} (hxE : x ∈ evenActive G) (hx5 : (evenNbr G x).card = 5)
    (hK6x : IsEvenCliqueComp G (insert x (evenNbr G x)) 6)
    (hd6 : (nbr G x).card = 6) :
    ReductionLambda5_8 G := by
  let Z := evenNbr G x
  let Ox := nbr G x \ Z
  have hZsub : Z ⊆ nbr G x := filter_subset _ _
  have hOx1 : Ox.card = 1 := by rw [Finset.card_sdiff_of_subset hZsub, hd6, hx5]
  obtain ⟨w, hOx_eq⟩ := Finset.card_eq_one.mp hOx1
  have hwOx : w ∈ Ox := hOx_eq ▸ mem_singleton_self w
  have hw_nbr : w ∈ nbr G x := (mem_sdiff.mp hwOx).1
  have hwZ : w ∉ Z := (mem_sdiff.mp hwOx).2
  have hwx : w ≠ x := ((mem_nbr G).mp hw_nbr).ne.symm
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hnbr_eq : nbr G x = insert w Z := by
    have h1 := (Finset.union_sdiff_of_subset hZsub).symm
    change nbr G x = Z ∪ Ox at h1
    rw [h1, hOx_eq, Finset.union_comm, Finset.singleton_union]
  have hw_odd : (nbr G w).card % 2 = 1 := by
    have hpos : 0 < (nbr G w).card := card_pos.mpr ⟨x, (mem_nbr G).mpr ((mem_nbr G).mp hw_nbr).symm⟩
    by_contra hne; exact hwZ (mem_evenNbr_iff_bs.mpr ⟨(mem_nbr G).mp hw_nbr, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2
  let H := restrictGraph G {x}ᶜ
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then 0 else if v = w ∨ v ∈ Z then (nbr G v).card - 1 else (nbr G v).card := fun v => by
    rw [card_nbr_delete_vertex_5_8 x v, hnbr_eq]; simp [mem_insert]
  have hZ_odd : ∀ z ∈ Z, (nbr H z).card % 2 = 1 := fun z hz => by
    rw [hdegH z, if_neg (fun h : z = x => hxZ (h ▸ hz)), if_pos (Or.inr hz)]; have := hZeven z hz; omega
  have hZ_ev_sub : ∀ z ∈ Z, evenNbr H z ⊆ {w} := fun z hz t ht => by
    obtain ⟨hzt, htE⟩ := mem_evenNbr_iff_bs.mp ht
    rw [mem_singleton]; by_contra htw
    have htx : t ≠ x := by simpa using mem_compl.mp hzt.2.2
    have htZ : t ∉ Z := fun h => by have := (mem_evenActive_iff_bs.mp htE).2; have := hZ_odd t h; omega
    have hdt : (nbr H t).card = (nbr G t).card := by rw [hdegH t, if_neg htx, if_neg (by simp [htw, htZ])]
    have ht_evG : t ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨hzt.1, mem_evenActive_iff_bs.mpr (hdt ▸ mem_evenActive_iff_bs.mp htE)⟩
    rcases mem_insert.mp (evenNbr_subset_of_cliqueComp_5_8 hK6x hz ht_evG) with rfl | h; exact htx rfl; exact htZ h
  have hSH_le1 : SETCompCount H ≤ 1 := by
    have hhit : ∀ C : Finset V, IsSETComp5_8 H C → ∃ u ∈ ({w} : Finset V), u ∈ C := fun C hC => by
      by_contra hno; push Not at hno
      have hw_out : w ∉ C := hno w (mem_singleton_self w)
      have hx_out : x ∉ C := fun hxC => by have := (mem_filter.mp (hC.2.2.1 x hxC)).2; rw [hdegH x, if_pos rfl] at this; omega
      have hZ_out : ∀ z ∈ Z, z ∉ C := fun z hz =>
        not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by have := card_le_card (hZ_ev_sub z hz); rw [card_singleton] at this; omega)
      have hC_closedG : ∀ u ∈ C, ∀ t, G.Adj u t → t ∈ C := fun u huC t hut => by
        have hux : u ≠ x := fun h => hx_out (h ▸ huC)
        have htx : t ≠ x := fun h => by
          subst h; have hu_in : u ∈ insert w Z := hnbr_eq ▸ (mem_nbr G).mpr hut.symm
          rcases mem_insert.mp hu_in with rfl | huZ; exact hw_out huC; exact hZ_out u huZ huC
        exact hC.2.1 u huC t ⟨hut, mem_compl.mpr (by simpa using hux), mem_compl.mpr (by simpa using htx)⟩
      obtain ⟨v0, hv0C⟩ := hC.1
      have hv0_actG : v0 ∈ active G := by
        obtain ⟨t, ht⟩ := (mem_active_iff H).mp (hC.2.2.1 v0 hv0C); exact (mem_active_iff G).mpr ⟨t, ht.1⟩
      have hact_eq : active G = C := by
        ext t; constructor
        · intro ht; obtain ⟨Wlk⟩ := hconn v0 hv0_actG t ht; exact walk_stays_in_closed_5_8 hC_closedG Wlk hv0C
        · intro htC; obtain ⟨q, hq⟩ := (mem_active_iff H).mp (hC.2.2.1 t htC); exact (mem_active_iff G).mpr ⟨q, hq.1⟩
      have hEqG : restrictGraph H C = G := by
        ext a b; constructor
        · exact fun h => h.1.1
        · intro hG
          have haC : a ∈ C := hact_eq ▸ (mem_active_iff G).mpr ⟨b, hG⟩
          have hbC : b ∈ C := hact_eq ▸ (mem_active_iff G).mpr ⟨a, hG.symm⟩
          exact ⟨⟨hG, mem_compl.mpr (by simpa using fun h : a = x => hx_out (h ▸ haC)),
            mem_compl.mpr (by simpa using fun h : b = x => hx_out (h ▸ hbC))⟩, haC, hbC⟩
      exact hnoSET (hEqG ▸ hC.2.2.2)
    exact (SETCompCount_le_card_hitting hhit).trans (by simp)
  have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
    refine maxSepPackingWeight_le_of_k6_edit hmax6 hno4 hK7 hK6 hno_shared_67 hxE hx5 hK6x
      ((mem_nbr G).mp hw_nbr) hw_odd fun y hy hyw => ?_
    have hyx : y ≠ x := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hy).1; rw [hdegH y, if_pos rfl] at this; omega
    have hyZ : y ∉ Z := fun h => by have := (mem_evenActive_iff_bs.mp hy).2; have := hZ_odd y h; omega
    refine ⟨by simp only [mem_insert, not_or]; exact ⟨hyx, hyZ⟩, ?_⟩
    ext t; simp only [mem_nbr, H, restrictGraph, mem_compl, mem_singleton]
    refine ⟨fun h => h.1, fun hG => ⟨hG, hyx, fun htx => ?_⟩⟩
    subst htx; have hy_in : y ∈ insert w Z := hnbr_eq ▸ (mem_nbr G).mpr hG.symm
    rcases mem_insert.mp hy_in with rfl | hyZ'; exact hyw rfl; exact hyZ hyZ'
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  have hscore_lt : scoreLambda5_8 H + 8 ≤ scoreLambda5_8 G := by
    have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
    rw [hSG0, Nat.cast_zero, add_zero] at h2
    let d_fn : V → ℤ := fun v => if v = x then 5 else if v ∈ Z then 1 else if v = w then -1 else 0
    have hd_sum : ∑ v : V, d_fn v = 9 := by
      have hsp : ∑ v : V, d_fn v =
          (∑ v : V, if v = x then (5 : ℤ) else 0) +
          (∑ v : V, if v ∈ Z then (1 : ℤ) else 0) +
          (∑ v : V, if v = w then (-1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvx : v = x; subst hvx; simp [d_fn, hxZ, hwx.symm]
        by_cases hvZ : v ∈ Z
        · have hvw : v ≠ w := fun h => hwZ (h ▸ hvZ); simp [d_fn, hvx, hvZ, hvw]
        · by_cases hvw : v = w; subst hvw; simp [d_fn, hvx, hvZ]; simp [d_fn, hvx, hvZ, hvw]
      rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hx5,
        Finset.sum_ite_eq' Finset.univ w, if_pos (mem_univ w)]; norm_num
    have hle : (∑ v : V, vWeight5_8 (nbr H v).card) + ∑ v : V, d_fn v ≤ ∑ v : V, vWeight5_8 (nbr G v).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [hdegH v]
      by_cases hvx : v = x
      · subst hvx; simp only [d_fn, ite_true, vWeight5_8_zero, zero_add]
        have := mem_evenActive_iff_bs.mp hxE; rw [vWeight5_8_even_pos this.1 this.2]
      · by_cases hvZ : v ∈ Z
        · simp only [d_fn, hvx, hvZ, ite_false, ite_true, or_true]
          exact le_of_eq (vWeight5_8_even_sub_one (hZeven v hvZ).1 (hZeven v hvZ).2)
        · by_cases hvw : v = w
          · subst hvw; simp only [d_fn, hvx, hvZ, ite_false, ite_true, true_or]
            have := vWeight5_8_odd_sub_one_le hw_odd; omega
          · simp only [d_fn, hvx, hvZ, hvw, ite_false, or_self, add_zero, le_refl]
    omega
  exact ⟨V, inferInstance, H, 1, Or.inl (by omega), hscore_lt,
    restore_k6_hx1 hx5 hxZ hwZ hwx hnbr_eq hZ_odd⟩

set_option maxHeartbeats 600000 in
/-- **Clique Reduction 4 (`red_sep_k6_hx3`):**
    `K_6` vertex `x` with `h_x = 3` (`deg_G(x) = 8`), AFTER universal separation:
    nonedge case (with automatic pair-switch if `SETCompCount H_ab = 2`, guaranteeing `SETCompCount <= 1`!)
    or triangle case (`SETCompCount <= 1`), cost `1`, drop `>= 8`! -/
private lemma red_sep_k6_hx3 {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G)
    (hmax6 : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 6)
    (hno4 : ∀ v ∈ evenActive G, (evenNbr G v).card ≠ 4)
    (hK7 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → IsEvenCliqueComp G (insert v (evenNbr G v)) 7)
    (hK6 : ∀ v ∈ evenActive G, (evenNbr G v).card = 5 → IsEvenCliqueComp G (insert v (evenNbr G v)) 6)
    (hno_shared_67 : ∀ a ∈ evenActive G, ∀ b ∈ evenActive G,
      ((evenNbr G a).card = 5 ∨ (evenNbr G a).card = 6) →
      ((evenNbr G b).card = 5 ∨ (evenNbr G b).card = 6) →
      Disjoint (insert a (evenNbr G a)) (insert b (evenNbr G b)) →
      ∀ u : V, (nbr G u).card % 2 = 1 → ¬ (G.Adj a u ∧ G.Adj b u))
    {x : V} (hxE : x ∈ evenActive G) (hx5 : (evenNbr G x).card = 5)
    (hK6x : IsEvenCliqueComp G (insert x (evenNbr G x)) 6)
    (hd8 : (nbr G x).card = 8) :
    ReductionLambda5_8 G := by
  let Z := evenNbr G x
  let Ox := nbr G x \ Z
  have hZsub : Z ⊆ nbr G x := filter_subset _ _
  have hxZ : x ∉ Z := fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl
  have hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0 :=
    fun z hz => mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2
  have hOx3 : Ox.card = 3 := by rw [Finset.card_sdiff_of_subset hZsub, hd8, hx5]
  obtain ⟨u0, v0, w0, huv0, huw0, hvw0, hOx_eq0⟩ := Finset.card_eq_three.mp hOx3
  have hOx_odd : ∀ y ∈ Ox, (nbr G y).card % 2 = 1 := fun y hy => by
    have hGxy := (mem_nbr G).mp (mem_sdiff.mp hy).1
    have hpos : 0 < (nbr G y).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGxy.symm⟩
    by_contra hne; exact (mem_sdiff.mp hy).2 (mem_evenNbr_iff_bs.mpr ⟨hGxy, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
  have hSG0 : SETCompCount G = 0 := SETCompCount_eq_zero_of_connected_not_isSET hconn hnoSET
  -- Reusable nonedge closer once `SETCompCount (addEdges (restrictGraph G {x}ᶜ) {s(a, b)}) <= 1`:
  have hnonedge_finish : ∀ (a b c : V), a ≠ b → a ≠ c → b ≠ c → Ox = {a, b, c} → ¬ G.Adj a b →
      SETCompCount (addEdges (restrictGraph G {x}ᶜ) {s(a, b)}) ≤ 1 → ReductionLambda5_8 G := by
    intro a b c hab hac hbc hOx_eq hno_ab hSH_le1
    have haOx : a ∈ Ox := hOx_eq ▸ mem_insert_self a {b, c}
    have hbOx : b ∈ Ox := hOx_eq ▸ mem_insert_of_mem (mem_insert_self b {c})
    have hcOx : c ∈ Ox := hOx_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))
    have hax : a ≠ x := ((mem_nbr G).mp (mem_sdiff.mp haOx).1).ne.symm
    have hbx : b ≠ x := ((mem_nbr G).mp (mem_sdiff.mp hbOx).1).ne.symm
    have hcx : c ≠ x := ((mem_nbr G).mp (mem_sdiff.mp hcOx).1).ne.symm
    have haZ : a ∉ Z := (mem_sdiff.mp haOx).2
    have hbZ : b ∉ Z := (mem_sdiff.mp hbOx).2
    have hcZ : c ∉ Z := (mem_sdiff.mp hcOx).2
    have hnbr_eq : nbr G x = insert a (insert b (insert c Z)) := by
      have h1 := (Finset.union_sdiff_of_subset hZsub).symm
      change nbr G x = Z ∪ Ox at h1
      rw [h1, hOx_eq, Finset.union_comm]; ext y; simp only [mem_union, mem_insert, mem_singleton]; tauto
    let H0 := restrictGraph G {x}ᶜ
    let H := addEdges H0 {s(a, b)}
    have hdegH : ∀ y : V, (nbr H y).card =
        if y = x then 0
        else if y = a ∨ y = b then (nbr G y).card
        else if y = c ∨ y ∈ Z then (nbr G y).card - 1
        else (nbr G y).card := fun y => by
      have hEq : nbr H y = if y = a then insert b (nbr H0 a) else if y = b then insert a (nbr H0 b) else nbr H0 y := by
        ext t
        by_cases hya : y = a
        · subst hya; simp only [ite_true, mem_insert, H, addEdges, mem_nbr, Set.mem_singleton_iff]; constructor
          · rintro (h0 | ⟨_, hEq⟩); exact Or.inr h0
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact Or.inl rfl; exact (hab h1).elim
          · rintro (rfl | h0); exact Or.inr ⟨hab, rfl⟩; exact Or.inl h0
        · by_cases hyb : y = b
          · subst hyb; simp only [hya, ite_false, ite_true, mem_insert, H, addEdges, mem_nbr, Set.mem_singleton_iff]; constructor
            · rintro (h0 | ⟨_, hEq⟩); exact Or.inr h0
              rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, rfl⟩; exact (hab h1.symm).elim; exact Or.inl rfl
            · rintro (rfl | h0); exact Or.inr ⟨hab.symm, Sym2.eq_swap⟩; exact Or.inl h0
          · simp only [hya, hyb, ite_false, H, addEdges, mem_nbr, Set.mem_singleton_iff, or_iff_left_iff_imp]
            rintro ⟨_, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hya h1).elim; exact (hyb h1).elim
      rw [hEq]
      by_cases hyx : y = x; subst hyx; simp [hax.symm, hbx.symm, H0, nbr_delete_vertex_self]
      by_cases hya : y = a
      · subst hya; simp only [ite_true, hyx, ite_false, true_or]
        rw [card_insert_of_notMem (fun h => hno_ab ((mem_nbr H0).mp h).1), card_nbr_delete_vertex_5_8 x y,
          if_neg hyx, if_pos (mem_sdiff.mp haOx).1]; have := hOx_odd y haOx; omega
      · by_cases hyb : y = b
        · subst hyb; simp only [hya, ite_false, ite_true, hyx, or_true]
          rw [card_insert_of_notMem (fun h => hno_ab ((mem_nbr H0).mp h).1.symm), card_nbr_delete_vertex_5_8 x y,
            if_neg hyx, if_pos (mem_sdiff.mp hbOx).1]; have := hOx_odd y hbOx; omega
        · simp only [hya, hyb, ite_false, hyx, or_self]
          rw [card_nbr_delete_vertex_5_8 x y, if_neg hyx, hnbr_eq]; simp [hya, hyb]
    have ha_oddH : (nbr H a).card % 2 = 1 := by rw [hdegH a, if_neg hax, if_pos (Or.inl rfl)]; exact hOx_odd a haOx
    have hb_oddH : (nbr H b).card % 2 = 1 := by rw [hdegH b, if_neg hbx, if_pos (Or.inr rfl)]; exact hOx_odd b hbOx
    have hZ_oddH : ∀ z ∈ Z, (nbr H z).card % 2 = 1 := fun z hz => by
      rw [hdegH z, if_neg (fun h : z = x => hxZ (h ▸ hz)), if_neg (fun h => by rcases h with rfl | rfl; exact haZ hz; exact hbZ hz),
        if_pos (Or.inr hz)]; have := hZeven z hz; omega
    have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
      refine maxSepPackingWeight_le_of_k6_edit hmax6 hno4 hK7 hK6 hno_shared_67 hxE hx5 hK6x
        ((mem_nbr G).mp (mem_sdiff.mp hcOx).1) (hOx_odd c hcOx) fun y hy hyc => ?_
      have hyx : y ≠ x := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hy).1; rw [hdegH y, if_pos rfl] at this; omega
      have hya : y ≠ a := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hy).2; omega
      have hyb : y ≠ b := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hy).2; omega
      have hyZ : y ∉ Z := fun h => by have := (mem_evenActive_iff_bs.mp hy).2; have := hZ_oddH y h; omega
      refine ⟨by simp only [mem_insert, not_or]; exact ⟨hyx, hyZ⟩, ?_⟩
      ext t; simp only [mem_nbr, H, H0, restrictGraph, addEdges, Set.mem_singleton_iff, mem_compl, mem_singleton]
      constructor
      · rintro (h0 | ⟨_, hEq⟩); exact h0.1
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hya h1).elim; exact (hyb h1).elim
      · intro hG
        have htx : t ≠ x := fun h => by
          subst h; have hy_in : y ∈ insert a (insert b (insert c Z)) := hnbr_eq ▸ (mem_nbr G).mpr hG.symm
          simp only [mem_insert] at hy_in; rcases hy_in with rfl | rfl | rfl | hyZ'
          · exact hya rfl
          · exact hyb rfl
          · exact hyc rfl
          · exact hyZ hyZ'
        exact Or.inl ⟨hG, hyx, htx⟩
    have hscore_lt : scoreLambda5_8 H + 8 ≤ scoreLambda5_8 G := by
      have h1 := scoreLambda5_8_eq_vWeight H; have h2 := scoreLambda5_8_eq_vWeight G
      rw [hSG0, Nat.cast_zero, add_zero] at h2
      let d_fn : V → ℤ := fun y => if y = x then 5 else if y ∈ Z then 1 else if y = c then -1 else 0
      have hd_sum : ∑ y : V, d_fn y = 9 := by
        have hsp : ∑ y : V, d_fn y =
            (∑ y : V, if y = x then (5 : ℤ) else 0) +
            (∑ y : V, if y ∈ Z then (1 : ℤ) else 0) +
            (∑ y : V, if y = c then (-1 : ℤ) else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hyx : y = x; subst hyx; simp [d_fn, hxZ, hcx.symm]
          by_cases hyZ : y ∈ Z
          · have hyc : y ≠ c := fun h => hcZ (h ▸ hyZ); simp [d_fn, hyx, hyZ, hyc]
          · by_cases hyc : y = c; subst hyc; simp [d_fn, hyx, hyZ]; simp [d_fn, hyx, hyZ, hyc]
        rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hx5,
          Finset.sum_ite_eq' Finset.univ c, if_pos (mem_univ c)]; norm_num
      have hle : (∑ y : V, vWeight5_8 (nbr H y).card) + ∑ y : V, d_fn y ≤ ∑ y : V, vWeight5_8 (nbr G y).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [hdegH y]
        by_cases hyx : y = x
        · subst hyx; simp only [d_fn, ite_true, vWeight5_8_zero, zero_add]
          have := mem_evenActive_iff_bs.mp hxE; rw [vWeight5_8_even_pos this.1 this.2]
        · by_cases hyab : y = a ∨ y = b
          · have hyZ : y ∉ Z := by rcases hyab with rfl | rfl; exact haZ; exact hbZ
            have hyc : y ≠ c := by rcases hyab with rfl | rfl; exact hac; exact hbc
            simp only [d_fn, hyx, hyab, hyZ, hyc, ite_false, ite_true, add_zero, le_refl]
          · by_cases hyZ : y ∈ Z
            · simp only [d_fn, hyx, hyab, hyZ, ite_false, ite_true, or_true]
              exact le_of_eq (vWeight5_8_even_sub_one (hZeven y hyZ).1 (hZeven y hyZ).2)
            · by_cases hyc : y = c
              · subst hyc; simp only [d_fn, hyx, hyab, hyZ, ite_false, ite_true, true_or]
                have := vWeight5_8_odd_sub_one_le (hOx_odd y hcOx); omega
              · simp only [d_fn, hyx, hyab, hyZ, hyc, ite_false, or_self, add_zero, le_refl]
      have hSH_le1' : SETCompCount H ≤ 1 := hSH_le1
      omega
    exact ⟨V, inferInstance, H, 1, Or.inl (by omega), hscore_lt,
      restore_k6_hx3_nonedge hx5 hab hac hbc hax hbx hcx hxZ haZ hbZ hcZ hnbr_eq hno_ab ⟨ha_oddH, hb_oddH, hZ_oddH⟩⟩
  -- Reusable nonedge dispatcher: if `SETCompCount H_ab <= 1` finish directly, else switch to `H_ac`!
  have hnonedge : ∀ (a b c : V), a ≠ b → a ≠ c → b ≠ c → Ox = {a, b, c} → ¬ G.Adj a b → ReductionLambda5_8 G := by
    intro a b c hab hac hbc hOx_eq hno_ab
    let H0 := restrictGraph G {x}ᶜ
    let H_ab := addEdges H0 {s(a, b)}
    by_cases hle1 : SETCompCount H_ab ≤ 1
    · exact hnonedge_finish a b c hab hac hbc hOx_eq hno_ab hle1
    · -- `SETCompCount H_ab >= 2`: pick distinct `Ca, Cc` hitting `a, c`, extract common triangle neighbor `t` of `a, b`, switch to `(a, c, b)`!
      have haOx : a ∈ Ox := hOx_eq ▸ mem_insert_self a {b, c}
      have hbOx : b ∈ Ox := hOx_eq ▸ mem_insert_of_mem (mem_insert_self b {c})
      have hcOx : c ∈ Ox := hOx_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))
      have hax : a ≠ x := ((mem_nbr G).mp (mem_sdiff.mp haOx).1).ne.symm
      have hbx : b ≠ x := ((mem_nbr G).mp (mem_sdiff.mp hbOx).1).ne.symm
      have hcx : c ≠ x := ((mem_nbr G).mp (mem_sdiff.mp hcOx).1).ne.symm
      have haZ : a ∉ Z := (mem_sdiff.mp haOx).2
      have hbZ : b ∉ Z := (mem_sdiff.mp hbOx).2
      have hcZ : c ∉ Z := (mem_sdiff.mp hcOx).2
      have hnbr_eq : nbr G x = insert a (insert b (insert c Z)) := by
        have h1 := (Finset.union_sdiff_of_subset hZsub).symm
        change nbr G x = Z ∪ Ox at h1
        rw [h1, hOx_eq, Finset.union_comm]; ext y; simp only [mem_union, mem_insert, mem_singleton]; tauto
      have hdegHab : ∀ y : V, (nbr H_ab y).card =
          if y = x then 0 else if y = a ∨ y = b then (nbr G y).card else if y = c ∨ y ∈ Z then (nbr G y).card - 1 else (nbr G y).card := fun y => by
        have hEq : nbr H_ab y = if y = a then insert b (nbr H0 a) else if y = b then insert a (nbr H0 b) else nbr H0 y := by
          ext t; by_cases hya : y = a
          · subst hya; simp only [ite_true, mem_insert, H_ab, addEdges, mem_nbr, Set.mem_singleton_iff]; constructor
            · rintro (h0 | ⟨_, hEq⟩); exact Or.inr h0; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact Or.inl rfl; exact (hab h1).elim
            · rintro (rfl | h0); exact Or.inr ⟨hab, rfl⟩; exact Or.inl h0
          · by_cases hyb : y = b
            · subst hyb; simp only [hya, ite_false, ite_true, mem_insert, H_ab, addEdges, mem_nbr, Set.mem_singleton_iff]; constructor
              · rintro (h0 | ⟨_, hEq⟩); exact Or.inr h0; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, rfl⟩; exact (hab h1.symm).elim; exact Or.inl rfl
              · rintro (rfl | h0); exact Or.inr ⟨hab.symm, Sym2.eq_swap⟩; exact Or.inl h0
            · simp only [hya, hyb, ite_false, H_ab, addEdges, mem_nbr, Set.mem_singleton_iff, or_iff_left_iff_imp]
              rintro ⟨_, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hya h1).elim; exact (hyb h1).elim
        rw [hEq]; by_cases hyx : y = x; subst hyx; simp [hax.symm, hbx.symm, H0, nbr_delete_vertex_self]
        by_cases hya : y = a
        · subst hya; simp only [ite_true, hyx, ite_false, true_or]
          rw [card_insert_of_notMem (fun h => hno_ab ((mem_nbr H0).mp h).1), card_nbr_delete_vertex_5_8 x y, if_neg hyx, if_pos (mem_sdiff.mp haOx).1]; have := hOx_odd y haOx; omega
        · by_cases hyb : y = b
          · subst hyb; simp only [hya, ite_false, ite_true, hyx, or_true]
            rw [card_insert_of_notMem (fun h => hno_ab ((mem_nbr H0).mp h).1.symm), card_nbr_delete_vertex_5_8 x y, if_neg hyx, if_pos (mem_sdiff.mp hbOx).1]; have := hOx_odd y hbOx; omega
          · simp only [hya, hyb, ite_false, hyx, or_self]; rw [card_nbr_delete_vertex_5_8 x y, if_neg hyx, hnbr_eq]; simp [hya, hyb]
      have ha_oddH : (nbr H_ab a).card % 2 = 1 := by rw [hdegHab a, if_neg hax, if_pos (Or.inl rfl)]; exact hOx_odd a haOx
      have hb_oddH : (nbr H_ab b).card % 2 = 1 := by rw [hdegHab b, if_neg hbx, if_pos (Or.inr rfl)]; exact hOx_odd b hbOx
      have hZ_oddH : ∀ z ∈ Z, (nbr H_ab z).card % 2 = 1 := fun z hz => by
        rw [hdegHab z, if_neg (fun h : z = x => hxZ (h ▸ hz)), if_neg (fun h => by rcases h with rfl | rfl; exact haZ hz; exact hbZ hz),
          if_pos (Or.inr hz)]; have := hZeven z hz; omega
      have hZ_ev_sub : ∀ z ∈ Z, evenNbr H_ab z ⊆ {c} := fun z hz t ht => by
        obtain ⟨hzt, htE⟩ := mem_evenNbr_iff_bs.mp ht; rw [mem_singleton]; by_contra htc
        have hta : t ≠ a := fun h => by subst h; have := (mem_evenActive_iff_bs.mp htE).2; omega
        have htb : t ≠ b := fun h => by subst h; have := (mem_evenActive_iff_bs.mp htE).2; omega
        have hGzt : G.Adj z t := by
          rcases hzt with h0 | ⟨_, hEq⟩; exact h0.1
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact (htb rfl).elim; exact (hta rfl).elim
        have htx : t ≠ x := by
          rcases hzt with h0 | ⟨_, hEq⟩; exact by simpa using mem_compl.mp h0.2.2
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hbx; exact hax
        have htZ : t ∉ Z := fun h => by have := (mem_evenActive_iff_bs.mp htE).2; have := hZ_oddH t h; omega
        have hdt : (nbr H_ab t).card = (nbr G t).card := by rw [hdegHab t, if_neg htx, if_neg (by simp [hta, htb]), if_neg (by simp [htc, htZ])]
        have ht_evG : t ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨hGzt, mem_evenActive_iff_bs.mpr (hdt ▸ mem_evenActive_iff_bs.mp htE)⟩
        rcases mem_insert.mp (evenNbr_subset_of_cliqueComp_5_8 hK6x hz ht_evG) with rfl | h; exact htx rfl; exact htZ h
      have hHab_ab : H_ab.Adj a b := Or.inr ⟨hab, rfl⟩
      have htouch : ∀ C : Finset V, IsSETComp5_8 H_ab C → a ∈ C ∨ c ∈ C := fun C hC => by
        by_contra hno; push Not at hno
        have ha_out := hno.1; have hc_out := hno.2
        have hb_out : b ∉ C := not_mem_isSETComp5_8_of_adj_not_mem hC hHab_ab.symm ha_out
        have hx_out : x ∉ C := fun hxC => by have := (mem_filter.mp (hC.2.2.1 x hxC)).2; rw [hdegHab x, if_pos rfl] at this; omega
        have hZ_out : ∀ z ∈ Z, z ∉ C := fun z hz =>
          not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by have := card_le_card (hZ_ev_sub z hz); rw [card_singleton] at this; omega)
        have hC_closedG : ∀ p ∈ C, ∀ q, G.Adj p q → q ∈ C := fun p hpC q hpq => by
          have hpx : p ≠ x := fun h => hx_out (h ▸ hpC)
          have hqx : q ≠ x := fun h => by
            subst h; have hp_in : p ∈ insert a (insert b (insert c Z)) := hnbr_eq ▸ (mem_nbr G).mpr hpq.symm
            simp only [mem_insert] at hp_in; rcases hp_in with rfl | rfl | rfl | hpZ
            · exact ha_out hpC
            · exact hb_out hpC
            · exact hc_out hpC
            · exact hZ_out p hpZ hpC
          exact hC.2.1 p hpC q (Or.inl ⟨hpq, mem_compl.mpr (by simpa using hpx), mem_compl.mpr (by simpa using hqx)⟩)
        obtain ⟨p0, hp0C⟩ := hC.1
        have hp0_actG : p0 ∈ active G := by
          obtain ⟨q, hq⟩ := (mem_active_iff H_ab).mp (hC.2.2.1 p0 hp0C)
          rcases hq with h0 | ⟨_, hEq⟩; exact (mem_active_iff G).mpr ⟨q, h0.1⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact (ha_out hp0C).elim; exact (hb_out hp0C).elim
        have hact_eq : active G = C := by
          ext q; constructor
          · intro hq; obtain ⟨Wlk⟩ := hconn p0 hp0_actG q hq; exact walk_stays_in_closed_5_8 hC_closedG Wlk hp0C
          · intro hqC; obtain ⟨r, hr⟩ := (mem_active_iff H_ab).mp (hC.2.2.1 q hqC)
            rcases hr with h0 | ⟨_, hEq⟩; exact (mem_active_iff G).mpr ⟨r, h0.1⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact (ha_out hqC).elim; exact (hb_out hqC).elim
        have hEqG : restrictGraph H_ab C = G := by
          ext p q; constructor
          · rintro ⟨h0 | ⟨_, hEq⟩, hpC, _⟩; exact h0.1
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact (ha_out hpC).elim; exact (hb_out hpC).elim
          · intro hG
            have hpC : p ∈ C := hact_eq ▸ (mem_active_iff G).mpr ⟨q, hG⟩
            have hqC : q ∈ C := hact_eq ▸ (mem_active_iff G).mpr ⟨p, hG.symm⟩
            exact ⟨Or.inl ⟨hG, mem_compl.mpr (by simpa using fun h : p = x => hx_out (h ▸ hpC)),
              mem_compl.mpr (by simpa using fun h : q = x => hx_out (h ▸ hqC))⟩, hpC, hqC⟩
        exact hnoSET (hEqG ▸ hC.2.2.2)
      -- Extract `Ca` containing `a` and `Cc` containing `c`, disjoint!
      obtain ⟨C1, hC1, C2, hC2, hC12⟩ := Finset.one_lt_card.mp (by unfold SETCompCount at hle1; omega : 1 < ((Finset.univ : Finset (Finset V)).filter (IsSETComp5_8 H_ab)).card)
      have hSC1 := (mem_filter.mp hC1).2; have hSC2 := (mem_filter.mp hC2).2
      have hdisj12 : Disjoint C1 C2 := isSETComp5_8_disjoint hSC1 hSC2 hC12
      have hex_pair : ∃ Ca Cc : Finset V, IsSETComp5_8 H_ab Ca ∧ IsSETComp5_8 H_ab Cc ∧ Disjoint Ca Cc ∧ a ∈ Ca ∧ c ∈ Cc := by
        rcases htouch C1 hSC1 with h1a | h1c <;> rcases htouch C2 hSC2 with h2a | h2c
        · exact (Finset.disjoint_left.mp hdisj12 h1a h2a).elim
        · exact ⟨C1, C2, hSC1, hSC2, hdisj12, h1a, h2c⟩
        · exact ⟨C2, C1, hSC2, hSC1, hdisj12.symm, h2a, h1c⟩
        · exact (Finset.disjoint_left.mp hdisj12 h1c h2c).elim
      obtain ⟨Ca, Cc, hCa, hCc, hdisj_ac, haCa, hcCc⟩ := hex_pair
      have hbCa : b ∈ Ca := hCa.2.1 a haCa b hHab_ab
      have hno_ac : ¬ G.Adj a c := fun hGac =>
        Finset.disjoint_left.mp hdisj_ac (hCa.2.1 a haCa c (Or.inl ⟨hGac, mem_compl.mpr (by simpa using hax), mem_compl.mpr (by simpa using hcx)⟩)) hcCc
      -- Find common triangle vertex `t ∈ evenActive (restrictGraph H_ab Ca)` adjacent to BOTH `a` and `b` in `G - x`!
      let Ta := evenActive (restrictGraph H_ab Ca)
      have hTa3 : Ta.card = 3 := hCa.2.2.2.2.1
      have ha_ev2 : 2 ≤ (evenNbr (restrictGraph H_ab Ca) a).card :=
        hCa.2.2.2.2.2.2 a (by rw [isSETComp5_8_nbr_eq hCa haCa]; exact ha_oddH)
      have hb_ev2 : 2 ≤ (evenNbr (restrictGraph H_ab Ca) b).card :=
        hCa.2.2.2.2.2.2 b (by rw [isSETComp5_8_nbr_eq hCa hbCa]; exact hb_oddH)
      have hinter_pos : 0 < (evenNbr (restrictGraph H_ab Ca) a ∩ evenNbr (restrictGraph H_ab Ca) b).card := by
        have hun : evenNbr (restrictGraph H_ab Ca) a ∪ evenNbr (restrictGraph H_ab Ca) b ⊆ Ta :=
          Finset.union_subset (fun q hq => (mem_evenNbr_iff_bs.mp hq).2) (fun q hq => (mem_evenNbr_iff_bs.mp hq).2)
        have h1 := Finset.card_union_add_card_inter (evenNbr (restrictGraph H_ab Ca) a) (evenNbr (restrictGraph H_ab Ca) b)
        have h2 := card_le_card hun; omega
      obtain ⟨t, ht_inter⟩ := Finset.card_pos.mp hinter_pos
      obtain ⟨hta_ev, htb_ev⟩ := mem_inter.mp ht_inter
      have hta_H : H_ab.Adj a t := (mem_evenNbr_iff_bs.mp hta_ev).1.1
      have htb_H : H_ab.Adj b t := (mem_evenNbr_iff_bs.mp htb_ev).1.1
      have ht_evCa : t ∈ Ta := (mem_evenNbr_iff_bs.mp hta_ev).2
      have htCa : t ∈ Ca := (mem_evenNbr_iff_bs.mp hta_ev).1.2.2
      have ht_evHab : (nbr H_ab t).card % 2 = 0 := by
        rw [← isSETComp5_8_nbr_eq hCa htCa]; exact (mem_evenActive_iff_bs.mp ht_evCa).2
      have hta_ne : t ≠ a := fun h => by subst h; omega
      have htb_ne : t ≠ b := fun h => by subst h; omega
      have htx : t ≠ x := fun h => by
        subst h; have := (mem_filter.mp (hCa.2.2.1 t htCa)).2; rw [hdegHab t, if_pos rfl] at this; omega
      have hGat : G.Adj a t := by
        rcases hta_H with h0 | ⟨_, hEq⟩; exact h0.1
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact (htb_ne rfl).elim; exact (hta_ne rfl).elim
      have hGbt : G.Adj b t := by
        rcases htb_H with h0 | ⟨_, hEq⟩; exact h0.1
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact (htb_ne rfl).elim; exact (hta_ne rfl).elim
      -- Now switch to `H_ac = addEdges H0 {s(a, c)}`! Every SET component of `H_ac` contains `a`!
      let H_ac := addEdges H0 {s(a, c)}
      have hOx_acb : Ox = {a, c, b} := by
        rw [hOx_eq]; ext y; simp only [mem_insert, mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
      have hdegHac : ∀ y : V, (nbr H_ac y).card =
          if y = x then 0 else if y = a ∨ y = c then (nbr G y).card else if y = b ∨ y ∈ Z then (nbr G y).card - 1 else (nbr G y).card := fun y => by
        have hEq : nbr H_ac y = if y = a then insert c (nbr H0 a) else if y = c then insert a (nbr H0 c) else nbr H0 y := by
          ext q; by_cases hya : y = a
          · subst hya; simp only [ite_true, mem_insert, H_ac, addEdges, mem_nbr, Set.mem_singleton_iff]; constructor
            · rintro (h0 | ⟨_, hEq⟩); exact Or.inr h0; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact Or.inl rfl; exact (hac h1).elim
            · rintro (rfl | h0); exact Or.inr ⟨hac, rfl⟩; exact Or.inl h0
          · by_cases hyc : y = c
            · subst hyc; simp only [hya, ite_false, ite_true, mem_insert, H_ac, addEdges, mem_nbr, Set.mem_singleton_iff]; constructor
              · rintro (h0 | ⟨_, hEq⟩); exact Or.inr h0; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, rfl⟩; exact (hac h1.symm).elim; exact Or.inl rfl
              · rintro (rfl | h0); exact Or.inr ⟨hac.symm, Sym2.eq_swap⟩; exact Or.inl h0
            · simp only [hya, hyc, ite_false, H_ac, addEdges, mem_nbr, Set.mem_singleton_iff, or_iff_left_iff_imp]
              rintro ⟨_, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hya h1).elim; exact (hyc h1).elim
        rw [hEq]; by_cases hyx : y = x; subst hyx; simp [hax.symm, hcx.symm, H0, nbr_delete_vertex_self]
        by_cases hya : y = a
        · subst hya; simp only [ite_true, hyx, ite_false, true_or]
          rw [card_insert_of_notMem (fun h => hno_ac ((mem_nbr H0).mp h).1), card_nbr_delete_vertex_5_8 x y, if_neg hyx, if_pos (mem_sdiff.mp haOx).1]; have := hOx_odd y haOx; omega
        · by_cases hyc : y = c
          · subst hyc; simp only [hya, ite_false, ite_true, hyx, or_true]
            rw [card_insert_of_notMem (fun h => hno_ac ((mem_nbr H0).mp h).1.symm), card_nbr_delete_vertex_5_8 x y, if_neg hyx, if_pos (mem_sdiff.mp hcOx).1]; have := hOx_odd y hcOx; omega
          · simp only [hya, hyc, ite_false, hyx, or_self]; rw [card_nbr_delete_vertex_5_8 x y, if_neg hyx, hnbr_eq]; simp [hya, hyc]
      have ha_oddHac : (nbr H_ac a).card % 2 = 1 := by rw [hdegHac a, if_neg hax, if_pos (Or.inl rfl)]; exact hOx_odd a haOx
      have hc_oddHac : (nbr H_ac c).card % 2 = 1 := by rw [hdegHac c, if_neg hcx, if_pos (Or.inr rfl)]; exact hOx_odd c hcOx
      have hZ_oddHac : ∀ z ∈ Z, (nbr H_ac z).card % 2 = 1 := fun z hz => by
        rw [hdegHac z, if_neg (fun h : z = x => hxZ (h ▸ hz)), if_neg (fun h => by rcases h with rfl | rfl; exact haZ hz; exact hcZ hz),
          if_pos (Or.inr hz)]; have := hZeven z hz; omega
      have hZ_ev_sub_ac : ∀ z ∈ Z, evenNbr H_ac z ⊆ {b} := fun z hz q hq => by
        obtain ⟨hzq, hqE⟩ := mem_evenNbr_iff_bs.mp hq; rw [mem_singleton]; by_contra hqb
        have hqa : q ≠ a := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hqE).2; omega
        have hqc : q ≠ c := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hqE).2; omega
        have hGzq : G.Adj z q := by
          rcases hzq with h0 | ⟨_, hEq⟩; exact h0.1
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact (hqc rfl).elim; exact (hqa rfl).elim
        have hqx : q ≠ x := by
          rcases hzq with h0 | ⟨_, hEq⟩; exact by simpa using mem_compl.mp h0.2.2
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hcx; exact hax
        have hqZ : q ∉ Z := fun h => by have := (mem_evenActive_iff_bs.mp hqE).2; have := hZ_oddHac q h; omega
        have hdq : (nbr H_ac q).card = (nbr G q).card := by rw [hdegHac q, if_neg hqx, if_neg (by simp [hqa, hqc]), if_neg (by simp [hqb, hqZ])]
        have hq_evG : q ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨hGzq, mem_evenActive_iff_bs.mpr (hdq ▸ mem_evenActive_iff_bs.mp hqE)⟩
        rcases mem_insert.mp (evenNbr_subset_of_cliqueComp_5_8 hK6x hz hq_evG) with rfl | h; exact hqx rfl; exact hqZ h
      have hHac_ac : H_ac.Adj a c := Or.inr ⟨hac, rfl⟩
      have hHac_at : H_ac.Adj a t := Or.inl ⟨hGat, mem_compl.mpr (by simpa using hax), mem_compl.mpr (by simpa using htx)⟩
      have hHac_tb : H_ac.Adj t b := Or.inl ⟨hGbt.symm, mem_compl.mpr (by simpa using htx), mem_compl.mpr (by simpa using hbx)⟩
      have hSH_ac_le1 : SETCompCount H_ac ≤ 1 := by
        have hhit : ∀ K : Finset V, IsSETComp5_8 H_ac K → ∃ y ∈ ({a} : Finset V), y ∈ K := fun K hK => by
          by_contra hno; push Not at hno
          have ha_out : a ∉ K := hno a (mem_singleton_self a)
          have hc_out : c ∉ K := not_mem_isSETComp5_8_of_adj_not_mem hK hHac_ac.symm ha_out
          have ht_out : t ∉ K := not_mem_isSETComp5_8_of_adj_not_mem hK hHac_at.symm ha_out
          have hb_out : b ∉ K := not_mem_isSETComp5_8_of_adj_not_mem hK hHac_tb.symm ht_out
          have hx_out : x ∉ K := fun hxK => by have := (mem_filter.mp (hK.2.2.1 x hxK)).2; rw [hdegHac x, if_pos rfl] at this; omega
          have hZ_out : ∀ z ∈ Z, z ∉ K := fun z hz =>
            not_mem_isSETComp5_8_of_evenNbr_lt_two hK (by have := card_le_card (hZ_ev_sub_ac z hz); rw [card_singleton] at this; omega)
          have hK_closedG : ∀ p ∈ K, ∀ q, G.Adj p q → q ∈ K := fun p hpK q hpq => by
            have hpx : p ≠ x := fun h => hx_out (h ▸ hpK)
            have hqx : q ≠ x := fun h => by
              subst h; have hp_in : p ∈ insert a (insert b (insert c Z)) := hnbr_eq ▸ (mem_nbr G).mpr hpq.symm
              simp only [mem_insert] at hp_in; rcases hp_in with rfl | rfl | rfl | hpZ
              · exact ha_out hpK
              · exact hb_out hpK
              · exact hc_out hpK
              · exact hZ_out p hpZ hpK
            exact hK.2.1 p hpK q (Or.inl ⟨hpq, mem_compl.mpr (by simpa using hpx), mem_compl.mpr (by simpa using hqx)⟩)
          obtain ⟨p0, hp0K⟩ := hK.1
          have hp0_actG : p0 ∈ active G := by
            obtain ⟨q, hq⟩ := (mem_active_iff H_ac).mp (hK.2.2.1 p0 hp0K)
            rcases hq with h0 | ⟨_, hEq⟩; exact (mem_active_iff G).mpr ⟨q, h0.1⟩
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact (ha_out hp0K).elim; exact (hc_out hp0K).elim
          have hact_eq : active G = K := by
            ext q; constructor
            · intro hq; obtain ⟨Wlk⟩ := hconn p0 hp0_actG q hq; exact walk_stays_in_closed_5_8 hK_closedG Wlk hp0K
            · intro hqK; obtain ⟨r, hr⟩ := (mem_active_iff H_ac).mp (hK.2.2.1 q hqK)
              rcases hr with h0 | ⟨_, hEq⟩; exact (mem_active_iff G).mpr ⟨r, h0.1⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact (ha_out hqK).elim; exact (hc_out hqK).elim
          have hEqG : restrictGraph H_ac K = G := by
            ext p q; constructor
            · rintro ⟨h0 | ⟨_, hEq⟩, hpK, _⟩; exact h0.1
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact (ha_out hpK).elim; exact (hc_out hpK).elim
            · intro hG
              have hpK : p ∈ K := hact_eq ▸ (mem_active_iff G).mpr ⟨q, hG⟩
              have hqK : q ∈ K := hact_eq ▸ (mem_active_iff G).mpr ⟨p, hG.symm⟩
              exact ⟨Or.inl ⟨hG, mem_compl.mpr (by simpa using fun h : p = x => hx_out (h ▸ hpK)),
                mem_compl.mpr (by simpa using fun h : q = x => hx_out (h ▸ hqK))⟩, hpK, hqK⟩
          exact hnoSET (hEqG ▸ hK.2.2.2)
        exact (SETCompCount_le_card_hitting hhit).trans (by simp)
      exact hnonedge_finish a c b hac hab hbc.symm hOx_acb hno_ac hSH_ac_le1
  by_cases h1 : ¬ G.Adj u0 v0
  · exact hnonedge u0 v0 w0 huv0 huw0 hvw0 hOx_eq0 h1
  by_cases h2 : ¬ G.Adj u0 w0
  · exact hnonedge u0 w0 v0 huw0 huv0 hvw0.symm (by rw [hOx_eq0]; ext y; simp; tauto) h2
  by_cases h3 : ¬ G.Adj v0 w0
  · exact hnonedge v0 w0 u0 hvw0 huv0.symm huw0.symm (by rw [hOx_eq0]; ext y; simp; tauto) h3
  -- Triangle case: `G.Adj u0 v0 ∧ G.Adj u0 w0 ∧ G.Adj v0 w0`!
  push Not at h1 h2 h3
  have huOx : u0 ∈ Ox := hOx_eq0 ▸ mem_insert_self u0 {v0, w0}
  have hvOx : v0 ∈ Ox := hOx_eq0 ▸ mem_insert_of_mem (mem_insert_self v0 {w0})
  have hwOx : w0 ∈ Ox := hOx_eq0 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self w0))
  have hux : u0 ≠ x := ((mem_nbr G).mp (mem_sdiff.mp huOx).1).ne.symm
  have hvx : v0 ≠ x := ((mem_nbr G).mp (mem_sdiff.mp hvOx).1).ne.symm
  have hwx : w0 ≠ x := ((mem_nbr G).mp (mem_sdiff.mp hwOx).1).ne.symm
  have huZ : u0 ∉ Z := (mem_sdiff.mp huOx).2
  have hvZ : v0 ∉ Z := (mem_sdiff.mp hvOx).2
  have hwZ : w0 ∉ Z := (mem_sdiff.mp hwOx).2
  have hnbr_eq : nbr G x = insert u0 (insert v0 (insert w0 Z)) := by
    have h1' := (Finset.union_sdiff_of_subset hZsub).symm
    change nbr G x = Z ∪ Ox at h1'
    rw [h1', hOx_eq0, Finset.union_comm]; ext y; simp only [mem_union, mem_insert, mem_singleton]; tauto
  let H0 := restrictGraph G {x}ᶜ
  let H := deleteEdges H0 {s(u0, v0)}
  have hH0_uv : H0.Adj u0 v0 := ⟨h1, mem_compl.mpr (by simpa using hux), mem_compl.mpr (by simpa using hvx)⟩
  have hdegH : ∀ y : V, (nbr H y).card =
      if y = x then 0
      else if y = u0 ∨ y = v0 then (nbr G y).card - 2
      else if y = w0 ∨ y ∈ Z then (nbr G y).card - 1
      else (nbr G y).card := fun y => by
    change (nbr (deleteEdges H0 {s(u0, v0)}) y).card = _
    rw [card_nbr_deleteEdge hH0_uv y, card_nbr_delete_vertex_5_8 x y]
    by_cases hyx : y = x; subst hyx; simp [hux.symm, hvx.symm]
    by_cases hyuv : y = u0 ∨ y = v0
    · rw [if_neg hyx, if_neg hyx, if_pos hyuv, if_pos hyuv, if_pos (by rcases hyuv with rfl | rfl; exact (mem_sdiff.mp huOx).1; exact (mem_sdiff.mp hvOx).1)]; omega
    · rw [if_neg hyx, if_neg hyx, if_neg hyuv, if_neg hyuv, Nat.sub_zero, hnbr_eq]; push Not at hyuv; simp [hyuv.1, hyuv.2]
  have hu_ge3 : 3 ≤ (nbr G u0).card := by
    have hsub : ({x, v0, w0} : Finset V) ⊆ nbr G u0 := fun y hy => by
      simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl
      · exact (mem_nbr G).mpr ((mem_nbr G).mp (mem_sdiff.mp huOx).1).symm
      · exact (mem_nbr G).mpr h1
      · exact (mem_nbr G).mpr h2
    calc 3 = ({x, v0, w0} : Finset V).card := by rw [card_insert_of_notMem (by simp [hvx.symm, hwx.symm]), card_pair hvw0]
      _ ≤ (nbr G u0).card := card_le_card hsub
  have hv_ge3 : 3 ≤ (nbr G v0).card := by
    have hsub : ({x, u0, w0} : Finset V) ⊆ nbr G v0 := fun y hy => by
      simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl
      · exact (mem_nbr G).mpr ((mem_nbr G).mp (mem_sdiff.mp hvOx).1).symm
      · exact (mem_nbr G).mpr h1.symm
      · exact (mem_nbr G).mpr h3
    calc 3 = ({x, u0, w0} : Finset V).card := by rw [card_insert_of_notMem (by simp [hux.symm, hwx.symm]), card_pair huw0]
      _ ≤ (nbr G v0).card := card_le_card hsub
  have hu_oddH : (nbr H u0).card % 2 = 1 := by rw [hdegH u0, if_neg hux, if_pos (Or.inl rfl)]; have := hOx_odd u0 huOx; omega
  have hv_oddH : (nbr H v0).card % 2 = 1 := by rw [hdegH v0, if_neg hvx, if_pos (Or.inr rfl)]; have := hOx_odd v0 hvOx; omega
  have hZ_oddH : ∀ z ∈ Z, (nbr H z).card % 2 = 1 := fun z hz => by
    rw [hdegH z, if_neg (fun h : z = x => hxZ (h ▸ hz)), if_neg (fun h => by rcases h with rfl | rfl; exact huZ hz; exact hvZ hz),
      if_pos (Or.inr hz)]; have := hZeven z hz; omega
  have hZ_ev_sub : ∀ z ∈ Z, evenNbr H z ⊆ {w0} := fun z hz t ht => by
    obtain ⟨hzt, htE⟩ := mem_evenNbr_iff_bs.mp ht; rw [mem_singleton]; by_contra htw
    have htx : t ≠ x := by simpa using mem_compl.mp hzt.1.2.2
    have htu : t ≠ u0 := fun h => by subst h; have := (mem_evenActive_iff_bs.mp htE).2; omega
    have htv : t ≠ v0 := fun h => by subst h; have := (mem_evenActive_iff_bs.mp htE).2; omega
    have htZ : t ∉ Z := fun h => by have := (mem_evenActive_iff_bs.mp htE).2; have := hZ_oddH t h; omega
    have hdt : (nbr H t).card = (nbr G t).card := by rw [hdegH t, if_neg htx, if_neg (by simp [htu, htv]), if_neg (by simp [htw, htZ])]
    have ht_evG : t ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨hzt.1.1, mem_evenActive_iff_bs.mpr (hdt ▸ mem_evenActive_iff_bs.mp htE)⟩
    rcases mem_insert.mp (evenNbr_subset_of_cliqueComp_5_8 hK6x hz ht_evG) with rfl | h; exact htx rfl; exact htZ h
  have hH_uw : H.Adj u0 w0 := ⟨⟨h2, mem_compl.mpr (by simpa using hux), mem_compl.mpr (by simpa using hwx)⟩, fun hEq => by
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, h'⟩ | ⟨_, h'⟩; exact hvw0 h'.symm; exact huw0 h'.symm⟩
  have hH_vw : H.Adj v0 w0 := ⟨⟨h3, mem_compl.mpr (by simpa using hvx), mem_compl.mpr (by simpa using hwx)⟩, fun hEq => by
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h', _⟩ | ⟨_, h'⟩; exact huv0 h'.symm; exact huw0 h'.symm⟩
  have hSH_le1 : SETCompCount H ≤ 1 := by
    have hhit : ∀ C : Finset V, IsSETComp5_8 H C → ∃ y ∈ ({w0} : Finset V), y ∈ C := fun C hC => by
      by_contra hno; push Not at hno
      have hw_out : w0 ∉ C := hno w0 (mem_singleton_self w0)
      have hu_out : u0 ∉ C := not_mem_isSETComp5_8_of_adj_not_mem hC hH_uw hw_out
      have hv_out : v0 ∉ C := not_mem_isSETComp5_8_of_adj_not_mem hC hH_vw hw_out
      have hx_out : x ∉ C := fun hxC => by have := (mem_filter.mp (hC.2.2.1 x hxC)).2; rw [hdegH x, if_pos rfl] at this; omega
      have hZ_out : ∀ z ∈ Z, z ∉ C := fun z hz =>
        not_mem_isSETComp5_8_of_evenNbr_lt_two hC (by have := card_le_card (hZ_ev_sub z hz); rw [card_singleton] at this; omega)
      have hC_closedG : ∀ p ∈ C, ∀ q, G.Adj p q → q ∈ C := fun p hpC q hpq => by
        have hpx : p ≠ x := fun h => hx_out (h ▸ hpC)
        have hqx : q ≠ x := fun h => by
          subst h; have hp_in : p ∈ insert u0 (insert v0 (insert w0 Z)) := hnbr_eq ▸ (mem_nbr G).mpr hpq.symm
          simp only [mem_insert] at hp_in; rcases hp_in with rfl | rfl | rfl | hpZ
          · exact hu_out hpC
          · exact hv_out hpC
          · exact hw_out hpC
          · exact hZ_out p hpZ hpC
        have hne_uv : s(p, q) ≠ s(u0, v0) := fun hEq => by
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hu_out hpC; exact hv_out hpC
        exact hC.2.1 p hpC q ⟨⟨hpq, mem_compl.mpr (by simpa using hpx), mem_compl.mpr (by simpa using hqx)⟩, hne_uv⟩
      obtain ⟨p0, hp0C⟩ := hC.1
      have hp0_actG : p0 ∈ active G := by
        obtain ⟨q, hq⟩ := (mem_active_iff H).mp (hC.2.2.1 p0 hp0C); exact (mem_active_iff G).mpr ⟨q, hq.1.1⟩
      have hact_eq : active G = C := by
        ext q; constructor
        · intro hq; obtain ⟨Wlk⟩ := hconn p0 hp0_actG q hq; exact walk_stays_in_closed_5_8 hC_closedG Wlk hp0C
        · intro hqC; obtain ⟨r, hr⟩ := (mem_active_iff H).mp (hC.2.2.1 q hqC); exact (mem_active_iff G).mpr ⟨r, hr.1.1⟩
      have hEqG : restrictGraph H C = G := by
        ext p q; constructor
        · exact fun h => h.1.1.1
        · intro hG
          have hpC : p ∈ C := hact_eq ▸ (mem_active_iff G).mpr ⟨q, hG⟩
          have hqC : q ∈ C := hact_eq ▸ (mem_active_iff G).mpr ⟨p, hG.symm⟩
          have hne_uv : s(p, q) ≠ s(u0, v0) := fun hEq => by
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hu_out hpC; exact hv_out hpC
          exact ⟨⟨⟨hG, mem_compl.mpr (by simpa using fun h : p = x => hx_out (h ▸ hpC)),
            mem_compl.mpr (by simpa using fun h : q = x => hx_out (h ▸ hqC))⟩, hne_uv⟩, hpC, hqC⟩
      exact hnoSET (hEqG ▸ hC.2.2.2)
    exact (SETCompCount_le_card_hitting hhit).trans (by simp)
  have hWH_le : maxSepPackingWeight H ≤ maxSepPackingWeight G := by
    refine maxSepPackingWeight_le_of_k6_edit hmax6 hno4 hK7 hK6 hno_shared_67 hxE hx5 hK6x
      ((mem_nbr G).mp (mem_sdiff.mp hwOx).1) (hOx_odd w0 hwOx) fun y hy hyw => ?_
    have hyx : y ≠ x := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hy).1; rw [hdegH y, if_pos rfl] at this; omega
    have hyu : y ≠ u0 := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hy).2; omega
    have hyv : y ≠ v0 := fun h => by subst h; have := (mem_evenActive_iff_bs.mp hy).2; omega
    have hyZ : y ∉ Z := fun h => by have := (mem_evenActive_iff_bs.mp hy).2; have := hZ_oddH y h; omega
    refine ⟨by simp only [mem_insert, not_or]; exact ⟨hyx, hyZ⟩, ?_⟩
    ext t; simp only [mem_nbr, H, H0, restrictGraph, deleteEdges, Set.mem_singleton_iff, mem_compl, mem_singleton]
    refine ⟨fun h => h.1.1, fun hG => ?_⟩
    have htx : t ≠ x := fun h => by
      subst h; have hy_in : y ∈ insert u0 (insert v0 (insert w0 Z)) := hnbr_eq ▸ (mem_nbr G).mpr hG.symm
      simp only [mem_insert] at hy_in; rcases hy_in with rfl | rfl | rfl | hyZ'
      · exact hyu rfl
      · exact hyv rfl
      · exact hyw rfl
      · exact hyZ hyZ'
    refine ⟨⟨hG, hyx, htx⟩, fun hEq => ?_⟩
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hyu h1; exact hyv h1
  have hscore_lt : scoreLambda5_8 H + 8 ≤ scoreLambda5_8 G := by
    have h1' := scoreLambda5_8_eq_vWeight H; have h2' := scoreLambda5_8_eq_vWeight G
    rw [hSG0, Nat.cast_zero, add_zero] at h2'
    let d_fn : V → ℤ := fun y => if y = x then 5 else if y ∈ Z then 1 else if y = w0 then -1 else 0
    have hd_sum : ∑ y : V, d_fn y = 9 := by
      have hsp : ∑ y : V, d_fn y =
          (∑ y : V, if y = x then (5 : ℤ) else 0) +
          (∑ y : V, if y ∈ Z then (1 : ℤ) else 0) +
          (∑ y : V, if y = w0 then (-1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hyx : y = x; subst hyx; simp [d_fn, hxZ, hwx.symm]
        by_cases hyZ : y ∈ Z
        · have hyw : y ≠ w0 := fun h => hwZ (h ▸ hyZ); simp [d_fn, hyx, hyZ, hyw]
        · by_cases hyw : y = w0; subst hyw; simp [d_fn, hyx, hyZ]; simp [d_fn, hyx, hyZ, hyw]
      rw [hsp, Finset.sum_ite_eq' Finset.univ x, if_pos (mem_univ x),
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hx5,
        Finset.sum_ite_eq' Finset.univ w0, if_pos (mem_univ w0)]; norm_num
    have hle : (∑ y : V, vWeight5_8 (nbr H y).card) + ∑ y : V, d_fn y ≤ ∑ y : V, vWeight5_8 (nbr G y).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [hdegH y]
      by_cases hyx : y = x
      · subst hyx; simp only [d_fn, ite_true, vWeight5_8_zero, zero_add]
        have := mem_evenActive_iff_bs.mp hxE; rw [vWeight5_8_even_pos this.1 this.2]
      · by_cases hyuv : y = u0 ∨ y = v0
        · have hyZ : y ∉ Z := by rcases hyuv with rfl | rfl; exact huZ; exact hvZ
          have hyw : y ≠ w0 := by rcases hyuv with rfl | rfl; exact huw0; exact hvw0
          simp only [d_fn, hyx, hyuv, hyZ, hyw, ite_false, ite_true, add_zero]
          rcases hyuv with rfl | rfl
          · exact vWeight5_8_odd_sub_two_le (hOx_odd y huOx)
          · exact vWeight5_8_odd_sub_two_le (hOx_odd y hvOx)
        · by_cases hyZ : y ∈ Z
          · simp only [d_fn, hyx, hyuv, hyZ, ite_false, ite_true, or_true]
            exact le_of_eq (vWeight5_8_even_sub_one (hZeven y hyZ).1 (hZeven y hyZ).2)
          · by_cases hyw : y = w0
            · subst hyw; simp only [d_fn, hyx, hyuv, hyZ, ite_false, ite_true, true_or]
              have := vWeight5_8_odd_sub_one_le (hOx_odd y hwOx); omega
            · simp only [d_fn, hyx, hyuv, hyZ, hyw, ite_false, or_self, add_zero, le_refl]
    omega
  exact ⟨V, inferInstance, H, 1, Or.inl (by omega), hscore_lt,
    restore_k6_hx3_triangle_simple hx5 huv0 huw0 hvw0 hux hvx hwx hxZ huZ hvZ hwZ hnbr_eq h1 ⟨hu_oddH, hv_oddH, hZ_oddH⟩⟩

end SepLocalAndCliqueReductions

/-! ## Section 4: Stage 1 Terminal Bound and Main Separated-Packing Theorem (`bound_separated_packing_5_8`) -/

section SepTerminalAndMain

universe u

/-- **Stage 1 Terminal Bound (`terminal_bound_sep_5_8`):**
    When every component of `J(G)` is subcubic, `K_6` (deg `>= 10`), or `K_7` (deg `>= 10`),
    and distinct `K_6`/`K_7` components have pairwise disjoint closed neighborhoods,
    all `p` `K_6`-components and `q` `K_7`-components form a valid `IsSepCliquePacking G` of
    weight `2p + q <= maxSepPackingWeight G`, giving:
    `8 * P.length + OddVertexCount G <= 5 * NonIsolatedCount G + maxSepPackingWeight G`! -/
private lemma terminal_bound_sep_5_8 {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hconn : ActiveConnected G) (hnoSET : ¬ IsSET G)
    (hmax6_ev : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 6)
    (hno4 : ∀ v ∈ evenActive G, (evenNbr G v).card ≠ 4)
    (hK7 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → IsEvenCliqueComp G (insert v (evenNbr G v)) 7)
    (hK6 : ∀ v ∈ evenActive G, (evenNbr G v).card = 5 → IsEvenCliqueComp G (insert v (evenNbr G v)) 6)
    (hdeg6 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → 10 ≤ (nbr G v).card)
    (hdeg5 : ∀ v ∈ evenActive G, (evenNbr G v).card = 5 → 10 ≤ (nbr G v).card)
    (hno_shared_67 : ∀ a ∈ evenActive G, ∀ b ∈ evenActive G,
      ((evenNbr G a).card = 5 ∨ (evenNbr G a).card = 6) →
      ((evenNbr G b).card = 5 ∨ (evenNbr G b).card = 6) →
      Disjoint (insert a (evenNbr G a)) (insert b (evenNbr G b)) →
      ∀ u : V, (nbr G u).card % 2 = 1 → ¬ (G.Adj a u ∧ G.Adj b u)) :
    ∃ P : List (List V), PathDecomposition G P ∧
      8 * P.length + OddVertexCount G ≤ 5 * NonIsolatedCount G + maxSepPackingWeight G := by
  let U6 := (evenActive G).filter fun v => (evenNbr G v).card = 5
  let U7 := (evenActive G).filter fun v => (evenNbr G v).card = 6
  let cl : V → Finset V := fun v => insert v (evenNbr G v)
  let P6 : Finset (Finset V) := U6.image cl
  let Q7 : Finset (Finset V) := U7.image cl
  have hcl_self : ∀ v : V, v ∈ cl v := fun v => mem_insert_self v _
  have hP6_spec : ∀ C ∈ P6, IsEvenCliqueComp G C 6 ∧ ∀ v ∈ C, v ∈ U6 ∧ cl v = C := by
    intro C hC; obtain ⟨x, hx, rfl⟩ := mem_image.mp hC
    obtain ⟨hxE, hx5⟩ := mem_filter.mp hx
    have hKx := hK6 x hxE hx5
    refine ⟨hKx, fun v hv => ?_⟩
    obtain ⟨hvE, hEq, _⟩ := hKx.2 v hv
    have hv5 : (evenNbr G v).card = 5 := by
      have h1 := congrArg Finset.card hEq
      rw [card_insert_of_notMem (fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl), hKx.1] at h1; omega
    exact ⟨mem_filter.mpr ⟨hvE, hv5⟩, hEq⟩
  have hQ7_spec : ∀ C ∈ Q7, IsEvenCliqueComp G C 7 ∧ ∀ v ∈ C, v ∈ U7 ∧ cl v = C := by
    intro C hC; obtain ⟨x, hx, rfl⟩ := mem_image.mp hC
    obtain ⟨hxE, hx6⟩ := mem_filter.mp hx
    have hKx := hK7 x hxE hx6
    refine ⟨hKx, fun v hv => ?_⟩
    obtain ⟨hvE, hEq, _⟩ := hKx.2 v hv
    have hv6 : (evenNbr G v).card = 6 := by
      have h1 := congrArg Finset.card hEq
      rw [card_insert_of_notMem (fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl), hKx.1] at h1; omega
    exact ⟨mem_filter.mpr ⟨hvE, hv6⟩, hEq⟩
  have hdisj_PQ : Disjoint P6 Q7 := Finset.disjoint_left.mpr fun C h6 h7 => by
    have := (hP6_spec C h6).1.1; have := (hQ7_spec C h7).1.1; omega
  have hpair_disj : ∀ C1 ∈ P6 ∪ Q7, ∀ C2 ∈ P6 ∪ Q7, C1 ≠ C2 → Disjoint C1 C2 := by
    intro C1 h1 C2 h2 hne
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have hEq1 : cl v = C1 := by rcases mem_union.mp h1 with h | h; exact ((hP6_spec C1 h).2 v hv1).2; exact ((hQ7_spec C1 h).2 v hv1).2
    have hEq2 : cl v = C2 := by rcases mem_union.mp h2 with h | h; exact ((hP6_spec C2 h).2 v hv2).2; exact ((hQ7_spec C2 h).2 v hv2).2
    exact hne (hEq1.symm.trans hEq2)
  have hdisj_U67 : Disjoint U6 U7 := Finset.disjoint_left.mpr fun v h6 h7 => by
    have := (mem_filter.mp h6).2; have := (mem_filter.mp h7).2; omega
  have hU6_biU : P6.biUnion (fun C => C) = U6 := by
    ext v; simp only [mem_biUnion]; constructor
    · rintro ⟨C, hC, hv⟩; exact ((hP6_spec C hC).2 v hv).1
    · intro hv; exact ⟨cl v, mem_image.mpr ⟨v, hv, rfl⟩, hcl_self v⟩
  have hU7_biU : Q7.biUnion (fun C => C) = U7 := by
    ext v; simp only [mem_biUnion]; constructor
    · rintro ⟨C, hC, hv⟩; exact ((hQ7_spec C hC).2 v hv).1
    · intro hv; exact ⟨cl v, mem_image.mpr ⟨v, hv, rfl⟩, hcl_self v⟩
  have hU6_card : U6.card = 6 * P6.card := by
    rw [← hU6_biU, Finset.card_biUnion (fun C1 h1 C2 h2 hne => hpair_disj C1 (mem_union_left _ h1) C2 (mem_union_left _ h2) hne)]
    calc ∑ C ∈ P6, C.card = ∑ _C ∈ P6, 6 := Finset.sum_congr rfl fun C hC => (hP6_spec C hC).1.1
      _ = 6 * P6.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hU7_card : U7.card = 7 * Q7.card := by
    rw [← hU7_biU, Finset.card_biUnion (fun C1 h1 C2 h2 hne => hpair_disj C1 (mem_union_right _ h1) C2 (mem_union_right _ h2) hne)]
    calc ∑ C ∈ Q7, C.card = ∑ _C ∈ Q7, 7 := Finset.sum_congr rfl fun C hC => (hQ7_spec C hC).1.1
      _ = 7 * Q7.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcount_n : OddVertexCount G + 6 * P6.card + 7 * Q7.card ≤ NonIsolatedCount G := by
    let O := (Finset.univ : Finset V).filter fun v => (nbr G v).card % 2 = 1
    have hdisj_OU : Disjoint O (U6 ∪ U7) := Finset.disjoint_left.mpr fun v hvO hvU => by
      have hodd := (mem_filter.mp hvO).2
      have hev : (nbr G v).card % 2 = 0 := by rcases mem_union.mp hvU with h | h <;> exact (mem_evenActive_iff_bs.mp (mem_filter.mp h).1).2
      omega
    have hsub : O ∪ (U6 ∪ U7) ⊆ active G := fun v hv => by
      rcases mem_union.mp hv with hvO | hvU
      · exact mem_filter.mpr ⟨mem_univ v, by have := (mem_filter.mp hvO).2; omega⟩
      · rcases mem_union.mp hvU with h | h <;> exact mem_filter.mpr ⟨mem_univ v, (mem_evenActive_iff_bs.mp (mem_filter.mp h).1).1⟩
    have hc := card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_OU, Finset.card_union_of_disjoint hdisj_U67, hU6_card, hU7_card] at hc
    change O.card + 6 * P6.card + 7 * Q7.card ≤ (active G).card; omega
  -- ALL `K_6` and `K_7` components simultaneously form a separated packing of weight `2 * P6.card + Q7.card`!
  have hpack_PQ : IsSepCliquePacking G (P6 ∪ Q7) := by
    intro C1 h1 C2 h2 hne
    have hC12 : Disjoint C1 C2 := hpair_disj C1 h1 C2 h2 hne
    have hC_info : ∀ C ∈ P6 ∪ Q7, ∀ v ∈ C, v ∈ evenActive G ∧ ((evenNbr G v).card = 5 ∨ (evenNbr G v).card = 6) ∧ cl v = C := by
      intro C hC v hv
      rcases mem_union.mp hC with h6 | h7
      · have hp := (hP6_spec C h6).2 v hv; exact ⟨(mem_filter.mp hp.1).1, Or.inl (mem_filter.mp hp.1).2, hp.2⟩
      · have hp := (hQ7_spec C h7).2 v hv; exact ⟨(mem_filter.mp hp.1).1, Or.inr (mem_filter.mp hp.1).2, hp.2⟩
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    rcases mem_closedNbr.mp hu1 with huC1 | ⟨a, haC1, hGau⟩
    · rcases mem_closedNbr.mp hu2 with huC2 | ⟨b, hbC2, hGbu⟩
      · exact Finset.disjoint_left.mp hC12 huC1 huC2
      · have huE := (hC_info C1 h1 u huC1).1
        have hclb := (hC_info C2 h2 b hbC2).2.2
        have huC2 : u ∈ C2 := hclb ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hGbu, huE⟩)
        exact Finset.disjoint_left.mp hC12 huC1 huC2
    · rcases mem_closedNbr.mp hu2 with huC2 | ⟨b, hbC2, hGbu⟩
      · have huE := (hC_info C2 h2 u huC2).1
        have hcla := (hC_info C1 h1 a haC1).2.2
        have huC1 : u ∈ C1 := hcla ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hGau, huE⟩)
        exact Finset.disjoint_left.mp hC12 huC1 huC2
      · by_cases huE : u ∈ evenActive G
        · have huC1 : u ∈ C1 := (hC_info C1 h1 a haC1).2.2 ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hGau, huE⟩)
          have huC2 : u ∈ C2 := (hC_info C2 h2 b hbC2).2.2 ▸ mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hGbu, huE⟩)
          exact Finset.disjoint_left.mp hC12 huC1 huC2
        · have hu_odd : (nbr G u).card % 2 = 1 := by
            have hpos : 0 < (nbr G u).card := card_pos.mpr ⟨a, (mem_nbr G).mpr hGau.symm⟩
            by_contra hne'; exact huE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
          have ha_i := hC_info C1 h1 a haC1; have hb_i := hC_info C2 h2 b hbC2
          exact hno_shared_67 a ha_i.1 b hb_i.1 ha_i.2.1 hb_i.2.1 (by change Disjoint (cl a) (cl b); rw [ha_i.2.2, hb_i.2.2]; exact hC12) u hu_odd ⟨hGau, hGbu⟩
  have hP6_wt : ∀ C ∈ P6, sepCliqueWeight G C = 2 := fun C hC => by
    have hCs := hP6_spec C hC
    have hclq6 : IsEvenClique5_8 G C 6 := ⟨hCs.1.1, fun v hv => (hCs.1.2 v hv).1, fun a ha b hb hab => by
      have hEq := (hCs.1.2 a ha).2.1; rw [← hEq] at hb
      rcases mem_insert.mp hb with h | h; exact (hab h.symm).elim; exact (mem_evenNbr_iff_bs.mp h).1⟩
    have h10 : ∀ v ∈ C, 10 ≤ (nbr G v).card := fun v hv => hdeg5 v (mem_filter.mp (hCs.2 v hv).1).1 (mem_filter.mp (hCs.2 v hv).1).2
    unfold sepCliqueWeight; rw [if_pos ⟨hclq6, h10⟩]
  have hQ7_wt : ∀ C ∈ Q7, sepCliqueWeight G C = 1 := fun C hC => by
    have hCs := hQ7_spec C hC
    have hclq7 : IsEvenClique5_8 G C 7 := ⟨hCs.1.1, fun v hv => (hCs.1.2 v hv).1, fun a ha b hb hab => by
      have hEq := (hCs.1.2 a ha).2.1; rw [← hEq] at hb
      rcases mem_insert.mp hb with h | h; exact (hab h.symm).elim; exact (mem_evenNbr_iff_bs.mp h).1⟩
    have hnot6 : ¬ (IsEvenClique5_8 G C 6 ∧ ∀ v ∈ C, 10 ≤ (nbr G v).card) := fun h => by have := h.1.1; have := hCs.1.1; omega
    have h10 : ∀ v ∈ C, 10 ≤ (nbr G v).card := fun v hv => hdeg6 v (mem_filter.mp (hCs.2 v hv).1).1 (mem_filter.mp (hCs.2 v hv).1).2
    unfold sepCliqueWeight; rw [if_neg hnot6, if_pos ⟨hclq7, h10⟩]
  have hW_ge : 2 * P6.card + Q7.card ≤ maxSepPackingWeight G := by
    calc 2 * P6.card + Q7.card
        = (∑ C ∈ P6, sepCliqueWeight G C) + ∑ C ∈ Q7, sepCliqueWeight G C := by
            congr 1
            · rw [Finset.sum_congr rfl hP6_wt, Finset.sum_const, smul_eq_mul, mul_comm]
            · rw [Finset.sum_congr rfl hQ7_wt, Finset.sum_const, smul_eq_mul, mul_one]
      _ = sepPackingWeight G (P6 ∪ Q7) := (Finset.sum_union hdisj_PQ).symm
      _ ≤ maxSepPackingWeight G := sepPackingWeight_le_max hpack_PQ
  -- Delete one even-star per `K_6`/`K_7` component, apply `botler_sambinelli_components`, restore via `star_batch7_lift`!
  have hPQ_ne : ∀ C ∈ P6 ∪ Q7, C.Nonempty := fun C hC => Finset.card_pos.mp (by
    rcases mem_union.mp hC with h | h; rw [(hP6_spec C h).1.1]; omega; rw [(hQ7_spec C h).1.1]; omega)
  let R : Finset V := (P6 ∪ Q7).attach.image fun C => (hPQ_ne C.1 C.2).choose
  have hR_mem : ∀ r ∈ R, r ∈ U6 ∪ U7 ∧ cl r ∈ P6 ∪ Q7 := by
    intro r hr; obtain ⟨⟨C, hC⟩, _, rfl⟩ := mem_image.mp hr
    have hrC : (hPQ_ne C hC).choose ∈ C := (hPQ_ne C hC).choose_spec
    rcases mem_union.mp hC with h | h
    · have hp := (hP6_spec C h).2 _ hrC; exact ⟨mem_union_left _ hp.1, hp.2.symm ▸ mem_union_left _ h⟩
    · have hp := (hQ7_spec C h).2 _ hrC; exact ⟨mem_union_right _ hp.1, hp.2.symm ▸ mem_union_right _ h⟩
  have hR_card : R.card = P6.card + Q7.card := by
    have hinj : Set.InjOn (fun C : {C // C ∈ P6 ∪ Q7} => (hPQ_ne C.1 C.2).choose) ((P6 ∪ Q7).attach : Set _) := by
      intro C1 _ C2 _ hEq
      have h1 : (hPQ_ne C1.1 C1.2).choose ∈ C1.1 := (hPQ_ne C1.1 C1.2).choose_spec
      have h2 : (hPQ_ne C1.1 C1.2).choose ∈ C2.1 := by dsimp only at hEq; rw [hEq]; exact (hPQ_ne C2.1 C2.2).choose_spec
      by_contra hne; exact Finset.disjoint_left.mp (hpair_disj C1.1 C1.2 C2.1 C2.2 (fun h => hne (Subtype.ext h))) h1 h2
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach, Finset.card_union_of_disjoint hdisj_PQ]
  have hR_disj : ∀ r1 ∈ R, ∀ r2 ∈ R, r1 ≠ r2 → Disjoint (cl r1) (cl r2) := by
    intro r1 h1 r2 h2 hne
    obtain ⟨⟨C1, hC1⟩, _, rfl⟩ := mem_image.mp h1; obtain ⟨⟨C2, hC2⟩, _, rfl⟩ := mem_image.mp h2
    have hcl1 : cl (hPQ_ne C1 hC1).choose = C1 := by
      rcases mem_union.mp hC1 with h | h; exact ((hP6_spec C1 h).2 _ (hPQ_ne C1 hC1).choose_spec).2; exact ((hQ7_spec C1 h).2 _ (hPQ_ne C1 hC1).choose_spec).2
    have hcl2 : cl (hPQ_ne C2 hC2).choose = C2 := by
      rcases mem_union.mp hC2 with h | h; exact ((hP6_spec C2 h).2 _ (hPQ_ne C2 hC2).choose_spec).2; exact ((hQ7_spec C2 h).2 _ (hPQ_ne C2 hC2).choose_spec).2
    rw [hcl1, hcl2]; exact hpair_disj C1 hC1 C2 hC2 (fun h => hne (by subst h; rfl))
  have hR_hits : ∀ v ∈ U6 ∪ U7, ∃! r ∈ R, v ∈ cl r := by
    intro v hv
    have hCv : cl v ∈ P6 ∪ Q7 := by rcases mem_union.mp hv with h | h; exact mem_union_left _ (mem_image.mpr ⟨v, h, rfl⟩); exact mem_union_right _ (mem_image.mpr ⟨v, h, rfl⟩)
    let r0 := (hPQ_ne (cl v) hCv).choose
    have hr0R : r0 ∈ R := mem_image.mpr ⟨⟨cl v, hCv⟩, mem_attach _ _, rfl⟩
    have hr0_in : r0 ∈ cl v := (hPQ_ne (cl v) hCv).choose_spec
    have hcl_r0 : cl r0 = cl v := by
      rcases mem_union.mp hCv with h | h; exact ((hP6_spec (cl v) h).2 r0 hr0_in).2; exact ((hQ7_spec (cl v) h).2 r0 hr0_in).2
    refine ⟨r0, ⟨hr0R, hcl_r0 ▸ hcl_self v⟩, fun r ⟨hrR, hvr⟩ => ?_⟩
    by_contra hne; exact Finset.disjoint_left.mp (hR_disj r hrR r0 hr0R hne) hvr (hcl_r0 ▸ hcl_self v)
  let HS : Finset V → SimpleGraph V := fun S => deleteEdges G {e | ∃ r ∈ S, ∃ z ∈ evenNbr G r, e = s(r, z)}
  have hHS_sub : ∀ S : Finset V, HS S ≤ G := fun S _ _ h => h.1
  have hHS_step : ∀ (S : Finset V) (r : V), HS (insert r S) = deleteStar (HS S) r (evenNbr G r) := by
    intro S r; ext u v; simp only [HS, deleteStar, deleteEdges, Set.mem_ofPred_eq, mem_insert]; constructor
    · rintro ⟨hG, hno⟩; exact ⟨⟨hG, fun ⟨r', hr'S, z, hz, hEq⟩ => hno ⟨r', Or.inr hr'S, z, hz, hEq⟩⟩, fun ⟨z, hz, hEq⟩ => hno ⟨r, Or.inl rfl, z, hz, hEq⟩⟩
    · rintro ⟨⟨hG, hno1⟩, hno2⟩; refine ⟨hG, ?_⟩; rintro ⟨r', rfl | hr'S, z, hz, hEq⟩; exact hno2 ⟨z, hz, hEq⟩; exact hno1 ⟨r', hr'S, z, hz, hEq⟩
  have hHS_untouched : ∀ {S : Finset V}, S ⊆ R → ∀ v : V, (∀ r ∈ S, v ∉ cl r) → nbr (HS S) v = nbr G v := by
    intro S _ v hv_out; ext w; simp only [mem_nbr, HS, deleteEdges, Set.mem_ofPred_eq]
    refine ⟨fun h => h.1, fun hG => ⟨hG, ?_⟩⟩
    rintro ⟨r, hrS, z, hz, hEq⟩; rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨hvr, _⟩ | ⟨hvz, _⟩; exact hv_out r hrS (hvr ▸ hcl_self r); exact hv_out r hrS (hvz ▸ mem_insert_of_mem hz)
  have hHS_lift : ∀ S : Finset V, S ⊆ R → Lift (HS S) G S.card := by
    intro S; induction S using Finset.induction with
    | empty => intro _; have h0 : HS ∅ = G := by ext u v; simp [HS, deleteEdges]
               rw [h0, card_empty]; intro P hP; exact ⟨P, hP, by omega⟩
    | @insert r S hrS ih =>
      intro hsub
      have hrR : r ∈ R := hsub (mem_insert_self r S); have hSR : S ⊆ R := (subset_insert r S).trans hsub
      have hr_out : ∀ r' ∈ S, r ∉ cl r' := fun r' hr' h => Finset.disjoint_left.mp (hR_disj r hrR r' (hSR hr') (fun h' => hrS (h' ▸ hr'))) (hcl_self r) h
      have hz_out : ∀ z ∈ evenNbr G r, ∀ r' ∈ S, z ∉ cl r' := fun z hz r' hr' h => Finset.disjoint_left.mp (hR_disj r hrR r' (hSR hr') (fun h' => hrS (h' ▸ hr'))) (mem_insert_of_mem hz) h
      have hZsub : evenNbr G r ⊆ nbr (HS S) r := by rw [hHS_untouched hSR r hr_out]; exact filter_subset _ _
      have hZeven : ∀ z ∈ evenNbr G r, 0 < (nbr (HS S) z).card ∧ (nbr (HS S) z).card % 2 = 0 := fun z hz => by
        rw [hHS_untouched hSR z (hz_out z hz)]; exact mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp hz).2
      have hXodd : ∀ y ∈ nbr (HS S) r, y ∉ evenNbr G r → (nbr (HS S) y).card % 2 = 1 := fun y hy hyZ => by
        rw [hHS_untouched hSR r hr_out] at hy
        have hGry : G.Adj r y := (mem_nbr G).mp hy
        have hy_odd : (nbr G y).card % 2 = 1 := by
          have hpos : 0 < (nbr G y).card := card_pos.mpr ⟨r, (mem_nbr G).mpr hGry.symm⟩
          by_contra hne; exact hyZ (mem_evenNbr_iff_bs.mpr ⟨hGry, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
        have hy_out : ∀ r' ∈ S, y ∉ cl r' := fun r' hr' h => by
          have hyE : y ∈ evenActive G := by
            rcases mem_union.mp (hR_mem r' (hSR hr')).2 with h6 | h7; exact ((hP6_spec _ h6).1.2 y h).1; exact ((hQ7_spec _ h7).1.2 y h).1
          have := (mem_evenActive_iff_bs.mp hyE).2; omega
        rw [hHS_untouched hSR y hy_out]; exact hy_odd
      have hcost1 : ((evenNbr G r).card / 2 + 6) / 7 = 1 := by
        rcases mem_union.mp (hR_mem r hrR).1 with h6 | h7; rw [(mem_filter.mp h6).2]; rw [(mem_filter.mp h7).2]
      have hstep : Lift (HS (insert r S)) (HS S) 1 := by rw [hHS_step S r, ← hcost1]; exact star_batch7_lift hZsub hZeven hXodd
      rw [card_insert_of_notMem hrS]; intro P0 hP0
      obtain ⟨P1, hP1, hlen1⟩ := hstep P0 hP0; obtain ⟨P2, hP2, hlen2⟩ := ih hSR P1 hP1; exact ⟨P2, hP2, by omega⟩
  let H := HS R
  have hdegH_out : ∀ v : V, v ∉ U6 ∪ U7 → nbr H v = nbr G v := fun v hv =>
    hHS_untouched Subset.rfl v fun r hr hv_cl => by
      rcases mem_union.mp (hR_mem r hr).2 with h6 | h7
      · exact hv (mem_union_left _ ((hP6_spec _ h6).2 v hv_cl).1)
      · exact hv (mem_union_right _ ((hQ7_spec _ h7).2 v hv_cl).1)
  have hdegH_rep : ∀ r ∈ R, nbr H r = nbr G r \ evenNbr G r := fun r hr => by
    have hr_out : ∀ r' ∈ R.erase r, r ∉ cl r' := fun r' hr' h =>
      Finset.disjoint_left.mp (hR_disj r hr r' (mem_of_mem_erase hr') (mem_erase.mp hr').1.symm) (hcl_self r) h
    have hH_eq : H = deleteStar (HS (R.erase r)) r (evenNbr G r) := by dsimp only [H]; rw [← hHS_step, Finset.insert_erase hr]
    ext w; simp only [hH_eq, mem_nbr, mem_sdiff, deleteStar, deleteEdges, Set.mem_ofPred_eq]
    have hw_iff : (HS (R.erase r)).Adj r w ↔ G.Adj r w := by simpa [mem_nbr] using congrArg (fun s => w ∈ s) (hHS_untouched (erase_subset r R) r hr_out)
    rw [hw_iff]; constructor
    · rintro ⟨hG, hno⟩; exact ⟨hG, fun hwZ => hno ⟨w, hwZ, rfl⟩⟩
    · rintro ⟨hG, hwZ⟩; refine ⟨hG, ?_⟩; rintro ⟨z, hz, hEq⟩; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩; exact hwZ hz; exact hG.ne h2.symm
  have hdegH_nonrep : ∀ v ∈ U6 ∪ U7, v ∉ R → ∃ r ∈ R, v ∈ evenNbr G r ∧ nbr H v = (nbr G v).erase r := fun v hv hvR => by
    obtain ⟨r, ⟨hrR, hvr⟩, _⟩ := hR_hits v hv
    have hvr_ne : v ≠ r := fun h => hvR (h ▸ hrR)
    have hv_in_Z : v ∈ evenNbr G r := by
      change v ∈ insert r (evenNbr G r) at hvr; rcases mem_insert.mp hvr with h | h; exact (hvr_ne h).elim; exact h
    have hv_out : ∀ r' ∈ R.erase r, v ∉ cl r' := fun r' hr' h =>
      Finset.disjoint_left.mp (hR_disj r hrR r' (mem_of_mem_erase hr') (mem_erase.mp hr').1.symm) hvr h
    have hH_eq : H = deleteStar (HS (R.erase r)) r (evenNbr G r) := by dsimp only [H]; rw [← hHS_step, Finset.insert_erase hrR]
    refine ⟨r, hrR, hv_in_Z, ?_⟩
    ext w; simp only [hH_eq, mem_nbr, mem_erase, deleteStar, deleteEdges, Set.mem_ofPred_eq]
    have hw_iff : (HS (R.erase r)).Adj v w ↔ G.Adj v w := by simpa [mem_nbr] using congrArg (fun s => w ∈ s) (hHS_untouched (erase_subset r R) v hv_out)
    rw [hw_iff]; constructor
    · rintro ⟨hG, hno⟩; exact ⟨fun hwr => hno ⟨v, hv_in_Z, by rw [hwr, Sym2.eq_swap]⟩, hG⟩
    · rintro ⟨hwr, hG⟩; refine ⟨hG, ?_⟩; rintro ⟨z, _, hEq⟩; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hvr_ne h1; exact hwr h2
  have hrep_evenNbr_empty : ∀ r ∈ R, evenNbr H r = ∅ := fun r hr => by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hrw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
    have hw_mem := (mem_nbr H).mpr hrw; rw [hdegH_rep r hr] at hw_mem
    obtain ⟨hw_n, hw_notZ⟩ := mem_sdiff.mp hw_mem
    have hGrw : G.Adj r w := (mem_nbr G).mp hw_n
    have hw_oddG : (nbr G w).card % 2 = 1 := by
      have hpos : 0 < (nbr G w).card := card_pos.mpr ⟨r, (mem_nbr G).mpr hGrw.symm⟩
      by_contra hne; exact hw_notZ (mem_evenNbr_iff_bs.mpr ⟨hGrw, mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩⟩)
    have hw_notU : w ∉ U6 ∪ U7 := fun h => by
      have hvE : w ∈ evenActive G := by rcases mem_union.mp h with h1 | h1 <;> exact (mem_filter.mp h1).1
      have := (mem_evenActive_iff_bs.mp hvE).2; omega
    have hwH := (mem_evenActive_iff_bs.mp hwE).2; rw [hdegH_out w hw_notU] at hwH; omega
  have hnonrep_not_evenH : ∀ v ∈ U6 ∪ U7, v ∉ R → v ∉ evenActive H := fun v hv hvR hvEH => by
    obtain ⟨r, _, hvr, hnbr⟩ := hdegH_nonrep v hv hvR
    have hvEG : v ∈ evenActive G := by rcases mem_union.mp hv with h | h <;> exact (mem_filter.mp h).1
    have hcard : (nbr H v).card = (nbr G v).card - 1 := by rw [hnbr, card_erase_of_mem ((mem_nbr G).mpr (mem_evenNbr_iff_bs.mp hvr).1.symm)]
    have := (mem_evenActive_iff_bs.mp hvEG).2; have := (mem_evenActive_iff_bs.mp hvEG).1
    have := (mem_evenActive_iff_bs.mp hvEH).2; omega
  have hsubH : SubcubicEven H := by
    intro v hvEH
    by_cases hvR : v ∈ R
    · rw [hrep_evenNbr_empty v hvR, card_empty]; omega
    · have hv_notU : v ∉ U6 ∪ U7 := fun h => hnonrep_not_evenH v h hvR hvEH
      have hvEG : v ∈ evenActive G := by rw [mem_evenActive_iff_bs, ← hdegH_out v hv_notU]; exact mem_evenActive_iff_bs.mp hvEH
      have hsub_nbr : evenNbr H v ⊆ evenNbr G v := fun w hw => by
        obtain ⟨hvwH, hwEH⟩ := mem_evenNbr_iff_bs.mp hw
        by_cases hwU : w ∈ U6 ∪ U7
        · have hwR : w ∈ R := by by_contra h; exact hnonrep_not_evenH w hwU h hwEH
          have hv_in_w : v ∈ evenNbr H w := mem_evenNbr_iff_bs.mpr ⟨hvwH.symm, hvEH⟩
          rw [hrep_evenNbr_empty w hwR] at hv_in_w; exact (notMem_empty v hv_in_w).elim
        · exact mem_evenNbr_iff_bs.mpr ⟨(hHS_sub R) hvwH, by rw [mem_evenActive_iff_bs, ← hdegH_out w hwU]; exact mem_evenActive_iff_bs.mp hwEH⟩
      have hkv_le6 := hmax6_ev v hvEG; have hne4 := hno4 v hvEG
      have hne5 : (evenNbr G v).card ≠ 5 := fun h => hv_notU (mem_union_left _ (mem_filter.mpr ⟨hvEG, h⟩))
      have hne6 : (evenNbr G v).card ≠ 6 := fun h => hv_notU (mem_union_right _ (mem_filter.mpr ⟨hvEG, h⟩))
      have := card_le_card hsub_nbr; omega
  have hnoSET_H : NoSETComp H := by
    intro v0 hv0 hSET
    let C := compOf H v0; let HC := restrictGraph H C
    have hC_act : active HC = C := active_restrictGraph_compOf hv0
    have hE_HC_out : ∀ a ∈ evenActive HC, a ∈ evenActive G ∧ a ∉ U6 ∪ U7 := by
      intro a ha
      have haC : a ∈ C := by rw [← hC_act]; exact mem_filter.mpr ⟨mem_univ a, (mem_evenActive_iff_bs.mp ha).1⟩
      have haEH : a ∈ evenActive H := by rw [mem_evenActive_iff_bs, ← nbr_restrictGraph_compOf_mem haC]; exact mem_evenActive_iff_bs.mp ha
      have ha_ev2 : 2 ≤ (evenNbr H a).card := (isSET_two_evenNbr_of_active hSET (hC_act.symm ▸ haC)).trans (card_le_card fun w hw => by
        obtain ⟨haw, hwE⟩ := mem_evenNbr_iff_bs.mp hw
        exact mem_evenNbr_iff_bs.mpr ⟨haw.1, by rw [mem_evenActive_iff_bs, ← nbr_restrictGraph_compOf_mem haw.2.2]; exact mem_evenActive_iff_bs.mp hwE⟩)
      have ha_notR : a ∉ R := fun h => by rw [hrep_evenNbr_empty a h, card_empty] at ha_ev2; omega
      have ha_notU : a ∉ U6 ∪ U7 := fun h => hnonrep_not_evenH a h ha_notR haEH
      exact ⟨by rw [mem_evenActive_iff_bs, ← hdegH_out a ha_notU]; exact mem_evenActive_iff_bs.mp haEH, ha_notU⟩
    have hC_disj : ∀ u ∈ C, u ∉ U6 ∪ U7 := by
      intro u huC huU
      have hu_ev2 : 2 ≤ (evenNbr HC u).card := isSET_two_evenNbr_of_active hSET (hC_act.symm ▸ huC)
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (evenNbr HC u).card)
      obtain ⟨hua, haE_HC⟩ := mem_evenNbr_iff_bs.mp ha
      obtain ⟨haEG, ha_notU⟩ := hE_HC_out a haE_HC
      have ha_in_cl : a ∈ cl u := mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨(hHS_sub R) hua.1, haEG⟩)
      rcases mem_union.mp huU with hu6 | hu7
      · exact ha_notU (mem_union_left _ ((hP6_spec (cl u) (mem_image.mpr ⟨u, hu6, rfl⟩)).2 a ha_in_cl).1)
      · exact ha_notU (mem_union_right _ ((hQ7_spec (cl u) (mem_image.mpr ⟨u, hu7, rfl⟩)).2 a ha_in_cl).1)
    have hC_closed_G : ∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C := fun u huC w huwG => by
      have huwH : H.Adj u w := by simpa [mem_nbr] using (congrArg (fun s => w ∈ s) (hdegH_out u (hC_disj u huC))).mpr ((mem_nbr G).mpr huwG)
      exact compOf_closed huC huwH
    have hv0_C : v0 ∈ C := mem_compOf_iff.mpr (Reachable.refl v0)
    have hv0_actG : v0 ∈ active G := by obtain ⟨w, hw⟩ := (mem_active_iff H).mp hv0; exact (mem_active_iff G).mpr ⟨w, (hHS_sub R) hw⟩
    have hactG_sub_C : active G ⊆ C := fun w hw => by obtain ⟨W⟩ := hconn v0 hv0_actG w hw; exact walk_stays_in_closed_5_8 hC_closed_G W hv0_C
    have hHC_eq_G : HC = G := by
      ext u w; constructor; exact fun h => (hHS_sub R) h.1
      intro hG; have huC := hactG_sub_C ((mem_active_iff G).mpr ⟨w, hG⟩); have hwC := hactG_sub_C ((mem_active_iff G).mpr ⟨u, hG.symm⟩)
      have huwH : H.Adj u w := by simpa [mem_nbr] using (congrArg (fun s => w ∈ s) (hdegH_out u (hC_disj u huC))).mpr ((mem_nbr G).mpr hG)
      exact ⟨huwH, huC, hwC⟩
    exact hnoSET (hHC_eq_G ▸ hSET)
  obtain ⟨P0, hP0, hP0_len⟩ := botler_sambinelli_components H hsubH hnoSET_H
  obtain ⟨P, hP, hPlen⟩ := hHS_lift R Subset.rfl P0 hP0
  have hnH_le : NonIsolatedCount H ≤ NonIsolatedCount G := card_le_card fun v hv => by
    obtain ⟨w, hw⟩ := (mem_active_iff H).mp hv; exact (mem_active_iff G).mpr ⟨w, (hHS_sub R) hw⟩
  refine ⟨P, hP, ?_⟩
  rw [hR_card] at hPlen
  omega

private def BoundSepAt (s e : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    scoreLambda5_8 G = s → edgeCount G = e →
    ∃ P : List (List V), PathDecomposition G P ∧ 8 * P.length ≤ scoreLambda5_8 G

private lemma star_even_le_ge7_5_8 {d k : ℕ} (hk7 : 7 ≤ k) (hkle : k ≤ d) :
    8 * (((k / 2 + 6) / 7 : ℕ) : ℤ) ≤ xStarDelta5_8 d k + (k : ℤ) ∧
    0 < xStarDelta5_8 d k + (k : ℤ) := by
  unfold xStarDelta5_8
  by_cases heq : d = k
  · subst heq; rw [if_pos rfl]; constructor <;> omega
  · rw [if_neg heq]
    by_cases hk : k % 2 = 1
    · rw [if_pos hk]; constructor <;> omega
    · rw [if_neg hk]; constructor <;> omega

private lemma bound_sep_lex : ∀ s e : ℕ, BoundSepAt.{u} s e := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ihs =>
    intro e
    induction e using Nat.strongRecOn with
    | ind e ihe =>
      intro V _ G hs he
      have apply_red : ReductionLambda5_8 G →
          ∃ P : List (List V), PathDecomposition G P ∧ 8 * P.length ≤ scoreLambda5_8 G := by
        rintro ⟨W, _, H, b, hprog, hdrop, hlift⟩
        have hH : ∃ P0 : List (List W), PathDecomposition H P0 ∧ 8 * P0.length ≤ scoreLambda5_8 H := by
          rcases hprog with hlt | ⟨heq_s, he_lt⟩
          · exact ihs (scoreLambda5_8 H) (hs ▸ hlt) (edgeCount H) W H rfl rfl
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
      · obtain ⟨G1, G2, he1, he2, hsum_s, hjoin⟩ := split_nonconnected_lambda5_8 hconn
        have h1 : ∃ P1 : List (List V), PathDecomposition G1 P1 ∧ 8 * P1.length ≤ scoreLambda5_8 G1 := by
          by_cases hlt : scoreLambda5_8 G1 < scoreLambda5_8 G
          · exact ihs (scoreLambda5_8 G1) (hs ▸ hlt) (edgeCount G1) V G1 rfl rfl
          · exact ihe (edgeCount G1) (he ▸ he1) V G1 (by omega) rfl
        have h2 : ∃ P2 : List (List V), PathDecomposition G2 P2 ∧ 8 * P2.length ≤ scoreLambda5_8 G2 := by
          by_cases hlt : scoreLambda5_8 G2 < scoreLambda5_8 G
          · exact ihs (scoreLambda5_8 G2) (hs ▸ hlt) (edgeCount G2) V G2 rfl rfl
          · exact ihe (edgeCount G2) (he ▸ he2) V G2 (by omega) rfl
        obtain ⟨P1, hP1, hb1⟩ := h1; obtain ⟨P2, hP2, hb2⟩ := h2
        refine ⟨P1 ++ P2, hjoin P1 P2 hP1 hP2, ?_⟩
        rw [List.length_append]; omega
      -- 2. SET graph.
      by_cases hSET : IsSET G
      · obtain ⟨P, hP, hb⟩ := isSET_bound_lambda5_8 hSET
        have := scoreLambda5_8_add G; exact ⟨P, hP, by omega⟩
      -- 3. Even SET cut (`P1/P2/P5`, `d <= 5`, or `A3` `d >= 7`).
      by_cases hexCut : ∃ W : Finset V, IsEvenSETCut5_8 G W
      · obtain ⟨W, hW⟩ := hexCut
        exact apply_red (red_sep_even_set_cut hconn hSET hW)
      have hnocut : NoEvenSETCut5_8 G := fun W hW => hexCut ⟨W, hW⟩
      -- 4. Even vertex with `k >= 7`: even star deletion!
      by_cases hex7 : ∃ x ∈ evenActive G, 7 ≤ (evenNbr G x).card
      · obtain ⟨x, hxE, hx7⟩ := hex7
        have hle : (evenNbr G x).card ≤ (nbr G x).card := card_le_card (filter_subset _ _)
        have hst := star_even_le_ge7_5_8 hx7 hle
        exact apply_red (red_sep_star_even hconn hSET hnocut hxE (by omega) hst.1 hst.2)
      push Not at hex7
      have hmax6_ev : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 6 := fun v hv => by have := hex7 v hv; omega
      -- 5. Even vertex with `k = 1`: even star deletion (`+2 > 0`, cost `0`)!
      by_cases hex1 : ∃ x ∈ evenActive G, (evenNbr G x).card = 1
      · obtain ⟨x, hxE, hx1⟩ := hex1
        have hev := (mem_evenActive_iff_bs.mp hxE).2
        have hne1 : (nbr G x).card ≠ 1 := by omega
        exact apply_red (red_sep_star_even hconn hSET hnocut hxE (by omega)
          (by rw [hx1]; unfold xStarDelta5_8; rw [if_neg hne1]; norm_num)
          (by rw [hx1]; unfold xStarDelta5_8; rw [if_neg hne1]; norm_num))
      push Not at hex1
      -- 6. Pure even vertex with `d = k = 4`: even star deletion (`+9 >= 8`, cost `1`)!
      by_cases hex44 : ∃ x ∈ evenActive G, (evenNbr G x).card = 4 ∧ (nbr G x).card = 4
      · obtain ⟨x, hxE, hx4, hd4⟩ := hex44
        exact apply_red (red_sep_star_even hconn hSET hnocut hxE (by omega)
          (by rw [hx4, hd4]; unfold xStarDelta5_8; norm_num)
          (by rw [hx4, hd4]; unfold xStarDelta5_8; norm_num))
      push Not at hex44
      have hno_pure4 : ∀ v ∈ evenActive G, (evenNbr G v).card = 4 → 6 ≤ (nbr G v).card := fun v hv hv4 => by
        have hle : 4 ≤ (nbr G v).card := hv4 ▸ card_le_card (filter_subset _ _)
        have hev := (mem_evenActive_iff_bs.mp hv).2; have hne4 := hex44 v hv hv4; omega
      -- 7. Pure even vertex with `d = k = 6`: even star deletion (`+11 >= 8`, cost `1`)!
      by_cases hex66 : ∃ x ∈ evenActive G, (evenNbr G x).card = 6 ∧ (nbr G x).card = 6
      · obtain ⟨x, hxE, hx6, hd6⟩ := hex66
        exact apply_red (red_sep_star_even hconn hSET hnocut hxE (by omega)
          (by rw [hx6, hd6]; unfold xStarDelta5_8; norm_num)
          (by rw [hx6, hd6]; unfold xStarDelta5_8; norm_num))
      push Not at hex66
      have hno_pure6 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → 8 ≤ (nbr G v).card := fun v hv hv6 => by
        have hle : 6 ≤ (nbr G v).card := hv6 ▸ card_le_card (filter_subset _ _)
        have hev := (mem_evenActive_iff_bs.mp hv).2; have hne6 := hex66 v hv hv6; omega
      -- 8. `R9`: adjacent even pair with `|D| >= 8`!
      by_cases hexR9 : ∃ u v : V, R9Pair G u v
      · obtain ⟨u, v, hR9⟩ := hexR9
        exact apply_red (red_sep_R9 hconn hSET hnocut hmax6_ev hR9)
      push Not at hexR9
      -- 9. `Split4`: adjacent `k = 6` pair with overlap `4`!
      by_cases hexSp4 : ∃ u v : V, u ∈ evenActive G ∧ v ∈ evenActive G ∧ G.Adj u v ∧
          (evenNbr G u).card = 6 ∧ (evenNbr G v).card = 6 ∧ (evenNbr G u ∩ evenNbr G v).card = 4
      · obtain ⟨u, v, huE, hvE, huv, hu6, hv6, hc4⟩ := hexSp4
        exact apply_red (red_sep_Split4 hconn hSET hnocut huE hvE huv hu6 hv6 hc4)
      push Not at hexSp4
      -- 10. 1-leaf `(F)` for `k = 6` (`f ∈ evenNbr G x`)!
      by_cases hex1L6 : ∃ x ∈ evenActive G, (evenNbr G x).card = 6 ∧ ∃ f ∈ evenNbr G x,
          CrossingTest G ((evenNbr G x).erase f) (fun z => ((evenNbr G z).erase x).erase f)
      · obtain ⟨x, hxE, hx6, f, hfA, hcross⟩ := hex1L6
        exact apply_red (red_sep_1leaf_F hconn hSET hnocut hxE (mem_evenNbr_iff_bs.mp hfA).2
          (by rw [card_erase_of_mem hfA, hx6]) (erase_subset f _)
          (mem_evenNbr_iff_bs.mp hfA).1.ne.symm (notMem_erase f _)
          (fun u hu => by by_cases huf : u = f; exact huf ▸ mem_insert_self _ _; exact mem_insert_of_mem (mem_erase.mpr ⟨huf, hu⟩))
          hcross)
      push Not at hex1L6
      have hK7 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → IsEvenCliqueComp G (insert v (evenNbr G v)) 7 :=
        fun v hv hv6 => six_degree_or_K7 hmax6_ev hexR9 hexSp4 hex1L6 hv hv6
      -- 11. Unaugmented `(F)` for `k = 5`!
      by_cases hexF : ∃ x ∈ evenActive G, (evenNbr G x).card = 5 ∧
          CrossingTest G (evenNbr G x) (fun z => (evenNbr G z).erase x)
      · obtain ⟨x, hxE, hx5, hcross⟩ := hexF
        exact apply_red (red_sep_F_unaug hconn hSET hnocut hxE hx5 hcross)
      push Not at hexF
      -- 12. 1-leaf outside `(F)` for `k = 5`!
      by_cases hex1L5 : ∃ x ∈ evenActive G, (evenNbr G x).card = 5 ∧
          ∃ f ∈ evenActive G, f ∉ insert x (evenNbr G x) ∧
          CrossingTest G (evenNbr G x) (fun z => ((evenNbr G z).erase x).erase f)
      · obtain ⟨x, hxE, hx5, f, hfE, hf_out, hcross⟩ := hex1L5
        exact apply_red (red_sep_1leaf_F hconn hSET hnocut hxE hfE hx5 Subset.rfl
          (fun h => hf_out (h.symm ▸ mem_insert_self x _))
          (fun h => hf_out (mem_insert_of_mem h)) (subset_insert f _) hcross)
      push Not at hex1L5
      -- 13. `H4TwoLeafConfig`!
      by_cases hexH4 : H4TwoLeafConfig G
      · exact apply_red (red_sep_h4_two_leaf hconn hSET hnocut hexH4)
      have hK6 : ∀ v ∈ evenActive G, (evenNbr G v).card = 5 → IsEvenCliqueComp G (insert v (evenNbr G v)) 6 :=
        fun v hv hv5 => five_degree_or_K6 hmax6_ev hK7 hex1 hexR9 hexF hex1L5 hexH4 hv hv5
      -- 14. `R10Config`!
      by_cases hexR10 : R10Config G
      · exact apply_red (red_sep_R10 hconn hSET hnocut hexR10)
      -- 15. `Deg4C23Config` (`c = 2` toggle or `c = 3` 1-leaf)!
      by_cases hexC23 : Deg4C23Config G
      · exact apply_red (red_sep_deg4_c23 hconn hSET hnocut hmax6_ev hK7 hK6 hexC23)
      -- 16. `Deg4ThreeCentreConfig`!
      by_cases hex3C : Deg4ThreeCentreConfig G
      · exact apply_red (red_sep_deg4_3centre hconn hSET hnocut hno_pure4 hmax6_ev hK7 hK6 hex3C)
      -- 17. `Deg4TwinConfig`!
      by_cases hexTwin : Deg4TwinConfig G
      · exact apply_red (red_sep_deg4_twin hconn hSET hnocut hmax6_ev hK7 hK6 hexTwin)
      have hno4 : ∀ v ∈ evenActive G, (evenNbr G v).card ≠ 4 := fun v hv hv4 =>
        four_degree_impossible hmax6_ev hK7 hK6 hexR10 hexC23 hex3C hexTwin hv hv4
      -- 18. UNIVERSAL SEPARATION FIRST: shared odd neighbor between ANY two disjoint `K_6`/`K_7` components!
      by_cases hexSh : ∃ a ∈ evenActive G, ∃ b ∈ evenActive G,
          ((evenNbr G a).card = 5 ∨ (evenNbr G a).card = 6) ∧
          ((evenNbr G b).card = 5 ∨ (evenNbr G b).card = 6) ∧
          Disjoint (insert a (evenNbr G a)) (insert b (evenNbr G b)) ∧
          ∃ u : V, (nbr G u).card % 2 = 1 ∧ G.Adj a u ∧ G.Adj b u
      · obtain ⟨a, haE, b, hbE, ha56, hb56, hdisj, u, hu_odd, hau, hbu⟩ := hexSh
        have hKa : IsEvenCliqueComp G (insert a (evenNbr G a)) ((evenNbr G a).card + 1) := by
          rcases ha56 with h | h; rw [h]; exact hK6 a haE h; rw [h]; exact hK7 a haE h
        have hKb : IsEvenCliqueComp G (insert b (evenNbr G b)) ((evenNbr G b).card + 1) := by
          rcases hb56 with h | h; rw [h]; exact hK6 b hbE h; rw [h]; exact hK7 b hbE h
        exact apply_red (red_sep_shared_odd_nbr_67 hconn hSET haE hbE ha56 hb56 hKa hKb hdisj
          hau hbu hu_odd (hno_pure6 a haE) (hno_pure6 b hbE))
      have hno_shared_67 : ∀ a ∈ evenActive G, ∀ b ∈ evenActive G,
          ((evenNbr G a).card = 5 ∨ (evenNbr G a).card = 6) →
          ((evenNbr G b).card = 5 ∨ (evenNbr G b).card = 6) →
          Disjoint (insert a (evenNbr G a)) (insert b (evenNbr G b)) →
          ∀ u : V, (nbr G u).card % 2 = 1 → ¬ (G.Adj a u ∧ G.Adj b u) :=
        fun a ha b hb ha56 hb56 hdisj u hu ⟨hau, hbu⟩ => hexSh ⟨a, ha, b, hb, ha56, hb56, hdisj, u, hu, hau, hbu⟩
      -- 19. `K_7 h_x = 2` (`k_x = 6, deg = 8`)!
      by_cases hex68 : ∃ x ∈ evenActive G, (evenNbr G x).card = 6 ∧ (nbr G x).card = 8
      · obtain ⟨x, hxE, hx6, hd8⟩ := hex68
        exact apply_red (red_sep_k7_hx2 hconn hSET hxE hx6 (hK7 x hxE hx6) hd8)
      push Not at hex68
      have hdeg6 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → 10 ≤ (nbr G v).card := fun v hv hv6 => by
        have hle : 6 ≤ (nbr G v).card := hv6 ▸ card_le_card (filter_subset _ _)
        have hev := (mem_evenActive_iff_bs.mp hv).2
        have h6 := hex66 v hv hv6; have h8 := hex68 v hv hv6; omega
      -- 20. `K_6 h_x = 1` (`k_x = 5, deg = 6`), using universal separation!
      by_cases hex56 : ∃ x ∈ evenActive G, (evenNbr G x).card = 5 ∧ (nbr G x).card = 6
      · obtain ⟨x, hxE, hx5, hd6⟩ := hex56
        exact apply_red (red_sep_k6_hx1 hconn hSET hmax6_ev hno4 hK7 hK6 hno_shared_67 hxE hx5 (hK6 x hxE hx5) hd6)
      push Not at hex56
      -- 21. `K_6 h_x = 3` (`k_x = 5, deg = 8`), using universal separation!
      by_cases hex58 : ∃ x ∈ evenActive G, (evenNbr G x).card = 5 ∧ (nbr G x).card = 8
      · obtain ⟨x, hxE, hx5, hd8⟩ := hex58
        exact apply_red (red_sep_k6_hx3 hconn hSET hmax6_ev hno4 hK7 hK6 hno_shared_67 hxE hx5 (hK6 x hxE hx5) hd8)
      push Not at hex58
      have hdeg5 : ∀ v ∈ evenActive G, (evenNbr G v).card = 5 → 10 ≤ (nbr G v).card := fun v hv hv5 => by
        have hle : 5 ≤ (nbr G v).card := hv5 ▸ card_le_card (filter_subset _ _)
        have hev := (mem_evenActive_iff_bs.mp hv).2
        have h6 := hex56 v hv hv5; have h8 := hex58 v hv hv5; omega
      -- 22. Terminal separated-clique bound!
      obtain ⟨P, hP, hb⟩ := terminal_bound_sep_5_8 hconn hSET hmax6_ev hno4 hK7 hK6 hdeg6 hdeg5 hno_shared_67
      have := scoreLambda5_8_add G
      exact ⟨P, hP, by omega⟩

/-- **Stage 1 Main Separated-Packing Theorem (`bound_separated_packing_5_8`, `MANUSCRIPT.md` Part II):**
    For EVERY finite simple graph `G`, there exists a path decomposition `P` satisfying
    `8 * P.length + OddVertexCount G ≤ 5 * NonIsolatedCount G + SETCompCount G + maxSepPackingWeight G`. -/
theorem bound_separated_packing_5_8 {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ P : List (List V), PathDecomposition G P ∧
      8 * P.length + OddVertexCount G ≤
        5 * NonIsolatedCount G + SETCompCount G + maxSepPackingWeight G := by
  obtain ⟨P, hP, hb⟩ := bound_sep_lex (scoreLambda5_8 G) (edgeCount G) V G rfl rfl
  have := scoreLambda5_8_add G
  exact ⟨P, hP, by omega⟩

end SepTerminalAndMain

end
end Gallai
