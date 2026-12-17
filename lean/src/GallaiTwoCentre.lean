import GallaiBridge
import GallaiRotations
import GallaiShort
import GallaiFiveColor
import GallaiPacket7
import GallaiLovasz
import GallaiBotlerSambinelli
import GallaiK6Hx3
import GallaiK6Reductions

/-!
# GallaiTwoCentre: Cycle & Graph Restoration Primitives for Unconditional `16n/25`

Zero-computer, stock Lean `4.33.1` restoration library supporting the two-stage `(Lambda, Theta)`
unconditional `16n/25 = 0.640000n` universal Gallai bound (`UNCONDITIONAL_9_14_AND_5_8.md` and
`BELOW_9_14_TOWARD_5_8_CRACK.md` Section 3):

- Section 1: `three_cycles_missing_chord` (endpoint common vertex, internal vertices optional),
  `path3_four_cycles` (Lemma 2: `[u, v, x]` + 4 cycles through `x` -> 5 paths),
  `two_centre_cycles` (`Two-centre lemma`: `[x, u, z]` + `<= 2` `x`-cycles + `<= 2` `z`-cycles).
- Section 2: `restore_shared_odd_nbr`, `restore_k6_five_contacts`, `restore_k6_hx1`,
  `restore_k6_hx3_nonedge`, `restore_k6_hx3_triangle`, `restore_hx2_star` (unified Lemma 1
  `K_7 h_x = 2` and Lemma 2 Corollary `D = 10, h_x = 2`), `restore_h1_moveB`, and
  `restore_deg4_c23_toggle` (`Toggle dh`).
- Section 3: `set_attach_A1`, `set_attach_A2_22`, `extend_paths_at_odd_vertices`,
  `set_attach_le4` (unified Lemma 3 `(2,1,1)` + `A1` + `A2(2,2)` + singles), and
  `lift_remove_small_set_cut`.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Missing-Chord 3-Cycles, 3-Path + 4-Cycles (Lemma 2), and Two-Centre Lemma -/

section CyclePrimitives

variable {V : Type*}

private lemma perm_three_tc {C : Fin 3 → List V} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ([C 0, C 1, C 2] : List (List V)).Perm [C i, C j, C k] := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact (hij rfl).elim
    | exact (hik rfl).elim
    | exact (hjk rfl).elim
    | exact List.Perm.refl _
    | exact List.Perm.cons _ (List.Perm.swap _ _ _)
    | exact List.Perm.swap _ _ _
    | exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    | exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
    | exact (List.Perm.swap _ _ _).trans
        ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))

private lemma card_cycleNbrs_le_two {s : List V} (hlen : 3 ≤ s.length) (hnd : s.Nodup) (v : V) :
    (cycleNbrs s v).card ≤ 2 := by
  by_cases hv : v ∈ s
  · exact le_of_eq (card_cycleNbrs hlen hnd hv)
  · have hemp : cycleNbrs s v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hv (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hu)).1
    simp [hemp]

private lemma patch_step_not_mem_cycle_tc {p : List V} {C : List (List V)}
    (hpatch : Patch p C) {c : List V} (hc : c ∈ C) {e : Sym2 V} (he : e ∈ steps p) :
    e ∉ cycleSteps c := by
  intro hce
  have hnd := Multiset.nodup_add.mp hpatch.2.2.2
  have hbag : e ∈ cyclesBag C := by
    simp only [cyclesBag, Multiset.mem_coe, List.mem_flatMap]
    exact ⟨c, hc, hce⟩
  exact Multiset.disjoint_left.mp hnd.2.2 (Multiset.mem_coe.mpr he) hbag

private lemma two_cycle_omission_split_tc {e z q : V} {r S T U : List V}
    (hpatch : Patch (e :: r) [S, T, U])
    (hSez : s(e, z) ∈ cycleSteps S) (hz_notT : z ∉ T)
    (hTeq : s(e, q) ∈ cycleSteps T) (hq_not : q ∉ e :: r)
    (hsingle : Patch (q :: e :: r) [U] → PathCover (bag (q :: e :: r) [U]) 2) :
    PathCover (bag (e :: r) [S, T, U]) 4 := by
  have hS := hpatch.2.2.1.1 S (by simp)
  have hT := hpatch.2.2.1.1 T (by simp)
  have hU := hpatch.2.2.1.1 U (by simp)
  obtain ⟨oS, hoSlen, hoSnd, _, _, hoSbag⟩ := open_cycle_at_edge hS.1 hS.2 hSez
  obtain ⟨oT, hoTlen, hoTnd, hoTm, ⟨hoTne, hoThd, _⟩, hoTbag⟩ := open_cycle_at_edge hT.1 hT.2 hTeq
  have hz_notoT : z ∉ oT := fun h => hz_notT ((hoTm z).mp h)
  have hsteps_zoT : steps (z :: oT) = s(z, e) :: steps oT := by
    cases oT with
    | nil => exact (hoTne rfl).elim
    | cons u t =>
      have hue : u = e := by simpa using hoThd
      subst hue; rfl
  have hbag_eq : ↑(steps oS) + (↑(steps (z :: oT)) + bag (q :: e :: r) [U]) =
      bag (e :: r) [S, T, U] := by
    simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← Multiset.coe_add, hsteps_zoT, steps_cons_cons, ← Multiset.cons_coe,
      hoSbag, hoTbag, Sym2.eq_swap (a := z) (b := e), Sym2.eq_swap (a := q) (b := e)]
    simp only [Multiset.cons_add, Multiset.add_cons]
    ac_rfl
  have hpatch' : Patch (q :: e :: r) [U] := by
    refine ⟨by simp, List.nodup_cons.mpr ⟨hq_not, hpatch.2.1⟩, ?_, ?_⟩
    · refine ⟨fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact hU, ?_⟩
      have hnd := hpatch.2.2.1.2
      simp only [cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ← Multiset.coe_add] at hnd ⊢
      exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnd).2.1).2.1
    · have hnd := hpatch.2.2.2
      change (bag (e :: r) [S, T, U]).Nodup at hnd
      rw [← hbag_eq] at hnd
      exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnd).2.1).2.1
  rw [← hbag_eq]
  exact pathCover_cons (by omega) hoSnd
    (pathCover_cons (by simp only [List.length_cons]; omega)
      (List.nodup_cons.mpr ⟨hz_notoT, hoTnd⟩) (hsingle hpatch'))

/-- Three-colour counting theorem on `[a, b, c, d]` requiring ONLY `a ∈ C i ∧ d ∈ C i`
    (dropping `b, c ∈ C i` from `GallaiFiveColor.three_color_cover` via the 5th outside `A`-vertex). -/
private theorem three_color_cover_ad {a b c d : V} {C : Fin 3 → List V}
    (hpatch : Patch [a, b, c, d] [C 0, C 1, C 2])
    (hmem : ∀ i : Fin 3, a ∈ C i ∧ d ∈ C i)
    (hno_ac : ∀ i : Fin 3, s(a, c) ∉ cycleSteps (C i))
    (hA_all : ∀ i j : Fin 3, ∀ z, s(a, z) ∈ cycleSteps (C i) → z ∉ ([a, b, c, d] : List V) → z ∈ C j)
    (hD_nonemp : ∀ i j : Fin 3, ∀ z, s(d, z) ∈ cycleSteps (C i) → z ∉ ([a, b, c, d] : List V) →
      (∃ u, s(d, u) ∈ cycleSteps (C j) ∧ u ∉ ([a, b, c, d] : List V)) → z ∈ C j) :
    PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4 := by
  by_contra hno_cov
  have hC_valid : ∀ i : Fin 3, 3 ≤ (C i).length ∧ (C i).Nodup := fun i =>
    hpatch.2.2.1.1 (C i) (by fin_cases i <;> simp)
  have hC_disj : (cyclesBag [C 0, C 1, C 2]).Nodup := hpatch.2.2.1.2
  have hw_nd : ([a, b, c, d] : List V).Nodup := hpatch.2.1
  have hab_ne : a ≠ b := by simp [List.nodup_cons] at hw_nd; exact hw_nd.1.1
  have hbc_ne : b ≠ c := by simp [List.nodup_cons] at hw_nd; exact hw_nd.2.1.1
  have hno_ab : ∀ i : Fin 3, s(a, b) ∉ cycleSteps (C i) := fun i =>
    patch_step_not_mem_cycle_tc hpatch (by fin_cases i <;> simp) (by simp [steps])
  have hno_cd : ∀ i : Fin 3, s(c, d) ∉ cycleSteps (C i) := fun i =>
    patch_step_not_mem_cycle_tc hpatch (by fin_cases i <;> simp) (by simp [steps])
  let W : Finset V := {a, b, c, d}
  have mem_W_iff : ∀ u : V, u ∈ W ↔ u ∈ ([a, b, c, d] : List V) := fun u => by simp [W]
  let A : Fin 3 → Finset V := fun i => (cycleNbrs (C i) a) \ W
  let D : Fin 3 → Finset V := fun i => (cycleNbrs (C i) d) \ W
  have hA_disj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (A i) (A j) := fun hij =>
    (three_cycles_nbrs_disjoint hC_disj hij a).mono sdiff_subset sdiff_subset
  have hD_disj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (D i) (D j) := fun hij =>
    (three_cycles_nbrs_disjoint hC_disj hij d).mono sdiff_subset sdiff_subset
  have hA_card : ∀ i : Fin 3, (A i).card = 2 - (if s(a, d) ∈ cycleSteps (C i) then 1 else 0) := by
    intro i
    have h2 : (cycleNbrs (C i) a).card = 2 := card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hmem i).1
    have hinter : cycleNbrs (C i) a ∩ W = if s(a, d) ∈ cycleSteps (C i) then {d} else ∅ := by
      ext u; simp only [mem_inter, mem_cycleNbrs_iff, W, mem_insert, mem_singleton]
      by_cases had : s(a, d) ∈ cycleSteps (C i)
      · rw [if_pos had]; simp only [mem_singleton]
        constructor
        · rintro ⟨hu, rfl | rfl | rfl | rfl⟩
          · exact (not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hmem i).1 (mem_cycleNbrs_iff.mpr hu)).elim
          · exact (hno_ab i hu).elim
          · exact (hno_ac i hu).elim
          · rfl
        · rintro rfl; exact ⟨had, Or.inr (Or.inr (Or.inr rfl))⟩
      · rw [if_neg had]; simp only [notMem_empty, iff_false, not_and]
        intro hu; rintro (rfl | rfl | rfl | rfl)
        · exact not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hmem i).1 (mem_cycleNbrs_iff.mpr hu)
        · exact hno_ab i hu
        · exact hno_ac i hu
        · exact had hu
    rw [show A i = cycleNbrs (C i) a \ W from rfl, Finset.card_sdiff, Finset.inter_comm, hinter, h2]
    split_ifs <;> simp
  have hD_card : ∀ i : Fin 3, (D i).card =
      2 - (if s(a, d) ∈ cycleSteps (C i) then 1 else 0) - (if s(b, d) ∈ cycleSteps (C i) then 1 else 0) := by
    intro i
    have h2 : (cycleNbrs (C i) d).card = 2 := card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hmem i).2
    have hinter : cycleNbrs (C i) d ∩ W =
        (if s(a, d) ∈ cycleSteps (C i) then {a} else ∅) ∪
        (if s(b, d) ∈ cycleSteps (C i) then {b} else ∅) := by
      ext u; simp only [mem_inter, mem_cycleNbrs_iff, W, mem_insert, mem_singleton, mem_union]
      constructor
      · rintro ⟨hu, rfl | rfl | rfl | rfl⟩
        · rw [Sym2.eq_swap] at hu; left; simp [hu]
        · rw [Sym2.eq_swap] at hu; right; simp [hu]
        · rw [Sym2.eq_swap] at hu; exact (hno_cd i hu).elim
        · exact (not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hmem i).2 (mem_cycleNbrs_iff.mpr hu)).elim
      · rintro (h1 | h2)
        · split_ifs at h1 with had
          · rw [mem_singleton.mp h1]; exact ⟨Sym2.eq_swap ▸ had, Or.inl rfl⟩
          · simp at h1
        · split_ifs at h2 with hbd
          · rw [mem_singleton.mp h2]; exact ⟨Sym2.eq_swap ▸ hbd, Or.inr (Or.inl rfl)⟩
          · simp at h2
    have hdisj_ab : Disjoint (if s(a, d) ∈ cycleSteps (C i) then ({a} : Finset V) else ∅)
        (if s(b, d) ∈ cycleSteps (C i) then ({b} : Finset V) else ∅) := by
      split_ifs <;> simp [hab_ne]
    rw [show D i = cycleNbrs (C i) d \ W from rfl, Finset.card_sdiff, Finset.inter_comm, hinter,
      Finset.card_union_of_disjoint hdisj_ab, h2]
    split_ifs <;> simp
  have hrule_A : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {z v : V}, z ∈ A i → v ∈ D k → v ≠ z →
      ∀ y ∈ cycleNbrs (C j) z, y ∈ ({b, c, d, v} : Finset V) := by
    intro i j k hij hik hjk z v hz hv hvz y hy
    have hzW : z ∉ ([a, b, c, d] : List V) := (mem_W_iff z).not.mp (mem_sdiff.mp hz).2
    have hvW : v ∉ ([a, b, c, d] : List V) := (mem_W_iff v).not.mp (mem_sdiff.mp hv).2
    have haz : s(a, z) ∈ cycleSteps (C i) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hz).1
    have hdv : s(d, v) ∈ cycleSteps (C k) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hv).1
    have hzy_edge : s(z, y) ∈ cycleSteps (C j) := mem_cycleNbrs_iff.mp hy
    have hzj : z ∈ C j := hA_all i j z haz hzW
    have hzy : z ≠ y := fun h => not_mem_cycleNbrs_self_of_cycle (hC_valid j).1 (hC_valid j).2 hzj (h ▸ hy)
    have hya : y ≠ a := fun h => three_cycles_edge_disjoint hC_disj hij haz (by rwa [Sym2.eq_swap, ← h])
    by_contra hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    have hyW : y ∉ ([a, b, c, d] : List V) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨hya, hnot.1, hnot.2.1, hnot.2.2.1⟩
    exact hno_cov (cover_of_left_extension hpatch hij hik hjk hzW hyW hvW hzy hvz.symm hnot.2.2.2 haz hzy_edge hdv)
  have hrule_D : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {z v : V}, z ∈ D i → v ∈ A k → v ≠ z → (D j).Nonempty →
      ∀ y ∈ cycleNbrs (C j) z, y ∈ ({a, b, c, v} : Finset V) := by
    intro i j k hij hik hjk z v hz hv hvz hDj y hy
    have hzW : z ∉ ([a, b, c, d] : List V) := (mem_W_iff z).not.mp (mem_sdiff.mp hz).2
    have hvW : v ∉ ([a, b, c, d] : List V) := (mem_W_iff v).not.mp (mem_sdiff.mp hv).2
    have hdz : s(d, z) ∈ cycleSteps (C i) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hz).1
    have hav : s(a, v) ∈ cycleSteps (C k) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hv).1
    have hzy_edge : s(z, y) ∈ cycleSteps (C j) := mem_cycleNbrs_iff.mp hy
    obtain ⟨u0, hu0⟩ := hDj
    have hzj : z ∈ C j := hD_nonemp i j z hdz hzW
      ⟨u0, mem_cycleNbrs_iff.mp (mem_sdiff.mp hu0).1, (mem_W_iff u0).not.mp (mem_sdiff.mp hu0).2⟩
    have hzy : z ≠ y := fun h => not_mem_cycleNbrs_self_of_cycle (hC_valid j).1 (hC_valid j).2 hzj (h ▸ hy)
    have hyd : y ≠ d := fun h => three_cycles_edge_disjoint hC_disj hij hdz (by rwa [Sym2.eq_swap, ← h])
    by_contra hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    have hyW : y ∉ ([a, b, c, d] : List V) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hyd⟩
    exact hno_cov (cover_of_right_extension hpatch hij hik hjk hzW hyW hvW hzy hvz.symm hnot.2.2.2 hdz hzy_edge hav)
  -- Case 1: Some `D i0 = ∅`
  by_cases hemp : ∃ i0 : Fin 3, D i0 = ∅
  · obtain ⟨i0, hDi0⟩ := hemp
    have hcard0 : (D i0).card = 0 := by simp [hDi0]
    have had0 : s(a, d) ∈ cycleSteps (C i0) := by
      have := hD_card i0; rw [hcard0] at this; by_contra h; simp [h] at this; split_ifs at this
    have hbd0 : s(b, d) ∈ cycleSteps (C i0) := by
      have := hD_card i0; rw [hcard0] at this; by_contra h; simp [h] at this; split_ifs at this
    obtain ⟨i1, i2, h01, h02, h12⟩ : ∃ i1 i2 : Fin 3, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 := by
      fin_cases i0
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    have hA1_card : (A i1).card = 2 := by
      rw [hA_card i1, if_neg (three_cycles_edge_disjoint hC_disj h01 had0)]
    have hA2_card : (A i2).card = 2 := by
      rw [hA_card i2, if_neg (three_cycles_edge_disjoint hC_disj h02 had0)]
    have hD1_card : (D i1).card = 2 := by
      rw [hD_card i1, if_neg (three_cycles_edge_disjoint hC_disj h01 had0),
        if_neg (three_cycles_edge_disjoint hC_disj h01 hbd0)]
    have hD2_card : (D i2).card = 2 := by
      rw [hD_card i2, if_neg (three_cycles_edge_disjoint hC_disj h02 had0),
        if_neg (three_cycles_edge_disjoint hC_disj h02 hbd0)]
    have hsub : A i1 ∪ A i2 ⊆ (cycleNbrs (C i0) b).erase d ∪ cycleNbrs (C i0) c := by
      intro z hz
      have hbc_hit : ∀ {p q : Fin 3}, p ≠ i0 → p ≠ q → i0 ≠ q →
          z ∈ A p → (D q).card = 2 →
          z ∈ (cycleNbrs (C i0) b).erase d ∪ cycleNbrs (C i0) c := by
        intro p q hpi0 hpq hi0q hzp hDq2
        have hzW : z ∉ ([a, b, c, d] : List V) := (mem_W_iff z).not.mp (mem_sdiff.mp hzp).2
        have haz : s(a, z) ∈ cycleSteps (C p) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hzp).1
        have hzi0 : z ∈ C i0 := hA_all p i0 z haz hzW
        have hzd : z ≠ d := fun h => hzW (by simp [h])
        have hpos_v : 0 < ((D q).erase z).card := by
          by_cases hm : z ∈ D q
          · rw [card_erase_of_mem hm, hDq2]; omega
          · rw [Finset.erase_eq_of_notMem hm, hDq2]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos_v
        have hvD : v ∈ D q := mem_of_mem_erase hv
        have hvz : v ≠ z := (mem_erase.mp hv).1
        have hnbr_sub : cycleNbrs (C i0) z ⊆ {b, c, v} := by
          intro y hy
          have hy4 := hrule_A hpi0 hpq hi0q hzp hvD hvz y hy
          simp only [mem_insert, mem_singleton] at hy4 ⊢
          rcases hy4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · have hzDi0 : z ∈ D i0 := mem_sdiff.mpr ⟨mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hy), (mem_sdiff.mp hzp).2⟩
            rw [hDi0] at hzDi0; simp at hzDi0
          · exact Or.inr (Or.inr rfl)
        have h2 : (cycleNbrs (C i0) z).card = 2 := card_cycleNbrs (hC_valid i0).1 (hC_valid i0).2 hzi0
        have hex_bc : ∃ w ∈ cycleNbrs (C i0) z, w = b ∨ w = c := by
          by_contra hno; push Not at hno
          have hsub_v : cycleNbrs (C i0) z ⊆ {v} := fun y hy => by
            have hy3 := hnbr_sub hy; simp only [mem_insert, mem_singleton] at hy3 ⊢
            rcases hy3 with hyb | hyc | hyv
            · exact ((hno y hy).1 hyb).elim
            · exact ((hno y hy).2 hyc).elim
            · exact hyv
          have hle1 : (cycleNbrs (C i0) z).card ≤ 1 := (card_le_card hsub_v).trans (by simp)
          omega
        obtain ⟨w, hw, rfl | rfl⟩ := hex_bc
        · exact mem_union_left _ (mem_erase.mpr ⟨hzd, mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hw)⟩)
        · exact mem_union_right _ (mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hw))
      rcases mem_union.mp hz with hz1 | hz2
      · exact hbc_hit h01.symm h12 h02 hz1 hD2_card
      · exact hbc_hit h02.symm h12.symm h01 hz2 hD1_card
    have h4 : (A i1 ∪ A i2).card = 4 := by
      rw [Finset.card_union_of_disjoint (hA_disj h12), hA1_card, hA2_card]
    have hd_in_b : d ∈ cycleNbrs (C i0) b := mem_cycleNbrs_iff.mpr hbd0
    have hle3 : ((cycleNbrs (C i0) b).erase d ∪ cycleNbrs (C i0) c).card ≤ 3 := by
      have h1 := Finset.card_union_le ((cycleNbrs (C i0) b).erase d) (cycleNbrs (C i0) c)
      rw [card_erase_of_mem hd_in_b] at h1
      have h2 := card_cycleNbrs_le_two (hC_valid i0).1 (hC_valid i0).2 b
      have h3 := card_cycleNbrs_le_two (hC_valid i0).1 (hC_valid i0).2 c
      omega
    have hle := card_le_card hsub
    omega
  -- Case 2: All three `D i` are nonempty
  push Not at hemp
  have hD_pos : ∀ i : Fin 3, (D i).Nonempty := hemp
  have hD_all : ∀ i j : Fin 3, ∀ z ∈ D i, z ∈ C j := fun i j z hz => by
    obtain ⟨u0, hu0⟩ := hD_pos j
    exact hD_nonemp i j z (mem_cycleNbrs_iff.mp (mem_sdiff.mp hz).1)
      ((mem_W_iff z).not.mp (mem_sdiff.mp hz).2)
      ⟨u0, mem_cycleNbrs_iff.mp (mem_sdiff.mp hu0).1, (mem_W_iff u0).not.mp (mem_sdiff.mp hu0).2⟩
  have houtside_A : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {z : V}, z ∈ A i → z ∉ D j → z ∉ D k →
      (cycleNbrs (C j) z \ ({b, c} : Finset V)).card ≤ if (D k).card = 1 then 1 else 0 := by
    intro i j k hij hik hjk z hzi hnotDj hnotDk
    have hsub_bc : ∀ v ∈ D k, cycleNbrs (C j) z \ ({b, c} : Finset V) ⊆ {v} := by
      intro v hv y hy
      obtain ⟨hy_nbr, hy_notbc⟩ := mem_sdiff.mp hy
      have hvz : v ≠ z := fun h => hnotDk (h ▸ hv)
      have hy4 := hrule_A hij hik hjk hzi hv hvz y hy_nbr
      simp only [mem_insert, mem_singleton, not_or] at hy4 hy_notbc ⊢
      rcases hy4 with rfl | rfl | rfl | rfl
      · exact (hy_notbc.1 rfl).elim
      · exact (hy_notbc.2 rfl).elim
      · exact (hnotDj (mem_sdiff.mpr ⟨mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hy_nbr),
          (mem_sdiff.mp hzi).2⟩)).elim
      · rfl
    by_cases h1 : (D k).card = 1
    · rw [if_pos h1]; obtain ⟨v, hv⟩ := hD_pos k
      exact (card_le_card (hsub_bc v hv)).trans (by simp)
    · rw [if_neg h1]
      have hge2 : 2 ≤ (D k).card := by have := (hD_pos k).card_pos; omega
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (D k).card)
      have hemp_s : cycleNbrs (C j) z \ ({b, c} : Finset V) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
        exact hv12 ((mem_singleton.mp (hsub_bc v1 hv1 hy)).symm.trans (mem_singleton.mp (hsub_bc v2 hv2 hy)))
      simp [hemp_s]
  have hconseq1_A : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {z : V}, z ∈ A i → z ∉ D j → z ∉ D k → (D j).card = 1 ∧ (D k).card = 1 := by
    intro i j k hij hik hjk z hzi hnotDj hnotDk
    have hzW : z ∉ ([a, b, c, d] : List V) := (mem_W_iff z).not.mp (mem_sdiff.mp hzi).2
    have haz : s(a, z) ∈ cycleSteps (C i) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hzi).1
    have hcj2 : (cycleNbrs (C j) z).card = 2 := card_cycleNbrs (hC_valid j).1 (hC_valid j).2 (hA_all i j z haz hzW)
    have hck2 : (cycleNbrs (C k) z).card = 2 := card_cycleNbrs (hC_valid k).1 (hC_valid k).2 (hA_all i k z haz hzW)
    have hu4 : (cycleNbrs (C j) z ∪ cycleNbrs (C k) z).card = 4 := by
      rw [Finset.card_union_of_disjoint (three_cycles_nbrs_disjoint hC_disj hjk z), hcj2, hck2]
    have hsub_u : cycleNbrs (C j) z ∪ cycleNbrs (C k) z ⊆
        ({b, c} : Finset V) ∪ (cycleNbrs (C j) z \ {b, c}) ∪ (cycleNbrs (C k) z \ {b, c}) := by
      intro y hy; by_cases hbc : y ∈ ({b, c} : Finset V)
      · exact mem_union_left _ (mem_union_left _ hbc)
      · rcases mem_union.mp hy with hj | hk
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hj, hbc⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hk, hbc⟩)
    have hle_sum : 4 ≤ 2 + (cycleNbrs (C j) z \ {b, c}).card + (cycleNbrs (C k) z \ {b, c}).card := by
      have h1 := (card_le_card hsub_u).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le ({b, c} : Finset V) (cycleNbrs (C j) z \ {b, c})
      rw [card_pair hbc_ne] at h2; omega
    have h1 := houtside_A hij hik hjk hzi hnotDj hnotDk
    have h2 := houtside_A hik hij hjk.symm hzi hnotDk hnotDj
    split_ifs at h1 h2
    · exact ⟨by assumption, by assumption⟩
    · omega
    · omega
    · omega
  have hA_pos : ∀ i : Fin 3, (A i).Nonempty := fun i =>
    Finset.card_pos.mp (by have := hA_card i; split_ifs at this <;> omega)
  have houtside_D : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {z : V}, z ∈ D i → z ∉ A j → z ∉ A k →
      (cycleNbrs (C j) z \ ({b, c} : Finset V)).card ≤ if (A k).card = 1 then 1 else 0 := by
    intro i j k hij hik hjk z hzi hnotAj hnotAk
    have hsub_bc : ∀ v ∈ A k, cycleNbrs (C j) z \ ({b, c} : Finset V) ⊆ {v} := by
      intro v hv y hy
      obtain ⟨hy_nbr, hy_notbc⟩ := mem_sdiff.mp hy
      have hvz : v ≠ z := fun h => hnotAk (h ▸ hv)
      have hy4 := hrule_D hij hik hjk hzi hv hvz (hD_pos j) y hy_nbr
      simp only [mem_insert, mem_singleton, not_or] at hy4 hy_notbc ⊢
      rcases hy4 with rfl | rfl | rfl | rfl
      · exact (hnotAj (mem_sdiff.mpr ⟨mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hy_nbr),
          (mem_sdiff.mp hzi).2⟩)).elim
      · exact (hy_notbc.1 rfl).elim
      · exact (hy_notbc.2 rfl).elim
      · rfl
    by_cases h1 : (A k).card = 1
    · rw [if_pos h1]; obtain ⟨v, hv⟩ := hA_pos k
      exact (card_le_card (hsub_bc v hv)).trans (by simp)
    · rw [if_neg h1]
      have hge2 : 2 ≤ (A k).card := by have := (hA_pos k).card_pos; omega
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A k).card)
      have hemp_s : cycleNbrs (C j) z \ ({b, c} : Finset V) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
        exact hv12 ((mem_singleton.mp (hsub_bc v1 hv1 hy)).symm.trans (mem_singleton.mp (hsub_bc v2 hv2 hy)))
      simp [hemp_s]
  have hD_in_A_other : ∀ {i : Fin 3}, ∀ z ∈ D i, ∃ j : Fin 3, j ≠ i ∧ z ∈ A j := by
    intro i z hzi
    obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      fin_cases i
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    by_cases hzj : z ∈ A j
    · exact ⟨j, hij.symm, hzj⟩
    · by_cases hzk : z ∈ A k
      · exact ⟨k, hik.symm, hzk⟩
      · have hcj2 : (cycleNbrs (C j) z).card = 2 := card_cycleNbrs (hC_valid j).1 (hC_valid j).2 (hD_all i j z hzi)
        have hck2 : (cycleNbrs (C k) z).card = 2 := card_cycleNbrs (hC_valid k).1 (hC_valid k).2 (hD_all i k z hzi)
        have hu4 : (cycleNbrs (C j) z ∪ cycleNbrs (C k) z).card = 4 := by
          rw [Finset.card_union_of_disjoint (three_cycles_nbrs_disjoint hC_disj hjk z), hcj2, hck2]
        have hsub_u : cycleNbrs (C j) z ∪ cycleNbrs (C k) z ⊆
            ({b, c} : Finset V) ∪ (cycleNbrs (C j) z \ {b, c}) ∪ (cycleNbrs (C k) z \ {b, c}) := by
          intro y hy; by_cases hbc : y ∈ ({b, c} : Finset V)
          · exact mem_union_left _ (mem_union_left _ hbc)
          · rcases mem_union.mp hy with hj | hk
            · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hj, hbc⟩))
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hk, hbc⟩)
        have hle_sum : 4 ≤ 2 + (cycleNbrs (C j) z \ {b, c}).card + (cycleNbrs (C k) z \ {b, c}).card := by
          have h1 := (card_le_card hsub_u).trans (Finset.card_union_le _ _)
          have h2 := Finset.card_union_le ({b, c} : Finset V) (cycleNbrs (C j) z \ {b, c})
          rw [card_pair hbc_ne] at h2; omega
        have h1 := houtside_D hij hik hjk hzi hzj hzk
        have h2 := houtside_D hik hij hjk.symm hzi hzk hzj
        have hAj1 : (A j).card = 1 := by split_ifs at h1 h2 <;> omega
        have hAk1 : (A k).card = 1 := by split_ifs at h1 h2 <;> omega
        have had_j : s(a, d) ∈ cycleSteps (C j) := by
          have := hA_card j; rw [hAj1] at this; by_contra h; simp [h] at this
        have had_k : s(a, d) ∈ cycleSteps (C k) := by
          have := hA_card k; rw [hAk1] at this; by_contra h; simp [h] at this
        exact (three_cycles_edge_disjoint hC_disj hjk had_j had_k).elim
  have hconseq2 : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {z : V}, z ∈ D i → z ∈ A j → (A j).card = 2 → (A k).card = 2 →
      (D k).card = 1 ∧ ∀ u ∈ D k, s(z, u) ∈ cycleSteps (C i) := by
    intro i j k hij hik hjk z hzi hzj hAj2 hAk2
    have hnotAk : z ∉ A k := Finset.disjoint_left.mp (hA_disj hjk) hzj
    obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A k).card)
    have hNj_sub : cycleNbrs (C j) z ⊆ {a, b, c} := by
      intro y hy
      have hy1 := hrule_D hij hik hjk hzi hv1 (fun h => hnotAk (h ▸ hv1)) (hD_pos j) y hy
      have hy2 := hrule_D hij hik hjk hzi hv2 (fun h => hnotAk (h ▸ hv2)) (hD_pos j) y hy
      simp only [mem_insert, mem_singleton] at hy1 hy2 ⊢
      rcases hy1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rcases hy2 with rfl | rfl | rfl | hEq
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact (hv12 hEq).elim
    obtain ⟨z', hz'⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hzj, hAj2]; omega : 0 < ((A j).erase z).card)
    have hNk_sub : cycleNbrs (C k) z ⊆ {a, b, c, z'} := fun y hy =>
      hrule_D hik hij hjk.symm hzi (mem_of_mem_erase hz') (mem_erase.mp hz').1 (hD_pos k) y hy
    have hu_eq : cycleNbrs (C j) z ∪ cycleNbrs (C k) z = {a, b, c, z'} := by
      have hsub : cycleNbrs (C j) z ∪ cycleNbrs (C k) z ⊆ {a, b, c, z'} :=
        Finset.union_subset (hNj_sub.trans (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)) hNk_sub
      have hcard_u : (cycleNbrs (C j) z ∪ cycleNbrs (C k) z).card = 4 := by
        rw [Finset.card_union_of_disjoint (three_cycles_nbrs_disjoint hC_disj hjk z),
          card_cycleNbrs (hC_valid j).1 (hC_valid j).2 (hD_all i j z hzi),
          card_cycleNbrs (hC_valid k).1 (hC_valid k).2 (hD_all i k z hzi)]
      have hcard_4 : ({a, b, c, z'} : Finset V).card ≤ 4 := by
        have h1 := Finset.card_insert_le a ({b, c, z'} : Finset V)
        have h2 := Finset.card_insert_le b ({c, z'} : Finset V)
        have h3 := Finset.card_insert_le c ({z'} : Finset V)
        have h4 : ({z'} : Finset V).card = 1 := card_singleton z'; omega
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hb_not_i : b ∉ cycleNbrs (C i) z := by
      have hb_in : b ∈ cycleNbrs (C j) z ∪ cycleNbrs (C k) z := by rw [hu_eq]; simp
      rcases mem_union.mp hb_in with hbj | hbk
      · exact Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj hij.symm z) hbj
      · exact Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj hik.symm z) hbk
    have hc_not_i : c ∉ cycleNbrs (C i) z := by
      have hc_in : c ∈ cycleNbrs (C j) z ∪ cycleNbrs (C k) z := by rw [hu_eq]; simp
      rcases mem_union.mp hc_in with hcj | hck
      · exact Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj hij.symm z) hcj
      · exact Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj hik.symm z) hck
    have hd_in_i : d ∈ cycleNbrs (C i) z := mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp (mem_sdiff.mp hzi).1)
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by
      rw [card_erase_of_mem hd_in_i, card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hD_all i i z hzi)]; omega :
      0 < ((cycleNbrs (C i) z).erase d).card)
    have hu0_in : u0 ∈ cycleNbrs (C i) z := mem_of_mem_erase hu0
    have hDk_eq : ∀ v ∈ D k, v = u0 := by
      intro v hv
      have hvz : v ≠ z := fun h => Finset.disjoint_left.mp (hD_disj hik) hzi (h ▸ hv)
      have h4 := hrule_A hij.symm hjk hik hzj hv hvz u0 hu0_in
      simp only [mem_insert, mem_singleton] at h4
      rcases h4 with rfl | rfl | rfl | h
      · exact (hb_not_i hu0_in).elim
      · exact (hc_not_i hu0_in).elim
      · exact ((mem_erase.mp hu0).1 rfl).elim
      · exact h.symm
    obtain ⟨v0, hv0⟩ := hD_pos k
    have hDk_sing : D k = {u0} := by
      ext v; simp only [mem_singleton]
      exact ⟨hDk_eq v, fun h => h ▸ (hDk_eq v0 hv0 ▸ hv0)⟩
    exact ⟨by rw [hDk_sing, card_singleton], fun u hu => hDk_eq u hu ▸ mem_cycleNbrs_iff.mp hu0_in⟩
  by_cases had_ex : ∃ i0 : Fin 3, s(a, d) ∈ cycleSteps (C i0)
  · obtain ⟨i0, had0⟩ := had_ex
    obtain ⟨i1, i2, h01, h02, h12⟩ : ∃ i1 i2 : Fin 3, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 := by
      fin_cases i0
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    have hA0_1 : (A i0).card = 1 := by rw [hA_card i0, if_pos had0]
    have hA1_2 : (A i1).card = 2 := by rw [hA_card i1, if_neg (three_cycles_edge_disjoint hC_disj h01 had0)]
    have hA2_2 : (A i2).card = 2 := by rw [hA_card i2, if_neg (three_cycles_edge_disjoint hC_disj h02 had0)]
    have hbd_not0 : s(b, d) ∉ cycleSteps (C i0) := by
      intro hbd0; have h0 := hD_card i0; rw [if_pos had0, if_pos hbd0] at h0
      have := (hD_pos i0).card_pos; omega
    have hD0_1 : (D i0).card = 1 := by rw [hD_card i0, if_pos had0, if_neg hbd_not0]
    by_cases hbd_ex : ∃ j1 : Fin 3, s(b, d) ∈ cycleSteps (C j1)
    · obtain ⟨j1, hbd1⟩ := hbd_ex
      have h0j1 : i0 ≠ j1 := fun h => hbd_not0 (h ▸ hbd1)
      obtain ⟨j2, h0j2, hj12⟩ : ∃ j2 : Fin 3, i0 ≠ j2 ∧ j1 ≠ j2 := ⟨thirdColor i0 j1, thirdColor_ne h0j1⟩
      have hAj1_2 : (A j1).card = 2 := by rw [hA_card j1, if_neg (three_cycles_edge_disjoint hC_disj h0j1 had0)]
      have hAj2_2 : (A j2).card = 2 := by rw [hA_card j2, if_neg (three_cycles_edge_disjoint hC_disj h0j2 had0)]
      have hDj1_1 : (D j1).card = 1 := by
        rw [hD_card j1, if_neg (three_cycles_edge_disjoint hC_disj h0j1 had0), if_pos hbd1]
      have hDj2_2 : (D j2).card = 2 := by
        rw [hD_card j2, if_neg (three_cycles_edge_disjoint hC_disj h0j2 had0),
          if_neg (three_cycles_edge_disjoint hC_disj hj12 hbd1)]
      obtain ⟨z, hz0⟩ := hD_pos i0
      obtain ⟨u, hu1⟩ := hD_pos j1
      have hzu_ne : z ≠ u := fun h => Finset.disjoint_left.mp (hD_disj h0j1) hz0 (h ▸ hu1)
      have hz_Aj2 : z ∈ A j2 := by
        obtain ⟨r, hri0, hzr⟩ := hD_in_A_other z hz0
        rcases fin3_cases_of_distinct h0j1 h0j2 hj12 r with rfl | rfl | rfl
        · exact (hri0 rfl).elim
        · have ⟨h1, _⟩ := hconseq2 h0j1 h0j2 hj12 hz0 hzr hAj1_2 hAj2_2; omega
        · exact hzr
      have hzu_edge : s(z, u) ∈ cycleSteps (C i0) :=
        (hconseq2 h0j2 h0j1 hj12.symm hz0 hz_Aj2 hAj2_2 hAj1_2).2 u hu1
      let Aall := A i0 ∪ A j1 ∪ A j2
      let Dall := D i0 ∪ D j1 ∪ D j2
      have hAall_5 : Aall.card = 5 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hA_disj h0j2, hA_disj hj12⟩),
          Finset.card_union_of_disjoint (hA_disj h0j1), hA0_1, hAj1_2, hAj2_2]
      have hDall_4 : Dall.card = 4 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD_disj h0j2, hD_disj hj12⟩),
          Finset.card_union_of_disjoint (hD_disj h0j1), hD0_1, hDj1_1, hDj2_2]
      have hex_extra : ∃ w ∈ Aall, w ∉ Dall := by
        by_contra hsub; push Not at hsub; have := card_le_card (fun w hw => hsub w hw); omega
      obtain ⟨w, hwA, hwNotD⟩ := hex_extra
      have hw_not0 : w ∉ D i0 := fun h => hwNotD (mem_union_left _ (mem_union_left _ h))
      have hw_not1 : w ∉ D j1 := fun h => hwNotD (mem_union_left _ (mem_union_right _ h))
      have hw_not2 : w ∉ D j2 := fun h => hwNotD (mem_union_right _ h)
      have hw_Aj2 : w ∈ A j2 := by
        rcases mem_union.mp hwA with hw01 | hw2
        · rcases mem_union.mp hw01 with hw0 | hw1
          · have ⟨_, h1⟩ := hconseq1_A h0j1 h0j2 hj12 hw0 hw_not1 hw_not2; omega
          · have ⟨_, h1⟩ := hconseq1_A h0j1.symm hj12 h0j2 hw1 hw_not0 hw_not2; omega
        · exact hw2
      have hwz : w ≠ z := fun h => hw_not0 (h ▸ hz0)
      have hwu : w ≠ u := fun h => hw_not1 (h ▸ hu1)
      have hAj2_eq : A j2 = {z, w} :=
        (Finset.eq_of_subset_of_card_le
          (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
          (by rw [card_pair hwz.symm, hAj2_2])).symm
      have hu_Ai0 : u ∈ A i0 := by
        obtain ⟨r, hrj1, hur⟩ := hD_in_A_other u hu1
        rcases fin3_cases_of_distinct h0j1 h0j2 hj12 r with rfl | rfl | rfl
        · exact hur
        · exact (hrj1 rfl).elim
        · rw [hAj2_eq] at hur; simp [hzu_ne.symm, hwu.symm] at hur
      -- Closed 4-circuit `{a, d, z, u}` in `C i0` omits `w ∈ C i0`!
      have hdz_edge : s(d, z) ∈ cycleSteps (C i0) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hz0).1
      have hau_edge : s(a, u) ∈ cycleSteps (C i0) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hu_Ai0).1
      have hzW : z ∉ W := (mem_sdiff.mp hz0).2
      have huW : u ∉ W := (mem_sdiff.mp hu1).2
      have hwW : w ∉ W := (mem_sdiff.mp hw_Aj2).2
      have hw_in_i0 : w ∈ C i0 :=
        hA_all j2 i0 w (mem_cycleNbrs_iff.mp (mem_sdiff.mp hw_Aj2).1) ((mem_W_iff w).not.mp hwW)
      have hclosed : ∀ v ∈ C i0, v ∈ ({a, d, z, u} : Finset V) →
          ∀ y, s(v, y) ∈ cycleSteps (C i0) → y ∈ ({a, d, z, u} : Finset V) := by
        intro v hv hv4 y hvy
        have hy_nbr : y ∈ cycleNbrs (C i0) v := mem_cycleNbrs_iff.mpr hvy
        have h2 : (cycleNbrs (C i0) v).card = 2 := card_cycleNbrs (hC_valid i0).1 (hC_valid i0).2 hv
        have hpair_eq : ∀ p q : V, p ≠ q → s(v, p) ∈ cycleSteps (C i0) → s(v, q) ∈ cycleSteps (C i0) →
            y = p ∨ y = q := fun p q hpq hp hq => by
          have heq : cycleNbrs (C i0) v = {p, q} :=
            (Finset.eq_of_subset_of_card_le
              (by intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> exact mem_cycleNbrs_iff.mpr ‹_›)
              (by rw [card_pair hpq, h2])).symm
          rw [heq] at hy_nbr; simpa using hy_nbr
        simp only [mem_insert, mem_singleton] at hv4 ⊢
        rcases hv4 with rfl | rfl | rfl | rfl
        · rcases hpair_eq d u (fun h => huW (by simp [W, h])) had0 hau_edge with rfl | rfl <;> simp
        · rcases hpair_eq a z (fun h => hzW (by simp [W, h])) (Sym2.eq_swap ▸ had0) hdz_edge with rfl | rfl <;> simp
        · rcases hpair_eq d u (fun h => huW (by simp [W, h])) (Sym2.eq_swap ▸ hdz_edge) hzu_edge with rfl | rfl <;> simp
        · rcases hpair_eq a z (fun h => hzW (by simp [W, h])) (Sym2.eq_swap ▸ hau_edge) (Sym2.eq_swap ▸ hzu_edge) with rfl | rfl <;> simp
      have hw_in_4 : w ∈ ({a, d, z, u} : Finset V) :=
        cycle_closed_subset (hC_valid i0).1 (hC_valid i0).2 (fun v => v ∈ ({a, d, z, u} : Finset V))
          ⟨a, (hmem i0).1, by simp⟩ hclosed w hw_in_i0
      simp only [mem_insert, mem_singleton] at hw_in_4
      rcases hw_in_4 with rfl | rfl | h | h
      · exact hwW (by simp [W])
      · exact hwW (by simp [W])
      · exact hwz h
      · exact hwu h
    · push Not at hbd_ex
      have hD1_2 : (D i1).card = 2 := by
        rw [hD_card i1, if_neg (three_cycles_edge_disjoint hC_disj h01 had0), if_neg (hbd_ex i1)]
      have hD2_2 : (D i2).card = 2 := by
        rw [hD_card i2, if_neg (three_cycles_edge_disjoint hC_disj h02 had0), if_neg (hbd_ex i2)]
      obtain ⟨z, hz0⟩ := hD_pos i0
      obtain ⟨r, hri0, hzr⟩ := hD_in_A_other z hz0
      rcases fin3_cases_of_distinct h01 h02 h12 r with rfl | rfl | rfl
      · exact (hri0 rfl).elim
      · have ⟨h1, _⟩ := hconseq2 h01 h02 h12 hz0 hzr hA1_2 hA2_2; omega
      · have ⟨h1, _⟩ := hconseq2 h02 h01 h12.symm hz0 hzr hA2_2 hA1_2; omega
  · push Not at had_ex
    have hA_all2 : ∀ i : Fin 3, (A i).card = 2 := fun i => by rw [hA_card i, if_neg (had_ex i)]
    by_cases hbd_ex : ∃ i0 : Fin 3, s(b, d) ∈ cycleSteps (C i0)
    · obtain ⟨i0, hbd0⟩ := hbd_ex
      obtain ⟨i1, i2, h01, h02, h12⟩ : ∃ i1 i2 : Fin 3, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 := by
        fin_cases i0
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      have hD1_2 : (D i1).card = 2 := by
        rw [hD_card i1, if_neg (had_ex i1), if_neg (three_cycles_edge_disjoint hC_disj h01 hbd0)]
      have hD2_2 : (D i2).card = 2 := by
        rw [hD_card i2, if_neg (had_ex i2), if_neg (three_cycles_edge_disjoint hC_disj h02 hbd0)]
      obtain ⟨z, hz0⟩ := hD_pos i0
      obtain ⟨r, hri0, hzr⟩ := hD_in_A_other z hz0
      rcases fin3_cases_of_distinct h01 h02 h12 r with rfl | rfl | rfl
      · exact (hri0 rfl).elim
      · have ⟨h1, _⟩ := hconseq2 h01 h02 h12 hz0 hzr (hA_all2 r) (hA_all2 i2); omega
      · have ⟨h1, _⟩ := hconseq2 h02 h01 h12.symm hz0 hzr (hA_all2 r) (hA_all2 i1); omega
    · push Not at hbd_ex
      have hD_all2 : ∀ i : Fin 3, (D i).card = 2 := fun i => by
        rw [hD_card i, if_neg (had_ex i), if_neg (hbd_ex i)]
      obtain ⟨z, hz0⟩ := hD_pos 0
      obtain ⟨r, hr0, hzr⟩ := hD_in_A_other z hz0
      fin_cases r
      · exact (hr0 rfl).elim
      · have ⟨h1, _⟩ := hconseq2 (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
          (by decide : (1 : Fin 3) ≠ 2) hz0 hzr (hA_all2 1) (hA_all2 2)
        have := hD_all2 2; omega
      · have ⟨h1, _⟩ := hconseq2 (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
          (by decide : (2 : Fin 3) ≠ 1) hz0 hzr (hA_all2 2) (hA_all2 1)
        have := hD_all2 1; omega

/-- **Three Cycles With a Missing Chord (`UNCONDITIONAL_9_14_AND_5_8.md` L158):**
    Let `[a, b, c, d]` be a 4-vertex path and `C 0, C 1, C 2` three edge-disjoint cycles all
    containing endpoint `d` and omitting chord `s(b, d)`. Then their union decomposes into
    at most `4` simple paths! -/
theorem three_cycles_missing_chord {a b c d : V} {C : Fin 3 → List V}
    (hpatch : Patch [a, b, c, d] [C 0, C 1, C 2])
    (hd : ∀ i : Fin 3, d ∈ C i)
    (hno_bd : ∀ i : Fin 3, s(b, d) ∉ cycleSteps (C i)) :
    PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4 := by
  have hC_valid : ∀ i : Fin 3, 3 ≤ (C i).length ∧ (C i).Nodup := fun i =>
    hpatch.2.2.1.1 (C i) (by fin_cases i <;> simp)
  have hw_nd : ([a, b, c, d] : List V).Nodup := hpatch.2.1
  let W : Finset V := {a, b, c, d}
  -- Step 1: Some cycle misses `a`. First-contact cut along `[a, b, c, d]` + `short`!
  by_cases hmiss_a : ∃ i : Fin 3, a ∉ C i
  · obtain ⟨i, ha_not⟩ := hmiss_a
    obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      fin_cases i
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    have hperm := perm_three_tc (C := C) hij hik hjk
    have hp := patch_perm hpatch hperm
    rw [bag_perm hperm]
    by_cases hb_in : b ∈ C i
    · have hsub_emp : cycleNbrs (C i) b ∩ W = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu; obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
        simp only [W, mem_insert, mem_singleton] at hu2
        rcases hu2 with rfl | rfl | rfl | rfl
        · exact ha_not (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hu1)).2
        · exact not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 hb_in hu1
        · exact patch_step_not_mem_cycle_tc hp List.mem_cons_self (by simp [steps]) (mem_cycleNbrs_iff.mp hu1)
        · exact hno_bd i (mem_cycleNbrs_iff.mp hu1)
      have hpos : 0 < (cycleNbrs (C i) b \ W).card := by
        rw [Finset.card_sdiff, Finset.inter_comm, hsub_emp, card_empty, Nat.sub_zero,
          card_cycleNbrs (hC_valid i).1 (hC_valid i).2 hb_in]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      obtain ⟨hy_nbr, hyW⟩ := mem_sdiff.mp hy
      obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ :=
        open_cycle_at_edge (hC_valid i).1 (hC_valid i).2 (mem_cycleNbrs_iff.mp hy_nbr)
      have ha_noto : a ∉ o := fun h => ha_not ((hom a).mp h)
      have hst : steps (a :: o) = s(a, b) :: steps o := by
        cases o with
        | nil => exact (hone rfl).elim
        | cons u t =>
          have hu : u = b := by simpa using hohd
          rw [hu]; rfl
      have hbag_eq : ↑(steps (a :: o)) + bag [y, b, c, d] [C j, C k] = bag [a, b, c, d] [C i, C j, C k] := by
        simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          ← Multiset.coe_add, hst, steps_cons_cons, steps_singleton, ← Multiset.cons_coe,
          hobag, Sym2.eq_swap (a := y) (b := b), ← Multiset.singleton_add]
        ac_rfl
      have hpatch' : Patch [y, b, c, d] [C j, C k] := by
        refine ⟨by simp, List.nodup_cons.mpr ⟨fun h => hyW (by simp only [W, mem_insert, mem_singleton]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; tauto), (List.nodup_cons.mp hw_nd).2⟩, ?_, ?_⟩
        · refine ⟨fun s hs => hp.2.2.1.1 s (List.mem_cons_of_mem _ hs), ?_⟩
          have hnd := hp.2.2.1.2
          simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hnd ⊢
          exact (Multiset.nodup_add.mp hnd).2.1
        · have hnd := hp.2.2.2; change (bag [a, b, c, d] [C i, C j, C k]).Nodup at hnd
          rw [← hbag_eq] at hnd; exact (Multiset.nodup_add.mp hnd).2.1
      rw [← hbag_eq]
      exact pathCover_cons (by have := (hC_valid i).1; simp; omega)
        (List.nodup_cons.mpr ⟨ha_noto, hond⟩)
        (short (x := d) hpatch' (by simp) (fun s hs => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> exact hd _)
          (by simp) (by simp) (by simp))
    · by_cases hc_in : c ∈ C i
      · have hsub_emp : cycleNbrs (C i) c ∩ W = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu; obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
          simp only [W, mem_insert, mem_singleton] at hu2
          rcases hu2 with rfl | rfl | rfl | rfl
          · exact ha_not (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hu1)).2
          · exact hb_in (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hu1)).2
          · exact not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 hc_in hu1
          · exact patch_step_not_mem_cycle_tc hp List.mem_cons_self (by simp [steps]) (mem_cycleNbrs_iff.mp hu1)
        have hpos : 0 < (cycleNbrs (C i) c \ W).card := by
          rw [Finset.card_sdiff, Finset.inter_comm, hsub_emp, card_empty, Nat.sub_zero,
            card_cycleNbrs (hC_valid i).1 (hC_valid i).2 hc_in]; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        obtain ⟨hy_nbr, hyW⟩ := mem_sdiff.mp hy
        obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ :=
          open_cycle_at_edge (hC_valid i).1 (hC_valid i).2 (mem_cycleNbrs_iff.mp hy_nbr)
        have ha_noto : a ∉ o := fun h => ha_not ((hom a).mp h)
        have hb_noto : b ∉ o := fun h => hb_in ((hom b).mp h)
        have hab_ne : a ≠ b := by simp [List.nodup_cons] at hw_nd; exact hw_nd.1.1
        have hst : steps (a :: b :: o) = s(a, b) :: s(b, c) :: steps o := by
          cases o with
          | nil => exact (hone rfl).elim
          | cons u t =>
          have hu : u = c := by simpa using hohd
          rw [hu]; rfl
        have hbag_eq : ↑(steps (a :: b :: o)) + bag [y, c, d] [C j, C k] = bag [a, b, c, d] [C i, C j, C k] := by
          simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            ← Multiset.coe_add, hst, steps_cons_cons, steps_singleton, ← Multiset.cons_coe,
            hobag, Sym2.eq_swap (a := y) (b := c), ← Multiset.singleton_add]
          ac_rfl
        have hpatch' : Patch [y, c, d] [C j, C k] := by
          refine ⟨by simp, List.nodup_cons.mpr ⟨fun h => hyW (by simp only [W, mem_insert, mem_singleton]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; tauto), (List.nodup_cons.mp (List.nodup_cons.mp hw_nd).2).2⟩, ?_, ?_⟩
          · refine ⟨fun s hs => hp.2.2.1.1 s (List.mem_cons_of_mem _ hs), ?_⟩
            have hnd := hp.2.2.1.2
            simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hnd ⊢
            exact (Multiset.nodup_add.mp hnd).2.1
          · have hnd := hp.2.2.2; change (bag [a, b, c, d] [C i, C j, C k]).Nodup at hnd
            rw [← hbag_eq] at hnd; exact (Multiset.nodup_add.mp hnd).2.1
        rw [← hbag_eq]
        exact pathCover_cons (by simp)
          (List.nodup_cons.mpr ⟨by simp [hab_ne, ha_noto], List.nodup_cons.mpr ⟨hb_noto, hond⟩⟩)
          (short (x := d) hpatch' (by simp) (fun s hs => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> exact hd _)
            (by simp) (by simp) (by simp))
      · -- Neither `a`, `b`, nor `c` is in `C i`; cut at `d`!
        have hsub_emp : cycleNbrs (C i) d ∩ W = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu; obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
          simp only [W, mem_insert, mem_singleton] at hu2
          rcases hu2 with rfl | rfl | rfl | rfl
          · exact ha_not (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hu1)).2
          · exact hb_in (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hu1)).2
          · exact hc_in (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hu1)).2
          · exact not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hd i) hu1
        have hpos : 0 < (cycleNbrs (C i) d \ W).card := by
          rw [Finset.card_sdiff, Finset.inter_comm, hsub_emp, card_empty, Nat.sub_zero,
            card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hd i)]; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        obtain ⟨hy_nbr, hyW⟩ := mem_sdiff.mp hy
        obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ :=
          open_cycle_at_edge (hC_valid i).1 (hC_valid i).2 (mem_cycleNbrs_iff.mp hy_nbr)
        have ha_noto : a ∉ o := fun h => ha_not ((hom a).mp h)
        have hb_noto : b ∉ o := fun h => hb_in ((hom b).mp h)
        have hc_noto : c ∉ o := fun h => hc_in ((hom c).mp h)
        have hab_ne : a ≠ b := by simp [List.nodup_cons] at hw_nd; exact hw_nd.1.1
        have hac_ne : a ≠ c := by simp [List.nodup_cons] at hw_nd; exact hw_nd.1.2.1
        have hbc_ne : b ≠ c := by simp [List.nodup_cons] at hw_nd; exact hw_nd.2.1.1
        have hst : steps (a :: b :: c :: o) = s(a, b) :: s(b, c) :: s(c, d) :: steps o := by
          cases o with
          | nil => exact (hone rfl).elim
          | cons u t =>
          have hu : u = d := by simpa using hohd
          rw [hu]; rfl
        have hbag_eq : ↑(steps (a :: b :: c :: o)) + bag [y, d] [C j, C k] = bag [a, b, c, d] [C i, C j, C k] := by
          simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            ← Multiset.coe_add, hst, steps_cons_cons, steps_singleton, ← Multiset.cons_coe,
            hobag, Sym2.eq_swap (a := y) (b := d), ← Multiset.singleton_add]
          ac_rfl
        have hpatch' : Patch [y, d] [C j, C k] := by
          refine ⟨by simp, List.nodup_cons.mpr ⟨fun h => hyW (by simp only [W, mem_insert, mem_singleton]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; tauto), List.nodup_singleton d⟩, ?_, ?_⟩
          · refine ⟨fun s hs => hp.2.2.1.1 s (List.mem_cons_of_mem _ hs), ?_⟩
            have hnd := hp.2.2.1.2
            simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hnd ⊢
            exact (Multiset.nodup_add.mp hnd).2.1
          · have hnd := hp.2.2.2; change (bag [a, b, c, d] [C i, C j, C k]).Nodup at hnd
            rw [← hbag_eq] at hnd; exact (Multiset.nodup_add.mp hnd).2.1
        rw [← hbag_eq]
        exact pathCover_cons (by simp)
          (List.nodup_cons.mpr ⟨by simp [hab_ne, hac_ne, ha_noto],
            List.nodup_cons.mpr ⟨by simp [hbc_ne, hb_noto], List.nodup_cons.mpr ⟨hc_noto, hond⟩⟩⟩)
          (short (x := d) hpatch' (by simp) (fun s hs => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> exact hd _)
            (by simp) (by simp) (by simp))
  -- Step 2: All 3 cycles contain `a` and `d`! Reverse `[a, b, c, d]` to `[d, c, b, a]` (missing `s(d, b)`).
  push Not at hmiss_a
  have hpatch_r : Patch [d, c, b, a] [C 0, C 1, C 2] := by simpa using patch_reverse hpatch
  have hno_db : ∀ i : Fin 3, s(d, b) ∉ cycleSteps (C i) := fun i h => hno_bd i (Sym2.eq_swap ▸ h)
  have hnot3 : ∀ i : Fin 3, ¬ (s(d, b) ∈ cycleSteps (C i) ∧ s(c, a) ∈ cycleSteps (C i) ∧ s(d, a) ∈ cycleSteps (C i)) :=
    fun i h => hno_db i h.1
  rw [← bag_reverse]
  change PathCover (bag [d, c, b, a] [C 0, C 1, C 2]) 4
  by_cases hA : ∀ i j : Fin 3, ∀ z, s(d, z) ∈ cycleSteps (C i) → z ∉ ([d, c, b, a] : List V) → z ∈ C j
  · by_cases hD : ∀ i j : Fin 3, ∀ z, s(a, z) ∈ cycleSteps (C i) → z ∉ ([d, c, b, a] : List V) →
        (∃ u, s(a, u) ∈ cycleSteps (C j) ∧ u ∉ ([d, c, b, a] : List V)) → z ∈ C j
    · exact three_color_cover_ad hpatch_r (fun i => ⟨hd i, hmiss_a i⟩) hno_db hA hD
    · push Not at hD
      obtain ⟨i, j, z, haz, hzW, ⟨q, haq, hqW⟩, hz_notj⟩ := hD
      have hij : i ≠ j := fun h => hz_notj (h ▸ (mem_of_mem_cycleSteps haz).2)
      let k := thirdColor i j
      obtain ⟨hik, hjk⟩ := thirdColor_ne hij
      have hperm := perm_three_tc (C := C) hij hik hjk
      have hq_orig : q ∉ ([a, b, c, d] : List V) := fun h => hqW (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h ⊢; tauto)
      have hp_orig : Patch [a, b, c, d] [C i, C j, C k] := patch_perm hpatch hperm
      have hrev_eq : bag [d, c, b, a] [C 0, C 1, C 2] = bag [a, b, c, d] [C i, C j, C k] := by
        rw [← bag_perm hperm]; simpa using (bag_reverse (p := [a, b, c, d]) (C := [C 0, C 1, C 2]))
      rw [hrev_eq]
      exact two_cycle_omission_split_tc hp_orig haz hz_notj haq hq_orig fun hp5 =>
        strong_single5_of_missing_chord_right hp5 (hd k) (hnot3 k)
  · push Not at hA
    obtain ⟨i, j, z, hdz, hzW, hz_notj⟩ := hA
    have hij : i ≠ j := fun h => hz_notj (h ▸ (mem_of_mem_cycleSteps hdz).2)
    let k := thirdColor i j
    obtain ⟨hik, hjk⟩ := thirdColor_ne hij
    have hperm := perm_three_tc (C := C) hij hik hjk
    have hp_r : Patch [d, c, b, a] [C i, C j, C k] := patch_perm hpatch_r hperm
    have hno_dc : s(d, c) ∉ cycleSteps (C j) :=
      patch_step_not_mem_cycle_tc hp_r (by simp) (by simp [steps])
    obtain ⟨q1, q2, _, _, hq12, hq1d, hq2d, hqnbr⟩ :=
      cycle_two_nbrs (hC_valid j).1 (hC_valid j).2 (hd j)
    have hq1_e : s(d, q1) ∈ cycleSteps (C j) := (hqnbr q1).mpr (Or.inl rfl)
    have hq2_e : s(d, q2) ∈ cycleSteps (C j) := (hqnbr q2).mpr (Or.inr rfl)
    have hex_q : ∃ q, s(d, q) ∈ cycleSteps (C j) ∧ q ∉ ([d, c, b, a] : List V) := by
      by_cases h1 : q1 = a
      · refine ⟨q2, hq2_e, fun hm => ?_⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact hq2d rfl
        · exact hno_dc hq2_e
        · exact hno_db j hq2_e
        · exact hq12 h1
      · refine ⟨q1, hq1_e, fun hm => ?_⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact hq1d rfl
        · exact hno_dc hq1_e
        · exact hno_db j hq1_e
        · exact h1 rfl
    obtain ⟨q, hdq, hqW⟩ := hex_q
    rw [bag_perm hperm]
    exact two_cycle_omission_split_tc hp_r hdz hz_notj hdq hqW fun hp5 =>
      strong_single5_of_missing_chord_left hp5 (hd k) (hnot3 k)

/-- **Lemma 2 (`BELOW_9_14_TOWARD_5_8_CRACK.md` §3, 3-Path Plus 4 Cycles Through Endpoint):**
    Let `[u, v, x]` be a 3-vertex path and `C` a list of `4` edge-disjoint cycles all containing
    endpoint `x` (and edge-disjoint from `[u, v, x]`). Then their union decomposes into at most
    `5` simple paths! -/
theorem path3_four_cycles {u v x : V} {C : List (List V)}
    (hpatch : Patch [u, v, x] C) (hcom : Common x C) (hlen : C.length = 4) :
    PathCover (bag [u, v, x] C) 5 := by
  let W : Finset V := {u, v, x}
  have hw_nd : ([u, v, x] : List V).Nodup := hpatch.2.1
  have huv_ne : u ≠ v := by simp [List.nodup_cons] at hw_nd; exact hw_nd.1.1
  -- Case 1: Some cycle `S ∈ C` misses `u`.
  by_cases hmiss : ∃ S ∈ C, u ∉ S
  · obtain ⟨S, hSin, hu_notS⟩ := hmiss
    obtain ⟨C', hperm, hC'l⟩ := extract_cycle hSin
    have hp := patch_perm hpatch hperm
    have hC'len : C'.length = 3 := by omega
    have hS := hp.2.2.1.1 S List.mem_cons_self
    have hcom' : Common x C' := fun c hc => hcom c (hperm.mem_iff.mpr (List.mem_cons_of_mem S hc))
    rw [bag_perm hperm]
    by_cases hv_in : v ∈ S
    · -- First contact is `v`: both `S`-neighbors of `v` lie outside `{u, v, x}`!
      have hsub_emp : cycleNbrs S v ∩ W = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw; obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
        simp only [W, mem_insert, mem_singleton] at hw2
        rcases hw2 with rfl | rfl | rfl
        · exact hu_notS (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hw1)).2
        · exact not_mem_cycleNbrs_self_of_cycle hS.1 hS.2 hv_in hw1
        · exact patch_step_not_mem_cycle_tc hp List.mem_cons_self (by simp [steps]) (mem_cycleNbrs_iff.mp hw1)
      have hpos : 0 < (cycleNbrs S v \ W).card := by
        rw [Finset.card_sdiff, Finset.inter_comm, hsub_emp, card_empty, Nat.sub_zero,
          card_cycleNbrs hS.1 hS.2 hv_in]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      obtain ⟨hy_nbr, hyW⟩ := mem_sdiff.mp hy
      obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ :=
        open_cycle_at_edge hS.1 hS.2 (mem_cycleNbrs_iff.mp hy_nbr)
      have hu_noto : u ∉ o := fun h => hu_notS ((hom u).mp h)
      have hst : steps (u :: o) = s(u, v) :: steps o := by
        cases o with
        | nil => exact (hone rfl).elim
        | cons a t =>
          have ha : a = v := by simpa using hohd
          rw [ha]; rfl
      have hbag_eq : ↑(steps (u :: o)) + bag [y, v, x] C' = bag [u, v, x] (S :: C') := by
        simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, hst, steps_cons_cons,
          steps_singleton, ← Multiset.cons_coe, hobag, Sym2.eq_swap (a := y) (b := v),
          ← Multiset.singleton_add]
        ac_rfl
      have hpatch' : Patch [y, v, x] C' := by
        refine ⟨by simp, List.nodup_cons.mpr ⟨fun h => hyW (by simp only [W, mem_insert, mem_singleton]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; tauto), (List.nodup_cons.mp hw_nd).2⟩, ?_, ?_⟩
        · refine ⟨fun c hc => hp.2.2.1.1 c (List.mem_cons_of_mem _ hc), ?_⟩
          have hnd := hp.2.2.1.2
          simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hnd ⊢
          exact (Multiset.nodup_add.mp hnd).2.1
        · have hnd := hp.2.2.2; change (bag [u, v, x] (S :: C')).Nodup at hnd
          rw [← hbag_eq] at hnd; exact (Multiset.nodup_add.mp hnd).2.1
      rw [← hbag_eq]
      exact pathCover_cons (by simp; omega) (List.nodup_cons.mpr ⟨hu_noto, hond⟩)
        (by have hsc := short (x := x) hpatch' (by simp) hcom' (by omega) (by simp) (by simp only [List.length_cons, List.length_nil]; omega)
            rwa [hC'len] at hsc)
    · -- First contact is `x`: both `S`-neighbors of `x` lie outside `{u, v, x}`!
      have hxS : x ∈ S := hcom S hSin
      have hsub_emp : cycleNbrs S x ∩ W = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw; obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
        simp only [W, mem_insert, mem_singleton] at hw2
        rcases hw2 with rfl | rfl | rfl
        · exact hu_notS (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hw1)).2
        · exact hv_in (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hw1)).2
        · exact not_mem_cycleNbrs_self_of_cycle hS.1 hS.2 hxS hw1
      have hpos : 0 < (cycleNbrs S x \ W).card := by
        rw [Finset.card_sdiff, Finset.inter_comm, hsub_emp, card_empty, Nat.sub_zero,
          card_cycleNbrs hS.1 hS.2 hxS]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      obtain ⟨hy_nbr, hyW⟩ := mem_sdiff.mp hy
      obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ :=
        open_cycle_at_edge hS.1 hS.2 (mem_cycleNbrs_iff.mp hy_nbr)
      have hu_noto : u ∉ o := fun h => hu_notS ((hom u).mp h)
      have hv_noto : v ∉ o := fun h => hv_in ((hom v).mp h)
      have hst : steps (u :: v :: o) = s(u, v) :: s(v, x) :: steps o := by
        cases o with
        | nil => exact (hone rfl).elim
        | cons a t =>
          have ha : a = x := by simpa using hohd
          rw [ha]; rfl
      have hbag_eq : ↑(steps (u :: v :: o)) + bag [y, x] C' = bag [u, v, x] (S :: C') := by
        simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, hst, steps_cons_cons,
          steps_singleton, ← Multiset.cons_coe, hobag, Sym2.eq_swap (a := y) (b := x),
          ← Multiset.singleton_add]
        ac_rfl
      have hpatch' : Patch [y, x] C' := by
        refine ⟨by simp, List.nodup_cons.mpr ⟨fun h => hyW (by simp only [W, mem_insert, mem_singleton]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; tauto), List.nodup_singleton x⟩, ?_, ?_⟩
        · refine ⟨fun c hc => hp.2.2.1.1 c (List.mem_cons_of_mem _ hc), ?_⟩
          have hnd := hp.2.2.1.2
          simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hnd ⊢
          exact (Multiset.nodup_add.mp hnd).2.1
        · have hnd := hp.2.2.2; change (bag [u, v, x] (S :: C')).Nodup at hnd
          rw [← hbag_eq] at hnd; exact (Multiset.nodup_add.mp hnd).2.1
      rw [← hbag_eq]
      exact pathCover_cons (by simp)
        (List.nodup_cons.mpr ⟨by simp [huv_ne, hu_noto], List.nodup_cons.mpr ⟨hv_noto, hond⟩⟩)
        (by have hsc := short (x := x) hpatch' (by simp) hcom' (by omega) (by simp) (by simp only [List.length_cons, List.length_nil]; omega)
            rwa [hC'len] at hsc)
  -- Case 2: All 4 cycles contain both `u` and `x`. Pick `S` owning `s(u, x)` if one exists!
  push Not at hmiss
  obtain ⟨S, hSin, hS_ux⟩ : ∃ S ∈ C, ∀ T ∈ C, s(u, x) ∈ cycleSteps T → T = S := by
    by_cases hux : ∃ S ∈ C, s(u, x) ∈ cycleSteps S
    · obtain ⟨S, hSin, hSux⟩ := hux
      refine ⟨S, hSin, fun T hTin hTux => ?_⟩
      by_contra hne
      obtain ⟨C1, hp1, _⟩ := extract_cycle hSin
      have hTin1 : T ∈ C1 := by
        have := hp1.mem_iff.mp hTin; rcases List.mem_cons.mp this with rfl | h; exact (hne rfl).elim; exact h
      have hnd := (cyclePatch_perm hpatch.2.2.1 hp1).2
      simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add, Multiset.nodup_add] at hnd
      exact Multiset.disjoint_left.mp hnd.2.2 (Multiset.mem_coe.mpr hSux)
        (Multiset.mem_coe.mpr (List.mem_flatMap.mpr ⟨T, hTin1, hTux⟩))
    · push Not at hux
      cases C with
      | nil => simp at hlen
      | cons S0 _ => exact ⟨S0, List.mem_cons_self, fun T hTin hTux => (hux T hTin hTux).elim⟩
  obtain ⟨C', hperm, hC'l⟩ := extract_cycle hSin
  have hp := patch_perm hpatch hperm
  have hS := hp.2.2.1.1 S List.mem_cons_self
  have hC'len : C'.length = 3 := by omega
  have hsub_x : cycleNbrs S u ∩ W ⊆ {x} := fun w hw => by
    obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
    simp only [W, mem_insert, mem_singleton] at hw2 ⊢
    rcases hw2 with rfl | rfl | rfl
    · exact (not_mem_cycleNbrs_self_of_cycle hS.1 hS.2 (hmiss S hSin) hw1).elim
    · exact (patch_step_not_mem_cycle_tc hp List.mem_cons_self (by simp [steps]) (mem_cycleNbrs_iff.mp hw1)).elim
    · rfl
  have hpos : 0 < (cycleNbrs S u \ W).card := by
    have := Finset.card_sdiff_add_card_inter (cycleNbrs S u) W
    have := card_cycleNbrs hS.1 hS.2 (hmiss S hSin)
    have := (card_le_card hsub_x).trans (by simp : ({x} : Finset V).card ≤ 1); omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  obtain ⟨hy_nbr, hyW⟩ := mem_sdiff.mp hy
  obtain ⟨o, holen, hond, _, _, hobag⟩ := open_cycle_at_edge hS.1 hS.2 (mem_cycleNbrs_iff.mp hy_nbr)
  have hbag_eq : ↑(steps o) + bag [y, u, v, x] C' = bag [u, v, x] (S :: C') := by
    simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, steps_cons_cons,
      steps_singleton, ← Multiset.cons_coe, hobag, Sym2.eq_swap (a := y) (b := u),
      ← Multiset.singleton_add]
    ac_rfl
  have hpatch' : Patch [y, u, v, x] C' := by
    refine ⟨by simp, List.nodup_cons.mpr ⟨fun h => hyW (by simp only [W, mem_insert, mem_singleton]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; tauto), hw_nd⟩, ?_, ?_⟩
    · refine ⟨fun c hc => hp.2.2.1.1 c (List.mem_cons_of_mem _ hc), ?_⟩
      have hnd := hp.2.2.1.2
      simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hnd ⊢
      exact (Multiset.nodup_add.mp hnd).2.1
    · have hnd := hp.2.2.2; change (bag [u, v, x] (S :: C')).Nodup at hnd
      rw [← hbag_eq] at hnd; exact (Multiset.nodup_add.mp hnd).2.1
  -- Decompose `C' = [C0, C1, C2]` and show none of them owns `s(u, x)`!
  rcases List.length_eq_three.mp hC'len with ⟨C0, C1, C2, rfl⟩
  let Cf : Fin 3 → List V := ![C0, C1, C2]
  have hC_eq : [Cf 0, Cf 1, Cf 2] = [C0, C1, C2] := rfl
  have hno_ux' : ∀ i : Fin 3, s(u, x) ∉ cycleSteps (Cf i) := by
    intro i hux_i
    have hCi_in_tail : Cf i ∈ [C0, C1, C2] := by fin_cases i <;> simp [Cf]
    have hCi_in : Cf i ∈ C := hperm.mem_iff.mpr (List.mem_cons_of_mem S hCi_in_tail)
    have hEq := hS_ux (Cf i) hCi_in hux_i
    have hnd := hp.2.2.1.2
    simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add, Multiset.nodup_add] at hnd
    have hSux : s(u, x) ∈ cycleSteps S := hEq ▸ hux_i
    exact Multiset.disjoint_left.mp hnd.2.2 (Multiset.mem_coe.mpr hSux)
      (Multiset.mem_coe.mpr (List.mem_flatMap.mpr ⟨Cf i, hCi_in_tail, hux_i⟩))
  have hcom_f : ∀ i : Fin 3, x ∈ Cf i := fun i =>
    hcom (Cf i) (hperm.mem_iff.mpr (List.mem_cons_of_mem S (by fin_cases i <;> simp [Cf])))
  rw [bag_perm hperm, ← hbag_eq]
  exact pathCover_cons (by omega) hond
    (three_cycles_missing_chord (C := Cf) (by rwa [hC_eq]) hcom_f hno_ux')

/-! ### Helper for Two-Centre Lemma: Elementary Matching & 5-Vertex Edge Bound -/

/-- An intersecting family of non-diagonal edges covering a 4-vertex set `A` is a star! -/
private lemma intersecting_edges_covering_four_is_star {E : Finset (Sym2 V)} {A : Finset V}
    (hnd : ∀ e ∈ E, ¬ e.IsDiag)
    (hcov : ∀ v ∈ A, ∃ e ∈ E, v ∈ e)
    (hA4 : 4 ≤ A.card)
    (hint : ∀ e1 ∈ E, ∀ e2 ∈ E, ∃ w : V, w ∈ e1 ∧ w ∈ e2) :
    ∃ w : V, ∀ e ∈ E, w ∈ e := by
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨e0, he0, _⟩ := hcov v0 hv0
  rcases sym2_exists_eq e0 with ⟨p, q, rfl⟩
  have hpq : p ≠ q := by simpa [Sym2.mk_isDiag_iff] using hnd s(p, q) he0
  by_cases hp : ∀ e ∈ E, p ∈ e
  · exact ⟨p, hp⟩
  · by_cases hq : ∀ e ∈ E, q ∈ e
    · exact ⟨q, hq⟩
    · exfalso
      push Not at hp hq
      obtain ⟨e1, he1, hp_not1⟩ := hp
      obtain ⟨e2, he2, hq_not2⟩ := hq
      -- `e1` meets `s(p, q)` away from `p`, so `q ∈ e1`, write `e1 = s(q, t)`!
      obtain ⟨w1, hw10, hw11⟩ := hint s(p, q) he0 e1 he1
      have hq1 : q ∈ e1 := by
        simp only [Sym2.mem_iff] at hw10
        rcases hw10 with rfl | rfl; exact (hp_not1 hw11).elim; exact hw11
      rcases sym2_exists_eq e1 with ⟨a1, b1, rfl⟩
      have hq_ab1 : q = a1 ∨ q = b1 := Sym2.mem_iff.mp hq1
      obtain ⟨t, he1_eq⟩ : ∃ t, s(a1, b1) = s(q, t) := by
        rcases hq_ab1 with rfl | rfl; exact ⟨b1, rfl⟩; exact ⟨a1, Sym2.eq_swap⟩
      rw [he1_eq] at he1 hp_not1
      have hqt : q ≠ t := by simpa [Sym2.mk_isDiag_iff] using hnd s(q, t) he1
      have hpt : p ≠ t := fun h => hp_not1 (by simp [h])
      -- `e2` meets `s(p, q)` away from `q` (so `p ∈ e2`) AND meets `s(q, t)` away from `q` (so `t ∈ e2`)!
      obtain ⟨w2, hw20, hw22⟩ := hint s(p, q) he0 e2 he2
      have hp2 : p ∈ e2 := by
        simp only [Sym2.mem_iff] at hw20
        rcases hw20 with rfl | rfl; exact hw22; exact (hq_not2 hw22).elim
      obtain ⟨w3, hw31, hw32⟩ := hint s(q, t) he1 e2 he2
      have ht2 : t ∈ e2 := by
        simp only [Sym2.mem_iff] at hw31
        rcases hw31 with rfl | rfl; exact (hq_not2 hw32).elim; exact hw32
      have he2_eq : e2 = s(p, t) := by
        rcases sym2_exists_eq e2 with ⟨a2, b2, rfl⟩
        simp only [Sym2.mem_iff] at hp2 ht2
        rcases hp2 with rfl | rfl <;> rcases ht2 with rfl | rfl
        · exact (hpt rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hpt rfl).elim
      rw [he2_eq] at he2
      -- Every `e ∈ E` meets all 3 triangle edges `s(p, q), s(q, t), s(p, t)`, so every vertex in `e` lies in `{p, q, t}`!
      have hA_sub : A ⊆ {p, q, t} := by
        intro v hv
        obtain ⟨e, he, hve⟩ := hcov v hv
        by_contra hv_not
        simp only [mem_insert, mem_singleton, not_or] at hv_not
        rcases sym2_exists_eq e with ⟨x1, x2, rfl⟩
        obtain ⟨y, hy_eq⟩ : ∃ y, s(x1, x2) = s(v, y) := by
          rcases Sym2.mem_iff.mp hve with rfl | rfl; exact ⟨x2, rfl⟩; exact ⟨x1, Sym2.eq_swap⟩
        rw [hy_eq] at he
        obtain ⟨u1, hu1a, hu1b⟩ := hint s(p, q) he0 s(v, y) he
        obtain ⟨u2, hu2a, hu2b⟩ := hint s(q, t) he1 s(v, y) he
        obtain ⟨u3, hu3a, hu3b⟩ := hint s(p, t) he2 s(v, y) he
        simp only [Sym2.mem_iff] at hu1a hu1b hu2a hu2b hu3a hu3b
        have hy_pq : y = p ∨ y = q := by
          rcases hu1b with rfl | rfl
          · rcases hu1a with h | h; exact (hv_not.1 h).elim; exact (hv_not.2.1 h).elim
          · exact hu1a
        have hy_qt : y = q ∨ y = t := by
          rcases hu2b with rfl | rfl
          · rcases hu2a with h | h; exact (hv_not.2.1 h).elim; exact (hv_not.2.2 h).elim
          · exact hu2a
        have hy_pt : y = p ∨ y = t := by
          rcases hu3b with rfl | rfl
          · rcases hu3a with h | h; exact (hv_not.1 h).elim; exact (hv_not.2.2 h).elim
          · exact hu3a
        rcases hy_pq with rfl | rfl
        · rcases hy_qt with h | h; exact hpq h; exact hpt h
        · rcases hy_pt with h | h; exact hpq h.symm; exact hqt h
      have hle3 : ({p, q, t} : Finset V).card ≤ 3 := by
        have h1 := Finset.card_insert_le p ({q, t} : Finset V)
        have h2 := Finset.card_insert_le q ({t} : Finset V); simp at h2; omega
      have := card_le_card hA_sub; omega

/-- At most `10` distinct non-diagonal unordered pairs have both endpoints in a 5-element set! -/
private lemma card_nondiag_sym2_in_five_le {U : Finset V} (hU : U.card ≤ 5) {E : Finset (Sym2 V)}
    (hsub : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ U) :
    E.card ≤ 10 := by
  let f : Sym2 V → Finset V := fun e => U.filter (· ∈ e)
  have hf_sub : E.image f ⊆ U.powersetCard 2 := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := mem_image.mp hs
    rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    have ⟨hnd, hmem⟩ := hsub s(a, b) he
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hEq : f s(a, b) = {a, b} := by
      ext w; simp only [f, mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> exact hmem _ (by simp), h⟩⟩
    rw [mem_powersetCard, hEq]
    refine ⟨fun w hw => ?_, card_pair hab⟩
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact hmem _ (by simp)
  have hf_inj : Set.InjOn f E := by
    intro e1 he1 e2 he2 hEq
    rcases sym2_exists_eq e1 with ⟨a1, b1, rfl⟩
    rcases sym2_exists_eq e2 with ⟨a2, b2, rfl⟩
    have h1 : ∀ w, w ∈ f s(a1, b1) ↔ w = a1 ∨ w = b1 := fun w => by
      simp only [f, mem_filter, Sym2.mem_iff]
      exact ⟨fun h => h.2, fun h => ⟨(hsub _ he1).2 w (by simpa using h), h⟩⟩
    have h2 : ∀ w, w ∈ f s(a2, b2) ↔ w = a2 ∨ w = b2 := fun w => by
      simp only [f, mem_filter, Sym2.mem_iff]
      exact ⟨fun h => h.2, fun h => ⟨(hsub _ he2).2 w (by simpa using h), h⟩⟩
    have ha1 : a1 = a2 ∨ a1 = b2 := (h2 a1).mp (hEq ▸ (h1 a1).mpr (Or.inl rfl))
    have hb1 : b1 = a2 ∨ b1 = b2 := (h2 b1).mp (hEq ▸ (h1 b1).mpr (Or.inr rfl))
    have hab1 : a1 ≠ b1 := by simpa [Sym2.mk_isDiag_iff] using (hsub _ he1).1
    have hab2 : a2 ≠ b2 := by simpa [Sym2.mk_isDiag_iff] using (hsub _ he2).1
    rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
    · exact (hab1 rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hab1 rfl).elim
  have hch : U.card.choose 2 ≤ Nat.choose 5 2 := Nat.choose_le_choose 2 hU
  have h10 : Nat.choose 5 2 = 10 := by decide
  calc E.card = (E.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ (U.powersetCard 2).card := card_le_card hf_sub
    _ = U.card.choose 2 := Finset.card_powersetCard 2 U
    _ ≤ 10 := h10 ▸ hch

/-- Helper: open a single cycle `S` at endpoint `x` of `[x, u, z]` when `s(x, z) ∉ cycleSteps S`. -/
private lemma open_single_at_x {x u z : V} {S : List V} {C' : List (List V)} {k : ℕ}
    (hpatch : Patch [x, u, z] (S :: C')) (hxS : x ∈ S)
    (hno_xz : s(x, z) ∉ cycleSteps S)
    (hnext : ∀ a : V, a ∉ ([x, u, z] : List V) → Patch [a, x, u, z] C' →
      PathCover (bag [a, x, u, z] C') k) :
    PathCover (bag [x, u, z] (S :: C')) (k + 1) := by
  have hS := hpatch.2.2.1.1 S List.mem_cons_self
  let W : Finset V := {x, u, z}
  have hsub_emp : cycleNbrs S x ∩ W = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
    obtain ⟨hw1, hw2⟩ := mem_inter.mp hw; simp only [W, mem_insert, mem_singleton] at hw2
    rcases hw2 with rfl | rfl | rfl
    · exact not_mem_cycleNbrs_self_of_cycle hS.1 hS.2 hxS hw1
    · exact patch_step_not_mem_cycle_tc hpatch List.mem_cons_self (by simp [steps]) (mem_cycleNbrs_iff.mp hw1)
    · exact hno_xz (mem_cycleNbrs_iff.mp hw1)
  have hpos : 0 < (cycleNbrs S x \ W).card := by
    rw [Finset.card_sdiff, Finset.inter_comm, hsub_emp, card_empty, Nat.sub_zero,
      card_cycleNbrs hS.1 hS.2 hxS]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨ha_nbr, haW⟩ := mem_sdiff.mp ha
  have ha_not : a ∉ ([x, u, z] : List V) := fun h => haW (by simp only [W, mem_insert, mem_singleton]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; tauto)
  obtain ⟨o, holen, hond, _, _, hobag⟩ := open_cycle_at_edge hS.1 hS.2 (mem_cycleNbrs_iff.mp ha_nbr)
  have hbag_eq : ↑(steps o) + bag [a, x, u, z] C' = bag [x, u, z] (S :: C') := by
    simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, steps_cons_cons,
      steps_singleton, ← Multiset.cons_coe, hobag, Sym2.eq_swap (a := a) (b := x),
      ← Multiset.singleton_add]
    ac_rfl
  have hpatch' : Patch [a, x, u, z] C' := by
    refine ⟨by simp, List.nodup_cons.mpr ⟨ha_not, hpatch.2.1⟩, ?_, ?_⟩
    · refine ⟨fun c hc => hpatch.2.2.1.1 c (List.mem_cons_of_mem _ hc), ?_⟩
      have hnd := hpatch.2.2.1.2
      simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hnd ⊢
      exact (Multiset.nodup_add.mp hnd).2.1
    · have hnd := hpatch.2.2.2; change (bag [x, u, z] (S :: C')).Nodup at hnd
      rw [← hbag_eq] at hnd; exact (Multiset.nodup_add.mp hnd).2.1
  rw [← hbag_eq]
  exact pathCover_cons (by omega) hond (hnext a ha_not hpatch')

/-- Helper: two-cycle omission split at `x` of `[x, u, z]` with `[R1, R2, T1, T2]`. -/
private lemma two_centre_omission_x {x u z r s : V} {R1 R2 T1 T2 : List V}
    (hpatch : Patch [x, u, z] [R1, R2, T1, T2])
    (hT1z : z ∈ T1) (hT2z : z ∈ T2)
    (hR1xr : s(x, r) ∈ cycleSteps R1) (hr_notR2 : r ∉ R2)
    (hR2xs : s(x, s) ∈ cycleSteps R2) (hs_not : s ∉ ([x, u, z] : List V)) :
    PathCover (bag [x, u, z] [R1, R2, T1, T2]) 5 := by
  have hR1 := hpatch.2.2.1.1 R1 (by simp)
  have hR2 := hpatch.2.2.1.1 R2 (by simp)
  obtain ⟨o1, ho1len, ho1nd, _, _, ho1bag⟩ := open_cycle_at_edge hR1.1 hR1.2 hR1xr
  obtain ⟨o2, ho2len, ho2nd, ho2m, ⟨ho2ne, ho2hd, _⟩, ho2bag⟩ := open_cycle_at_edge hR2.1 hR2.2 hR2xs
  have hr_noto2 : r ∉ o2 := fun h => hr_notR2 ((ho2m r).mp h)
  have hst2 : steps (r :: o2) = s(r, x) :: steps o2 := by
    cases o2 with
    | nil => exact (ho2ne rfl).elim
    | cons a t =>
      have ha : a = x := by simpa using ho2hd
      rw [ha]; rfl
  have hbag_eq : ↑(steps o1) + (↑(steps (r :: o2)) + bag [s, x, u, z] [T1, T2]) =
      bag [x, u, z] [R1, R2, T1, T2] := by
    simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← Multiset.coe_add, hst2, steps_cons_cons, steps_singleton, ← Multiset.cons_coe,
      ho1bag, ho2bag, Sym2.eq_swap (a := r) (b := x), Sym2.eq_swap (a := s) (b := x),
      ← Multiset.singleton_add]
    ac_rfl
  have hpatch' : Patch [s, x, u, z] [T1, T2] := by
    refine ⟨by simp, List.nodup_cons.mpr ⟨hs_not, hpatch.2.1⟩, ?_, ?_⟩
    · refine ⟨fun c hc => hpatch.2.2.1.1 c (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc ⊢; tauto), ?_⟩
      have hnd := hpatch.2.2.1.2
      simp only [cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add] at hnd ⊢
      exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnd).2.1).2.1
    · have hnd := hpatch.2.2.2; change (bag [x, u, z] [R1, R2, T1, T2]).Nodup at hnd
      rw [← hbag_eq] at hnd; exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnd).2.1).2.1
  rw [← hbag_eq]
  exact pathCover_cons (by omega) ho1nd
    (pathCover_cons (by simp; omega) (List.nodup_cons.mpr ⟨hr_noto2, ho2nd⟩)
      (short (x := z) hpatch' (by simp) (fun c hc => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc; rcases hc with rfl | rfl; exact hT1z; exact hT2z)
        (by simp) (by simp) (by simp)))

/-- **Two-Centre Lemma (`UNCONDITIONAL_9_14_AND_5_8.md` L645):**
    Let `[x, u, z]` be a 3-vertex path, `Cx` a list of `≤ 2` cycles through `x`, `Cz` a list of
    `≤ 2` cycles through `z`, all pairwise edge-disjoint and omitting `s(x, z)`. Then their union
    decomposes into at most `Cx.length + Cz.length + 1` simple paths! -/
theorem two_centre_cycles {x u z : V} {Cx Cz : List (List V)}
    (hpatch : Patch [x, u, z] (Cx ++ Cz))
    (hCx_le : Cx.length ≤ 2) (hCz_le : Cz.length ≤ 2)
    (hCx : Common x Cx) (hCz : Common z Cz)
    (hno_xz : ∀ S ∈ Cx ++ Cz, s(x, z) ∉ cycleSteps S) :
    PathCover (bag [x, u, z] (Cx ++ Cz)) (Cx.length + Cz.length + 1) := by
  -- Handle `Cx = []` or `Cz = []` immediately by `short` (or path alone if both empty)!
  by_cases hCx0 : Cx = []
  · subst hCx0
    by_cases hCz0 : Cz = []
    · subst hCz0
      exact ⟨[[x, u, z]], by simp, fun p hp => by simp at hp; subst hp; exact ⟨by simp, hpatch.2.1⟩,
        by simp [bag, cyclesBag]⟩
    · have hpos : 1 ≤ Cz.length := by cases Cz with | nil => exact (hCz0 rfl).elim | cons _ _ => simp
      simpa using short (x := z) hpatch (by simp) hCz hpos (by simp) (by simp; omega)
  by_cases hCz0 : Cz = []
  · subst hCz0
    have hpos : 1 ≤ Cx.length := by cases Cx with | nil => exact (hCx0 rfl).elim | cons _ _ => simp
    simpa using short (x := x) (by simpa using hpatch) (by simp) hCx hpos (by simp) (by simp; omega)
  -- Both `Cx` and `Cz` are nonempty! Handle `Cx.length = 1` or `Cz.length = 1`.
  by_cases hCx1 : Cx.length = 1
  · rcases List.length_eq_one_iff.mp hCx1 with ⟨S, rfl⟩
    have hpos_z : 1 ≤ Cz.length := by cases Cz with | nil => exact (hCz0 rfl).elim | cons _ _ => simp
    have hcov := open_single_at_x (S := S) (C' := Cz) (k := Cz.length + 1)
      (by simpa using hpatch) (hCx S List.mem_cons_self) (hno_xz S List.mem_cons_self) fun a _ hp' =>
      short (x := z) hp' (by simp) hCz hpos_z (by simp) (by simp; omega)
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcov
  by_cases hCz1 : Cz.length = 1
  · rcases List.length_eq_one_iff.mp hCz1 with ⟨T, rfl⟩
    have hpos_x : 1 ≤ Cx.length := by cases Cx with | nil => exact (hCx0 rfl).elim | cons _ _ => simp
    have hperm : (Cx ++ [T]).Perm (T :: Cx) := List.perm_append_comm
    have hp_r : Patch [z, u, x] (T :: Cx) := by simpa using patch_perm (patch_reverse hpatch) hperm
    have hcov := open_single_at_x (S := T) (C' := Cx) (k := Cx.length + 1)
      hp_r (hCz T List.mem_cons_self)
      (fun h => hno_xz T (List.mem_append_right Cx List.mem_cons_self) (Sym2.eq_swap ▸ h))
      fun a _ hp' => short (x := x) hp' (by simp) hCx hpos_x (by simp) (by simp; omega)
    have hbeq : bag [z, u, x] (T :: Cx) = bag [x, u, z] (Cx ++ [T]) := by
      rw [← bag_perm hperm]; simpa using (bag_reverse (p := [x, u, z]) (C := Cx ++ [T]))
    rw [← hbeq]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hcov
  -- Hard case: `Cx.length = 2` and `Cz.length = 2`!
  have hCx2 : Cx.length = 2 := by
    have : 1 ≤ Cx.length := by cases Cx with | nil => exact (hCx0 rfl).elim | cons _ _ => simp
    omega
  have hCz2 : Cz.length = 2 := by
    have : 1 ≤ Cz.length := by cases Cz with | nil => exact (hCz0 rfl).elim | cons _ _ => simp
    omega
  rcases List.length_eq_two.mp hCx2 with ⟨R1, R2, rfl⟩
  rcases List.length_eq_two.mp hCz2 with ⟨T1, T2, rfl⟩
  change PathCover (bag [x, u, z] [R1, R2, T1, T2]) 5
  have hp4 : Patch [x, u, z] [R1, R2, T1, T2] := by simpa using hpatch
  have hR1x : x ∈ R1 := hCx R1 (by simp)
  have hR2x : x ∈ R2 := hCx R2 (by simp)
  have hT1z : z ∈ T1 := hCz T1 (by simp)
  have hT2z : z ∈ T2 := hCz T2 (by simp)
  have hno_xz4 : ∀ S ∈ ([R1, R2, T1, T2] : List (List V)), s(x, z) ∉ cycleSteps S := fun S hS =>
    hno_xz S (by simpa using hS)
  -- Subcase A: Some `R_i` contains `z`, or some `T_j` contains `x` -> move to opposite family + `three_cycles_missing_chord`!
  have hswap_z : ∀ (Ra Rb : List V), ([R1, R2, T1, T2] : List (List V)).Perm [Ra, Rb, T1, T2] →
      x ∈ Ra → z ∈ Rb → PathCover (bag [x, u, z] [R1, R2, T1, T2]) 5 := by
    intro Ra Rb hperm hRax hRbz
    rw [bag_perm hperm]
    exact open_single_at_x (patch_perm hp4 hperm) hRax
      (hno_xz4 Ra (hperm.mem_iff.mpr (by simp))) fun a _ hp' =>
      three_cycles_missing_chord (C := ![Rb, T1, T2]) hp'
        (fun i => by fin_cases i <;> assumption)
        (fun i => hno_xz4 (![Rb, T1, T2] i) (hperm.mem_iff.mpr (by fin_cases i <;> simp)))
  by_cases hR2z : z ∈ R2
  · exact hswap_z R1 R2 (List.Perm.refl _) hR1x hR2z
  by_cases hR1z : z ∈ R1
  · exact hswap_z R2 R1 (List.Perm.swap R2 R1 [T1, T2]) hR2x hR1z
  have hswap_x : ∀ (Ta Tb : List V), ([R1, R2, T1, T2] : List (List V)).Perm [Ta, Tb, R1, R2] →
      z ∈ Ta → x ∈ Tb → PathCover (bag [x, u, z] [R1, R2, T1, T2]) 5 := by
    intro Ta Tb hperm hTaz hTbx
    have hp_r : Patch [z, u, x] [Ta, Tb, R1, R2] := by simpa using patch_perm (patch_reverse hp4) hperm
    have hbeq : bag [z, u, x] [Ta, Tb, R1, R2] = bag [x, u, z] [R1, R2, T1, T2] := by
      rw [← bag_perm hperm]; simpa using (bag_reverse (p := [x, u, z]) (C := [R1, R2, T1, T2]))
    rw [← hbeq]
    exact open_single_at_x hp_r hTaz
      (fun h => hno_xz4 Ta (hperm.mem_iff.mpr (by simp)) (Sym2.eq_swap ▸ h)) fun a _ hp' =>
      three_cycles_missing_chord (C := ![Tb, R1, R2]) hp'
        (fun i => by fin_cases i <;> assumption)
        (fun i h => hno_xz4 (![Tb, R1, R2] i) (hperm.mem_iff.mpr (by fin_cases i <;> simp)) (Sym2.eq_swap ▸ h))
  by_cases hT2x : x ∈ T2
  · have hperm : ([R1, R2, T1, T2] : List (List V)).Perm [T1, T2, R1, R2] := by
      simpa using List.perm_append_comm (l₁ := [R1, R2]) (l₂ := [T1, T2])
    exact hswap_x T1 T2 hperm hT1z hT2x
  by_cases hT1x : x ∈ T1
  · have hperm : ([R1, R2, T1, T2] : List (List V)).Perm [T2, T1, R1, R2] := by
      have h1 : ([R1, R2, T1, T2] : List (List V)).Perm [T1, T2, R1, R2] := by
        simpa using List.perm_append_comm (l₁ := [R1, R2]) (l₂ := [T1, T2])
      exact h1.trans (List.Perm.swap _ _ _)
    exact hswap_x T2 T1 hperm hT2z hT1x
  -- Now `z ∉ R1, z ∉ R2, x ∉ T1, x ∉ T2`!
  have hR1 := hp4.2.2.1.1 R1 (by simp)
  have hR2 := hp4.2.2.1.1 R2 (by simp)
  have hT1 := hp4.2.2.1.1 T1 (by simp)
  have hT2 := hp4.2.2.1.1 T2 (by simp)
  -- Helper: cycle neighbors of `x` in `R1, R2` avoid `{x, u, z}`, and cycle neighbors of `z` in `T1, T2` avoid `{x, u, z}`!
  have hR_notW : ∀ S ∈ ([R1, R2] : List (List V)), ∀ r ∈ cycleNbrs S x, r ∉ ([x, u, z] : List V) := by
    intro S hS r hr hm
    have hSin4 : S ∈ ([R1, R2, T1, T2] : List (List V)) := by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS ⊢; tauto
    have hSv := hp4.2.2.1.1 S hSin4
    have hxS : x ∈ S := by rcases List.mem_cons.mp hS with rfl | h; exact hR1x; rw [List.mem_singleton.mp h]; exact hR2x
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact not_mem_cycleNbrs_self_of_cycle hSv.1 hSv.2 hxS hr
    · exact patch_step_not_mem_cycle_tc hp4 hSin4 (by simp [steps]) (mem_cycleNbrs_iff.mp hr)
    · exact hno_xz4 S hSin4 (mem_cycleNbrs_iff.mp hr)
  have hT_notW : ∀ S ∈ ([T1, T2] : List (List V)), ∀ t ∈ cycleNbrs S z, t ∉ ([x, u, z] : List V) := by
    intro S hS t ht hm
    have hSin4 : S ∈ ([R1, R2, T1, T2] : List (List V)) := by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS ⊢; tauto
    have hSv := hp4.2.2.1.1 S hSin4
    have hzS : z ∈ S := by rcases List.mem_cons.mp hS with rfl | h; exact hT1z; rw [List.mem_singleton.mp h]; exact hT2z
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hno_xz4 S hSin4 (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp ht)
    · exact patch_step_not_mem_cycle_tc hp4 hSin4 (by simp [steps]) (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp ht)
    · exact not_mem_cycleNbrs_self_of_cycle hSv.1 hSv.2 hzS ht
  -- Subcase B: Omission split at `x` or `z`!
  by_cases hR1_in_R2 : ∀ r ∈ cycleNbrs R1 x, r ∈ R2
  swap
  · push Not at hR1_in_R2; obtain ⟨r, hr1, hr_not2⟩ := hR1_in_R2
    obtain ⟨s, hs2⟩ := Finset.card_pos.mp (by rw [card_cycleNbrs hR2.1 hR2.2 hR2x]; omega : 0 < (cycleNbrs R2 x).card)
    exact two_centre_omission_x hp4 hT1z hT2z (mem_cycleNbrs_iff.mp hr1) hr_not2
      (mem_cycleNbrs_iff.mp hs2) (hR_notW R2 (by simp) s hs2)
  by_cases hR2_in_R1 : ∀ r ∈ cycleNbrs R2 x, r ∈ R1
  swap
  · push Not at hR2_in_R1; obtain ⟨r, hr2, hr_not1⟩ := hR2_in_R1
    obtain ⟨s, hs1⟩ := Finset.card_pos.mp (by rw [card_cycleNbrs hR1.1 hR1.2 hR1x]; omega : 0 < (cycleNbrs R1 x).card)
    have hperm : ([R1, R2, T1, T2] : List (List V)).Perm [R2, R1, T1, T2] := List.Perm.swap _ _ _
    rw [bag_perm hperm]
    exact two_centre_omission_x (patch_perm hp4 hperm) hT1z hT2z (mem_cycleNbrs_iff.mp hr2) hr_not1
      (mem_cycleNbrs_iff.mp hs1) (hR_notW R1 (by simp) s hs1)
  have hperm_rev : ([R1, R2, T1, T2] : List (List V)).Perm [T1, T2, R1, R2] := by
    simpa using List.perm_append_comm (l₁ := [R1, R2]) (l₂ := [T1, T2])
  have hp4_r : Patch [z, u, x] [T1, T2, R1, R2] := by simpa using patch_perm (patch_reverse hp4) hperm_rev
  have hbeq_r : bag [z, u, x] [T1, T2, R1, R2] = bag [x, u, z] [R1, R2, T1, T2] := by
    rw [← bag_perm hperm_rev]; simpa using (bag_reverse (p := [x, u, z]) (C := [R1, R2, T1, T2]))
  by_cases hT1_in_T2 : ∀ t ∈ cycleNbrs T1 z, t ∈ T2
  swap
  · push Not at hT1_in_T2; obtain ⟨t, ht1, ht_not2⟩ := hT1_in_T2
    obtain ⟨s, hs2⟩ := Finset.card_pos.mp (by rw [card_cycleNbrs hT2.1 hT2.2 hT2z]; omega : 0 < (cycleNbrs T2 z).card)
    rw [← hbeq_r]
    exact two_centre_omission_x hp4_r hR1x hR2x (mem_cycleNbrs_iff.mp ht1) ht_not2 (mem_cycleNbrs_iff.mp hs2)
      (fun hm => hT_notW T2 (by simp) s hs2 (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm ⊢; tauto))
  by_cases hT2_in_T1 : ∀ t ∈ cycleNbrs T2 z, t ∈ T1
  swap
  · push Not at hT2_in_T1; obtain ⟨t, ht2, ht_not1⟩ := hT2_in_T1
    obtain ⟨s, hs1⟩ := Finset.card_pos.mp (by rw [card_cycleNbrs hT1.1 hT1.2 hT1z]; omega : 0 < (cycleNbrs T1 z).card)
    have hperm2 : ([T1, T2, R1, R2] : List (List V)).Perm [T2, T1, R1, R2] := List.Perm.swap _ _ _
    rw [← hbeq_r, bag_perm hperm2]
    exact two_centre_omission_x (patch_perm hp4_r hperm2) hR1x hR2x (mem_cycleNbrs_iff.mp ht2) ht_not1 (mem_cycleNbrs_iff.mp hs1)
      (fun hm => hT_notW T1 (by simp) s hs1 (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm ⊢; tauto))
  -- Subcase C: Every vertex of `A` lies on both `R1, R2`, and every vertex of `D` lies on both `T1, T2`!
  -- Extract pairwise edge-disjointness of `[R1, R2, T1, T2]`.
  have hdisj4 : ∀ (S1 S2 : List V),
      (S1 = R1 ∧ S2 = R2) ∨ (S1 = R1 ∧ S2 = T1) ∨ (S1 = R1 ∧ S2 = T2) ∨
      (S1 = R2 ∧ S2 = T1) ∨ (S1 = R2 ∧ S2 = T2) ∨ (S1 = T1 ∧ S2 = T2) →
      ∀ e ∈ cycleSteps S1, e ∉ cycleSteps S2 := by
    have hnd := hp4.2.2.1.2
    have hlist : (cycleSteps R1 ++ cycleSteps R2 ++ cycleSteps T1 ++ cycleSteps T2).Nodup := by
      simpa [cyclesBag, List.append_assoc] using Multiset.coe_nodup.mp hnd
    rw [List.nodup_append, List.nodup_append, List.nodup_append] at hlist
    obtain ⟨⟨⟨_, _, hR12⟩, _, h12_T1⟩, _, h123_T2⟩ := hlist
    intro S1 S2 hcase e he1 he2
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hR12 e he1 e he2 rfl
    · exact h12_T1 e (List.mem_append_left _ he1) e he2 rfl
    · exact h123_T2 e (List.mem_append_left _ (List.mem_append_left _ he1)) e he2 rfl
    · exact h12_T1 e (List.mem_append_right _ he1) e he2 rfl
    · exact h123_T2 e (List.mem_append_left _ (List.mem_append_right _ he1)) e he2 rfl
    · exact h123_T2 e (List.mem_append_right _ he1) e he2 rfl
  let A1 := cycleNbrs R1 x; let A2 := cycleNbrs R2 x; let A := A1 ∪ A2
  let D1 := cycleNbrs T1 z; let D2 := cycleNbrs T2 z; let D := D1 ∪ D2
  have hdisj_A12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun w h1 h2 =>
    hdisj4 R1 R2 (Or.inl ⟨rfl, rfl⟩) s(x, w) (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2)
  have hdisj_D12 : Disjoint D1 D2 := Finset.disjoint_left.mpr fun w h1 h2 =>
    hdisj4 T1 T2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) s(z, w) (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2)
  have hA4 : A.card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj_A12, card_cycleNbrs hR1.1 hR1.2 hR1x, card_cycleNbrs hR2.1 hR2.2 hR2x]
  have hD4 : D.card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj_D12, card_cycleNbrs hT1.1 hT1.2 hT1z, card_cycleNbrs hT2.1 hT2.2 hT2z]
  -- Define available 2-edge extension families `M` (at `x`) and `N` (at `z`)!
  let M : Finset (Sym2 V) :=
    (A1.biUnion fun r => ((cycleNbrs R2 r).erase u).image fun s => s(r, s)) ∪
    (A2.biUnion fun r => ((cycleNbrs R1 r).erase u).image fun s => s(r, s))
  let N : Finset (Sym2 V) :=
    (D1.biUnion fun t => ((cycleNbrs T2 t).erase u).image fun w => s(t, w)) ∪
    (D2.biUnion fun t => ((cycleNbrs T1 t).erase u).image fun w => s(t, w))
  have hM_spec : ∀ e ∈ M, ∃ (Ra Rb : List V) (r s : V),
      ((Ra = R1 ∧ Rb = R2) ∨ (Ra = R2 ∧ Rb = R1)) ∧
      e = s(r, s) ∧ s(x, r) ∈ cycleSteps Ra ∧ s(r, s) ∈ cycleSteps Rb ∧
      r ≠ s ∧ r ∉ ([x, u, z] : List V) ∧ s ∉ ([x, u, z] : List V) := by
    intro e he
    rcases mem_union.mp he with h1 | h2
    · obtain ⟨r, hr, hs_im⟩ := mem_biUnion.mp h1
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hs_im
      obtain ⟨hsu, hs_nbr⟩ := mem_erase.mp hs
      have hrW : r ∉ ([x, u, z] : List V) := hR_notW R1 (by simp) r hr
      have hrs : r ≠ s := fun h => not_mem_cycleNbrs_self_of_cycle hR2.1 hR2.2 (hR1_in_R2 r hr) (h ▸ hs_nbr)
      have hsW : s ∉ ([x, u, z] : List V) := fun hm => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with hEq | hEq | hEq
        · exact hdisj4 R1 R2 (Or.inl ⟨rfl, rfl⟩) s(x, r) (mem_cycleNbrs_iff.mp hr) (hEq ▸ Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hs_nbr)
        · exact hsu hEq
        · exact hR2z (hEq ▸ (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hs_nbr)).2)
      exact ⟨R1, R2, r, s, Or.inl ⟨rfl, rfl⟩, rfl, mem_cycleNbrs_iff.mp hr, mem_cycleNbrs_iff.mp hs_nbr, hrs, hrW, hsW⟩
    · obtain ⟨r, hr, hs_im⟩ := mem_biUnion.mp h2
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hs_im
      obtain ⟨hsu, hs_nbr⟩ := mem_erase.mp hs
      have hrW : r ∉ ([x, u, z] : List V) := hR_notW R2 (by simp) r hr
      have hrs : r ≠ s := fun h => not_mem_cycleNbrs_self_of_cycle hR1.1 hR1.2 (hR2_in_R1 r hr) (h ▸ hs_nbr)
      have hsW : s ∉ ([x, u, z] : List V) := fun hm => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with hEq | hEq | hEq
        · exact hdisj4 R1 R2 (Or.inl ⟨rfl, rfl⟩) s(x, r) (hEq ▸ Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hs_nbr) (mem_cycleNbrs_iff.mp hr)
        · exact hsu hEq
        · exact hR1z (hEq ▸ (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hs_nbr)).2)
      exact ⟨R2, R1, r, s, Or.inr ⟨rfl, rfl⟩, rfl, mem_cycleNbrs_iff.mp hr, mem_cycleNbrs_iff.mp hs_nbr, hrs, hrW, hsW⟩
  have hN_spec : ∀ e ∈ N, ∃ (Ta Tb : List V) (t w : V),
      ((Ta = T1 ∧ Tb = T2) ∨ (Ta = T2 ∧ Tb = T1)) ∧
      e = s(t, w) ∧ s(z, t) ∈ cycleSteps Ta ∧ s(t, w) ∈ cycleSteps Tb ∧
      t ≠ w ∧ t ∉ ([x, u, z] : List V) ∧ w ∉ ([x, u, z] : List V) := by
    intro e he
    rcases mem_union.mp he with h1 | h2
    · obtain ⟨t, ht, hw_im⟩ := mem_biUnion.mp h1
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hw_im
      obtain ⟨hwu, hw_nbr⟩ := mem_erase.mp hw
      have htW : t ∉ ([x, u, z] : List V) := hT_notW T1 (by simp) t ht
      have htw : t ≠ w := fun h => not_mem_cycleNbrs_self_of_cycle hT2.1 hT2.2 (hT1_in_T2 t ht) (h ▸ hw_nbr)
      have hwW : w ∉ ([x, u, z] : List V) := fun hm => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with hEq | hEq | hEq
        · exact hT2x (hEq ▸ (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hw_nbr)).2)
        · exact hwu hEq
        · exact hdisj4 T1 T2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) s(z, t)
            (mem_cycleNbrs_iff.mp ht) (hEq ▸ Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hw_nbr)
      exact ⟨T1, T2, t, w, Or.inl ⟨rfl, rfl⟩, rfl, mem_cycleNbrs_iff.mp ht, mem_cycleNbrs_iff.mp hw_nbr, htw, htW, hwW⟩
    · obtain ⟨t, ht, hw_im⟩ := mem_biUnion.mp h2
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hw_im
      obtain ⟨hwu, hw_nbr⟩ := mem_erase.mp hw
      have htW : t ∉ ([x, u, z] : List V) := hT_notW T2 (by simp) t ht
      have htw : t ≠ w := fun h => not_mem_cycleNbrs_self_of_cycle hT1.1 hT1.2 (hT2_in_T1 t ht) (h ▸ hw_nbr)
      have hwW : w ∉ ([x, u, z] : List V) := fun hm => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with hEq | hEq | hEq
        · exact hT1x (hEq ▸ (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hw_nbr)).2)
        · exact hwu hEq
        · exact hdisj4 T1 T2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) s(z, t)
            (hEq ▸ Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hw_nbr) (mem_cycleNbrs_iff.mp ht)
      exact ⟨T2, T1, t, w, Or.inr ⟨rfl, rfl⟩, rfl, mem_cycleNbrs_iff.mp ht, mem_cycleNbrs_iff.mp hw_nbr, htw, htW, hwW⟩
  -- If some `e1 ∈ M` and `e2 ∈ N` are vertex-disjoint, output 5 paths immediately!
  by_cases hdisj_MN : ∃ e1 ∈ M, ∃ e2 ∈ N, ∀ q : V, ¬ (q ∈ e1 ∧ q ∈ e2)
  · obtain ⟨e1, he1, e2, he2, hno_q⟩ := hdisj_MN
    obtain ⟨Ra, Rb, r, s, hRab, rfl, hxr, hrs_e, hrs, hrW, hsW⟩ := hM_spec e1 he1
    obtain ⟨Ta, Tb, t, w, hTab, rfl, hzt, htw_e, htw, htW, hwW⟩ := hN_spec e2 he2
    have hRa : 3 ≤ Ra.length ∧ Ra.Nodup := by rcases hRab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hR1; exact hR2
    have hRb : 3 ≤ Rb.length ∧ Rb.Nodup := by rcases hRab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hR2; exact hR1
    have hTa : 3 ≤ Ta.length ∧ Ta.Nodup := by rcases hTab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hT1; exact hT2
    have hTb : 3 ≤ Tb.length ∧ Tb.Nodup := by rcases hTab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hT2; exact hT1
    obtain ⟨oRa, hoRalen, hoRand, _, _, hoRabag⟩ := open_cycle_at_edge hRa.1 hRa.2 hxr
    obtain ⟨oRb, hoRblen, hoRbnd, _, _, hoRbbag⟩ := open_cycle_at_edge hRb.1 hRb.2 hrs_e
    obtain ⟨oTa, hoTalen, hoTand, _, _, hoTabag⟩ := open_cycle_at_edge hTa.1 hTa.2 hzt
    obtain ⟨oTb, hoTblen, hoTbnd, _, _, hoTbbag⟩ := open_cycle_at_edge hTb.1 hTb.2 htw_e
    have hrt : r ≠ t := fun h => hno_q r ⟨by simp, by simp [h]⟩
    have hrw : r ≠ w := fun h => hno_q r ⟨by simp, by simp [h]⟩
    have hst : s ≠ t := fun h => hno_q s ⟨by simp, by simp [h]⟩
    have hsw : s ≠ w := fun h => hno_q s ⟨by simp, by simp [h]⟩
    have h7nd : ([s, r, x, u, z, t, w] : List V).Nodup := by
      have hxuz := hp4.2.1
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hxuz hrW hsW htW hwW ⊢
      exact ⟨⟨hrs.symm, hsW.1, hsW.2.1, hsW.2.2, hst, hsw⟩,
        ⟨hrW.1, hrW.2.1, hrW.2.2, hrt, hrw⟩,
        ⟨hxuz.1.1, hxuz.1.2, Ne.symm htW.1, Ne.symm hwW.1⟩,
        ⟨hxuz.2.1, Ne.symm htW.2.1, Ne.symm hwW.2.1⟩,
        ⟨Ne.symm htW.2.2, Ne.symm hwW.2.2⟩,
        ⟨htw, by simp⟩⟩
    have hperm_all : ([R1, R2, T1, T2] : List (List V)).Perm [Ra, Rb, Ta, Tb] := by
      rcases hRab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hTab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact List.Perm.refl _
      · exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
      · exact List.Perm.swap _ _ _
      · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
    rw [bag_perm hperm_all]
    refine ⟨[oRa, oRb, oTa, oTb, [s, r, x, u, z, t, w]], by simp, fun p hp => ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by omega, hoRand⟩
      · exact ⟨by omega, hoRbnd⟩
      · exact ⟨by omega, hoTand⟩
      · exact ⟨by omega, hoTbnd⟩
      · exact ⟨by simp, h7nd⟩
    · simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ← Multiset.coe_add, steps_cons_cons, steps_singleton, ← Multiset.cons_coe,
        hoRabag, hoRbbag, hoTabag, hoTbbag,
        Sym2.eq_swap (a := s) (b := r), Sym2.eq_swap (a := r) (b := x),
        ← Multiset.singleton_add]
      ac_rfl
  -- Otherwise every `e1 ∈ M` meets every `e2 ∈ N` -> derive `12 ≤ 10` contradiction!
  exfalso
  push Not at hdisj_MN
  have hM_cov : ∀ r ∈ A, ∃ e ∈ M, r ∈ e := by
    intro r hr
    rcases mem_union.mp hr with hr1 | hr2
    · have hpos : 0 < ((cycleNbrs R2 r).erase u).card := by
        have := card_cycleNbrs hR2.1 hR2.2 (hR1_in_R2 r hr1)
        by_cases hu : u ∈ cycleNbrs R2 r
        · rw [card_erase_of_mem hu, this]; omega
        · rw [Finset.erase_eq_of_notMem hu, this]; omega
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      exact ⟨s(r, s), mem_union_left _ (mem_biUnion.mpr ⟨r, hr1, mem_image.mpr ⟨s, hs, rfl⟩⟩), by simp⟩
    · have hpos : 0 < ((cycleNbrs R1 r).erase u).card := by
        have := card_cycleNbrs hR1.1 hR1.2 (hR2_in_R1 r hr2)
        by_cases hu : u ∈ cycleNbrs R1 r
        · rw [card_erase_of_mem hu, this]; omega
        · rw [Finset.erase_eq_of_notMem hu, this]; omega
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      exact ⟨s(r, s), mem_union_right _ (mem_biUnion.mpr ⟨r, hr2, mem_image.mpr ⟨s, hs, rfl⟩⟩), by simp⟩
  have hN_cov : ∀ t ∈ D, ∃ e ∈ N, t ∈ e := by
    intro t ht
    rcases mem_union.mp ht with ht1 | ht2
    · have hpos : 0 < ((cycleNbrs T2 t).erase u).card := by
        have := card_cycleNbrs hT2.1 hT2.2 (hT1_in_T2 t ht1)
        by_cases hu : u ∈ cycleNbrs T2 t
        · rw [card_erase_of_mem hu, this]; omega
        · rw [Finset.erase_eq_of_notMem hu, this]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨s(t, w), mem_union_left _ (mem_biUnion.mpr ⟨t, ht1, mem_image.mpr ⟨w, hw, rfl⟩⟩), by simp⟩
    · have hpos : 0 < ((cycleNbrs T1 t).erase u).card := by
        have := card_cycleNbrs hT1.1 hT1.2 (hT2_in_T1 t ht2)
        by_cases hu : u ∈ cycleNbrs T1 t
        · rw [card_erase_of_mem hu, this]; omega
        · rw [Finset.erase_eq_of_notMem hu, this]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨s(t, w), mem_union_right _ (mem_biUnion.mpr ⟨t, ht2, mem_image.mpr ⟨w, hw, rfl⟩⟩), by simp⟩
  -- Both `M` and `N` contain two vertex-disjoint edges!
  have hM_match : ∃ e1 ∈ M, ∃ e2 ∈ M, ∀ q : V, ¬ (q ∈ e1 ∧ q ∈ e2) := by
    by_contra hno; push Not at hno
    obtain ⟨w, hw_star⟩ := intersecting_edges_covering_four_is_star
      (fun e he => by obtain ⟨_, _, r, s, _, rfl, _, _, hrs, _, _⟩ := hM_spec e he; simpa [Sym2.mk_isDiag_iff])
      hM_cov (by omega) hno
    -- Pick `A_i` avoiding `w`; its two vertices form a closed 4-cycle `{r1, r2, u, w}` on the opposite `R`-cycle omitting `x`!
    have h4cyc_absurd : ∀ (Ra Rb : List V),
        ((Ra = R1 ∧ Rb = R2) ∨ (Ra = R2 ∧ Rb = R1)) →
        w ∉ cycleNbrs Ra x → False := by
      intro Ra Rb hRab hw_not
      have hRa : 3 ≤ Ra.length ∧ Ra.Nodup := by rcases hRab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hR1; exact hR2
      have hRb : 3 ≤ Rb.length ∧ Rb.Nodup := by rcases hRab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hR2; exact hR1
      have hRax : x ∈ Ra := by rcases hRab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hR1x; exact hR2x
      have hRbx : x ∈ Rb := by rcases hRab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hR2x; exact hR1x
      have hRa_in_Rb : ∀ r ∈ cycleNbrs Ra x, r ∈ Rb := by
        rcases hRab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hR1_in_R2; exact hR2_in_R1
      obtain ⟨r1, r2, hr12, hEq⟩ := Finset.card_eq_two.mp (card_cycleNbrs hRa.1 hRa.2 hRax)
      have hr1 : r1 ∈ cycleNbrs Ra x := hEq ▸ mem_insert_self r1 {r2}
      have hr2 : r2 ∈ cycleNbrs Ra x := hEq ▸ mem_insert_of_mem (mem_singleton_self r2)
      have hr1_ne_w : r1 ≠ w := fun h => hw_not (h ▸ hr1)
      have hr2_ne_w : r2 ≠ w := fun h => hw_not (h ▸ hr2)
      have hsub_uw : ∀ r ∈ ({r1, r2} : Finset V), cycleNbrs Rb r ⊆ {u, w} := by
        intro r hr s hs
        have hrA : r ∈ cycleNbrs Ra x := hEq ▸ hr
        have hr_new : r ≠ w := fun h => hw_not (h ▸ hrA)
        by_cases hsu : s = u
        · simp [hsu]
        · have hsM : s(r, s) ∈ M := by
            rcases hRab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact mem_union_left _ (mem_biUnion.mpr ⟨r, hrA, mem_image.mpr ⟨s, mem_erase.mpr ⟨hsu, hs⟩, rfl⟩⟩)
            · exact mem_union_right _ (mem_biUnion.mpr ⟨r, hrA, mem_image.mpr ⟨s, mem_erase.mpr ⟨hsu, hs⟩, rfl⟩⟩)
          have hwin := hw_star s(r, s) hsM
          simp only [Sym2.mem_iff] at hwin
          rcases hwin with h | h
          · exact (hr_new h.symm).elim
          · simp [h]
      have hEq_r1 : cycleNbrs Rb r1 = {u, w} := by
        have hsub := hsub_uw r1 (by simp)
        have h2 := card_cycleNbrs hRb.1 hRb.2 (hRa_in_Rb r1 hr1)
        have huw : u ≠ w := fun h => by
          have hle1 : ({u, w} : Finset V).card ≤ 1 := by rw [h]; simp
          have := (card_le_card hsub); omega
        exact Finset.eq_of_subset_of_card_le hsub (by rw [card_pair huw, h2])
      have hEq_r2 : cycleNbrs Rb r2 = {u, w} := by
        have hsub := hsub_uw r2 (by simp)
        have h2 := card_cycleNbrs hRb.1 hRb.2 (hRa_in_Rb r2 hr2)
        have huw : u ≠ w := fun h => by
          have hle1 : ({u, w} : Finset V).card ≤ 1 := by rw [h]; simp
          have := (card_le_card hsub); omega
        exact Finset.eq_of_subset_of_card_le hsub (by rw [card_pair huw, h2])
      have hEq_u : cycleNbrs Rb u = {r1, r2} := by
        have hsub : ({r1, r2} : Finset V) ⊆ cycleNbrs Rb u := fun v hv => by
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp (hEq_r1 ▸ mem_insert_self u {w}))
          · exact mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp (hEq_r2 ▸ mem_insert_self u {w}))
        have hle := card_cycleNbrs_le_two hRb.1 hRb.2 u
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hr12]; omega)).symm
      have hEq_w : cycleNbrs Rb w = {r1, r2} := by
        have hsub : ({r1, r2} : Finset V) ⊆ cycleNbrs Rb w := fun v hv => by
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp (hEq_r1 ▸ mem_insert_of_mem (mem_singleton_self w)))
          · exact mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp (hEq_r2 ▸ mem_insert_of_mem (mem_singleton_self w)))
        have hle := card_cycleNbrs_le_two hRb.1 hRb.2 w
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hr12]; omega)).symm
      have hx_in4 : x ∈ ({r1, r2, u, w} : Finset V) :=
        cycle_closed_subset hRb.1 hRb.2 (fun v => v ∈ ({r1, r2, u, w} : Finset V))
          ⟨r1, hRa_in_Rb r1 hr1, by simp⟩
          (fun v _ hv4 y hvy => by
            have hy : y ∈ cycleNbrs Rb v := mem_cycleNbrs_iff.mpr hvy
            simp only [mem_insert, mem_singleton] at hv4 ⊢
            rcases hv4 with rfl | rfl | rfl | rfl
            · rw [hEq_r1] at hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp
            · rw [hEq_r2] at hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp
            · rw [hEq_u] at hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp
            · rw [hEq_w] at hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp)
          x hRbx
      have hxw : x ≠ w := by
        obtain ⟨e, he, _⟩ := hM_cov r1 (by rcases hRab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact mem_union_left _ hr1; exact mem_union_right _ hr1)
        obtain ⟨_, _, r', s', _, rfl, _, _, _, hr'W, hs'W⟩ := hM_spec e he
        have hw_in := hw_star s(r', s') he; simp only [Sym2.mem_iff] at hw_in
        rcases hw_in with rfl | rfl
        · exact fun h => hr'W (by simp [h])
        · exact fun h => hs'W (by simp [h])
      have hxu : x ≠ u := by have := hp4.2.1; simp [List.nodup_cons] at this; exact this.1.1
      simp only [mem_insert, mem_singleton] at hx_in4
      rcases hx_in4 with h | h | h | h
      · exact not_mem_cycleNbrs_self_of_cycle hRa.1 hRa.2 hRax (h ▸ hr1)
      · exact not_mem_cycleNbrs_self_of_cycle hRa.1 hRa.2 hRax (h ▸ hr2)
      · exact hxu h
      · exact hxw h
    by_cases hw1 : w ∈ A1
    · exact h4cyc_absurd R2 R1 (Or.inr ⟨rfl, rfl⟩) (Finset.disjoint_left.mp hdisj_A12 hw1)
    · exact h4cyc_absurd R1 R2 (Or.inl ⟨rfl, rfl⟩) hw1
  have hN_match : ∃ e1 ∈ N, ∃ e2 ∈ N, ∀ q : V, ¬ (q ∈ e1 ∧ q ∈ e2) := by
    by_contra hno; push Not at hno
    obtain ⟨w, hw_star⟩ := intersecting_edges_covering_four_is_star
      (fun e he => by obtain ⟨_, _, t, s, _, rfl, _, _, hts, _, _⟩ := hN_spec e he; simpa [Sym2.mk_isDiag_iff])
      hN_cov (by omega) hno
    have h4cyc_absurd : ∀ (Ta Tb : List V),
        ((Ta = T1 ∧ Tb = T2) ∨ (Ta = T2 ∧ Tb = T1)) →
        w ∉ cycleNbrs Ta z → False := by
      intro Ta Tb hTab hw_not
      have hTa : 3 ≤ Ta.length ∧ Ta.Nodup := by rcases hTab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hT1; exact hT2
      have hTb : 3 ≤ Tb.length ∧ Tb.Nodup := by rcases hTab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hT2; exact hT1
      have hTaz : z ∈ Ta := by rcases hTab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hT1z; exact hT2z
      have hTbz : z ∈ Tb := by rcases hTab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hT2z; exact hT1z
      have hTa_in_Tb : ∀ t ∈ cycleNbrs Ta z, t ∈ Tb := by
        rcases hTab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hT1_in_T2; exact hT2_in_T1
      obtain ⟨t1, t2, ht12, hEq⟩ := Finset.card_eq_two.mp (card_cycleNbrs hTa.1 hTa.2 hTaz)
      have ht1 : t1 ∈ cycleNbrs Ta z := hEq ▸ mem_insert_self t1 {t2}
      have ht2 : t2 ∈ cycleNbrs Ta z := hEq ▸ mem_insert_of_mem (mem_singleton_self t2)
      have hsub_uw : ∀ t ∈ ({t1, t2} : Finset V), cycleNbrs Tb t ⊆ {u, w} := by
        intro t ht s hs
        have htD : t ∈ cycleNbrs Ta z := hEq ▸ ht
        have ht_new : t ≠ w := fun h => hw_not (h ▸ htD)
        by_cases hsu : s = u
        · simp [hsu]
        · have hsN : s(t, s) ∈ N := by
            rcases hTab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact mem_union_left _ (mem_biUnion.mpr ⟨t, htD, mem_image.mpr ⟨s, mem_erase.mpr ⟨hsu, hs⟩, rfl⟩⟩)
            · exact mem_union_right _ (mem_biUnion.mpr ⟨t, htD, mem_image.mpr ⟨s, mem_erase.mpr ⟨hsu, hs⟩, rfl⟩⟩)
          have hwin := hw_star s(t, s) hsN; simp only [Sym2.mem_iff] at hwin
          rcases hwin with h | h; exact (ht_new h.symm).elim; simp [h]
      have hEq_t1 : cycleNbrs Tb t1 = {u, w} := by
        have hsub := hsub_uw t1 (by simp)
        have h2 := card_cycleNbrs hTb.1 hTb.2 (hTa_in_Tb t1 ht1)
        have huw : u ≠ w := fun h => by have : ({u, w} : Finset V).card ≤ 1 := by rw [h]; simp
                                        have := card_le_card hsub; omega
        exact Finset.eq_of_subset_of_card_le hsub (by rw [card_pair huw, h2])
      have hEq_t2 : cycleNbrs Tb t2 = {u, w} := by
        have hsub := hsub_uw t2 (by simp)
        have h2 := card_cycleNbrs hTb.1 hTb.2 (hTa_in_Tb t2 ht2)
        have huw : u ≠ w := fun h => by have : ({u, w} : Finset V).card ≤ 1 := by rw [h]; simp
                                        have := card_le_card hsub; omega
        exact Finset.eq_of_subset_of_card_le hsub (by rw [card_pair huw, h2])
      have hEq_u : cycleNbrs Tb u = {t1, t2} := by
        have hsub : ({t1, t2} : Finset V) ⊆ cycleNbrs Tb u := fun v hv => by
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp (hEq_t1 ▸ mem_insert_self u {w}))
          · exact mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp (hEq_t2 ▸ mem_insert_self u {w}))
        have hle := card_cycleNbrs_le_two hTb.1 hTb.2 u
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_pair ht12]; omega)).symm
      have hEq_w : cycleNbrs Tb w = {t1, t2} := by
        have hsub : ({t1, t2} : Finset V) ⊆ cycleNbrs Tb w := fun v hv => by
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp (hEq_t1 ▸ mem_insert_of_mem (mem_singleton_self w)))
          · exact mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp (hEq_t2 ▸ mem_insert_of_mem (mem_singleton_self w)))
        have hle := card_cycleNbrs_le_two hTb.1 hTb.2 w
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_pair ht12]; omega)).symm
      have hz_in4 : z ∈ ({t1, t2, u, w} : Finset V) :=
        cycle_closed_subset hTb.1 hTb.2 (fun v => v ∈ ({t1, t2, u, w} : Finset V))
          ⟨t1, hTa_in_Tb t1 ht1, by simp⟩
          (fun v _ hv4 y hvy => by
            have hy : y ∈ cycleNbrs Tb v := mem_cycleNbrs_iff.mpr hvy
            simp only [mem_insert, mem_singleton] at hv4 ⊢
            rcases hv4 with rfl | rfl | rfl | rfl
            · rw [hEq_t1] at hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp
            · rw [hEq_t2] at hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp
            · rw [hEq_u] at hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp
            · rw [hEq_w] at hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp)
          z hTbz
      have hzw : z ≠ w := by
        obtain ⟨e, he, _⟩ := hN_cov t1 (by rcases hTab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact mem_union_left _ ht1; exact mem_union_right _ ht1)
        obtain ⟨_, _, t', s', _, rfl, _, _, _, ht'W, hs'W⟩ := hN_spec e he
        have hw_in := hw_star s(t', s') he; simp only [Sym2.mem_iff] at hw_in
        rcases hw_in with rfl | rfl
        · exact fun h => ht'W (by simp [h])
        · exact fun h => hs'W (by simp [h])
      have hzu : z ≠ u := by have := hp4.2.1; simp [List.nodup_cons] at this; exact Ne.symm this.2
      simp only [mem_insert, mem_singleton] at hz_in4
      rcases hz_in4 with h | h | h | h
      · exact not_mem_cycleNbrs_self_of_cycle hTa.1 hTa.2 hTaz (h ▸ ht1)
      · exact not_mem_cycleNbrs_self_of_cycle hTa.1 hTa.2 hTaz (h ▸ ht2)
      · exact hzu h
      · exact hzw h
    by_cases hw1 : w ∈ D1
    · exact h4cyc_absurd T2 T1 (Or.inr ⟨rfl, rfl⟩) (Finset.disjoint_left.mp hdisj_D12 hw1)
    · exact h4cyc_absurd T1 T2 (Or.inl ⟨rfl, rfl⟩) hw1
  -- Both `M` and `N` lie inside a single 4-vertex set `Q = A = D`!
  obtain ⟨em1, hem1, em2, hem2, hm_disj⟩ := hM_match
  obtain ⟨_, _, q1, q2, _, rfl, _, _, hq12, _, _⟩ := hM_spec em1 hem1
  obtain ⟨_, _, q3, q4, _, rfl, _, _, hq34, _, _⟩ := hM_spec em2 hem2
  let Q : Finset V := {q1, q2, q3, q4}
  have hN_in_Q : ∀ e ∈ N, ∀ v ∈ e, v ∈ Q := by
    intro e he v hv
    obtain ⟨a, ha1, ha2⟩ := hdisj_MN s(q1, q2) hem1 e he
    obtain ⟨b, hb1, hb2⟩ := hdisj_MN s(q3, q4) hem2 e he
    have hab : a ≠ b := fun h => hm_disj a ⟨ha1, h ▸ hb1⟩
    rcases sym2_exists_eq e with ⟨v1, v2, rfl⟩
    simp only [Sym2.mem_iff] at ha1 hb1 ha2 hb2 hv
    have hv_ab : v = a ∨ v = b := by
      rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
      · exact (hab rfl).elim
      · exact hv
      · exact hv.symm
      · exact (hab rfl).elim
    simp only [Q, mem_insert, mem_singleton]
    rcases hv_ab with rfl | rfl
    · rcases ha1 with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    · rcases hb1 with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨en1, hen1, en2, hen2, hn_disj⟩ := hN_match
  have hM_in_Q : ∀ e ∈ M, ∀ v ∈ e, v ∈ Q := by
    intro e he v hv
    obtain ⟨a, ha1, ha2⟩ := hdisj_MN e he en1 hen1
    obtain ⟨b, hb1, hb2⟩ := hdisj_MN e he en2 hen2
    have hab : a ≠ b := fun h => hn_disj a ⟨ha2, h ▸ hb2⟩
    rcases sym2_exists_eq e with ⟨v1, v2, rfl⟩
    simp only [Sym2.mem_iff] at ha1 hb1 hv
    have hv_ab : v = a ∨ v = b := by
      rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
      · exact (hab rfl).elim
      · exact hv
      · exact hv.symm
      · exact (hab rfl).elim
    rcases hv_ab with rfl | rfl
    · exact hN_in_Q en1 hen1 v ha2
    · exact hN_in_Q en2 hen2 v hb2
  -- Define `U5 = insert u Q` (`|U5| ≤ 5`) and count `≥ 3` edges in `U5` from each of `R1, R2, T1, T2`!
  let U5 : Finset V := insert u Q
  have hU5_card : U5.card ≤ 5 := by
    have h0 : U5.card ≤ Q.card + 1 := Finset.card_insert_le u Q
    have h1 : Q.card ≤ ({q2, q3, q4} : Finset V).card + 1 := Finset.card_insert_le q1 _
    have h2 : ({q2, q3, q4} : Finset V).card ≤ ({q3, q4} : Finset V).card + 1 := Finset.card_insert_le q2 _
    have h3 : ({q3, q4} : Finset V).card ≤ ({q4} : Finset V).card + 1 := Finset.card_insert_le q3 _
    simp at h3; omega
  have h3_edges_in_U5 : ∀ (S : List V) (P2 : Finset V),
      3 ≤ S.length → S.Nodup → P2.card = 2 →
      (∀ v ∈ P2, v ∈ S ∧ v ∈ Q ∧ ∀ y ∈ cycleNbrs S v, y ∈ U5) →
      3 ≤ ((cycleSteps S).toFinset.filter fun e => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ U5).card := by
    intro S P2 hSlen hSnd hP2 hspec
    obtain ⟨v1, v2, hv12, rfl⟩ := Finset.card_eq_two.mp hP2
    have h1 := hspec v1 (by simp); have h2 := hspec v2 (by simp)
    let E1 : Finset (Sym2 V) := (cycleNbrs S v1).image fun y => s(v1, y)
    let E2 : Finset (Sym2 V) := (cycleNbrs S v2).image fun y => s(v2, y)
    have hE1_2 : E1.card = 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩; exact h; rfl),
        card_cycleNbrs hSlen hSnd h1.1]
    have hE2_2 : E2.card = 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨rfl, rfl⟩; exact h; rfl),
        card_cycleNbrs hSlen hSnd h2.1]
    have hinter_le1 : (E1 ∩ E2).card ≤ 1 := by
      have hsub : E1 ∩ E2 ⊆ {s(v1, v2)} := by
        intro e he
        obtain ⟨he1, he2⟩ := mem_inter.mp he
        obtain ⟨y1, hy1, rfl⟩ := mem_image.mp he1
        obtain ⟨y2, hy2, hEq⟩ := mem_image.mp he2
        rw [Sym2.eq_iff] at hEq; simp only [mem_singleton]
        rcases hEq with ⟨h, _⟩ | ⟨rfl, rfl⟩
        · exact (hv12 h.symm).elim
        · rfl
      exact (card_le_card hsub).trans (by simp)
    have hU_ge3 : 3 ≤ (E1 ∪ E2).card := by
      have := Finset.card_union_add_card_inter E1 E2; omega
    have hsub_F : E1 ∪ E2 ⊆ (cycleSteps S).toFinset.filter fun e => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ U5 := by
      intro e he
      rcases mem_union.mp he with h | h
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
        refine mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_cycleNbrs_iff.mp hy), ?_, ?_⟩
        · rw [Sym2.mk_isDiag_iff]; exact fun hEq => not_mem_cycleNbrs_self_of_cycle hSlen hSnd h1.1 (hEq ▸ hy)
        · intro w hw; simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl; exact mem_insert_of_mem h1.2.1; exact h1.2.2 w hy
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
        refine mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_cycleNbrs_iff.mp hy), ?_, ?_⟩
        · rw [Sym2.mk_isDiag_iff]; exact fun hEq => not_mem_cycleNbrs_self_of_cycle hSlen hSnd h2.1 (hEq ▸ hy)
        · intro w hw; simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl; exact mem_insert_of_mem h2.2.1; exact h2.2.2 w hy
    exact hU_ge3.trans (card_le_card hsub_F)
  let F : List V → Finset (Sym2 V) := fun S => (cycleSteps S).toFinset.filter fun e => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ U5
  have hFR1 : 3 ≤ (F R1).card := h3_edges_in_U5 R1 A2 hR1.1 hR1.2 (card_cycleNbrs hR2.1 hR2.2 hR2x) fun v hv => by
    refine ⟨hR2_in_R1 v hv, ?_, fun y hy => ?_⟩
    · obtain ⟨e, he, hve⟩ := hM_cov v (mem_union_right _ hv); exact hM_in_Q e he v hve
    · by_cases hyu : y = u; simp [U5, hyu]
      exact mem_insert_of_mem (hM_in_Q s(v, y) (mem_union_right _ (mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨y, mem_erase.mpr ⟨hyu, hy⟩, rfl⟩⟩)) y (by simp))
  have hFR2 : 3 ≤ (F R2).card := h3_edges_in_U5 R2 A1 hR2.1 hR2.2 (card_cycleNbrs hR1.1 hR1.2 hR1x) fun v hv => by
    refine ⟨hR1_in_R2 v hv, ?_, fun y hy => ?_⟩
    · obtain ⟨e, he, hve⟩ := hM_cov v (mem_union_left _ hv); exact hM_in_Q e he v hve
    · by_cases hyu : y = u; simp [U5, hyu]
      exact mem_insert_of_mem (hM_in_Q s(v, y) (mem_union_left _ (mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨y, mem_erase.mpr ⟨hyu, hy⟩, rfl⟩⟩)) y (by simp))
  have hFT1 : 3 ≤ (F T1).card := h3_edges_in_U5 T1 D2 hT1.1 hT1.2 (card_cycleNbrs hT2.1 hT2.2 hT2z) fun v hv => by
    refine ⟨hT2_in_T1 v hv, ?_, fun y hy => ?_⟩
    · obtain ⟨e, he, hve⟩ := hN_cov v (mem_union_right _ hv); exact hN_in_Q e he v hve
    · by_cases hyu : y = u; simp [U5, hyu]
      exact mem_insert_of_mem (hN_in_Q s(v, y) (mem_union_right _ (mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨y, mem_erase.mpr ⟨hyu, hy⟩, rfl⟩⟩)) y (by simp))
  have hFT2 : 3 ≤ (F T2).card := h3_edges_in_U5 T2 D1 hT2.1 hT2.2 (card_cycleNbrs hT1.1 hT1.2 hT1z) fun v hv => by
    refine ⟨hT1_in_T2 v hv, ?_, fun y hy => ?_⟩
    · obtain ⟨e, he, hve⟩ := hN_cov v (mem_union_left _ hv); exact hN_in_Q e he v hve
    · by_cases hyu : y = u; simp [U5, hyu]
      exact mem_insert_of_mem (hN_in_Q s(v, y) (mem_union_left _ (mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨y, mem_erase.mpr ⟨hyu, hy⟩, rfl⟩⟩)) y (by simp))
  have hF_disj : ∀ S1 S2 : List V,
      (S1 = R1 ∧ S2 = R2) ∨ (S1 = R1 ∧ S2 = T1) ∨ (S1 = R1 ∧ S2 = T2) ∨
      (S1 = R2 ∧ S2 = T1) ∨ (S1 = R2 ∧ S2 = T2) ∨ (S1 = T1 ∧ S2 = T2) →
      Disjoint (F S1) (F S2) := fun S1 S2 hc =>
    Finset.disjoint_left.mpr fun e h1 h2 =>
      hdisj4 S1 S2 hc e (List.mem_toFinset.mp (mem_filter.mp h1).1) (List.mem_toFinset.mp (mem_filter.mp h2).1)
  have h12 : 12 ≤ (F R1 ∪ F R2 ∪ F T1 ∪ F T2).card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨hF_disj R1 T2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), hF_disj R2 T2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩,
          hF_disj T1 T2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hF_disj R1 T1 (Or.inr (Or.inl ⟨rfl, rfl⟩)), hF_disj R2 T1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩),
      Finset.card_union_of_disjoint (hF_disj R1 R2 (Or.inl ⟨rfl, rfl⟩))]
    omega
  have hle10 : (F R1 ∪ F R2 ∪ F T1 ∪ F T2).card ≤ 10 :=
    card_nondiag_sym2_in_five_le hU5_card fun e he => by
      simp only [mem_union, F, mem_filter] at he
      rcases he with ((h | h) | h) | h <;> exact h.2
  omega

end CyclePrimitives

/-! ## Section 2: Graph Restorations (`Shared odd nbr`, `Five contacts`, `K6 hx=1/3`, `hx=2`, `Move B`, `Toggle dh`) -/

section GraphRestorations

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Helper: exact two-element list of endpoints of a nonempty path. -/
private lemma pathEnds_eq_pair {p : List V} (hne : p ≠ []) :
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
/-- Helper: positive endpoint count `0 < ends P w` yields a path index `i` whose head or last is `w`. -/
private lemma exists_path_end_of_ends_pos {P : List (List V)}
    (hne_all : ∀ p ∈ P, p ≠ []) {w : V} (hw : 0 < ends P w) :
    ∃ (i : Fin P.length),
      (P[i]).head (hne_all _ (List.getElem_mem i.isLt)) = w ∨
      (P[i]).getLast (hne_all _ (List.getElem_mem i.isLt)) = w := by
  have hmem : w ∈ P.flatMap pathEnds := List.count_pos_iff.mp hw
  obtain ⟨p, hpP, hwp⟩ := List.mem_flatMap.mp hmem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpP
  refine ⟨⟨i, hi⟩, ?_⟩
  rw [pathEnds_eq_pair (hne_all _ (List.getElem_mem hi))] at hwp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hwp
  exact hwp.imp Eq.symm Eq.symm

omit [Fintype V] in
/-- Helper: replace an occurrence of `s(u, v)` in a single simple path `p` (avoiding `x`)
    by `[u, x, v]` (or `[v, x, u]`), preserving endpoints and `Nodup`. -/
private lemma subdivide_edge_in_list {u v x : V} :
    ∀ (p : List V), 2 ≤ p.length → p.Nodup → x ∉ p → s(u, v) ∈ steps p →
    ∃ p' : List V, 2 ≤ p'.length ∧ p'.Nodup ∧
      (∀ h1 : p ≠ [], ∀ h2 : p' ≠ [], p'.head h2 = p.head h1 ∧ p'.getLast h2 = p.getLast h1) ∧
      (↑(steps p') : Multiset (Sym2 V)) + {s(u, v)} = ↑(steps p) + {s(u, x), s(x, v)} := by
  intro p
  induction p with
  | nil => intro h; simp at h
  | cons a t ih =>
    cases t with
    | nil => intro h; simp at h
    | cons b r =>
      intro _ hnd hx hmem
      simp only [steps_cons_cons, List.mem_cons] at hmem
      rcases hmem with hEq | htail
      · -- Edge `s(a, b) = s(u, v)` is right at the front! Replace `a :: b :: r` by `a :: x :: b :: r`!
        refine ⟨a :: x :: b :: r, by simp, ?_, ?_, ?_⟩
        · have hx_ab : x ≠ a ∧ x ≠ b ∧ x ∉ r := by
            simp only [List.mem_cons, not_or] at hx; exact ⟨hx.1, hx.2.1, hx.2.2⟩
          rw [List.nodup_cons] at hnd ⊢
          refine ⟨by simp [hx_ab.1.symm, hnd.1], List.nodup_cons.mpr ⟨by simp [hx_ab.2.1, hx_ab.2.2], hnd.2⟩⟩
        · intro _ _; simp
        · have hpair : ({s(a, x), s(x, b)} : Multiset (Sym2 V)) = {s(u, x), s(x, v)} := by
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · simp only [Sym2.eq_swap (a := v) (b := x), Sym2.eq_swap (a := x) (b := u)]
              rw [Multiset.pair_comm]
          simp only [steps_cons_cons, ← Multiset.cons_coe]
          rw [← hEq, ← hpair]
          simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
          ac_rfl
      · -- Edge `s(u, v)` lies in `steps (b :: r)`!
        have hbr_len : 2 ≤ (b :: r).length := by
          cases r with | nil => simp [steps] at htail | cons _ _ => simp
        have hbr_nd : (b :: r).Nodup := (List.nodup_cons.mp hnd).2
        have hx_br : x ∉ b :: r := fun h => hx (List.mem_cons_of_mem a h)
        obtain ⟨q, hqlen, hqnd, hqends, hqbag⟩ := ih hbr_len hbr_nd hx_br htail
        have hqne : q ≠ [] := by intro h; rw [h] at hqlen; simp at hqlen
        have ha_notq : a ∉ q := by
          intro haq
          have ha_not_br : a ∉ b :: r := (List.nodup_cons.mp hnd).1
          -- Any vertex of `q` is either `x` or in `b :: r` (by `hqbag` or `head`)!
          have hax : a ≠ x := fun h => hx (h ▸ List.mem_cons_self)
          -- Every vertex of `q` is on some edge in `steps q` (since `2 ≤ q.length`)!
          have ha_in_step : ∃ w, s(a, w) ∈ steps q := by
            have hstep_mem : ∀ (l : List V), 2 ≤ l.length → ∀ z ∈ l, ∃ w, s(z, w) ∈ steps l := by
              intro l; induction l with
              | nil => intro h; simp at h
              | cons c l' ihl =>
                cases l' with
                | nil => intro h; simp at h
                | cons d l'' =>
                  intro _ z hz
                  rcases List.mem_cons.mp hz with rfl | hdl
                  · exact ⟨d, by simp [steps]⟩
                  · cases l'' with
                    | nil =>
                      rw [List.mem_singleton.mp hdl]
                      exact ⟨c, by simp [steps, Sym2.eq_swap]⟩
                    | cons e l''' =>
                      obtain ⟨w, hw⟩ := ihl (by simp) z hdl
                      exact ⟨w, List.mem_cons_of_mem _ hw⟩
            exact hstep_mem q hqlen a haq
          obtain ⟨w, haw⟩ := ha_in_step
          have haw_m : s(a, w) ∈ (↑(steps q) : Multiset (Sym2 V)) + {s(u, v)} :=
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr haw))
          rw [hqbag] at haw_m
          rcases Multiset.mem_add.mp haw_m with hbr_e | huxv
          · exact ha_not_br (mem_of_mem_steps (Multiset.mem_coe.mp hbr_e)).1
          · rw [Multiset.insert_eq_cons] at huxv
            simp only [Multiset.mem_cons, Multiset.mem_singleton, Sym2.eq_iff] at huxv
            have huv_in_br : s(u, v) ∈ steps (b :: r) := htail
            rcases huxv with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact ha_not_br (h1 ▸ (mem_of_mem_steps huv_in_br).1)
            · exact hax h1
            · exact hax h1
            · exact ha_not_br (h1 ▸ (mem_of_mem_steps huv_in_br).2)
        have hqhd : q.head hqne = b := (hqends (List.cons_ne_nil b r) hqne).1
        have hst_aq : steps (a :: q) = s(a, b) :: steps q := by
          cases q with
          | nil => exact (hqne rfl).elim
          | cons c t' =>
            have hc : c = b := by simpa using hqhd
            rw [hc]; rfl
        refine ⟨a :: q, by simp; omega, List.nodup_cons.mpr ⟨ha_notq, hqnd⟩, ?_, ?_⟩
        · intro _ _
          refine ⟨rfl, ?_⟩
          rw [List.getLast_cons hqne, List.getLast_cons (List.cons_ne_nil b r)]
          exact (hqends (List.cons_ne_nil b r) hqne).2
        · simp only [hst_aq, steps_cons_cons, ← Multiset.cons_coe]
          rw [Multiset.cons_add, hqbag, Multiset.cons_add]

/-- Subdivide edge `s(u, v)` of `H` using an isolated vertex `x` (`nbr H x = ∅`),
    preserving decomposition length and ALL vertex endpoint counts! -/
lemma subdivide_edge_on_decomp {H : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition H P) {u v x : V} (huv : H.Adj u v) (hx_iso : nbr H x = ∅) :
    ∃ P' : List (List V),
      PathDecomposition (addEdges (deleteEdges H {s(u, v)}) {s(u, x), s(x, v)}) P' ∧
      P'.length = P.length ∧
      (∀ w : V, ends P' w = ends P w) := by
  have huv_in : s(u, v) ∈ P.flatMap steps := (hP.2.2 s(u, v)).mpr huv
  obtain ⟨p, hpP, huv_p⟩ := List.mem_flatMap.mp huv_in
  obtain ⟨P1, P2, hPeq⟩ := List.append_of_mem hpP
  have hx_not_p : x ∉ p := by
    intro hxp
    have hsp := hP.1 p hpP
    have hstep_mem : ∀ (l : List V), 2 ≤ l.length → ∀ z ∈ l, ∃ w, s(z, w) ∈ steps l := by
      intro l; induction l with
      | nil => intro h; simp at h
      | cons c l' ihl =>
        cases l' with
        | nil => intro h; simp at h
        | cons d l'' =>
          intro _ z hz
          rcases List.mem_cons.mp hz with rfl | hdl
          · exact ⟨d, by simp [steps_cons_cons]⟩
          · cases l'' with
            | nil => rw [List.mem_singleton.mp hdl]; exact ⟨c, by simp [steps_cons_cons, Sym2.eq_swap]⟩
            | cons e l''' => obtain ⟨w, hw⟩ := ihl (by simp) z hdl; exact ⟨w, List.mem_cons_of_mem _ hw⟩
    obtain ⟨w, hxw⟩ := hstep_mem p hsp.1 x hxp
    have hadj : H.Adj x w := hsp.2.2 s(x, w) hxw
    have : w ∈ nbr H x := (mem_nbr H).mpr hadj
    rw [hx_iso] at this; simp at this
  have hsp := hP.1 p hpP
  obtain ⟨p', hp'len, hp'nd, hp'ends, hp'bag⟩ := subdivide_edge_in_list p hsp.1 hsp.2.1 hx_not_p huv_p
  let H' := addEdges (deleteEdges H {s(u, v)}) {s(u, x), s(x, v)}
  let P' := P1 ++ p' :: P2
  have hux : x ≠ u := fun h => by
    have : v ∈ nbr H x := (mem_nbr H).mpr (h ▸ huv); rw [hx_iso] at this; simp at this
  have hxv : x ≠ v := fun h => by
    have : u ∈ nbr H x := (mem_nbr H).mpr (h ▸ huv.symm); rw [hx_iso] at this; simp at this
  have hno_ux_H : ¬ H.Adj u x := fun h => by
    have : u ∈ nbr H x := (mem_nbr H).mpr h.symm; rw [hx_iso] at this; simp at this
  have hno_xv_H : ¬ H.Adj x v := fun h => by
    have : v ∈ nbr H x := (mem_nbr H).mpr h; rw [hx_iso] at this; simp at this
  have hbag_rest : (↑(P'.flatMap steps) : Multiset (Sym2 V)) + {s(u, v)} =
      ↑(P.flatMap steps) + {s(u, x), s(x, v)} := by
    rw [hPeq]
    simp only [P', List.flatMap_append, List.flatMap_cons, ← Multiset.coe_add]
    calc (↑(P1.flatMap steps) : Multiset (Sym2 V)) + (↑(steps p') + ↑(P2.flatMap steps)) + {s(u, v)}
        = ↑(P1.flatMap steps) + ↑(P2.flatMap steps) + (↑(steps p') + {s(u, v)}) := by ac_rfl
      _ = ↑(P1.flatMap steps) + ↑(P2.flatMap steps) + (↑(steps p) + {s(u, x), s(x, v)}) := by rw [hp'bag]
      _ = ↑(P1.flatMap steps) + (↑(steps p) + ↑(P2.flatMap steps)) + {s(u, x), s(x, v)} := by ac_rfl
  have hnd_P' : (P'.flatMap steps).Nodup := by
    have hnd_add : ((↑(P.flatMap steps) : Multiset (Sym2 V)) + {s(u, x), s(x, v)}).Nodup := by
      rw [Multiset.nodup_add]
      refine ⟨Multiset.coe_nodup.mpr hP.2.1, ?_, ?_⟩
      · rw [Multiset.insert_eq_cons]
        simp only [Multiset.nodup_cons, Multiset.mem_singleton, Multiset.nodup_singleton, and_true]
        intro hEq; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hux h1.symm; exact huv.ne h1
      · refine Multiset.disjoint_left.mpr fun {e} heP he2 => ?_
        rw [Multiset.insert_eq_cons] at he2
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at he2
        have heH : e ∈ H.edgeSet := (hP.2.2 e).mp (Multiset.mem_coe.mp heP)
        rcases he2 with rfl | rfl; exact hno_ux_H heH; exact hno_xv_H heH
    rw [← hbag_rest] at hnd_add
    exact Multiset.coe_nodup.mp (Multiset.nodup_add.mp hnd_add).1
  have hmem_P' : ∀ e : Sym2 V, e ∈ P'.flatMap steps ↔ e ∈ H'.edgeSet := by
    intro e
    have hcnt := congrArg (Multiset.count e) hbag_rest
    simp only [Multiset.count_add, Multiset.coe_count] at hcnt
    have hndP : (P.flatMap steps).Nodup := hP.2.1
    have hux_ne_xv : s(u, x) ≠ s(x, v) := fun h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hux h1.symm; exact huv.ne h1
    have huv_ne_ux : s(u, v) ≠ s(u, x) := fun h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hxv h2.symm; exact hux h1.symm
    have huv_ne_xv : s(u, v) ≠ s(x, v) := fun h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hux h1.symm; exact hxv h2.symm
    have hH'_iff : e ∈ H'.edgeSet ↔ (e ∈ H.edgeSet ∧ e ≠ s(u, v)) ∨ e = s(u, x) ∨ e = s(x, v) := by
      rcases sym2_exists_eq e with ⟨a, b, rfl⟩
      simp only [H', addEdges, deleteEdges, mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hH, hne⟩ | ⟨_, hEq | hEq⟩)
        · exact Or.inl ⟨hH, hne⟩
        · exact Or.inr (Or.inl hEq)
        · exact Or.inr (Or.inr hEq)
      · rintro (⟨hH, hne⟩ | hEq | hEq)
        · exact Or.inl ⟨hH, hne⟩
        · right; refine ⟨?_, Or.inl hEq⟩; intro h; subst h; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hux (h1.symm.trans h2).symm; exact hux (h1.symm.trans h2)
        · right; refine ⟨?_, Or.inr hEq⟩; intro h; subst h; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hxv (h1.symm.trans h2); exact hxv (h1.symm.trans h2).symm
    rw [hH'_iff]
    have hcP : List.count e (P.flatMap steps) = if e ∈ H.edgeSet then 1 else 0 := by
      by_cases hm : e ∈ H.edgeSet
      · rw [if_pos hm]; exact List.count_eq_one_of_mem hndP ((hP.2.2 e).mpr hm)
      · rw [if_neg hm]; exact List.count_eq_zero.mpr fun h => hm ((hP.2.2 e).mp h)
    have hcP' : List.count e (P'.flatMap steps) = if e ∈ P'.flatMap steps then 1 else 0 := by
      by_cases hm : e ∈ P'.flatMap steps
      · rw [if_pos hm]; exact List.count_eq_one_of_mem hnd_P' hm
      · rw [if_neg hm]; exact List.count_eq_zero.mpr hm
    rw [hcP, hcP', Multiset.insert_eq_cons] at hcnt
    by_cases h1 : e = s(u, v)
    · subst h1
      have hHuv : s(u, v) ∈ H.edgeSet := huv
      simp only [hHuv, ite_true, ne_eq, not_true_eq_false, and_false, huv_ne_ux, huv_ne_xv, or_self,
        Multiset.count_singleton_self, Multiset.count_cons] at hcnt ⊢
      split_ifs at hcnt <;> simp_all
    · by_cases h2 : e = s(u, x)
      · subst h2
        have hnotH : s(u, x) ∉ H.edgeSet := hno_ux_H
        simp only [hnotH, ite_false, false_and, true_or, or_true, iff_true] at hcnt ⊢
        rw [Multiset.count_singleton, if_neg (Ne.symm huv_ne_ux), Multiset.count_cons_self] at hcnt
        by_contra hn; rw [if_neg hn] at hcnt; omega
      · by_cases h3 : e = s(x, v)
        · subst h3
          have hnotH : s(x, v) ∉ H.edgeSet := hno_xv_H
          simp only [hnotH, ite_false, false_and, or_true, iff_true] at hcnt ⊢
          rw [Multiset.count_singleton, if_neg (Ne.symm huv_ne_xv), Multiset.count_cons_of_ne hux_ne_xv.symm,
            Multiset.count_singleton_self] at hcnt
          by_contra hn; rw [if_neg hn] at hcnt; omega
        · simp only [h1, h2, h3, ne_eq, not_false_eq_true, and_true, or_false]
          rw [Multiset.count_singleton, if_neg h1,
            Multiset.count_cons_of_ne h2, Multiset.count_singleton, if_neg h3] at hcnt
          by_cases hm : e ∈ H.edgeSet
          · rw [if_pos hm] at hcnt; simp only [hm, iff_true]; by_contra hn; rw [if_neg hn] at hcnt; omega
          · rw [if_neg hm] at hcnt; simp only [hm, iff_false]; intro hp; rw [if_pos hp] at hcnt; omega
  have hpd_P' : PathDecomposition H' P' := by
    refine ⟨fun q hq => ?_, hnd_P', hmem_P'⟩
    have hq_edges : ∀ e ∈ steps q, e ∈ H'.edgeSet := fun e he =>
      (hmem_P' e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)
    rcases List.mem_append.mp hq with h1 | h2
    · have hsq := hP.1 q (hPeq ▸ List.mem_append_left _ h1)
      exact ⟨hsq.1, hsq.2.1, hq_edges⟩
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact ⟨hp'len, hp'nd, hq_edges⟩
      · have hsq := hP.1 q (hPeq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h2'))
        exact ⟨hsq.1, hsq.2.1, hq_edges⟩
  refine ⟨P', hpd_P', by simp [P', hPeq], fun w => ?_⟩
  have hpend : pathEnds p' = pathEnds p := by
    have hpne : p ≠ [] := List.ne_nil_of_length_pos (by have := hsp.1; omega)
    have hp'ne : p' ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hhd, hlt⟩ := hp'ends hpne hp'ne
    rw [pathEnds_eq_pair hp'ne, pathEnds_eq_pair hpne, hhd, hlt]
  rw [hPeq]
  simp only [P', ends, List.flatMap_append, List.flatMap_cons, List.count_append, hpend]

omit [Fintype V] in
/-- Delete an edge `s(d, h)` from a simple path `p`, yielding `0, 1`, or `2` simple subpaths! -/
private lemma split_edge_in_list {d h : V} :
    ∀ (p : List V), 2 ≤ p.length → p.Nodup → s(d, h) ∈ steps p →
    ∃ Q : List (List V), Q.length ≤ 2 ∧ (∀ q ∈ Q, 2 ≤ q.length ∧ q.Nodup) ∧
      (↑(Q.flatMap steps) : Multiset (Sym2 V)) + {s(d, h)} = ↑(steps p) := by
  intro p
  induction p with
  | nil => intro hl; simp at hl
  | cons a t ih =>
    cases t with
    | nil => intro hl; simp at hl
    | cons b r =>
      intro _ hnd hmem
      simp only [steps_cons_cons, List.mem_cons] at hmem
      rcases hmem with hEq | htail
      · cases r with
        | nil => exact ⟨[], by simp, by simp, by simp [steps, hEq]⟩
        | cons c r' =>
          refine ⟨[b :: c :: r'], by simp, fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨by simp, (List.nodup_cons.mp hnd).2⟩, ?_⟩
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, steps_cons_cons, ← Multiset.cons_coe, hEq]
          rw [add_comm, Multiset.singleton_add]
      · -- Directly split at the first occurrence of `s(d, h)` via `L ++ [x, y] ++ R`!
        clear ih
        have hsplit : ∀ (l : List V), s(d, h) ∈ steps l →
            ∃ (L R : List V) (x y : V), l = L ++ [x, y] ++ R ∧ s(x, y) = s(d, h) := by
          intro l; induction l with
          | nil => intro h; simp [steps] at h
          | cons u tl ihl =>
            cases tl with
            | nil => intro h; simp [steps] at h
            | cons v tl' =>
              intro hm; simp only [steps_cons_cons, List.mem_cons] at hm
              rcases hm with hE | hT
              · exact ⟨[], tl', u, v, rfl, hE.symm⟩
              · obtain ⟨L, R, x, y, hEq, hxy⟩ := ihl hT
                exact ⟨u :: L, R, x, y, by simp [hEq], hxy⟩
        obtain ⟨L, R, x, y, hEq_p, hxy⟩ := hsplit (a :: b :: r) (by simp only [steps_cons_cons, List.mem_cons]; exact Or.inr htail)
        let q1 := L ++ [x]
        let q2 := y :: R
        have hsteps_split : steps (L ++ [x, y] ++ R) = steps q1 ++ s(x, y) :: steps q2 := by
          have haux : ∀ (L' : List V), steps (L' ++ [x, y] ++ R) = steps (L' ++ [x]) ++ s(x, y) :: steps (y :: R) := by
            intro L'; induction L' with
            | nil => simp [steps]
            | cons u L'' ihL =>
              cases L'' with
              | nil => simp [steps]
              | cons v L''' =>
                have := ihL
                simp only [List.cons_append, steps_cons_cons] at this ⊢
                rw [this]
          exact haux L
        have hnd_full : (L ++ [x, y] ++ R).Nodup := hEq_p ▸ hnd
        have hq1_nd : q1.Nodup := hnd_full.sublist (by simp [q1])
        have hq2_nd : q2.Nodup := hnd_full.sublist (by simp [q2])
        let Q := (if 2 ≤ q1.length then [q1] else []) ++ (if 2 ≤ q2.length then [q2] else [])
        have hq1_st : (if 2 ≤ q1.length then [q1] else []).flatMap steps = steps q1 := by
          split_ifs with h1
          · simp
          · cases L with | nil => simp [q1, steps] | cons _ _ => simp [q1] at h1
        have hq2_st : (if 2 ≤ q2.length then [q2] else []).flatMap steps = steps q2 := by
          split_ifs with h2
          · simp
          · cases R with | nil => simp [q2, steps] | cons _ _ => simp [q2] at h2
        refine ⟨Q, ?_, ?_, ?_⟩
        · simp only [Q, List.length_append]; split_ifs <;> simp
        · intro q hq; simp only [Q, List.mem_append] at hq
          rcases hq with h1 | h2
          · split_ifs at h1 with hle; rw [List.mem_singleton.mp h1]; exact ⟨hle, hq1_nd⟩; simp at h1
          · split_ifs at h2 with hle; rw [List.mem_singleton.mp h2]; exact ⟨hle, hq2_nd⟩; simp at h2
        · simp only [Q, List.flatMap_append, hq1_st, hq2_st, hEq_p, hsteps_split, ← Multiset.coe_add,
            ← Multiset.cons_coe, hxy]
          rw [← Multiset.singleton_add]; ac_rfl

omit [Fintype V] in
/-- Delete one edge `s(d, h)` from a path decomposition of `H`, increasing path count by at most `1`! -/
lemma split_edge_from_decomp {H : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition H P) {d h : V} (hdh : H.Adj d h) :
    ∃ P' : List (List V), PathDecomposition (deleteEdges H {s(d, h)}) P' ∧ P'.length ≤ P.length + 1 := by
  have hmem : s(d, h) ∈ P.flatMap steps := (hP.2.2 s(d, h)).mpr hdh
  obtain ⟨p, hpP, hdh_p⟩ := List.mem_flatMap.mp hmem
  obtain ⟨P1, P2, hPeq⟩ := List.append_of_mem hpP
  have hsp := hP.1 p hpP
  obtain ⟨Q, hQlen, hQok, hQbag⟩ := split_edge_in_list p hsp.1 hsp.2.1 hdh_p
  let P' := P1 ++ Q ++ P2
  have hbag_eq : (↑(P'.flatMap steps) : Multiset (Sym2 V)) + {s(d, h)} = ↑(P.flatMap steps) := by
    rw [hPeq]
    simp only [P', List.flatMap_append, List.flatMap_cons, ← Multiset.coe_add]
    calc (↑(P1.flatMap steps) : Multiset (Sym2 V)) + ↑(Q.flatMap steps) + ↑(P2.flatMap steps) + {s(d, h)}
        = ↑(P1.flatMap steps) + (↑(Q.flatMap steps) + {s(d, h)}) + ↑(P2.flatMap steps) := by ac_rfl
      _ = ↑(P1.flatMap steps) + ↑(steps p) + ↑(P2.flatMap steps) := by rw [hQbag]
      _ = ↑(P1.flatMap steps) + (↑(steps p) + ↑(P2.flatMap steps)) := by ac_rfl
  have hnd_P' : (P'.flatMap steps).Nodup := by
    have hndP : ((↑(P.flatMap steps) : Multiset (Sym2 V))).Nodup := Multiset.coe_nodup.mpr hP.2.1
    rw [← hbag_eq] at hndP
    exact Multiset.coe_nodup.mp (Multiset.nodup_add.mp hndP).1
  have hmem_P' : ∀ e : Sym2 V, e ∈ P'.flatMap steps ↔ e ∈ (deleteEdges H {s(d, h)}).edgeSet := by
    intro e
    have hcnt := congrArg (Multiset.count e) hbag_eq
    simp only [Multiset.count_add, Multiset.coe_count] at hcnt
    have hdel : e ∈ (deleteEdges H {s(d, h)}).edgeSet ↔ e ∈ H.edgeSet ∧ e ≠ s(d, h) := by
      rcases sym2_exists_eq e with ⟨a, b, rfl⟩; simp [deleteEdges]
    rw [hdel]
    have hcP : List.count e (P.flatMap steps) = if e ∈ H.edgeSet then 1 else 0 := by
      by_cases hm : e ∈ H.edgeSet
      · rw [if_pos hm]; exact List.count_eq_one_of_mem hP.2.1 ((hP.2.2 e).mpr hm)
      · rw [if_neg hm]; exact List.count_eq_zero.mpr fun h => hm ((hP.2.2 e).mp h)
    have hcP' : List.count e (P'.flatMap steps) = if e ∈ P'.flatMap steps then 1 else 0 := by
      by_cases hm : e ∈ P'.flatMap steps
      · rw [if_pos hm]; exact List.count_eq_one_of_mem hnd_P' hm
      · rw [if_neg hm]; exact List.count_eq_zero.mpr hm
    rw [hcP, hcP'] at hcnt
    by_cases hEq : e = s(d, h)
    · subst hEq
      have hHdh : s(d, h) ∈ H.edgeSet := hdh
      simp only [hHdh, ite_true, ne_eq, not_true_eq_false, and_false, iff_false,
        Multiset.count_singleton_self] at hcnt ⊢
      intro hp; rw [if_pos hp] at hcnt; omega
    · rw [Multiset.count_singleton, if_neg hEq] at hcnt
      simp only [hEq, ne_eq, not_false_eq_true, and_true]
      by_cases hm : e ∈ H.edgeSet
      · rw [if_pos hm] at hcnt; simp only [hm, iff_true]; by_contra hn; rw [if_neg hn] at hcnt; omega
      · rw [if_neg hm] at hcnt; simp only [hm, iff_false]; intro hp; rw [if_pos hp] at hcnt; omega
  refine ⟨P', ⟨fun q hq => ?_, hnd_P', hmem_P'⟩, by simp only [P', hPeq, List.length_append, List.length_cons]; omega⟩
  have hq_e : ∀ e ∈ steps q, e ∈ (deleteEdges H {s(d, h)}).edgeSet := fun e he =>
    (hmem_P' e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)
  simp only [P', List.mem_append] at hq
  rcases hq with (h1 | h2) | h3
  · have hsq := hP.1 q (hPeq ▸ List.mem_append_left _ h1); exact ⟨hsq.1, hsq.2.1, hq_e⟩
  · have hsq := hQok q h2; exact ⟨hsq.1, hsq.2, hq_e⟩
  · have hsq := hP.1 q (hPeq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h3)); exact ⟨hsq.1, hsq.2.1, hq_e⟩

omit [Fintype V] in
/-- Add one missing edge `s(d, h)` as a single 2-vertex path `[d, h]`, increasing length by `1`! -/
lemma add_single_edge_decomp {H : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition H P) {d h : V} (hdh : d ≠ h) (hno : ¬ H.Adj d h) :
    ∃ P' : List (List V), PathDecomposition (addEdges H {s(d, h)}) P' ∧ P'.length = P.length + 1 := by
  refine ⟨[d, h] :: P, ⟨fun q hq => ?_, ?_, ?_⟩, rfl⟩
  · rcases List.mem_cons.mp hq with rfl | hqP
    · exact ⟨by simp, by simp [hdh], fun e he => by simp [steps] at he; subst he; exact Or.inr ⟨hdh, rfl⟩⟩
    · have hsq := hP.1 q hqP
      exact ⟨hsq.1, hsq.2.1, fun e he => by rcases sym2_exists_eq e with ⟨a, b, rfl⟩; exact Or.inl (hsq.2.2 _ he)⟩
  · simp only [List.flatMap_cons, steps_cons_cons, steps_singleton, List.singleton_append, List.nodup_cons]
    exact ⟨fun hm => hno ((hP.2.2 s(d, h)).mp hm), hP.2.1⟩
  · intro e; rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [List.flatMap_cons, steps_cons_cons, steps_singleton, List.singleton_append, List.mem_cons,
      hP.2.2, mem_edgeSet, addEdges, Set.mem_singleton_iff]
    constructor
    · rintro (hEq | hH)
      · right; refine ⟨?_, hEq⟩; rintro rfl; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hdh (h1.symm.trans h2); exact hdh (h2.symm.trans h1)
      · exact Or.inl hH
    · rintro (hH | ⟨_, hEq⟩); exact Or.inr hH; exact Or.inl hEq

omit [Fintype V] in
/-- Build `Patch p C` from `Mixed G1 R C` and a simple path `p` edge-disjoint from `G1`! -/
lemma patch_of_mixed {G1 : SimpleGraph V} {R C : List (List V)} (hm : Mixed G1 R C)
    {p : List V} (hplen : 1 ≤ p.length) (hpnd : p.Nodup)
    (hdisj_p : ∀ e ∈ steps p, e ∉ G1.edgeSet) :
    Patch p C := by
  have hnd_RC := List.nodup_append.mp hm.2.2.1
  have hcp : CyclePatch C :=
    ⟨fun c hc => ⟨(hm.2.1 c hc).1, (hm.2.1 c hc).2.1⟩, Multiset.coe_nodup.mpr hnd_RC.2.1⟩
  refine ⟨List.ne_nil_of_length_pos (by omega), hpnd, hcp, ?_⟩
  change ((↑(steps p) : Multiset (Sym2 V)) + ↑(C.flatMap cycleSteps)).Nodup
  rw [Multiset.nodup_add]
  refine ⟨Multiset.coe_nodup.mpr (steps_nodup_of_nodup hpnd), Multiset.coe_nodup.mpr hnd_RC.2.1,
    Multiset.disjoint_left.mpr fun {e} hep heC => ?_⟩
  exact hdisj_p e (Multiset.mem_coe.mp hep) ((hm.2.2.2 e).mp (List.mem_append_right _ (Multiset.mem_coe.mp heC)))

omit [Fintype V] in
/-- Combine `Mixed G1 R C` with a `PathCover` of `bag p C` where `p` covers the remaining edges `G \ G1`! -/
lemma combine_mixed_with_pathCover {G G1 : SimpleGraph V} {R C : List (List V)}
    (hm : Mixed G1 R C) {p : List V} {k : ℕ}
    (hpnd : p.Nodup) (hcov : PathCover (bag p C) k)
    (hdisj_p : ∀ e ∈ steps p, e ∉ G1.edgeSet)
    (hG_iff : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ G1.edgeSet ∨ e ∈ steps p) :
    ∃ P : List (List V), PathDecomposition G P ∧ P.length ≤ R.length + k := by
  obtain ⟨Q, hQlen, hQok, hQbag⟩ := hcov
  have hbag_all : (↑((R ++ Q).flatMap steps) : Multiset (Sym2 V)) =
      ↑(R.flatMap steps ++ C.flatMap cycleSteps) + ↑(steps p) := by
    simp only [List.flatMap_append, ← Multiset.coe_add, hQbag, bag, cyclesBag]
    ac_rfl
  have hnd_RQ : ((R ++ Q).flatMap steps).Nodup := by
    rw [← Multiset.coe_nodup, hbag_all, Multiset.nodup_add]
    refine ⟨Multiset.coe_nodup.mpr hm.2.2.1, Multiset.coe_nodup.mpr (steps_nodup_of_nodup hpnd),
      Multiset.disjoint_left.mpr fun {e} heRC hep => ?_⟩
    exact hdisj_p e (Multiset.mem_coe.mp hep) ((hm.2.2.2 e).mp (Multiset.mem_coe.mp heRC))
  have hmem_RQ : ∀ e : Sym2 V, e ∈ (R ++ Q).flatMap steps ↔ e ∈ G.edgeSet := by
    intro e
    rw [← Multiset.mem_coe, hbag_all, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe,
      hm.2.2.2 e, hG_iff e]
  refine ⟨R ++ Q, ⟨fun q hq => ?_, hnd_RQ, hmem_RQ⟩, by simp; omega⟩
  have hqe : ∀ e ∈ steps q, e ∈ G.edgeSet := fun e he =>
    (hmem_RQ e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)
  rcases List.mem_append.mp hq with hR | hQ
  · exact ⟨(hm.1 q hR).1, (hm.1 q hR).2.1, hqe⟩
  · exact ⟨(hQok q hQ).1, (hQok q hQ).2, hqe⟩

omit [Fintype V] in
/-- Combine `Mixed G R C` with a `PathCover` of `cyclesBag C`! -/
lemma combine_mixed_with_cycleCover {G : SimpleGraph V} {R C : List (List V)}
    (hm : Mixed G R C) {k : ℕ} (hcov : PathCover (cyclesBag C) k) :
    ∃ P : List (List V), PathDecomposition G P ∧ P.length ≤ R.length + k := by
  have hcov' : PathCover (bag ([] : List V) C) k := by simpa [bag, steps] using hcov
  exact combine_mixed_with_pathCover hm List.nodup_nil hcov' (by simp [steps]) (by simp [steps])

/-- Helper: given `PathDecomposition H P` where `x` is isolated in `H`, and a set of chosen
    distinct endpoint sides `M ⊆ Fin P.length × Bool` (with each `(i, b)` naming an endpoint
    vertex `sideV i b` such that `sideV` is injective on `M`, covering `S`), simultaneously
    extend singly-marked paths by `x` and close doubly-marked paths into cycles through `x`! -/
private lemma isolated_star_from_sides {H : SimpleGraph V} {P : List (List V)}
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
    have hstep : cycleSteps (x :: P[i]) = steps (x :: (P[i] ++ [x])) := by
      simp [cycleSteps]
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
  -- Compute exact edge multiset of `R.flatMap steps ++ C.flatMap cycleSteps`!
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
      have h1 : P = idxList.map fun i => P[i] := by
        simp [idxList]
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

/-- **6-Leaf Double-Mark Avoidance at Isolated `x` (`UNCONDITIONAL_9_14_AND_5_8.md` L676):**
    Given `PathDecomposition H P` with `nbr H x = ∅`, `|Z| = 5`, `u ≠ v`, and all of
    `Z ∪ {u, v}` having positive endpoints in `P`, there exists `y ∈ {u, v}` such that adding
    `x (insert y Z)` yields `Mixed (addStar H x (insert y Z)) R C` with `C.length ≤ 2`! -/
private lemma isolated_star_avoid_double {H : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition H P) {x u v : V} {Z : Finset V}
    (hx_iso : nbr H x = ∅) (hZ5 : Z.card = 5) (huv : u ≠ v)
    (hxZ : x ∉ Z) (hux : u ≠ x) (hvx : v ≠ x) (huZ : u ∉ Z) (hvZ : v ∉ Z)
    (hZ_ends : ∀ z ∈ Z, 0 < ends P z) (hu_end : 0 < ends P u) (hv_end : 0 < ends P v) :
    ∃ y : V, (y = u ∨ y = v) ∧ ∃ R C : List (List V),
      Mixed (addStar H x (insert y Z)) R C ∧ Common x C ∧
      R.length + C.length = P.length ∧ C.length ≤ 2 := by
  have hne_all : ∀ p ∈ P, p ≠ [] := fun p hp => List.ne_nil_of_length_pos (by have := (hP.1 p hp).1; omega)
  have hne : ∀ i : Fin P.length, P[i] ≠ [] := fun i => hne_all _ (List.getElem_mem i.isLt)
  let sideV : Fin P.length × Bool → V := fun a =>
    if a.2 then (P[a.1]).getLast (hne a.1) else (P[a.1]).head (hne a.1)
  have hex_side : ∀ w : V, 0 < ends P w → ∃ a : Fin P.length × Bool, sideV a = w := by
    intro w hw
    obtain ⟨i, hor⟩ := exists_path_end_of_ends_pos hne_all hw
    rcases hor with hhd | hlt
    · exact ⟨(i, false), by simpa [sideV] using hhd⟩
    · exact ⟨(i, true), by simpa [sideV] using hlt⟩
  -- Pick one side `f z` for each `z ∈ Z`, forming `M0 = Z.image f` (`|M0| = 5`).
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
  have hM0_5 : M0.card = 5 := by
    rw [← hZ5, ← hM0_img, Finset.card_image_of_injOn (fun a ha b hb h => hM0_inj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) h)]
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
  -- Pick `y ∈ {u, v}` and side `ay` with `sideV ay = y` so `D1.card ≤ 2`!
  have hex_y : ∃ (y : V) (ay : Fin P.length × Bool), (y = u ∨ y = v) ∧ sideV ay = y ∧
      ((Finset.univ : Finset (Fin P.length)).filter fun i =>
        (i, false) ∈ insert ay M0 ∧ (i, true) ∈ insert ay M0).card ≤ 2 := by
    by_cases hD0_2 : D0.card = 2
    · -- `S0.card = 1`: unique path `i0` with one marked end; its opposite end `w0` can equal at most one of `u, v`!
      have hS0_1 : S0.card = 1 := by omega
      obtain ⟨i0, hS0_eq⟩ := Finset.card_eq_one.mp hS0_1
      have hi0 : i0 ∈ S0 := hS0_eq ▸ mem_singleton_self i0
      let w0 := if (i0, false) ∈ M0 then sideV (i0, true) else sideV (i0, false)
      obtain ⟨y, hyuv, hy_ne_w0, hy_end⟩ : ∃ y, (y = u ∨ y = v) ∧ y ≠ w0 ∧ 0 < ends P y := by
        by_cases hu0 : u = w0
        · exact ⟨v, Or.inr rfl, fun h => huv (hu0.trans h.symm), hv_end⟩
        · exact ⟨u, Or.inl rfl, hu0, hu_end⟩
      obtain ⟨ay, hay⟩ := hex_side y hy_end
      have hay_notM0 : ay ∉ M0 := fun h => by
        have hyZ : y ∈ Z := hay ▸ hf_val ay h
        rcases hyuv with rfl | rfl; exact huZ hyZ; exact hvZ hyZ
      -- Show `D1 ⊆ D0`, hence `D1.card ≤ D0.card = 2`!
      refine ⟨y, ay, hyuv, hay, (card_le_card (t := D0) fun i hi => ?_).trans (by omega)⟩
      obtain ⟨_, hL, hR⟩ := mem_filter.mp hi
      simp only [mem_insert] at hL hR
      refine mem_filter.mpr ⟨mem_univ i, ?_⟩
      rcases hL with h1 | h1 <;> rcases hR with h2 | h2
      · have : false = true := congrArg Prod.snd (h1.trans h2.symm); simp at this
      · -- `ay = (i, false)` and `(i, true) ∈ M0`: so `i ∈ S0`, hence `i = i0`, giving `y = w0`, contradiction!
        have hi_in_S0 : i ∈ S0 := mem_filter.mpr ⟨mem_univ i, Or.inr ⟨fun h => hay_notM0 (h1 ▸ h), h2⟩⟩
        have hii0 : i = i0 := mem_singleton.mp (hS0_eq ▸ hi_in_S0)
        subst hii0
        have hnotL : (i, false) ∉ M0 := fun h => hay_notM0 (h1 ▸ h)
        have : y = w0 := by dsimp only [w0]; rw [if_neg hnotL, h1, hay]
        exact (hy_ne_w0 this).elim
      · -- `(i, false) ∈ M0` and `ay = (i, true)`: similarly `i = i0`, giving `y = w0`, contradiction!
        have hi_in_S0 : i ∈ S0 := mem_filter.mpr ⟨mem_univ i, Or.inl ⟨h1, fun h => hay_notM0 (h2 ▸ h)⟩⟩
        have hii0 : i = i0 := mem_singleton.mp (hS0_eq ▸ hi_in_S0)
        subst hii0
        have : y = w0 := by dsimp only [w0]; rw [if_pos h1, h2, hay]
        exact (hy_ne_w0 this).elim
      · exact ⟨h1, h2⟩
    · -- `D0.card ≤ 1`: choose `y = u`, adding `au` increases `D0.card` by at most `1`!
      obtain ⟨au, hau⟩ := hex_side u hu_end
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
  obtain ⟨y, ay, hyuv, hay, hD1_le2⟩ := hex_y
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
    isolated_star_from_sides hP hx_iso (by simp [hyx.symm, hxZ]) (insert ay M0) hM1_inj hM1_img
  exact ⟨y, hyuv, R, C, hm, hcom, hlen, hClen.trans_le hD1_le2⟩


/-- **Shared Odd Neighbours Restoration (`UNCONDITIONAL_9_14_AND_5_8.md` L663-665):**
    Two disjoint `K_6` components sharing an odd neighbor `u` (with `¬ G.Adj x z`):
    deleting `x X`, `z Z`, `s(x, u)`, `s(z, u)` restores at cost `≤ 1` via two `star_on_pathPart`
    calls + `two_centre_cycles`! -/
theorem restore_shared_odd_nbr {G : SimpleGraph V} {x z u : V} {X Z : Finset V}
    (hX5 : X.card = 5) (hZ5 : Z.card = 5) (hdisj : Disjoint X Z)
    (hxz : x ≠ z) (hno_xz : ¬ G.Adj x z) (hxu : G.Adj x u) (hzu : G.Adj z u)
    (hxX : x ∉ X) (hzZ : z ∉ Z) (hxZ : x ∉ Z) (hzX : z ∉ X)
    (huX : u ∉ X) (huZ : u ∉ Z)
    (hXsub : X ⊆ nbr G x) (hZsub : Z ⊆ nbr G z)
    (hno_xZ : ∀ w ∈ Z, ¬ G.Adj x w) (hno_zX : ∀ w ∈ X, ¬ G.Adj z w)
    (hodd : let H := deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}
      (∀ v ∈ X ∪ Z ∪ nbr H x ∪ nbr H z, (nbr H v).card % 2 = 1)) :
    Lift (deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}) G 1 := by
  let H := deleteEdges (deleteStar (deleteStar G x X) z Z) {s(x, u), s(z, u)}
  intro P0 hP0
  have hH_le : H ≤ G := fun _ _ h => h.1.1.1
  have hm0 : Mixed H P0 [] :=
    ⟨hP0.1, fun _ h => by simp at h, by simpa using hP0.2.1, fun e => by simpa using hP0.2.2 e⟩
  have hfreshX : FreshStar H x X := ⟨hxX, fun w hw hH => hH.1.1.2 ⟨w, hw, rfl⟩⟩
  have hendsX : ∀ v ∈ nbr H x ∪ X, 0 < ends P0 v := fun v hv => by
    apply deg_odd_imp_ends_pos hP0
    apply hodd v
    rcases mem_union.mp hv with hv1 | hv2
    · exact mem_union_left _ (mem_union_right _ hv1)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hv2))
  obtain ⟨R1, Cx, hm1, hcomX, hlen1, hCx_le, hse1⟩ := star_on_pathPart hm0 hfreshX hendsX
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
  have hfreshZ : FreshStar (addStar H x X) z Z := by
    refine ⟨hzZ, fun w hw h1 => ?_⟩
    rw [hG1_eq] at h1; exact h1.1.2 ⟨w, hw, rfl⟩
  have hnbr_G1_z : nbr (addStar H x X) z = nbr H z := by
    ext w; simp only [mem_nbr, addStar, addEdges]
    constructor
    · rintro (hH | ⟨_, v, hvX, hEq⟩)
      · exact hH
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hxz h1.symm).elim
        · exact (hzX (h1 ▸ hvX)).elim
    · exact Or.inl
  have hendsZ : ∀ v ∈ nbr (addStar H x X) z ∪ Z, 0 < ends R1 v := by
    intro v hv
    rw [hnbr_G1_z] at hv
    have hv_notX : v ∉ X := by
      rcases mem_union.mp hv with h1 | h2
      · intro hvX; exact hno_zX v hvX (hH_le ((mem_nbr H).mp h1))
      · exact Finset.disjoint_right.mp hdisj h2
    have hv_nex : v ≠ x := by
      rcases mem_union.mp hv with h1 | h2
      · intro h; subst h; exact hno_xz (hH_le ((mem_nbr H).mp h1)).symm
      · exact fun h => hxZ (h ▸ h2)
    have h0 : 0 < ends P0 v := deg_odd_imp_ends_pos hP0 (hodd v (by
      rcases mem_union.mp hv with h1 | h2
      · exact mem_union_right _ h1
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h2))))
    have hEq := hse1 v
    simp only [hv_nex, hv_notX, ite_false, add_zero] at hEq
    omega
  obtain ⟨R2, Cz, hm2, hcomZ, hlen2, hCz_le, _⟩ := star_on_pathPart hm1 hfreshZ hendsZ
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
  have hp_nd : ([x, u, z] : List V).Nodup := by
    simp [hxu.ne, hxz, hzu.ne.symm]
  have hdisj_p : ∀ e ∈ steps [x, u, z], e ∉ (deleteEdges G {s(x, u), s(z, u)}).edgeSet := by
    intro e he hdel; simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact hdel.2 (Or.inl rfl)
    · exact hdel.2 (Or.inr Sym2.eq_swap)
  have hpatch : Patch [x, u, z] (Cz ++ Cx) := patch_of_mixed hm2 (by simp) hp_nd hdisj_p
  have hperm_c : (Cz ++ Cx).Perm (Cx ++ Cz) := List.perm_append_comm
  have hpatch' : Patch [x, u, z] (Cx ++ Cz) := patch_perm hpatch hperm_c
  have hno_xz_c : ∀ S ∈ Cx ++ Cz, s(x, z) ∉ cycleSteps S := fun S hS hxz_S => by
    have hS' : S ∈ Cz ++ Cx := hperm_c.symm.mem_iff.mp hS
    have : G.Adj x z := ((hm2.2.2.2 s(x, z)).mp (List.mem_append_right _ (List.mem_flatMap.mpr ⟨S, hS', hxz_S⟩))).1
    exact hno_xz this
  have hcov : PathCover (bag [x, u, z] (Cx ++ Cz)) (Cx.length + Cz.length + 1) :=
    two_centre_cycles hpatch' (by omega) (by omega) hcomX hcomZ hno_xz_c
  rw [← bag_perm hperm_c] at hcov
  have hG_iff : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ (deleteEdges G {s(x, u), s(z, u)}).edgeSet ∨ e ∈ steps [x, u, z] := by
    intro e; rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [mem_edgeSet, deleteEdges, Set.mem_insert_iff, Set.mem_singleton_iff,
      steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · intro hG; by_cases h1 : s(a, b) = s(x, u); exact Or.inr (Or.inl h1)
      by_cases h2 : s(a, b) = s(z, u); exact Or.inr (Or.inr (h2.trans Sym2.eq_swap))
      exact Or.inl ⟨hG, fun h => by rcases h with h | h; exact h1 h; exact h2 h⟩
    · rintro (⟨hG, _⟩ | h1 | h2)
      · exact hG
      · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxu; exact hxu.symm
      · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hzu.symm; exact hzu
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_pathCover hm2 hp_nd hcov hdisj_p hG_iff
  exact ⟨P, hP, by omega⟩

/-- **Five Common Contacts of a `K_6` Component (`UNCONDITIONAL_9_14_AND_5_8.md` L680-694):**
    Deleting a `K_6` component `K` whose odd neighborhood is a 5-element set `U` restores at
    cost `≤ 3` via 3 path extensions + 3 explicit 10-vertex paths! -/
theorem restore_k6_five_contacts {G : SimpleGraph V} {K U : Finset V}
    (hK6 : K.card = 6) (hU5 : U.card = 5) (hdisj : Disjoint K U)
    (hK_cliq : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b)
    (hKU : ∀ a ∈ K, ∀ b ∈ U, G.Adj a b)
    (hK_nbr : ∀ a ∈ K, ∀ b : V, G.Adj a b → b ∈ K ∨ b ∈ U)
    (hU_odd : ∀ b ∈ U, (nbr G b).card % 2 = 1) :
    Lift (restrictGraph G Kᶜ) G 3 := by
  let H := restrictGraph G Kᶜ
  intro P0 hP0
  -- Every `u ∈ U` loses 6 edges (to `K`), so stays odd in `H` and has an endpoint in `P0`!
  have hU_oddH : ∀ u ∈ U, (nbr H u).card % 2 = 1 := by
    intro u hu
    have hEq : nbr H u = nbr G u \ K := by
      ext w; simp only [H, restrictGraph, mem_nbr, mem_sdiff, mem_compl]
      have huK : u ∉ K := Finset.disjoint_right.mp hdisj hu
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨hG, hwK⟩ => ⟨hG, huK, hwK⟩⟩
    have hKsub : K ⊆ nbr G u := fun a ha => (mem_nbr G).mpr (hKU a ha u hu).symm
    rw [hEq, Finset.card_sdiff_of_subset hKsub, hK6]
    have := hU_odd u hu; have := card_le_card hKsub; omega
  have hU_ends : ∀ u ∈ U, 0 < ends P0 u := fun u hu => deg_odd_imp_ends_pos hP0 (hU_oddH u hu)
  -- Pick one path index `idx u : Fin P0.length` for each `u ∈ U` where `u` is an endpoint!
  have hne_all : ∀ p ∈ P0, p ≠ [] := fun p hp => List.ne_nil_of_length_pos (by have := (hP0.1 p hp).1; omega)
  have hne : ∀ i : Fin P0.length, P0[i] ≠ [] := fun i => hne_all _ (List.getElem_mem i.isLt)
  have hex_idx : ∀ u ∈ U, ∃ i : Fin P0.length, P0[i].head (hne i) = u ∨ P0[i].getLast (hne i) = u :=
    fun u hu => exists_path_end_of_ends_pos hne_all (hU_ends u hu)
  choose f hf using hex_idx
  -- Each path `i` can appear at most twice as `f u` (`P0[i]` has only 2 ends!), so `|(U.attach.image (fun u => f u.1 u.2))| ≥ 3`!
  let I : Finset (Fin P0.length) := U.attach.image fun u => f u.1 u.2
  have hI_ge3 : 3 ≤ I.card := by
    have hfiber : ∀ i ∈ I, (U.attach.filter fun u => f u.1 u.2 = i).card ≤ 2 := by
      intro i _
      have hsub : (U.attach.filter fun u => f u.1 u.2 = i).image Subtype.val ⊆ {P0[i].head (hne i), P0[i].getLast (hne i)} := by
        intro u hu; obtain ⟨⟨u', hu'⟩, hfu, rfl⟩ := mem_image.mp hu
        have hEq : f u' hu' = i := (mem_filter.mp hfu).2
        have hor := hf u' hu'; rw [hEq] at hor
        simp only [mem_insert, mem_singleton]; exact hor.imp Eq.symm Eq.symm
      have h1 : (U.attach.filter fun u => f u.1 u.2 = i).card =
          ((U.attach.filter fun u => f u.1 u.2 = i).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      have h2 := (card_le_card hsub).trans (Finset.card_insert_le _ _)
      simp at h2; omega
    have h5 : 5 = ∑ i ∈ I, (U.attach.filter fun u => f u.1 u.2 = i).card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr fun u h1 h2 =>
        hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
      have hEq : I.biUnion (fun i => U.attach.filter fun u => f u.1 u.2 = i) = U.attach := by
        ext u; simp only [I, mem_biUnion, mem_image, mem_filter, mem_attach, true_and, iff_true]
        exact ⟨f u.1 u.2, ⟨u, rfl⟩, rfl⟩
      rw [hEq, Finset.card_attach, hU5]
    have hle : ∑ i ∈ I, (U.attach.filter fun u => f u.1 u.2 = i).card ≤ 2 * I.card := by
      calc ∑ i ∈ I, (U.attach.filter fun u => f u.1 u.2 = i).card
          ≤ ∑ _i ∈ I, 2 := Finset.sum_le_sum hfiber
        _ = 2 * I.card := by simp [mul_comm]
    omega
  -- Pick 3 distinct indices `iA, iB, iC ∈ I`, corresponding contacts `A, B, C ∈ U`, and remaining 2 contacts `D, E ∈ U`!
  obtain ⟨iA, hiA, iB, hiB, iC, hiC, hiAB, hiAC, hiBC⟩ :
      ∃ iA ∈ I, ∃ iB ∈ I, ∃ iC ∈ I, iA ≠ iB ∧ iA ≠ iC ∧ iB ≠ iC := by
    obtain ⟨iA, hiA⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    obtain ⟨iB, hiB'⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hiA]; omega : 0 < (I.erase iA).card)
    obtain ⟨iC, hiC'⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hiB', card_erase_of_mem hiA]; omega : 0 < ((I.erase iA).erase iB).card)
    exact ⟨iA, hiA, iB, mem_of_mem_erase hiB', iC, mem_of_mem_erase (mem_of_mem_erase hiC'),
      (mem_erase.mp hiB').1.symm, (mem_erase.mp (mem_of_mem_erase hiC')).1.symm, (mem_erase.mp hiC').1.symm⟩
  obtain ⟨⟨A, hAU⟩, _, hfA⟩ := mem_image.mp hiA
  obtain ⟨⟨B, hBU⟩, _, hfB⟩ := mem_image.mp hiB
  obtain ⟨⟨C, hCU⟩, _, hfC⟩ := mem_image.mp hiC
  have hAB : A ≠ B := fun h => hiAB (by subst h; exact hfA.symm.trans hfB)
  have hAC : A ≠ C := fun h => hiAC (by subst h; exact hfA.symm.trans hfC)
  have hBC : B ≠ C := fun h => hiBC (by subst h; exact hfB.symm.trans hfC)
  have hDE_card : (((U.erase A).erase B).erase C).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hBC.symm, mem_erase.mpr ⟨hAC.symm, hCU⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hAB.symm, hBU⟩), card_erase_of_mem hAU, hU5]
  obtain ⟨D, E, hDE, hDE_eq⟩ := Finset.card_eq_two.mp hDE_card
  have hDU' : D ∈ ((U.erase A).erase B).erase C := hDE_eq ▸ mem_insert_self D {E}
  have hEU' : E ∈ ((U.erase A).erase B).erase C := hDE_eq ▸ mem_insert_of_mem (mem_singleton_self E)
  have hDU : D ∈ U := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hDU'))
  have hEU : E ∈ U := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hEU'))
  have hDC : D ≠ C := (mem_erase.mp hDU').1
  have hDB : D ≠ B := (mem_erase.mp (mem_of_mem_erase hDU')).1
  have hDA : D ≠ A := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hDU'))).1
  have hEC : E ≠ C := (mem_erase.mp hEU').1
  have hEB : E ≠ B := (mem_erase.mp (mem_of_mem_erase hEU')).1
  have hEA : E ≠ A := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hEU'))).1
  have hU_eq : U = {A, B, C, D, E} := by
    have hsub : ({A, B, C, D, E} : Finset V) ⊆ U := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hc5 : ({A, B, C, D, E} : Finset V).card = 5 := by
      rw [card_insert_of_notMem (by simp [hAB, hAC, hDA.symm, hEA.symm]),
        card_insert_of_notMem (by simp [hBC, hDB.symm, hEB.symm]),
        card_insert_of_notMem (by simp [hDC.symm, hEC.symm]), card_pair hDE]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Label `K = {k0, k1, k2, k3, k4, k5}` pairwise distinct!
  obtain ⟨k0, k1, k2, k3, k4, k5, hK_eq, hK_nd⟩ :
      ∃ k0 k1 k2 k3 k4 k5 : V, K = {k0, k1, k2, k3, k4, k5} ∧ ([k0, k1, k2, k3, k4, k5] : List V).Nodup := by
    obtain ⟨l, hlnd, hlset⟩ : ∃ l : List V, l.Nodup ∧ l.toFinset = K :=
      ⟨K.toList, K.nodup_toList, Finset.toList_toFinset K⟩
    have hl6 : l.length = 6 := by rw [← List.toFinset_card_of_nodup hlnd, hlset, hK6]
    match l, hl6, hlnd, hlset with
    | [k0, k1, k2, k3, k4, k5], _, hlnd, hlset =>
      refine ⟨k0, k1, k2, k3, k4, k5, ?_, hlnd⟩
      rw [← hlset]; ext w; simp
  have hk_not_U : ∀ k ∈ ([k0, k1, k2, k3, k4, k5] : List V), ∀ u ∈ ({A, B, C, D, E} : Finset V), k ≠ u := by
    intro k hk u hu hEq
    have hkK : k ∈ K := by rw [hK_eq]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk; simp only [mem_insert, mem_singleton]; tauto
    have huU : u ∈ U := hU_eq ▸ hu
    exact Finset.disjoint_left.mp hdisj hkK (hEq ▸ huU)
  -- No vertex of `K` appears in any path of `P0`!
  have hK_not_P0 : ∀ i : Fin P0.length, ∀ k ∈ K, k ∉ P0[i] := by
    intro i k hk hki
    have hsp := hP0.1 _ (List.getElem_mem i.isLt)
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
    obtain ⟨w, hkw⟩ := hstep_mem _ hsp.1 k hki
    have hH : H.Adj k w := hsp.2.2 s(k, w) hkw
    exact (mem_compl.mp hH.2.1) hk
  -- Helper to orient a path ending at `v` and append a disjoint list `tail`!
  have horient : ∀ (i : Fin P0.length) (v : V),
      (P0[i].head (hne i) = v ∨ P0[i].getLast (hne i) = v) →
      ∃ q : List V, 2 ≤ q.length ∧ q.Nodup ∧ (∀ w, w ∈ q ↔ w ∈ P0[i]) ∧
        (↑(steps q) : Multiset (Sym2 V)) = ↑(steps P0[i]) ∧
        ∃ hq : q ≠ [], q.getLast hq = v := by
    intro i v hv
    have hsp := hP0.1 _ (List.getElem_mem i.isLt)
    rcases hv with hhd | hlt
    · refine ⟨P0[i].reverse, by simpa using hsp.1, List.nodup_reverse.mpr hsp.2.1, fun w => List.mem_reverse, ?_,
        List.reverse_ne_nil_iff.mpr (hne i), by rw [List.getLast_reverse]; exact hhd⟩
      rw [steps_reverse, Multiset.coe_reverse]
    · exact ⟨P0[i], hsp.1, hsp.2.1, fun _ => Iff.rfl, rfl, hne i, hlt⟩
  obtain ⟨qA, hqAlen, hqAnd, hqAm, hqAbag, hqAne, hqAlt⟩ := horient iA A (hfA ▸ hf A hAU)
  obtain ⟨qB, hqBlen, hqBnd, hqBm, hqBbag, hqBne, hqBlt⟩ := horient iB B (hfB ▸ hf B hBU)
  obtain ⟨qC, hqClen, hqCnd, hqCm, hqCbag, hqCne, hqClt⟩ := horient iC C (hfC ▸ hf C hCU)
  let tA : List V := [k0, k5, k1, k4, k2, k3]
  let tB : List V := [k1, k0, k2, k5, k3, k4]
  let tC : List V := [k2, k1, k3, k0, k4, k5]
  let e1 : List V := [A, k2, B, k3, C, k5, D, k0, E, k4]
  let e2 : List V := [B, k0, C, k4, A, k3, D, k1, E, k5]
  let e3 : List V := [C, k1, A, k5, B, k4, D, k2, E, k3]
  have hsteps_app : ∀ (q t : List V) (hq : q ≠ []) (ht : t ≠ []),
      steps (q ++ t) = steps q ++ s(q.getLast hq, t.head ht) :: steps t := by
    intro q t; induction q with
    | nil => intro h; exact (h rfl).elim
    | cons a r ih =>
      intro _ ht
      cases r with
      | nil =>
        cases t with
        | nil => exact (ht rfl).elim
        | cons b s => simp [steps_cons_cons, steps_singleton]
      | cons b r' =>
        have := ih (List.cons_ne_nil b r') ht
        simp only [List.cons_append, steps_cons_cons, List.getLast_cons (List.cons_ne_nil b r')] at this ⊢
        rw [this]
  -- Build the replacement list `P'` of length `P0.length + 3`!
  let idxList := List.finRange P0.length
  let rep : Fin P0.length → List V := fun i =>
    if i = iA then qA ++ tA
    else if i = iB then qB ++ tB
    else if i = iC then qC ++ tC
    else P0[i]
  let P' := e1 :: e2 :: e3 :: idxList.map rep
  have hP'_len : P'.length = P0.length + 3 := by simp [P', idxList]
  -- Extract all 15 distinctness facts among `k0..k5`!
  have hndK : k0 ≠ k1 ∧ k0 ≠ k2 ∧ k0 ≠ k3 ∧ k0 ≠ k4 ∧ k0 ≠ k5 ∧
      k1 ≠ k2 ∧ k1 ≠ k3 ∧ k1 ≠ k4 ∧ k1 ≠ k5 ∧
      k2 ≠ k3 ∧ k2 ≠ k4 ∧ k2 ≠ k5 ∧ k3 ≠ k4 ∧ k3 ≠ k5 ∧ k4 ≠ k5 := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true] at hK_nd
    tauto
  obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hndK
  have hnd_tA : tA.Nodup := by
    simp only [tA, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨h05, h01, h04, h02, h03⟩, ⟨h15.symm, h45.symm, h25.symm, h35.symm⟩, ⟨h14, h12, h13⟩, ⟨h24.symm, h34.symm⟩, h23⟩
  have hnd_tB : tB.Nodup := by
    simp only [tB, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨h01.symm, h12, h15, h13, h14⟩, ⟨h02, h05, h03, h04⟩, ⟨h25, h23, h24⟩, ⟨h35.symm, h45.symm⟩, h34⟩
  have hnd_tC : tC.Nodup := by
    simp only [tC, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨h12.symm, h23, h02.symm, h24, h25⟩, ⟨h13, h01.symm, h14, h15⟩, ⟨h03.symm, h34, h35⟩, ⟨h04, h05⟩, h45⟩
  have hnd_e1 : e1.Nodup := by
    have hdis := fun k hk u hu => (hk_not_U k hk u hu).symm
    simp only [e1, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨hdis k2 (by simp) A (by simp), hAB, hdis k3 (by simp) A (by simp), hAC, hdis k5 (by simp) A (by simp), hDA.symm, hdis k0 (by simp) A (by simp), hEA.symm, hdis k4 (by simp) A (by simp)⟩,
      ⟨hk_not_U k2 (by simp) B (by simp), h23, hk_not_U k2 (by simp) C (by simp), h25, hk_not_U k2 (by simp) D (by simp), h02.symm, hk_not_U k2 (by simp) E (by simp), h24⟩,
      ⟨hdis k3 (by simp) B (by simp), hBC, hdis k5 (by simp) B (by simp), hDB.symm, hdis k0 (by simp) B (by simp), hEB.symm, hdis k4 (by simp) B (by simp)⟩,
      ⟨hk_not_U k3 (by simp) C (by simp), h35, hk_not_U k3 (by simp) D (by simp), h03.symm, hk_not_U k3 (by simp) E (by simp), h34⟩,
      ⟨hdis k5 (by simp) C (by simp), hDC.symm, hdis k0 (by simp) C (by simp), hEC.symm, hdis k4 (by simp) C (by simp)⟩,
      ⟨hk_not_U k5 (by simp) D (by simp), h05.symm, hk_not_U k5 (by simp) E (by simp), h45.symm⟩,
      ⟨hdis k0 (by simp) D (by simp), hDE, hdis k4 (by simp) D (by simp)⟩,
      ⟨hk_not_U k0 (by simp) E (by simp), h04⟩,
      hdis k4 (by simp) E (by simp)⟩
  have hnd_e2 : e2.Nodup := by
    have hdis := fun k hk u hu => (hk_not_U k hk u hu).symm
    simp only [e2, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨hdis k0 (by simp) B (by simp), hBC, hdis k4 (by simp) B (by simp), hAB.symm, hdis k3 (by simp) B (by simp), hDB.symm, hdis k1 (by simp) B (by simp), hEB.symm, hdis k5 (by simp) B (by simp)⟩,
      ⟨hk_not_U k0 (by simp) C (by simp), h04, hk_not_U k0 (by simp) A (by simp), h03, hk_not_U k0 (by simp) D (by simp), h01, hk_not_U k0 (by simp) E (by simp), h05⟩,
      ⟨hdis k4 (by simp) C (by simp), hAC.symm, hdis k3 (by simp) C (by simp), hDC.symm, hdis k1 (by simp) C (by simp), hEC.symm, hdis k5 (by simp) C (by simp)⟩,
      ⟨hk_not_U k4 (by simp) A (by simp), h34.symm, hk_not_U k4 (by simp) D (by simp), h14.symm, hk_not_U k4 (by simp) E (by simp), h45⟩,
      ⟨hdis k3 (by simp) A (by simp), hDA.symm, hdis k1 (by simp) A (by simp), hEA.symm, hdis k5 (by simp) A (by simp)⟩,
      ⟨hk_not_U k3 (by simp) D (by simp), h13.symm, hk_not_U k3 (by simp) E (by simp), h35⟩,
      ⟨hdis k1 (by simp) D (by simp), hDE, hdis k5 (by simp) D (by simp)⟩,
      ⟨hk_not_U k1 (by simp) E (by simp), h15⟩,
      hdis k5 (by simp) E (by simp)⟩
  have hnd_e3 : e3.Nodup := by
    have hdis := fun k hk u hu => (hk_not_U k hk u hu).symm
    simp only [e3, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨hdis k1 (by simp) C (by simp), hAC.symm, hdis k5 (by simp) C (by simp), hBC.symm, hdis k4 (by simp) C (by simp), hDC.symm, hdis k2 (by simp) C (by simp), hEC.symm, hdis k3 (by simp) C (by simp)⟩,
      ⟨hk_not_U k1 (by simp) A (by simp), h15, hk_not_U k1 (by simp) B (by simp), h14, hk_not_U k1 (by simp) D (by simp), h12, hk_not_U k1 (by simp) E (by simp), h13⟩,
      ⟨hdis k5 (by simp) A (by simp), hAB, hdis k4 (by simp) A (by simp), hDA.symm, hdis k2 (by simp) A (by simp), hEA.symm, hdis k3 (by simp) A (by simp)⟩,
      ⟨hk_not_U k5 (by simp) B (by simp), h45.symm, hk_not_U k5 (by simp) D (by simp), h25.symm, hk_not_U k5 (by simp) E (by simp), h35.symm⟩,
      ⟨hdis k4 (by simp) B (by simp), hDB.symm, hdis k2 (by simp) B (by simp), hEB.symm, hdis k3 (by simp) B (by simp)⟩,
      ⟨hk_not_U k4 (by simp) D (by simp), h24.symm, hk_not_U k4 (by simp) E (by simp), h34.symm⟩,
      ⟨hdis k2 (by simp) D (by simp), hDE, hdis k3 (by simp) D (by simp)⟩,
      ⟨hk_not_U k2 (by simp) E (by simp), h23⟩,
      hdis k3 (by simp) E (by simp)⟩
  -- Explicit 45-edge list `E45` of all edges incident to `K` (`15` clique + `30` bipartite)!
  let E45 : List (Sym2 V) :=
    [s(A, k0), s(k0, k5), s(k5, k1), s(k1, k4), s(k4, k2), s(k2, k3),
     s(B, k1), s(k1, k0), s(k0, k2), s(k2, k5), s(k5, k3), s(k3, k4),
     s(C, k2), s(k2, k1), s(k1, k3), s(k3, k0), s(k0, k4), s(k4, k5)] ++
    steps e1 ++ steps e2 ++ steps e3
  have hE45_bag : (↑(P'.flatMap steps) : Multiset (Sym2 V)) = ↑(P0.flatMap steps) + ↑E45 := by
    have hmap : (↑((idxList.map rep).flatMap steps) : Multiset (Sym2 V)) =
        ↑(P0.flatMap steps) + ↑[s(A, k0), s(k0, k5), s(k5, k1), s(k1, k4), s(k4, k2), s(k2, k3),
          s(B, k1), s(k1, k0), s(k0, k2), s(k2, k5), s(k5, k3), s(k3, k4),
          s(C, k2), s(k2, k1), s(k1, k3), s(k3, k0), s(k0, k4), s(k4, k5)] := by
      have hlist_sum : ∀ (f : Fin P0.length → Multiset (Sym2 V)),
          (idxList.map f).sum = ∑ i : Fin P0.length, f i := fun f => by
        have haux : ∀ (l : List (Fin P0.length)), l.Nodup → (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a t iht =>
            intro hnd
            obtain ⟨hat, htnd⟩ := List.nodup_cons.mp hnd
            rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hat), iht htnd]
        have hto : idxList.toFinset = Finset.univ := by ext i; simp [idxList]
        rw [haux idxList (List.nodup_finRange P0.length), hto]
      have hflat : ∀ (g : Fin P0.length → List V),
          (↑((idxList.map g).flatMap steps) : Multiset (Sym2 V)) = ∑ i : Fin P0.length, ↑(steps (g i)) := fun g => by
        rw [← hlist_sum]
        have haux : ∀ (l : List (Fin P0.length)),
            (↑((l.map g).flatMap steps) : Multiset (Sym2 V)) = (l.map fun i => (↑(steps (g i)) : Multiset (Sym2 V))).sum := by
          intro l; induction l with
          | nil => simp
          | cons a t iht => simp only [List.map_cons, List.flatMap_cons, List.sum_cons, ← Multiset.coe_add, iht]
        exact haux idxList
      have hP0_eq : (↑(P0.flatMap steps) : Multiset (Sym2 V)) = ∑ i : Fin P0.length, ↑(steps P0[i]) := by
        have h1 := hflat (fun i => P0[i])
        have h2 : idxList.map (fun i => P0[i]) = P0 := by simp [idxList]
        rwa [h2] at h1
      rw [hflat rep, hP0_eq]
      let extra : Fin P0.length → Multiset (Sym2 V) := fun i =>
        if i = iA then ↑(s(A, k0) :: steps tA)
        else if i = iB then ↑(s(B, k1) :: steps tB)
        else if i = iC then ↑(s(C, k2) :: steps tC)
        else 0
      have hrep_i : ∀ i : Fin P0.length, (↑(steps (rep i)) : Multiset (Sym2 V)) = ↑(steps P0[i]) + extra i := fun i => by
        dsimp only [rep, extra]
        by_cases h1 : i = iA
        · subst h1; simp only [ite_true, hsteps_app qA tA hqAne (by simp [tA]), hqAlt, tA, List.head_cons,
            ← Multiset.coe_add, hqAbag]
        · by_cases h2 : i = iB
          · subst h2; simp only [h1, ite_false, ite_true, hsteps_app qB tB hqBne (by simp [tB]), hqBlt,
              tB, List.head_cons, ← Multiset.coe_add, hqBbag]
          · by_cases h3 : i = iC
            · subst h3; simp only [h1, h2, ite_false, ite_true, hsteps_app qC tC hqCne (by simp [tC]), hqClt,
                tC, List.head_cons, ← Multiset.coe_add, hqCbag]
            · simp [h1, h2, h3]
      simp_rw [hrep_i]
      rw [Finset.sum_add_distrib]
      congr 1
      have hsum_ex : ∑ i : Fin P0.length, extra i =
          (↑(s(A, k0) :: steps tA) : Multiset (Sym2 V)) + ↑(s(B, k1) :: steps tB) + ↑(s(C, k2) :: steps tC) := by
        have h1 : ∀ i : Fin P0.length, extra i =
            (if i = iA then ↑(s(A, k0) :: steps tA) else 0) +
            (if i = iB then ↑(s(B, k1) :: steps tB) else 0) +
            (if i = iC then ↑(s(C, k2) :: steps tC) else 0) := fun i => by
          dsimp only [extra]
          by_cases ha : i = iA
          · subst ha; simp [hiAB, hiAC]
          · by_cases hb : i = iB
            · subst hb; simp [ha, hiBC]
            · by_cases hc : i = iC
              · subst hc; simp [ha, hb]
              · simp [ha, hb, hc]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
      rw [hsum_ex]
      simp only [tA, tB, tC, steps_cons_cons, steps_singleton, Multiset.coe_add, List.cons_append, List.nil_append]
    simp only [P', List.flatMap_cons, ← Multiset.coe_add, hmap, E45]
    ac_rfl
  -- Prove `E45` contains EVERY edge incident to `K` in `G` EXACTLY ONCE (by cardinality 45 = 15 + 30)!
  let EK : Finset (Sym2 V) := (Finset.univ : Finset (Sym2 V)).filter fun e => e ∈ G.edgeSet ∧ e ∉ H.edgeSet
  have hEK_iff : ∀ e : Sym2 V, e ∈ EK ↔ (∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ e = s(a, b)) ∨ (∃ a ∈ K, ∃ b ∈ U, e = s(a, b)) := by
    intro e; rcases sym2_exists_eq e with ⟨x, y, rfl⟩
    simp only [EK, mem_filter, mem_univ, true_and, mem_edgeSet, H, restrictGraph, mem_compl, not_and, not_not]
    constructor
    · rintro ⟨hG, hnotH⟩
      by_cases hxK : x ∈ K
      · rcases hK_nbr x hxK y hG with hyK | hyU
        · exact Or.inl ⟨x, hxK, y, hyK, hG.ne, rfl⟩
        · exact Or.inr ⟨x, hxK, y, hyU, rfl⟩
      · have hyK : y ∈ K := by by_contra h; exact h (hnotH hG hxK)
        rcases hK_nbr y hyK x hG.symm with hxK' | hxU
        · exact (hxK hxK').elim
        · exact Or.inr ⟨y, hyK, x, hxU, Sym2.eq_swap⟩
    · rintro (⟨a, ha, b, hb, hab, hEq⟩ | ⟨a, ha, b, hb, hEq⟩)
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hK_cliq x ha y hb hab, fun _ h => (h ha).elim⟩
        · exact ⟨hK_cliq x hb y ha hab.symm, fun _ h => (h hb).elim⟩
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hKU x ha y hb, fun _ h => (h ha).elim⟩
        · exact ⟨(hKU y ha x hb).symm, fun _ _ => ha⟩
  have hE45_flat : E45 =
      [s(A, k0), s(k0, k5), s(k5, k1), s(k1, k4), s(k4, k2), s(k2, k3),
       s(B, k1), s(k1, k0), s(k0, k2), s(k2, k5), s(k5, k3), s(k3, k4),
       s(C, k2), s(k2, k1), s(k1, k3), s(k3, k0), s(k0, k4), s(k4, k5),
       s(A, k2), s(k2, B), s(B, k3), s(k3, C), s(C, k5), s(k5, D), s(D, k0), s(k0, E), s(E, k4),
       s(B, k0), s(k0, C), s(C, k4), s(k4, A), s(A, k3), s(k3, D), s(D, k1), s(k1, E), s(E, k5),
       s(C, k1), s(k1, A), s(A, k5), s(k5, B), s(B, k4), s(k4, D), s(D, k2), s(k2, E), s(E, k3)] := by
    simp [E45, e1, e2, e3, steps_cons_cons, steps_singleton]
  have hEK_sub_E45 : ∀ e ∈ EK, e ∈ E45 := by
    let v11 : Fin 11 → V := fun i =>
      match i.1 with
      | 0 => k0 | 1 => k1 | 2 => k2 | 3 => k3 | 4 => k4 | 5 => k5
      | 6 => A  | 7 => B  | 8 => C  | 9 => D  | _ => E
    let E45_idx : List (Fin 11 × Fin 11) :=
      [(6,0), (0,5), (5,1), (1,4), (4,2), (2,3),
       (7,1), (1,0), (0,2), (2,5), (5,3), (3,4),
       (8,2), (2,1), (1,3), (3,0), (0,4), (4,5),
       (6,2), (2,7), (7,3), (3,8), (8,5), (5,9), (9,0), (0,10), (10,4),
       (7,0), (0,8), (8,4), (4,6), (6,3), (3,9), (9,1), (1,10), (10,5),
       (8,1), (1,6), (6,5), (5,7), (7,4), (4,9), (9,2), (2,10), (10,3)]
    have hE45_map : E45 = E45_idx.map (fun p => s(v11 p.1, v11 p.2)) := by
      rw [hE45_flat]; rfl
    have hidx_cov : ∀ i j : Fin 11,
        ((i.1 < 6 ∧ j.1 < 6 ∧ i ≠ j) ∨ (i.1 < 6 ∧ 6 ≤ j.1)) →
        (i, j) ∈ E45_idx ∨ (j, i) ∈ E45_idx := by decide
    have hK_idx : ∀ a ∈ K, ∃ i : Fin 11, i.1 < 6 ∧ v11 i = a := fun a ha => by
      rw [hK_eq] at ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
      · exact ⟨5, by decide, rfl⟩
    have hU_idx : ∀ b ∈ U, ∃ j : Fin 11, 6 ≤ j.1 ∧ v11 j = b := fun b hb => by
      rw [hU_eq] at hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact ⟨6, by decide, rfl⟩
      · exact ⟨7, by decide, rfl⟩
      · exact ⟨8, by decide, rfl⟩
      · exact ⟨9, by decide, rfl⟩
      · exact ⟨10, by decide, rfl⟩
    intro e he
    rw [hEK_iff] at he
    rw [hE45_map]
    rcases he with ⟨a, ha, b, hb, hab, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := hK_idx a ha
      obtain ⟨j, hj, rfl⟩ := hK_idx b hb
      have hij : i ≠ j := fun h => hab (congrArg v11 h)
      rcases hidx_cov i j (Or.inl ⟨hi, hj, hij⟩) with hm | hm
      · exact List.mem_map.mpr ⟨(i, j), hm, rfl⟩
      · exact List.mem_map.mpr ⟨(j, i), hm, Sym2.eq_swap⟩
    · obtain ⟨i, hi, rfl⟩ := hK_idx a ha
      obtain ⟨j, hj, rfl⟩ := hU_idx b hb
      rcases hidx_cov i j (Or.inr ⟨hi, hj⟩) with hm | hm
      · exact List.mem_map.mpr ⟨(i, j), hm, rfl⟩
      · exact List.mem_map.mpr ⟨(j, i), hm, Sym2.eq_swap⟩
  have hE45_sub_EK : ∀ e ∈ E45, e ∈ EK := by
    intro e he
    rw [hEK_iff]
    have hK_mem : k0 ∈ K ∧ k1 ∈ K ∧ k2 ∈ K ∧ k3 ∈ K ∧ k4 ∈ K ∧ k5 ∈ K := by rw [hK_eq]; simp
    have hKK : ∀ a b : V, a ∈ K → b ∈ K → a ≠ b → (∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ s(a, b) = s(x, y)) ∨ (∃ x ∈ K, ∃ y ∈ U, s(a, b) = s(x, y)) :=
      fun a b ha hb hab => Or.inl ⟨a, ha, b, hb, hab, rfl⟩
    have hKU_l : ∀ a b : V, a ∈ K → b ∈ U → (∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ s(a, b) = s(x, y)) ∨ (∃ x ∈ K, ∃ y ∈ U, s(a, b) = s(x, y)) :=
      fun a b ha hb => Or.inr ⟨a, ha, b, hb, rfl⟩
    have hKU_r : ∀ a b : V, a ∈ U → b ∈ K → (∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ s(a, b) = s(x, y)) ∨ (∃ x ∈ K, ∃ y ∈ U, s(a, b) = s(x, y)) :=
      fun a b ha hb => Or.inr ⟨b, hb, a, ha, Sym2.eq_swap⟩
    simp only [E45, List.mem_append] at he
    rcases he with ((h18 | he1) | he2) | he3
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h18
      rcases h18 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hKU_r _ _ hAU hK_mem.1
      · exact hKK _ _ hK_mem.1 hK_mem.2.2.2.2.2 h05
      · exact hKK _ _ hK_mem.2.2.2.2.2 hK_mem.2.1 h15.symm
      · exact hKK _ _ hK_mem.2.1 hK_mem.2.2.2.2.1 h14
      · exact hKK _ _ hK_mem.2.2.2.2.1 hK_mem.2.2.1 h24.symm
      · exact hKK _ _ hK_mem.2.2.1 hK_mem.2.2.2.1 h23
      · exact hKU_r _ _ hBU hK_mem.2.1
      · exact hKK _ _ hK_mem.2.1 hK_mem.1 h01.symm
      · exact hKK _ _ hK_mem.1 hK_mem.2.2.1 h02
      · exact hKK _ _ hK_mem.2.2.1 hK_mem.2.2.2.2.2 h25
      · exact hKK _ _ hK_mem.2.2.2.2.2 hK_mem.2.2.2.1 h35.symm
      · exact hKK _ _ hK_mem.2.2.2.1 hK_mem.2.2.2.2.1 h34
      · exact hKU_r _ _ hCU hK_mem.2.2.1
      · exact hKK _ _ hK_mem.2.2.1 hK_mem.2.1 h12.symm
      · exact hKK _ _ hK_mem.2.1 hK_mem.2.2.2.1 h13
      · exact hKK _ _ hK_mem.2.2.2.1 hK_mem.1 h03.symm
      · exact hKK _ _ hK_mem.1 hK_mem.2.2.2.2.1 h04
      · exact hKK _ _ hK_mem.2.2.2.2.1 hK_mem.2.2.2.2.2 h45
    · simp only [e1, steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he1
      rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hKU_r _ _ hAU hK_mem.2.2.1
      · exact hKU_l _ _ hK_mem.2.2.1 hBU
      · exact hKU_r _ _ hBU hK_mem.2.2.2.1
      · exact hKU_l _ _ hK_mem.2.2.2.1 hCU
      · exact hKU_r _ _ hCU hK_mem.2.2.2.2.2
      · exact hKU_l _ _ hK_mem.2.2.2.2.2 hDU
      · exact hKU_r _ _ hDU hK_mem.1
      · exact hKU_l _ _ hK_mem.1 hEU
      · exact hKU_r _ _ hEU hK_mem.2.2.2.2.1
    · simp only [e2, steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he2
      rcases he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hKU_r _ _ hBU hK_mem.1
      · exact hKU_l _ _ hK_mem.1 hCU
      · exact hKU_r _ _ hCU hK_mem.2.2.2.2.1
      · exact hKU_l _ _ hK_mem.2.2.2.2.1 hAU
      · exact hKU_r _ _ hAU hK_mem.2.2.2.1
      · exact hKU_l _ _ hK_mem.2.2.2.1 hDU
      · exact hKU_r _ _ hDU hK_mem.2.1
      · exact hKU_l _ _ hK_mem.2.1 hEU
      · exact hKU_r _ _ hEU hK_mem.2.2.2.2.2
    · simp only [e3, steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he3
      rcases he3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hKU_r _ _ hCU hK_mem.2.1
      · exact hKU_l _ _ hK_mem.2.1 hAU
      · exact hKU_r _ _ hAU hK_mem.2.2.2.2.2
      · exact hKU_l _ _ hK_mem.2.2.2.2.2 hBU
      · exact hKU_r _ _ hBU hK_mem.2.2.2.2.1
      · exact hKU_l _ _ hK_mem.2.2.2.2.1 hDU
      · exact hKU_r _ _ hDU hK_mem.2.2.1
      · exact hKU_l _ _ hK_mem.2.2.1 hEU
      · exact hKU_r _ _ hEU hK_mem.2.2.2.1
  have hEK_card : EK.card = 45 := by
    -- `EK` is the disjoint union of the 15 `K`-clique edges and the 30 `K × U` edges!
    let E1 : Finset (Sym2 V) := K.offDiag.image fun p => s(p.1, p.2)
    let E2 : Finset (Sym2 V) := (K ×ˢ U).image fun p => s(p.1, p.2)
    have hE1_15 : E1.card = 15 := by
      have hfib : ∀ e ∈ E1, (K.offDiag.filter fun p => s(p.1, p.2) = e).card = 2 := by
        intro e he; obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
        obtain ⟨haK, hbK, hne⟩ := mem_offDiag.mp hab
        have hEq : (K.offDiag.filter fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩; simp only [mem_filter, mem_offDiag, Sym2.eq_iff, mem_insert, mem_singleton, Prod.mk.injEq]
          exact ⟨fun h => h.2, fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨⟨haK, hbK, hne⟩, Or.inl ⟨rfl, rfl⟩⟩; exact ⟨⟨hbK, haK, hne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
        rw [hEq, card_pair (fun h => hne (Prod.mk.inj h).1)]
      have htot : K.offDiag.card = 2 * E1.card := by
        have hbi : K.offDiag = E1.biUnion fun e => K.offDiag.filter fun p => s(p.1, p.2) = e := by
          ext p; simp only [mem_biUnion, mem_filter, E1, mem_image]
          exact ⟨fun hp => ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
        conv_lhs => rw [hbi]
        rw [Finset.card_biUnion (fun e1 _ e2 _ h12 => Finset.disjoint_left.mpr fun p h1 h2 =>
          h12 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)),
          Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.offDiag_card, hK6] at htot; omega
    have hE2_30 : E2.card = 30 := by
      rw [Finset.card_image_of_injOn (fun p1 hp1 p2 hp2 hEq => by
        obtain ⟨h1K, h1U⟩ := mem_product.mp (Finset.mem_coe.mp hp1)
        obtain ⟨h2K, h2U⟩ := mem_product.mp (Finset.mem_coe.mp hp2)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exact (Finset.disjoint_left.mp hdisj h1K (h1 ▸ h2U)).elim),
        Finset.card_product, hK6, hU5]
    have hdisj_12 : Disjoint E1 E2 := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨⟨a1, b1⟩, h1', rfl⟩ := mem_image.mp h1
      obtain ⟨⟨a2, b2⟩, h2', hEq⟩ := mem_image.mp h2
      obtain ⟨ha1, hb1, _⟩ := mem_offDiag.mp h1'
      obtain ⟨_, hb2⟩ := mem_product.mp h2'
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hdisj hb1 (h2 ▸ hb2)
      · exact Finset.disjoint_left.mp hdisj ha1 (h2 ▸ hb2)
    have hEq_EK : EK = E1 ∪ E2 := by
      ext e; rw [hEK_iff, mem_union]
      simp only [E1, E2, mem_image, mem_offDiag, mem_product, Prod.exists]
      constructor
      · rintro (⟨a, ha, b, hb, hab, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
        · exact Or.inl ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
        · exact Or.inr ⟨a, b, ⟨ha, hb⟩, rfl⟩
      · rintro (⟨a, b, ⟨ha, hb, hab⟩, rfl⟩ | ⟨a, b, ⟨ha, hb⟩, rfl⟩)
        · exact Or.inl ⟨a, ha, b, hb, hab, rfl⟩
        · exact Or.inr ⟨a, ha, b, hb, rfl⟩
    rw [hEq_EK, Finset.card_union_of_disjoint hdisj_12, hE1_15, hE2_30]
  have hE45_toFinset : E45.toFinset = EK := by
    ext e; rw [List.mem_toFinset]; exact ⟨hE45_sub_EK e, hEK_sub_E45 e⟩
  have hE45_len : E45.length = 45 := by simp [E45, e1, e2, e3, steps_cons_cons, steps_singleton]
  have hE45_nd : E45.Nodup := by
    rw [← List.dedup_eq_self]
    exact (List.dedup_sublist E45).eq_of_length (by rw [← List.card_toFinset, hE45_toFinset, hEK_card, hE45_len])
  have hnd_P' : (P'.flatMap steps).Nodup := by
    rw [← Multiset.coe_nodup, hE45_bag, Multiset.nodup_add]
    refine ⟨Multiset.coe_nodup.mpr hP0.2.1, Multiset.coe_nodup.mpr hE45_nd,
      Multiset.disjoint_left.mpr fun {e} heP he45 => ?_⟩
    have hH := (hP0.2.2 e).mp (Multiset.mem_coe.mp heP)
    exact (mem_filter.mp (hE45_sub_EK e (Multiset.mem_coe.mp he45))).2.2 hH
  have hmem_P' : ∀ e : Sym2 V, e ∈ P'.flatMap steps ↔ e ∈ G.edgeSet := by
    intro e
    rw [← Multiset.mem_coe, hE45_bag, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe, hP0.2.2 e]
    constructor
    · rintro (hH | he45)
      · rcases sym2_exists_eq e with ⟨a, b, rfl⟩; exact hH.1
      · exact (mem_filter.mp (hE45_sub_EK e he45)).2.1
    · intro hG
      by_cases hH : e ∈ H.edgeSet
      · exact Or.inl hH
      · exact Or.inr (hEK_sub_E45 e (mem_filter.mpr ⟨mem_univ e, hG, hH⟩))
  refine ⟨P', ⟨fun p hp => ?_, hnd_P', hmem_P'⟩, by omega⟩
  have hpe : ∀ e ∈ steps p, e ∈ G.edgeSet := fun e he => (hmem_P' e).mp (List.mem_flatMap.mpr ⟨p, hp, he⟩)
  simp only [P', List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | rfl | rfl | ⟨i, _, rfl⟩
  · exact ⟨by simp [e1], hnd_e1, hpe⟩
  · exact ⟨by simp [e2], hnd_e2, hpe⟩
  · exact ⟨by simp [e3], hnd_e3, hpe⟩
  · dsimp only [rep]
    have hdisj_t : ∀ (i0 : Fin P0.length) (q t : List V),
        (∀ w, w ∈ q ↔ w ∈ P0[i0]) → (∀ k ∈ t, k ∈ K) → Disjoint q.toFinset t.toFinset := fun i0 q t hqm htK =>
      Finset.disjoint_left.mpr fun w h1 h2 =>
        hK_not_P0 i0 w (htK w (List.mem_toFinset.mp h2)) ((hqm w).mp (List.mem_toFinset.mp h1))
    have ht_in_K : ∀ t ∈ ([tA, tB, tC] : List (List V)), ∀ k ∈ t, k ∈ K := fun t ht k hk => by
      rw [hK_eq]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · simp only [tA, List.mem_cons, List.mem_nil_iff, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simp only [tB, List.mem_cons, List.mem_nil_iff, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simp only [tC, List.mem_cons, List.mem_nil_iff, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    dsimp only [rep] at hpe ⊢
    split_ifs at hpe ⊢ with h1 h2 h3
    · refine ⟨by simp [tA], List.nodup_append.mpr ⟨hqAnd, hnd_tA, fun u hu v hv hEq =>
        Finset.disjoint_left.mp (hdisj_t iA qA tA hqAm (ht_in_K tA (by simp))) (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (hEq ▸ hv))⟩, hpe⟩
    · refine ⟨by simp [tB], List.nodup_append.mpr ⟨hqBnd, hnd_tB, fun u hu v hv hEq =>
        Finset.disjoint_left.mp (hdisj_t iB qB tB hqBm (ht_in_K tB (by simp))) (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (hEq ▸ hv))⟩, hpe⟩
    · refine ⟨by simp [tC], List.nodup_append.mpr ⟨hqCnd, hnd_tC, fun u hu v hv hEq =>
        Finset.disjoint_left.mp (hdisj_t iC qC tC hqCm (ht_in_K tC (by simp))) (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (hEq ▸ hv))⟩, hpe⟩
    · have hsp := hP0.1 _ (List.getElem_mem i.isLt); exact ⟨hsp.1, hsp.2.1, hpe⟩

/-- Helper: `restrictGraph G {x}ᶜ` isolates `x` and deletes exactly the incident edges of `x`! -/
lemma nbr_delete_vertex_self (G : SimpleGraph V) (x : V) :
    nbr (restrictGraph G {x}ᶜ) x = ∅ := by
  ext w; simp [restrictGraph, mem_nbr]

/-- **Cost-1 `K_6 h_x = 1` Restoration (`UNCONDITIONAL_9_14_AND_5_8.md` L671):**
    Deleting `x` with 5 leaves `Z` (turning odd) and 1 odd neighbor `w` restores at cost `≤ 1`! -/
theorem restore_k6_hx1 {G : SimpleGraph V} {x w : V} {Z : Finset V}
    (hZ5 : Z.card = 5) (hxZ : x ∉ Z) (hwZ : w ∉ Z) (hwx : w ≠ x)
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
  have hno_xw : ¬ (addStar H x Z).Adj x w := by
    rintro (hH | ⟨_, z, hzZ, hEq⟩)
    · exact mem_compl.mp hH.2.1 (mem_singleton_self x)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hwZ hzZ; exact hxZ hzZ
  have hG_iff : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ (addStar H x Z).edgeSet ∨ e ∈ steps [x, w] := by
    intro e; rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [mem_edgeSet, addStar, addEdges, H, restrictGraph, mem_compl, mem_singleton,
      steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · intro hG
      by_cases ha : a = x
      · subst ha
        have hb : b ∈ insert w Z := hnbr ▸ (mem_nbr G).mpr hG
        rcases mem_insert.mp hb with rfl | hbZ; exact Or.inr rfl; exact Or.inl (Or.inr ⟨hG.ne, b, hbZ, rfl⟩)
      · by_cases hb : b = x
        · subst hb
          have ha' : a ∈ insert w Z := hnbr ▸ (mem_nbr G).mpr hG.symm
          rcases mem_insert.mp ha' with rfl | haZ; exact Or.inr Sym2.eq_swap; exact Or.inl (Or.inr ⟨hG.ne, a, haZ, Sym2.eq_swap⟩)
        · exact Or.inl (Or.inl ⟨hG, ha, hb⟩)
    · rintro ((⟨hG, _, _⟩ | ⟨_, z, hzZ, hEq⟩) | hEq)
      · exact hG
      · have hGz : G.Adj x z := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_of_mem hzZ)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGz; exact hGz.symm
      · have hGw : G.Adj x w := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_self w Z)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGw; exact hGw.symm
  have hpnd : ([x, w] : List V).Nodup := by simp [hwx.symm]
  have hdisj : ∀ e ∈ steps [x, w], e ∉ (addStar H x Z).edgeSet := fun e he => by
    simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he; subst he; exact hno_xw
  have hpatch : Patch [x, w] C := patch_of_mixed hm (by simp) hpnd hdisj
  have hcov : PathCover (bag [x, w] C) (C.length + 1) := by
    by_cases hC0 : C = []
    · subst hC0; exact ⟨[[x, w]], by simp, fun p hp => by rw [List.mem_singleton.mp hp]; exact ⟨by simp, hpnd⟩, by simp [bag, cyclesBag]⟩
    · have hpos : 1 ≤ C.length := by cases C with | nil => exact (hC0 rfl).elim | cons _ _ => simp
      exact short (x := x) hpatch (by simp) hcom hpos (by simp) (by simp; omega)
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_pathCover hm hpnd hcov hdisj hG_iff
  exact ⟨P, hP, by omega⟩

/-- **Cost-1 `K_6 h_x = 3` Nonedge Restoration (`UNCONDITIONAL_9_14_AND_5_8.md` L675):**
    `H = addEdges (restrictGraph G {x}ᶜ) {s(u, v)}` restores at cost `≤ 1` via edge subdivision
    `uv -> u x v`, `star` on `Z` (`q ≤ 2`), and `short` on `[x, w]`! -/
theorem restore_k6_hx3_nonedge {G : SimpleGraph V} {x u v w : V} {Z : Finset V}
    (hZ5 : Z.card = 5) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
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
  have hH_uv : H.Adj u v := Or.inr ⟨huv, rfl⟩
  obtain ⟨P1, hP1, hP1len, hP1ends⟩ := subdivide_edge_on_decomp hP0 hH_uv hx_iso
  let H1 := addEdges (deleteEdges H {s(u, v)}) {s(u, x), s(x, v)}
  have hH1_del : deleteEdges H {s(u, v)} = restrictGraph G {x}ᶜ := by
    ext a b; simp only [H, deleteEdges, addEdges, restrictGraph, Set.mem_singleton_iff, mem_compl, mem_singleton]
    constructor
    · rintro ⟨hG | ⟨_, hEq⟩, hne⟩; exact hG; exact (hne hEq).elim
    · intro hG; refine ⟨Or.inl hG, fun hEq => ?_⟩
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno_uv hG.1
      · exact hno_uv hG.1.symm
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
      rcases h1 with rfl | rfl
      · exact deg_odd_imp_ends_pos hP0 hodd.1
      · exact deg_odd_imp_ends_pos hP0 hodd.2.1
    · exact deg_odd_imp_ends_pos hP0 (hodd.2.2 y h2)
  obtain ⟨R, C, hm, hcom, hlen, hCle, _⟩ := star hP1 hfresh hends
  have hno_xw : ¬ (addStar H1 x Z).Adj x w := by
    rintro (h1 | ⟨_, z, hzZ, hEq⟩)
    · have : w ∈ ({u, v} : Finset V) := hnbr_H1_x ▸ (mem_nbr H1).mpr h1
      simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact huw h.symm; exact hvw h.symm
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hwZ hzZ; exact hxZ hzZ
  have hG_iff : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ (addStar H1 x Z).edgeSet ∨ e ∈ steps [x, w] := by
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
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hG.ne, b, hbZ, rfl⟩)
      · by_cases hb : b = x
        · subst hb
          have ha' : a ∈ insert u (insert v (insert w Z)) := hnbr ▸ (mem_nbr G).mpr hG.symm
          simp only [mem_insert] at ha'
          rcases ha' with rfl | rfl | rfl | haZ
          · exact Or.inl (Or.inl (Or.inr ⟨hux, Or.inl rfl⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hvx, Or.inr Sym2.eq_swap⟩))
          · exact Or.inr Sym2.eq_swap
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
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGw; exact hGw.symm
  have hpnd : ([x, w] : List V).Nodup := by simp [hwx.symm]
  have hdisj : ∀ e ∈ steps [x, w], e ∉ (addStar H1 x Z).edgeSet := fun e he => by
    simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he; subst he; exact hno_xw
  have hpatch : Patch [x, w] C := patch_of_mixed hm (by simp) hpnd hdisj
  have hcov : PathCover (bag [x, w] C) (C.length + 1) := by
    by_cases hC0 : C = []
    · subst hC0; exact ⟨[[x, w]], by simp, fun p hp => by rw [List.mem_singleton.mp hp]; exact ⟨by simp, hpnd⟩, by simp [bag, cyclesBag]⟩
    · have hpos : 1 ≤ C.length := by cases C with | nil => exact (hC0 rfl).elim | cons _ _ => simp
      exact short (x := x) hpatch (by simp) hcom hpos (by simp) (by simp; omega)
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_pathCover hm hpnd hcov hdisj hG_iff
  exact ⟨P, hP, by omega⟩

/-- **Cost-1 `K_6 h_x = 3` Triangle Restoration (`UNCONDITIONAL_9_14_AND_5_8.md` L676):**
    `H = deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}` restores at cost `≤ 1` via
    `isolated_star_avoid_double` (`q ≤ 2` cycles) + `short` on `[u, v, x, w]` (`4 + 2 = 6`)! -/
theorem restore_k6_hx3_triangle_simple {G : SimpleGraph V} {x u v w : V} {Z : Finset V}
    (hZ5 : Z.card = 5) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hux : u ≠ x) (hvx : v ≠ x) (hwx : w ≠ x)
    (hxZ : x ∉ Z) (huZ : u ∉ Z) (hvZ : v ∉ Z) (hwZ : w ∉ Z)
    (hnbr : nbr G x = insert u (insert v (insert w Z)))
    (hadj_uv : G.Adj u v)
    (hodd : let H := deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}
      (nbr H u).card % 2 = 1 ∧ (nbr H v).card % 2 = 1 ∧ ∀ z ∈ Z, (nbr H z).card % 2 = 1) :
    Lift (deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}) G 1 := by
  let H := deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}
  intro P0 hP0
  have hx_iso : nbr H x = ∅ := by
    ext y; simp [H, deleteEdges, restrictGraph, mem_nbr]
  obtain ⟨y, hyuv, R, C, hm, hcom, hlen, hCle⟩ :=
    isolated_star_avoid_double hP0 hx_iso hZ5 huv hxZ hux hvx huZ hvZ
      (fun z hz => deg_odd_imp_ends_pos hP0 (hodd.2.2 z hz))
      (deg_odd_imp_ends_pos hP0 hodd.1) (deg_odd_imp_ends_pos hP0 hodd.2.1)
  -- Name the unchosen vertex `y'` (`{y, y'} = {u, v}`), reserved 4-path is `[y, y', x, w]`!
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
  have hcov : PathCover (bag [y, y', x, w] C) (C.length + 1) := by
    by_cases hC0 : C = []
    · subst hC0; exact ⟨[[y, y', x, w]], by simp, fun p hp => by rw [List.mem_singleton.mp hp]; exact ⟨by simp, hpnd⟩, by simp [bag, cyclesBag]⟩
    · have hpos : 1 ≤ C.length := by cases C with | nil => exact (hC0 rfl).elim | cons _ _ => simp
      exact short (x := x) hpatch (by simp) hcom hpos (by simp) (by simp; omega)
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_pathCover hm hpnd hcov hdisj hG_iff
  exact ⟨P, hP, by omega⟩

/-- **Unified `h_x = 2` Nonedge Restoration (Lemma 1 `K_7 h_x = 2` AND Lemma 2 Corollary `D = 10, h_x = 2`):**
    For any `|Z| ≤ 8` and `¬ G.Adj u v`, `H = addEdges (restrictGraph G {x}ᶜ) {s(u, v)}`
    restores at cost `≤ 1` via `subdivide_edge_on_decomp` + `star` (`q ≤ 4 ≤ 7`) + `packet7`! -/
theorem restore_hx2_nonedge {G : SimpleGraph V} {x u v : V} {Z : Finset V}
    (hZ_le8 : Z.card ≤ 8) (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x)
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
      exact packet7 hcp hcom hpos (by omega)
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_cycleCover hm hcov
  exact ⟨P, hP, by omega⟩

/-- **Unified `h_x = 2` Edge Restoration (Lemma 1 `K_7 h_x = 2` AND Lemma 2 Corollary `D = 10, h_x = 2`):**
    For any `|Z| ≤ 8` and `G.Adj u v`, `H = deleteEdges (restrictGraph G {x}ᶜ) {s(u, v)}`
    restores at cost `≤ 1` via `star` on `insert u Z` (`q ≤ 4`) + `path3_four_cycles`/`short` on `[u, v, x]`! -/
theorem restore_hx2_edge {G : SimpleGraph V} {x u v : V} {Z : Finset V}
    (hZ_le8 : Z.card ≤ 8) (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x)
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
  have hcard_uZ : (insert u Z).card ≤ 9 := by rw [card_insert_of_notMem huZ]; omega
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
  have hcov : PathCover (bag [u, v, x] C) (C.length + 1) := by
    by_cases hC0 : C = []
    · subst hC0; exact ⟨[[u, v, x]], by simp, fun p hp => by rw [List.mem_singleton.mp hp]; exact ⟨by simp, hpnd⟩, by simp [bag, cyclesBag]⟩
    · by_cases hC4 : C.length = 4
      · rw [hC4]; exact path3_four_cycles hpatch hcom hC4
      · have hpos : 1 ≤ C.length := by cases C with | nil => exact (hC0 rfl).elim | cons _ _ => simp
        exact short (x := x) hpatch (by simp) hcom hpos (by simp) (by simp; omega)
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_pathCover hm hpnd hcov hdisj hG_iff
  exact ⟨P, hP, by omega⟩

/-- **Stage 2 `Move B` Restoration (`BELOW_9_14_TOWARD_5_8_CRACK.md` §3 Stage 2):**
    Deleting an even vertex `x` with `Z` even leaves and `1` odd neighbor `u` restores via
    `star` on `Z` (`q ≤ Z.card / 2` cycles) + `short`/`five_edge` + `batch7`! -/
theorem restore_h1_moveB {G : SimpleGraph V} {x u : V} {Z : Finset V}
    (hxZ : x ∉ Z) (huZ : u ∉ Z) (hux : u ≠ x)
    (hnbr : nbr G x = insert u Z)
    (hZ_odd : ∀ z ∈ Z, (nbr (restrictGraph G {x}ᶜ) z).card % 2 = 1) :
    Lift (restrictGraph G {x}ᶜ) G (if Z.card / 2 ≤ 5 then 1 else 1 + ((Z.card / 2 - 5) + 6) / 7) := by
  let H := restrictGraph G {x}ᶜ
  intro P0 hP0
  have hx_iso : nbr H x = ∅ := nbr_delete_vertex_self G x
  have hfresh : FreshStar H x Z := ⟨hxZ, fun z _ hH => mem_compl.mp hH.2.1 (mem_singleton_self x)⟩
  have hends : ∀ v ∈ nbr H x ∪ Z, 0 < ends P0 v := fun v hv => by
    rw [hx_iso, empty_union] at hv; exact deg_odd_imp_ends_pos hP0 (hZ_odd v hv)
  obtain ⟨R, C, hm, hcom, hlen, hCle, _⟩ := star hP0 hfresh hends
  have hno_xu : ¬ (addStar H x Z).Adj x u := by
    rintro (hH | ⟨_, z, hzZ, hEq⟩)
    · exact mem_compl.mp hH.2.1 (mem_singleton_self x)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact huZ hzZ; exact hxZ hzZ
  have hG_iff : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ (addStar H x Z).edgeSet ∨ e ∈ steps [u, x] := by
    intro e; rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [mem_edgeSet, addStar, addEdges, H, restrictGraph, mem_compl, mem_singleton,
      steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · intro hG
      by_cases ha : a = x
      · subst ha
        have hb : b ∈ insert u Z := hnbr ▸ (mem_nbr G).mpr hG
        rcases mem_insert.mp hb with rfl | hbZ; exact Or.inr Sym2.eq_swap; exact Or.inl (Or.inr ⟨hG.ne, b, hbZ, rfl⟩)
      · by_cases hb : b = x
        · subst hb
          have ha' : a ∈ insert u Z := hnbr ▸ (mem_nbr G).mpr hG.symm
          rcases mem_insert.mp ha' with rfl | haZ; exact Or.inr rfl; exact Or.inl (Or.inr ⟨hG.ne, a, haZ, Sym2.eq_swap⟩)
        · exact Or.inl (Or.inl ⟨hG, ha, hb⟩)
    · rintro ((⟨hG, _, _⟩ | ⟨_, z, hzZ, hEq⟩) | hEq)
      · exact hG
      · have hGz : G.Adj x z := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_of_mem hzZ)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGz; exact hGz.symm
      · have hGu : G.Adj x u := (mem_nbr G).mp (hnbr.symm ▸ mem_insert_self u Z)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGu.symm; exact hGu
  have hpnd : ([u, x] : List V).Nodup := by simp [hux]
  have hdisj : ∀ e ∈ steps [u, x], e ∉ (addStar H x Z).edgeSet := fun e he => by
    simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he; subst he; exact fun h => hno_xu h.symm
  have hpatch : Patch [u, x] C := patch_of_mixed hm (by simp) hpnd hdisj
  let r_cost := if Z.card / 2 ≤ 5 then 1 else 1 + ((Z.card / 2 - 5) + 6) / 7
  have hcov : PathCover (bag [u, x] C) (C.length + r_cost) := by
    by_cases hC5 : C.length ≤ 5
    · have hr1 : 1 ≤ r_cost := by dsimp only [r_cost]; split_ifs <;> omega
      refine pathCover_mono ?_ (by omega : C.length + 1 ≤ C.length + r_cost)
      by_cases hC0 : C = []
      · subst hC0; exact ⟨[[u, x]], by simp, fun p hp => by rw [List.mem_singleton.mp hp]; exact ⟨by simp, hpnd⟩, by simp [bag, cyclesBag]⟩
      · by_cases h5 : C.length = 5
        · rw [h5]; exact five_edge hpatch hcom h5
        · have hpos : 1 ≤ C.length := by cases C with | nil => exact (hC0 rfl).elim | cons _ _ => simp
          exact short (x := x) hpatch (by simp) hcom hpos (by simp) (by simp; omega)
    · -- `5 < C.length`: split `C = C.take 5 ++ C.drop 5`!
      let C1 := C.take 5
      let C2 := C.drop 5
      have hsplit : C1 ++ C2 = C := List.take_append_drop 5 C
      have hC1len : C1.length = 5 := List.length_take_of_le (by omega)
      have hC2len : C2.length = C.length - 5 := List.length_drop
      have hbag_split : bag [u, x] C = bag [u, x] C1 + cyclesBag C2 := by
        rw [← hsplit]; simp only [bag, cyclesBag, List.flatMap_append, ← Multiset.coe_add]; ac_rfl
      have hnd_all := hpatch.2.2.2
      rw [hbag_split] at hnd_all
      have hcp_all : CyclePatch (C1 ++ C2) := hsplit.symm ▸ hpatch.2.2.1
      have hnd_C : (cyclesBag C1 + cyclesBag C2).Nodup := by
        simpa [cyclesBag, List.flatMap_append, ← Multiset.coe_add] using hcp_all.2
      have hpatch1 : Patch [u, x] C1 :=
        ⟨by simp, hpnd, ⟨fun c hc => hcp_all.1 c (List.mem_append_left _ hc), (Multiset.nodup_add.mp hnd_C).1⟩,
          (Multiset.nodup_add.mp hnd_all).1⟩
      have hcp2 : CyclePatch C2 :=
        ⟨fun c hc => hcp_all.1 c (List.mem_append_right _ hc), (Multiset.nodup_add.mp hnd_C).2.1⟩
      have hcom1 : Common x C1 := fun c hc => hcom c (hsplit ▸ List.mem_append_left _ hc)
      have hcom2 : Common x C2 := fun c hc => hcom c (hsplit ▸ List.mem_append_right _ hc)
      have hcov1 : PathCover (bag [u, x] C1) 6 := five_edge hpatch1 hcom1 hC1len
      have hcov2 : PathCover (cyclesBag C2) (C2.length + (C2.length + 6) / 7) := batch7 hcp2 hcom2
      rw [hbag_split]
      refine pathCover_mono (pathCover_add hcov1 hcov2) ?_
      have hle_half : C.length ≤ Z.card / 2 := by omega
      have hgt5 : ¬ Z.card / 2 ≤ 5 := by omega
      dsimp only [r_cost]; rw [if_neg hgt5]
      have hdiv : (C2.length + 6) / 7 ≤ ((Z.card / 2 - 5) + 6) / 7 := Nat.div_le_div_right (by omega)
      omega
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_pathCover hm hpnd hcov hdisj hG_iff
  exact ⟨P, hP, by omega⟩

/-- **Degree-4 `c = 2` Toggle Restoration (`UNCONDITIONAL_9_14_AND_5_8.md` L601-603):**
    Toggling edge `s(d, h)` between the two private even supports `d ∈ A_x \ A_z`, `h ∈ A_z \ A_x`
    instead of attaching leaves restores at cost `≤ 1` via `restore_deg4_c23_core` + undo toggle! -/
theorem restore_deg4_c23_toggle {G : SimpleGraph V} {x z d g h : V}
    (hxE : x ∈ evenActive G) (hzE : z ∈ evenActive G)
    (hxz : x ≠ z) (hno_xz : ¬ G.Adj x z)
    (hx4 : (evenNbr G x).card = 4) (hz4 : (evenNbr G z).card = 4)
    (hc2 : (evenNbr G x ∩ evenNbr G z).card = 2)
    (hd_Ax : d ∈ evenNbr G x) (hd_notAz : d ∉ evenNbr G z)
    (hg_Az : g ∈ evenNbr G z) (hg_notAx : g ∉ evenNbr G x)
    (hh_Az : h ∈ evenNbr G z) (hh_notAx : h ∉ evenNbr G x) (hgh : g ≠ h)
    (hdh_ne : d ≠ h)
    (hmax4_inter : ∀ a ∈ evenNbr G x ∩ evenNbr G z, (evenNbr G a).card ≤ 4) :
    let Z := (evenNbr G x).erase d
    let Gtog := if G.Adj d h then deleteEdges G {s(d, h)} else addEdges G {s(d, h)}
    Lift (deleteEdges (deleteStar Gtog x Z) {s(z, g)}) G 1 := by
  intro Z Gtog P0 hP0
  have hdE : d ∈ evenActive G := (mem_evenNbr_iff_bs.mp hd_Ax).2
  have hgE : g ∈ evenActive G := (mem_evenNbr_iff_bs.mp hg_Az).2
  have hhE : h ∈ evenActive G := (mem_evenNbr_iff_bs.mp hh_Az).2
  have hZ3 : Z.card = 3 := by rw [card_erase_of_mem hd_Ax, hx4]
  have hxZ : x ∉ Z := fun hm => (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hm)).1.ne rfl
  have hzZ : z ∉ Z := fun hm => hno_xz (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hm)).1
  have hgZ : g ∉ Z := fun hm => hg_notAx (mem_of_mem_erase hm)
  have hhZ : h ∉ Z := fun hm => hh_notAx (mem_of_mem_erase hm)
  have hdZ : d ∉ Z := notMem_erase d _
  have hdx : d ≠ x := (mem_evenNbr_iff_bs.mp hd_Ax).1.ne.symm
  have hgx : g ≠ x := fun hEq => by subst hEq; exact hno_xz (mem_evenNbr_iff_bs.mp hg_Az).1.symm
  have hhx : h ≠ x := fun hEq => by subst hEq; exact hno_xz (mem_evenNbr_iff_bs.mp hh_Az).1.symm
  have hdz : d ≠ z := fun hEq => by subst hEq; exact hno_xz (mem_evenNbr_iff_bs.mp hd_Ax).1
  have hgz : g ≠ z := (mem_evenNbr_iff_bs.mp hg_Az).1.ne.symm
  have hhz : h ≠ z := (mem_evenNbr_iff_bs.mp hh_Az).1.ne.symm
  have hdg : d ≠ g := fun hEq => hd_notAz (hEq ▸ hg_Az)
  have hno_xg : ¬ G.Adj x g := fun hEq => hg_notAx (mem_evenNbr_iff_bs.mpr ⟨hEq, hgE⟩)
  have hGtog_adj : ∀ a b : V, s(a, b) ≠ s(d, h) → (Gtog.Adj a b ↔ G.Adj a b) := fun a b hne => by
    dsimp only [Gtog]; split_ifs with hadj
    · simp only [deleteEdges, Set.mem_singleton_iff, hne, not_false_eq_true, and_true]
    · simp only [addEdges, Set.mem_singleton_iff, hne, and_false, or_false]
  have hZsub : Z ⊆ nbr Gtog x := fun u hu => by
    rw [mem_nbr, hGtog_adj x u (fun hEq => by
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hdx h1.symm; exact hhx h1.symm)]
    exact (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hu)).1
  have hzg_tog : Gtog.Adj z g := (hGtog_adj z g (fun hEq => by
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hdz h1.symm; exact hhz h1.symm)).mpr
    (mem_evenNbr_iff_bs.mp hg_Az).1
  have hno_xg_tog : ¬ Gtog.Adj x g := fun h1 => hno_xg ((hGtog_adj x g (fun hEq => by
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hdx h1.symm; exact hhx h1.symm)).mp h1)
  -- Degree of every vertex in `Gtog`!
  have hdeg_tog : ∀ v : V, (nbr Gtog v).card =
      if v = d ∨ v = h then (if G.Adj d h then (nbr G v).card - 1 else (nbr G v).card + 1)
      else (nbr G v).card := by
    intro v; dsimp only [Gtog]
    by_cases hadj : G.Adj d h <;> by_cases hv : v = d ∨ v = h
    · rw [if_pos hadj, if_pos hv, if_pos hadj, card_nbr_deleteEdge hadj v, if_pos hv]
    · rw [if_pos hadj, if_neg hv, card_nbr_deleteEdge hadj v, if_neg hv, Nat.sub_zero]
    · rw [if_neg hadj, if_pos hv, if_neg hadj]
      have hEq : nbr (addEdges G {s(d, h)}) v = insert (if v = d then h else d) (nbr G v) := by
        ext w; simp only [mem_nbr, addEdges, Set.mem_singleton_iff, mem_insert]
        rcases hv with hvd | hvh
        · subst hvd; simp only [ite_true]
          constructor
          · rintro (hG | ⟨_, hEq⟩); exact Or.inr hG
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact Or.inl rfl; exact (hdh_ne h1).elim
          · rintro (rfl | hG); exact Or.inr ⟨hdh_ne, rfl⟩; exact Or.inl hG
        · subst hvh; simp only [hdh_ne.symm, ite_false]
          constructor
          · rintro (hG | ⟨_, hEq⟩); exact Or.inr hG
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, rfl⟩; exact (hdh_ne h1.symm).elim; exact Or.inl rfl
          · rintro (rfl | hG); exact Or.inr ⟨hdh_ne.symm, Sym2.eq_swap⟩; exact Or.inl hG
      rw [hEq, card_insert_of_notMem (by
        rcases hv with hvd | hvh
        · subst hvd; simpa [mem_nbr] using hadj
        · subst hvh; simpa [hdh_ne.symm, mem_nbr] using fun h' => hadj h'.symm)]
    · rw [if_neg hadj, if_neg hv]
      have hEq : nbr (addEdges G {s(d, h)}) v = nbr G v := by
        ext w; simp only [mem_nbr, addEdges, Set.mem_singleton_iff, or_iff_left_iff_imp]
        rintro ⟨_, hEq⟩; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hv (Or.inl h1)).elim
        · exact (hv (Or.inr h1)).elim
      rw [hEq]
  let F := deleteStar Gtog x Z
  let H := deleteEdges F {s(z, g)}
  have hF_zg : F.Adj z g := ⟨hzg_tog, fun ⟨u, _, hEq⟩ => by
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxz h1.symm; exact hgx h2⟩
  have hdegF : ∀ v : V, (nbr F v).card =
      if v = x then (nbr G x).card - 3
      else if v ∈ Z then (nbr G v).card - 1
      else (nbr Gtog v).card := fun v => by
    change (nbr (deleteStar Gtog x Z) v).card = _
    rw [card_nbr_deleteStar hZsub v, hZ3]
    by_cases hvx : v = x
    · subst hvx; rw [if_pos rfl, if_pos rfl, hdeg_tog v, if_neg (by simp [hdx.symm, hhx.symm])]
    · rw [if_neg hvx, if_neg hvx]
      by_cases hvZ : v ∈ Z
      · rw [if_pos hvZ, if_pos hvZ, hdeg_tog v, if_neg (fun h' => by rcases h' with rfl | rfl; exact hdZ hvZ; exact hhZ hvZ)]
      · rw [if_neg hvZ, if_neg hvZ]
  have hdegH : ∀ v : V, (nbr H v).card =
      if v = x then (nbr G x).card - 3
      else if v = z then (nbr G z).card - 1
      else if v = g then (nbr G g).card - 1
      else if v ∈ Z then (nbr G v).card - 1
      else (nbr Gtog v).card := fun v => by
    change (nbr (deleteEdges F {s(z, g)}) v).card = _
    rw [card_nbr_deleteEdge hF_zg v, hdegF v]
    by_cases hvx : v = x
    · subst hvx; simp [hxz, hgx.symm]
    · by_cases hvz : v = z
      · subst hvz; simp [hvx, hzZ, hdeg_tog v, hdz.symm, hhz.symm]
      · by_cases hvg : v = g
        · subst hvg; simp [hvx, hvz, hgZ, hdeg_tog v, hdg.symm, hgh]
        · simp [hvx, hvz, hvg]
  -- Find the unique vertex `u0 ∈ Z \ evenNbr G z` (so `Z.erase u0 = evenNbr G x ∩ evenNbr G z`)!
  have hsd_x : (evenNbr G x \ evenNbr G z).card = 2 := by rw [Finset.card_sdiff, Finset.inter_comm, hc2, hx4]
  have hsd_z : (evenNbr G z \ evenNbr G x).card = 2 := by rw [Finset.card_sdiff, hc2, hz4]
  have hsd_z_eq : evenNbr G z \ evenNbr G x = {g, h} :=
    (Finset.eq_of_subset_of_card_le
      (by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
          · exact mem_sdiff.mpr ⟨hg_Az, hg_notAx⟩
          · exact mem_sdiff.mpr ⟨hh_Az, hh_notAx⟩)
      (by rw [card_pair hgh, hsd_z])).symm
  have hpos_u0 : 0 < ((evenNbr G x \ evenNbr G z).erase d).card := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hd_Ax, hd_notAz⟩), hsd_x]; omega
  obtain ⟨u0, hu0'⟩ := Finset.card_pos.mp hpos_u0
  have hu0_ne_d : u0 ≠ d := (mem_erase.mp hu0').1
  have hu0_sd : u0 ∈ evenNbr G x \ evenNbr G z := mem_of_mem_erase hu0'
  have hu0Z : u0 ∈ Z := mem_erase.mpr ⟨hu0_ne_d, (mem_sdiff.mp hu0_sd).1⟩
  have hsd_x_eq : evenNbr G x \ evenNbr G z = {d, u0} :=
    (Finset.eq_of_subset_of_card_le
      (by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
          · exact mem_sdiff.mpr ⟨hd_Ax, hd_notAz⟩
          · exact hu0_sd)
      (by rw [card_pair hu0_ne_d.symm, hsd_x])).symm
  -- Verify `hodd` for `restore_deg4_c23_core`!
  have hodd_core :
      (nbr H x).card % 2 = 1 ∧ (nbr H z).card % 2 = 1 ∧ (nbr H g).card % 2 = 1 ∧
      (∀ u ∈ nbr H z, (nbr H u).card % 2 = 1) ∧
      (∀ u ∈ nbr H x, (nbr H u).card % 2 = 1) ∧
      (∀ u ∈ Z, (nbr H u).card % 2 = 1) := by
    have hGx_ge4 : 4 ≤ (nbr G x).card := hx4 ▸ card_le_card (filter_subset _ _)
    have hGz_ge4 : 4 ≤ (nbr G z).card := hz4 ▸ card_le_card (filter_subset _ _)
    have hZ_odd : ∀ u ∈ Z, (nbr H u).card % 2 = 1 := fun u hu => by
      have hux : u ≠ x := fun h' => hxZ (h' ▸ hu)
      have huz : u ≠ z := fun h' => hzZ (h' ▸ hu)
      have hug : u ≠ g := fun h' => hgZ (h' ▸ hu)
      rw [hdegH u, if_neg hux, if_neg huz, if_neg hug, if_pos hu]
      have := mem_evenActive_iff_bs.mp (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hu)).2; omega
    have hdh_odd : ∀ u, (u = d ∨ u = h) → (nbr H u).card % 2 = 1 := fun u hu => by
      rcases hu with hud | huh
      · subst hud; rw [hdegH u, if_neg hdx, if_neg hdz, if_neg hdg, if_neg hdZ, hdeg_tog u, if_pos (Or.inl rfl)]
        have := mem_evenActive_iff_bs.mp hdE; split_ifs <;> omega
      · subst huh; rw [hdegH u, if_neg hhx, if_neg hhz, if_neg hgh.symm, if_neg hhZ, hdeg_tog u, if_pos (Or.inr rfl)]
        have := mem_evenActive_iff_bs.mp hhE; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_, hZ_odd⟩
    · rw [hdegH x, if_pos rfl]; have := mem_evenActive_iff_bs.mp hxE; omega
    · rw [hdegH z, if_neg hxz.symm, if_pos rfl]; have := mem_evenActive_iff_bs.mp hzE; omega
    · rw [hdegH g, if_neg hgx, if_neg hgz, if_pos rfl]; have := mem_evenActive_iff_bs.mp hgE; omega
    · intro u hu
      have hGu : G.Adj z u := (hGtog_adj z u (fun hEq => by
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hdz h1.symm; exact hhz h1.symm)).mp ((mem_nbr H).mp hu).1.1
      by_cases huE : u ∈ evenActive G
      · have huAz : u ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨hGu, huE⟩
        by_cases huAx : u ∈ evenNbr G x
        · exact hZ_odd u (mem_erase.mpr ⟨fun h' => hd_notAz (h' ▸ huAz), huAx⟩)
        · have : u ∈ ({g, h} : Finset V) := hsd_z_eq ▸ mem_sdiff.mpr ⟨huAz, huAx⟩
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact (((mem_nbr H).mp hu).2 rfl).elim
          · exact hdh_odd u (Or.inr rfl)
      · have hpos : 0 < (nbr G u).card := card_pos.mpr ⟨z, (mem_nbr G).mpr hGu.symm⟩
        have hodd_u : (nbr G u).card % 2 = 1 := by
          by_contra h0; exact huE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
        have hne : u ≠ x ∧ u ≠ z ∧ u ≠ g ∧ u ∉ Z ∧ u ≠ d ∧ u ≠ h :=
          ⟨fun h' => huE (h' ▸ hxE), fun h' => huE (h' ▸ hzE), fun h' => huE (h' ▸ hgE),
           fun h' => huE (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h')).2,
           fun h' => huE (h' ▸ hdE), fun h' => huE (h' ▸ hhE)⟩
        rw [hdegH u, if_neg hne.1, if_neg hne.2.1, if_neg hne.2.2.1, if_neg hne.2.2.2.1,
          hdeg_tog u, if_neg (by simp [hne.2.2.2.2.1, hne.2.2.2.2.2])]; exact hodd_u
    · intro u hu
      have hGu : G.Adj x u := (hGtog_adj x u (fun hEq => by
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hdx h1.symm; exact hhx h1.symm)).mp ((mem_nbr H).mp hu).1.1
      by_cases huE : u ∈ evenActive G
      · have huAx : u ∈ evenNbr G x := mem_evenNbr_iff_bs.mpr ⟨hGu, huE⟩
        by_cases hud : u = d
        · exact hdh_odd u (Or.inl hud)
        · exact (((mem_nbr H).mp hu).1.2 ⟨u, mem_erase.mpr ⟨hud, huAx⟩, rfl⟩).elim
      · have hpos : 0 < (nbr G u).card := card_pos.mpr ⟨x, (mem_nbr G).mpr hGu.symm⟩
        have hodd_u : (nbr G u).card % 2 = 1 := by
          by_contra h0; exact huE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
        have hne : u ≠ x ∧ u ≠ z ∧ u ≠ g ∧ u ∉ Z ∧ u ≠ d ∧ u ≠ h :=
          ⟨fun h' => huE (h' ▸ hxE), fun h' => huE (h' ▸ hzE), fun h' => huE (h' ▸ hgE),
           fun h' => huE (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h')).2,
           fun h' => huE (h' ▸ hdE), fun h' => huE (h' ▸ hhE)⟩
        rw [hdegH u, if_neg hne.1, if_neg hne.2.1, if_neg hne.2.2.1, if_neg hne.2.2.2.1,
          hdeg_tog u, if_neg (by simp [hne.2.2.2.2.1, hne.2.2.2.2.2])]; exact hodd_u
  -- Every `a ∈ Z \ {u0}` is in `evenNbr G x ∩ evenNbr G z`, so `a` sees `x` and `z`, hence `≤ 2` other even nbrs!
  have hlast : ∀ a ∈ Z, (∀ u, some u0 = some u → a ≠ u) →
      ((nbr Gtog a).filter fun w => w ≠ x ∧ w ≠ z ∧ ((nbr F w).card % 2 = 0 ∨ w ∈ Z)).card ≤ 2 := by
    intro a ha hau0
    have ha_ne_u0 : a ≠ u0 := hau0 u0 rfl
    have ha_ne_d : a ≠ d := (mem_erase.mp ha).1
    have ha_Ax : a ∈ evenNbr G x := mem_of_mem_erase ha
    have ha_Az : a ∈ evenNbr G z := by
      by_contra hnot
      have hm : a ∈ ({d, u0} : Finset V) := hsd_x_eq ▸ mem_sdiff.mpr ⟨ha_Ax, hnot⟩
      simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact ha_ne_d rfl; exact ha_ne_u0 rfl
    have haE : a ∈ evenActive G := (mem_evenNbr_iff_bs.mp ha_Ax).2
    have hxa : x ∈ evenNbr G a := mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp ha_Ax).1.symm, hxE⟩
    have hza : z ∈ evenNbr G a := mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp ha_Az).1.symm, hzE⟩
    have ha_ne_h : a ≠ h := fun h' => hhZ (h' ▸ ha)
    have hsub : ((nbr Gtog a).filter fun w => w ≠ x ∧ w ≠ z ∧ ((nbr F w).card % 2 = 0 ∨ w ∈ Z)) ⊆
        ((evenNbr G a).erase x).erase z := by
      intro w hw
      obtain ⟨hnbr_w, hwx, hwz, hcond⟩ := mem_filter.mp hw
      have hGaw : G.Adj a w := (hGtog_adj a w (fun hEq => by
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact ha_ne_d h1; exact ha_ne_h h1)).mp ((mem_nbr Gtog).mp hnbr_w)
      refine mem_erase.mpr ⟨hwz, mem_erase.mpr ⟨hwx, mem_evenNbr_iff_bs.mpr ⟨hGaw, ?_⟩⟩⟩
      rcases hcond with h0 | hwZ
      · by_contra hnotE
        have hpos : 0 < (nbr G w).card := card_pos.mpr ⟨a, (mem_nbr G).mpr hGaw.symm⟩
        have hodd_w : (nbr G w).card % 2 = 1 := by by_contra h; exact hnotE (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩)
        have hw_notZ : w ∉ Z := fun h' => hnotE (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h')).2
        have hwd : w ≠ d := fun h' => hnotE (h' ▸ hdE)
        have hwh : w ≠ h := fun h' => hnotE (h' ▸ hhE)
        rw [hdegF w, if_neg hwx, if_neg hw_notZ, hdeg_tog w, if_neg (by simp [hwd, hwh])] at h0; omega
      · exact (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hwZ)).2
    have ha4 : (evenNbr G a).card ≤ 4 := hmax4_inter a (mem_inter.mpr ⟨ha_Ax, ha_Az⟩)
    calc ((nbr Gtog a).filter fun w => w ≠ x ∧ w ≠ z ∧ ((nbr F w).card % 2 = 0 ∨ w ∈ Z)).card
        ≤ (((evenNbr G a).erase x).erase z).card := card_le_card hsub
      _ = (evenNbr G a).card - 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hxz.symm, hza⟩), card_erase_of_mem hxa]; omega
      _ ≤ 2 := by omega
  obtain ⟨P1, hP1, hP1len⟩ := restore_deg4_c23_core (G := Gtog) hZ3 hxZ hZsub hzg_tog hxz.symm hgx hzZ hgZ
    hno_xg_tog hodd_core (some u0) (fun u hu => Option.some.inj hu ▸ hu0Z) hlast P0 hP0
  -- Undo the toggle on `s(d, h)` at cost `+1`!
  dsimp only [Gtog] at hP1
  split_ifs at hP1 with hadj
  · obtain ⟨P, hP, hPlen⟩ := add_single_edge_decomp hP1 hdh_ne (fun h' => h'.2 rfl)
    rw [addEdges_deleteEdge_eq hadj] at hP
    exact ⟨P, hP, by omega⟩
  · obtain ⟨P, hP, hPlen⟩ := split_edge_from_decomp hP1 (Or.inr ⟨hdh_ne, rfl⟩)
    have hEqG : deleteEdges (addEdges G {s(d, h)}) {s(d, h)} = G := by
      ext a b; simp only [deleteEdges, addEdges, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hG | ⟨_, hEq⟩, hne⟩; exact hG; exact (hne hEq).elim
      · intro hG; refine ⟨Or.inl hG, fun hEq => ?_⟩
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj hG; exact hadj hG.symm
    rw [hEqG] at hP
    exact ⟨P, hP, by omega⟩

end GraphRestorations

/-! ## Section 3: SET Attachments (`extend_paths_at_odd_vertices`, `A1`, `A2(2,2)`, Lemma 3 `set_attach_le4`) -/

section SETAttachments

variable {V : Type*} [Fintype V]

/-- Helper: extend a single path ending at `v` by a fresh isolated vertex `u` (`nbr H u = ∅`),
    preserving decomposition length! -/
private lemma extend_one_odd_vertex {H : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition H P) {v u : V} (hv_odd : (nbr H v).card % 2 = 1) (hu_iso : nbr H u = ∅) :
    ∃ P' : List (List V), PathDecomposition (addEdges H {s(v, u)}) P' ∧ P'.length = P.length := by
  have hvu : v ≠ u := fun h => by subst h; rw [hu_iso] at hv_odd; simp at hv_odd
  have hno_vu : ¬ H.Adj v u := fun h => by
    have : v ∈ nbr H u := (mem_nbr H).mpr h.symm; rw [hu_iso] at this; simp at this
  have hv_pos : 0 < ends P v := deg_odd_imp_ends_pos hP hv_odd
  have hne_all : ∀ p ∈ P, p ≠ [] := fun p hp => List.ne_nil_of_length_pos (by have := (hP.1 p hp).1; omega)
  obtain ⟨i0, hpend_i0⟩ := exists_path_end_of_ends_pos hne_all hv_pos
  let p := P[i0]
  have hpP : p ∈ P := List.getElem_mem i0.isLt
  obtain ⟨P1, P2, hPeq⟩ := List.append_of_mem hpP
  have hsp := hP.1 p hpP
  have hu_notp : u ∉ p := fun hup => by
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
    obtain ⟨w, huw⟩ := hstep_mem p hsp.1 u hup
    have : w ∈ nbr H u := (mem_nbr H).mpr (hsp.2.2 s(u, w) huw)
    rw [hu_iso] at this; simp at this
  have hne : p ≠ [] := hne_all p hpP
  have hpend_or : p.head hne = v ∨ p.getLast hne = v := hpend_i0
  have hplen : 2 ≤ p.length := hsp.1
  obtain ⟨p', hp'len, hp'nd, hp'bag⟩ : ∃ p' : List V, 2 ≤ p'.length ∧ p'.Nodup ∧
      (↑(steps p') : Multiset (Sym2 V)) = s(v, u) ::ₘ ↑(steps p) := by
    rcases hpend_or with hhd | hlt
    · refine ⟨u :: p, by simp only [List.length_cons]; omega, List.nodup_cons.mpr ⟨hu_notp, hsp.2.1⟩, ?_⟩
      cases hp : p with
      | nil => exact (hne hp).elim
      | cons a t =>
        have ha : a = v := by simpa [hp] using hhd
        subst ha; simp [steps_cons_cons, Sym2.eq_swap]
    · refine ⟨p ++ [u], by simp only [List.length_append, List.length_singleton]; omega,
        List.nodup_append.mpr ⟨hsp.2.1, List.nodup_singleton u, fun a ha b hb hEq => by
          rw [List.mem_singleton.mp hb] at hEq; exact hu_notp (hEq ▸ ha)⟩, ?_⟩
      have hst : ∀ (l : List V) (hl : l ≠ []), steps (l ++ [u]) = steps l ++ [s(l.getLast hl, u)] := by
        intro l; induction l with
        | nil => intro h; exact (h rfl).elim
        | cons a t ih =>
          intro _; cases t with
          | nil => simp [steps_cons_cons, steps_singleton]
          | cons b r =>
            have := ih (List.cons_ne_nil b r)
            simp only [List.cons_append, steps_cons_cons, List.getLast_cons (List.cons_ne_nil b r)] at this ⊢
            rw [this]
      rw [hst p hne, hlt]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add, add_zero]
      ac_rfl
  let P' := P1 ++ p' :: P2
  have hbag_all : (↑(P'.flatMap steps) : Multiset (Sym2 V)) = s(v, u) ::ₘ ↑(P.flatMap steps) := by
    rw [hPeq]; simp only [P', List.flatMap_append, List.flatMap_cons, ← Multiset.coe_add, hp'bag,
      ← Multiset.singleton_add]
    ac_rfl
  have hnd_P' : (P'.flatMap steps).Nodup := by
    rw [← Multiset.coe_nodup, hbag_all, Multiset.nodup_cons]
    exact ⟨fun hm => hno_vu ((hP.2.2 s(v, u)).mp (Multiset.mem_coe.mp hm)), Multiset.coe_nodup.mpr hP.2.1⟩
  have hmem_P' : ∀ e : Sym2 V, e ∈ P'.flatMap steps ↔ e ∈ (addEdges H {s(v, u)}).edgeSet := by
    intro e
    rw [← Multiset.mem_coe, hbag_all, Multiset.mem_cons, Multiset.mem_coe, hP.2.2 e]
    rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [mem_edgeSet, addEdges, Set.mem_singleton_iff]
    constructor
    · rintro (hEq | hH)
      · right; refine ⟨?_, hEq⟩; rintro rfl; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hvu (h1.symm.trans h2); exact hvu (h2.symm.trans h1)
      · exact Or.inl hH
    · rintro (hH | ⟨_, hEq⟩); exact Or.inr hH; exact Or.inl hEq
  refine ⟨P', ⟨fun q hq => ?_, hnd_P', hmem_P'⟩, by simp [P', hPeq]⟩
  have hqe : ∀ e ∈ steps q, e ∈ (addEdges H {s(v, u)}).edgeSet := fun e he =>
    (hmem_P' e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)
  rcases List.mem_append.mp hq with h1 | h2
  · have hsq := hP.1 q (hPeq ▸ List.mem_append_left _ h1); exact ⟨hsq.1, hsq.2.1, hqe⟩
  · rcases List.mem_cons.mp h2 with rfl | h2'
    · exact ⟨hp'len, hp'nd, hqe⟩
    · have hsq := hP.1 q (hPeq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h2')); exact ⟨hsq.1, hsq.2.1, hqe⟩

/-- **Simultaneous Singleton Extension at Odd Vertices (`UNCONDITIONAL_9_14_AND_5_8.md` L615 & Lemma 3):**
    Given `PathDecomposition H P`, a set `S` of odd vertices of `H`, and an injective map
    `f : V → V` sending `S` to isolated vertices of `H`, adding all edges `{s(v, f v) | v ∈ S}`
    preserves decomposition length `P'.length = P.length`! -/
lemma extend_paths_at_odd_vertices {H : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition H P) (S : Finset V) (f : V → V)
    (hS_odd : ∀ v ∈ S, (nbr H v).card % 2 = 1)
    (hf_iso : ∀ v ∈ S, nbr H (f v) = ∅)
    (hf_inj : Set.InjOn f S) :
    ∃ P' : List (List V),
      PathDecomposition (addEdges H ((S.image fun v => s(v, f v)) : Set (Sym2 V))) P' ∧
      P'.length = P.length := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨P, ?_, rfl⟩
    have hEq : addEdges H ((Finset.image (fun v => s(v, f v)) ∅ : Finset (Sym2 V)) : Set (Sym2 V)) = H := by
      ext a b; simp [addEdges]
    rwa [hEq]
  | insert v0 S' hv0 ih =>
    have hS'_sub : S' ⊆ insert v0 S' := subset_insert v0 S'
    obtain ⟨P1, hP1, hP1len⟩ := ih
      (fun v hv => hS_odd v (hS'_sub hv))
      (fun v hv => hf_iso v (hS'_sub hv))
      (hf_inj.mono (by exact_mod_cast hS'_sub))
    let H1 := addEdges H ((S'.image fun v => s(v, f v)) : Set (Sym2 V))
    have hv0_ne_fv : ∀ v ∈ S', v0 ≠ f v := fun v hv hEq => by
      have h0 := hS_odd v0 (mem_insert_self v0 S')
      rw [hEq, hf_iso v (hS'_sub hv)] at h0; simp at h0
    have hfv0_ne_v : ∀ v ∈ S', f v0 ≠ v := fun v hv hEq => by
      have h0 := hS_odd v (hS'_sub hv)
      rw [← hEq, hf_iso v0 (mem_insert_self v0 S')] at h0; simp at h0
    have hfv0_ne_fv : ∀ v ∈ S', f v0 ≠ f v := fun v hv hEq =>
      hv0 (hf_inj (mem_insert_self v0 S') (hS'_sub hv) hEq ▸ hv)
    have hnbr_v0 : nbr H1 v0 = nbr H v0 := by
      ext w; simp only [H1, addEdges, mem_nbr, SetLike.mem_coe, mem_image, or_iff_left_iff_imp]
      rintro ⟨_, v, hvS', hEq⟩; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hv0 (h1 ▸ hvS')).elim
      · exact (hv0_ne_fv v hvS' h2.symm).elim
    have hnbr_fv0 : nbr H1 (f v0) = ∅ := by
      ext w; simp only [H1, addEdges, mem_nbr, SetLike.mem_coe, mem_image, notMem_empty, iff_false, not_or]
      refine ⟨fun hH => by have : w ∈ nbr H (f v0) := (mem_nbr H).mpr hH; rw [hf_iso v0 (mem_insert_self v0 S')] at this; simp at this, ?_⟩
      rintro ⟨_, v, hvS', hEq⟩; rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hfv0_ne_v v hvS' h1.symm
      · exact hfv0_ne_fv v hvS' h2.symm
    have hv0_odd1 : (nbr H1 v0).card % 2 = 1 := by rw [hnbr_v0]; exact hS_odd v0 (mem_insert_self v0 S')
    obtain ⟨P2, hP2, hP2len⟩ := extend_one_odd_vertex hP1 hv0_odd1 hnbr_fv0
    have hEq_G : addEdges H1 {s(v0, f v0)} = addEdges H (((insert v0 S').image fun v => s(v, f v)) : Set (Sym2 V)) := by
      ext a b; simp only [H1, addEdges, Set.mem_singleton_iff, SetLike.mem_coe, Finset.image_insert, mem_insert]
      tauto
    rw [hEq_G] at hP2
    exact ⟨P2, hP2, hP2len.trans hP1len⟩

/-- **Lemma A1 (`UNCONDITIONAL_9_14_AND_5_8.md` L407-411, for `1 ≤ |S| ≤ 4`):**
    A SET graph `C` on `2m + 1` vertices plus a fresh outside vertex `x` joined to `S ⊆ O(C)`
    with `1 ≤ |S| ≤ 4` decomposes into at most `m + 1` paths (`2 * P.length ≤ NonIsolatedCount C + 1`)! -/
theorem set_attach_A1 {C : SimpleGraph V} (hS : IsSET C)
    {x : V} (hx_iso : nbr C x = ∅)
    {S : Finset V} (hS_pos : 1 ≤ S.card) (hS_le4 : S.card ≤ 4)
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
  -- Name the other two triangle vertices `a, c`!
  have hT_eq : evenActive C = {a0, b0, c0} := hE3
  obtain ⟨a, c, hab, hac, hbc, hTabc, hCab, hCac, hCbc⟩ :
      ∃ a c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ evenActive C = {a, b, c} ∧ C.Adj a b ∧ C.Adj a c ∧ C.Adj b c := by
    have hb_in : b ∈ ({a0, b0, c0} : Finset V) := hT_eq ▸ hbE
    simp only [mem_insert, mem_singleton] at hb_in
    rcases hb_in with rfl | rfl | rfl
    · exact ⟨b0, c0, hab0.symm, hbc0, hac0, by rw [hT_eq]; ext u; simp; tauto, ha0b0.symm, hb0c0, ha0c0⟩
    · exact ⟨a0, c0, hab0, hac0, hbc0, hT_eq, ha0b0, ha0c0, hb0c0⟩
    · exact ⟨a0, b0, hac0, hab0, hbc0.symm, by rw [hT_eq]; ext u; simp; tauto, ha0c0, ha0b0, hb0c0.symm⟩
  have hx_not_act : x ∉ active C := fun h => by have := (mem_filter.mp h).2; rw [hx_iso] at this; simp at this
  have hwa : w ≠ a := fun h => by rw [h] at hw_odd; have := (mem_evenActive_iff_bs.mp (hTabc.symm ▸ mem_insert_self a _)).2; omega
  have hwb : w ≠ b := hbw.ne.symm
  have hwc : w ≠ c := fun h => by rw [h] at hw_odd; have := (mem_evenActive_iff_bs.mp (hTabc.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))).2; omega
  have hxa : x ≠ a := fun h => hx_not_act (mem_filter.mpr ⟨mem_univ x, h ▸ (mem_evenActive_iff_bs.mp (hTabc.symm ▸ mem_insert_self a _)).1⟩)
  have hxb : x ≠ b := fun h => hx_not_act (mem_filter.mpr ⟨mem_univ x, h ▸ (mem_evenActive_iff_bs.mp hbE).1⟩)
  have hxc : x ≠ c := fun h => hx_not_act (mem_filter.mpr ⟨mem_univ x, h ▸ (mem_evenActive_iff_bs.mp (hTabc.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))).1⟩)
  have hxw : x ≠ w := fun h => hx_not_act (h ▸ hw_act)
  have hxS : x ∉ S := fun h => by have := hS_odd x h; rw [hx_iso] at this; simp at this
  -- Delete `{s(a, b), s(b, w), s(b, c)}` from `C` to get `F0`!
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
  have haE : a ∈ evenActive C := hTabc.symm ▸ mem_insert_self a _
  have hcE : c ∈ evenActive C := hTabc.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))
  -- Every positive even vertex of `F0` equals `w`!
  have hF0_only_w : ∀ v ∈ evenActive F0, v = w := by
    intro v hv
    obtain ⟨hpos, hev⟩ := mem_evenActive_iff_bs.mp hv
    by_contra hvw
    have hv_deg := hdegF0 v
    by_cases hva : v = a
    · subst hva; simp only [true_or, ite_true, hwa.symm, hab, hac, or_self, ite_false, Nat.sub_zero] at hv_deg
      have := mem_evenActive_iff_bs.mp haE; omega
    · by_cases hvb : v = b
      · subst hvb; simp only [true_or, or_true, ite_true] at hv_deg
        have := mem_evenActive_iff_bs.mp hbE; omega
      · by_cases hvc : v = c
        · subst hvc; simp only [hva, hvb, hvw, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at hv_deg
          have := mem_evenActive_iff_bs.mp hcE; omega
        · simp only [hva, hvb, hvw, hvc, or_self, ite_false, Nat.sub_zero] at hv_deg
          have hv_notE : v ∉ evenActive C := by rw [hTabc]; simp [hva, hvb, hvc]
          exact hv_notE (mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩)
  have hF0_ind : ∀ v ∈ evenActive F0, evenNbr F0 v = ∅ := fun v hv => by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    obtain ⟨hadj, huE⟩ := mem_evenNbr_iff_bs.mp hu
    exact hadj.ne ((hF0_only_w v hv).trans (hF0_only_w u huE).symm)
  obtain ⟨P0, hP0, hP0len⟩ := independent_even F0 hF0_ind
  have hF0_le : F0 ≤ C := fun _ _ h => h.1.1.1
  have hP0_nle : NonIsolatedCount F0 ≤ NonIsolatedCount C := card_le_card fun v hv => by
    obtain ⟨_, hpos⟩ := mem_filter.mp hv
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact mem_filter.mpr ⟨mem_univ v, Finset.card_pos.mpr ⟨u, (mem_nbr C).mpr (hF0_le ((mem_nbr F0).mp hu))⟩⟩
  have hC_odd_n : NonIsolatedCount C % 2 = 1 := (isSET_nonIsolatedCount_odd hS).2
  have hP0_le_m : 2 * P0.length ≤ NonIsolatedCount C - 1 := by omega
  -- Restore `s(b, c)` towards `b` via `add_edge_towards`!
  have hc_odd0 : (nbr F0 c).card % 2 = 1 := by
    have := hdegF0 c
    simp only [hac.symm, hbc.symm, hwc.symm, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at this
    have := mem_evenActive_iff_bs.mp hcE; omega
  have hmiss_b0 : (Miss F0 P0 b).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro u hu
    obtain ⟨hnbr, h0⟩ := mem_filter.mp hu
    have hbu : F0.Adj b u := (mem_nbr F0).mp hnbr
    have hu_new : u ≠ w := fun h => hbu.1.2 (by rw [h]; exact Set.mem_singleton _)
    have hu_odd0 : (nbr F0 u).card % 2 = 1 := by
      have hpos : 0 < (nbr F0 u).card := card_pos.mpr ⟨b, (mem_nbr F0).mpr hbu.symm⟩
      by_contra h; exact hu_new (hF0_only_w u (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩))
    have := deg_odd_imp_ends_pos hP0 hu_odd0; omega
  have hc_pos0 : 0 < ends P0 c := deg_odd_imp_ends_pos hP0 hc_odd0
  obtain ⟨P1, hP1, hP1len, _⟩ := add_edge_towards hP0 hbc (fun h => h.2 rfl) (by omega)
  rw [addEdges_deleteEdge_eq hF_bc] at hP1
  -- Apply `star` at isolated `x` on `S' = S.erase w` (`|S'| ≤ 3`, so `C_cyc.length ≤ 1`)!
  let S' := S.erase w
  have hF_le : F ≤ C := fun _ _ h => h.1.1
  have hx_isoF : nbr F x = ∅ := by
    ext u; simp only [mem_nbr, notMem_empty, iff_false]; intro h
    have : u ∈ nbr C x := (mem_nbr C).mpr (hF_le h); rw [hx_iso] at this; simp at this
  have hfresh : FreshStar F x S' := ⟨fun h => hxS (mem_of_mem_erase h), fun z _ hF => by
    have : z ∈ nbr F x := (mem_nbr F).mpr hF; rw [hx_isoF] at this; simp at this⟩
  have hS'_oddF : ∀ z ∈ S', (nbr F z).card % 2 = 1 := fun z hz => by
    have hzw : z ≠ w := (mem_erase.mp hz).1
    have hz_oddC : (nbr C z).card % 2 = 1 := hS_odd z (mem_of_mem_erase hz)
    have hza : z ≠ a := fun h => by rw [h] at hz_oddC; have := (mem_evenActive_iff_bs.mp haE).2; omega
    have hzb : z ≠ b := fun h => by rw [h] at hz_oddC; have := (mem_evenActive_iff_bs.mp hbE).2; omega
    change (nbr (deleteEdges (deleteEdges C {s(a, b)}) {s(b, w)}) z).card % 2 = 1
    rw [card_nbr_deleteEdge hF1_bw z, card_nbr_deleteEdge hCab z, if_neg (by simp [hza, hzb]), if_neg (by simp [hzb, hzw])]
    omega
  have hends : ∀ z ∈ nbr F x ∪ S', 0 < ends P1 z := fun z hz => by
    rw [hx_isoF, empty_union] at hz; exact deg_odd_imp_ends_pos hP1 (hS'_oddF z hz)
  obtain ⟨R, Ccyc, hm, hcom, hlen, hCle, _⟩ := star hP1 hfresh hends
  have hS'_le3 : S'.card ≤ 3 := by rw [card_erase_of_mem hwS]; omega
  -- Remaining edges form `[a, b, w, x]` (`l = 4`, `Ccyc.length ≤ 1`)!
  have hpnd : ([a, b, w, x] : List V).Nodup := by simp [hab, hwa.symm, hxa.symm, hwb.symm, hxb.symm, hxw.symm]
  have hdisj : ∀ e ∈ steps [a, b, w, x], e ∉ (addStar F x S').edgeSet := by
    intro e he h1; simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl
    · rcases h1 with hF | ⟨_, z, _, hEq⟩
      · exact hF.1.2 rfl
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxa h1.symm; exact hxb h2.symm
    · rcases h1 with hF | ⟨_, z, _, hEq⟩
      · exact hF.2 rfl
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxb h1.symm; exact hxw h2.symm
    · rcases h1 with hF | ⟨_, z, hzS', hEq⟩
      · have : w ∈ nbr F x := (mem_nbr F).mpr hF.symm; rw [hx_isoF] at this; simp at this
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxw h1.symm; exact (mem_erase.mp hzS').1 h1.symm
  have hG_iff : ∀ e : Sym2 V, e ∈ (addStar C x S).edgeSet ↔ e ∈ (addStar F x S').edgeSet ∨ e ∈ steps [a, b, w, x] := by
    intro e; rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    simp only [mem_edgeSet, addStar, addEdges, F, F1, deleteEdges, Set.mem_singleton_iff,
      steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro (hC | ⟨hne, z, hzS, hEq⟩)
      · by_cases h1 : s(u, v) = s(a, b); exact Or.inr (Or.inl h1)
        by_cases h2 : s(u, v) = s(b, w); exact Or.inr (Or.inr (Or.inl h2))
        exact Or.inl (Or.inl ⟨⟨hC, h1⟩, h2⟩)
      · by_cases hzw : z = w
        · subst hzw; exact Or.inr (Or.inr (Or.inr (hEq.trans Sym2.eq_swap)))
        · exact Or.inl (Or.inr ⟨hne, z, mem_erase.mpr ⟨hzw, hzS⟩, hEq⟩)
    · rintro ((⟨⟨hC, _⟩, _⟩ | ⟨hne, z, hzS', hEq⟩) | hEq | hEq | hEq)
      · exact Or.inl hC
      · exact Or.inr ⟨hne, z, mem_of_mem_erase hzS', hEq⟩
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hCab; exact Or.inl hCab.symm
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hbw; exact Or.inl hbw.symm
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by rw [h1, h2]; exact hxw.symm, w, hwS, by rw [h1, h2, Sym2.eq_swap]⟩
        · exact Or.inr ⟨by rw [h1, h2]; exact hxw, w, hwS, by rw [h1, h2]⟩
  have hpatch : Patch [a, b, w, x] Ccyc := patch_of_mixed hm (by simp) hpnd hdisj
  have hcov : PathCover (bag [a, b, w, x] Ccyc) (Ccyc.length + 1) := by
    by_cases hC0 : Ccyc = []
    · subst hC0; exact ⟨[[a, b, w, x]], by simp, fun p hp => by rw [List.mem_singleton.mp hp]; exact ⟨by simp, hpnd⟩, by simp [bag, cyclesBag]⟩
    · have hpos : 1 ≤ Ccyc.length := by cases Ccyc with | nil => exact (hC0 rfl).elim | cons _ _ => simp
      exact short (x := x) hpatch (by simp) hcom hpos (by simp) (by simp; omega)
  obtain ⟨P, hP, hPlen⟩ := combine_mixed_with_pathCover hm hpnd hcov hdisj hG_iff
  exact ⟨P, hP, by omega⟩

/-- **Zero-Cycle Lemma A2 `(2, 2)` (`UNCONDITIONAL_9_14_AND_5_8.md` L419-430 for `|Sx| = |Sy| = 2`):**
    A SET graph `C` on `2m + 1` vertices plus two distinct fresh outside vertices `x, y`
    joined to disjoint 2-subsets `Sx = {u, u'}` and `Sy = {v, v'}` of `O(C)` decomposes into
    at most `m + 1` paths (zero cycles, pure `independent_even` + two `add_edge_towards` + two extensions)! -/
theorem set_attach_A2_22 {C : SimpleGraph V} (hS : IsSET C)
    {x y u u' v v' : V} (hxy : x ≠ y)
    (hx_iso : nbr C x = ∅) (hy_iso : nbr C y = ∅)
    (huu' : u ≠ u') (hvv' : v ≠ v') (huv : u ≠ v) (huv' : u ≠ v') (hu'v : u' ≠ v) (hu'v' : u' ≠ v')
    (hu_odd : (nbr C u).card % 2 = 1) (hu'_odd : (nbr C u').card % 2 = 1)
    (hv_odd : (nbr C v).card % 2 = 1) (hv'_odd : (nbr C v').card % 2 = 1) :
    ∃ P : List (List V),
      PathDecomposition (addStar (addStar C x {u, u'}) y {v, v'}) P ∧
      2 * P.length ≤ NonIsolatedCount C + 1 := by
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0, hE3, ha0b0, ha0c0, hb0c0⟩ := isSET_exists_triangle hS
  have hu_act : u ∈ active C := mem_filter.mpr ⟨mem_univ u, by omega⟩
  have hv_act : v ∈ active C := mem_filter.mpr ⟨mem_univ v, by omega⟩
  have hu_ev2 : 2 ≤ (evenNbr C u).card := isSET_two_evenNbr_of_active hS hu_act
  have hv_ev2 : 2 ≤ (evenNbr C v).card := isSET_two_evenNbr_of_active hS hv_act
  have hT_sub_u : evenNbr C u ⊆ {a0, b0, c0} := fun z hz => hE3 ▸ (mem_evenNbr_iff_bs.mp hz).2
  have hT_sub_v : evenNbr C v ⊆ {a0, b0, c0} := fun z hz => hE3 ▸ (mem_evenNbr_iff_bs.mp hz).2
  have hT_card : ({a0, b0, c0} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab0, hac0]), card_pair hbc0]
  have hinter_ge1 : 1 ≤ (evenNbr C u ∩ evenNbr C v).card := by
    have h1 := Finset.card_union_add_card_inter (evenNbr C u) (evenNbr C v)
    have h2 : (evenNbr C u ∪ evenNbr C v).card ≤ 3 :=
      (card_le_card (Finset.union_subset hT_sub_u hT_sub_v)).trans (le_of_eq hT_card)
    omega
  -- Order triangle `T = {a, b, c}` with `u a, b v ∈ E(C)` and either `(u b, v a ∈ E(C))` or `(u b, v c ∈ E(C), ¬ u c, ¬ v a)`!
  obtain ⟨a, b, c, hab, hac, hbc, hTabc, hCab, hCac, hCbc, hua, hbv, hcase⟩ :
      ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ evenActive C = {a, b, c} ∧
        C.Adj a b ∧ C.Adj a c ∧ C.Adj b c ∧ C.Adj u a ∧ C.Adj b v ∧
        ((C.Adj b u ∧ C.Adj a v) ∨ (C.Adj b u ∧ C.Adj c v ∧ ¬ C.Adj u c ∧ ¬ C.Adj v a)) := by
    by_cases h2 : 2 ≤ (evenNbr C u ∩ evenNbr C v).card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (evenNbr C u ∩ evenNbr C v).card)
      have haT : a ∈ ({a0, b0, c0} : Finset V) := hT_sub_u (mem_inter.mp ha).1
      have hbT : b ∈ ({a0, b0, c0} : Finset V) := hT_sub_u (mem_inter.mp hb).1
      have hpos_c : 0 < ((({a0, b0, c0} : Finset V).erase a).erase b).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbT⟩), card_erase_of_mem haT, hT_card]; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos_c
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_of_mem_erase hc)).1
      have hcT : c ∈ ({a0, b0, c0} : Finset V) := mem_of_mem_erase (mem_of_mem_erase hc)
      have hEq : evenActive C = {a, b, c} := by
        rw [hE3]; refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
        · rw [hT_card, card_insert_of_notMem (by simp [hab, hca.symm]), card_pair hcb.symm]
      have haE : a ∈ evenActive C := hEq.symm ▸ mem_insert_self a _
      have hbE : b ∈ evenActive C := hEq.symm ▸ mem_insert_of_mem (mem_insert_self b _)
      have hcE : c ∈ evenActive C := hEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))
      exact ⟨a, b, c, hab, hca.symm, hcb.symm, hEq, hS.2.2.1 a haE b hbE hab, hS.2.2.1 a haE c hcE hca.symm,
        hS.2.2.1 b hbE c hcE hcb.symm, (mem_evenNbr_iff_bs.mp (mem_inter.mp ha).1).1,
        (mem_evenNbr_iff_bs.mp (mem_inter.mp hb).2).1.symm,
        Or.inl ⟨(mem_evenNbr_iff_bs.mp (mem_inter.mp hb).1).1.symm, (mem_evenNbr_iff_bs.mp (mem_inter.mp ha).2).1.symm⟩⟩
    · have hinter1 : (evenNbr C u ∩ evenNbr C v).card = 1 := by omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hinter1
      have hb_in : b ∈ evenNbr C u ∩ evenNbr C v := hb_eq ▸ mem_singleton_self b
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem (mem_inter.mp hb_in).1]; omega : 0 < ((evenNbr C u).erase b).card)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem (mem_inter.mp hb_in).2]; omega : 0 < ((evenNbr C v).erase b).card)
      have hab : a ≠ b := (mem_erase.mp ha).1
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have ha_u : a ∈ evenNbr C u := mem_of_mem_erase ha
      have hc_v : c ∈ evenNbr C v := mem_of_mem_erase hc
      have ha_notv : a ∉ evenNbr C v := fun h => hab (mem_singleton.mp (hb_eq ▸ mem_inter.mpr ⟨ha_u, h⟩))
      have hc_notu : c ∉ evenNbr C u := fun h => hcb (mem_singleton.mp (hb_eq ▸ mem_inter.mpr ⟨h, hc_v⟩))
      have hac : a ≠ c := fun h => ha_notv (h ▸ hc_v)
      have hEq : evenActive C = {a, b, c} := by
        rw [hE3]; refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hT_sub_u ha_u
          · exact hT_sub_u (mem_inter.mp hb_in).1
          · exact hT_sub_v hc_v
        · rw [hT_card, card_insert_of_notMem (by simp [hab, hac]), card_pair hcb.symm]
      have haE : a ∈ evenActive C := hEq.symm ▸ mem_insert_self a _
      have hbE : b ∈ evenActive C := hEq.symm ▸ mem_insert_of_mem (mem_insert_self b _)
      have hcE : c ∈ evenActive C := hEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))
      exact ⟨a, b, c, hab, hac, hcb.symm, hEq, hS.2.2.1 a haE b hbE hab, hS.2.2.1 a haE c hcE hac,
        hS.2.2.1 b hbE c hcE hcb.symm, (mem_evenNbr_iff_bs.mp ha_u).1,
        (mem_evenNbr_iff_bs.mp (mem_inter.mp hb_in).2).1.symm,
        Or.inr ⟨(mem_evenNbr_iff_bs.mp (mem_inter.mp hb_in).1).1.symm, (mem_evenNbr_iff_bs.mp hc_v).1.symm,
          fun h => hc_notu (mem_evenNbr_iff_bs.mpr ⟨h, hcE⟩), fun h => ha_notv (mem_evenNbr_iff_bs.mpr ⟨h, haE⟩)⟩⟩
  have haE : a ∈ evenActive C := hTabc.symm ▸ mem_insert_self a _
  have hbE : b ∈ evenActive C := hTabc.symm ▸ mem_insert_of_mem (mem_insert_self b _)
  have hcE : c ∈ evenActive C := hTabc.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))
  have hodd_ne_E : ∀ w : V, (nbr C w).card % 2 = 1 → w ≠ a ∧ w ≠ b ∧ w ≠ c := fun w hw =>
    ⟨fun h => by rw [h] at hw; have := (mem_evenActive_iff_bs.mp haE).2; omega,
     fun h => by rw [h] at hw; have := (mem_evenActive_iff_bs.mp hbE).2; omega,
     fun h => by rw [h] at hw; have := (mem_evenActive_iff_bs.mp hcE).2; omega⟩
  have huT := hodd_ne_E u hu_odd; have hvT := hodd_ne_E v hv_odd
  have hu'T := hodd_ne_E u' hu'_odd; have hv'T := hodd_ne_E v' hv'_odd
  have hiso_ne : ∀ z : V, nbr C z = ∅ → ∀ w : V, 0 < (nbr C w).card → z ≠ w := fun z hz w hw h => by
    rw [← h, hz] at hw; simp at hw
  have hxa : x ≠ a := hiso_ne x hx_iso a (mem_evenActive_iff_bs.mp haE).1
  have hxb : x ≠ b := hiso_ne x hx_iso b (mem_evenActive_iff_bs.mp hbE).1
  have hxc : x ≠ c := hiso_ne x hx_iso c (mem_evenActive_iff_bs.mp hcE).1
  have hxu : x ≠ u := hiso_ne x hx_iso u (by omega)
  have hxu' : x ≠ u' := hiso_ne x hx_iso u' (by omega)
  have hxv : x ≠ v := hiso_ne x hx_iso v (by omega)
  have hxv' : x ≠ v' := hiso_ne x hx_iso v' (by omega)
  have hya : y ≠ a := hiso_ne y hy_iso a (mem_evenActive_iff_bs.mp haE).1
  have hyb : y ≠ b := hiso_ne y hy_iso b (mem_evenActive_iff_bs.mp hbE).1
  have hyc : y ≠ c := hiso_ne y hy_iso c (mem_evenActive_iff_bs.mp hcE).1
  have hyu : y ≠ u := hiso_ne y hy_iso u (by omega)
  have hyu' : y ≠ u' := hiso_ne y hy_iso u' (by omega)
  have hyv : y ≠ v := hiso_ne y hy_iso v (by omega)
  have hyv' : y ≠ v' := hiso_ne y hy_iso v' (by omega)
  -- Delete `{s(u, a), s(a, c), s(c, b), s(b, v)}` from `C` to form `F`!
  let F := deleteEdges C {s(u, a), s(a, c), s(c, b), s(b, v)}
  have hF_le : F ≤ C := fun _ _ h => h.1
  -- Decompose `F` into `≤ m` paths (`2 * P1.length ≤ NonIsolatedCount C - 1`) in BOTH cases!
  have hF_decomp : ∃ P1 : List (List V), PathDecomposition F P1 ∧ 2 * P1.length ≤ NonIsolatedCount C - 1 := by
    have h4_adj : ∀ {p q : V}, C.Adj p q →
        s(p, q) ≠ s(u, a) → s(p, q) ≠ s(a, c) → s(p, q) ≠ s(c, b) → s(p, q) ≠ s(b, v) → F.Adj p q := by
      intro p q hC h1 h2 h3 h4; exact ⟨hC, by simp [h1, h2, h3, h4]⟩
    have hF_deg : ∀ w : V, (nbr F w).card =
        (nbr C w).card - (if w = u ∨ w = a then 1 else 0) - (if w = a ∨ w = c then 1 else 0) -
          (if w = c ∨ w = b then 1 else 0) - (if w = b ∨ w = v then 1 else 0) := by
      intro w
      -- Express `F` as 4 consecutive single-edge deletions!
      let C1 := deleteEdges C {s(u, a)}
      let C2 := deleteEdges C1 {s(a, c)}
      let C3 := deleteEdges C2 {s(c, b)}
      have h1 : C1.Adj a c := ⟨hCac, fun hEq => by
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h, _⟩ | ⟨_, h⟩; exact huT.1 h.symm; exact huT.2.2 h.symm⟩
      have h2 : C2.Adj c b := ⟨⟨hCbc.symm, fun hEq => by
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, h⟩ | ⟨h, _⟩; exact hab h.symm; exact hac h.symm⟩,
        fun hEq => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h, _⟩ | ⟨_, h⟩; exact hac h.symm; exact hab h.symm⟩
      have h3 : C3.Adj b v := ⟨⟨⟨hbv, fun hEq => by
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨_, h⟩ | ⟨h, _⟩; exact hvT.1 h; exact hab h.symm⟩,
        fun hEq => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h, _⟩ | ⟨_, h⟩; exact hab h.symm; exact hvT.1 h⟩,
        fun hEq => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h, _⟩ | ⟨_, h⟩; exact hbc h; exact hvT.2.2 h⟩
      have hEqF : F = deleteEdges C3 {s(b, v)} := by
        ext p q; simp only [F, C3, C2, C1, deleteEdges, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hEqF, card_nbr_deleteEdge h3 w, card_nbr_deleteEdge h2 w, card_nbr_deleteEdge h1 w, card_nbr_deleteEdge hua w]
    have hC_odd_n : NonIsolatedCount C % 2 = 1 := (isSET_nonIsolatedCount_odd hS).2
    rcases hcase with ⟨hbu, hav⟩ | ⟨_, hcv, hno_uc, hno_va⟩
    · -- Case 1: `b u` and `a v` are present! Delete `{s(b, u), s(a, v)}` -> only `c` can be positive even!
      have hF_bu : F.Adj b u := h4_adj hbu
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact huT.1 h2; exact hab h1.symm)
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1.symm; exact huT.1 h2)
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hbc h1; exact huT.2.2 h2)
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact huv h2; exact hvT.2.1 h1.symm)
      let F' := deleteEdges F {s(b, u)}
      have hF'_av : F'.Adj a v := ⟨h4_adj hav
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact huT.1 h1.symm; exact huv h2.symm)
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hvT.2.2 h2; exact hac h1)
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hac h1; exact hvT.2.2 h2)
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1; exact hvT.2.1 h2),
        fun h => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1; exact hvT.2.1 h2⟩
      let F0 := deleteEdges F' {s(a, v)}
      have hdeg0 : ∀ w : V, (nbr F0 w).card = (nbr F w).card - (if w = b ∨ w = u then 1 else 0) - (if w = a ∨ w = v then 1 else 0) := fun w => by
        change (nbr (deleteEdges (deleteEdges F {s(b, u)}) {s(a, v)}) w).card = _
        rw [card_nbr_deleteEdge hF'_av w, card_nbr_deleteEdge hF_bu w]
      have ha_ge3 : 3 ≤ (nbr C a).card := by
        have hsub : ({u, c, v} : Finset V) ⊆ nbr C a := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact (mem_nbr C).mpr hua.symm
          · exact (mem_nbr C).mpr hCac
          · exact (mem_nbr C).mpr hav
        calc 3 = ({u, c, v} : Finset V).card := by rw [card_insert_of_notMem (by simp [huT.2.2, huv]), card_pair hvT.2.2.symm]
          _ ≤ (nbr C a).card := card_le_card hsub
      have hb_ge3 : 3 ≤ (nbr C b).card := by
        have hsub : ({c, v, u} : Finset V) ⊆ nbr C b := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact (mem_nbr C).mpr hCbc
          · exact (mem_nbr C).mpr hbv
          · exact (mem_nbr C).mpr hbu
        calc 3 = ({c, v, u} : Finset V).card := by rw [card_insert_of_notMem (by simp [hvT.2.2.symm, huT.2.2.symm]), card_pair huv.symm]
          _ ≤ (nbr C b).card := card_le_card hsub
      have hu_ge2 : 2 ≤ (nbr C u).card := by
        have hsub : ({a, b} : Finset V) ⊆ nbr C u := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
          · exact (mem_nbr C).mpr hua
          · exact (mem_nbr C).mpr hbu.symm
        calc 2 = ({a, b} : Finset V).card := (card_pair hab).symm
          _ ≤ (nbr C u).card := card_le_card hsub
      have hv_ge2 : 2 ≤ (nbr C v).card := by
        have hsub : ({a, b} : Finset V) ⊆ nbr C v := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
          · exact (mem_nbr C).mpr hav.symm
          · exact (mem_nbr C).mpr hbv.symm
        calc 2 = ({a, b} : Finset V).card := (card_pair hab).symm
          _ ≤ (nbr C v).card := card_le_card hsub
      have hF0_only_c : ∀ w ∈ evenActive F0, w = c := by
        intro w hw; obtain ⟨hpos, hev⟩ := mem_evenActive_iff_bs.mp hw
        by_contra hwc; have h1 := hdeg0 w; rw [hF_deg w] at h1
        by_cases hwa : w = a
        · subst hwa; simp only [huT.1.symm, hab, hac, hvT.1.symm, true_or, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at h1
          have := mem_evenActive_iff_bs.mp haE; omega
        · by_cases hwb : w = b
          · subst hwb; simp only [huT.2.1.symm, hab.symm, hbc, hvT.2.1.symm, true_or, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at h1
            have := mem_evenActive_iff_bs.mp hbE; omega
          · by_cases hwu : w = u
            · subst hwu; simp only [huT.1, huT.2.1, huT.2.2, huv, true_or, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at h1; omega
            · by_cases hwv : w = v
              · subst hwv; simp only [hvT.1, hvT.2.1, hvT.2.2, huv.symm, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at h1; omega
              · simp only [hwa, hwb, hwc, hwu, hwv, or_self, ite_false, Nat.sub_zero] at h1
                have : w ∉ evenActive C := by rw [hTabc]; simp [hwa, hwb, hwc]
                exact this (mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩)
      obtain ⟨P0, hP0, hP0len⟩ := independent_even F0 fun w hw => by
        rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
        obtain ⟨hadj, hzE⟩ := mem_evenNbr_iff_bs.mp hz
        exact hadj.ne ((hF0_only_c w hw).trans (hF0_only_c z hzE).symm)
      have hF0_nle : NonIsolatedCount F0 ≤ NonIsolatedCount C := card_le_card fun w hw => by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (mem_filter.mp hw).2
        exact mem_filter.mpr ⟨mem_univ w, Finset.card_pos.mpr ⟨z, (mem_nbr C).mpr (hF_le ((mem_nbr F0).mp hz).1.1)⟩⟩
      -- Add `s(b, u)` towards `b`, then `s(a, v)` towards `a`!
      have hu_odd0 : (nbr F0 u).card % 2 = 1 := by
        have := hdeg0 u; rw [hF_deg u] at this
        simp only [huT.1, huT.2.1, huT.2.2, huv, true_or, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at this; omega
      have hmiss_b0 : (Miss F0 P0 b).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
        obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
        have hF0bw : F0.Adj b w := (mem_nbr F0).mp hnbr
        have hwc : w ≠ c := fun h => hF0bw.1.1.2 (by rw [h]; exact Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
        have hw_odd0 : (nbr F0 w).card % 2 = 1 := by
          have hpos : 0 < (nbr F0 w).card := card_pos.mpr ⟨b, (mem_nbr F0).mpr hF0bw.symm⟩
          by_contra h; exact hwc (hF0_only_c w (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩))
        have := deg_odd_imp_ends_pos hP0 hw_odd0; omega
      have hno_bu0 : ¬ F0.Adj b u := fun h => h.1.2 rfl
      obtain ⟨P_mid, hPmid, hPmid_len, htr_mid⟩ := add_edge_towards hP0 hbu.ne hno_bu0
        (by have := deg_odd_imp_ends_pos hP0 hu_odd0; omega)
      have hF0_bu_eq : addEdges F0 {s(b, u)} = deleteEdges F {s(a, v)} := by
        ext p q; simp only [F0, F', addEdges, deleteEdges, Set.mem_singleton_iff]
        have hne_e : s(b, u) ≠ s(a, v) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1.symm; exact huT.1 h2
        constructor
        · rintro (⟨⟨hF, _⟩, hnav⟩ | ⟨_, hEq⟩)
          · exact ⟨hF, hnav⟩
          · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hF_bu, hne_e⟩
            · exact ⟨hF_bu.symm, fun h => hne_e (Sym2.eq_swap.trans h)⟩
        · rintro ⟨hF, hnav⟩
          by_cases hEq : s(p, q) = s(b, u); exact Or.inr ⟨hF.ne, hEq⟩; exact Or.inl ⟨⟨hF, hEq⟩, hnav⟩
      rw [hF0_bu_eq] at hPmid
      have hb_odd0 : (nbr F0 b).card % 2 = 1 := by
        have := hdeg0 b; rw [hF_deg b] at this
        simp only [huT.2.1.symm, hab.symm, hbc, hvT.2.1.symm, true_or, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at this
        have := mem_evenActive_iff_bs.mp hbE; omega
      have hb_ge2 : 2 ≤ ends P_mid b := by
        have := deg_odd_imp_ends_pos hP0 hb_odd0; have h1 := htr_mid b; simp [hbu.ne] at h1; omega
      have hv_odd_mid : (nbr (deleteEdges F {s(a, v)}) v).card % 2 = 1 := by
        have hF_av : F.Adj a v := hF'_av.1
        rw [card_nbr_deleteEdge hF_av v, if_pos (Or.inr rfl), hF_deg v]
        simp only [hvT.1, hvT.2.1, hvT.2.2, huv.symm, or_true, or_self, ite_true, ite_false, Nat.sub_zero]; omega
      have hmiss_a : (Miss (deleteEdges F {s(a, v)}) P_mid a).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
        obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
        have hadj := (mem_nbr _).mp hnbr
        have hwc : w ≠ c := fun h => hadj.1.2 (by rw [h]; exact Or.inr (Or.inl rfl))
        have hwu : w ≠ u := fun h => hadj.1.2 (by rw [h]; exact Or.inl Sym2.eq_swap)
        by_cases hwb : w = b
        · subst hwb; omega
        · have hne_e : s(a, w) ≠ s(b, u) := fun h => by
            rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab h1; exact huT.1 h1.symm
          have hF0_aw : F0.Adj a w := ⟨⟨hadj.1, hne_e⟩, hadj.2⟩
          have hw_odd0 : (nbr F0 w).card % 2 = 1 := by
            have hpos : 0 < (nbr F0 w).card := card_pos.mpr ⟨a, (mem_nbr F0).mpr hF0_aw.symm⟩
            by_contra h; exact hwc (hF0_only_c w (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩))
          have h1 := htr_mid w; rw [if_neg hwb, if_neg hwu] at h1
          have := deg_odd_imp_ends_pos hP0 hw_odd0; omega
      have hv_pos_mid : 0 < ends P_mid v := deg_odd_imp_ends_pos hPmid hv_odd_mid
      obtain ⟨P1, hP1, hP1len, _⟩ := add_edge_towards hPmid hav.ne (fun h => h.2 rfl)
        (by omega)
      rw [addEdges_deleteEdge_eq hF'_av.1] at hP1
      exact ⟨P1, hP1, by omega⟩
    · -- Case 2: `u` sees `{a, b}` (not `c`), `v` sees `{b, c}` (not `a`)! Delete `{s(a, b), s(c, v)}` -> only `u` can be even!
      have hF_ab : F.Adj a b := h4_adj hCab
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact huT.1 h1.symm; exact huT.2.1 h2.symm)
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hbc h2; exact hac h1)
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hac h1; exact hbc h2)
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab h1; exact hvT.1 h1.symm)
      let F' := deleteEdges F {s(a, b)}
      have hF'_cv : F'.Adj c v := ⟨h4_adj hcv
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact huT.2.2 h1.symm; exact huv h2.symm)
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hac h1.symm; exact hvT.1 h2)
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hvT.2.1 h2; exact hbc h1.symm)
        (fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hbc h1.symm; exact hvT.2.1 h2),
        fun h => by rw [Set.mem_singleton_iff, Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hac h1.symm; exact hvT.1 h2⟩
      let F0 := deleteEdges F' {s(c, v)}
      have hdeg0 : ∀ w : V, (nbr F0 w).card = (nbr F w).card - (if w = a ∨ w = b then 1 else 0) - (if w = c ∨ w = v then 1 else 0) := fun w => by
        change (nbr (deleteEdges (deleteEdges F {s(a, b)}) {s(c, v)}) w).card = _
        rw [card_nbr_deleteEdge hF'_cv w, card_nbr_deleteEdge hF_ab w]
      have ha_ge3 : 3 ≤ (nbr C a).card := by
        have hsub : ({u, b, c} : Finset V) ⊆ nbr C a := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact (mem_nbr C).mpr hua.symm
          · exact (mem_nbr C).mpr hCab
          · exact (mem_nbr C).mpr hCac
        calc 3 = ({u, b, c} : Finset V).card := by rw [card_insert_of_notMem (by simp [huT.2.1, huT.2.2]), card_pair hbc]
          _ ≤ (nbr C a).card := card_le_card hsub
      have hb_ge3 : 3 ≤ (nbr C b).card := by
        have hsub : ({a, c, v} : Finset V) ⊆ nbr C b := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact (mem_nbr C).mpr hCab.symm
          · exact (mem_nbr C).mpr hCbc
          · exact (mem_nbr C).mpr hbv
        calc 3 = ({a, c, v} : Finset V).card := by rw [card_insert_of_notMem (by simp [hac, hvT.1.symm]), card_pair hvT.2.2.symm]
          _ ≤ (nbr C b).card := card_le_card hsub
      have hc_ge3 : 3 ≤ (nbr C c).card := by
        have hsub : ({a, b, v} : Finset V) ⊆ nbr C c := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact (mem_nbr C).mpr hCac.symm
          · exact (mem_nbr C).mpr hCbc.symm
          · exact (mem_nbr C).mpr hcv
        calc 3 = ({a, b, v} : Finset V).card := by rw [card_insert_of_notMem (by simp [hab, hvT.1.symm]), card_pair hvT.2.1.symm]
          _ ≤ (nbr C c).card := card_le_card hsub
      have hv_ge2 : 2 ≤ (nbr C v).card := by
        have hsub : ({b, c} : Finset V) ⊆ nbr C v := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
          · exact (mem_nbr C).mpr hbv.symm
          · exact (mem_nbr C).mpr hcv.symm
        calc 2 = ({b, c} : Finset V).card := (card_pair hbc).symm
          _ ≤ (nbr C v).card := card_le_card hsub
      have hF0_only_u : ∀ w ∈ evenActive F0, w = u := by
        intro w hw; obtain ⟨hpos, hev⟩ := mem_evenActive_iff_bs.mp hw
        by_contra hwu; have h1 := hdeg0 w; rw [hF_deg w] at h1
        by_cases hwa : w = a
        · subst hwa; simp only [huT.1.symm, hab, hac, hvT.1.symm, true_or, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at h1
          have := mem_evenActive_iff_bs.mp haE; omega
        · by_cases hwb : w = b
          · subst hwb; simp only [huT.2.1.symm, hab.symm, hbc, hvT.2.1.symm, true_or, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at h1
            have := mem_evenActive_iff_bs.mp hbE; omega
          · by_cases hwc : w = c
            · subst hwc; simp only [huT.2.2.symm, hac.symm, hbc.symm, hvT.2.2.symm, true_or, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at h1
              have := mem_evenActive_iff_bs.mp hcE; omega
            · by_cases hwv : w = v
              · subst hwv; simp only [hvT.1, hvT.2.1, hvT.2.2, huv.symm, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at h1; omega
              · simp only [hwa, hwb, hwc, hwu, hwv, or_self, ite_false, Nat.sub_zero] at h1
                have : w ∉ evenActive C := by rw [hTabc]; simp [hwa, hwb, hwc]
                exact this (mem_evenActive_iff_bs.mpr ⟨by omega, by omega⟩)
      obtain ⟨P0, hP0, hP0len⟩ := independent_even F0 fun w hw => by
        rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
        obtain ⟨hadj, hzE⟩ := mem_evenNbr_iff_bs.mp hz
        exact hadj.ne ((hF0_only_u w hw).trans (hF0_only_u z hzE).symm)
      have hF0_nle : NonIsolatedCount F0 ≤ NonIsolatedCount C := card_le_card fun w hw => by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (mem_filter.mp hw).2
        exact mem_filter.mpr ⟨mem_univ w, Finset.card_pos.mpr ⟨z, (mem_nbr C).mpr (hF_le ((mem_nbr F0).mp hz).1.1)⟩⟩
      -- Add `s(a, b)` towards `a`, then `s(c, v)` towards `c`!
      have hb_odd0 : (nbr F0 b).card % 2 = 1 := by
        have := hdeg0 b; rw [hF_deg b] at this
        simp only [huT.2.1.symm, hab.symm, hbc, hvT.2.1.symm, true_or, or_true, or_self, ite_true, ite_false, Nat.sub_zero] at this
        have := mem_evenActive_iff_bs.mp hbE; omega
      have hmiss_a0 : (Miss F0 P0 a).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
        obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
        have hF0aw : F0.Adj a w := (mem_nbr F0).mp hnbr
        have hwu : w ≠ u := fun h => hF0aw.1.1.2 (by rw [h]; exact Or.inl Sym2.eq_swap)
        have hw_odd0 : (nbr F0 w).card % 2 = 1 := by
          have hpos : 0 < (nbr F0 w).card := card_pos.mpr ⟨a, (mem_nbr F0).mpr hF0aw.symm⟩
          by_contra h; exact hwu (hF0_only_u w (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩))
        have := deg_odd_imp_ends_pos hP0 hw_odd0; omega
      obtain ⟨P_mid, hPmid, hPmid_len, htr_mid⟩ := add_edge_towards hP0 hab (fun h => h.1.2 rfl)
        (by have := deg_odd_imp_ends_pos hP0 hb_odd0; omega)
      have hF0_ab_eq : addEdges F0 {s(a, b)} = deleteEdges F {s(c, v)} := by
        ext p q; simp only [F0, F', addEdges, deleteEdges, Set.mem_singleton_iff]
        have hne_e : s(a, b) ≠ s(c, v) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hac h1; exact hvT.1 h1.symm
        constructor
        · rintro (⟨⟨hF, _⟩, hncv⟩ | ⟨_, hEq⟩)
          · exact ⟨hF, hncv⟩
          · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hF_ab, hne_e⟩
            · exact ⟨hF_ab.symm, fun h => hne_e (Sym2.eq_swap.trans h)⟩
        · rintro ⟨hF, hncv⟩
          by_cases hEq : s(p, q) = s(a, b); exact Or.inr ⟨hF.ne, hEq⟩; exact Or.inl ⟨⟨hF, hEq⟩, hncv⟩
      rw [hF0_ab_eq] at hPmid
      have hv_odd_mid : (nbr (deleteEdges F {s(c, v)}) v).card % 2 = 1 := by
        rw [card_nbr_deleteEdge hF'_cv.1 v, if_pos (Or.inr rfl), hF_deg v]
        simp only [hvT.1, hvT.2.1, hvT.2.2, huv.symm, or_true, or_self, ite_true, ite_false, Nat.sub_zero]; omega
      have hmiss_c : (Miss (deleteEdges F {s(c, v)}) P_mid c).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
        obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
        have hadj := (mem_nbr _).mp hnbr
        have hwu : w ≠ u := fun h => hno_uc (h ▸ hF_le hadj.1).symm
        have hwb : w ≠ b := fun h => hadj.1.2 (by rw [h]; exact Or.inr (Or.inr (Or.inl rfl)))
        have hwa : w ≠ a := fun h => hadj.1.2 (by rw [h]; exact Or.inr (Or.inl Sym2.eq_swap))
        have hne_e : s(c, w) ≠ s(a, b) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hac h1.symm; exact hbc h1.symm
        have hF0_cw : F0.Adj c w := ⟨⟨hadj.1, hne_e⟩, hadj.2⟩
        have hw_odd0 : (nbr F0 w).card % 2 = 1 := by
          have hpos : 0 < (nbr F0 w).card := card_pos.mpr ⟨c, (mem_nbr F0).mpr hF0_cw.symm⟩
          by_contra h; exact hwu (hF0_only_u w (mem_evenActive_iff_bs.mpr ⟨hpos, by omega⟩))
        have h1 := htr_mid w; rw [if_neg hwa, if_neg hwb] at h1
        have := deg_odd_imp_ends_pos hP0 hw_odd0; omega
      obtain ⟨P1, hP1, hP1len, _⟩ := add_edge_towards hPmid hcv.ne (fun h => h.2 rfl)
        (by have := deg_odd_imp_ends_pos hPmid hv_odd_mid; omega)
      rw [addEdges_deleteEdge_eq hF'_cv.1] at hP1
      exact ⟨P1, hP1, by omega⟩
  obtain ⟨P1, hP1, hP1len⟩ := hF_decomp
  -- Extend `P1` at `{u', v'}` by `u' ↦ x, v' ↦ y` using `extend_paths_at_odd_vertices`!
  let f : V → V := fun z => if z = u' then x else y
  have hS_oddF : ∀ z ∈ ({u', v'} : Finset V), (nbr F z).card % 2 = 1 := by
    intro z hz
    have hEq : nbr F z = nbr C z := by
      ext w; simp only [F, deleteEdges, mem_nbr, Set.mem_insert_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      intro _ hor; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;>
        (rcases hor with hEq | hEq | hEq | hEq <;> rw [Sym2.eq_iff] at hEq)
      · rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact huu' h1.symm; exact hu'T.1 h1
      · rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu'T.1 h1; exact hu'T.2.2 h1
      · rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu'T.2.2 h1; exact hu'T.2.1 h1
      · rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu'T.2.1 h1; exact hu'v h1
      · rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact huv' h1.symm; exact hv'T.1 h1
      · rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv'T.1 h1; exact hv'T.2.2 h1
      · rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv'T.2.2 h1; exact hv'T.2.1 h1
      · rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv'T.2.1 h1; exact hvv' h1.symm
    rw [hEq]; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hu'_odd; exact hv'_odd
  have hf_isoF : ∀ z ∈ ({u', v'} : Finset V), nbr F (f z) = ∅ := by
    intro z hz; ext w; simp only [mem_nbr, notMem_empty, iff_false]; intro h
    have hC := hF_le h; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp only [f, ite_true] at hC; have : w ∈ nbr C x := (mem_nbr C).mpr hC; rw [hx_iso] at this; simp at this
    · simp only [f, hu'v'.symm, ite_false] at hC; have : w ∈ nbr C y := (mem_nbr C).mpr hC; rw [hy_iso] at this; simp at this
  have hf_inj : Set.InjOn f ({u', v'} : Finset V) := by
    intro z1 hz1 z2 hz2 hEq
    simp only [SetLike.mem_coe, mem_insert, mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
    · rfl
    · simp only [f, ite_true, hu'v'.symm, ite_false] at hEq; exact (hxy hEq).elim
    · simp only [f, ite_true, hu'v'.symm, ite_false] at hEq; exact (hxy hEq.symm).elim
    · rfl
  obtain ⟨P2, hP2, hP2len⟩ := extend_paths_at_odd_vertices hP1 {u', v'} f hS_oddF hf_isoF hf_inj
  -- Prepend the 7-vertex path `p7 = [x, u, a, c, b, v, y]` to `P2`!
  let p7 : List V := [x, u, a, c, b, v, y]
  have hp7_nd : p7.Nodup := by
    simp [p7, hxu, hxa, hxc, hxb, hxv, hxy, huT.1, huT.2.2, huT.2.1, huv, hyu.symm,
      hac, hab, hvT.1.symm, hya.symm, hbc.symm, hvT.2.2.symm, hyc.symm, hvT.2.1.symm, hyb.symm, hyv.symm]
  let Gtarget := addStar (addStar C x {u, u'}) y {v, v'}
  let H2 := addEdges F ((({u', v'} : Finset V).image fun z => s(z, f z)) : Set (Sym2 V))
  have hp7_disj : ∀ e ∈ steps p7, e ∉ H2.edgeSet := by
    intro e he hH2
    simp only [p7, steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he
    have hH2_iff : ∀ p q : V, H2.Adj p q → F.Adj p q ∨ s(p, q) = s(u', x) ∨ s(p, q) = s(v', y) := by
      intro p q h; rcases h with hF | ⟨_, hmem⟩
      · exact Or.inl hF
      · simp only [SetLike.mem_coe, Finset.image_insert, Finset.image_singleton, mem_insert, mem_singleton, f, ite_true, hu'v'.symm, ite_false] at hmem
        exact Or.inr hmem
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hH2_iff _ _ hH2 with hF | hE | hE
      · have : u ∈ nbr C x := (mem_nbr C).mpr (hF_le hF); rw [hx_iso] at this; simp at this
      · rw [Sym2.eq_iff] at hE; rcases hE with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxu' h1; exact huu' h2
      · rw [Sym2.eq_iff] at hE; rcases hE with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxv' h1; exact hxy h1
    · rcases hH2_iff _ _ hH2 with hF | hE | hE
      · exact hF.2 (Or.inl rfl)
      · rw [Sym2.eq_iff] at hE; rcases hE with ⟨_, h2⟩ | ⟨h1, _⟩; exact hxa h2.symm; exact hxu h1.symm
      · rw [Sym2.eq_iff] at hE; rcases hE with ⟨_, h2⟩ | ⟨h1, _⟩; exact hya h2.symm; exact hyu h1.symm
    · rcases hH2_iff _ _ hH2 with hF | hE | hE
      · exact hF.2 (Or.inr (Or.inl rfl))
      · rw [Sym2.eq_iff] at hE; rcases hE with ⟨_, h2⟩ | ⟨h1, _⟩; exact hxc h2.symm; exact hxa h1.symm
      · rw [Sym2.eq_iff] at hE; rcases hE with ⟨_, h2⟩ | ⟨h1, _⟩; exact hyc h2.symm; exact hya h1.symm
    · rcases hH2_iff _ _ hH2 with hF | hE | hE
      · exact hF.2 (Or.inr (Or.inr (Or.inl rfl)))
      · rw [Sym2.eq_iff] at hE; rcases hE with ⟨_, h2⟩ | ⟨h1, _⟩; exact hxb h2.symm; exact hxc h1.symm
      · rw [Sym2.eq_iff] at hE; rcases hE with ⟨_, h2⟩ | ⟨h1, _⟩; exact hyb h2.symm; exact hyc h1.symm
    · rcases hH2_iff _ _ hH2 with hF | hE | hE
      · exact hF.2 (Or.inr (Or.inr (Or.inr rfl)))
      · rw [Sym2.eq_iff] at hE; rcases hE with ⟨_, h2⟩ | ⟨h1, _⟩; exact hxv h2.symm; exact hxb h1.symm
      · rw [Sym2.eq_iff] at hE; rcases hE with ⟨_, h2⟩ | ⟨h1, _⟩; exact hyv h2.symm; exact hyb h1.symm
    · rcases hH2_iff _ _ hH2 with hF | hE | hE
      · have : v ∈ nbr C y := (mem_nbr C).mpr (hF_le hF).symm; rw [hy_iso] at this; simp at this
      · rw [Sym2.eq_iff] at hE; rcases hE with ⟨_, h2⟩ | ⟨h1, _⟩; exact hxy h2.symm; exact hxv h1.symm
      · rw [Sym2.eq_iff] at hE; rcases hE with ⟨h1, _⟩ | ⟨_, h2⟩; exact hvv' h1; exact hyv' h2
  have hG_iff : ∀ e : Sym2 V, e ∈ Gtarget.edgeSet ↔ e ∈ H2.edgeSet ∨ e ∈ steps p7 := by
    intro e; rcases sym2_exists_eq e with ⟨p, q, rfl⟩
    simp only [Gtarget, H2, F, mem_edgeSet, addStar, addEdges, deleteEdges, Set.mem_insert_iff,
      Set.mem_singleton_iff, SetLike.mem_coe, Finset.image_insert, Finset.image_singleton,
      mem_insert, mem_singleton, f, ite_true, hu'v'.symm, ite_false,
      p7, steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ((hC | ⟨hne, z, rfl | rfl, hEq⟩) | ⟨hne, z, rfl | rfl, hEq⟩)
      · by_cases h1 : s(p, q) = s(u, a); exact Or.inr (Or.inr (Or.inl h1))
        by_cases h2 : s(p, q) = s(a, c); exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
        by_cases h3 : s(p, q) = s(c, b); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
        by_cases h4 : s(p, q) = s(b, v); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
        exact Or.inl (Or.inl ⟨hC, fun h => by rcases h with h | h | h | h; exact h1 h; exact h2 h; exact h3 h; exact h4 h⟩)
      · exact Or.inr (Or.inl hEq)
      · exact Or.inl (Or.inr ⟨hne, Or.inl (hEq.trans Sym2.eq_swap)⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hEq.trans Sym2.eq_swap))))))
      · exact Or.inl (Or.inr ⟨hne, Or.inr (hEq.trans Sym2.eq_swap)⟩)
    · rintro ((⟨hC, _⟩ | ⟨hne, hEq | hEq⟩) | hEq | hEq | hEq | hEq | hEq | hEq)
      · exact Or.inl (Or.inl hC)
      · exact Or.inl (Or.inr ⟨hne, u', Or.inr rfl, hEq.trans Sym2.eq_swap⟩)
      · exact Or.inr ⟨hne, v', Or.inr rfl, hEq.trans Sym2.eq_swap⟩
      · exact Or.inl (Or.inr ⟨by intro h; subst h; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hxu (h1.symm.trans h2); exact hxu (h2.symm.trans h1), u, Or.inl rfl, hEq⟩)
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl (Or.inl hua); exact Or.inl (Or.inl hua.symm)
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl (Or.inl hCac); exact Or.inl (Or.inl hCac.symm)
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl (Or.inl hCbc.symm); exact Or.inl (Or.inl hCbc)
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl (Or.inl hbv); exact Or.inl (Or.inl hbv.symm)
      · exact Or.inr ⟨by intro h; subst h; rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact hyv (h2.symm.trans h1); exact hyv (h1.symm.trans h2), v, Or.inl rfl, hEq.trans Sym2.eq_swap⟩
  have hC_odd_n2 : NonIsolatedCount C % 2 = 1 := (isSET_nonIsolatedCount_odd hS).2
  refine ⟨p7 :: P2, ⟨fun q hq => ?_, ?_, ?_⟩, by simp; omega⟩
  · rcases List.mem_cons.mp hq with rfl | hq2
    · exact ⟨by simp [p7], hp7_nd, fun e he => (hG_iff e).mpr (Or.inr he)⟩
    · have hsq := hP2.1 q hq2
      exact ⟨hsq.1, hsq.2.1, fun e he => (hG_iff e).mpr (Or.inl (hsq.2.2 e he))⟩
  · rw [List.flatMap_cons, List.nodup_append]
    exact ⟨steps_nodup_of_nodup hp7_nd, hP2.2.1, fun e1 he1 e2 he2 hEq =>
      hp7_disj e1 he1 ((hP2.2.2 e1).mp (hEq ▸ he2))⟩
  · intro e; rw [List.flatMap_cons, List.mem_append, hP2.2.2 e, hG_iff e]; exact or_comm

/-- **Unified Lemma 3 (`BELOW_9_14_TOWARD_5_8_CRACK.md` §3, `A1` + `A2(2,2)` + `(2,1,1)` + Singles):**
    Given a SET graph `C` on `2m + 1` vertices (`m ≥ 2`), a set `S` of `1 ≤ |S| ≤ 4` odd vertices
    of `C`, and a map `f : V → V` sending `S` to isolated vertices of `C` (multiple contacts in `S`
    may share an image under `f`), the graph `C + {s(v, f v) | v ∈ S}` decomposes into at most
    `m + 1` paths (`2 * P.length ≤ NonIsolatedCount C + 1`)! -/
theorem set_attach_le4 {C : SimpleGraph V} (hS : IsSET C)
    {S : Finset V} (hS_pos : 1 ≤ S.card) (hS_le4 : S.card ≤ 4)
    (hS_odd : ∀ v ∈ S, (nbr C v).card % 2 = 1)
    (f : V → V) (hf_iso : ∀ v ∈ S, nbr C (f v) = ∅) :
    ∃ P : List (List V),
      PathDecomposition (addEdges C ((S.image fun v => s(v, f v)) : Set (Sym2 V))) P ∧
      2 * P.length ≤ NonIsolatedCount C + 1 := by
  -- Helper: vertices of `S` are never equal to `f w` (`w ∈ S`).
  have hS_ne_f : ∀ v ∈ S, ∀ w ∈ S, v ≠ f w := fun v hv w hw hEq => by
    have := hS_odd v hv; rw [hEq, hf_iso w hw] at this; simp at this
  let U : Finset V := S.image f
  -- Check whether any outside vertex `u ∈ U` has fiber size `≥ 2`!
  by_cases hmult : ∃ u ∈ U, 2 ≤ (S.filter fun v => f v = u).card
  · obtain ⟨u0, hu0U, hfib0_ge2⟩ := hmult
    let S0 := S.filter fun v => f v = u0
    let S1 := S \ S0
    have hS0_ge2 : 2 ≤ S0.card := hfib0_ge2
    have hS0_sub : S0 ⊆ S := filter_subset _ _
    have hS1_sub : S1 ⊆ S := sdiff_subset
    have hu0_iso : nbr C u0 = ∅ := by
      obtain ⟨v0, hv0S, rfl⟩ := mem_image.mp hu0U; exact hf_iso v0 hv0S
    -- Check if `f` is injective on `S1` (which handles `(2)`, `(3)`, `(4)`, `(2,1)`, `(3,1)`, `(2,1,1)`!)
    by_cases hinj1 : Set.InjOn f S1
    · -- Apply `set_attach_A1` at `u0` on `S0`, then extend `S1` via `extend_paths_at_odd_vertices`!
      obtain ⟨P0, hP0, hP0len⟩ := set_attach_A1 hS hu0_iso (by omega)
        ((card_le_card hS0_sub).trans hS_le4) (fun v hv => hS_odd v (hS0_sub hv))
      have hS1_odd0 : ∀ v ∈ S1, (nbr (addStar C u0 S0) v).card % 2 = 1 := fun v hv => by
        have hvS := hS1_sub hv
        have hv_notS0 : v ∉ S0 := (mem_sdiff.mp hv).2
        have hvu0 : v ≠ u0 := by obtain ⟨v0, hv0S, rfl⟩ := mem_image.mp hu0U; exact hS_ne_f v hvS v0 hv0S
        have hEq : nbr (addStar C u0 S0) v = nbr C v := by
          ext w; simp only [addStar, addEdges, mem_nbr, or_iff_left_iff_imp]
          rintro ⟨_, z, hzS0, hEq⟩; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact (hvu0 h1).elim; exact (hv_notS0 (h1 ▸ hzS0)).elim
        rw [hEq]; exact hS_odd v hvS
      have hf1_iso0 : ∀ v ∈ S1, nbr (addStar C u0 S0) (f v) = ∅ := fun v hv => by
        have hvS := hS1_sub hv
        have hfv_ne_u0 : f v ≠ u0 := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvS, h⟩)
        ext w; simp only [addStar, addEdges, mem_nbr, notMem_empty, iff_false, not_or]
        refine ⟨fun hC => by have : w ∈ nbr C (f v) := (mem_nbr C).mpr hC; rw [hf_iso v hvS] at this; simp at this, ?_⟩
        rintro ⟨_, z, hzS0, hEq⟩; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hfv_ne_u0 h1
        · exact (hS_ne_f z (hS0_sub hzS0) v hvS h1.symm).elim
      obtain ⟨P1, hP1, hP1len⟩ := extend_paths_at_odd_vertices hP0 S1 f hS1_odd0 hf1_iso0 hinj1
      have hEqG : addEdges (addStar C u0 S0) ((S1.image fun v => s(v, f v)) : Set (Sym2 V)) =
          addEdges C ((S.image fun v => s(v, f v)) : Set (Sym2 V)) := by
        ext a b; simp only [addStar, addEdges, SetLike.mem_coe, mem_image]
        constructor
        · rintro ((hC | ⟨hne, z, hz0, hEq⟩) | ⟨hne, z, hz1, hEq⟩)
          · exact Or.inl hC
          · exact Or.inr ⟨hne, z, hS0_sub hz0, by rw [(mem_filter.mp hz0).2, Sym2.eq_swap]; exact hEq.symm⟩
          · exact Or.inr ⟨hne, z, hS1_sub hz1, hEq⟩
        · rintro (hC | ⟨hne, z, hzS, hEq⟩)
          · exact Or.inl (Or.inl hC)
          · by_cases hz0 : z ∈ S0
            · exact Or.inl (Or.inr ⟨hne, z, hz0, by rw [← (mem_filter.mp hz0).2]; exact hEq.symm.trans Sym2.eq_swap⟩)
            · exact Or.inr ⟨hne, z, mem_sdiff.mpr ⟨hzS, hz0⟩, hEq⟩
      rw [hEqG] at hP1
      exact ⟨P1, hP1, by omega⟩
    · -- `f` is NOT injective on `S1`: since `|S0| ≥ 2` and `|S| ≤ 4`, we MUST have `|S0| = 2, |S1| = 2` (`(2, 2)`)!
      have hS1_ge2 : 2 ≤ S1.card := by
        by_contra hlt; apply hinj1
        intro v1 hv1 v2 hv2 _
        have h1 : S1.card ≤ 1 := by omega
        exact Finset.card_le_one.mp h1 v1 hv1 v2 hv2
      have hcard_sum : S0.card + S1.card = S.card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hS0_sub]
      have hS0_2 : S0.card = 2 := by omega
      have hS1_2 : S1.card = 2 := by omega
      obtain ⟨u, u', huu', hS0_eq⟩ := Finset.card_eq_two.mp hS0_2
      obtain ⟨v, v', hvv', hS1_eq⟩ := Finset.card_eq_two.mp hS1_2
      have hu0_S0 : u ∈ S0 := hS0_eq ▸ mem_insert_self u {u'}
      have hu'0_S0 : u' ∈ S0 := hS0_eq ▸ mem_insert_of_mem (mem_singleton_self u')
      have hv0_S1 : v ∈ S1 := hS1_eq ▸ mem_insert_self v {v'}
      have hv'0_S1 : v' ∈ S1 := hS1_eq ▸ mem_insert_of_mem (mem_singleton_self v')
      have hfv_eq_fv' : f v = f v' := by
        by_contra hne; apply hinj1
        intro a ha b hb hEq; rw [hS1_eq] at ha hb; simp only [SetLike.mem_coe, mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact (hne hEq).elim
        · exact (hne hEq.symm).elim
        · rfl
      let u1 := f v
      have hu01 : u0 ≠ u1 := fun h => (mem_sdiff.mp hv0_S1).2 (mem_filter.mpr ⟨hS1_sub hv0_S1, h.symm⟩)
      have hdisj01 : Disjoint S0 S1 := disjoint_sdiff_self_right
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj01 hu0_S0 (h ▸ hv0_S1)
      have huv' : u ≠ v' := fun h => Finset.disjoint_left.mp hdisj01 hu0_S0 (h ▸ hv'0_S1)
      have hu'v : u' ≠ v := fun h => Finset.disjoint_left.mp hdisj01 hu'0_S0 (h ▸ hv0_S1)
      have hu'v' : u' ≠ v' := fun h => Finset.disjoint_left.mp hdisj01 hu'0_S0 (h ▸ hv'0_S1)
      obtain ⟨P, hP, hPlen⟩ := set_attach_A2_22 hS hu01 hu0_iso (hf_iso v (hS1_sub hv0_S1))
        huu' hvv' huv huv' hu'v hu'v'
        (hS_odd u (hS0_sub hu0_S0)) (hS_odd u' (hS0_sub hu'0_S0))
        (hS_odd v (hS1_sub hv0_S1)) (hS_odd v' (hS1_sub hv'0_S1))
      have hEqG : addStar (addStar C u0 {u, u'}) u1 {v, v'} = addEdges C ((S.image fun z => s(z, f z)) : Set (Sym2 V)) := by
        have hS_eq : S = {u, u', v, v'} := by
          rw [← Finset.union_sdiff_of_subset hS0_sub]; change S0 ∪ S1 = _; rw [hS0_eq, hS1_eq]; ext z; simp; tauto
        have hfu : f u = u0 := (mem_filter.mp hu0_S0).2
        have hfu' : f u' = u0 := (mem_filter.mp hu'0_S0).2
        have hfv : f v = u1 := rfl
        have hfv' : f v' = u1 := hfv_eq_fv'.symm
        ext a b; simp only [addStar, addEdges, hS_eq, SetLike.mem_coe, Finset.image_insert, Finset.image_singleton,
          mem_insert, mem_singleton, hfu, hfu', hfv, hfv']
        constructor
        · rintro ((hC | ⟨hne, z, rfl | rfl, hEq⟩) | ⟨hne, z, rfl | rfl, hEq⟩)
          · exact Or.inl hC
          · exact Or.inr ⟨hne, Or.inl (hEq.trans Sym2.eq_swap)⟩
          · exact Or.inr ⟨hne, Or.inr (Or.inl (hEq.trans Sym2.eq_swap))⟩
          · exact Or.inr ⟨hne, Or.inr (Or.inr (Or.inl (hEq.trans Sym2.eq_swap)))⟩
          · exact Or.inr ⟨hne, Or.inr (Or.inr (Or.inr (hEq.trans Sym2.eq_swap)))⟩
        · rintro (hC | ⟨hne, hEq | hEq | hEq | hEq⟩)
          · exact Or.inl (Or.inl hC)
          · exact Or.inl (Or.inr ⟨hne, u, Or.inl rfl, hEq.trans Sym2.eq_swap⟩)
          · exact Or.inl (Or.inr ⟨hne, u', Or.inr rfl, hEq.trans Sym2.eq_swap⟩)
          · exact Or.inr ⟨hne, v, Or.inl rfl, hEq.trans Sym2.eq_swap⟩
          · exact Or.inr ⟨hne, v', Or.inr rfl, hEq.trans Sym2.eq_swap⟩
      rw [hEqG] at hP
      exact ⟨P, hP, hPlen⟩
  · -- `f` is injective on `S` (`(1)`, `(1,1)`, `(1,1,1)`, `(1,1,1,1)`): use `set_special_even` + `extend_paths_at_odd_vertices`!
    push Not at hmult
    have hinj : Set.InjOn f S := by
      intro v1 hv1 v2 hv2 hEq
      have hle1 : (S.filter fun v => f v = f v1).card ≤ 1 := by
        have := hmult (f v1) (mem_image.mpr ⟨v1, hv1, rfl⟩); omega
      exact Finset.card_le_one.mp hle1 v1 (mem_filter.mpr ⟨hv1, rfl⟩) v2 (mem_filter.mpr ⟨hv2, hEq.symm⟩)
    obtain ⟨a0, b0, _, hab0, _, _, hE3, _, _, _⟩ := isSET_exists_triangle hS
    obtain ⟨P0, hP0, hP0len, _, _, _⟩ := set_special_even hS
      (hE3.symm ▸ mem_insert_self a0 _) (hE3.symm ▸ mem_insert_of_mem (mem_insert_self b0 _)) hab0
    obtain ⟨P, hP, hPlen⟩ := extend_paths_at_odd_vertices hP0 S f hS_odd hf_iso hinj
    exact ⟨P, hP, by omega⟩

/-- **Unified Small-SET Cut Lift (`Lift (restrictGraph G Wᶜ) G ((W.card + 1) / 2)`):**
    Used by BOTH Stage 1 (`Lambda`, even centres) and Stage 2 (`Theta`, odd centres of deg `≥ 9`)!
    Whenever `W : Finset V` induces a SET graph `C = restrictGraph G W` with all of `W` active,
    every cut edge leaving `W` hits a distinct odd vertex of `C`, and there are `1 ≤ d ≤ 4` cut
    edges, removing `W` and its cut edges lifts at cost `(W.card + 1) / 2` (`= m + 1`)! -/
theorem lift_remove_small_set_cut {G : SimpleGraph V} {W : Finset V}
    (hSET : IsSET (restrictGraph G W))
    (hW_act : ∀ v ∈ W, v ∈ active (restrictGraph G W))
    (hcut_spec : ∀ v ∈ W, ∀ u1 ∉ W, G.Adj v u1 →
      (nbr (restrictGraph G W) v).card % 2 = 1 ∧ ∀ u2 ∉ W, G.Adj v u2 → u2 = u1)
    (hcut_pos : 1 ≤ (W.filter fun v => ∃ u ∉ W, G.Adj v u).card)
    (hcut_le4 : (W.filter fun v => ∃ u ∉ W, G.Adj v u).card ≤ 4) :
    Lift (restrictGraph G Wᶜ) G ((W.card + 1) / 2) := by
  let C := restrictGraph G W
  let H := restrictGraph G Wᶜ
  let S := W.filter fun v => ∃ u ∉ W, G.Adj v u
  have hact_eq : active C = W := by
    ext v; constructor
    · intro hv; obtain ⟨u, hu⟩ := Finset.card_pos.mp (mem_filter.mp hv).2; exact ((mem_nbr C).mp hu).2.1
    · exact hW_act v
  have hnC : NonIsolatedCount C = W.card := by unfold NonIsolatedCount; rw [hact_eq]
  have hS_odd : ∀ v ∈ S, (nbr C v).card % 2 = 1 := fun v hv => by
    obtain ⟨hvW, u, huW, hvu⟩ := mem_filter.mp hv; exact (hcut_spec v hvW u huW hvu).1
  let f : V → V := fun v => if h : ∃ u ∉ W, G.Adj v u then h.choose else v
  have hf_spec : ∀ v ∈ S, f v ∉ W ∧ G.Adj v (f v) := fun v hv => by
    have hex : ∃ u ∉ W, G.Adj v u := (mem_filter.mp hv).2
    dsimp only [f]; rw [dif_pos hex]; exact hex.choose_spec
  have hf_iso : ∀ v ∈ S, nbr C (f v) = ∅ := fun v hv => by
    ext w; simp only [C, restrictGraph, mem_nbr, notMem_empty, iff_false]; intro h
    exact (hf_spec v hv).1 h.2.1
  obtain ⟨Pc, hPc, hPclen⟩ := set_attach_le4 hSET hcut_pos hcut_le4 hS_odd f hf_iso
  change 2 * Pc.length ≤ NonIsolatedCount C + 1 at hPclen
  rw [hnC] at hPclen
  let Gcut := addEdges C ((S.image fun v => s(v, f v)) : Set (Sym2 V))
  have hGcut_iff : ∀ e : Sym2 V, e ∈ Gcut.edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ H.edgeSet := by
    intro e; rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [Gcut, C, H, addEdges, restrictGraph, mem_edgeSet, SetLike.mem_coe, mem_image, mem_compl]
    constructor
    · rintro (⟨hG, haW, hbW⟩ | ⟨_, v, hvS, hEq⟩)
      · exact ⟨hG, fun h => h.2.1 haW⟩
      · have hvf := hf_spec v hvS
        have hvW : v ∈ W := (mem_filter.mp hvS).1
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hvf.2, fun h => h.2.1 hvW⟩
        · exact ⟨hvf.2.symm, fun h => h.2.2 hvW⟩
    · rintro ⟨hG, hnotH⟩
      by_cases haW : a ∈ W
      · by_cases hbW : b ∈ W
        · exact Or.inl ⟨hG, haW, hbW⟩
        · have haS : a ∈ S := mem_filter.mpr ⟨haW, b, hbW, hG⟩
          have hfa_eq : f a = b := (hcut_spec a haW b hbW hG).2 (f a) (hf_spec a haS).1 (hf_spec a haS).2
          exact Or.inr ⟨hG.ne, a, haS, by rw [hfa_eq]⟩
      · have hbW : b ∈ W := by by_contra hbnot; exact hnotH ⟨hG, haW, hbnot⟩
        have hbS : b ∈ S := mem_filter.mpr ⟨hbW, a, haW, hG.symm⟩
        have hfb_eq : f b = a := (hcut_spec b hbW a haW hG.symm).2 (f b) (hf_spec b hbS).1 (hf_spec b hbS).2
        exact Or.inr ⟨hG.ne, b, hbS, by rw [hfb_eq, Sym2.eq_swap]⟩
  intro P0 hP0
  refine ⟨P0 ++ Pc, ⟨fun p hp => ?_, ?_, ?_⟩, by simp; omega⟩
  · rcases List.mem_append.mp hp with h0 | hc
    · have hsp := hP0.1 p h0
      exact ⟨hsp.1, hsp.2.1, fun e he => by rcases sym2_exists_eq e with ⟨a, b, rfl⟩; exact (hsp.2.2 _ he).1⟩
    · have hsp := hPc.1 p hc
      exact ⟨hsp.1, hsp.2.1, fun e he => ((hGcut_iff e).mp (hsp.2.2 e he)).1⟩
  · rw [List.flatMap_append, List.nodup_append]
    exact ⟨hP0.2.1, hPc.2.1, fun e1 he1 e2 he2 hEq =>
      ((hGcut_iff e2).mp ((hPc.2.2 e2).mp he2)).2 (hEq ▸ (hP0.2.2 e1).mp he1)⟩
  · intro e; rw [List.flatMap_append, List.mem_append, hP0.2.2 e, hPc.2.2 e, hGcut_iff e]
    constructor
    · rintro (hH | ⟨hG, _⟩)
      · rcases sym2_exists_eq e with ⟨a, b, rfl⟩; exact hH.1
      · exact hG
    · intro hG; by_cases hH : e ∈ H.edgeSet; exact Or.inl hH; exact Or.inr ⟨hG, hH⟩

end SETAttachments

end
end Gallai
