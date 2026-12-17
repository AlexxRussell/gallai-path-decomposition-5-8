import GallaiBridge
import Mathlib.Tactic.FinCases

/-!
# GallaiFiveColor: Zero-Computer Three-Colour Incidence Count (§5.3)

Formalizes §5.2-5.3 of `BOUND_33_50_COMPLETE.md`: given a 4-vertex path `[a, b, c, d]`
and three edge-disjoint cycles `C 0, C 1, C 2` all containing `{a, b, c, d}`, avoiding `ac`,
and satisfying the no-omission-split conditions, proves `PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4`
purely by the elementary 3-colour incidence count (zero search, zero computer).
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

section Helpers

variable {V : Type*}

/-- The Finset of cycle neighbours of `v` in a cycle `s`. -/
def cycleNbrs (s : List V) (v : V) : Finset V :=
  s.toFinset.filter fun u => s(v, u) ∈ cycleSteps s

lemma mem_cycleNbrs_iff {s : List V} {v u : V} :
    u ∈ cycleNbrs s v ↔ s(v, u) ∈ cycleSteps s := by
  simp only [cycleNbrs, mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  intro h
  exact (mem_of_mem_cycleSteps h).2

lemma card_cycleNbrs {s : List V} (hlen : 3 ≤ s.length) (hnd : s.Nodup)
    {v : V} (hv : v ∈ s) : (cycleNbrs s v).card = 2 := by
  obtain ⟨y, z, _, _, hyz, _, _, hiff⟩ := cycle_two_nbrs hlen hnd hv
  have heq : cycleNbrs s v = {y, z} := by
    ext u; rw [mem_cycleNbrs_iff, hiff u]; simp
  rw [heq, card_pair hyz]

lemma not_mem_cycleNbrs_self_of_cycle {s : List V} (hlen : 3 ≤ s.length) (hnd : s.Nodup)
    {v : V} (hv : v ∈ s) : v ∉ cycleNbrs s v := by
  obtain ⟨y, z, _, _, _, hyx, hzx, hiff⟩ := cycle_two_nbrs hlen hnd hv
  rw [mem_cycleNbrs_iff, hiff]
  rintro (h | h)
  · exact hyx h.symm
  · exact hzx h.symm

/-- Disjointness of `cycleSteps (C i)` and `cycleSteps (C j)` for `i ≠ j` in a 3-cycle patch. -/
lemma three_cycles_edge_disjoint {C : Fin 3 → List V}
    (hnd : (cyclesBag [C 0, C 1, C 2]).Nodup) {i j : Fin 3} (hij : i ≠ j) {e : Sym2 V}
    (hi : e ∈ cycleSteps (C i)) : e ∉ cycleSteps (C j) := by
  have hlist_nd : (cycleSteps (C 0) ++ cycleSteps (C 1) ++ cycleSteps (C 2)).Nodup := by
    have h1 := Multiset.coe_nodup.mp hnd
    simpa [cyclesBag, List.append_assoc] using h1
  rw [List.nodup_append, List.nodup_append] at hlist_nd
  obtain ⟨⟨_, _, h01⟩, _, h01_2⟩ := hlist_nd
  intro hj
  fin_cases i <;> fin_cases j <;> simp_all
  · exact h01 e hi e hj rfl
  · exact h01_2 e (Or.inl hi) e hj rfl
  · exact h01 e hj e hi rfl
  · exact h01_2 e (Or.inr hi) e hj rfl
  · exact h01_2 e (Or.inl hj) e hi rfl
  · exact h01_2 e (Or.inr hj) e hi rfl

lemma three_cycles_nbrs_disjoint {C : Fin 3 → List V}
    (hnd : (cyclesBag [C 0, C 1, C 2]).Nodup) {i j : Fin 3} (hij : i ≠ j) (v : V) :
    Disjoint (cycleNbrs (C i) v) (cycleNbrs (C j) v) := by
  rw [Finset.disjoint_left]
  intro u hui huj
  exact three_cycles_edge_disjoint hnd hij (mem_cycleNbrs_iff.mp hui) (mem_cycleNbrs_iff.mp huj)

/-- Helper: given distinct `i, j, k : Fin 3`, `cyclesBag [C 0, C 1, C 2]` equals the sum of the 3 cycles. -/
lemma cyclesBag_three_perm {C : Fin 3 → List V} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cyclesBag [C 0, C 1, C 2] =
      (↑(cycleSteps (C i)) : Multiset (Sym2 V)) + ↑(cycleSteps (C j)) + ↑(cycleSteps (C k)) := by
  simp only [cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim | ac_rfl

/-- Two-sided extension cover (left-2 / right-1):
    `s(a, z) ∈ C i`, `s(z, y) ∈ C j`, `s(d, v) ∈ C k` with `y, z, v ∉ {a, b, c, d}` pairwise distinct
    covers `bag [a, b, c, d] [C 0, C 1, C 2]` with 4 simple paths! -/
lemma cover_of_left_extension {a b c d : V} {C : Fin 3 → List V}
    (hpatch : Patch [a, b, c, d] [C 0, C 1, C 2])
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z y v : V} (hzW : z ∉ ([a, b, c, d] : List V)) (hyW : y ∉ ([a, b, c, d] : List V))
    (hvW : v ∉ ([a, b, c, d] : List V)) (hzy : z ≠ y) (hzv : z ≠ v) (hyv : y ≠ v)
    (he1 : s(a, z) ∈ cycleSteps (C i)) (he2 : s(z, y) ∈ cycleSteps (C j))
    (he3 : s(d, v) ∈ cycleSteps (C k)) :
    PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4 := by
  have hci : 3 ≤ (C i).length ∧ (C i).Nodup := hpatch.2.2.1.1 (C i) (by fin_cases i <;> simp)
  have hcj : 3 ≤ (C j).length ∧ (C j).Nodup := hpatch.2.2.1.1 (C j) (by fin_cases j <;> simp)
  have hck : 3 ≤ (C k).length ∧ (C k).Nodup := hpatch.2.2.1.1 (C k) (by fin_cases k <;> simp)
  obtain ⟨o1, ho1_len, ho1_nd, _, _, ho1_bag⟩ := open_cycle_at_edge hci.1 hci.2 he1
  obtain ⟨o2, ho2_len, ho2_nd, _, _, ho2_bag⟩ := open_cycle_at_edge hcj.1 hcj.2 he2
  obtain ⟨o3, ho3_len, ho3_nd, _, _, ho3_bag⟩ := open_cycle_at_edge hck.1 hck.2 he3
  let p_ext : List V := [y, z, a, b, c, d, v]
  have hp_nd : p_ext.Nodup := by
    have hw_nd : ([a, b, c, d] : List V).Nodup := hpatch.2.1
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hzW hyW hvW
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hw_nd
    simp only [p_ext, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hzy.symm, hyW.1, hyW.2.1, hyW.2.2.1, hyW.2.2.2, hyv⟩,
      ⟨hzW.1, hzW.2.1, hzW.2.2.1, hzW.2.2.2, hzv⟩,
      ⟨hw_nd.1.1, hw_nd.1.2.1, hw_nd.1.2.2, fun h => hvW.1 h.symm⟩,
      ⟨hw_nd.2.1.1, hw_nd.2.1.2, fun h => hvW.2.1 h.symm⟩,
      ⟨hw_nd.2.2, fun h => hvW.2.2.1 h.symm⟩,
      fun h => hvW.2.2.2 h.symm⟩
  refine ⟨[p_ext, o1, o2, o3], by simp, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨by simp [p_ext], hp_nd⟩
    · exact ⟨by omega, ho1_nd⟩
    · exact ⟨by omega, ho2_nd⟩
    · exact ⟨by omega, ho3_nd⟩
  · rw [bag, cyclesBag_three_perm hij hik hjk, ho1_bag, ho2_bag, ho3_bag]
    ext e
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add,
      p_ext, steps_cons_cons, steps_singleton, ← Multiset.cons_coe, Multiset.coe_nil,
      Sym2.eq_swap (a := y) (b := z), Sym2.eq_swap (a := z) (b := a),
      Multiset.count_cons, Multiset.count_add, Multiset.count_zero]
    omega

/-- Two-sided extension cover (left-1 / right-2):
    `s(d, z) ∈ C i`, `s(z, y) ∈ C j`, `s(a, v) ∈ C k` with `y, z, v ∉ {a, b, c, d}` pairwise distinct
    covers `bag [a, b, c, d] [C 0, C 1, C 2]` with 4 simple paths! -/
lemma cover_of_right_extension {a b c d : V} {C : Fin 3 → List V}
    (hpatch : Patch [a, b, c, d] [C 0, C 1, C 2])
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z y v : V} (hzW : z ∉ ([a, b, c, d] : List V)) (hyW : y ∉ ([a, b, c, d] : List V))
    (hvW : v ∉ ([a, b, c, d] : List V)) (hzy : z ≠ y) (hzv : z ≠ v) (hyv : y ≠ v)
    (he1 : s(d, z) ∈ cycleSteps (C i)) (he2 : s(z, y) ∈ cycleSteps (C j))
    (he3 : s(a, v) ∈ cycleSteps (C k)) :
    PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4 := by
  have hci : 3 ≤ (C i).length ∧ (C i).Nodup := hpatch.2.2.1.1 (C i) (by fin_cases i <;> simp)
  have hcj : 3 ≤ (C j).length ∧ (C j).Nodup := hpatch.2.2.1.1 (C j) (by fin_cases j <;> simp)
  have hck : 3 ≤ (C k).length ∧ (C k).Nodup := hpatch.2.2.1.1 (C k) (by fin_cases k <;> simp)
  obtain ⟨o1, ho1_len, ho1_nd, _, _, ho1_bag⟩ := open_cycle_at_edge hci.1 hci.2 he1
  obtain ⟨o2, ho2_len, ho2_nd, _, _, ho2_bag⟩ := open_cycle_at_edge hcj.1 hcj.2 he2
  obtain ⟨o3, ho3_len, ho3_nd, _, _, ho3_bag⟩ := open_cycle_at_edge hck.1 hck.2 he3
  let p_ext : List V := [v, a, b, c, d, z, y]
  have hp_nd : p_ext.Nodup := by
    have hw_nd : ([a, b, c, d] : List V).Nodup := hpatch.2.1
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hzW hyW hvW
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hw_nd
    simp only [p_ext, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hvW.1, hvW.2.1, hvW.2.2.1, hvW.2.2.2, hzv.symm, hyv.symm⟩,
      ⟨hw_nd.1.1, hw_nd.1.2.1, hw_nd.1.2.2, fun h => hzW.1 h.symm, fun h => hyW.1 h.symm⟩,
      ⟨hw_nd.2.1.1, hw_nd.2.1.2, fun h => hzW.2.1 h.symm, fun h => hyW.2.1 h.symm⟩,
      ⟨hw_nd.2.2, fun h => hzW.2.2.1 h.symm, fun h => hyW.2.2.1 h.symm⟩,
      ⟨fun h => hzW.2.2.2 h.symm, fun h => hyW.2.2.2 h.symm⟩, hzy⟩
  refine ⟨[p_ext, o1, o2, o3], by simp, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨by simp [p_ext], hp_nd⟩
    · exact ⟨by omega, ho1_nd⟩
    · exact ⟨by omega, ho2_nd⟩
    · exact ⟨by omega, ho3_nd⟩
  · rw [bag, cyclesBag_three_perm hij hik hjk, ho1_bag, ho2_bag, ho3_bag]
    ext e
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add,
      p_ext, steps_cons_cons, steps_singleton, ← Multiset.cons_coe, Multiset.coe_nil,
      Sym2.eq_swap (a := v) (b := a), Multiset.count_cons, Multiset.count_add, Multiset.count_zero]
    omega

/-- Helper: in `Fin 3`, given distinct `i ≠ j`, return the unique third colour `k`. -/
def thirdColor (i j : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

lemma thirdColor_ne {i j : Fin 3} (hij : i ≠ j) :
    i ≠ thirdColor i j ∧ j ≠ thirdColor i j := by
  fin_cases i <;> fin_cases j <;> simp_all [thirdColor]

lemma fin3_cases_of_distinct {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin 3) :
    x = i ∨ x = j ∨ x = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases x <;> simp_all

end Helpers

/-! ## Main Theorem: Zero-Computer Three-Colour Incidence Count (`three_color_cover`) -/

section MainCount

variable {V : Type*}

/-- **Section 5.3 Three-Colour Counting Theorem (`BOUND_33_50_COMPLETE.md` §5.3):**
    Given a 4-vertex path `[a, b, c, d]` and 3 edge-disjoint cycles `C 0, C 1, C 2` all containing
    `{a, b, c, d}`, avoiding `ac`, and having no omission split at `a` or `d`, their union
    decomposes into at most `4` simple paths! -/
theorem three_color_cover {a b c d : V} {C : Fin 3 → List V}
    (hpatch : Patch [a, b, c, d] [C 0, C 1, C 2])
    (hmem : ∀ i : Fin 3, a ∈ C i ∧ b ∈ C i ∧ c ∈ C i ∧ d ∈ C i)
    (hno_ac : ∀ i : Fin 3, s(a, c) ∉ cycleSteps (C i))
    (hA_all : ∀ i j : Fin 3, ∀ z, s(a, z) ∈ cycleSteps (C i) → z ∉ ([a, b, c, d] : List V) → z ∈ C j)
    (hD_nonemp : ∀ i j : Fin 3, ∀ z, s(d, z) ∈ cycleSteps (C i) → z ∉ ([a, b, c, d] : List V) →
      (∃ u, s(d, u) ∈ cycleSteps (C j) ∧ u ∉ ([a, b, c, d] : List V)) → z ∈ C j) :
    PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4 := by
  by_contra hno_cov
  -- Extract basic nodup & edge-disjointness facts!
  have hC_valid : ∀ i : Fin 3, 3 ≤ (C i).length ∧ (C i).Nodup := fun i =>
    hpatch.2.2.1.1 (C i) (by fin_cases i <;> simp)
  have hC_disj : (cyclesBag [C 0, C 1, C 2]).Nodup := hpatch.2.2.1.2
  have hw_nd : ([a, b, c, d] : List V).Nodup := hpatch.2.1
  have hab_ne : a ≠ b := by simp [List.nodup_cons] at hw_nd; exact hw_nd.1.1
  have hac_ne : a ≠ c := by simp [List.nodup_cons] at hw_nd; exact hw_nd.1.2.1
  have had_ne : a ≠ d := by simp [List.nodup_cons] at hw_nd; exact hw_nd.1.2.2
  have hbc_ne : b ≠ c := by simp [List.nodup_cons] at hw_nd; exact hw_nd.2.1.1
  have hbd_ne : b ≠ d := by simp [List.nodup_cons] at hw_nd; exact hw_nd.2.1.2
  have hcd_ne : c ≠ d := by simp [List.nodup_cons] at hw_nd; exact hw_nd.2.2
  -- Path edges `ab, bc, cd` cannot occur in any `C i`!
  have hbag_nd : (↑(steps [a, b, c, d]) + cyclesBag [C 0, C 1, C 2]).Nodup := hpatch.2.2.2
  have hno_path_edge : ∀ i : Fin 3, ∀ e ∈ steps [a, b, c, d], e ∉ cycleSteps (C i) := by
    intro i e he hci
    rw [Multiset.nodup_add] at hbag_nd
    have hci_bag : e ∈ cyclesBag [C 0, C 1, C 2] := by
      simp only [cyclesBag, Multiset.mem_coe, List.mem_flatMap]
      exact ⟨C i, by fin_cases i <;> simp, hci⟩
    exact Multiset.disjoint_left.mp hbag_nd.2.2 (Multiset.mem_coe.mpr he) hci_bag
  have hno_ab : ∀ i : Fin 3, s(a, b) ∉ cycleSteps (C i) := fun i => hno_path_edge i _ (by simp [steps])
  have hno_cd : ∀ i : Fin 3, s(c, d) ∉ cycleSteps (C i) := fun i => hno_path_edge i _ (by simp [steps])
  let W : Finset V := {a, b, c, d}
  have mem_W_iff : ∀ u : V, u ∈ W ↔ u ∈ ([a, b, c, d] : List V) := fun u => by simp [W]
  let A : Fin 3 → Finset V := fun i => (cycleNbrs (C i) a) \ W
  let D : Fin 3 → Finset V := fun i => (cycleNbrs (C i) d) \ W
  have hA_disj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (A i) (A j) := fun hij =>
    (three_cycles_nbrs_disjoint hC_disj hij a).mono sdiff_subset sdiff_subset
  have hD_disj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (D i) (D j) := fun hij =>
    (three_cycles_nbrs_disjoint hC_disj hij d).mono sdiff_subset sdiff_subset
  -- Exact cardinality formulas for `A i` and `D i`!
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
    have h2 : (cycleNbrs (C i) d).card = 2 := card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hmem i).2.2.2
    have hinter : cycleNbrs (C i) d ∩ W =
        (if s(a, d) ∈ cycleSteps (C i) then {a} else ∅) ∪
        (if s(b, d) ∈ cycleSteps (C i) then {b} else ∅) := by
      ext u; simp only [mem_inter, mem_cycleNbrs_iff, W, mem_insert, mem_singleton, mem_union]
      constructor
      · rintro ⟨hu, rfl | rfl | rfl | rfl⟩
        · rw [Sym2.eq_swap] at hu; left; simp [hu]
        · rw [Sym2.eq_swap] at hu; right; simp [hu]
        · rw [Sym2.eq_swap] at hu; exact (hno_cd i hu).elim
        · exact (not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hmem i).2.2.2 (mem_cycleNbrs_iff.mpr hu)).elim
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
  -- **Constraint Rules (5) and (6) from `hno_cov`!**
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
  -- **CASE 1: Some `D i0` is EMPTY (`D i0 = ∅`)!**
  by_cases hemp : ∃ i0 : Fin 3, D i0 = ∅
  · obtain ⟨i0, hDi0⟩ := hemp
    -- Both `s(a, d)` and `s(b, d)` MUST belong to `C i0`!
    have hcard0 : (D i0).card = 0 := by simp [hDi0]
    have had0 : s(a, d) ∈ cycleSteps (C i0) := by
      have := hD_card i0; rw [hcard0] at this; by_contra h; simp [h] at this; split_ifs at this
    have hbd0 : s(b, d) ∈ cycleSteps (C i0) := by
      have := hD_card i0; rw [hcard0] at this; by_contra h; simp [h] at this; split_ifs at this
    -- Let `i1, i2` be the other two colours!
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
    -- Every `z ∈ A i1 ∪ A i2` has a colour-`i0` neighbour in `{b, c}`, hence lies in `(cycleNbrs (C i0) b).erase d ∪ cycleNbrs (C i0) c`!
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
          have := Finset.card_erase_le (s := D q) (a := z)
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
          · -- `y = d` would mean `z ∈ D i0 = ∅`!
            have hzDi0 : z ∈ D i0 := mem_sdiff.mpr ⟨mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hy), (mem_sdiff.mp hzp).2⟩
            rw [hDi0] at hzDi0; simp at hzDi0
          · exact Or.inr (Or.inr rfl)
        have h2 : (cycleNbrs (C i0) z).card = 2 := card_cycleNbrs (hC_valid i0).1 (hC_valid i0).2 hzi0
        have hex_bc : ∃ w ∈ cycleNbrs (C i0) z, w = b ∨ w = c := by
          by_contra hno
          push Not at hno
          have hsub_v : cycleNbrs (C i0) z ⊆ {v} := by
            intro y hy
            have hy3 := hnbr_sub hy
            simp only [mem_insert, mem_singleton] at hy3 ⊢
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
      calc ((cycleNbrs (C i0) b).erase d ∪ cycleNbrs (C i0) c).card
          ≤ ((cycleNbrs (C i0) b).erase d).card + (cycleNbrs (C i0) c).card := Finset.card_union_le _ _
        _ = ((cycleNbrs (C i0) b).card - 1) + (cycleNbrs (C i0) c).card := by rw [card_erase_of_mem hd_in_b]
        _ = (2 - 1) + 2 := by
            rw [card_cycleNbrs (hC_valid i0).1 (hC_valid i0).2 (hmem i0).2.1,
              card_cycleNbrs (hC_valid i0).1 (hC_valid i0).2 (hmem i0).2.2.1]
        _ = 3 := rfl
    have hle := card_le_card hsub
    omega
  -- **CASE 2: ALL THREE `D i` ARE NONEMPTY!**
  push Not at hemp
  have hD_pos : ∀ i : Fin 3, (D i).Nonempty := hemp
  have hD_all : ∀ i j : Fin 3, ∀ z ∈ D i, z ∈ C j := fun i j z hz => by
    obtain ⟨u0, hu0⟩ := hD_pos j
    exact hD_nonemp i j z (mem_cycleNbrs_iff.mp (mem_sdiff.mp hz).1)
      ((mem_W_iff z).not.mp (mem_sdiff.mp hz).2)
      ⟨u0, mem_cycleNbrs_iff.mp (mem_sdiff.mp hu0).1, (mem_W_iff u0).not.mp (mem_sdiff.mp hu0).2⟩
  -- Helper: if `z ∈ A i` and `z ∉ D j`, then `(cycleNbrs (C j) z \ {b, c}).card ≤ (if (D k).card = 1 then 1 else 0)`!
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
    · rw [if_pos h1]
      obtain ⟨v, hv⟩ := hD_pos k
      exact (card_le_card (hsub_bc v hv)).trans (by simp)
    · rw [if_neg h1]
      have hge2 : 2 ≤ (D k).card := by have := (hD_pos k).card_pos; omega
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (D k).card)
      have hemp_s : cycleNbrs (C j) z \ ({b, c} : Finset V) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have h1' : y = v1 := mem_singleton.mp (hsub_bc v1 hv1 hy)
        have h2' : y = v2 := mem_singleton.mp (hsub_bc v2 hv2 hy)
        exact hv12 (h1'.symm.trans h2')
      simp [hemp_s]
  -- **Consequence 1A:** If `z ∈ A i` is in neither `D j` nor `D k`, then `(D j).card = 1 ∧ (D k).card = 1`!
  have hconseq1_A : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {z : V}, z ∈ A i → z ∉ D j → z ∉ D k → (D j).card = 1 ∧ (D k).card = 1 := by
    intro i j k hij hik hjk z hzi hnotDj hnotDk
    have hzW : z ∉ ([a, b, c, d] : List V) := (mem_W_iff z).not.mp (mem_sdiff.mp hzi).2
    have haz : s(a, z) ∈ cycleSteps (C i) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hzi).1
    have hcj2 : (cycleNbrs (C j) z).card = 2 := card_cycleNbrs (hC_valid j).1 (hC_valid j).2 (hA_all i j z haz hzW)
    have hck2 : (cycleNbrs (C k) z).card = 2 := card_cycleNbrs (hC_valid k).1 (hC_valid k).2 (hA_all i k z haz hzW)
    have hdisj_jk : Disjoint (cycleNbrs (C j) z) (cycleNbrs (C k) z) := three_cycles_nbrs_disjoint hC_disj hjk z
    have hu4 : (cycleNbrs (C j) z ∪ cycleNbrs (C k) z).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj_jk, hcj2, hck2]
    have hsub_u : cycleNbrs (C j) z ∪ cycleNbrs (C k) z ⊆
        ({b, c} : Finset V) ∪ (cycleNbrs (C j) z \ {b, c}) ∪ (cycleNbrs (C k) z \ {b, c}) := by
      intro y hy
      by_cases hbc : y ∈ ({b, c} : Finset V)
      · exact mem_union_left _ (mem_union_left _ hbc)
      · rcases mem_union.mp hy with hj | hk
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hj, hbc⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hk, hbc⟩)
    have hle_sum : 4 ≤ 2 + (cycleNbrs (C j) z \ {b, c}).card + (cycleNbrs (C k) z \ {b, c}).card := by
      calc 4 = (cycleNbrs (C j) z ∪ cycleNbrs (C k) z).card := hu4.symm
        _ ≤ (({b, c} : Finset V) ∪ (cycleNbrs (C j) z \ {b, c}) ∪ (cycleNbrs (C k) z \ {b, c})).card :=
            card_le_card hsub_u
        _ ≤ (({b, c} : Finset V) ∪ (cycleNbrs (C j) z \ {b, c})).card + (cycleNbrs (C k) z \ {b, c}).card :=
            Finset.card_union_le _ _
        _ ≤ ({b, c} : Finset V).card + (cycleNbrs (C j) z \ {b, c}).card + (cycleNbrs (C k) z \ {b, c}).card := by
            have := Finset.card_union_le ({b, c} : Finset V) (cycleNbrs (C j) z \ {b, c}); omega
        _ = 2 + (cycleNbrs (C j) z \ {b, c}).card + (cycleNbrs (C k) z \ {b, c}).card := by rw [card_pair hbc_ne]
    have h1 := houtside_A hij hik hjk hzi hnotDj hnotDk
    have h2 := houtside_A hik hij hjk.symm hzi hnotDk hnotDj
    split_ifs at h1 h2
    · exact ⟨by assumption, by assumption⟩
    · omega
    · omega
    · omega
  -- **Consequence 1D (symmetric!):** Every `z ∈ D i` belongs to `A j` for some `j ≠ i`!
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
    · rw [if_pos h1]
      obtain ⟨v, hv⟩ := hA_pos k
      exact (card_le_card (hsub_bc v hv)).trans (by simp)
    · rw [if_neg h1]
      have hge2 : 2 ≤ (A k).card := by have := (hA_pos k).card_pos; omega
      obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A k).card)
      have hemp_s : cycleNbrs (C j) z \ ({b, c} : Finset V) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have h1' : y = v1 := mem_singleton.mp (hsub_bc v1 hv1 hy)
        have h2' : y = v2 := mem_singleton.mp (hsub_bc v2 hv2 hy)
        exact hv12 (h1'.symm.trans h2')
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
      · -- Both `z ∉ A j` and `z ∉ A k` force `(A j).card = 1 ∧ (A k).card = 1`, impossible since at most one cycle owns `s(a, d)`!
        have hcj2 : (cycleNbrs (C j) z).card = 2 := card_cycleNbrs (hC_valid j).1 (hC_valid j).2 (hD_all i j z hzi)
        have hck2 : (cycleNbrs (C k) z).card = 2 := card_cycleNbrs (hC_valid k).1 (hC_valid k).2 (hD_all i k z hzi)
        have hdisj_jk : Disjoint (cycleNbrs (C j) z) (cycleNbrs (C k) z) := three_cycles_nbrs_disjoint hC_disj hjk z
        have hu4 : (cycleNbrs (C j) z ∪ cycleNbrs (C k) z).card = 4 := by
          rw [Finset.card_union_of_disjoint hdisj_jk, hcj2, hck2]
        have hsub_u : cycleNbrs (C j) z ∪ cycleNbrs (C k) z ⊆
            ({b, c} : Finset V) ∪ (cycleNbrs (C j) z \ {b, c}) ∪ (cycleNbrs (C k) z \ {b, c}) := by
          intro y hy
          by_cases hbc : y ∈ ({b, c} : Finset V)
          · exact mem_union_left _ (mem_union_left _ hbc)
          · rcases mem_union.mp hy with hj | hk
            · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hj, hbc⟩))
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hk, hbc⟩)
        have hle_sum : 4 ≤ 2 + (cycleNbrs (C j) z \ {b, c}).card + (cycleNbrs (C k) z \ {b, c}).card := by
          calc 4 = (cycleNbrs (C j) z ∪ cycleNbrs (C k) z).card := hu4.symm
            _ ≤ (({b, c} : Finset V) ∪ (cycleNbrs (C j) z \ {b, c}) ∪ (cycleNbrs (C k) z \ {b, c})).card :=
                card_le_card hsub_u
            _ ≤ (({b, c} : Finset V) ∪ (cycleNbrs (C j) z \ {b, c})).card + (cycleNbrs (C k) z \ {b, c}).card :=
                Finset.card_union_le _ _
            _ ≤ ({b, c} : Finset V).card + (cycleNbrs (C j) z \ {b, c}).card + (cycleNbrs (C k) z \ {b, c}).card := by
                have := Finset.card_union_le ({b, c} : Finset V) (cycleNbrs (C j) z \ {b, c}); omega
            _ = 2 + (cycleNbrs (C j) z \ {b, c}).card + (cycleNbrs (C k) z \ {b, c}).card := by rw [card_pair hbc_ne]
        have h1 := houtside_D hij hik hjk hzi hzj hzk
        have h2 := houtside_D hik hij hjk.symm hzi hzk hzj
        have hAj1 : (A j).card = 1 := by split_ifs at h1 h2 <;> omega
        have hAk1 : (A k).card = 1 := by split_ifs at h1 h2 <;> omega
        have had_j : s(a, d) ∈ cycleSteps (C j) := by
          have := hA_card j; rw [hAj1] at this; by_contra h; simp [h] at this
        have had_k : s(a, d) ∈ cycleSteps (C k) := by
          have := hA_card k; rw [hAk1] at this; by_contra h; simp [h] at this
        exact (three_cycles_edge_disjoint hC_disj hjk had_j had_k).elim
  -- **Consequence 2:** If `z ∈ D i ∩ A j` (`i ≠ j`) and `(A j).card = 2`, `(A k).card = 2`,
  -- then `(D k).card = 1` and `∀ u ∈ D k, s(z, u) ∈ cycleSteps (C i)`!
  have hconseq2 : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {z : V}, z ∈ D i → z ∈ A j → (A j).card = 2 → (A k).card = 2 →
      (D k).card = 1 ∧ ∀ u ∈ D k, s(z, u) ∈ cycleSteps (C i) := by
    intro i j k hij hik hjk z hzi hzj hAj2 hAk2
    have hnotAk : z ∉ A k := Finset.disjoint_left.mp (hA_disj hjk) hzj
    -- 1) `cycleNbrs (C j) z ⊆ {a, b, c}` (using 2 distinct vertices of `A k`).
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
    -- 2) `cycleNbrs (C k) z ⊆ {a, b, c, z'}` where `z' ∈ A j \ {z}`.
    have hex_z' : ∃ z' ∈ A j, z' ≠ z := by
      have hpos : 0 < ((A j).erase z).card := by rw [card_erase_of_mem hzj, hAj2]; omega
      obtain ⟨z', hz'⟩ := Finset.card_pos.mp hpos
      exact ⟨z', mem_of_mem_erase hz', (mem_erase.mp hz').1⟩
    obtain ⟨z', hz'Aj, hz'z⟩ := hex_z'
    have hNk_sub : cycleNbrs (C k) z ⊆ {a, b, c, z'} := fun y hy =>
      hrule_D hik hij hjk.symm hzi hz'Aj hz'z (hD_pos k) y hy
    -- 3) Union of disjoint 2-sets `cycleNbrs (C j) z ∪ cycleNbrs (C k) z` has size 4 inside `{a, b, c, z'}` (size ≤ 4),
    -- so it EQUALS `{a, b, c, z'}`! Hence `b` and `c` belong to `cycleNbrs (C j) z ∪ cycleNbrs (C k) z`!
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
        have h4 : ({z'} : Finset V).card = 1 := card_singleton z'
        omega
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
    -- 4) `cycleNbrs (C i) z` has size 2 and contains `d`; let `u0` be its OTHER element!
    have hd_in_i : d ∈ cycleNbrs (C i) z := mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp (mem_sdiff.mp hzi).1)
    have hpos_u0 : 0 < ((cycleNbrs (C i) z).erase d).card := by
      rw [card_erase_of_mem hd_in_i, card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hD_all i i z hzi)]; omega
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hpos_u0
    have hu0_in : u0 ∈ cycleNbrs (C i) z := mem_of_mem_erase hu0
    have hu0_ned : u0 ≠ d := (mem_erase.mp hu0).1
    have hu0_neb : u0 ≠ b := fun h => hb_not_i (h ▸ hu0_in)
    have hu0_nec : u0 ≠ c := fun h => hc_not_i (h ▸ hu0_in)
    -- 5) For EVERY `v ∈ D k`, `no_ext_A` with `(j, i, k)` forces `u0 ∈ {b, c, d, v}`, hence `u0 = v`!
    have hDk_eq : ∀ v ∈ D k, v = u0 := by
      intro v hv
      have hvz : v ≠ z := fun h => Finset.disjoint_left.mp (hD_disj hik) hzi (h ▸ hv)
      have h4 := hrule_A hij.symm hjk hik hzj hv hvz u0 hu0_in
      simp only [mem_insert, mem_singleton] at h4
      rcases h4 with h | h | h | h
      · exact (hu0_neb h).elim
      · exact (hu0_nec h).elim
      · exact (hu0_ned h).elim
      · exact h.symm
    obtain ⟨v0, hv0⟩ := hD_pos k
    have hDk_sing : D k = {u0} := by
      ext v; simp only [mem_singleton]
      exact ⟨hDk_eq v, fun h => h ▸ (hDk_eq v0 hv0 ▸ hv0)⟩
    refine ⟨by rw [hDk_sing, card_singleton], fun u hu => ?_⟩
    rw [hDk_eq u hu]
    exact mem_cycleNbrs_iff.mp hu0_in
  -- **Now exhaust chord ownership (`s(a, d)` and `s(b, d)`) in 3 crisp cases!**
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
    -- Note `s(b, d) ∉ cycleSteps (C i0)` since `(D i0).Nonempty`!
    have hbd_not0 : s(b, d) ∉ cycleSteps (C i0) := by
      intro hbd0
      have h0 := hD_card i0; rw [if_pos had0, if_pos hbd0] at h0
      have hpos := (hD_pos i0).card_pos; omega
    have hD0_1 : (D i0).card = 1 := by rw [hD_card i0, if_pos had0, if_neg hbd_not0]
    by_cases hbd_ex : ∃ j1 : Fin 3, s(b, d) ∈ cycleSteps (C j1)
    · -- **Subcase 2c: `s(a, d)` in `i0`, `s(b, d)` in another colour (`i1` or `i2`, WLOG rename)!**
      obtain ⟨j1, hbd1⟩ := hbd_ex
      have h0j1 : i0 ≠ j1 := fun h => hbd_not0 (h ▸ hbd1)
      obtain ⟨j2, h0j2, hj12⟩ : ∃ j2 : Fin 3, i0 ≠ j2 ∧ j1 ≠ j2 :=
        ⟨thirdColor i0 j1, thirdColor_ne h0j1⟩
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
      -- By `hD_in_A_other`, `z ∈ A j1 ∨ z ∈ A j2`; `z ∈ A j1` would force `(D j2).card = 1`, contradiction!
      have hz_Aj2 : z ∈ A j2 := by
        obtain ⟨r, hri0, hzr⟩ := hD_in_A_other z hz0
        rcases fin3_cases_of_distinct h0j1 h0j2 hj12 r with rfl | rfl | rfl
        · exact (hri0 rfl).elim
        · have ⟨h1, _⟩ := hconseq2 h0j1 h0j2 hj12 hz0 hzr hAj1_2 hAj2_2; omega
        · exact hzr
      -- Consequence 2 on `z ∈ D i0 ∩ A j2` gives `s(z, u) ∈ cycleSteps (C i0)`!
      have hzu_edge : s(z, u) ∈ cycleSteps (C i0) :=
        (hconseq2 h0j2 h0j1 hj12.symm hz0 hz_Aj2 hAj2_2 hAj1_2).2 u hu1
      -- Now show `u ∈ A i0`!
      -- Total `|A i0 ∪ A j1 ∪ A j2| = 5`, total `|D i0 ∪ D j1 ∪ D j2| = 4`, so `∃ w* ∈ A_all \ D_all`.
      let Aall := A i0 ∪ A j1 ∪ A j2
      let Dall := D i0 ∪ D j1 ∪ D j2
      have hAall_5 : Aall.card = 5 := by
        have hd1 : Disjoint (A i0) (A j1) := hA_disj h0j1
        have hd2 : Disjoint (A i0 ∪ A j1) (A j2) :=
          Finset.disjoint_union_left.mpr ⟨hA_disj h0j2, hA_disj hj12⟩
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hA0_1, hAj1_2, hAj2_2]
      have hDall_4 : Dall.card = 4 := by
        have hd1 : Disjoint (D i0) (D j1) := hD_disj h0j1
        have hd2 : Disjoint (D i0 ∪ D j1) (D j2) :=
          Finset.disjoint_union_left.mpr ⟨hD_disj h0j2, hD_disj hj12⟩
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hD0_1, hDj1_1, hDj2_2]
      have hex_extra : ∃ w ∈ Aall, w ∉ Dall := by
        by_contra hsub
        push Not at hsub
        have hle : Aall.card ≤ Dall.card := card_le_card (fun w hw => hsub w hw)
        omega
      obtain ⟨w, hwA, hwNotD⟩ := hex_extra
      have hw_not0 : w ∉ D i0 := fun h => hwNotD (mem_union_left _ (mem_union_left _ h))
      have hw_not1 : w ∉ D j1 := fun h => hwNotD (mem_union_left _ (mem_union_right _ h))
      have hw_not2 : w ∉ D j2 := fun h => hwNotD (mem_union_right _ h)
      -- By `hconseq1_A`, `w` CANNOT be in `A i0` or `A j1` (since `(D j2).card = 2`), so `w ∈ A j2`!
      have hw_Aj2 : w ∈ A j2 := by
        rcases mem_union.mp hwA with hw01 | hw2
        · rcases mem_union.mp hw01 with hw0 | hw1
          · have ⟨_, h1⟩ := hconseq1_A h0j1 h0j2 hj12 hw0 hw_not1 hw_not2; omega
          · have ⟨_, h1⟩ := hconseq1_A h0j1.symm hj12 h0j2 hw1 hw_not0 hw_not2; omega
        · exact hw2
      have hwz : w ≠ z := fun h => hw_not0 (h ▸ hz0)
      have hwu : w ≠ u := fun h => hw_not1 (h ▸ hu1)
      have hAj2_eq : A j2 = {z, w} :=
        (Finset.eq_of_subset_of_card_le (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
          (by rw [card_pair hwz.symm, hAj2_2])).symm
      have hu_not_Aj2 : u ∉ A j2 := by rw [hAj2_eq]; simp [hzu_ne.symm, hwu.symm]
      have hu_Ai0 : u ∈ A i0 := by
        obtain ⟨r, hrj1, hur⟩ := hD_in_A_other u hu1
        rcases fin3_cases_of_distinct h0j1 h0j2 hj12 r with rfl | rfl | rfl
        · exact hur
        · exact (hrj1 rfl).elim
        · exact (hu_not_Aj2 hur).elim
      -- **4-cycle `[a, d, z, u]` in `C i0` contradicts `b ∈ C i0` via `cycle_closed_subset`!**
      have hdz_edge : s(d, z) ∈ cycleSteps (C i0) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hz0).1
      have hau_edge : s(a, u) ∈ cycleSteps (C i0) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hu_Ai0).1
      have hzW : z ∉ W := (mem_sdiff.mp hz0).2
      have huW : u ∉ W := (mem_sdiff.mp hu1).2
      have hclosed : ∀ v ∈ C i0, v ∈ ({a, d, z, u} : Finset V) →
          ∀ y, s(v, y) ∈ cycleSteps (C i0) → y ∈ ({a, d, z, u} : Finset V) := by
        intro v hv hv4 y hvy
        have hy_nbr : y ∈ cycleNbrs (C i0) v := mem_cycleNbrs_iff.mpr hvy
        have h2 : (cycleNbrs (C i0) v).card = 2 := card_cycleNbrs (hC_valid i0).1 (hC_valid i0).2 hv
        have hpair_eq : ∀ p q : V, p ≠ q → s(v, p) ∈ cycleSteps (C i0) → s(v, q) ∈ cycleSteps (C i0) →
            y = p ∨ y = q := by
          intro p q hpq hp hq
          have hsub : ({p, q} : Finset V) ⊆ cycleNbrs (C i0) v := by
            intro t ht; simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl <;> exact mem_cycleNbrs_iff.mpr ‹_›
          have heq : cycleNbrs (C i0) v = {p, q} :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hpq, h2])).symm
          rw [heq] at hy_nbr; simpa using hy_nbr
        simp only [mem_insert, mem_singleton] at hv4 ⊢
        rcases hv4 with rfl | rfl | rfl | rfl
        · rcases hpair_eq d u (fun h => huW (by simp [W, h])) had0 hau_edge with rfl | rfl <;> simp
        · rcases hpair_eq a z (fun h => hzW (by simp [W, h])) (Sym2.eq_swap ▸ had0) hdz_edge with rfl | rfl <;> simp
        · rcases hpair_eq d u (fun h => huW (by simp [W, h])) (Sym2.eq_swap ▸ hdz_edge) hzu_edge with rfl | rfl <;> simp
        · rcases hpair_eq a z (fun h => hzW (by simp [W, h])) (Sym2.eq_swap ▸ hau_edge) (Sym2.eq_swap ▸ hzu_edge) with rfl | rfl <;> simp
      have hb_in_4 : b ∈ ({a, d, z, u} : Finset V) :=
        cycle_closed_subset (hC_valid i0).1 (hC_valid i0).2 (fun v => v ∈ ({a, d, z, u} : Finset V))
          ⟨a, (hmem i0).1, by simp⟩ hclosed b (hmem i0).2.1
      simp only [mem_insert, mem_singleton] at hb_in_4
      rcases hb_in_4 with h | h | h | h
      · exact hab_ne h.symm
      · exact hbd_ne h
      · exact hzW (by simp [W, h])
      · exact huW (by simp [W, h])
    · -- **Subcase 2b (only `s(a, d)` owned, by `i0`):** `(D i1).card = 2`, `(D i2).card = 2`!
      push Not at hbd_ex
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
  · -- **Subcase 2a/2b (NO cycle owns `s(a, d)`):** ALL THREE `(A i).card = 2`!
    push Not at had_ex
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

end MainCount

end
end Gallai
