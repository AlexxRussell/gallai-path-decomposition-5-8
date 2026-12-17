import GallaiBridge
import GallaiRainbowM8
import GallaiShort
import GallaiFiveColor

/-!
# GallaiPacket7: Five-Edge Lemma, 7-Cycle Packet Lemma, and 7-Batching

Proves Sections 5 and 6 of `BOUND_33_50_COMPLETE.md`:
1. `five_edge`: an edge `[u, x]` plus 5 edge-disjoint cycles sharing `x` decomposes into at most `6` paths.
2. `packet7`: `1 ≤ s ≤ 7` edge-disjoint cycles sharing a vertex `x` decompose into at most `s + 1` paths.
3. `batch7`: any `s` edge-disjoint cycles sharing a vertex `x` decompose into at most `s + (s + 6) / 7` paths.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

section Helpers

variable {V : Type*}

private lemma list_perm_flatMap {α β : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → List β) :
    (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons a _ ih => exact List.Perm.append_left (f a) ih
  | swap a b l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right (l.flatMap f)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma cyclesBag_perm {C₁ C₂ : List (List V)} (h : C₁.Perm C₂) :
    cyclesBag C₁ = cyclesBag C₂ :=
  Multiset.coe_eq_coe.mpr (list_perm_flatMap h cycleSteps)

lemma bag_perm {p : List V} {C₁ C₂ : List (List V)} (h : C₁.Perm C₂) :
    bag p C₁ = bag p C₂ := by
  simp only [bag, cyclesBag_perm h]

lemma cyclePatch_perm {C₁ C₂ : List (List V)} (hcp : CyclePatch C₁) (h : C₁.Perm C₂) :
    CyclePatch C₂ :=
  ⟨fun c hc => hcp.1 c (h.mem_iff.mpr hc), by rw [← cyclesBag_perm h]; exact hcp.2⟩

lemma patch_perm {p : List V} {C₁ C₂ : List (List V)} (hp : Patch p C₁) (h : C₁.Perm C₂) :
    Patch p C₂ :=
  ⟨hp.1, hp.2.1, cyclePatch_perm hp.2.2.1 h, by rw [← bag_perm h]; exact hp.2.2.2⟩

lemma common_perm {x : V} {C₁ C₂ : List (List V)} (hcom : Common x C₁) (h : C₁.Perm C₂) :
    Common x C₂ :=
  fun c hc => hcom c (h.mem_iff.mpr hc)

lemma bag_reverse {p : List V} {C : List (List V)} :
    bag p.reverse C = bag p C := by
  simp only [bag, steps_reverse_multiset]

lemma patch_reverse {p : List V} {C : List (List V)} (hp : Patch p C) :
    Patch p.reverse C :=
  ⟨by simpa using hp.1, List.nodup_reverse.mpr hp.2.1, hp.2.2.1,
    by rw [bag_reverse]; exact hp.2.2.2⟩

lemma extract_cycle {C : List (List V)} {S : List V} (hS : S ∈ C) :
    ∃ C' : List (List V), C.Perm (S :: C') ∧ C'.length + 1 = C.length := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hS
  refine ⟨L ++ R, List.perm_middle, by simp; omega⟩

lemma pathCover_mono {B : Multiset (Sym2 V)} {k₁ k₂ : ℕ}
    (h : PathCover B k₁) (hle : k₁ ≤ k₂) : PathCover B k₂ := by
  obtain ⟨Q, hlen, hvalid, hbag⟩ := h
  exact ⟨Q, hlen.trans hle, hvalid, hbag⟩

lemma pathCover_cons {B : Multiset (Sym2 V)} {q : List V} {k : ℕ}
    (hlen : 2 ≤ q.length) (hnd : q.Nodup) (h : PathCover B k) :
    PathCover ((↑(steps q) : Multiset (Sym2 V)) + B) (k + 1) := by
  obtain ⟨Q, hQlen, hQvalid, hQbag⟩ := h
  refine ⟨q :: Q, by simp only [List.length_cons]; omega, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hrQ
    · exact ⟨hlen, hnd⟩
    · exact hQvalid r hrQ
  · simp only [List.flatMap_cons, ← Multiset.coe_add, hQbag]

lemma pathCover_add {B₁ B₂ : Multiset (Sym2 V)} {k₁ k₂ : ℕ}
    (h1 : PathCover B₁ k₁) (h2 : PathCover B₂ k₂) :
    PathCover (B₁ + B₂) (k₁ + k₂) := by
  obtain ⟨Q₁, hlen₁, hval₁, hbag₁⟩ := h1
  obtain ⟨Q₂, hlen₂, hval₂, hbag₂⟩ := h2
  refine ⟨Q₁ ++ Q₂, by simp only [List.length_append]; omega, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · exact hval₁ q hq1
    · exact hval₂ q hq2
  · simp only [List.flatMap_append, ← Multiset.coe_add, hbag₁, hbag₂]

private lemma patch_no_path_edge_in_head {p S : List V} {C' : List (List V)}
    (hpatch : Patch p (S :: C')) {e : Sym2 V} (he : e ∈ steps p) :
    e ∉ cycleSteps S := by
  intro hS
  have hnd := Multiset.nodup_add.mp hpatch.2.2.2
  have hmem : e ∈ cyclesBag (S :: C') := by
    simp only [cyclesBag, List.flatMap_cons, Multiset.mem_coe, List.mem_append]
    exact Or.inl hS
  exact Multiset.disjoint_left.mp hnd.2.2 (Multiset.mem_coe.mpr he) hmem

private lemma cyclePatch_tail {S : List V} {C' : List (List V)}
    (hcp : CyclePatch (S :: C')) : CyclePatch C' := by
  refine ⟨fun c hc => hcp.1 c (List.mem_cons_of_mem S hc), ?_⟩
  have hnd := hcp.2
  simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hnd
  exact (Multiset.nodup_add.mp hnd).2.1

/-- Peel cycle `S` at the head vertex `a` of `a :: r` using outside neighbour `v`. -/
private lemma peel_from_head {a v : V} {r S : List V} {C' : List (List V)} {k : ℕ}
    (hpatch : Patch (a :: r) (S :: C'))
    (hv_not : v ∉ a :: r) (hSav : s(a, v) ∈ cycleSteps S)
    (hnext : Patch (v :: a :: r) C' → PathCover (bag (v :: a :: r) C') k) :
    PathCover (bag (a :: r) (S :: C')) (k + 1) := by
  have hS := hpatch.2.2.1.1 S List.mem_cons_self
  obtain ⟨o, holen, hond, _, _, hobag⟩ := open_cycle_at_edge hS.1 hS.2 hSav
  have hbag_eq : ↑(steps o) + bag (v :: a :: r) C' = bag (a :: r) (S :: C') := by
    simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, steps_cons_cons,
      ← Multiset.cons_coe, hobag, Sym2.eq_swap (a := v) (b := a)]
    simp only [Multiset.cons_add, Multiset.add_cons]
    ac_rfl
  have hpatch' : Patch (v :: a :: r) C' := by
    refine ⟨by simp, List.nodup_cons.mpr ⟨hv_not, hpatch.2.1⟩,
      cyclePatch_tail hpatch.2.2.1, ?_⟩
    have hnd := hpatch.2.2.2
    change (bag (a :: r) (S :: C')).Nodup at hnd
    rw [← hbag_eq] at hnd
    exact (Multiset.nodup_add.mp hnd).2.1
  rw [← hbag_eq]
  exact pathCover_cons (by omega) hond (hnext hpatch')

/-- Omission cut when head `a` of `a :: b :: r` is absent from `S`, while `b ∈ S` has
    outside neighbour `y` on `S`. -/
private lemma omission_from_missing_head {a b y : V} {r S : List V} {C' : List (List V)} {k : ℕ}
    (hpatch : Patch (a :: b :: r) (S :: C'))
    (ha_notS : a ∉ S) (hy_not : y ∉ a :: b :: r) (hSby : s(b, y) ∈ cycleSteps S)
    (hnext : Patch (y :: b :: r) C' → PathCover (bag (y :: b :: r) C') k) :
    PathCover (bag (a :: b :: r) (S :: C')) (k + 1) := by
  have hS := hpatch.2.2.1.1 S List.mem_cons_self
  obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ := open_cycle_at_edge hS.1 hS.2 hSby
  have ha_noto : a ∉ o := fun h => ha_notS ((hom a).mp h)
  have hsteps_ao : steps (a :: o) = s(a, b) :: steps o := by
    cases o with
    | nil => exact (hone rfl).elim
    | cons u t =>
      have hub : u = b := by simpa using hohd
      subst hub
      rfl
  have hbag_eq : ↑(steps (a :: o)) + bag (y :: b :: r) C' = bag (a :: b :: r) (S :: C') := by
    simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, hsteps_ao,
      steps_cons_cons, ← Multiset.cons_coe, hobag, Sym2.eq_swap (a := y) (b := b)]
    simp only [Multiset.cons_add, Multiset.add_cons]
    ac_rfl
  have hpatch' : Patch (y :: b :: r) C' := by
    have hbr_nd : (b :: r).Nodup := (List.nodup_cons.mp hpatch.2.1).2
    have hy_notbr : y ∉ b :: r := fun h => hy_not (List.mem_cons_of_mem a h)
    refine ⟨by simp, List.nodup_cons.mpr ⟨hy_notbr, hbr_nd⟩,
      cyclePatch_tail hpatch.2.2.1, ?_⟩
    have hnd := hpatch.2.2.2
    change (bag (a :: b :: r) (S :: C')).Nodup at hnd
    rw [← hbag_eq] at hnd
    exact (Multiset.nodup_add.mp hnd).2.1
  rw [← hbag_eq]
  exact pathCover_cons (by simp only [List.length_cons]; omega)
    (List.nodup_cons.mpr ⟨ha_noto, hond⟩) (hnext hpatch')

/-- Section 5.2 two-cycle omission split at the head `e` of `e :: r` with 3 cycles `[S, T, U]`. -/
private lemma two_cycle_omission_split {e z q : V} {r S T U : List V}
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
      subst hue
      rfl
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

private lemma perm_three_of_fin3 {C : Fin 3 → List V} {i j k : Fin 3}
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

end Helpers

/-! ## Section 1: Five-Edge Lemma (`BOUND_33_50_COMPLETE.md` §5) -/

section FiveEdge

variable {V : Type*}

/-- Sections 5.2 and 5.3 combined on `[a, b, c, d]` with 3 cycles `[C 0, C 1, C 2]`
    all containing `{a, b, c, d}` and avoiding `s(a, c)`. -/
private theorem three_cycles_four_path {a b c d : V} {C : Fin 3 → List V}
    (hpatch : Patch [a, b, c, d] [C 0, C 1, C 2])
    (hmem : ∀ i : Fin 3, a ∈ C i ∧ b ∈ C i ∧ c ∈ C i ∧ d ∈ C i)
    (hno_ac : ∀ i : Fin 3, s(a, c) ∉ cycleSteps (C i)) :
    PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4 := by
  have hC_valid : ∀ i : Fin 3, 3 ≤ (C i).length ∧ (C i).Nodup := fun i =>
    hpatch.2.2.1.1 (C i) (by fin_cases i <;> simp)
  -- Check if there is an omission split at `a`.
  by_cases hA : ∀ i j : Fin 3, ∀ z, s(a, z) ∈ cycleSteps (C i) →
      z ∉ ([a, b, c, d] : List V) → z ∈ C j
  · -- Check if there is an omission split at `d` (with nonempty outside `d`-neighbours in `C j`).
    by_cases hD : ∀ i j : Fin 3, ∀ z, s(d, z) ∈ cycleSteps (C i) →
        z ∉ ([a, b, c, d] : List V) →
        (∃ u, s(d, u) ∈ cycleSteps (C j) ∧ u ∉ ([a, b, c, d] : List V)) → z ∈ C j
    · exact three_color_cover hpatch hmem hno_ac hA hD
    · -- Omission split at `d` on reversed path `[d, c, b, a]`!
      push Not at hD
      obtain ⟨i, j, z, hdz, hzW, ⟨q, hdq, hqW⟩, hz_notj⟩ := hD
      have hij : i ≠ j := fun h => hz_notj (h ▸ (mem_of_mem_cycleSteps hdz).2)
      let k := thirdColor i j
      obtain ⟨hik, hjk⟩ := thirdColor_ne hij
      have hperm := perm_three_of_fin3 (C := C) hij hik hjk
      have hpatch_rev : Patch [d, c, b, a] [C i, C j, C k] :=
        patch_perm (patch_reverse hpatch) hperm
      have hq_not_rev : q ∉ ([d, c, b, a] : List V) := fun h => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        exact hqW (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; tauto)
      rw [← bag_reverse, bag_perm hperm]
      exact two_cycle_omission_split hpatch_rev hdz hz_notj hdq hq_not_rev fun hpatch5 =>
        single5 hpatch5 ⟨(hmem k).2.2.2, (hmem k).2.2.1, (hmem k).2.1, (hmem k).1⟩
          (Or.inr (by simpa [Sym2.eq_swap] using hno_ac k))
  · -- Omission split at `a`! First show `C j` ALWAYS has an outside neighbour `q` of `a`.
    push Not at hA
    obtain ⟨i, j, z, haz, hzW, hz_notj⟩ := hA
    have hij : i ≠ j := fun h => hz_notj (h ▸ (mem_of_mem_cycleSteps haz).2)
    let k := thirdColor i j
    obtain ⟨hik, hjk⟩ := thirdColor_ne hij
    have hperm := perm_three_of_fin3 (C := C) hij hik hjk
    have hpatch_p : Patch [a, b, c, d] [C i, C j, C k] := patch_perm hpatch hperm
    have hno_ab : s(a, b) ∉ cycleSteps (C j) := by
      have hperm' := perm_three_of_fin3 (C := C) hij.symm hjk hik
      exact patch_no_path_edge_in_head (patch_perm hpatch hperm') (by simp [steps])
    obtain ⟨q1, q2, _, _, hq12, hq1a, hq2a, hqnbr⟩ :=
      cycle_two_nbrs (hC_valid j).1 (hC_valid j).2 (hmem j).1
    have hq1_e : s(a, q1) ∈ cycleSteps (C j) := (hqnbr q1).mpr (Or.inl rfl)
    have hq2_e : s(a, q2) ∈ cycleSteps (C j) := (hqnbr q2).mpr (Or.inr rfl)
    have hex_q : ∃ q, s(a, q) ∈ cycleSteps (C j) ∧ q ∉ ([a, b, c, d] : List V) := by
      by_cases h1 : q1 = d
      · refine ⟨q2, hq2_e, ?_⟩
        intro hmemq2
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmemq2
        rcases hmemq2 with rfl | rfl | rfl | rfl
        · exact hq2a rfl
        · exact hno_ab hq2_e
        · exact hno_ac j hq2_e
        · exact hq12 h1
      · refine ⟨q1, hq1_e, ?_⟩
        intro hmemq1
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmemq1
        rcases hmemq1 with rfl | rfl | rfl | rfl
        · exact hq1a rfl
        · exact hno_ab hq1_e
        · exact hno_ac j hq1_e
        · exact h1 rfl
    obtain ⟨q, haq, hqW⟩ := hex_q
    rw [bag_perm hperm]
    exact two_cycle_omission_split hpatch_p haz hz_notj haq hqW fun hpatch5 =>
      single5 hpatch5 ⟨(hmem k).1, (hmem k).2.1, (hmem k).2.2.1, (hmem k).2.2.2⟩
        (Or.inl (hno_ac k))

/-- **Lemma 5 (`five_edge`, `BOUND_33_50_COMPLETE.md` §5):**
    An edge `[u, x]` together with 5 edge-disjoint cycles sharing `x` decomposes into
    at most `6` simple paths. -/
theorem five_edge {u x : V} {C : List (List V)}
    (hpatch : Patch [u, x] C) (hcom : Common x C) (hlen : C.length = 5) :
    PathCover (bag [u, x] C) 6 := by
  -- Step 1 (`l = 2`): check if some cycle misses `u`.
  by_cases hu_all : ∀ S ∈ C, u ∈ S
  · -- All 5 cycles contain `u` and `x`. Peel the first cycle `S1` at `u`!
    cases C with
    | nil => simp at hlen
    | cons S1 C1 =>
      have hC1len : C1.length = 4 := by simp at hlen; omega
      have hS1 := hpatch.2.2.1.1 S1 List.mem_cons_self
      have huS1 : u ∈ S1 := hu_all S1 List.mem_cons_self
      have hno_ux : s(u, x) ∉ cycleSteps S1 :=
        patch_no_path_edge_in_head hpatch (by simp [steps])
      obtain ⟨v, _, _, _, _, hvu, _, hvnbr⟩ := cycle_two_nbrs hS1.1 hS1.2 huS1
      have huv_e : s(u, v) ∈ cycleSteps S1 := (hvnbr v).mpr (Or.inl rfl)
      have hv_not : v ∉ ([u, x] : List V) := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨hvu, fun h => hno_ux (h ▸ huv_e)⟩
      refine peel_from_head hpatch hv_not huv_e fun hpatch3 => ?_
      have hcom1_x : Common x C1 := fun c hc => hcom c (List.mem_cons_of_mem S1 hc)
      have hcom1_u : Common u C1 := fun c hc => hu_all c (List.mem_cons_of_mem S1 hc)
      -- Step 2 (`l = 3`, `[v, u, x]`, `C1.length = 4`): check if some cycle in `C1` misses `v`.
      by_cases hv_all : ∀ S ∈ C1, v ∈ S
      · -- All 4 cycles in `C1` contain `v, u, x`. Pick `S2` containing `s(v, x)` if one exists!
        obtain ⟨S2, hS2_in, hS2_choice⟩ :
            ∃ S2 ∈ C1, s(v, x) ∈ cycleSteps S2 ∨ ∀ T ∈ C1, s(v, x) ∉ cycleSteps T := by
          by_cases hvx : ∃ S2 ∈ C1, s(v, x) ∈ cycleSteps S2
          · obtain ⟨S2, h1, h2⟩ := hvx; exact ⟨S2, h1, Or.inl h2⟩
          · push Not at hvx
            cases C1 with
            | nil => simp at hC1len
            | cons S2 _ => exact ⟨S2, List.mem_cons_self, Or.inr hvx⟩
        obtain ⟨C2, hperm2, hC2len_eq⟩ := extract_cycle hS2_in
        have hC2len : C2.length = 3 := by omega
        have hpatch3' : Patch [v, u, x] (S2 :: C2) := patch_perm hpatch3 hperm2
        have hS2 := hpatch3'.2.2.1.1 S2 List.mem_cons_self
        have hvS2 : v ∈ S2 := hv_all S2 hS2_in
        have hno_vu : s(v, u) ∉ cycleSteps S2 :=
          patch_no_path_edge_in_head hpatch3' (by simp [steps])
        obtain ⟨w1, w2, _, _, hw12, hw1v, hw2v, hwnbr⟩ := cycle_two_nbrs hS2.1 hS2.2 hvS2
        have hw1_e : s(v, w1) ∈ cycleSteps S2 := (hwnbr w1).mpr (Or.inl rfl)
        have hw2_e : s(v, w2) ∈ cycleSteps S2 := (hwnbr w2).mpr (Or.inr rfl)
        have hex_w : ∃ w, s(v, w) ∈ cycleSteps S2 ∧ w ∉ ([v, u, x] : List V) := by
          by_cases h1 : w1 = x
          · refine ⟨w2, hw2_e, ?_⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
            exact ⟨hw2v, fun h => hno_vu (h ▸ hw2_e), fun h => hw12 (h1.trans h.symm)⟩
          · refine ⟨w1, hw1_e, ?_⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
            exact ⟨hw1v, fun h => hno_vu (h ▸ hw1_e), h1⟩
        obtain ⟨w, hvw_e, hw_not⟩ := hex_w
        have hno_vx_C2 : ∀ T ∈ C2, s(v, x) ∉ cycleSteps T := by
          intro T hT hTvx
          rcases hS2_choice with hS2_vx | hnone
          · have hnd := hpatch3'.2.2.1.2
            simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hnd
            have hmemC2 : s(v, x) ∈ cyclesBag C2 := by
              simp only [cyclesBag, Multiset.mem_coe, List.mem_flatMap]
              exact ⟨T, hT, hTvx⟩
            exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnd).2.2
              (Multiset.mem_coe.mpr hS2_vx) hmemC2
          · exact hnone T (hperm2.mem_iff.mpr (List.mem_cons_of_mem S2 hT)) hTvx
        have hcom2_x : Common x C2 := fun c hc => hcom1_x c (hperm2.mem_iff.mpr (List.mem_cons_of_mem S2 hc))
        have hcom2_u : Common u C2 := fun c hc => hcom1_u c (hperm2.mem_iff.mpr (List.mem_cons_of_mem S2 hc))
        have hcom2_v : Common v C2 := fun c hc => hv_all c (hperm2.mem_iff.mpr (List.mem_cons_of_mem S2 hc))
        rw [bag_perm hperm2]
        refine peel_from_head hpatch3' hw_not hvw_e fun hpatch4 => ?_
        -- Step 3 (`l = 4`, `[w, v, u, x]`, `C2.length = 3`): check if some cycle in `C2` misses `w`.
        by_cases hw_all : ∀ T ∈ C2, w ∈ T
        · -- All 3 cycles contain `w, v, u, x`, and none contains `s(v, x)`!
          -- Reverse to `[x, u, v, w]` and invoke `three_cycles_four_path`!
          match C2 with
          | [T0, T1, T2] =>
            let Cf : Fin 3 → List V := fun i =>
              match i with
              | ⟨0, _⟩ => T0
              | ⟨1, _⟩ => T1
              | ⟨2, _⟩ => T2
            have hCfeq : [Cf 0, Cf 1, Cf 2] = [T0, T1, T2] := rfl
            have hpatch_r : Patch [x, u, v, w] [Cf 0, Cf 1, Cf 2] := by
              simpa [hCfeq] using patch_reverse hpatch4
            have hmem_f : ∀ i : Fin 3, x ∈ Cf i ∧ u ∈ Cf i ∧ v ∈ Cf i ∧ w ∈ Cf i := by
              intro i
              have hi_in : Cf i ∈ [T0, T1, T2] := by rw [← hCfeq]; fin_cases i <;> simp
              exact ⟨hcom2_x _ hi_in, hcom2_u _ hi_in, hcom2_v _ hi_in, hw_all _ hi_in⟩
            have hno_xv : ∀ i : Fin 3, s(x, v) ∉ cycleSteps (Cf i) := by
              intro i
              have hi_in : Cf i ∈ [T0, T1, T2] := by rw [← hCfeq]; fin_cases i <;> simp
              simpa [Sym2.eq_swap] using hno_vx_C2 _ hi_in
            rw [← bag_reverse, ← hCfeq]
            exact three_cycles_four_path hpatch_r hmem_f hno_xv
          | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
            simp at hC2len
        · -- Some `S3 ∈ C2` misses `w`: omission cut at `v` → `[z, v, u, x]` + 2 cycles → `short`!
          push Not at hw_all
          obtain ⟨S3, hS3_in, hw_notS3⟩ := hw_all
          obtain ⟨C3, hperm3, hC3len_eq⟩ := extract_cycle hS3_in
          have hC3len : C3.length = 2 := by omega
          have hpatch4' : Patch [w, v, u, x] (S3 :: C3) := patch_perm hpatch4 hperm3
          have hS3 := hpatch4'.2.2.1.1 S3 List.mem_cons_self
          have hvS3 : v ∈ S3 := hcom2_v S3 hS3_in
          have hno_vu3 : s(v, u) ∉ cycleSteps S3 :=
            patch_no_path_edge_in_head hpatch4' (by simp [steps])
          have hno_vx3 : s(v, x) ∉ cycleSteps S3 := hno_vx_C2 S3 hS3_in
          obtain ⟨z, _, hzS3, _, _, hzv, _, hznbr⟩ := cycle_two_nbrs hS3.1 hS3.2 hvS3
          have hvz_e : s(v, z) ∈ cycleSteps S3 := (hznbr z).mpr (Or.inl rfl)
          have hz_not : z ∉ ([w, v, u, x] : List V) := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
            exact ⟨fun h => hw_notS3 (h ▸ hzS3), hzv,
              fun h => hno_vu3 (h ▸ hvz_e), fun h => hno_vx3 (h ▸ hvz_e)⟩
          rw [bag_perm hperm3]
          refine omission_from_missing_head hpatch4' hw_notS3 hz_not hvz_e fun hpatch_s => ?_
          have hcom3 : Common x C3 := fun c hc => hcom2_x c (hperm3.mem_iff.mpr (List.mem_cons_of_mem S3 hc))
          exact pathCover_mono (short hpatch_s (by simp) hcom3 (by omega) (by simp) (by simp [hC3len])) (by omega)
      · -- Some `S2 ∈ C1` misses `v`: omission cut at `u` → `[y, u, x]` + 3 cycles → `short`!
        push Not at hv_all
        obtain ⟨S2, hS2_in, hv_notS2⟩ := hv_all
        obtain ⟨C2, hperm2, hC2len_eq⟩ := extract_cycle hS2_in
        have hC2len : C2.length = 3 := by omega
        have hpatch3' : Patch [v, u, x] (S2 :: C2) := patch_perm hpatch3 hperm2
        have hS2 := hpatch3'.2.2.1.1 S2 List.mem_cons_self
        have huS2 : u ∈ S2 := hcom1_u S2 hS2_in
        have hno_ux2 : s(u, x) ∉ cycleSteps S2 :=
          patch_no_path_edge_in_head hpatch3' (by simp [steps])
        obtain ⟨y, _, hyS2, _, _, hyu, _, hynbr⟩ := cycle_two_nbrs hS2.1 hS2.2 huS2
        have huy_e : s(u, y) ∈ cycleSteps S2 := (hynbr y).mpr (Or.inl rfl)
        have hy_not : y ∉ ([v, u, x] : List V) := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
          exact ⟨fun h => hv_notS2 (h ▸ hyS2), hyu, fun h => hno_ux2 (h ▸ huy_e)⟩
        rw [bag_perm hperm2]
        refine omission_from_missing_head hpatch3' hv_notS2 hy_not huy_e fun hpatch_s => ?_
        have hcom2 : Common x C2 := fun c hc => hcom1_x c (hperm2.mem_iff.mpr (List.mem_cons_of_mem S2 hc))
        exact pathCover_mono (short hpatch_s (by simp) hcom2 (by omega) (by simp) (by simp [hC2len])) (by omega)
  · -- Some `S1 ∈ C` misses `u`: omission cut at `x` → `[y, x]` + 4 cycles → `short`!
    push Not at hu_all
    obtain ⟨S1, hS1_in, hu_notS1⟩ := hu_all
    obtain ⟨C1, hperm1, hC1len_eq⟩ := extract_cycle hS1_in
    have hC1len : C1.length = 4 := by omega
    have hpatch' : Patch [u, x] (S1 :: C1) := patch_perm hpatch hperm1
    have hS1 := hpatch'.2.2.1.1 S1 List.mem_cons_self
    have hxS1 : x ∈ S1 := hcom S1 hS1_in
    obtain ⟨y, _, hyS1, _, _, hyx, _, hynbr⟩ := cycle_two_nbrs hS1.1 hS1.2 hxS1
    have hxy_e : s(x, y) ∈ cycleSteps S1 := (hynbr y).mpr (Or.inl rfl)
    have hy_not : y ∉ ([u, x] : List V) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨fun h => hu_notS1 (h ▸ hyS1), hyx⟩
    rw [bag_perm hperm1]
    refine omission_from_missing_head hpatch' hu_notS1 hy_not hxy_e fun hpatch_s => ?_
    have hcom1 : Common x C1 := fun c hc => hcom c (hperm1.mem_iff.mpr (List.mem_cons_of_mem S1 hc))
    exact pathCover_mono (short hpatch_s (by simp) hcom1 (by omega) (by simp) (by simp [hC1len])) (by omega)

end FiveEdge

/-! ## Section 2: General 7-Cycle Packet (`packet7`) and 7-Batching (`batch7`) -/

section PacketAndBatch

variable {V : Type*} [Fintype V]

/-- **Lemma 7 (`packet7`, `BOUND_33_50_COMPLETE.md` §6.2):**
    Between `1` and `7` edge-disjoint simple cycles sharing a vertex `x` decompose into
    at most `C.length + 1` simple paths. -/
theorem packet7 {C : List (List V)} {x : V}
    (hcp : CyclePatch C) (hcom : Common x C) (h1 : 1 ≤ C.length) (h7 : C.length ≤ 7) :
    PathCover (cyclesBag C) (C.length + 1) := by
  by_cases h5 : C.length ≤ 5
  · have hpatch : Patch [x] C := by
      refine ⟨by simp, by simp, hcp, ?_⟩
      simpa [bag, steps] using hcp.2
    have hcov := short hpatch (by simp) hcom h1 (by simp) (by simp; omega)
    simpa [bag, steps] using hcov
  · -- `C.length = 6` or `C.length = 7`!
    by_cases heq : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ w : V, w ∈ c₁ ↔ w ∈ c₂
    · exact equal_packet_list hcp h1 (by omega) heq
    · -- Vertex sets are NOT all equal: find `S ∈ C` and `w ∈ S` outside the common intersection `I`!
      have hex_out : ∃ S ∈ C, ∃ w ∈ S, ¬ (∀ R ∈ C, w ∈ R) := by
        push Not at heq
        obtain ⟨c₁, hc₁, c₂, hc₂, w, hne⟩ := heq
        rcases hne with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
        · exact ⟨c₁, hc₁, w, hw1, fun hall => hw2 (hall c₂ hc₂)⟩
        · exact ⟨c₂, hc₂, w, hw2, fun hall => hw1 (hall c₁ hc₁)⟩
      obtain ⟨S, hS_in, w₀, hw₀S, hw₀_out⟩ := hex_out
      -- By contrapositive of `cycle_closed_subset` on `S` with `P := (∀ R ∈ C, · ∈ R)`,
      -- find `v ∈ S ∩ I` and `u ∉ I` with `s(v, u) ∈ cycleSteps S`!
      have hS := hcp.1 S hS_in
      have hex_exit : ∃ v ∈ S, (∀ R ∈ C, v ∈ R) ∧ ∃ u : V, s(v, u) ∈ cycleSteps S ∧ ¬ (∀ R ∈ C, u ∈ R) := by
        by_contra hclosed
        push Not at hclosed
        have hall := cycle_closed_subset hS.1 hS.2 (fun y => ∀ R ∈ C, y ∈ R)
          ⟨x, hcom S hS_in, hcom⟩ hclosed w₀ hw₀S
        exact hw₀_out hall
      obtain ⟨v, _, hv_all, u, hSvu, hu_not_all⟩ := hex_exit
      push Not at hu_not_all
      obtain ⟨T, hT_in, hu_notT⟩ := hu_not_all
      have huS : u ∈ S := (mem_of_mem_cycleSteps hSvu).2
      have hTS : T ≠ S := fun h => hu_notT (h ▸ huS)
      -- Extract `S` and `T` from `C`: `C.Perm (S :: T :: C')`.
      obtain ⟨C1, hperm1, hlen1⟩ := extract_cycle hS_in
      have hT_in1 : T ∈ C1 := by
        rcases List.mem_cons.mp (hperm1.mem_iff.mp hT_in) with rfl | h
        · exact (hTS rfl).elim
        · exact h
      obtain ⟨C', hperm2, hlen2⟩ := extract_cycle hT_in1
      have hperm : C.Perm (S :: T :: C') := hperm1.trans (List.Perm.cons S hperm2)
      have hC'len : C'.length + 2 = C.length := by omega
      have hT := hcp.1 T hT_in
      have hvT : v ∈ T := hv_all T hT_in
      obtain ⟨z, _, hzT, _, _, hzv, _, hznbr⟩ := cycle_two_nbrs hT.1 hT.2 hvT
      have hTvz : s(v, z) ∈ cycleSteps T := (hznbr z).mpr (Or.inl rfl)
      -- Open `S` at `s(v, u)` and `T` at `s(v, z)`!
      obtain ⟨oS, hoSlen, hoSnd, _, _, hoSbag⟩ := open_cycle_at_edge hS.1 hS.2 hSvu
      obtain ⟨oT, hoTlen, hoTnd, hoTm, ⟨hoTne, hoThd, _⟩, hoTbag⟩ := open_cycle_at_edge hT.1 hT.2 hTvz
      have hu_notoT : u ∉ oT := fun h => hu_notT ((hoTm u).mp h)
      have hsteps_uoT : steps (u :: oT) = s(u, v) :: steps oT := by
        cases oT with
        | nil => exact (hoTne rfl).elim
        | cons a t =>
          have hav : a = v := by simpa using hoThd
          subst hav
          rfl
      have hbag_eq : ↑(steps oS) + (↑(steps (u :: oT)) + bag [z, v] C') = cyclesBag C := by
        rw [cyclesBag_perm hperm]
        simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, hsteps_uoT,
          steps_cons_cons, steps_singleton, ← Multiset.cons_coe, Multiset.coe_nil,
          hoSbag, hoTbag, Sym2.eq_swap (a := u) (b := v), Sym2.eq_swap (a := z) (b := v)]
        simp only [Multiset.cons_add, Multiset.add_cons, Multiset.zero_add]
      have hpatch' : Patch [z, v] C' := by
        refine ⟨by simp, by simp [hzv], cyclePatch_tail (cyclePatch_tail (cyclePatch_perm hcp hperm)), ?_⟩
        have hnd := hcp.2
        rw [← hbag_eq] at hnd
        exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnd).2.1).2.1
      have hcom' : Common v C' := fun c hc =>
        hv_all c (hperm.mem_iff.mpr (List.mem_cons_of_mem S (List.mem_cons_of_mem T hc)))
      have hrem : PathCover (bag [z, v] C') (C'.length + 1) := by
        by_cases h6 : C.length = 6
        · have hC'4 : C'.length = 4 := by omega
          exact short hpatch' (by simp) hcom' (by omega) (by simp) (by simp [hC'4])
        · have hC'5 : C'.length = 5 := by omega
          simpa [hC'5] using five_edge hpatch' hcom' hC'5
      have hcov_all : PathCover (cyclesBag C) (C'.length + 1 + 1 + 1) := by
        rw [← hbag_eq]
        exact pathCover_cons (by omega) hoSnd
          (pathCover_cons (by simp only [List.length_cons]; omega)
            (List.nodup_cons.mpr ⟨hu_notoT, hoTnd⟩) hrem)
      exact pathCover_mono hcov_all (by omega)

/-- **7-Batching:** any `s` edge-disjoint cycles sharing a vertex `x` decompose into at most
    `s + (s + 6) / 7` simple paths (zero paths when `s = 0`). -/
theorem batch7 {C : List (List V)} {x : V}
    (hcp : CyclePatch C) (hcom : Common x C) :
    PathCover (cyclesBag C) (C.length + (C.length + 6) / 7) := by
  suffices h : ∀ n : ℕ, ∀ C : List (List V), C.length = n →
      CyclePatch C → Common x C → PathCover (cyclesBag C) (n + (n + 6) / 7) from
    h C.length C rfl hcp hcom
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro C hlen hcp hcom
    by_cases h0 : n = 0
    · subst h0
      cases C with
      | nil => exact ⟨[], by simp, by simp, by simp [cyclesBag]⟩
      | cons _ _ => simp at hlen
    · by_cases h7 : n ≤ 7
      · have hcov := packet7 hcp hcom (by omega) (by omega)
        exact pathCover_mono hcov (by omega)
      · -- Split `C = C.take 7 ++ C.drop 7`!
        let C1 := C.take 7
        let C2 := C.drop 7
        have hsplit : C1 ++ C2 = C := List.take_append_drop 7 C
        have hlen1 : C1.length = 7 := by simp [C1, hlen]; omega
        have hlen2 : C2.length = n - 7 := by simp [C2, hlen]
        have hbag_split : cyclesBag C = cyclesBag C1 + cyclesBag C2 := by
          conv_lhs => rw [← hsplit]
          simp only [cyclesBag, List.flatMap_append, ← Multiset.coe_add]
        have hnd_split : (cyclesBag C1).Nodup ∧ (cyclesBag C2).Nodup := by
          have hnd := hcp.2
          rw [hbag_split] at hnd
          exact ⟨(Multiset.nodup_add.mp hnd).1, (Multiset.nodup_add.mp hnd).2.1⟩
        have hcp1 : CyclePatch C1 :=
          ⟨fun c hc => hcp.1 c (hsplit ▸ List.mem_append_left C2 hc), hnd_split.1⟩
        have hcp2 : CyclePatch C2 :=
          ⟨fun c hc => hcp.1 c (hsplit ▸ List.mem_append_right C1 hc), hnd_split.2⟩
        have hcom1 : Common x C1 :=
          fun c hc => hcom c (hsplit ▸ List.mem_append_left C2 hc)
        have hcom2 : Common x C2 :=
          fun c hc => hcom c (hsplit ▸ List.mem_append_right C1 hc)
        have hcov1 : PathCover (cyclesBag C1) 8 := by
          simpa [hlen1] using packet7 hcp1 hcom1 (by omega) (by omega)
        have hcov2 : PathCover (cyclesBag C2) ((n - 7) + ((n - 7) + 6) / 7) :=
          ih (n - 7) (by omega) C2 hlen2 hcp2 hcom2
        rw [hbag_split]
        exact pathCover_mono (pathCover_add hcov1 hcov2) (by omega)

end PacketAndBatch

end
end Gallai
