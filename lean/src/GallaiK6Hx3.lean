import GallaiBridge
import GallaiRotations
import GallaiShort
import GallaiFiveColor
import GallaiPacket7
import GallaiDK
import Mathlib.Tactic.FinCases

/-!
# GallaiK6Hx3: Zero-Computer Strong-Single5, Path-of-4 Plus Three Cycles, and K6 h_x = 3 Reductions

Formalizes `turbo-opt/K6_HX3_AND_15_23_UPGRADE.md` Lemmas 1, 2, 3 and `BOUND_9_14_PARTIAL.md` L694:
1. `strong_single5`: any size-5 path `p = [a, b, c, d, e]` plus an edge-disjoint cycle `s` meeting `p`
   decomposes into 2 simple paths unless `s` contains all 5 chords `{da, ac, ce, eb, bd}`.
2. `path4_three_cycles`: any 4-vertex path `W = [a, b, c, d]` plus 3 pairwise edge-disjoint cycles
   all containing `c` decomposes into at most 4 simple paths.
3. `restore_odd_nbr_assist`: `k_x = 5, h_x = 3` with nonadjacent odd neighbors `u, v` restores
   from `addEdges (deleteStar G x (nbr G x)) {s(u, v)}` at cost `+1`.
4. `restore_k6_hx3_triangle`: `k_x = 5, h_x = 3` with adjacent odd neighbors `u, v` restores
   from `deleteEdges (deleteStar G x (nbr G x)) {s(u, v)}` at cost `+1`.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Pure List, Multiset, Cycle, and Capacity Helpers -/

section Helpers

variable {V : Type*}

private lemma coe_cons_hx {α : Type*} (a : α) (l : List α) :
    (↑(a :: l) : Multiset α) = {a} + ↑l := by
  rw [← Multiset.cons_coe, Multiset.singleton_add]

private lemma nodup_of_coe_eq_hx {α : Type*} {l1 l2 : List α}
    (hnd : l2.Nodup) (h : (↑l1 : Multiset α) = ↑l2) : l1.Nodup :=
  (Multiset.coe_eq_coe.mp h).nodup_iff.mpr hnd

private lemma mem_iff_of_coe_eq_hx {α : Type*} {l1 l2 : List α}
    (h : (↑l1 : Multiset α) = ↑l2) (x : α) : x ∈ l1 ↔ x ∈ l2 :=
  (Multiset.coe_eq_coe.mp h).mem_iff

private lemma steps_cons_ne_hx (a : V) {t : List V} (ht : t ≠ []) :
    steps (a :: t) = s(a, t.head ht) :: steps t := by
  cases t with
  | nil => exact (ht rfl).elim
  | cons _ _ => rfl

private lemma mem_cycleSteps_of_mem_steps_hx {c : List V} {e : Sym2 V}
    (he : e ∈ steps c) : e ∈ cycleSteps c := by
  cases c with
  | nil => simp at he
  | cons a t =>
    rw [cycleSteps_eq_snoc (List.cons_ne_nil a t)]
    exact List.mem_append_left _ he

private lemma head_ne_getLast_hx {l : List V} (hlen : 2 ≤ l.length) (hnd : l.Nodup) (hne : l ≠ []) :
    l.head hne ≠ l.getLast hne := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      obtain ⟨ha, _⟩ := List.nodup_cons.mp hnd
      rw [List.head_cons, List.getLast_cons (List.cons_ne_nil b r)]
      intro h; exact ha (h ▸ List.getLast_mem (List.cons_ne_nil b r))

private lemma pathCover_pair_hx {p1 p2 : List V} {L : Multiset (Sym2 V)}
    (h1len : 2 ≤ p1.length) (h1nd : p1.Nodup)
    (h2len : 2 ≤ p2.length) (h2nd : p2.Nodup)
    (hbag : (↑(steps p1) : Multiset (Sym2 V)) + ↑(steps p2) = L) :
    PathCover L 2 := by
  refine ⟨[p1, p2], by simp, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨h1len, h1nd⟩
    · exact ⟨h2len, h2nd⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add]
    exact hbag

private lemma pathCover_quad_hx {p1 p2 p3 p4 : List V} {L : Multiset (Sym2 V)}
    (h1len : 2 ≤ p1.length) (h1nd : p1.Nodup)
    (h2len : 2 ≤ p2.length) (h2nd : p2.Nodup)
    (h3len : 2 ≤ p3.length) (h3nd : p3.Nodup)
    (h4len : 2 ≤ p4.length) (h4nd : p4.Nodup)
    (hbag : (↑(steps p1) : Multiset (Sym2 V)) + ↑(steps p2) + ↑(steps p3) + ↑(steps p4) = L) :
    PathCover L 4 := by
  refine ⟨[p1, p2, p3, p4], by simp, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨h1len, h1nd⟩
    · exact ⟨h2len, h2nd⟩
    · exact ⟨h3len, h3nd⟩
    · exact ⟨h4len, h4nd⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add]
    rw [← add_assoc, ← add_assoc]
    exact hbag

private lemma patch_step_not_mem_cycle_hx {p : List V} {C : List (List V)}
    (hp : Patch p C) {c : List V} (hc : c ∈ C) {e : Sym2 V} (he : e ∈ steps p) :
    e ∉ cycleSteps c := by
  intro hec
  have hdisj := (Multiset.nodup_add.mp hp.2.2.2).2.2
  have hmem_bag : e ∈ cyclesBag C := by
    simp only [cyclesBag, Multiset.mem_coe, List.mem_flatMap]
    exact ⟨c, hc, hec⟩
  exact Multiset.disjoint_left.mp hdisj (Multiset.mem_coe.mpr he) hmem_bag

private lemma card_cycleNbrs_le_two {s : List V} (hlen : 3 ≤ s.length) (hnd : s.Nodup) (v : V) :
    (cycleNbrs s v).card ≤ 2 := by
  by_cases hv : v ∈ s
  · exact le_of_eq (card_cycleNbrs hlen hnd hv)
  · have hemp : cycleNbrs s v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hv (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hu)).1
    simp [hemp]

/-- Double-counting incidences between a vertex subset `S` and a pair `{b, c}` inside cycle `s`. -/
private lemma sum_cycleNbrs_inter_pair (s : List V) (S : Finset V) {b c : V} (hbc : b ≠ c) :
    ∑ v ∈ S, (cycleNbrs s v ∩ {b, c}).card =
      (cycleNbrs s b ∩ S).card + (cycleNbrs s c ∩ S).card := by
  have hterm : ∀ v : V, (cycleNbrs s v ∩ ({b, c} : Finset V)).card =
      (if v ∈ cycleNbrs s b then 1 else 0) + (if v ∈ cycleNbrs s c then 1 else 0) := by
    intro v
    have hiff_b : b ∈ cycleNbrs s v ↔ v ∈ cycleNbrs s b := by
      simp only [mem_cycleNbrs_iff, Sym2.eq_swap]
    have hiff_c : c ∈ cycleNbrs s v ↔ v ∈ cycleNbrs s c := by
      simp only [mem_cycleNbrs_iff, Sym2.eq_swap]
    simp only [← hiff_b, ← hiff_c]
    by_cases hb : b ∈ cycleNbrs s v <;> by_cases hc : c ∈ cycleNbrs s v
    · have heq : cycleNbrs s v ∩ {b, c} = {b, c} := by
        ext u; simp only [mem_inter, mem_insert, mem_singleton, and_iff_right_iff_imp]
        rintro (rfl | rfl); exact hb; exact hc
      rw [heq, card_pair hbc]; simp [hb, hc]
    · have heq : cycleNbrs s v ∩ {b, c} = {b} := by
        ext u; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hu, rfl | rfl⟩; rfl; exact (hc hu).elim
        · rintro rfl; exact ⟨hb, Or.inl rfl⟩
      rw [heq, card_singleton]; simp [hb, hc]
    · have heq : cycleNbrs s v ∩ {b, c} = {c} := by
        ext u; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hu, rfl | rfl⟩; exact (hb hu).elim; rfl
        · rintro rfl; exact ⟨hc, Or.inr rfl⟩
      rw [heq, card_singleton]; simp [hb, hc]
    · have heq : cycleNbrs s v ∩ {b, c} = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu; obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
        simp only [mem_insert, mem_singleton] at hu2
        rcases hu2 with rfl | rfl; exact hb hu1; exact hc hu1
      rw [heq, card_empty]; simp [hb, hc]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.card_filter]
    congr 1; ext v; simp [Finset.inter_comm]
  · rw [← Finset.card_filter]
    congr 1; ext v; simp [Finset.inter_comm]

private lemma cycle_third_nbr_eq_hx {c : List V} (hlen : 3 ≤ c.length) (hnd : c.Nodup)
    {v b x a : V} (hb : s(v, b) ∈ cycleSteps c) (hx : s(v, x) ∈ cycleSteps c)
    (ha : s(v, a) ∈ cycleSteps c) (hbx : b ≠ x) (hab : a ≠ b) : a = x := by
  obtain ⟨y, z, _, _, _, _, _, hnbr⟩ := cycle_two_nbrs hlen hnd (mem_of_mem_cycleSteps hb).1
  rcases (hnbr b).mp hb with rfl | rfl <;>
  rcases (hnbr x).mp hx with rfl | rfl <;>
  rcases (hnbr a).mp ha with rfl | rfl <;>
  first | rfl | exact (hbx rfl).elim | exact (hab rfl).elim

private lemma cycle_extend_arc_hx {c w : List V}
    (hlen : 3 ≤ c.length) (hnd : c.Nodup)
    (hwlen : 2 ≤ w.length) (hwnd : w.Nodup)
    (hsteps : ∀ e ∈ steps w, e ∈ cycleSteps c) :
    ∃ X : List V, (w ++ X).Nodup ∧ (∀ u, u ∈ w ++ X ↔ u ∈ c) ∧
      (↑(cycleSteps (w ++ X)) : Multiset (Sym2 V)) = ↑(cycleSteps c) := by
  induction w using List.reverseRecOn with
  | nil => simp at hwlen
  | append_singleton w0 a ih =>
    cases w0 with
    | nil => simp at hwlen
    | cons u rest =>
      cases rest with
      | nil =>
        have hua : s(u, a) ∈ cycleSteps c := hsteps s(u, a) (by simp)
        have hu_mem : u ∈ c := (mem_of_mem_cycleSteps hua).1
        obtain ⟨c', y, z, R, hc'eq, _, hc'nd, hc'mem, hc'bag⟩ := cycle_rotate_to_head hlen hnd hu_mem
        have hmem_iff : ∀ e, e ∈ cycleSteps c' ↔ e ∈ cycleSteps c := fun e => by
          have := iff_of_eq (congrArg (e ∈ ·) hc'bag)
          simpa only [Multiset.mem_coe] using this
        have hc'ne : c' ≠ [] := by rw [hc'eq]; exact List.cons_ne_nil _ _
        have hnd_full : (u :: y :: (R ++ [z])).Nodup := by simpa [hc'eq] using hc'nd
        obtain ⟨hu_not, _⟩ := List.nodup_cons.mp hnd_full
        have hua' : s(u, a) ∈ cycleSteps c' := (hmem_iff _).mpr hua
        rw [cycleSteps_eq_snoc hc'ne] at hua'
        have hhd : c'.head hc'ne = u := by simp [hc'eq]
        have hlst : c'.getLast hc'ne = z := by simp [hc'eq]
        have hst : steps c' = s(u, y) :: steps (y :: (R ++ [z])) := by simp [hc'eq]
        rw [hhd, hlst, hst, List.mem_append, List.mem_cons, List.mem_singleton] at hua'
        rcases hua' with (heq | htail) | heq
        · have hay : a = y := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨huy, _⟩
            · rfl
            · exact (hu_not (huy ▸ List.mem_cons_self)).elim
          subst a
          exact ⟨R ++ [z], by simpa [hc'eq] using hc'nd,
            fun w' => by simpa [hc'eq] using hc'mem w', by simpa [hc'eq] using hc'bag⟩
        · exact (hu_not (mem_of_mem_steps htail).1).elim
        · have haz : a = z := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨huz, _⟩ | ⟨_, rfl⟩
            · exact (hu_not (huz ▸ List.mem_cons_of_mem y
                (List.mem_append_right R List.mem_cons_self))).elim
            · rfl
          subst a
          refine ⟨R.reverse ++ [y], ?_, ?_, ?_⟩
          · refine nodup_of_coe_eq_hx hc'nd ?_
            rw [hc'eq]
            simp only [List.cons_append, List.nil_append, ← Multiset.coe_add,
              Multiset.coe_reverse, coe_cons_hx, Multiset.coe_nil, add_zero]
            ac_rfl
          · intro w'
            have hcoe : (↑([u, z] ++ (R.reverse ++ [y])) : Multiset V) = ↑c' := by
              rw [hc'eq]
              simp only [List.cons_append, List.nil_append, ← Multiset.coe_add,
                Multiset.coe_reverse, coe_cons_hx, Multiset.coe_nil, add_zero]
              ac_rfl
            exact (mem_iff_of_coe_eq_hx hcoe w').trans (hc'mem w')
          · have hrev : c'.reverse = (z :: R.reverse ++ [y]) ++ [u] := by
              rw [hc'eq]; simp [List.append_assoc]
            have hrot := cycleSteps_rotate_multiset (z :: R.reverse ++ [y]) [u]
            rw [← hrev, cycleSteps_reverse_multiset, hc'bag] at hrot
            simpa [List.append_assoc] using hrot
      | cons u2 rest2 =>
        set w0 := u :: u2 :: rest2
        have hw0ne : w0 ≠ [] := List.cons_ne_nil _ _
        have hw0len : 2 ≤ w0.length := by simp [w0]
        have hnd_split := List.nodup_append.mp hwnd
        have hw0nd : w0.Nodup := hnd_split.1
        have ha_not_w0 : a ∉ w0 := fun hmem => hnd_split.2.2 a hmem a List.mem_cons_self rfl
        have hst_snoc : steps (w0 ++ [a]) = steps w0 ++ [s(w0.getLast hw0ne, a)] :=
          steps_snoc hw0ne a
        have hw0steps : ∀ e ∈ steps w0, e ∈ cycleSteps c := fun e he =>
          hsteps e (by rw [hst_snoc]; exact List.mem_append_left _ he)
        have hva : s(w0.getLast hw0ne, a) ∈ cycleSteps c :=
          hsteps _ (by rw [hst_snoc]; exact List.mem_append_right _ List.mem_cons_self)
        obtain ⟨X, hc'nd, hc'mem, hc'bag⟩ := ih hw0len hw0nd hw0steps
        have hmem_iff : ∀ e, e ∈ cycleSteps (w0 ++ X) ↔ e ∈ cycleSteps c := fun e => by
          have := iff_of_eq (congrArg (e ∈ ·) hc'bag)
          simpa only [Multiset.mem_coe] using this
        have hc'len : 3 ≤ (w0 ++ X).length := by
          have hperm : (w0 ++ X).Perm c :=
            (List.perm_ext_iff_of_nodup hc'nd hnd).mpr hc'mem
          rw [hperm.length_eq]; exact hlen
        set v := w0.getLast hw0ne
        let w1 := w0.dropLast
        have hw0eq : w0 = w1 ++ [v] := (List.dropLast_append_getLast hw0ne).symm
        have hw1ne : w1 ≠ [] := by
          intro h; have : w0.length = 1 := by rw [hw0eq, h]; simp
          omega
        set b := w1.getLast hw1ne
        have hbv_step : s(b, v) ∈ steps w0 := by
          rw [hw0eq, steps_snoc hw1ne v]
          exact List.mem_append_right _ List.mem_cons_self
        have hvb_c' : s(v, b) ∈ cycleSteps (w0 ++ X) := by
          rw [Sym2.eq_swap]; exact (hmem_iff _).mpr (hw0steps _ hbv_step)
        have hva_c' : s(v, a) ∈ cycleSteps (w0 ++ X) := (hmem_iff _).mpr hva
        have hb_mem_w0 : b ∈ w0 := by
          rw [hw0eq]; exact List.mem_append_left _ (List.getLast_mem hw1ne)
        have hab : a ≠ b := fun h => ha_not_w0 (h ▸ hb_mem_w0)
        cases X with
        | nil =>
          simp only [List.append_nil] at hc'nd hc'mem hc'bag hc'len hvb_c' hva_c'
          set h0 := w0.head hw0ne
          have hvh0_c' : s(v, h0) ∈ cycleSteps w0 := by
            rw [cycleSteps_eq_snoc hw0ne]
            exact List.mem_append_right _ List.mem_cons_self
          have hw1len : 2 ≤ w1.length := by
            have : w0.length = w1.length + 1 := by rw [hw0eq]; simp
            omega
          have hw1nd : w1.Nodup := (List.nodup_append.mp (hw0eq ▸ hw0nd)).1
          have hh0_eq : h0 = w1.head hw1ne := by
            change w0.head hw0ne = w1.head hw1ne
            conv_lhs => simp only [hw0eq]
            exact List.head_append_of_ne_nil hw1ne
          have hbh0 : b ≠ h0 := by
            rw [hh0_eq]; exact (head_ne_getLast_hx hw1len hw1nd hw1ne).symm
          have hah0 : a = h0 := cycle_third_nbr_eq_hx hc'len hc'nd hvb_c' hvh0_c' hva_c' hbh0 hab
          exact (ha_not_w0 (hah0 ▸ List.head_mem hw0ne)).elim
        | cons x X' =>
          have hvx_c' : s(v, x) ∈ cycleSteps (w0 ++ x :: X') := by
            apply mem_cycleSteps_of_mem_steps_hx
            rw [steps_append_of_ne_nil hw0ne (List.cons_ne_nil x X')]
            exact List.mem_append_right _ List.mem_cons_self
          have hx_not_w0 : x ∉ w0 := fun hmem =>
            (List.nodup_append.mp hc'nd).2.2 x hmem x List.mem_cons_self rfl
          have hbx : b ≠ x := fun h => hx_not_w0 (h ▸ hb_mem_w0)
          have hax : a = x := cycle_third_nbr_eq_hx hc'len hc'nd hvb_c' hvx_c' hva_c' hbx hab
          subst hax
          exact ⟨X', by simpa [List.append_assoc] using hc'nd,
            fun w' => by simpa [List.append_assoc] using hc'mem w',
            by simpa [List.append_assoc] using hc'bag⟩

private lemma first_contact_hx {p c : List V} (hmeet : ∃ v, v ∈ p ∧ v ∈ c) :
    ∃ L v R, p = L ++ v :: R ∧ v ∈ c ∧ ∀ u ∈ L, u ∉ c := by
  induction p with
  | nil => rcases hmeet with ⟨v, hv, _⟩; simp at hv
  | cons a t ih =>
    by_cases ha : a ∈ c
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have hmeet' : ∃ v, v ∈ t ∧ v ∈ c := by
        rcases hmeet with ⟨v, hv, hvc⟩
        rcases List.mem_cons.mp hv with rfl | hvt
        · exact (ha hvc).elim
        · exact ⟨v, hvt, hvc⟩
      obtain ⟨L, v, R, rfl, hvc, hL⟩ := ih hmeet'
      refine ⟨a :: L, v, R, rfl, hvc, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | huL
      · exact ha
      · exact hL u huL

private lemma first_contact_step_hx {L R c : List V} {v y : V}
    (hpnd : (L ++ v :: R).Nodup)
    (hclen : 3 ≤ c.length) (hcnd : c.Nodup)
    (hLdisj : ∀ u ∈ L, u ∉ c)
    (hy_not : y ∉ L ++ v :: R)
    (hvy : s(v, y) ∈ cycleSteps c) :
    ∃ q1 : List V, 2 ≤ q1.length ∧ q1.Nodup ∧
      2 ≤ (y :: v :: R).length ∧ (y :: v :: R).Nodup ∧
      (↑(steps q1) : Multiset (Sym2 V)) + ↑(steps (y :: v :: R)) =
        ↑(steps (L ++ v :: R)) + ↑(cycleSteps c) := by
  obtain ⟨o, holen, hond, homem, ⟨hone, hohd, _⟩, hobag⟩ := open_cycle_at_edge hclen hcnd hvy
  have hLnd : L.Nodup := (List.nodup_append.mp hpnd).1
  have hvRnd : (v :: R).Nodup := (List.nodup_append.mp hpnd).2.1
  have hq1_len : 2 ≤ (L ++ o).length := by rw [List.length_append, holen]; omega
  have hq1_nd : (L ++ o).Nodup := by
    rw [List.nodup_append]
    refine ⟨hLnd, hond, fun u hu w hw heq => ?_⟩
    subst heq; exact hLdisj u hu ((homem u).mp hw)
  have hq2_nd : (y :: v :: R).Nodup :=
    List.nodup_cons.mpr ⟨fun hy => hy_not (List.mem_append_right L hy), hvRnd⟩
  refine ⟨L ++ o, hq1_len, hq1_nd, by simp, hq2_nd, ?_⟩
  cases o with
  | nil => exact (hone rfl).elim
  | cons v0 otail =>
    simp only [List.head_cons] at hohd
    subst v0
    rw [steps_append_cons L v otail, steps_append_cons L v R, steps_cons_cons, hobag]
    rw [Sym2.eq_swap (a := y) (b := v)]
    simp only [← Multiset.coe_add, coe_cons_hx]
    rw [← Multiset.singleton_add]
    ac_rfl

private lemma blocked_first_contact_nbrs_hx {L R c : List V} {v : V}
    (hstep_disj : ∀ e ∈ steps (L ++ v :: R), e ∉ cycleSteps c)
    (hclen : 3 ≤ c.length) (hcnd : c.Nodup)
    (hv : v ∈ c) (hLdisj : ∀ u ∈ L, u ∉ c)
    (hblock : ∀ y, s(v, y) ∈ cycleSteps c → y ∈ L ++ v :: R) :
    ∃ w R' y1 y2, R = w :: R' ∧ y1 ∈ R' ∧ y2 ∈ R' ∧ y1 ≠ y2 ∧
      s(v, y1) ∈ cycleSteps c ∧ s(v, y2) ∈ cycleSteps c := by
  obtain ⟨y1, y2, hy1c, hy2c, hy12, hy1v, hy2v, hnbr⟩ := cycle_two_nbrs hclen hcnd hv
  have hvy1 : s(v, y1) ∈ cycleSteps c := (hnbr y1).mpr (Or.inl rfl)
  have hvy2 : s(v, y2) ∈ cycleSteps c := (hnbr y2).mpr (Or.inr rfl)
  have hy1R : y1 ∈ R := by
    rcases List.mem_append.mp (hblock y1 hvy1) with hL | hvR
    · exact (hLdisj y1 hL hy1c).elim
    · rcases List.mem_cons.mp hvR with rfl | hR
      · exact (hy1v rfl).elim
      · exact hR
  have hy2R : y2 ∈ R := by
    rcases List.mem_append.mp (hblock y2 hvy2) with hL | hvR
    · exact (hLdisj y2 hL hy2c).elim
    · rcases List.mem_cons.mp hvR with rfl | hR
      · exact (hy2v rfl).elim
      · exact hR
  cases R with
  | nil => simp at hy1R
  | cons w R' =>
    have hvw_step : s(v, w) ∈ steps (L ++ v :: w :: R') := by
      rw [steps_append_cons, steps_cons_cons]
      exact List.mem_append_right _ List.mem_cons_self
    have hvw_not : s(v, w) ∉ cycleSteps c := hstep_disj _ hvw_step
    have hy1R' : y1 ∈ R' := by
      rcases List.mem_cons.mp hy1R with rfl | h; exact (hvw_not hvy1).elim; exact h
    have hy2R' : y2 ∈ R' := by
      rcases List.mem_cons.mp hy2R with rfl | h; exact (hvw_not hvy2).elim; exact h
    exact ⟨w, R', y1, y2, rfl, hy1R', hy2R', hy12, hvy1, hvy2⟩

private lemma two_distinct_mem_length_hx {α : Type*} {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) : 2 ≤ l.length := by
  cases l with
  | nil => simp at hx
  | cons a t =>
    cases t with
    | nil =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
      exact (hxy (hx.trans hy.symm)).elim
    | cons _ _ => simp

private lemma perm_three_hx {C : Fin 3 → List V} {i j k : Fin 3}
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

private lemma two_cycle_omission_split_hx {e z q : V} {r S T U : List V}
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

end Helpers

/-! ## Section 2: Lemma 1 (Strong One-Cycle Lemma for Size-5 Paths) -/

section StrongSingle5

variable {V : Type*}

/-- Case 1 of Lemma 1: `a ∉ s`, `e ∈ s`, and `s` contains `[c, e, b, d]`. -/
private lemma strong_single5_case1 {a b c d e : V} {s : List V}
    (hpatch : Patch [a, b, c, d, e] [s]) (ha_not : a ∉ s)
    (hce : s(c, e) ∈ cycleSteps s) (heb : s(e, b) ∈ cycleSteps s)
    (hbd : s(b, d) ∈ cycleSteps s) :
    PathCover (bag [a, b, c, d, e] [s]) 2 := by
  have hslen : 3 ≤ s.length := (hpatch.2.2.1.1 s List.mem_cons_self).1
  have hsnd : s.Nodup := (hpatch.2.2.1.1 s List.mem_cons_self).2
  have hpnd : ([a, b, c, d, e] : List V).Nodup := hpatch.2.1
  have hw_nd : ([c, e, b, d] : List V).Nodup := by
    have hsub : ([b, c, d, e] : List V).Nodup := (List.nodup_cons.mp hpnd).2
    refine nodup_of_coe_eq_hx hsub ?_
    simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
  have hw_steps : ∀ e' ∈ steps [c, e, b, d], e' ∈ cycleSteps s := by
    intro e' he'
    simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he'
    rcases he' with rfl | rfl | rfl; exact hce; exact heb; exact hbd
  obtain ⟨X, hs'nd, hs'mem, hs'bag⟩ := cycle_extend_arc_hx hslen hsnd (by simp) hw_nd hw_steps
  cases X with
  | nil =>
    have hdc : s(d, c) ∈ cycleSteps s := by
      have h1 : s(d, c) ∈ cycleSteps [c, e, b, d] := by
        rw [cycleSteps_eq_snoc (List.cons_ne_nil _ _)]
        exact List.mem_append_right _ List.mem_cons_self
      exact Multiset.mem_coe.mp (hs'bag ▸ Multiset.mem_coe.mpr h1)
    rw [Sym2.eq_swap] at hdc
    exact (patch_step_not_mem_cycle_hx hpatch List.mem_cons_self (by simp) hdc).elim
  | cons f X' =>
    set X := f :: X'
    have hXne : X ≠ [] := List.cons_ne_nil f X'
    have hXrne : X.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hXne
    have hf_not5 : f ∉ ([a, b, c, d, e] : List V) := by
      intro hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      have hfX : f ∈ X := List.mem_cons_self
      have hf_not4 : f ∉ ([c, e, b, d] : List V) := fun h4 =>
        (List.nodup_append.mp hs'nd).2.2 f h4 f hfX rfl
      rcases hf with h | h | h | h | h
      · exact ha_not ((hs'mem _).mp (List.mem_append_right _ (h ▸ hfX)))
      · exact hf_not4 (by rw [h]; simp)
      · exact hf_not4 (by rw [h]; simp)
      · exact hf_not4 (by rw [h]; simp)
      · exact hf_not4 (by rw [h]; simp)
    have hp1_nd : ([a, b, c, e, d, f] : List V).Nodup := by
      have h5 : ([a, b, c, e, d] : List V).Nodup := by
        refine nodup_of_coe_eq_hx hpnd ?_
        simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
      have hsub := List.nodup_append.mpr ⟨h5, List.nodup_singleton f, fun u hu v hv hEq => by
        rw [List.mem_singleton.mp hv] at hEq; subst hEq
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
        exact hf_not5 (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; tauto)⟩
      simpa using hsub
    have hp2_nd : ([e, b, d, c] ++ X.reverse).Nodup := by
      refine nodup_of_coe_eq_hx hs'nd ?_
      simp only [List.cons_append, List.nil_append, Multiset.coe_reverse, coe_cons_hx]
      ac_rfl
    refine pathCover_pair_hx (by simp) hp1_nd (by simp) hp2_nd ?_
    rw [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hs'bag]
    have hst2 : steps ([e, b, d, c] ++ X.reverse) =
        s(e, b) :: s(b, d) :: s(d, c) :: s(c, X.getLast hXne) :: steps X.reverse := by
      simp only [List.cons_append, List.nil_append, steps_cons_cons]
      rw [steps_cons_ne_hx c hXrne, List.head_reverse]
    have hcyc : cycleSteps ([c, e, b, d] ++ X) =
        s(c, e) :: s(e, b) :: s(b, d) :: s(d, f) :: steps X ++ [s(X.getLast hXne, c)] := by
      have hne : [c, e, b, d] ++ X ≠ [] := List.cons_ne_nil _ _
      rw [cycleSteps_eq_snoc hne]
      have hlst : ([c, e, b, d] ++ X).getLast hne = X.getLast hXne :=
        List.getLast_append_of_ne_nil _ hXne
      rw [hlst]; rfl
    rw [hst2, hcyc]
    simp only [← Multiset.coe_add, steps_reverse_multiset, steps_cons_cons, steps_singleton,
      coe_cons_hx, Multiset.coe_nil, add_zero]
    rw [Sym2.eq_swap (a := e) (b := d), Sym2.eq_swap (a := d) (b := c),
      Sym2.eq_swap (a := c) (b := X.getLast hXne)]
    ac_rfl

/-- Case 2a of Lemma 1: `a, e ∈ s`, `b ∉ s`, `s` contains `s(e, a), s(e, c)`. -/
private lemma strong_single5_case2b {a b c d e : V} {s : List V}
    (hpatch : Patch [a, b, c, d, e] [s]) (hb_not : b ∉ s)
    (hea : s(e, a) ∈ cycleSteps s) (hec : s(e, c) ∈ cycleSteps s)
    (ha_other : s(a, c) ∈ cycleSteps s ∨ s(a, d) ∈ cycleSteps s) :
    PathCover (bag [a, b, c, d, e] [s]) 2 := by
  have hslen : 3 ≤ s.length := (hpatch.2.2.1.1 s List.mem_cons_self).1
  have hsnd : s.Nodup := (hpatch.2.2.1.1 s List.mem_cons_self).2
  have hpnd : ([a, b, c, d, e] : List V).Nodup := hpatch.2.1
  rcases ha_other with hac | had
  · -- Triangle `a - e - c - a`: `cycleSteps s = {ae, ec, ca}`!
    have hw_nd : ([a, e, c] : List V).Nodup := by
      have hsub : ([a, c, e] : List V).Nodup :=
        hpnd.sublist (List.Sublist.cons_cons a (List.Sublist.cons b
          (List.Sublist.cons_cons c (List.Sublist.cons d (List.Sublist.refl [e])))))
      refine nodup_of_coe_eq_hx hsub ?_
      simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
    have hw_steps : ∀ e' ∈ steps [a, e, c], e' ∈ cycleSteps s := by
      intro e' he'
      simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he'
      rcases he' with rfl | rfl
      · rw [Sym2.eq_swap]; exact hea
      · exact hec
    obtain ⟨X, hs'nd, _, hs'bag⟩ := cycle_extend_arc_hx hslen hsnd (by simp) hw_nd hw_steps
    have hX_nil : X = [] := by
      cases X with
      | nil => rfl
      | cons f X' =>
        have hcf : s(c, f) ∈ cycleSteps ([a, e, c] ++ f :: X') := by
          apply mem_cycleSteps_of_mem_steps_hx; simp
        have hcf_s : s(c, f) ∈ cycleSteps s := Multiset.mem_coe.mp (hs'bag ▸ Multiset.mem_coe.mpr hcf)
        have hce : s(c, e) ∈ cycleSteps s := Sym2.eq_swap ▸ hec
        have hca : s(c, a) ∈ cycleSteps s := Sym2.eq_swap ▸ hac
        have hne_ea : e ≠ a := fun h => by
          simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hpnd
          exact hpnd.1.2.2.2 h.symm
        have hf_ne_a : f ≠ a := fun h => by
          have hdisj := (List.nodup_append.mp hs'nd).2.2
          exact hdisj a (by simp) f List.mem_cons_self h.symm
        have hf_ne_e : f ≠ e := fun h => by
          have hdisj := (List.nodup_append.mp hs'nd).2.2
          exact hdisj e (by simp) f List.mem_cons_self h.symm
        exact (hf_ne_a (cycle_third_nbr_eq_hx hslen hsnd hce hca hcf_s hne_ea hf_ne_e)).elim
    subst hX_nil
    simp only [List.append_nil] at hs'bag
    have hp1_nd : ([d, c, b, a, e] : List V).Nodup := by
      refine nodup_of_coe_eq_hx hpnd ?_
      simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
    have hp2_nd : ([d, e, c, a] : List V).Nodup := by
      have hsub : ([a, c, d, e] : List V).Nodup :=
        hpnd.sublist (List.Sublist.cons_cons a (List.Sublist.cons b (List.Sublist.refl [c, d, e])))
      refine nodup_of_coe_eq_hx hsub ?_
      simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
    refine pathCover_pair_hx (by simp) hp1_nd (by simp) hp2_nd ?_
    rw [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hs'bag]
    simp only [cycleSteps, List.take, List.cons_append, List.nil_append, steps_cons_cons,
      steps_singleton, coe_cons_hx, Multiset.coe_nil, add_zero]
    rw [Sym2.eq_swap (a := d) (b := c), Sym2.eq_swap (a := c) (b := b),
      Sym2.eq_swap (a := b) (b := a)]
    ac_rfl
  · -- Arc `[d, a, e, c]` extends to `d :: a :: e :: c :: X` with `X` nonempty!
    have hw_nd : ([d, a, e, c] : List V).Nodup := by
      have hsub : ([a, c, d, e] : List V).Nodup :=
        hpnd.sublist (List.Sublist.cons_cons a (List.Sublist.cons b (List.Sublist.refl [c, d, e])))
      refine nodup_of_coe_eq_hx hsub ?_
      simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
    have hw_steps : ∀ e' ∈ steps [d, a, e, c], e' ∈ cycleSteps s := by
      intro e' he'
      simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he'
      rcases he' with rfl | rfl | rfl
      · rw [Sym2.eq_swap]; exact had
      · rw [Sym2.eq_swap]; exact hea
      · exact hec
    obtain ⟨X, hs'nd, hs'mem, hs'bag⟩ := cycle_extend_arc_hx hslen hsnd (by simp) hw_nd hw_steps
    cases X with
    | nil =>
      have hcd : s(c, d) ∈ cycleSteps s := by
        have h1 : s(c, d) ∈ cycleSteps [d, a, e, c] := by
          rw [cycleSteps_eq_snoc (List.cons_ne_nil _ _)]
          exact List.mem_append_right _ List.mem_cons_self
        exact Multiset.mem_coe.mp (hs'bag ▸ Multiset.mem_coe.mpr h1)
      exact (patch_step_not_mem_cycle_hx hpatch List.mem_cons_self (by simp) hcd).elim
    | cons f X' =>
      set X := f :: X'
      have hXne : X ≠ [] := List.cons_ne_nil f X'
      have hf_not5 : f ∉ ([a, b, c, d, e] : List V) := by
        intro hf
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
        have hfX : f ∈ X := List.mem_cons_self
        have hf_not4 : f ∉ ([d, a, e, c] : List V) := fun h4 =>
          (List.nodup_append.mp hs'nd).2.2 f h4 f hfX rfl
        rcases hf with h | h | h | h | h
        · exact hf_not4 (by rw [h]; simp)
        · exact hb_not ((hs'mem _).mp (List.mem_append_right _ (h ▸ hfX)))
        · exact hf_not4 (by rw [h]; simp)
        · exact hf_not4 (by rw [h]; simp)
        · exact hf_not4 (by rw [h]; simp)
      have hp1_nd : ([f, c, b, a, d, e] : List V).Nodup := by
        have h5 : ([c, b, a, d, e] : List V).Nodup := by
          refine nodup_of_coe_eq_hx hpnd ?_
          simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
        refine List.nodup_cons.mpr ⟨fun hf => ?_, h5⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
        exact hf_not5 (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; tauto)
      have hp2_nd : (X ++ [d, c, e, a]).Nodup := by
        refine nodup_of_coe_eq_hx hs'nd ?_
        simp only [List.cons_append, List.nil_append, ← Multiset.coe_add,
          coe_cons_hx, Multiset.coe_nil, add_zero]
        ac_rfl
      refine pathCover_pair_hx (by simp) hp1_nd (by simp) hp2_nd ?_
      rw [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hs'bag]
      have hst2 : steps (X ++ [d, c, e, a]) =
          steps X ++ [s(X.getLast hXne, d), s(d, c), s(c, e), s(e, a)] := by
        rw [steps_append_of_ne_nil hXne (List.cons_ne_nil _ _)]
        simp [steps_cons_cons]
      have hcyc : cycleSteps ([d, a, e, c] ++ X) =
          s(d, a) :: s(a, e) :: s(e, c) :: s(c, f) :: steps X ++ [s(X.getLast hXne, d)] := by
        have hne : [d, a, e, c] ++ X ≠ [] := List.cons_ne_nil _ _
        rw [cycleSteps_eq_snoc hne]
        have hlst : ([d, a, e, c] ++ X).getLast hne = X.getLast hXne :=
          List.getLast_append_of_ne_nil _ hXne
        rw [hlst]; rfl
      rw [hst2, hcyc]
      simp only [← Multiset.coe_add, steps_cons_cons, steps_singleton,
        coe_cons_hx, Multiset.coe_nil, add_zero]
      rw [Sym2.eq_swap (a := f) (b := c), Sym2.eq_swap (a := c) (b := b),
        Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := a) (b := d),
        Sym2.eq_swap (a := d) (b := c), Sym2.eq_swap (a := c) (b := e),
        Sym2.eq_swap (a := e) (b := a)]
      ac_rfl

/-- Case 2b of Lemma 1: `a, b, d, e ∈ s`, `c ∉ s`, `s` contains `[d, a, e, b]`. -/
private lemma strong_single5_case2c {a b c d e : V} {s : List V}
    (hpatch : Patch [a, b, c, d, e] [s]) (hc_not : c ∉ s)
    (hda : s(d, a) ∈ cycleSteps s) (hae : s(a, e) ∈ cycleSteps s)
    (heb : s(e, b) ∈ cycleSteps s) :
    PathCover (bag [a, b, c, d, e] [s]) 2 := by
  have hslen : 3 ≤ s.length := (hpatch.2.2.1.1 s List.mem_cons_self).1
  have hsnd : s.Nodup := (hpatch.2.2.1.1 s List.mem_cons_self).2
  have hpnd : ([a, b, c, d, e] : List V).Nodup := hpatch.2.1
  have hw_nd : ([d, a, e, b] : List V).Nodup := by
    have hsub : ([a, b, d, e] : List V).Nodup :=
      hpnd.sublist (List.Sublist.cons_cons a (List.Sublist.cons_cons b
        (List.Sublist.cons c (List.Sublist.refl [d, e]))))
    refine nodup_of_coe_eq_hx hsub ?_
    simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
  have hw_steps : ∀ e' ∈ steps [d, a, e, b], e' ∈ cycleSteps s := by
    intro e' he'
    simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he'
    rcases he' with rfl | rfl | rfl; exact hda; exact hae; exact heb
  obtain ⟨X, hs'nd, hs'mem, hs'bag⟩ := cycle_extend_arc_hx hslen hsnd (by simp) hw_nd hw_steps
  cases X with
  | nil =>
    simp only [List.append_nil] at hs'bag
    have hp1_nd : ([c, b, a, d, e] : List V).Nodup := by
      refine nodup_of_coe_eq_hx hpnd ?_
      simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
    have hp2_nd : ([c, d, b, e, a] : List V).Nodup := by
      refine nodup_of_coe_eq_hx hpnd ?_
      simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
    refine pathCover_pair_hx (by simp) hp1_nd (by simp) hp2_nd ?_
    rw [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hs'bag]
    simp only [cycleSteps, List.take, List.cons_append, List.nil_append, steps_cons_cons,
      steps_singleton, coe_cons_hx, Multiset.coe_nil, add_zero]
    rw [Sym2.eq_swap (a := c) (b := b), Sym2.eq_swap (a := b) (b := a),
      Sym2.eq_swap (a := a) (b := d), Sym2.eq_swap (a := d) (b := b),
      Sym2.eq_swap (a := b) (b := e), Sym2.eq_swap (a := e) (b := a)]
    ac_rfl
  | cons f X' =>
    set X := f :: X'
    have hXne : X ≠ [] := List.cons_ne_nil f X'
    have hXrne : X.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hXne
    set l := X.getLast hXne
    have hlX : l ∈ X := List.getLast_mem hXne
    have hX_disj : ∀ u ∈ X, u ∉ ([a, b, c, d, e] : List V) := by
      intro u huX hu5
      have hu_not4 : u ∉ ([d, a, e, b] : List V) := fun h4 =>
        (List.nodup_append.mp hs'nd).2.2 u h4 u huX rfl
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu5
      rcases hu5 with h | h | h | h | h
      · exact hu_not4 (by rw [h]; simp)
      · exact hu_not4 (by rw [h]; simp)
      · exact hc_not ((hs'mem _).mp (List.mem_append_right _ (h ▸ huX)))
      · exact hu_not4 (by rw [h]; simp)
      · exact hu_not4 (by rw [h]; simp)
    have hp1_nd : ([l, d, e, b, a] : List V).Nodup := by
      refine List.nodup_cons.mpr ⟨fun hl => ?_, ?_⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
        exact hX_disj l hlX (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; tauto)
      · refine nodup_of_coe_eq_hx hw_nd ?_
        simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
    have hp2_nd : (X.reverse ++ [b, c, d, a, e]).Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr (List.nodup_append.mp hs'nd).2.1, ?_, fun u hu v hv hEq => ?_⟩
      · refine nodup_of_coe_eq_hx hpnd ?_
        simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
      · subst hEq
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        exact hX_disj u (List.mem_reverse.mp hu)
          (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; tauto)
    refine pathCover_pair_hx (by simp) hp1_nd (by simp) hp2_nd ?_
    rw [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hs'bag]
    have hst2 : steps (X.reverse ++ [b, c, d, a, e]) =
        steps X.reverse ++ [s(f, b), s(b, c), s(c, d), s(d, a), s(a, e)] := by
      rw [steps_append_of_ne_nil hXrne (List.cons_ne_nil _ _)]
      have hlst : X.reverse.getLast hXrne = f := by rw [List.getLast_reverse]; rfl
      rw [hlst]; simp [steps_cons_cons]
    have hcyc : cycleSteps ([d, a, e, b] ++ X) =
        s(d, a) :: s(a, e) :: s(e, b) :: s(b, f) :: steps X ++ [s(l, d)] := by
      have hne : [d, a, e, b] ++ X ≠ [] := List.cons_ne_nil _ _
      rw [cycleSteps_eq_snoc hne]
      have hlst : ([d, a, e, b] ++ X).getLast hne = l := List.getLast_append_of_ne_nil _ hXne
      rw [hlst]; rfl
    rw [hst2, hcyc]
    simp only [← Multiset.coe_add, steps_reverse_multiset, steps_cons_cons, steps_singleton,
      coe_cons_hx, Multiset.coe_nil, add_zero]
    rw [Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := f) (b := b)]
    ac_rfl

/-- **Lemma 1 (`K6_HX3_AND_15_23_UPGRADE.md`):**
    Any size-5 simple path `[a, b, c, d, e]` plus an edge-disjoint cycle `s` meeting it
    decomposes into 2 simple paths unless `s` contains all five chords `{da, ac, ce, eb, bd}`. -/
theorem strong_single5 {a b c d e : V} {s : List V}
    (hpatch : Patch [a, b, c, d, e] [s])
    (hmeet : ∃ v, v ∈ ([a, b, c, d, e] : List V) ∧ v ∈ s)
    (hnot_k5 : ¬ (s(d, a) ∈ cycleSteps s ∧ s(a, c) ∈ cycleSteps s ∧
      s(c, e) ∈ cycleSteps s ∧ s(e, b) ∈ cycleSteps s ∧ s(b, d) ∈ cycleSteps s)) :
    PathCover (bag [a, b, c, d, e] [s]) 2 := by
  have hslen : 3 ≤ s.length := (hpatch.2.2.1.1 s List.mem_cons_self).1
  have hsnd : s.Nodup := (hpatch.2.2.1.1 s List.mem_cons_self).2
  have hpnd : ([a, b, c, d, e] : List V).Nodup := hpatch.2.1
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hpnd; tauto
  have hbag_eq : bag [a, b, c, d, e] [s] = ↑(steps [a, b, c, d, e]) + ↑(cycleSteps s) := by
    simp [bag, cyclesBag]
  -- Try first-contact cut from front `[a, b, c, d, e]`.
  obtain ⟨Lf, vf, Rf, hf_eq, hvfs, hLfdisj⟩ := first_contact_hx hmeet
  by_cases hcut1 : ∃ y, s(vf, y) ∈ cycleSteps s ∧ y ∉ ([a, b, c, d, e] : List V)
  · obtain ⟨y, hvy, hy_not⟩ := hcut1
    obtain ⟨q1, hq1l, hq1nd, hq2l, hq2nd, hqbag⟩ :=
      first_contact_step_hx (hf_eq ▸ hpnd) hslen hsnd hLfdisj (hf_eq ▸ hy_not) hvy
    rw [hbag_eq, hf_eq]
    exact pathCover_pair_hx hq1l hq1nd hq2l hq2nd hqbag
  -- Try first-contact cut from back `[e, d, c, b, a]`.
  have hpatch_rev : Patch [e, d, c, b, a] [s] := by
    simpa using patch_reverse hpatch
  have hmeet_rev : ∃ v, v ∈ ([e, d, c, b, a] : List V) ∧ v ∈ s := by
    obtain ⟨v, hv, hvs⟩ := hmeet
    exact ⟨v, by simpa using List.mem_reverse.mpr hv, hvs⟩
  obtain ⟨Lr, vr, Rr, hr_eq, hvrs, hLrdisj⟩ := first_contact_hx hmeet_rev
  by_cases hcut2 : ∃ y, s(vr, y) ∈ cycleSteps s ∧ y ∉ ([e, d, c, b, a] : List V)
  · obtain ⟨y, hvy, hy_not⟩ := hcut2
    obtain ⟨q1, hq1l, hq1nd, hq2l, hq2nd, hqbag⟩ :=
      first_contact_step_hx (hr_eq ▸ hpatch_rev.2.1) hslen hsnd hLrdisj (hr_eq ▸ hy_not) hvy
    have hbag_r : bag [a, b, c, d, e] [s] = ↑(steps (Lr ++ vr :: Rr)) + ↑(cycleSteps s) := by
      rw [← bag_reverse]; simp [bag, cyclesBag, hr_eq]
    rw [hbag_r]
    exact pathCover_pair_hx hq1l hq1nd hq2l hq2nd hqbag
  push Not at hcut1 hcut2
  have hdisj_f : ∀ e' ∈ steps (Lf ++ vf :: Rf), e' ∉ cycleSteps s := fun e' he' =>
    patch_step_not_mem_cycle_hx hpatch List.mem_cons_self (hf_eq ▸ he')
  obtain ⟨wf, Rf', y1, y2, hRf_eq, hy1R', hy2R', hy12, hvfy1, hvfy2⟩ :=
    blocked_first_contact_nbrs_hx hdisj_f hslen hsnd hvfs hLfdisj (fun y hy => hf_eq ▸ hcut1 y hy)
  have hdisj_r : ∀ e' ∈ steps (Lr ++ vr :: Rr), e' ∉ cycleSteps s := fun e' he' =>
    patch_step_not_mem_cycle_hx hpatch_rev List.mem_cons_self (hr_eq ▸ he')
  obtain ⟨wr, Rr', e1, e2, hRr_eq, he1R', he2R', he12, hvre1, hvre2⟩ :=
    blocked_first_contact_nbrs_hx hdisj_r hslen hsnd hvrs hLrdisj (fun y hy => hr_eq ▸ hcut2 y hy)
  have hRf'len : 2 ≤ Rf'.length := two_distinct_mem_length_hx hy1R' hy2R' hy12
  have hRr'len : 2 ≤ Rr'.length := two_distinct_mem_length_hx he1R' he2R' he12
  -- Determine front contact: either `a ∈ s` (`Lf = [], vf = a, Rf' = [c, d, e]`) or `a ∉ s` (`Lf = [a], vf = b, Rf' = [d, e]`).
  have hfront : (a ∈ s ∧ vf = a ∧ Rf' = [c, d, e]) ∨ (a ∉ s ∧ vf = b ∧ Rf' = [d, e]) := by
    cases Lf with
    | nil =>
      rw [hRf_eq] at hf_eq; simp only [List.nil_append, List.cons.injEq] at hf_eq
      exact Or.inl ⟨hf_eq.1 ▸ hvfs, hf_eq.1.symm, hf_eq.2.2.symm⟩
    | cons l1 Lf' =>
      cases Lf' with
      | nil =>
        rw [hRf_eq] at hf_eq
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hf_eq
        exact Or.inr ⟨hf_eq.1 ▸ hLfdisj l1 List.mem_cons_self, hf_eq.2.1.symm, hf_eq.2.2.2.symm⟩
      | cons _ _ =>
        have hlen := congrArg List.length hf_eq
        rw [hRf_eq] at hlen; simp at hlen; omega
  -- Determine back contact symmetrically.
  have hback : (e ∈ s ∧ vr = e ∧ Rr' = [c, b, a]) ∨ (e ∉ s ∧ vr = d ∧ Rr' = [b, a]) := by
    cases Lr with
    | nil =>
      rw [hRr_eq] at hr_eq; simp only [List.nil_append, List.cons.injEq] at hr_eq
      exact Or.inl ⟨hr_eq.1 ▸ hvrs, hr_eq.1.symm, hr_eq.2.2.symm⟩
    | cons l1 Lr' =>
      cases Lr' with
      | nil =>
        rw [hRr_eq] at hr_eq
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr_eq
        exact Or.inr ⟨hr_eq.1 ▸ hLrdisj l1 List.mem_cons_self, hr_eq.2.1.symm, hr_eq.2.2.2.symm⟩
      | cons _ _ =>
        have hlen := congrArg List.length hr_eq
        rw [hRr_eq] at hlen; simp at hlen; omega
  rcases hfront with ⟨ha_in, hvf_a, hRf_cde⟩ | ⟨ha_not, hvf_b, hRf_de⟩
  · subst vf; subst Rf'
    rcases hback with ⟨he_in, hvr_e, hRr_cba⟩ | ⟨he_not, hvr_d, hRr_ba⟩
    · subst vr; subst Rr'
      -- Both `a, e ∈ s`! Check if any of `b, c, d` misses `s`.
      by_cases hb_in : b ∈ s
      · by_cases hd_in : d ∈ s
        · by_cases hc_in : c ∈ s
          · -- All five `{a, b, c, d, e} ⊆ s`: use `Gallai.single5` forward & reversed!
            by_cases hmiss1 : s(b, d) ∉ cycleSteps s ∨ s(c, e) ∉ cycleSteps s
            · exact single5 hpatch ⟨hb_in, hc_in, hd_in, he_in⟩ hmiss1
            · push Not at hmiss1
              by_cases hac : s(a, c) ∈ cycleSteps s
              · -- Now `bd, ce, ac ∈ cycleSteps s`! Check `s(a, e)`.
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy1R' hy2R' he1R' he2R'
                by_cases hae : s(a, e) ∈ cycleSteps s
                · -- Closed triangle `{a, c, e}` omits `b ∈ s`!
                  have hclosed : ∀ u ∈ s, (u = a ∨ u = e ∨ u = c) →
                      ∀ z, s(u, z) ∈ cycleSteps s → z = a ∨ z = e ∨ z = c := by
                    intro u _ hu z huz
                    rcases hu with rfl | rfl | rfl
                    · by_cases hze : z = e
                      · exact Or.inr (Or.inl hze)
                      · exact Or.inr (Or.inr (cycle_third_nbr_eq_hx hslen hsnd hae hac huz hne.2.2.2.2.2.2.2.2.1.symm hze))
                    · by_cases hza : z = a
                      · exact Or.inl hza
                      · exact Or.inr (Or.inr (cycle_third_nbr_eq_hx hslen hsnd
                          (Sym2.eq_swap ▸ hae) (Sym2.eq_swap ▸ hmiss1.2) huz hne.2.1 hza))
                    · by_cases hza : z = a
                      · exact Or.inl hza
                      · exact Or.inr (Or.inl (cycle_third_nbr_eq_hx hslen hsnd
                          (Sym2.eq_swap ▸ hac) hmiss1.2 huz hne.2.2.2.1 hza))
                  have hb3 := cycle_closed_subset hslen hsnd (fun u => u = a ∨ u = e ∨ u = c)
                    ⟨a, ha_in, Or.inl rfl⟩ hclosed b hb_in
                  rcases hb3 with h | h | h
                  · exact (hne.1 h.symm).elim
                  · exact (hne.2.2.2.2.2.2.1 h).elim
                  · exact (hne.2.2.2.2.1 h).elim
                · -- `s(a, e) ∉ cycleSteps s` forces `s(a, d)` and `s(e, b)`, contradicting `hnot_k5`!
                  have had : s(d, a) ∈ cycleSteps s := by
                    rw [Sym2.eq_swap]
                    rcases hy1R' with rfl | rfl | rfl
                    · rcases hy2R' with rfl | rfl | rfl
                      · exact (hy12 rfl).elim
                      · exact hvfy2
                      · exact (hae hvfy2).elim
                    · exact hvfy1
                    · exact (hae hvfy1).elim
                  have heb : s(e, b) ∈ cycleSteps s := by
                    rcases he1R' with rfl | rfl | rfl
                    · rcases he2R' with rfl | rfl | rfl
                      · exact (he12 rfl).elim
                      · exact hvre2
                      · exact (hae (Sym2.eq_swap ▸ hvre2)).elim
                    · exact hvre1
                    · exact (hae (Sym2.eq_swap ▸ hvre1)).elim
                  exact (hnot_k5 ⟨had, hac, hmiss1.2, heb, hmiss1.1⟩).elim
              · -- `s(a, c) ∉ cycleSteps s`: reverse path and call `Gallai.single5`!
                rw [← bag_reverse]
                simpa using single5 hpatch_rev ⟨hd_in, hc_in, hb_in, ha_in⟩
                  (Or.inr (by rw [Sym2.eq_swap]; exact hac))
          · -- `c ∉ s`: Case 2b (`[d, a, e, b]`).
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy1R' hy2R' he1R' he2R'
            have ha_de : s(a, d) ∈ cycleSteps s ∧ s(a, e) ∈ cycleSteps s := by
              rcases hy1R' with rfl | rfl | rfl
              · exact (hc_in (mem_of_mem_cycleSteps hvfy1).2).elim
              · rcases hy2R' with rfl | rfl | rfl
                · exact (hc_in (mem_of_mem_cycleSteps hvfy2).2).elim
                · exact (hy12 rfl).elim
                · exact ⟨hvfy1, hvfy2⟩
              · rcases hy2R' with rfl | rfl | rfl
                · exact (hc_in (mem_of_mem_cycleSteps hvfy2).2).elim
                · exact ⟨hvfy2, hvfy1⟩
                · exact (hy12 rfl).elim
            have heb : s(e, b) ∈ cycleSteps s := by
              rcases he1R' with rfl | rfl | rfl
              · exact (hc_in (mem_of_mem_cycleSteps hvre1).2).elim
              · exact hvre1
              · rcases he2R' with rfl | rfl | rfl
                · exact (hc_in (mem_of_mem_cycleSteps hvre2).2).elim
                · exact hvre2
                · exact (he12 rfl).elim
            exact strong_single5_case2c hpatch hc_in (Sym2.eq_swap ▸ ha_de.1) ha_de.2 heb
        · -- `d ∉ s`: reverse path to reduce to `b ∉ s`!
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy1R' hy2R' he1R' he2R'
          have ha_ce : s(a, c) ∈ cycleSteps s ∧ s(a, e) ∈ cycleSteps s := by
            rcases hy1R' with rfl | rfl | rfl
            · rcases hy2R' with rfl | rfl | rfl
              · exact (hy12 rfl).elim
              · exact (hd_in (mem_of_mem_cycleSteps hvfy2).2).elim
              · exact ⟨hvfy1, hvfy2⟩
            · exact (hd_in (mem_of_mem_cycleSteps hvfy1).2).elim
            · rcases hy2R' with rfl | rfl | rfl
              · exact ⟨hvfy2, hvfy1⟩
              · exact (hd_in (mem_of_mem_cycleSteps hvfy2).2).elim
              · exact (hy12 rfl).elim
          have he_other : s(e, c) ∈ cycleSteps s ∨ s(e, b) ∈ cycleSteps s := by
            rcases he1R' with rfl | rfl | rfl
            · exact Or.inl hvre1
            · exact Or.inr hvre1
            · rcases he2R' with rfl | rfl | rfl
              · exact Or.inl hvre2
              · exact Or.inr hvre2
              · exact (he12 rfl).elim
          rw [← bag_reverse]
          simpa using strong_single5_case2b hpatch_rev hd_in ha_ce.2 ha_ce.1 he_other
      · -- `b ∉ s`: Case 2a directly!
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy1R' hy2R' he1R' he2R'
        have he_ac : s(e, a) ∈ cycleSteps s ∧ s(e, c) ∈ cycleSteps s := by
          rcases he1R' with rfl | rfl | rfl
          · rcases he2R' with rfl | rfl | rfl
            · exact (he12 rfl).elim
            · exact (hb_in (mem_of_mem_cycleSteps hvre2).2).elim
            · exact ⟨hvre2, hvre1⟩
          · exact (hb_in (mem_of_mem_cycleSteps hvre1).2).elim
          · rcases he2R' with rfl | rfl | rfl
            · exact ⟨hvre1, hvre2⟩
            · exact (hb_in (mem_of_mem_cycleSteps hvre2).2).elim
            · exact (he12 rfl).elim
        have ha_other : s(a, c) ∈ cycleSteps s ∨ s(a, d) ∈ cycleSteps s := by
          rcases hy1R' with rfl | rfl | rfl
          · exact Or.inl hvfy1
          · exact Or.inr hvfy1
          · rcases hy2R' with rfl | rfl | rfl
            · exact Or.inl hvfy2
            · exact Or.inr hvfy2
            · exact (hy12 rfl).elim
        exact strong_single5_case2b hpatch hb_in he_ac.1 he_ac.2 ha_other
    · -- `a ∈ s`, `e ∉ s`: reverse path and apply Case 1!
      subst vr; subst Rr'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy1R' hy2R' he1R' he2R'
      have hd_ba : s(d, b) ∈ cycleSteps s ∧ s(d, a) ∈ cycleSteps s := by
        rcases he1R' with rfl | rfl <;> rcases he2R' with rfl | rfl
        · exact (he12 rfl).elim
        · exact ⟨hvre1, hvre2⟩
        · exact ⟨hvre2, hvre1⟩
        · exact (he12 rfl).elim
      have hac : s(c, a) ∈ cycleSteps s := by
        rw [Sym2.eq_swap]
        rcases hy1R' with rfl | rfl | rfl
        · exact hvfy1
        · rcases hy2R' with rfl | rfl | rfl
          · exact hvfy2
          · exact (hy12 rfl).elim
          · exact (he_not (mem_of_mem_cycleSteps hvfy2).2).elim
        · exact (he_not (mem_of_mem_cycleSteps hvfy1).2).elim
      rw [← bag_reverse]
      simpa using strong_single5_case1 hpatch_rev he_not hac (Sym2.eq_swap ▸ hd_ba.2) hd_ba.1
  · -- `a ∉ s`: forces `e ∈ s` and Case 1 directly!
    subst vf; subst Rf'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy1R' hy2R'
    have hb_de : s(b, d) ∈ cycleSteps s ∧ s(b, e) ∈ cycleSteps s := by
      rcases hy1R' with rfl | rfl <;> rcases hy2R' with rfl | rfl
      · exact (hy12 rfl).elim
      · exact ⟨hvfy1, hvfy2⟩
      · exact ⟨hvfy2, hvfy1⟩
      · exact (hy12 rfl).elim
    have he_in : e ∈ s := (mem_of_mem_cycleSteps hb_de.2).2
    rcases hback with ⟨_, hvr_e, hRr_cba⟩ | ⟨he_not, _, _⟩
    · subst vr; subst Rr'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he1R' he2R'
      have hec : s(c, e) ∈ cycleSteps s := by
        rw [Sym2.eq_swap]
        rcases he1R' with rfl | rfl | rfl
        · exact hvre1
        · rcases he2R' with rfl | rfl | rfl
          · exact hvre2
          · exact (he12 rfl).elim
          · exact (ha_not (mem_of_mem_cycleSteps hvre2).2).elim
        · exact (ha_not (mem_of_mem_cycleSteps hvre1).2).elim
      exact strong_single5_case1 hpatch ha_not hec (Sym2.eq_swap ▸ hb_de.2) hb_de.1
    · exact (he_not he_in).elim

/-- Corollary of Lemma 1 for left extension `u :: [a, b, c, d]` when `s` does not contain all 3 chords. -/
lemma strong_single5_of_missing_chord_left {u a b c d : V} {s : List V}
    (hpatch : Patch [u, a, b, c, d] [s]) (ha : a ∈ s)
    (hnot3 : ¬ (s(a, c) ∈ cycleSteps s ∧ s(b, d) ∈ cycleSteps s ∧ s(a, d) ∈ cycleSteps s)) :
    PathCover (bag [u, a, b, c, d] [s]) 2 :=
  strong_single5 hpatch ⟨a, by simp, ha⟩ fun h5 =>
    hnot3 ⟨h5.2.2.2.2, h5.2.2.1, Sym2.eq_swap ▸ h5.2.2.2.1⟩

/-- Corollary of Lemma 1 for right extension `u :: [d, c, b, a]` when `s` does not contain all 3 chords. -/
lemma strong_single5_of_missing_chord_right {u a b c d : V} {s : List V}
    (hpatch : Patch [u, d, c, b, a] [s]) (ha : a ∈ s)
    (hnot3 : ¬ (s(a, c) ∈ cycleSteps s ∧ s(b, d) ∈ cycleSteps s ∧ s(a, d) ∈ cycleSteps s)) :
    PathCover (bag [u, d, c, b, a] [s]) 2 :=
  strong_single5 hpatch ⟨a, by simp, ha⟩ fun h5 =>
    hnot3 ⟨Sym2.eq_swap ▸ h5.2.2.1, Sym2.eq_swap ▸ h5.2.2.2.2, h5.2.2.2.1⟩

/-- Corollary of Lemma 1 for a size-5 path `[a, b, c, d, e]` when the middle chord `bd` is absent. -/
theorem strong_single5_mid_absent {a b c d e : V} {s : List V}
    (hpatch : Patch [a, b, c, d, e] [s]) (hc : c ∈ s) (hno_bd : s(b, d) ∉ cycleSteps s) :
    PathCover (bag [a, b, c, d, e] [s]) 2 :=
  strong_single5 hpatch ⟨c, by simp, hc⟩ fun h5 => hno_bd h5.2.2.2.2

end StrongSingle5

/-! ## Section 3: Lemma 2 (Path-of-4 Plus Three Cycles Lemma) -/

section Path4ThreeCycles

variable {V : Type*}

/-- Upgraded `three_color_cover` requiring only `a ∈ C i ∧ d ∈ C i ∧ (b ∈ C i ∨ c ∈ C i)`. -/
private theorem three_color_cover_acd {a b c d : V} {C : Fin 3 → List V}
    (hpatch : Patch [a, b, c, d] [C 0, C 1, C 2])
    (hmem : ∀ i : Fin 3, a ∈ C i ∧ d ∈ C i ∧ (b ∈ C i ∨ c ∈ C i))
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
  have hac_ne : a ≠ c := by simp [List.nodup_cons] at hw_nd; exact hw_nd.1.2.1
  have hbc_ne : b ≠ c := by simp [List.nodup_cons] at hw_nd; exact hw_nd.2.1.1
  have hbd_ne : b ≠ d := by simp [List.nodup_cons] at hw_nd; exact hw_nd.2.1.2
  have hcd_ne : c ≠ d := by simp [List.nodup_cons] at hw_nd; exact hw_nd.2.2
  have hno_ab : ∀ i : Fin 3, s(a, b) ∉ cycleSteps (C i) := fun i =>
    patch_step_not_mem_cycle_hx hpatch (by fin_cases i <;> simp) (by simp [steps])
  have hno_cd : ∀ i : Fin 3, s(c, d) ∉ cycleSteps (C i) := fun i =>
    patch_step_not_mem_cycle_hx hpatch (by fin_cases i <;> simp) (by simp [steps])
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
    have h2 : (cycleNbrs (C i) d).card = 2 := card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hmem i).2.1
    have hinter : cycleNbrs (C i) d ∩ W =
        (if s(a, d) ∈ cycleSteps (C i) then {a} else ∅) ∪
        (if s(b, d) ∈ cycleSteps (C i) then {b} else ∅) := by
      ext u; simp only [mem_inter, mem_cycleNbrs_iff, W, mem_insert, mem_singleton, mem_union]
      constructor
      · rintro ⟨hu, rfl | rfl | rfl | rfl⟩
        · rw [Sym2.eq_swap] at hu; left; simp [hu]
        · rw [Sym2.eq_swap] at hu; right; simp [hu]
        · rw [Sym2.eq_swap] at hu; exact (hno_cd i hu).elim
        · exact (not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hmem i).2.1 (mem_cycleNbrs_iff.mpr hu)).elim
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
  -- Case 1: Some `D i0 = ∅` (forces `b ∈ C i0` from `s(b, d) ∈ C i0`).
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
          · have hzDi0 : z ∈ D i0 := mem_sdiff.mpr
              ⟨mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hy), (mem_sdiff.mp hzp).2⟩
            rw [hDi0] at hzDi0; simp at hzDi0
          · exact Or.inr (Or.inr rfl)
        have h2 : (cycleNbrs (C i0) z).card = 2 := card_cycleNbrs (hC_valid i0).1 (hC_valid i0).2 hzi0
        have hex_bc : ∃ w ∈ cycleNbrs (C i0) z, w = b ∨ w = c := by
          by_contra hno; push Not at hno
          have hsub_v : cycleNbrs (C i0) z ⊆ {v} := by
            intro y hy; have hy3 := hnbr_sub hy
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
      have hc2 : (cycleNbrs (C i0) c).card ≤ 2 := card_cycleNbrs_le_two (hC_valid i0).1 (hC_valid i0).2 c
      calc ((cycleNbrs (C i0) b).erase d ∪ cycleNbrs (C i0) c).card
          ≤ ((cycleNbrs (C i0) b).erase d).card + (cycleNbrs (C i0) c).card := Finset.card_union_le _ _
        _ = ((cycleNbrs (C i0) b).card - 1) + (cycleNbrs (C i0) c).card := by rw [card_erase_of_mem hd_in_b]
        _ ≤ (2 - 1) + 2 := by
            rw [card_cycleNbrs (hC_valid i0).1 (hC_valid i0).2 (mem_of_mem_cycleSteps hbd0).1]; omega
        _ = 3 := rfl
    have hle := card_le_card hsub
    omega
  -- Case 2: All three `D i` are nonempty!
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
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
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
    split_ifs at h1 h2 <;> first | exact ⟨by assumption, by assumption⟩ | omega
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
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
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
        have h4 : ({z'} : Finset V).card = 1 := card_singleton z'
        omega
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hb_not_i : b ∉ cycleNbrs (C i) z := by
      rcases mem_union.mp (show b ∈ cycleNbrs (C j) z ∪ cycleNbrs (C k) z by rw [hu_eq]; simp) with hbj | hbk
      · exact Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj hij.symm z) hbj
      · exact Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj hik.symm z) hbk
    have hc_not_i : c ∉ cycleNbrs (C i) z := by
      rcases mem_union.mp (show c ∈ cycleNbrs (C j) z ∪ cycleNbrs (C k) z by rw [hu_eq]; simp) with hcj | hck
      · exact Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj hij.symm z) hcj
      · exact Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj hik.symm z) hck
    have hd_in_i : d ∈ cycleNbrs (C i) z := mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp (mem_sdiff.mp hzi).1)
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by
      rw [card_erase_of_mem hd_in_i, card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hD_all i i z hzi)]; omega :
      0 < ((cycleNbrs (C i) z).erase d).card)
    have hu0_in : u0 ∈ cycleNbrs (C i) z := mem_of_mem_erase hu0
    have hu0_ned : u0 ≠ d := (mem_erase.mp hu0).1
    have hu0_neb : u0 ≠ b := fun h => hb_not_i (h ▸ hu0_in)
    have hu0_nec : u0 ≠ c := fun h => hc_not_i (h ▸ hu0_in)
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
    rw [hDk_eq u hu]; exact mem_cycleNbrs_iff.mp hu0_in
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
        by_contra hsub; push Not at hsub
        have := card_le_card (fun w hw => hsub w hw); omega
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
      have hu_not_Aj2 : u ∉ A j2 := by rw [hAj2_eq]; simp [hzu_ne.symm, hwu.symm]
      have hu_Ai0 : u ∈ A i0 := by
        obtain ⟨r, hrj1, hur⟩ := hD_in_A_other u hu1
        rcases fin3_cases_of_distinct h0j1 h0j2 hj12 r with rfl | rfl | rfl
        · exact hur
        · exact (hrj1 rfl).elim
        · exact (hu_not_Aj2 hur).elim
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
      -- Use `b ∈ C i0 ∨ c ∈ C i0`: neither `b` nor `c` lies in `{a, d, z, u}`!
      rcases (hmem i0).2.2 with hb_in0 | hc_in0
      · have hb_in_4 : b ∈ ({a, d, z, u} : Finset V) :=
          cycle_closed_subset (hC_valid i0).1 (hC_valid i0).2 (fun v => v ∈ ({a, d, z, u} : Finset V))
            ⟨a, (hmem i0).1, by simp⟩ hclosed b hb_in0
        simp only [mem_insert, mem_singleton] at hb_in_4
        rcases hb_in_4 with h | h | h | h
        · exact hab_ne h.symm
        · exact hbd_ne h
        · exact hzW (by simp [W, h])
        · exact huW (by simp [W, h])
      · have hc_in_4 : c ∈ ({a, d, z, u} : Finset V) :=
          cycle_closed_subset (hC_valid i0).1 (hC_valid i0).2 (fun v => v ∈ ({a, d, z, u} : Finset V))
            ⟨a, (hmem i0).1, by simp⟩ hclosed c hc_in0
        simp only [mem_insert, mem_singleton] at hc_in_4
        rcases hc_in_4 with h | h | h | h
        · exact hac_ne h.symm
        · exact hcd_ne h
        · exact hzW (by simp [W, h])
        · exact huW (by simp [W, h])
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

set_option maxHeartbeats 800000 in
/-- Step 3 of Lemma 2: `C 0` contains all three chords `{ac, bd, ad}` of `W = [a, b, c, d]`. -/
private lemma path4_three_cycles_step3 {a b c d : V} {C : Fin 3 → List V}
    (hpatch : Patch [a, b, c, d] [C 0, C 1, C 2])
    (hmem : ∀ i : Fin 3, a ∈ C i ∧ d ∈ C i ∧ (b ∈ C i ∨ c ∈ C i))
    (hac0 : s(a, c) ∈ cycleSteps (C 0)) (hbd0 : s(b, d) ∈ cycleSteps (C 0))
    (had0 : s(a, d) ∈ cycleSteps (C 0)) :
    PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4 := by
  have hC_valid : ∀ i : Fin 3, 3 ≤ (C i).length ∧ (C i).Nodup := fun i =>
    hpatch.2.2.1.1 (C i) (by fin_cases i <;> simp)
  have hC_disj : (cyclesBag [C 0, C 1, C 2]).Nodup := hpatch.2.2.1.2
  have hw_nd : ([a, b, c, d] : List V).Nodup := hpatch.2.1
  have hno_ab : ∀ i : Fin 3, s(a, b) ∉ cycleSteps (C i) := fun i =>
    patch_step_not_mem_cycle_hx hpatch (by fin_cases i <;> simp) (by simp [steps])
  have hno_bc : ∀ i : Fin 3, s(b, c) ∉ cycleSteps (C i) := fun i =>
    patch_step_not_mem_cycle_hx hpatch (by fin_cases i <;> simp) (by simp [steps])
  have hno_cd : ∀ i : Fin 3, s(c, d) ∉ cycleSteps (C i) := fun i =>
    patch_step_not_mem_cycle_hx hpatch (by fin_cases i <;> simp) (by simp [steps])
  let W : Finset V := {a, b, c, d}
  let A : Fin 3 → Finset V := fun i => (cycleNbrs (C i) a) \ W
  let D : Fin 3 → Finset V := fun i => (cycleNbrs (C i) d) \ W
  have hAD_card : ∀ i : Fin 3, i ≠ 0 → (A i).card = 2 ∧ (D i).card = 2 := by
    intro i hi0
    have hno_ac_i : s(a, c) ∉ cycleSteps (C i) := three_cycles_edge_disjoint hC_disj hi0.symm hac0
    have hno_bd_i : s(b, d) ∉ cycleSteps (C i) := three_cycles_edge_disjoint hC_disj hi0.symm hbd0
    have hno_ad_i : s(a, d) ∉ cycleSteps (C i) := three_cycles_edge_disjoint hC_disj hi0.symm had0
    have hA_eq : A i = cycleNbrs (C i) a := by
      ext u; simp only [A, mem_sdiff, W, mem_insert, mem_singleton, and_iff_left_iff_imp]
      intro hu; rintro (rfl | rfl | rfl | rfl)
      · exact not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hmem i).1 hu
      · exact hno_ab i (mem_cycleNbrs_iff.mp hu)
      · exact hno_ac_i (mem_cycleNbrs_iff.mp hu)
      · exact hno_ad_i (mem_cycleNbrs_iff.mp hu)
    have hD_eq : D i = cycleNbrs (C i) d := by
      ext u; simp only [D, mem_sdiff, W, mem_insert, mem_singleton, and_iff_left_iff_imp]
      intro hu; rintro (rfl | rfl | rfl | rfl)
      · exact hno_ad_i (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hu)
      · exact hno_bd_i (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hu)
      · exact hno_cd i (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hu)
      · exact not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hmem i).2.1 hu
    exact ⟨by rw [hA_eq]; exact card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hmem i).1,
      by rw [hD_eq]; exact card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hmem i).2.1⟩
  -- Extend `[c, a, d, b]` around `C 0`.
  have harc_nd : ([c, a, d, b] : List V).Nodup := by
    refine nodup_of_coe_eq_hx hw_nd ?_
    simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
  have harc_st : ∀ e ∈ steps [c, a, d, b], e ∈ cycleSteps (C 0) := by
    intro e he
    simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [Sym2.eq_swap]; exact hac0
    · exact had0
    · rw [Sym2.eq_swap]; exact hbd0
  obtain ⟨X, h0nd, h0mem, h0bag⟩ := cycle_extend_arc_hx (hC_valid 0).1 (hC_valid 0).2 (by simp) harc_nd harc_st
  cases X with
  | nil =>
    have hbc0 : s(b, c) ∈ cycleSteps (C 0) := by
      have h1 : s(b, c) ∈ cycleSteps [c, a, d, b] := by
        rw [cycleSteps_eq_snoc (List.cons_ne_nil _ _)]
        exact List.mem_append_right _ List.mem_cons_self
      exact Multiset.mem_coe.mp (h0bag ▸ Multiset.mem_coe.mpr h1)
    exact (hno_bc 0 hbc0).elim
  | cons x1 X' =>
    set X := x1 :: X'
    have hXne : X ≠ [] := List.cons_ne_nil x1 X'
    have hXrne : X.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hXne
    set xr := X.getLast hXne
    have hX_disj : ∀ z ∈ X, z ∉ W := by
      intro z hzX hzW
      have hz_not4 : z ∉ ([c, a, d, b] : List V) := fun h4 =>
        (List.nodup_append.mp h0nd).2.2 z h4 z hzX rfl
      simp only [W, mem_insert, mem_singleton] at hzW
      rcases hzW with rfl | rfl | rfl | rfl <;> exact hz_not4 (by simp)
    have hcyc0 : cycleSteps ([c, a, d, b] ++ X) =
        s(c, a) :: s(a, d) :: s(d, b) :: s(b, x1) :: steps X ++ [s(xr, c)] := by
      have hne : [c, a, d, b] ++ X ≠ [] := List.cons_ne_nil _ _
      rw [cycleSteps_eq_snoc hne]
      have hlst : ([c, a, d, b] ++ X).getLast hne = xr := List.getLast_append_of_ne_nil _ hXne
      rw [hlst]; rfl
    -- Helper: if `∃ y ∈ D j, y ∉ X` for `{i, j} = {1, 2}`, finish in 4 paths!
    have hcase_Dout : ∀ {i j : Fin 3}, i ≠ 0 → j ≠ 0 → i ≠ j →
        ∀ y ∈ D j, y ∉ X → PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4 := by
      intro i j hi0 hj0 hij y hyD hyX
      have hAi2 : (A i).card = 2 := (hAD_card i hi0).1
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
        by_cases h : x1 ∈ A i
        · rw [card_erase_of_mem h, hAi2]; omega
        · rw [Finset.erase_eq_of_notMem h, hAi2]; omega : 0 < ((A i).erase x1).card)
      have huA : u ∈ A i := mem_of_mem_erase hu
      have hux1 : u ≠ x1 := (mem_erase.mp hu).1
      have huW : u ∉ W := (mem_sdiff.mp huA).2
      have hyW : y ∉ W := (mem_sdiff.mp hyD).2
      obtain ⟨o1, ho1l, ho1nd, _, _, ho1bag⟩ :=
        open_cycle_at_edge (hC_valid i).1 (hC_valid i).2 (mem_cycleNbrs_iff.mp (mem_sdiff.mp huA).1)
      obtain ⟨o2, ho2l, ho2nd, _, _, ho2bag⟩ :=
        open_cycle_at_edge (hC_valid j).1 (hC_valid j).2 (mem_cycleNbrs_iff.mp (mem_sdiff.mp hyD).1)
      have hp1_nd : ([u, a, d, c, b, x1] : List V).Nodup := by
        have h4 : ([a, d, c, b] : List V).Nodup := by
          refine nodup_of_coe_eq_hx hw_nd ?_; simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
        have h5 : ([a, d, c, b] ++ [x1]).Nodup := by
          rw [List.nodup_append]
          exact ⟨h4, List.nodup_singleton x1, fun z hz w hw hEq => by
            rw [List.mem_singleton.mp hw] at hEq; rw [hEq] at hz
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
            exact hX_disj x1 List.mem_cons_self (by simp only [W, mem_insert, mem_singleton]; tauto)⟩
        refine List.nodup_cons.mpr ⟨fun h => ?_, h5⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl
        · exact huW (by simp [W])
        · exact huW (by simp [W])
        · exact huW (by simp [W])
        · exact huW (by simp [W])
        · exact hux1 rfl
      have hp2_nd : ([y, d, b, a, c] ++ X.reverse).Nodup := by
        have hbase : ([d, b, a, c] ++ X.reverse).Nodup := by
          refine nodup_of_coe_eq_hx h0nd ?_
          simp only [List.cons_append, List.nil_append, Multiset.coe_reverse, coe_cons_hx]
          ac_rfl
        refine List.nodup_cons.mpr ⟨fun h => ?_, hbase⟩
        rcases List.mem_append.mp h with h4 | hXr
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h4
          exact hyW (by simp only [W, mem_insert, mem_singleton]; tauto)
        · exact hyX (List.mem_reverse.mp hXr)
      refine pathCover_quad_hx (by simp) hp1_nd (by simp) hp2_nd (by have := (hC_valid i).1; omega) ho1nd (by have := (hC_valid j).1; omega) ho2nd ?_
      rw [bag, cyclesBag_three_perm hi0.symm hj0.symm hij, ← h0bag, ho1bag, ho2bag]
      have hst2 : steps ([y, d, b, a, c] ++ X.reverse) =
          s(y, d) :: s(d, b) :: s(b, a) :: s(a, c) :: s(c, xr) :: steps X.reverse := by
        simp only [List.cons_append, List.nil_append, steps_cons_cons]
        rw [steps_cons_ne_hx c hXrne, List.head_reverse]
      rw [hst2, hcyc0]
      simp only [← Multiset.coe_add, steps_reverse_multiset, steps_cons_cons, steps_singleton,
        coe_cons_hx, Multiset.coe_nil, add_zero]
      rw [← Multiset.singleton_add, ← Multiset.singleton_add]
      rw [Sym2.eq_swap (a := u) (b := a), Sym2.eq_swap (a := d) (b := c),
        Sym2.eq_swap (a := c) (b := b), Sym2.eq_swap (a := y) (b := d),
        Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := c) (b := a),
        Sym2.eq_swap (a := c) (b := xr)]
      ac_rfl
    -- Helper: if `∃ u ∈ A i, u ∉ X` for `{i, j} = {1, 2}`, finish in 4 paths!
    have hcase_Aout : ∀ {i j : Fin 3}, i ≠ 0 → j ≠ 0 → i ≠ j →
        ∀ u ∈ A i, u ∉ X → PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4 := by
      intro i j hi0 hj0 hij u huA huX
      have hDj2 : (D j).card = 2 := (hAD_card j hj0).2
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
        by_cases h : xr ∈ D j
        · rw [card_erase_of_mem h, hDj2]; omega
        · rw [Finset.erase_eq_of_notMem h, hDj2]; omega : 0 < ((D j).erase xr).card)
      have hyD : y ∈ D j := mem_of_mem_erase hy
      have hyxr : y ≠ xr := (mem_erase.mp hy).1
      have huW : u ∉ W := (mem_sdiff.mp huA).2
      have hyW : y ∉ W := (mem_sdiff.mp hyD).2
      obtain ⟨o1, ho1l, ho1nd, _, _, ho1bag⟩ :=
        open_cycle_at_edge (hC_valid i).1 (hC_valid i).2 (mem_cycleNbrs_iff.mp (mem_sdiff.mp huA).1)
      obtain ⟨o2, ho2l, ho2nd, _, _, ho2bag⟩ :=
        open_cycle_at_edge (hC_valid j).1 (hC_valid j).2 (mem_cycleNbrs_iff.mp (mem_sdiff.mp hyD).1)
      have hp1_nd : ([y, d, a, b, c, xr] : List V).Nodup := by
        have h4 : ([d, a, b, c] : List V).Nodup := by
          refine nodup_of_coe_eq_hx hw_nd ?_; simp only [coe_cons_hx, Multiset.coe_nil, add_zero]; ac_rfl
        have h5 : ([d, a, b, c] ++ [xr]).Nodup := by
          rw [List.nodup_append]
          exact ⟨h4, List.nodup_singleton xr, fun z hz w hw hEq => by
            rw [List.mem_singleton.mp hw] at hEq; subst hEq
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
            exact hX_disj xr (List.getLast_mem hXne) (by simp only [W, mem_insert, mem_singleton]; tauto)⟩
        refine List.nodup_cons.mpr ⟨fun h => ?_, h5⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl
        · exact hyW (by simp [W])
        · exact hyW (by simp [W])
        · exact hyW (by simp [W])
        · exact hyW (by simp [W])
        · exact hyxr rfl
      have hp2_nd : ([u, a, c, d, b] ++ X).Nodup := by
        have hbase : ([a, c, d, b] ++ X).Nodup := by
          refine nodup_of_coe_eq_hx h0nd ?_
          simp only [List.cons_append, List.nil_append, coe_cons_hx]
          ac_rfl
        refine List.nodup_cons.mpr ⟨fun h => ?_, hbase⟩
        rcases List.mem_append.mp h with h4 | hX'
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h4
          exact huW (by simp only [W, mem_insert, mem_singleton]; tauto)
        · exact huX hX'
      refine pathCover_quad_hx (by simp) hp1_nd (by simp) hp2_nd (by have := (hC_valid i).1; omega) ho1nd (by have := (hC_valid j).1; omega) ho2nd ?_
      rw [bag, cyclesBag_three_perm hi0.symm hj0.symm hij, ← h0bag, ho1bag, ho2bag]
      have hst2 : steps ([u, a, c, d, b] ++ X) =
          s(u, a) :: s(a, c) :: s(c, d) :: s(d, b) :: s(b, x1) :: steps X := by
        simp only [List.cons_append, List.nil_append, steps_cons_cons, X]
      rw [hst2, hcyc0]
      simp only [← Multiset.coe_add, steps_cons_cons, steps_singleton,
        coe_cons_hx, Multiset.coe_nil, add_zero]
      rw [← Multiset.singleton_add, ← Multiset.singleton_add]
      rw [Sym2.eq_swap (a := y) (b := d), Sym2.eq_swap (a := d) (b := a),
        Sym2.eq_swap (a := c) (b := xr), Sym2.eq_swap (a := u) (b := a),
        Sym2.eq_swap (a := c) (b := a)]
      ac_rfl
    by_cases hA1out : ∃ u ∈ A 1, u ∉ X
    · obtain ⟨u, huA, huX⟩ := hA1out
      exact hcase_Aout (i := 1) (j := 2) (by decide) (by decide) (by decide) u huA huX
    by_cases hA2out : ∃ u ∈ A 2, u ∉ X
    · obtain ⟨u, huA, huX⟩ := hA2out
      exact hcase_Aout (i := 2) (j := 1) (by decide) (by decide) (by decide) u huA huX
    by_cases hD2out : ∃ y ∈ D 2, y ∉ X
    · obtain ⟨y, hyD, hyX⟩ := hD2out
      exact hcase_Dout (i := 1) (j := 2) (by decide) (by decide) (by decide) y hyD hyX
    push Not at hA1out hA2out hD2out
    -- All of `A 1 ∪ A 2 ⊆ X` (card 4), so pick `z ∈ (A 1 ∪ A 2) \ {x1, xr}`!
    have hdisj12 : Disjoint (A 1) (A 2) :=
      (three_cycles_nbrs_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 2) a).mono sdiff_subset sdiff_subset
    have hcard4 : (A 1 ∪ A 2).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj12, (hAD_card 1 (by decide)).1, (hAD_card 2 (by decide)).1]
    have hpos_z : 0 < ((A 1 ∪ A 2) \ ({x1, xr} : Finset V)).card := by
      have h1 := Finset.card_sdiff_add_card_inter (A 1 ∪ A 2) ({x1, xr} : Finset V)
      have h2 : ((A 1 ∪ A 2) ∩ {x1, xr}).card ≤ ({x1, xr} : Finset V).card := card_le_card inter_subset_right
      have h3 : ({x1, xr} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos_z
    obtain ⟨hzA, hz_not_end⟩ := mem_sdiff.mp hz
    simp only [mem_insert, mem_singleton, not_or] at hz_not_end
    have hzX : z ∈ X := by
      rcases mem_union.mp hzA with h1 | h2; exact hA1out z h1; exact hA2out z h2
    have hzC0 : z ∈ C 0 := (h0mem z).mp (List.mem_append_right _ hzX)
    -- Every `C 0`-neighbor of `z` lies in `X` (hence outside `W`)!
    have hnbr0_in_X : ∀ w ∈ cycleNbrs (C 0) z, w ∈ X := by
      intro w hw
      have hzw : s(z, w) ∈ cycleSteps ([c, a, d, b] ++ X) :=
        Multiset.mem_coe.mp (h0bag.symm ▸ Multiset.mem_coe.mpr (mem_cycleNbrs_iff.mp hw))
      rw [hcyc0] at hzw
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzw
      have hzW : z ∉ W := hX_disj z hzX
      have hmem_z : ∀ {p q : V}, s(z, w) = s(p, q) → z = p ∨ z = q := fun hEq => by
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
      rcases hzw with h | h | h | h | hst | h
      · rcases hmem_z h with rfl | rfl <;> exact (hzW (by simp [W])).elim
      · rcases hmem_z h with rfl | rfl <;> exact (hzW (by simp [W])).elim
      · rcases hmem_z h with rfl | rfl <;> exact (hzW (by simp [W])).elim
      · rcases hmem_z h with rfl | rfl
        · exact (hzW (by simp [W])).elim
        · exact (hz_not_end.1 rfl).elim
      · exact (mem_of_mem_steps hst).2
      · rcases hmem_z h with rfl | rfl
        · exact (hz_not_end.2 rfl).elim
        · exact (hzW (by simp [W])).elim
    have hfinish : ∀ {i k : Fin 3}, i ≠ 0 → k ≠ 0 → i ≠ k →
        z ∈ A i → PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4 := by
      intro i k hi0 hk0 hik hzi
      have hDk2 : (D k).card = 2 := (hAD_card k hk0).2
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
        by_cases h : z ∈ D k
        · rw [card_erase_of_mem h, hDk2]; omega
        · rw [Finset.erase_eq_of_notMem h, hDk2]; omega : 0 < ((D k).erase z).card)
      have hyD : y ∈ D k := mem_of_mem_erase hy
      have hyz : y ≠ z := (mem_erase.mp hy).1
      have hN0_2 : (cycleNbrs (C 0) z).card = 2 := card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 hzC0
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
        by_cases h : y ∈ cycleNbrs (C 0) z
        · rw [card_erase_of_mem h, hN0_2]; omega
        · rw [Finset.erase_eq_of_notMem h, hN0_2]; omega : 0 < ((cycleNbrs (C 0) z).erase y).card)
      have hw0 : w ∈ cycleNbrs (C 0) z := mem_of_mem_erase hw
      have hwy : w ≠ y := (mem_erase.mp hw).1
      have hwz : w ≠ z := fun h => not_mem_cycleNbrs_self_of_cycle (hC_valid 0).1 (hC_valid 0).2 hzC0 (h ▸ hw0)
      have hzW : z ∉ ([a, b, c, d] : List V) := by
        have := hX_disj z hzX; simpa [W] using this
      have hwW : w ∉ ([a, b, c, d] : List V) := by
        have := hX_disj w (hnbr0_in_X w hw0); simpa [W] using this
      have hyW : y ∉ ([a, b, c, d] : List V) := by
        have := (mem_sdiff.mp hyD).2; simpa [W] using this
      exact cover_of_left_extension hpatch hi0 hik hk0.symm hzW hwW hyW hwz.symm hyz.symm hwy
        (mem_cycleNbrs_iff.mp (mem_sdiff.mp hzi).1) (mem_cycleNbrs_iff.mp hw0)
        (mem_cycleNbrs_iff.mp (mem_sdiff.mp hyD).1)
    rcases mem_union.mp hzA with h1 | h2
    · exact hfinish (i := 1) (k := 2) (by decide) (by decide) (by decide) h1
    · exact hfinish (i := 2) (k := 1) (by decide) (by decide) (by decide) h2

set_option maxHeartbeats 800000 in
/-- Step 4 shared contradiction context: all five chord distributions `Dist I..IV-b`. -/
private lemma path4_three_cycles_step4_ordered {a b c d : V} {C : Fin 3 → List V}
    (hpatch : Patch [a, b, c, d] [C 0, C 1, C 2])
    (hmem : ∀ i : Fin 3, a ∈ C i ∧ d ∈ C i ∧ (b ∈ C i ∨ c ∈ C i))
    (hnot3 : ∀ i : Fin 3, ¬ (s(a, c) ∈ cycleSteps (C i) ∧ s(b, d) ∈ cycleSteps (C i) ∧ s(a, d) ∈ cycleSteps (C i)))
    (hdist :
      (s(a, c) ∈ cycleSteps (C 0) ∧ s(b, d) ∈ cycleSteps (C 0) ∧ ∀ i, s(a, d) ∉ cycleSteps (C i)) ∨
      (s(a, c) ∈ cycleSteps (C 0) ∧ s(b, d) ∈ cycleSteps (C 0) ∧ s(a, d) ∈ cycleSteps (C 1)) ∨
      (s(a, c) ∈ cycleSteps (C 0) ∧ s(b, d) ∈ cycleSteps (C 1) ∧ ∀ i, s(a, d) ∉ cycleSteps (C i)) ∨
      (s(a, c) ∈ cycleSteps (C 0) ∧ s(b, d) ∈ cycleSteps (C 1) ∧ s(a, d) ∈ cycleSteps (C 2)) ∨
      (s(a, c) ∈ cycleSteps (C 0) ∧ s(a, d) ∈ cycleSteps (C 0) ∧ s(b, d) ∈ cycleSteps (C 1))) :
    PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4 := by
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
  have hno_ab : ∀ i : Fin 3, s(a, b) ∉ cycleSteps (C i) := fun i =>
    patch_step_not_mem_cycle_hx hpatch (by fin_cases i <;> simp) (by simp [steps])
  have hno_cd : ∀ i : Fin 3, s(c, d) ∉ cycleSteps (C i) := fun i =>
    patch_step_not_mem_cycle_hx hpatch (by fin_cases i <;> simp) (by simp [steps])
  let W : Finset V := {a, b, c, d}
  have mem_W_iff : ∀ u : V, u ∈ W ↔ u ∈ ([a, b, c, d] : List V) := fun u => by simp [W]
  let A : Fin 3 → Finset V := fun i => (cycleNbrs (C i) a) \ W
  let D : Fin 3 → Finset V := fun i => (cycleNbrs (C i) d) \ W
  have hA_disj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (A i) (A j) := fun hij =>
    (three_cycles_nbrs_disjoint hC_disj hij a).mono sdiff_subset sdiff_subset
  have hD_disj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (D i) (D j) := fun hij =>
    (three_cycles_nbrs_disjoint hC_disj hij d).mono sdiff_subset sdiff_subset
  -- First try omission splits at `a` and `d` via `strong_single5_of_missing_chord`.
  by_cases hA_om : ∃ i j : Fin 3, i ≠ j ∧ ∃ z ∈ A i, z ∉ C j ∧ (A j).Nonempty
  · obtain ⟨i, j, hij, z, hzA, hz_notj, u, huA⟩ := hA_om
    let k := thirdColor i j
    obtain ⟨hik, hjk⟩ := thirdColor_ne hij
    have hperm := perm_three_hx (C := C) hij hik hjk
    rw [bag_perm hperm]
    exact two_cycle_omission_split_hx (patch_perm hpatch hperm)
      (mem_cycleNbrs_iff.mp (mem_sdiff.mp hzA).1) hz_notj
      (mem_cycleNbrs_iff.mp (mem_sdiff.mp huA).1) ((mem_W_iff u).not.mp (mem_sdiff.mp huA).2)
      (fun hp' => strong_single5_of_missing_chord_left hp' (hmem k).1 (hnot3 k))
  by_cases hD_om : ∃ i j : Fin 3, i ≠ j ∧ ∃ z ∈ D i, z ∉ C j ∧ (D j).Nonempty
  · obtain ⟨i, j, hij, z, hzD, hz_notj, u, huD⟩ := hD_om
    let k := thirdColor i j
    obtain ⟨hik, hjk⟩ := thirdColor_ne hij
    have hperm := perm_three_hx (C := C) hij hik hjk
    have hpatch_r : Patch [d, c, b, a] [C i, C j, C k] := by
      simpa using patch_perm (patch_reverse hpatch) hperm
    have hu_not_r : u ∉ ([d, c, b, a] : List V) := by
      have := (mem_W_iff u).not.mp (mem_sdiff.mp huD).2; simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at this ⊢; tauto
    rw [← bag_reverse, bag_perm hperm]
    simpa using two_cycle_omission_split_hx hpatch_r
      (mem_cycleNbrs_iff.mp (mem_sdiff.mp hzD).1) hz_notj
      (mem_cycleNbrs_iff.mp (mem_sdiff.mp huD).1) hu_not_r
      (fun hp' => strong_single5_of_missing_chord_right hp' (hmem k).1 (hnot3 k))
  push Not at hA_om hD_om
  have hA_mem : ∀ {i j : Fin 3}, (A j).Nonempty → ∀ z ∈ A i, z ∈ C j := by
    intro i j hAj z hz
    by_cases hij : i = j
    · subst hij; exact (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp (mem_sdiff.mp hz).1)).2
    · by_contra hnot; exact (Finset.nonempty_iff_ne_empty.mp hAj) (hA_om i j hij z hz hnot)
  have hD_mem : ∀ {i j : Fin 3}, (D j).Nonempty → ∀ z ∈ D i, z ∈ C j := by
    intro i j hDj z hz
    by_cases hij : i = j
    · subst hij; exact (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp (mem_sdiff.mp hz).1)).2
    · by_contra hnot; exact (Finset.nonempty_iff_ne_empty.mp hDj) (hD_om i j hij z hz hnot)
  by_contra hno_cov
  -- Exact cardinality formulas for `A i` and `D i`.
  have hA_card : ∀ i : Fin 3, (A i).card =
      2 - (if s(a, c) ∈ cycleSteps (C i) then 1 else 0) - (if s(a, d) ∈ cycleSteps (C i) then 1 else 0) := by
    intro i
    have h2 : (cycleNbrs (C i) a).card = 2 := card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hmem i).1
    have hinter : cycleNbrs (C i) a ∩ W =
        (if s(a, c) ∈ cycleSteps (C i) then {c} else ∅) ∪
        (if s(a, d) ∈ cycleSteps (C i) then {d} else ∅) := by
      ext u; simp only [mem_inter, mem_cycleNbrs_iff, W, mem_insert, mem_singleton, mem_union]
      constructor
      · rintro ⟨hu, rfl | rfl | rfl | rfl⟩
        · exact (not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hmem i).1 (mem_cycleNbrs_iff.mpr hu)).elim
        · exact (hno_ab i hu).elim
        · left; simp [hu]
        · right; simp [hu]
      · rintro (h1 | h2)
        · split_ifs at h1 with hac
          · rw [mem_singleton.mp h1]; exact ⟨hac, Or.inr (Or.inr (Or.inl rfl))⟩
          · simp at h1
        · split_ifs at h2 with had
          · rw [mem_singleton.mp h2]; exact ⟨had, Or.inr (Or.inr (Or.inr rfl))⟩
          · simp at h2
    have hdisj : Disjoint (if s(a, c) ∈ cycleSteps (C i) then ({c} : Finset V) else ∅)
        (if s(a, d) ∈ cycleSteps (C i) then ({d} : Finset V) else ∅) := by
      split_ifs <;> simp [hcd_ne]
    rw [show A i = cycleNbrs (C i) a \ W from rfl, Finset.card_sdiff, Finset.inter_comm, hinter,
      Finset.card_union_of_disjoint hdisj, h2]
    split_ifs <;> simp
  have hD_card : ∀ i : Fin 3, (D i).card =
      2 - (if s(a, d) ∈ cycleSteps (C i) then 1 else 0) - (if s(b, d) ∈ cycleSteps (C i) then 1 else 0) := by
    intro i
    have h2 : (cycleNbrs (C i) d).card = 2 := card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hmem i).2.1
    have hinter : cycleNbrs (C i) d ∩ W =
        (if s(a, d) ∈ cycleSteps (C i) then {a} else ∅) ∪
        (if s(b, d) ∈ cycleSteps (C i) then {b} else ∅) := by
      ext u; simp only [mem_inter, mem_cycleNbrs_iff, W, mem_insert, mem_singleton, mem_union]
      constructor
      · rintro ⟨hu, rfl | rfl | rfl | rfl⟩
        · rw [Sym2.eq_swap] at hu; left; simp [hu]
        · rw [Sym2.eq_swap] at hu; right; simp [hu]
        · rw [Sym2.eq_swap] at hu; exact (hno_cd i hu).elim
        · exact (not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hmem i).2.1 (mem_cycleNbrs_iff.mpr hu)).elim
      · rintro (h1 | h2)
        · split_ifs at h1 with had
          · rw [mem_singleton.mp h1]; exact ⟨Sym2.eq_swap ▸ had, Or.inl rfl⟩
          · simp at h1
        · split_ifs at h2 with hbd
          · rw [mem_singleton.mp h2]; exact ⟨Sym2.eq_swap ▸ hbd, Or.inr (Or.inl rfl)⟩
          · simp at h2
    have hdisj : Disjoint (if s(a, d) ∈ cycleSteps (C i) then ({a} : Finset V) else ∅)
        (if s(b, d) ∈ cycleSteps (C i) then ({b} : Finset V) else ∅) := by
      split_ifs <;> simp [hab_ne]
    rw [show D i = cycleNbrs (C i) d \ W from rfl, Finset.card_sdiff, Finset.inter_comm, hinter,
      Finset.card_union_of_disjoint hdisj, h2]
    split_ifs <;> simp
  -- Condition (T) for `A` and `D` (parameterized cleanly by `hzj : z ∈ C j`).
  have hT_A : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {z v : V}, z ∈ A i → v ∈ D k → v ≠ z → z ∈ C j →
      ∀ y ∈ cycleNbrs (C j) z, y ∈ ({b, c, d, v} : Finset V) := by
    intro i j k hij hik hjk z v hz hv hvz hzj y hy
    have hzW : z ∉ ([a, b, c, d] : List V) := (mem_W_iff z).not.mp (mem_sdiff.mp hz).2
    have hvW : v ∉ ([a, b, c, d] : List V) := (mem_W_iff v).not.mp (mem_sdiff.mp hv).2
    have haz : s(a, z) ∈ cycleSteps (C i) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hz).1
    have hdv : s(d, v) ∈ cycleSteps (C k) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hv).1
    have hzy_edge : s(z, y) ∈ cycleSteps (C j) := mem_cycleNbrs_iff.mp hy
    have hzy : z ≠ y := fun h => not_mem_cycleNbrs_self_of_cycle (hC_valid j).1 (hC_valid j).2 hzj (h ▸ hy)
    have hya : y ≠ a := fun h => three_cycles_edge_disjoint hC_disj hij haz (by rwa [Sym2.eq_swap, ← h])
    by_contra hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    have hyW : y ∉ ([a, b, c, d] : List V) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨hya, hnot.1, hnot.2.1, hnot.2.2.1⟩
    exact hno_cov (cover_of_left_extension hpatch hij hik hjk hzW hyW hvW hzy hvz.symm hnot.2.2.2 haz hzy_edge hdv)
  have hT_D : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {z v : V}, z ∈ D i → v ∈ A k → v ≠ z → z ∈ C j →
      ∀ y ∈ cycleNbrs (C j) z, y ∈ ({a, b, c, v} : Finset V) := by
    intro i j k hij hik hjk z v hz hv hvz hzj y hy
    have hzW : z ∉ ([a, b, c, d] : List V) := (mem_W_iff z).not.mp (mem_sdiff.mp hz).2
    have hvW : v ∉ ([a, b, c, d] : List V) := (mem_W_iff v).not.mp (mem_sdiff.mp hv).2
    have hdz : s(d, z) ∈ cycleSteps (C i) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hz).1
    have hav : s(a, v) ∈ cycleSteps (C k) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hv).1
    have hzy_edge : s(z, y) ∈ cycleSteps (C j) := mem_cycleNbrs_iff.mp hy
    have hzy : z ≠ y := fun h => not_mem_cycleNbrs_self_of_cycle (hC_valid j).1 (hC_valid j).2 hzj (h ▸ hy)
    have hyd : y ≠ d := fun h => three_cycles_edge_disjoint hC_disj hij hdz (by rwa [Sym2.eq_swap, ← h])
    by_contra hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    have hyW : y ∉ ([a, b, c, d] : List V) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hyd⟩
    exact hno_cov (cover_of_right_extension hpatch hij hik hjk hzW hyW hvW hzy hvz.symm hnot.2.2.2 hdz hzy_edge hav)
  -- Helper: intersect (T) over two distinct `v1, v2 ∈ D k` (or `A k`) to eliminate the outside vertex!
  have hT_A_two : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {z : V}, z ∈ A i → z ∈ C j → z ∉ D k → 2 ≤ (D k).card →
      cycleNbrs (C j) z ⊆ {b, c, d} := by
    intro i j k hij hik hjk z hz hzj hzDk hDk2 y hy
    obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (D k).card)
    have h1 := hT_A hij hik hjk hz hv1 (fun h => hzDk (h ▸ hv1)) hzj y hy
    have h2 := hT_A hij hik hjk hz hv2 (fun h => hzDk (h ▸ hv2)) hzj y hy
    simp only [mem_insert, mem_singleton] at h1 h2 ⊢
    rcases h1 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · rcases h2 with rfl | rfl | rfl | hEq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact (hv12 hEq).elim
  have hT_D_two : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {z : V}, z ∈ D i → z ∈ C j → z ∉ A k → 2 ≤ (A k).card →
      cycleNbrs (C j) z ⊆ {a, b, c} := by
    intro i j k hij hik hjk z hz hzj hzAk hAk2 y hy
    obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A k).card)
    have h1 := hT_D hij hik hjk hz hv1 (fun h => hzAk (h ▸ hv1)) hzj y hy
    have h2 := hT_D hij hik hjk hz hv2 (fun h => hzAk (h ▸ hv2)) hzj y hy
    simp only [mem_insert, mem_singleton] at h1 h2 ⊢
    rcases h1 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · rcases h2 with rfl | rfl | rfl | hEq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact (hv12 hEq).elim
  -- Helper: if `z ∉ W`, `a ∈ cycleNbrs (C j) z ↔ z ∈ A j` and `d ∈ cycleNbrs (C j) z ↔ z ∈ D j`.
  have ha_nbr_iff : ∀ {j : Fin 3} {z : V}, z ∉ W → (a ∈ cycleNbrs (C j) z ↔ z ∈ A j) := by
    intro j z hzW; simp only [A, mem_sdiff, mem_cycleNbrs_iff, Sym2.eq_swap, hzW, not_false_eq_true, and_true]
  have hd_nbr_iff : ∀ {j : Fin 3} {z : V}, z ∉ W → (d ∈ cycleNbrs (C j) z ↔ z ∈ D j) := by
    intro j z hzW; simp only [D, mem_sdiff, mem_cycleNbrs_iff, Sym2.eq_swap, hzW, not_false_eq_true, and_true]
  -- Helper: if `N_{C 1}(z)` and `N_{C 2}(z)` are both `⊆ {b, c}` with `z ∈ C 1, C 2`, contradiction!
  have hbc_clash : ∀ {j k : Fin 3}, j ≠ k → ∀ {z : V}, z ∈ C j → z ∈ C k →
      cycleNbrs (C j) z ⊆ {b, c} → cycleNbrs (C k) z ⊆ {b, c} → False := by
    intro j k hjk z hzj hzk h1 h2
    have hu : (cycleNbrs (C j) z ∪ cycleNbrs (C k) z).card = 4 := by
      rw [Finset.card_union_of_disjoint (three_cycles_nbrs_disjoint hC_disj hjk z),
        card_cycleNbrs (hC_valid j).1 (hC_valid j).2 hzj,
        card_cycleNbrs (hC_valid k).1 (hC_valid k).2 hzk]
    have hle : (cycleNbrs (C j) z ∪ cycleNbrs (C k) z).card ≤ ({b, c} : Finset V).card :=
      card_le_card (Finset.union_subset h1 h2)
    rw [card_pair hbc_ne] at hle; omega
  -- Helper: if `z ∈ D 0`, `(A 1).card = 2`, `(A 2).card = 2`, `(D 1).Nonempty`, `(D 2).Nonempty`,
  -- then `z ∈ A 1 ∪ A 2` and `b, c ∈ cycleNbrs (C 1) z ∪ cycleNbrs (C 2) z` (so `b, c ∉ cycleNbrs (C 0) z`)!
  have hD0_uses_bc : (A 1).card = 2 → (A 2).card = 2 → (D 1).Nonempty → (D 2).Nonempty →
      ∀ z ∈ D 0, (z ∈ A 1 ∨ z ∈ A 2) ∧ b ∉ cycleNbrs (C 0) z ∧ c ∉ cycleNbrs (C 0) z := by
    intro hA1 hA2 hD1 hD2 z hz0
    have hzW : z ∉ W := (mem_sdiff.mp hz0).2
    have hz1 : z ∈ C 1 := hD_mem hD1 z hz0
    have hz2 : z ∈ C 2 := hD_mem hD2 z hz0
    have hmem12 : z ∈ A 1 ∨ z ∈ A 2 := by
      by_contra hnot; push Not at hnot
      have hs1 : cycleNbrs (C 1) z ⊆ {b, c} := fun y hy => by
        have h3 := hT_D_two (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide) hz0 hz1 hnot.2 (by omega) hy
        simp only [mem_insert, mem_singleton] at h3 ⊢
        rcases h3 with rfl | rfl | rfl
        · exact (hnot.1 ((ha_nbr_iff hzW).mp hy)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hs2 : cycleNbrs (C 2) z ⊆ {b, c} := fun y hy => by
        have h3 := hT_D_two (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide) hz0 hz2 hnot.1 (by omega) hy
        simp only [mem_insert, mem_singleton] at h3 ⊢
        rcases h3 with rfl | rfl | rfl
        · exact (hnot.2 ((ha_nbr_iff hzW).mp hy)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact hbc_clash (by decide : (1 : Fin 3) ≠ 2) hz1 hz2 hs1 hs2
    have hpair_bc : ∀ {j k : Fin 3}, j ≠ 0 → k ≠ 0 → j ≠ k →
        z ∈ A j → (A j).card = 2 → (A k).card = 2 → z ∈ C j → z ∈ C k →
        b ∉ cycleNbrs (C 0) z ∧ c ∉ cycleNbrs (C 0) z := by
      intro j k hj0 hk0 hjk hzj hAj2 hAk2 hzjC hzkC
      have hz_not_k : z ∉ A k := Finset.disjoint_left.mp (hA_disj hjk) hzj
      have hsj : cycleNbrs (C j) z ⊆ {a, b, c} :=
        hT_D_two hj0.symm hk0.symm hjk hz0 hzjC hz_not_k (by omega)
      obtain ⟨z', hz'⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hzj, hAj2]; omega : 0 < ((A j).erase z).card)
      have hsk : cycleNbrs (C k) z ⊆ {b, c, z'} := fun y hy => by
        have h4 := hT_D hk0.symm hj0.symm hjk.symm hz0 (mem_of_mem_erase hz') (mem_erase.mp hz').1 hzkC y hy
        simp only [mem_insert, mem_singleton] at h4 ⊢
        rcases h4 with rfl | rfl | rfl | rfl
        · exact (hz_not_k ((ha_nbr_iff hzW).mp hy)).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hu_eq : cycleNbrs (C j) z ∪ cycleNbrs (C k) z = {a, b, c, z'} := by
        have hsub : cycleNbrs (C j) z ∪ cycleNbrs (C k) z ⊆ {a, b, c, z'} :=
          Finset.union_subset
            (hsj.trans (fun x hx => by simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp))
            (hsk.trans (fun x hx => by simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp))
        have hu4 : (cycleNbrs (C j) z ∪ cycleNbrs (C k) z).card = 4 := by
          rw [Finset.card_union_of_disjoint (three_cycles_nbrs_disjoint hC_disj hjk z),
            card_cycleNbrs (hC_valid j).1 (hC_valid j).2 hzjC,
            card_cycleNbrs (hC_valid k).1 (hC_valid k).2 hzkC]
        have h4 : ({a, b, c, z'} : Finset V).card ≤ 4 := by
          have := Finset.card_insert_le a ({b, c, z'} : Finset V)
          have := Finset.card_insert_le b ({c, z'} : Finset V)
          have := Finset.card_insert_le c ({z'} : Finset V)
          have : ({z'} : Finset V).card = 1 := card_singleton z'; omega
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      refine ⟨fun hb0 => ?_, fun hc0 => ?_⟩
      · rcases mem_union.mp (show b ∈ cycleNbrs (C j) z ∪ cycleNbrs (C k) z by rw [hu_eq]; simp) with h | h
        · exact Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj hj0 z) h hb0
        · exact Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj hk0 z) h hb0
      · rcases mem_union.mp (show c ∈ cycleNbrs (C j) z ∪ cycleNbrs (C k) z by rw [hu_eq]; simp) with h | h
        · exact Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj hj0 z) h hc0
        · exact Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj hk0 z) h hc0
    rcases hmem12 with h1 | h2
    · exact ⟨Or.inl h1, hpair_bc (by decide) (by decide) (by decide) h1 hA1 hA2 hz1 hz2⟩
    · exact ⟨Or.inr h2, hpair_bc (by decide) (by decide) (by decide) h2 hA2 hA1 hz2 hz1⟩
  -- Dispatch the 5 chord distributions!
  rcases hdist with ⟨hac0, hbd0, hno_ad⟩ | ⟨hac0, hbd0, had1⟩ | ⟨hac0, hbd1, hno_ad⟩ |
      ⟨hac0, hbd1, had2⟩ | ⟨hac0, had0, hbd1⟩
  · -- **Dist I (`ac, bd ∈ C 0`, `ad` absent):** `|A| = (1, 2, 2)`, `|D| = (1, 2, 2)`.
    have hA1 : (A 1).card = 2 := by
      rw [hA_card 1, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) hac0), if_neg (hno_ad 1)]
    have hA2 : (A 2).card = 2 := by
      rw [hA_card 2, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 2) hac0), if_neg (hno_ad 2)]
    have hD0 : (D 0).card = 1 := by rw [hD_card 0, if_neg (hno_ad 0), if_pos hbd0]
    have hD1 : (D 1).card = 2 := by
      rw [hD_card 1, if_neg (hno_ad 1), if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) hbd0)]
    have hD2 : (D 2).card = 2 := by
      rw [hD_card 2, if_neg (hno_ad 2), if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 2) hbd0)]
    obtain ⟨z, hz0⟩ := Finset.card_pos.mp (by omega : 0 < (D 0).card)
    have ⟨hz12, hnb, hnc⟩ := hD0_uses_bc hA1 hA2 (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) z hz0
    have hzC0 : z ∈ C 0 := (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp (mem_sdiff.mp hz0).1)).2
    have hsub : cycleNbrs (C 0) z ⊆ {b, c, d} := by
      rcases hz12 with hz1 | hz2
      · exact hT_A_two (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide) hz1 hzC0
          (Finset.disjoint_left.mp (hD_disj (by decide : (0 : Fin 3) ≠ 2)) hz0) (by omega)
      · exact hT_A_two (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide) hz2 hzC0
          (Finset.disjoint_left.mp (hD_disj (by decide : (0 : Fin 3) ≠ 1)) hz0) (by omega)
    have hsub_d : cycleNbrs (C 0) z ⊆ {d} := fun y hy => by
      have h3 := hsub hy; simp only [mem_insert, mem_singleton] at h3 ⊢
      rcases h3 with rfl | rfl | rfl; exact (hnb hy).elim; exact (hnc hy).elim; rfl
    have h2 : (cycleNbrs (C 0) z).card = 2 := card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 hzC0
    have h1 : (cycleNbrs (C 0) z).card ≤ 1 := (card_le_card hsub_d).trans (by simp)
    omega
  · -- **Dist II (`ac, bd ∈ C 0`, `ad ∈ C 1`):** `|A| = (1, 1, 2)`, `|D| = (1, 1, 2)`.
    have hA0_c : (A 0).card = 1 := by
      rw [hA_card 0, if_pos hac0, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 0) had1)]
    have hA1_c : (A 1).card = 1 := by
      rw [hA_card 1, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) hac0), if_pos had1]
    have hA2_c : (A 2).card = 2 := by
      rw [hA_card 2, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 2) hac0),
        if_neg (three_cycles_edge_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 2) had1)]
    have hD0_c : (D 0).card = 1 := by
      rw [hD_card 0, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 0) had1), if_pos hbd0]
    have hD1_c : (D 1).card = 1 := by
      rw [hD_card 1, if_pos had1, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) hbd0)]
    have hD2_c : (D 2).card = 2 := by
      rw [hD_card 2, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 2) had1),
        if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 2) hbd0)]
    obtain ⟨a0, ha0_eq⟩ := Finset.card_eq_one.mp hA0_c
    obtain ⟨a1, ha1_eq⟩ := Finset.card_eq_one.mp hA1_c
    obtain ⟨d0, hd0_eq⟩ := Finset.card_eq_one.mp hD0_c
    obtain ⟨d1, hd1_eq⟩ := Finset.card_eq_one.mp hD1_c
    have ha0 : a0 ∈ A 0 := ha0_eq ▸ mem_singleton_self a0
    have ha1 : a1 ∈ A 1 := ha1_eq ▸ mem_singleton_self a1
    have hd0 : d0 ∈ D 0 := hd0_eq ▸ mem_singleton_self d0
    have hd1 : d1 ∈ D 1 := hd1_eq ▸ mem_singleton_self d1
    have hA_ne : ∀ i : Fin 3, (A i).Nonempty := fun i => Finset.card_pos.mp (by
      match i with
      | 0 => rw [hA0_c]; omega
      | 1 => rw [hA1_c]; omega
      | 2 => rw [hA2_c]; omega)
    have hD_ne : ∀ i : Fin 3, (D i).Nonempty := fun i => Finset.card_pos.mp (by
      match i with
      | 0 => rw [hD0_c]; omega
      | 1 => rw [hD1_c]; omega
      | 2 => rw [hD2_c]; omega)
    -- Step II.1: `Disjoint (A 2) (D 2)`.
    have hA2D2_disj : Disjoint (A 2) (D 2) := by
      rw [Finset.disjoint_left]; intro z hzA2 hzD2
      have hzW : z ∉ W := (mem_sdiff.mp hzA2).2
      have hzC0 : z ∈ C 0 := hA_mem (hA_ne 0) z hzA2
      have hzC1 : z ∈ C 1 := hA_mem (hA_ne 1) z hzA2
      have hz_nA0 : z ∉ A 0 := Finset.disjoint_left.mp (hA_disj (by decide : (2 : Fin 3) ≠ 0)) hzA2
      have hz_nA1 : z ∉ A 1 := Finset.disjoint_left.mp (hA_disj (by decide : (2 : Fin 3) ≠ 1)) hzA2
      have hz_nD0 : z ∉ D 0 := Finset.disjoint_left.mp (hD_disj (by decide : (2 : Fin 3) ≠ 0)) hzD2
      have hz_nD1 : z ∉ D 1 := Finset.disjoint_left.mp (hD_disj (by decide : (2 : Fin 3) ≠ 1)) hzD2
      have hN0_sub : cycleNbrs (C 0) z ⊆ {b, c, d1} := fun y hy => by
        have h4 := hT_A (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide) hzA2 hd1 (fun h => hz_nD1 (h ▸ hd1)) hzC0 y hy
        simp only [mem_insert, mem_singleton] at h4 ⊢
        rcases h4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact (hz_nD0 ((hd_nbr_iff hzW).mp hy)).elim
        · exact Or.inr (Or.inr rfl)
      have hN1_sub1 : cycleNbrs (C 1) z ⊆ {b, c, d0} := fun y hy => by
        have h4 := hT_A (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide) hzA2 hd0 (fun h => hz_nD0 (h ▸ hd0)) hzC1 y hy
        simp only [mem_insert, mem_singleton] at h4 ⊢
        rcases h4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact (hz_nD1 ((hd_nbr_iff hzW).mp hy)).elim
        · exact Or.inr (Or.inr rfl)
      have hN1_sub2 : cycleNbrs (C 1) z ⊆ {b, c, a0} := fun y hy => by
        have h4 := hT_D (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide) hzD2 ha0 (fun h => hz_nA0 (h ▸ ha0)) hzC1 y hy
        simp only [mem_insert, mem_singleton] at h4 ⊢
        rcases h4 with rfl | rfl | rfl | rfl
        · exact (hz_nA1 ((ha_nbr_iff hzW).mp hy)).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      -- Since `N_0(z)` and `N_1(z)` are disjoint 2-sets, `N_1(z)` cannot be `⊆ {b, c}` (else `N_0(z) ⊆ {d1}`, card ≤ 1).
      have hex_out : ∃ w ∈ cycleNbrs (C 1) z, w ∉ ({b, c} : Finset V) := by
        by_contra hno; push Not at hno
        have hN1_bc : cycleNbrs (C 1) z ⊆ {b, c} := fun y hy => hno y hy
        have hN1_eq : cycleNbrs (C 1) z = {b, c} :=
          Finset.eq_of_subset_of_card_le hN1_bc
            (by rw [card_pair hbc_ne, card_cycleNbrs (hC_valid 1).1 (hC_valid 1).2 hzC1])
        have hN0_d1 : cycleNbrs (C 0) z ⊆ {d1} := fun y hy => by
          have h3 := hN0_sub hy; simp only [mem_insert, mem_singleton] at h3 ⊢
          rcases h3 with rfl | rfl | rfl
          · exact (Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) z) hy (by rw [hN1_eq]; simp)).elim
          · exact (Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) z) hy (by rw [hN1_eq]; simp)).elim
          · rfl
        have := (card_le_card hN0_d1).trans (by simp : ({d1} : Finset V).card ≤ 1)
        have := card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 hzC0; omega
      obtain ⟨w, hw1, hwnbc⟩ := hex_out
      have hwd0 : w = d0 := by
        have h3 := hN1_sub1 hw1; simp only [mem_insert, mem_singleton, not_or] at h3 hwnbc
        rcases h3 with rfl | rfl | rfl; exact (hwnbc.1 rfl).elim; exact (hwnbc.2 rfl).elim; rfl
      have hwa0 : w = a0 := by
        have h3 := hN1_sub2 hw1; simp only [mem_insert, mem_singleton, not_or] at h3 hwnbc
        rcases h3 with rfl | rfl | rfl; exact (hwnbc.1 rfl).elim; exact (hwnbc.2 rfl).elim; rfl
      have ha0_eq_d0 : a0 = d0 := hwa0.symm.trans hwd0
      rw [hwa0] at hw1
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hzD2, hD2_c]; omega : 0 < ((D 2).erase z).card)
      have hyD2 : y ∈ D 2 := mem_of_mem_erase hy
      have hyz : y ≠ z := (mem_erase.mp hy).1
      have hya0 : y ≠ a0 := fun h => by
        rw [ha0_eq_d0] at h; exact Finset.disjoint_left.mp (hD_disj (by decide : (0 : Fin 3) ≠ 2)) hd0 (h ▸ hyD2)
      have hz_nbr_a0 : z ∈ cycleNbrs (C 1) a0 := mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hw1)
      have h4 := hT_A (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide) ha0 hyD2 hya0 (hA_mem (hA_ne 1) a0 ha0) z hz_nbr_a0
      simp only [mem_insert, mem_singleton] at h4
      rcases h4 with rfl | rfl | rfl | rfl
      · exact hzW (by simp [W])
      · exact hzW (by simp [W])
      · exact hzW (by simp [W])
      · exact hyz rfl
    -- Step II.2: Capacity 2 at `{b, c}` in `C 0`!
    have hcap0 : ∑ v ∈ A 2 ∪ D 2, (cycleNbrs (C 0) v ∩ {b, c}).card ≤ 2 := by
      rw [sum_cycleNbrs_inter_pair (C 0) (A 2 ∪ D 2) hbc_ne]
      have hsub_b : cycleNbrs (C 0) b ∩ (A 2 ∪ D 2) ⊆ (cycleNbrs (C 0) b).erase d := fun v hv => by
        obtain ⟨h1, h2⟩ := mem_inter.mp hv
        have hvW : v ∉ W := by rcases mem_union.mp h2 with h | h <;> exact (mem_sdiff.mp h).2
        exact mem_erase.mpr ⟨fun h => hvW (by simp [W, h]), h1⟩
      have hsub_c : cycleNbrs (C 0) c ∩ (A 2 ∪ D 2) ⊆ (cycleNbrs (C 0) c).erase a := fun v hv => by
        obtain ⟨h1, h2⟩ := mem_inter.mp hv
        have hvW : v ∉ W := by rcases mem_union.mp h2 with h | h <;> exact (mem_sdiff.mp h).2
        exact mem_erase.mpr ⟨fun h => hvW (by simp [W, h]), h1⟩
      have hb_le : (cycleNbrs (C 0) b ∩ (A 2 ∪ D 2)).card ≤ 1 := by
        calc (cycleNbrs (C 0) b ∩ (A 2 ∪ D 2)).card ≤ ((cycleNbrs (C 0) b).erase d).card := card_le_card hsub_b
          _ = (cycleNbrs (C 0) b).card - 1 := card_erase_of_mem (mem_cycleNbrs_iff.mpr hbd0)
          _ = 1 := by rw [card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 (mem_of_mem_cycleSteps hbd0).1]
      have hc_le : (cycleNbrs (C 0) c ∩ (A 2 ∪ D 2)).card ≤ 1 := by
        calc (cycleNbrs (C 0) c ∩ (A 2 ∪ D 2)).card ≤ ((cycleNbrs (C 0) c).erase a).card := card_le_card hsub_c
          _ = (cycleNbrs (C 0) c).card - 1 := card_erase_of_mem (mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ hac0))
          _ = 1 := by rw [card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 (mem_of_mem_cycleSteps hac0).2]
      omega
    -- Every `z ∈ A 2` has `(cycleNbrs (C 0) z ∩ {b, c}).card ≥ 1` unless `z = d0` and `d1 ∈ cycleNbrs (C 0) d0`!
    have hA2_bc0 : ∀ z ∈ A 2, (z ≠ d0 ∨ d1 ∉ cycleNbrs (C 0) d0) →
        1 ≤ (cycleNbrs (C 0) z ∩ {b, c}).card := by
      intro z hzA2 hcond
      have hzW : z ∉ W := (mem_sdiff.mp hzA2).2
      have hzC0 : z ∈ C 0 := hA_mem (hA_ne 0) z hzA2
      have h2 : (cycleNbrs (C 0) z).card = 2 := card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 hzC0
      by_cases hzd1 : z = d1
      · subst z
        obtain ⟨z', hz'⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hzA2, hA2_c]; omega : 0 < ((A 2).erase d1).card)
        have hsub : cycleNbrs (C 0) d1 ⊆ {b, c, z'} := fun y hy => by
          have h4 := hT_D (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide) hd1 (mem_of_mem_erase hz') (mem_erase.mp hz').1 hzC0 y hy
          simp only [mem_insert, mem_singleton] at h4 ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact (Finset.disjoint_left.mp (hA_disj (by decide : (2 : Fin 3) ≠ 0)) hzA2 ((ha_nbr_iff hzW).mp hy)).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hsd : cycleNbrs (C 0) d1 \ {b, c} ⊆ {z'} := fun y hy => by
          obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
          have h3 := hsub h1; simp only [mem_insert, mem_singleton, not_or] at h3 h2' ⊢
          rcases h3 with rfl | rfl | rfl; exact (h2'.1 rfl).elim; exact (h2'.2 rfl).elim; rfl
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 0) d1) ({b, c} : Finset V)
        have := (card_le_card hsd).trans (by simp : ({z'} : Finset V).card ≤ 1); omega
      · have hsub : cycleNbrs (C 0) z ⊆ {b, c, d, d1} := fun y hy =>
          hT_A (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide) hzA2 hd1 (Ne.symm hzd1) hzC0 y hy
        by_cases hzd0 : z = d0
        · subst z
          have hd1_not : d1 ∉ cycleNbrs (C 0) d0 := by rcases hcond with h | h; exact (h rfl).elim; exact h
          have hsd : cycleNbrs (C 0) d0 \ {b, c} ⊆ {d} := fun y hy => by
            obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
            have h4 := hsub h1; simp only [mem_insert, mem_singleton, not_or] at h4 h2' ⊢
            rcases h4 with rfl | rfl | rfl | rfl
            · exact (h2'.1 rfl).elim
            · exact (h2'.2 rfl).elim
            · rfl
            · exact (hd1_not h1).elim
          have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 0) d0) ({b, c} : Finset V)
          have := (card_le_card hsd).trans (by simp : ({d} : Finset V).card ≤ 1); omega
        · have hsd : cycleNbrs (C 0) z \ {b, c} ⊆ {d1} := fun y hy => by
            obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
            have h4 := hsub h1; simp only [mem_insert, mem_singleton, not_or] at h4 h2' ⊢
            rcases h4 with rfl | rfl | rfl | rfl
            · exact (h2'.1 rfl).elim
            · exact (h2'.2 rfl).elim
            · exact (hzd0 (mem_singleton.mp (hd0_eq ▸ (hd_nbr_iff hzW).mp h1))).elim
            · rfl
          have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 0) z) ({b, c} : Finset V)
          have := (card_le_card hsd).trans (by simp : ({d1} : Finset V).card ≤ 1); omega
    -- Symmetrically every `w ∈ D 2` has `(cycleNbrs (C 0) w ∩ {b, c}).card ≥ 1` unless `w = a0` and `a1 ∈ cycleNbrs (C 0) a0`!
    have hD2_bc0 : ∀ w ∈ D 2, (w ≠ a0 ∨ a1 ∉ cycleNbrs (C 0) a0) →
        1 ≤ (cycleNbrs (C 0) w ∩ {b, c}).card := by
      intro w hwD2 hcond
      have hwW : w ∉ W := (mem_sdiff.mp hwD2).2
      have hwC0 : w ∈ C 0 := hD_mem (hD_ne 0) w hwD2
      have h2 : (cycleNbrs (C 0) w).card = 2 := card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 hwC0
      by_cases hwa1 : w = a1
      · subst w
        obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hwD2, hD2_c]; omega : 0 < ((D 2).erase a1).card)
        have hsub : cycleNbrs (C 0) a1 ⊆ {b, c, w'} := fun y hy => by
          have h4 := hT_A (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide) ha1 (mem_of_mem_erase hw') (mem_erase.mp hw').1 hwC0 y hy
          simp only [mem_insert, mem_singleton] at h4 ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact (Finset.disjoint_left.mp (hD_disj (by decide : (2 : Fin 3) ≠ 0)) hwD2 ((hd_nbr_iff hwW).mp hy)).elim
          · exact Or.inr (Or.inr rfl)
        have hsd : cycleNbrs (C 0) a1 \ {b, c} ⊆ {w'} := fun y hy => by
          obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
          have h3 := hsub h1; simp only [mem_insert, mem_singleton, not_or] at h3 h2' ⊢
          rcases h3 with rfl | rfl | rfl; exact (h2'.1 rfl).elim; exact (h2'.2 rfl).elim; rfl
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 0) a1) ({b, c} : Finset V)
        have := (card_le_card hsd).trans (by simp : ({w'} : Finset V).card ≤ 1); omega
      · have hsub : cycleNbrs (C 0) w ⊆ {a, b, c, a1} := fun y hy =>
          hT_D (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide) hwD2 ha1 (Ne.symm hwa1) hwC0 y hy
        by_cases hwa0 : w = a0
        · subst w
          have ha1_not : a1 ∉ cycleNbrs (C 0) a0 := by rcases hcond with h | h; exact (h rfl).elim; exact h
          have hsd : cycleNbrs (C 0) a0 \ {b, c} ⊆ {a} := fun y hy => by
            obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
            have h4 := hsub h1; simp only [mem_insert, mem_singleton, not_or] at h4 h2' ⊢
            rcases h4 with rfl | rfl | rfl | rfl
            · rfl
            · exact (h2'.1 rfl).elim
            · exact (h2'.2 rfl).elim
            · exact (ha1_not h1).elim
          have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 0) a0) ({b, c} : Finset V)
          have := (card_le_card hsd).trans (by simp : ({a} : Finset V).card ≤ 1); omega
        · have hsd : cycleNbrs (C 0) w \ {b, c} ⊆ {a1} := fun y hy => by
            obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
            have h4 := hsub h1; simp only [mem_insert, mem_singleton, not_or] at h4 h2' ⊢
            rcases h4 with rfl | rfl | rfl | rfl
            · exact (hwa0 (mem_singleton.mp (ha0_eq ▸ (ha_nbr_iff hwW).mp h1))).elim
            · exact (h2'.1 rfl).elim
            · exact (h2'.2 rfl).elim
            · rfl
          have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 0) w) ({b, c} : Finset V)
          have := (card_le_card hsd).trans (by simp : ({a1} : Finset V).card ≤ 1); omega
    -- Capacity 2 forces `d0 ∈ A 2`, `d1 ∈ N_0(d0)`, `a0 ∈ D 2`, `a1 ∈ N_0(a0)`!
    have hsum_split : ∑ v ∈ A 2 ∪ D 2, (cycleNbrs (C 0) v ∩ {b, c}).card =
        ∑ v ∈ A 2, (cycleNbrs (C 0) v ∩ {b, c}).card + ∑ v ∈ D 2, (cycleNbrs (C 0) v ∩ {b, c}).card :=
      Finset.sum_union hA2D2_disj
    have hsum_A2_ge : 1 ≤ ∑ v ∈ A 2, (cycleNbrs (C 0) v ∩ {b, c}).card := by
      obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A 2).card)
      have hex : ∃ z ∈ A 2, z ≠ d0 := by
        by_cases h : z1 = d0; exact ⟨z2, hz2, fun h2 => hz12 (h.trans h2.symm)⟩; exact ⟨z1, hz1, h⟩
      obtain ⟨z, hz, hzd⟩ := hex
      calc 1 ≤ (cycleNbrs (C 0) z ∩ {b, c}).card := hA2_bc0 z hz (Or.inl hzd)
        _ ≤ ∑ v ∈ A 2, (cycleNbrs (C 0) v ∩ {b, c}).card :=
            Finset.single_le_sum (f := fun v => (cycleNbrs (C 0) v ∩ {b, c}).card) (fun _ _ => Nat.zero_le _) hz
    have hsum_D2_ge : 1 ≤ ∑ v ∈ D 2, (cycleNbrs (C 0) v ∩ {b, c}).card := by
      obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (D 2).card)
      have hex : ∃ w ∈ D 2, w ≠ a0 := by
        by_cases h : w1 = a0; exact ⟨w2, hw2, fun h2 => hw12 (h.trans h2.symm)⟩; exact ⟨w1, hw1, h⟩
      obtain ⟨w, hw, hwa⟩ := hex
      calc 1 ≤ (cycleNbrs (C 0) w ∩ {b, c}).card := hD2_bc0 w hw (Or.inl hwa)
        _ ≤ ∑ v ∈ D 2, (cycleNbrs (C 0) v ∩ {b, c}).card :=
            Finset.single_le_sum (f := fun v => (cycleNbrs (C 0) v ∩ {b, c}).card) (fun _ _ => Nat.zero_le _) hw
    have hsum_A2_eq1 : ∑ v ∈ A 2, (cycleNbrs (C 0) v ∩ {b, c}).card = 1 := by omega
    have hsum_D2_eq1 : ∑ v ∈ D 2, (cycleNbrs (C 0) v ∩ {b, c}).card = 1 := by omega
    have hd0_A2 : d0 ∈ A 2 ∧ d1 ∈ cycleNbrs (C 0) d0 := by
      by_contra hnot
      have hge2 : 2 ≤ ∑ v ∈ A 2, (cycleNbrs (C 0) v ∩ {b, c}).card := by
        calc 2 = ∑ _v ∈ A 2, 1 := by simp [hA2_c]
          _ ≤ ∑ v ∈ A 2, (cycleNbrs (C 0) v ∩ {b, c}).card :=
              Finset.sum_le_sum fun v hv => hA2_bc0 v hv (by
                by_cases h : v = d0
                · right; intro hd1'; exact hnot ⟨h ▸ hv, hd1'⟩
                · exact Or.inl h)
      omega
    have ha0_D2 : a0 ∈ D 2 ∧ a1 ∈ cycleNbrs (C 0) a0 := by
      by_contra hnot
      have hge2 : 2 ≤ ∑ v ∈ D 2, (cycleNbrs (C 0) v ∩ {b, c}).card := by
        calc 2 = ∑ _v ∈ D 2, 1 := by simp [hD2_c]
          _ ≤ ∑ v ∈ D 2, (cycleNbrs (C 0) v ∩ {b, c}).card :=
              Finset.sum_le_sum fun v hv => hD2_bc0 v hv (by
                by_cases h : v = a0
                · right; intro ha1'; exact hnot ⟨h ▸ hv, ha1'⟩
                · exact Or.inl h)
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hd0_A2.1, hA2_c]; omega : 0 < ((A 2).erase d0).card)
    have huA2 : u ∈ A 2 := mem_of_mem_erase hu
    have hud0 : u ≠ d0 := (mem_erase.mp hu).1
    have hA2_eq : A 2 = {d0, u} :=
      (Finset.eq_of_subset_of_card_le
        (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hd0_A2.1; exact huA2)
        (by rw [card_pair hud0.symm, hA2_c])).symm
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha0_D2.1, hD2_c]; omega : 0 < ((D 2).erase a0).card)
    have hvD2 : v ∈ D 2 := mem_of_mem_erase hv
    have hva0 : v ≠ a0 := (mem_erase.mp hv).1
    have hD2_eq : D 2 = {a0, v} :=
      (Finset.eq_of_subset_of_card_le
        (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact ha0_D2.1; exact hvD2)
        (by rw [card_pair hva0.symm, hD2_c])).symm
    -- Step II.3: Count `{b, c}` incidences in `C 1` (capacity ≤ 4) to force `u ≠ d1` and `v ≠ a1`!
    have hcap1 : ∑ x ∈ A 2 ∪ D 2, (cycleNbrs (C 1) x ∩ {b, c}).card ≤ 4 := by
      rw [sum_cycleNbrs_inter_pair (C 1) (A 2 ∪ D 2) hbc_ne]
      have h1 := (card_le_card (inter_subset_left (s₁ := cycleNbrs (C 1) b) (s₂ := A 2 ∪ D 2))).trans
        (card_cycleNbrs_le_two (hC_valid 1).1 (hC_valid 1).2 b)
      have h2 := (card_le_card (inter_subset_left (s₁ := cycleNbrs (C 1) c) (s₂ := A 2 ∪ D 2))).trans
        (card_cycleNbrs_le_two (hC_valid 1).1 (hC_valid 1).2 c)
      omega
    have hA2_bc1 : (if u = d1 then 3 else 2) ≤ ∑ x ∈ A 2, (cycleNbrs (C 1) x ∩ {b, c}).card := by
      rw [hA2_eq, Finset.sum_pair hud0.symm]
      have hd0W : d0 ∉ W := (mem_sdiff.mp hd0).2
      have huW : u ∉ W := (mem_sdiff.mp huA2).2
      have hd0C1 : d0 ∈ C 1 := hD_mem (hD_ne 1) d0 hd0
      have huC1 : u ∈ C 1 := hA_mem (hA_ne 1) u huA2
      have hd0_sub : cycleNbrs (C 1) d0 ⊆ {b, c, u} := fun y hy => by
        have h4 := hT_D (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide) hd0 huA2 hud0 hd0C1 y hy
        simp only [mem_insert, mem_singleton] at h4 ⊢
        rcases h4 with rfl | rfl | rfl | rfl
        · exact (Finset.disjoint_left.mp (hA_disj (by decide : (2 : Fin 3) ≠ 1)) hd0_A2.1 ((ha_nbr_iff hd0W).mp hy)).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hd0_2 : (cycleNbrs (C 1) d0).card = 2 := card_cycleNbrs (hC_valid 1).1 (hC_valid 1).2 hd0C1
      have hu_2 : (cycleNbrs (C 1) u).card = 2 := card_cycleNbrs (hC_valid 1).1 (hC_valid 1).2 huC1
      by_cases hud1 : u = d1
      · rw [if_pos hud1]
        -- `d0 d1 ∈ C 0` is unavailable in `C 1`, so `N_1(d0) = {b, c}` (2 edges) and `N_1(d1) ⊆ {b, c, d}` (≥ 1 edge)!
        have hu_not1 : u ∉ cycleNbrs (C 1) d0 :=
          Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) d0)
            (hud1 ▸ hd0_A2.2)
        have hd0_bc : cycleNbrs (C 1) d0 ⊆ {b, c} := fun y hy => by
          have h3 := hd0_sub hy; simp only [mem_insert, mem_singleton] at h3 ⊢
          rcases h3 with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (hu_not1 hy).elim
        have hd0_cnt : (cycleNbrs (C 1) d0 ∩ {b, c}).card = 2 := by
          rw [Finset.inter_eq_left.mpr hd0_bc, hd0_2]
        have hu_sub : cycleNbrs (C 1) u ⊆ {b, c, d} := fun y hy => by
          have h4 := hT_A (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide) huA2 hd0 hud0.symm huC1 y hy
          simp only [mem_insert, mem_singleton] at h4 ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact (hu_not1 (mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hy))).elim
        have hu_sd : cycleNbrs (C 1) u \ {b, c} ⊆ {d} := fun y hy => by
          obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
          have h3 := hu_sub h1; simp only [mem_insert, mem_singleton, not_or] at h3 h2' ⊢
          rcases h3 with rfl | rfl | rfl; exact (h2'.1 rfl).elim; exact (h2'.2 rfl).elim; rfl
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 1) u) ({b, c} : Finset V)
        have := (card_le_card hu_sd).trans (by simp : ({d} : Finset V).card ≤ 1); omega
      · rw [if_neg hud1]
        have hd0_sd : cycleNbrs (C 1) d0 \ {b, c} ⊆ {u} := fun y hy => by
          obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
          have h3 := hd0_sub h1; simp only [mem_insert, mem_singleton, not_or] at h3 h2' ⊢
          rcases h3 with rfl | rfl | rfl; exact (h2'.1 rfl).elim; exact (h2'.2 rfl).elim; rfl
        have hu_sub : cycleNbrs (C 1) u ⊆ {b, c, d0} := fun y hy => by
          have h4 := hT_A (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide) huA2 hd0 hud0.symm huC1 y hy
          simp only [mem_insert, mem_singleton] at h4 ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact (hud1 (mem_singleton.mp (hd1_eq ▸ (hd_nbr_iff huW).mp hy))).elim
          · exact Or.inr (Or.inr rfl)
        have hu_sd : cycleNbrs (C 1) u \ {b, c} ⊆ {d0} := fun y hy => by
          obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
          have h3 := hu_sub h1; simp only [mem_insert, mem_singleton, not_or] at h3 h2' ⊢
          rcases h3 with rfl | rfl | rfl; exact (h2'.1 rfl).elim; exact (h2'.2 rfl).elim; rfl
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 1) d0) ({b, c} : Finset V)
        have := (card_le_card hd0_sd).trans (by simp : ({u} : Finset V).card ≤ 1)
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 1) u) ({b, c} : Finset V)
        have := (card_le_card hu_sd).trans (by simp : ({d0} : Finset V).card ≤ 1); omega
    have hD2_bc1 : (if v = a1 then 3 else 2) ≤ ∑ x ∈ D 2, (cycleNbrs (C 1) x ∩ {b, c}).card := by
      rw [hD2_eq, Finset.sum_pair hva0.symm]
      have ha0W : a0 ∉ W := (mem_sdiff.mp ha0).2
      have hvW : v ∉ W := (mem_sdiff.mp hvD2).2
      have ha0C1 : a0 ∈ C 1 := hA_mem (hA_ne 1) a0 ha0
      have hvC1 : v ∈ C 1 := hD_mem (hD_ne 1) v hvD2
      have ha0_sub : cycleNbrs (C 1) a0 ⊆ {b, c, v} := fun y hy => by
        have h4 := hT_A (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide) ha0 hvD2 hva0 ha0C1 y hy
        simp only [mem_insert, mem_singleton] at h4 ⊢
        rcases h4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact (Finset.disjoint_left.mp (hD_disj (by decide : (2 : Fin 3) ≠ 1)) ha0_D2.1 ((hd_nbr_iff ha0W).mp hy)).elim
        · exact Or.inr (Or.inr rfl)
      have ha0_2 : (cycleNbrs (C 1) a0).card = 2 := card_cycleNbrs (hC_valid 1).1 (hC_valid 1).2 ha0C1
      have hv_2 : (cycleNbrs (C 1) v).card = 2 := card_cycleNbrs (hC_valid 1).1 (hC_valid 1).2 hvC1
      by_cases hva1 : v = a1
      · rw [if_pos hva1]
        have hv_not1 : v ∉ cycleNbrs (C 1) a0 :=
          Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) a0)
            (hva1 ▸ ha0_D2.2)
        have ha0_bc : cycleNbrs (C 1) a0 ⊆ {b, c} := fun y hy => by
          have h3 := ha0_sub hy; simp only [mem_insert, mem_singleton] at h3 ⊢
          rcases h3 with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (hv_not1 hy).elim
        have ha0_cnt : (cycleNbrs (C 1) a0 ∩ {b, c}).card = 2 := by
          rw [Finset.inter_eq_left.mpr ha0_bc, ha0_2]
        have hv_sub : cycleNbrs (C 1) v ⊆ {a, b, c} := fun y hy => by
          have h4 := hT_D (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide) hvD2 ha0 hva0.symm hvC1 y hy
          simp only [mem_insert, mem_singleton] at h4 ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact (hv_not1 (mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hy))).elim
        have hv_sd : cycleNbrs (C 1) v \ {b, c} ⊆ {a} := fun y hy => by
          obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
          have h3 := hv_sub h1; simp only [mem_insert, mem_singleton, not_or] at h3 h2' ⊢
          rcases h3 with rfl | rfl | rfl; rfl; exact (h2'.1 rfl).elim; exact (h2'.2 rfl).elim
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 1) v) ({b, c} : Finset V)
        have := (card_le_card hv_sd).trans (by simp : ({a} : Finset V).card ≤ 1); omega
      · rw [if_neg hva1]
        have ha0_sd : cycleNbrs (C 1) a0 \ {b, c} ⊆ {v} := fun y hy => by
          obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
          have h3 := ha0_sub h1; simp only [mem_insert, mem_singleton, not_or] at h3 h2' ⊢
          rcases h3 with rfl | rfl | rfl; exact (h2'.1 rfl).elim; exact (h2'.2 rfl).elim; rfl
        have hv_sub : cycleNbrs (C 1) v ⊆ {b, c, a0} := fun y hy => by
          have h4 := hT_D (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide) hvD2 ha0 hva0.symm hvC1 y hy
          simp only [mem_insert, mem_singleton] at h4 ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact (hva1 (mem_singleton.mp (ha1_eq ▸ (ha_nbr_iff hvW).mp hy))).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hv_sd : cycleNbrs (C 1) v \ {b, c} ⊆ {a0} := fun y hy => by
          obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
          have h3 := hv_sub h1; simp only [mem_insert, mem_singleton, not_or] at h3 h2' ⊢
          rcases h3 with rfl | rfl | rfl; exact (h2'.1 rfl).elim; exact (h2'.2 rfl).elim; rfl
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 1) a0) ({b, c} : Finset V)
        have := (card_le_card ha0_sd).trans (by simp : ({v} : Finset V).card ≤ 1)
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 1) v) ({b, c} : Finset V)
        have := (card_le_card hv_sd).trans (by simp : ({a0} : Finset V).card ≤ 1); omega
    rw [Finset.sum_union hA2D2_disj] at hcap1
    have hva1_ne : v ≠ a1 := by intro h; rw [if_pos h] at hD2_bc1; split_ifs at hA2_bc1 <;> omega
    have ha1_not_D2 : a1 ∉ D 2 := by
      rw [hD2_eq]; simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp (hA_disj (by decide : (1 : Fin 3) ≠ 0)) ha1 (h ▸ ha0), hva1_ne.symm⟩
    have ha1_not_A2 : a1 ∉ A 2 := Finset.disjoint_left.mp (hA_disj (by decide : (1 : Fin 3) ≠ 2)) ha1
    have ha1_ne_d0 : a1 ≠ d0 := fun h => ha1_not_A2 (h ▸ hd0_A2.1)
    have ha1_not_U : a1 ∉ A 2 ∪ D 2 := fun h => by rcases mem_union.mp h with h1 | h2; exact ha1_not_A2 h1; exact ha1_not_D2 h2
    -- `a1 ∈ A 1` sends 2 edges to `{b, c}` in `C 0`, exceeding capacity 2!
    have ha1C0 : a1 ∈ C 0 := hA_mem (hA_ne 0) a1 ha1
    have ha1W : a1 ∉ W := (mem_sdiff.mp ha1).2
    have ha1_bc0 : cycleNbrs (C 0) a1 ⊆ {b, c} := fun y hy => by
      have h3 := hT_A_two (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide) ha1 ha1C0 ha1_not_D2 (by omega) hy
      simp only [mem_insert, mem_singleton] at h3 ⊢
      rcases h3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (ha1_ne_d0 (mem_singleton.mp (hd0_eq ▸ (hd_nbr_iff ha1W).mp hy))).elim
    have ha1_cnt : (cycleNbrs (C 0) a1 ∩ {b, c}).card = 2 := by
      rw [Finset.inter_eq_left.mpr ha1_bc0, card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 ha1C0]
    have hcap0' : ∑ x ∈ insert a1 (A 2 ∪ D 2), (cycleNbrs (C 0) x ∩ {b, c}).card ≤ 2 := by
      rw [sum_cycleNbrs_inter_pair (C 0) (insert a1 (A 2 ∪ D 2)) hbc_ne]
      have hsub_b : cycleNbrs (C 0) b ∩ insert a1 (A 2 ∪ D 2) ⊆ (cycleNbrs (C 0) b).erase d := fun x hx => by
        obtain ⟨h1, h2⟩ := mem_inter.mp hx
        have hxW : x ∉ W := by
          rcases mem_insert.mp h2 with rfl | hu'
          · exact ha1W
          · rcases mem_union.mp hu' with h | h <;> exact (mem_sdiff.mp h).2
        exact mem_erase.mpr ⟨fun h => hxW (by simp [W, h]), h1⟩
      have hsub_c : cycleNbrs (C 0) c ∩ insert a1 (A 2 ∪ D 2) ⊆ (cycleNbrs (C 0) c).erase a := fun x hx => by
        obtain ⟨h1, h2⟩ := mem_inter.mp hx
        have hxW : x ∉ W := by
          rcases mem_insert.mp h2 with rfl | hu'
          · exact ha1W
          · rcases mem_union.mp hu' with h | h <;> exact (mem_sdiff.mp h).2
        exact mem_erase.mpr ⟨fun h => hxW (by simp [W, h]), h1⟩
      have hb_le : (cycleNbrs (C 0) b ∩ insert a1 (A 2 ∪ D 2)).card ≤ 1 := by
        calc _ ≤ ((cycleNbrs (C 0) b).erase d).card := card_le_card hsub_b
          _ = (cycleNbrs (C 0) b).card - 1 := card_erase_of_mem (mem_cycleNbrs_iff.mpr hbd0)
          _ = 1 := by rw [card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 (mem_of_mem_cycleSteps hbd0).1]
      have hc_le : (cycleNbrs (C 0) c ∩ insert a1 (A 2 ∪ D 2)).card ≤ 1 := by
        calc _ ≤ ((cycleNbrs (C 0) c).erase a).card := card_le_card hsub_c
          _ = (cycleNbrs (C 0) c).card - 1 := card_erase_of_mem (mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ hac0))
          _ = 1 := by rw [card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 (mem_of_mem_cycleSteps hac0).2]
      omega
    rw [Finset.sum_insert ha1_not_U, hsum_split, ha1_cnt, hsum_A2_eq1, hsum_D2_eq1] at hcap0'
    omega
  · -- **Dist III (`ac ∈ C 0`, `bd ∈ C 1`, `ad` absent):** `|A| = (1, 2, 2)`, `|D| = (2, 1, 2)`.
    have hA1 : (A 1).card = 2 := by
      rw [hA_card 1, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) hac0), if_neg (hno_ad 1)]
    have hA2 : (A 2).card = 2 := by
      rw [hA_card 2, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 2) hac0), if_neg (hno_ad 2)]
    have hD0 : (D 0).card = 2 := by
      rw [hD_card 0, if_neg (hno_ad 0), if_neg (three_cycles_edge_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 0) hbd1)]
    have hD1 : (D 1).card = 1 := by rw [hD_card 1, if_neg (hno_ad 1), if_pos hbd1]
    have hD2 : (D 2).card = 2 := by
      rw [hD_card 2, if_neg (hno_ad 2), if_neg (three_cycles_edge_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 2) hbd1)]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hD1
    have hu1 : u ∈ D 1 := hu_eq ▸ mem_singleton_self u
    have huW : u ∉ W := (mem_sdiff.mp hu1).2
    -- Every `z ∈ D 0` has `cycleNbrs (C 0) z = {d, u}`!
    have hD0_nbrs : ∀ z ∈ D 0, cycleNbrs (C 0) z = {d, u} := by
      intro z hz0
      have ⟨hz12, hnb, hnc⟩ := hD0_uses_bc hA1 hA2 (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) z hz0
      have hzC0 : z ∈ C 0 := (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp (mem_sdiff.mp hz0).1)).2
      have hzu : z ≠ u := fun h => Finset.disjoint_left.mp (hD_disj (by decide : (0 : Fin 3) ≠ 1)) hz0 (h ▸ hu1)
      have hz_A2 : z ∈ A 2 := by
        rcases hz12 with hz1 | hz2
        · have hsub := hT_A_two (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide) hz1 hzC0
            (Finset.disjoint_left.mp (hD_disj (by decide : (0 : Fin 3) ≠ 2)) hz0) (by omega)
          have hsub_d : cycleNbrs (C 0) z ⊆ {d} := fun y hy => by
            have h3 := hsub hy; simp only [mem_insert, mem_singleton] at h3 ⊢
            rcases h3 with rfl | rfl | rfl; exact (hnb hy).elim; exact (hnc hy).elim; rfl
          have := card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 hzC0
          have := (card_le_card hsub_d).trans (by simp : ({d} : Finset V).card ≤ 1); omega
        · exact hz2
      have hsub_du : cycleNbrs (C 0) z ⊆ {d, u} := fun y hy => by
        have h4 := hT_A (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide) hz_A2 hu1 hzu.symm hzC0 y hy
        simp only [mem_insert, mem_singleton] at h4 ⊢
        rcases h4 with rfl | rfl | rfl | rfl
        · exact (hnb hy).elim
        · exact (hnc hy).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hdu : d ≠ u := fun h => huW (by simp [W, h])
      exact Finset.eq_of_subset_of_card_le hsub_du
        (by rw [card_pair hdu, card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 hzC0])
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < (D 0).card)
    have hD0_eq : D 0 = {z1, z2} :=
      (Finset.eq_of_subset_of_card_le
        (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
        (by rw [card_pair hz12, hD0])).symm
    have hz1W : z1 ∉ W := (mem_sdiff.mp hz1).2
    have hz2W : z2 ∉ W := (mem_sdiff.mp hz2).2
    -- Closed 4-cycle `{d, z1, u, z2}` in `C 0` omits `c ∈ C 0`!
    have hdz1 : s(d, z1) ∈ cycleSteps (C 0) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hz1).1
    have hdz2 : s(d, z2) ∈ cycleSteps (C 0) := mem_cycleNbrs_iff.mp (mem_sdiff.mp hz2).1
    have huz1 : s(u, z1) ∈ cycleSteps (C 0) := by
      rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp (by rw [hD0_nbrs z1 hz1]; simp)
    have huz2 : s(u, z2) ∈ cycleSteps (C 0) := by
      rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp (by rw [hD0_nbrs z2 hz2]; simp)
    have hclosed : ∀ v ∈ C 0, v ∈ ({d, z1, u, z2} : Finset V) →
        ∀ y, s(v, y) ∈ cycleSteps (C 0) → y ∈ ({d, z1, u, z2} : Finset V) := by
      intro v hv hv4 y hvy
      have hy_nbr : y ∈ cycleNbrs (C 0) v := mem_cycleNbrs_iff.mpr hvy
      have h2 : (cycleNbrs (C 0) v).card = 2 := card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 hv
      have hpair_eq : ∀ p q : V, p ≠ q → s(v, p) ∈ cycleSteps (C 0) → s(v, q) ∈ cycleSteps (C 0) →
          y = p ∨ y = q := by
        intro p q hpq hp hq
        have hsub : ({p, q} : Finset V) ⊆ cycleNbrs (C 0) v := by
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl <;> exact mem_cycleNbrs_iff.mpr ‹_›
        have heq : cycleNbrs (C 0) v = {p, q} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [card_pair hpq, h2])).symm
        rw [heq] at hy_nbr; simpa using hy_nbr
      simp only [mem_insert, mem_singleton] at hv4 ⊢
      rcases hv4 with hvd | hvz1 | hvu | hvz2
      · subst v; rcases hpair_eq z1 z2 hz12 hdz1 hdz2 with rfl | rfl <;> simp
      · subst v; rw [hD0_nbrs z1 hz1] at hy_nbr; simp only [mem_insert, mem_singleton] at hy_nbr
        rcases hy_nbr with rfl | rfl <;> simp
      · subst v; rcases hpair_eq z1 z2 hz12 huz1 huz2 with rfl | rfl <;> simp
      · subst v; rw [hD0_nbrs z2 hz2] at hy_nbr; simp only [mem_insert, mem_singleton] at hy_nbr
        rcases hy_nbr with rfl | rfl <;> simp
    have hc4 : c ∈ ({d, z1, u, z2} : Finset V) :=
      cycle_closed_subset (hC_valid 0).1 (hC_valid 0).2 (fun v => v ∈ ({d, z1, u, z2} : Finset V))
        ⟨d, (hmem 0).2.1, by simp⟩ hclosed c (mem_of_mem_cycleSteps hac0).2
    simp only [mem_insert, mem_singleton] at hc4
    rcases hc4 with h | h | h | h
    · exact hcd_ne h
    · exact hz1W (by simp [W, h])
    · exact huW (by simp [W, h])
    · exact hz2W (by simp [W, h])
  · -- **Dist IV-a (`ac ∈ C 0`, `bd ∈ C 1`, `ad ∈ C 2`):** `|A| = (1, 2, 1)`, `|D| = (2, 1, 1)`.
    have hA0_c : (A 0).card = 1 := by
      rw [hA_card 0, if_pos hac0, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (2 : Fin 3) ≠ 0) had2)]
    have hA1_c : (A 1).card = 2 := by
      rw [hA_card 1, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) hac0),
        if_neg (three_cycles_edge_disjoint hC_disj (by decide : (2 : Fin 3) ≠ 1) had2)]
    have hA2_c : (A 2).card = 1 := by
      rw [hA_card 2, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 2) hac0), if_pos had2]
    have hD0_c : (D 0).card = 2 := by
      rw [hD_card 0, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (2 : Fin 3) ≠ 0) had2),
        if_neg (three_cycles_edge_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 0) hbd1)]
    have hD1_c : (D 1).card = 1 := by
      rw [hD_card 1, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (2 : Fin 3) ≠ 1) had2), if_pos hbd1]
    have hD2_c : (D 2).card = 1 := by
      rw [hD_card 2, if_pos had2, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 2) hbd1)]
    obtain ⟨a0, ha0_eq⟩ := Finset.card_eq_one.mp hA0_c
    obtain ⟨a2, ha2_eq⟩ := Finset.card_eq_one.mp hA2_c
    obtain ⟨d1, hd1_eq⟩ := Finset.card_eq_one.mp hD1_c
    obtain ⟨d2, hd2_eq⟩ := Finset.card_eq_one.mp hD2_c
    have ha0 : a0 ∈ A 0 := ha0_eq ▸ mem_singleton_self a0
    have ha2 : a2 ∈ A 2 := ha2_eq ▸ mem_singleton_self a2
    have hd1 : d1 ∈ D 1 := hd1_eq ▸ mem_singleton_self d1
    have hd2 : d2 ∈ D 2 := hd2_eq ▸ mem_singleton_self d2
    have hA_ne : ∀ i : Fin 3, (A i).Nonempty := fun i => Finset.card_pos.mp (by
      match i with
      | 0 => rw [hA0_c]; omega
      | 1 => rw [hA1_c]; omega
      | 2 => rw [hA2_c]; omega)
    have hD_ne : ∀ i : Fin 3, (D i).Nonempty := fun i => Finset.card_pos.mp (by
      match i with
      | 0 => rw [hD0_c]; omega
      | 1 => rw [hD1_c]; omega
      | 2 => rw [hD2_c]; omega)
    -- Bound `{b, c}` edges in `C 2` for `v ∈ A 1 \ D 0` and `u ∈ D 0 \ A 1`!
    have hA1_diff : ∀ v ∈ A 1, v ∉ D 0 →
        (if v = d2 then 1 else 2) ≤ (cycleNbrs (C 2) v ∩ {b, c}).card := by
      intro v hvA1 hvD0
      have hvC2 : v ∈ C 2 := hA_mem (hA_ne 2) v hvA1
      have hvW : v ∉ W := (mem_sdiff.mp hvA1).2
      have hsub := hT_A_two (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide) hvA1 hvC2 hvD0 (by omega)
      have h2 : (cycleNbrs (C 2) v).card = 2 := card_cycleNbrs (hC_valid 2).1 (hC_valid 2).2 hvC2
      by_cases hvd2 : v = d2
      · rw [if_pos hvd2]
        have hsd : cycleNbrs (C 2) v \ {b, c} ⊆ {d} := fun y hy => by
          obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
          have h3 := hsub h1; simp only [mem_insert, mem_singleton, not_or] at h3 h2' ⊢
          rcases h3 with rfl | rfl | rfl; exact (h2'.1 rfl).elim; exact (h2'.2 rfl).elim; rfl
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 2) v) ({b, c} : Finset V)
        have := (card_le_card hsd).trans (by simp : ({d} : Finset V).card ≤ 1); omega
      · rw [if_neg hvd2]
        have hbc : cycleNbrs (C 2) v ⊆ {b, c} := fun y hy => by
          have h3 := hsub hy; simp only [mem_insert, mem_singleton] at h3 ⊢
          rcases h3 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hvd2 (mem_singleton.mp (hd2_eq ▸ (hd_nbr_iff hvW).mp hy))).elim
        rw [Finset.inter_eq_left.mpr hbc, h2]
    have hD0_diff : ∀ u ∈ D 0, u ∉ A 1 →
        (if u = a2 then 1 else 2) ≤ (cycleNbrs (C 2) u ∩ {b, c}).card := by
      intro u huD0 huA1
      have huC2 : u ∈ C 2 := hD_mem (hD_ne 2) u huD0
      have huW : u ∉ W := (mem_sdiff.mp huD0).2
      have hsub := hT_D_two (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide) huD0 huC2 huA1 (by omega)
      have h2 : (cycleNbrs (C 2) u).card = 2 := card_cycleNbrs (hC_valid 2).1 (hC_valid 2).2 huC2
      by_cases hua2 : u = a2
      · rw [if_pos hua2]
        have hsd : cycleNbrs (C 2) u \ {b, c} ⊆ {a} := fun y hy => by
          obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
          have h3 := hsub h1; simp only [mem_insert, mem_singleton, not_or] at h3 h2' ⊢
          rcases h3 with rfl | rfl | rfl; rfl; exact (h2'.1 rfl).elim; exact (h2'.2 rfl).elim
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 2) u) ({b, c} : Finset V)
        have := (card_le_card hsd).trans (by simp : ({a} : Finset V).card ≤ 1); omega
      · rw [if_neg hua2]
        have hbc : cycleNbrs (C 2) u ⊆ {b, c} := fun y hy => by
          have h3 := hsub hy; simp only [mem_insert, mem_singleton] at h3 ⊢
          rcases h3 with rfl | rfl | rfl
          · exact (hua2 (mem_singleton.mp (ha2_eq ▸ (ha_nbr_iff huW).mp hy))).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        rw [Finset.inter_eq_left.mpr hbc, h2]
    have hcap2 : ∀ S : Finset V, ∑ v ∈ S, (cycleNbrs (C 2) v ∩ {b, c}).card ≤ 4 := by
      intro S; rw [sum_cycleNbrs_inter_pair (C 2) S hbc_ne]
      have h1 := (card_le_card (inter_subset_left (s₁ := cycleNbrs (C 2) b) (s₂ := S))).trans
        (card_cycleNbrs_le_two (hC_valid 2).1 (hC_valid 2).2 b)
      have h2 := (card_le_card (inter_subset_left (s₁ := cycleNbrs (C 2) c) (s₂ := S))).trans
        (card_cycleNbrs_le_two (hC_valid 2).1 (hC_valid 2).2 c)
      omega
    have hinter_le2 : (A 1 ∩ D 0).card ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq hA1_c)
    by_cases hI0 : (A 1 ∩ D 0).card = 0
    · -- Subcase `A 1 ∩ D 0 = ∅`: sum over `A 1 ∪ D 0` is ≥ 3 + 3 = 6 > 4!
      have hdisj : Disjoint (A 1) (D 0) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hI0)
      have hsumA1 : 3 ≤ ∑ v ∈ A 1, (cycleNbrs (C 2) v ∩ {b, c}).card := by
        obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A 1).card)
        have hEq : A 1 = {v1, v2} := (Finset.eq_of_subset_of_card_le
          (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
          (by rw [card_pair hv12, hA1_c])).symm
        rw [hEq, Finset.sum_pair hv12]
        have h1 := hA1_diff v1 hv1 (Finset.disjoint_left.mp hdisj hv1)
        have h2 := hA1_diff v2 hv2 (Finset.disjoint_left.mp hdisj hv2)
        split_ifs at h1 h2 with hc1 hc2
        · exact (hv12 (hc1.trans hc2.symm)).elim
        · omega
        · omega
        · omega
      have hsumD0 : 3 ≤ ∑ u ∈ D 0, (cycleNbrs (C 2) u ∩ {b, c}).card := by
        obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (D 0).card)
        have hEq : D 0 = {u1, u2} := (Finset.eq_of_subset_of_card_le
          (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
          (by rw [card_pair hu12, hD0_c])).symm
        rw [hEq, Finset.sum_pair hu12]
        have h1 := hD0_diff u1 hu1 (Finset.disjoint_right.mp hdisj hu1)
        have h2 := hD0_diff u2 hu2 (Finset.disjoint_right.mp hdisj hu2)
        split_ifs at h1 h2 with hc1 hc2
        · exact (hu12 (hc1.trans hc2.symm)).elim
        · omega
        · omega
        · omega
      have hc := hcap2 (A 1 ∪ D 0)
      rw [Finset.sum_union hdisj] at hc; omega
    · by_cases hI1 : (A 1 ∩ D 0).card = 1
      · -- Subcase `|A 1 ∩ D 0| = 1`: closed 7-cycle `{a, b, c, d, z, a2, d2}` in `C 2` omits `a0 ∈ C 2`!
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hI1
        have hz_in : z ∈ A 1 ∩ D 0 := hz_eq ▸ mem_singleton_self z
        obtain ⟨hzA1, hzD0⟩ := mem_inter.mp hz_in
        obtain ⟨x', hx'⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hzA1, hA1_c]; omega : 0 < ((A 1).erase z).card)
        obtain ⟨y', hy'⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hzD0, hD0_c]; omega : 0 < ((D 0).erase z).card)
        have hx'A1 : x' ∈ A 1 := mem_of_mem_erase hx'
        have hx'z : x' ≠ z := (mem_erase.mp hx').1
        have hy'D0 : y' ∈ D 0 := mem_of_mem_erase hy'
        have hy'z : y' ≠ z := (mem_erase.mp hy').1
        have hx'_notD0 : x' ∉ D 0 := fun h => hx'z (mem_singleton.mp (hz_eq ▸ mem_inter.mpr ⟨hx'A1, h⟩))
        have hy'_notA1 : y' ∉ A 1 := fun h => hy'z (mem_singleton.mp (hz_eq ▸ mem_inter.mpr ⟨h, hy'D0⟩))
        have hx'y' : x' ≠ y' := fun h => hx'_notD0 (h ▸ hy'D0)
        -- `N_2(z) = {b, c}`!
        have hzC2 : z ∈ C 2 := hA_mem (hA_ne 2) z hzA1
        have hzW : z ∉ W := (mem_sdiff.mp hzA1).2
        have hz_nA2 : z ∉ A 2 := Finset.disjoint_left.mp (hA_disj (by decide : (1 : Fin 3) ≠ 2)) hzA1
        have hz_nD2 : z ∉ D 2 := Finset.disjoint_left.mp (hD_disj (by decide : (0 : Fin 3) ≠ 2)) hzD0
        have hz_bc2 : cycleNbrs (C 2) z ⊆ {b, c} := fun w hw => by
          have h1 := hT_A (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide) hzA1 hy'D0 hy'z hzC2 w hw
          have h2 := hT_D (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide) hzD0 hx'A1 hx'z hzC2 w hw
          simp only [mem_insert, mem_singleton] at h1 h2 ⊢
          rcases h1 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hz_nD2 ((hd_nbr_iff hzW).mp hw)).elim
          · rcases h2 with rfl | rfl | rfl | hEq
            · exact (hz_nA2 ((ha_nbr_iff hzW).mp hw)).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hx'y' hEq.symm).elim
        have hz_eq_bc : cycleNbrs (C 2) z = {b, c} :=
          Finset.eq_of_subset_of_card_le hz_bc2
            (by rw [card_pair hbc_ne, card_cycleNbrs (hC_valid 2).1 (hC_valid 2).2 hzC2])
        have hz_cnt2 : (cycleNbrs (C 2) z ∩ {b, c}).card = 2 := by rw [hz_eq_bc, Finset.inter_self, card_pair hbc_ne]
        have hS_cap := hcap2 {z, x', y'}
        have hsum3 : ∑ w ∈ ({z, x', y'} : Finset V), (cycleNbrs (C 2) w ∩ {b, c}).card =
            (cycleNbrs (C 2) z ∩ {b, c}).card + (cycleNbrs (C 2) x' ∩ {b, c}).card +
            (cycleNbrs (C 2) y' ∩ {b, c}).card := by
          rw [Finset.sum_insert (by simp [hx'z.symm, hy'z.symm]), Finset.sum_pair hx'y']; omega
        have hx'ge := hA1_diff x' hx'A1 hx'_notD0
        have hy'ge := hD0_diff y' hy'D0 hy'_notA1
        rw [hsum3, hz_cnt2] at hS_cap
        have hx'_eq_d2 : x' = d2 := by by_contra h; rw [if_neg h] at hx'ge; split_ifs at hy'ge <;> omega
        have hy'_eq_a2 : y' = a2 := by by_contra h; rw [if_neg h] at hy'ge; rw [if_pos hx'_eq_d2] at hx'ge; omega
        subst x'; subst y'
        have hx'_cnt1 : (cycleNbrs (C 2) d2 ∩ {b, c}).card = 1 := by
          rw [if_pos rfl] at hx'ge; rw [if_pos rfl] at hy'ge; omega
        have hy'_cnt1 : (cycleNbrs (C 2) a2 ∩ {b, c}).card = 1 := by
          rw [if_pos rfl] at hx'ge; rw [if_pos rfl] at hy'ge; omega
        -- Every vertex of `S7 := {a, b, c, d, z, a2, d2}` has all its `C 2`-neighbors in `S7`!
        let S7 : Finset V := {a, b, c, d, z, a2, d2}
        have hbC2 : b ∈ C 2 := (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp (by rw [hz_eq_bc]; simp))).2
        have hcC2 : c ∈ C 2 := (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp (by rw [hz_eq_bc]; simp))).2
        have hcap_eq4 : (cycleNbrs (C 2) b ∩ {z, d2, a2}).card + (cycleNbrs (C 2) c ∩ {z, d2, a2}).card = 4 := by
          rw [← sum_cycleNbrs_inter_pair (C 2) {z, d2, a2} hbc_ne, hsum3, hz_cnt2, hx'_cnt1, hy'_cnt1]
        have hb_le2 : (cycleNbrs (C 2) b ∩ {z, d2, a2}).card ≤ 2 :=
          (card_le_card inter_subset_left).trans (card_cycleNbrs_le_two (hC_valid 2).1 (hC_valid 2).2 b)
        have hc_le2 : (cycleNbrs (C 2) c ∩ {z, d2, a2}).card ≤ 2 :=
          (card_le_card inter_subset_left).trans (card_cycleNbrs_le_two (hC_valid 2).1 (hC_valid 2).2 c)
        have hb_sub : cycleNbrs (C 2) b ⊆ {z, d2, a2} := by
          have heq : cycleNbrs (C 2) b ∩ {z, d2, a2} = cycleNbrs (C 2) b :=
            Finset.eq_of_subset_of_card_le inter_subset_left
              (by rw [card_cycleNbrs (hC_valid 2).1 (hC_valid 2).2 hbC2]; omega)
          rw [← heq]; exact inter_subset_right
        have hc_sub : cycleNbrs (C 2) c ⊆ {z, d2, a2} := by
          have heq : cycleNbrs (C 2) c ∩ {z, d2, a2} = cycleNbrs (C 2) c :=
            Finset.eq_of_subset_of_card_le inter_subset_left
              (by rw [card_cycleNbrs (hC_valid 2).1 (hC_valid 2).2 hcC2]; omega)
          rw [← heq]; exact inter_subset_right
        have ha_sub : cycleNbrs (C 2) a ⊆ {d, a2} := fun w hw => by
          by_cases hwW : w ∈ W
          · simp only [W, mem_insert, mem_singleton] at hwW
            rcases hwW with rfl | rfl | rfl | rfl
            · exact (not_mem_cycleNbrs_self_of_cycle (hC_valid 2).1 (hC_valid 2).2 (hmem 2).1 hw).elim
            · exact (hno_ab 2 (mem_cycleNbrs_iff.mp hw)).elim
            · exact (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 2) hac0 (mem_cycleNbrs_iff.mp hw)).elim
            · simp
          · have : w ∈ A 2 := mem_sdiff.mpr ⟨hw, hwW⟩
            rw [ha2_eq, mem_singleton] at this; simp [this]
        have hd_sub : cycleNbrs (C 2) d ⊆ {a, d2} := fun w hw => by
          by_cases hwW : w ∈ W
          · simp only [W, mem_insert, mem_singleton] at hwW
            rcases hwW with rfl | rfl | rfl | rfl
            · simp
            · exact (three_cycles_edge_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 2) hbd1 (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hw)).elim
            · exact (hno_cd 2 (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hw)).elim
            · exact (not_mem_cycleNbrs_self_of_cycle (hC_valid 2).1 (hC_valid 2).2 (hmem 2).2.1 hw).elim
          · have : w ∈ D 2 := mem_sdiff.mpr ⟨hw, hwW⟩
            rw [hd2_eq, mem_singleton] at this; simp [this]
        have hd2_sub : cycleNbrs (C 2) d2 ⊆ {b, c, d} :=
          hT_A_two (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) hx'A1 (hA_mem (hA_ne 2) d2 hx'A1) hx'_notD0 (by omega)
        have ha2_sub : cycleNbrs (C 2) a2 ⊆ {a, b, c} :=
          hT_D_two (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) hy'D0 (hD_mem (hD_ne 2) a2 hy'D0) hy'_notA1 (by omega)
        have hclosed7 : ∀ v ∈ C 2, v ∈ S7 → ∀ w, s(v, w) ∈ cycleSteps (C 2) → w ∈ S7 := by
          intro v _ hv7 w hvw
          have hw := mem_cycleNbrs_iff.mpr hvw
          simp only [S7, mem_insert, mem_singleton] at hv7 ⊢
          rcases hv7 with h7 | h7 | h7 | h7 | h7 | h7 | h7
          · subst v; have h := ha_sub hw; simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl <;> simp
          · subst v; have h := hb_sub hw; simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp
          · subst v; have h := hc_sub hw; simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp
          · subst v; have h := hd_sub hw; simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl <;> simp
          · subst v; rw [hz_eq_bc] at hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
          · subst v; have h := ha2_sub hw; simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp
          · subst v; have h := hd2_sub hw; simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp
        have ha0_in_7 : a0 ∈ S7 :=
          cycle_closed_subset (hC_valid 2).1 (hC_valid 2).2 (fun v => v ∈ S7)
            ⟨a, (hmem 2).1, by simp [S7]⟩ hclosed7 a0 (hA_mem (hA_ne 2) a0 ha0)
        have ha0W : a0 ∉ W := (mem_sdiff.mp ha0).2
        simp only [S7, mem_insert, mem_singleton] at ha0_in_7
        rcases ha0_in_7 with h | h | h | h | h | h | h
        · exact ha0W (by simp [W, h])
        · exact ha0W (by simp [W, h])
        · exact ha0W (by simp [W, h])
        · exact ha0W (by simp [W, h])
        · exact Finset.disjoint_left.mp (hA_disj (by decide : (0 : Fin 3) ≠ 1)) ha0 (h ▸ hzA1)
        · exact Finset.disjoint_left.mp (hA_disj (by decide : (0 : Fin 3) ≠ 2)) ha0 (h ▸ ha2)
        · exact Finset.disjoint_left.mp (hA_disj (by decide : (0 : Fin 3) ≠ 1)) ha0 (h ▸ hx'A1)
      · -- Subcase `|A 1 ∩ D 0| = 2`, i.e., `A 1 = D 0 = {z1, z2}`!
        have hI2 : (A 1 ∩ D 0).card = 2 := by omega
        have hEq_A1_D0 : A 1 = D 0 := by
          have h1 : A 1 ∩ D 0 = A 1 := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
          have h2 : A 1 ∩ D 0 = D 0 := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
          exact h1.symm.trans h2
        obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A 1).card)
        have hz1D0 : z1 ∈ D 0 := hEq_A1_D0 ▸ hz1
        have hz2D0 : z2 ∈ D 0 := hEq_A1_D0 ▸ hz2
        have hd2_notA1 : d2 ∉ A 1 := by
          rw [hEq_A1_D0]; exact Finset.disjoint_left.mp (hD_disj (by decide : (2 : Fin 3) ≠ 0)) hd2
        have ha2_notD0 : a2 ∉ D 0 := by
          rw [← hEq_A1_D0]; exact Finset.disjoint_left.mp (hA_disj (by decide : (2 : Fin 3) ≠ 1)) ha2
        -- In `C 0`, `d2` cannot join `z1` (since `N_0(d2) ⊆ {a, b, c}`), so `N_0(z1) ⊆ {b, c, d}` hits `{b, c}`!
        have hd2C0 : d2 ∈ C 0 := hD_mem (hD_ne 0) d2 hd2
        have hd2_sub0 : cycleNbrs (C 0) d2 ⊆ {a, b, c} :=
          hT_D_two (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide) hd2 hd2C0 hd2_notA1 (by omega)
        have hz1W : z1 ∉ W := (mem_sdiff.mp hz1).2
        have hd2_not_z1 : d2 ∉ cycleNbrs (C 0) z1 := fun h => by
          have hz1_in := hd2_sub0 (mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp h))
          simp only [mem_insert, mem_singleton] at hz1_in
          rcases hz1_in with rfl | rfl | rfl <;> exact hz1W (by simp [W])
        have hz1C0 : z1 ∈ C 0 := hA_mem (hA_ne 0) z1 hz1
        have hz1_d2 : z1 ≠ d2 := fun h => hd2_notA1 (h ▸ hz1)
        have hz1_sub0 : cycleNbrs (C 0) z1 ⊆ {b, c, d} := fun y hy => by
          have h4 := hT_A (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide) hz1 hd2 hz1_d2.symm hz1C0 y hy
          simp only [mem_insert, mem_singleton] at h4 ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact (hd2_not_z1 hy).elim
        have hz1_bc0 : 1 ≤ (cycleNbrs (C 0) z1 ∩ {b, c}).card := by
          have hsd : cycleNbrs (C 0) z1 \ {b, c} ⊆ {d} := fun y hy => by
            obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
            have h3 := hz1_sub0 h1; simp only [mem_insert, mem_singleton, not_or] at h3 h2' ⊢
            rcases h3 with rfl | rfl | rfl; exact (h2'.1 rfl).elim; exact (h2'.2 rfl).elim; rfl
          have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 0) z1) ({b, c} : Finset V)
          have := card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 hz1C0
          have := (card_le_card hsd).trans (by simp : ({d} : Finset V).card ≤ 1); omega
        -- Symmetrically in `C 1`, `a2` cannot join `z1` (`N_1(a2) ⊆ {b, c, d}`), so `N_1(z1) ⊆ {a, b, c}` hits `{b, c}`!
        have ha2C1 : a2 ∈ C 1 := hA_mem (hA_ne 1) a2 ha2
        have ha2_sub1 : cycleNbrs (C 1) a2 ⊆ {b, c, d} :=
          hT_A_two (by decide : (2 : Fin 3) ≠ 1) (by decide) (by decide) ha2 ha2C1 ha2_notD0 (by omega)
        have ha2_not_z1 : a2 ∉ cycleNbrs (C 1) z1 := fun h => by
          have hz1_in := ha2_sub1 (mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp h))
          simp only [mem_insert, mem_singleton] at hz1_in
          rcases hz1_in with rfl | rfl | rfl <;> exact hz1W (by simp [W])
        have hz1C1 : z1 ∈ C 1 := hD_mem (hD_ne 1) z1 hz1D0
        have hz1_a2 : z1 ≠ a2 := fun h => ha2_notD0 (h ▸ hz1D0)
        have hz1_sub1 : cycleNbrs (C 1) z1 ⊆ {a, b, c} := fun y hy => by
          have h4 := hT_D (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide) hz1D0 ha2 hz1_a2.symm hz1C1 y hy
          simp only [mem_insert, mem_singleton] at h4 ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact (ha2_not_z1 hy).elim
        have hz1_bc1 : 1 ≤ (cycleNbrs (C 1) z1 ∩ {b, c}).card := by
          have hsd : cycleNbrs (C 1) z1 \ {b, c} ⊆ {a} := fun y hy => by
            obtain ⟨h1, h2'⟩ := mem_sdiff.mp hy
            have h3 := hz1_sub1 h1; simp only [mem_insert, mem_singleton, not_or] at h3 h2' ⊢
            rcases h3 with rfl | rfl | rfl; rfl; exact (h2'.1 rfl).elim; exact (h2'.2 rfl).elim
          have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 1) z1) ({b, c} : Finset V)
          have := card_cycleNbrs (hC_valid 1).1 (hC_valid 1).2 hz1C1
          have := (card_le_card hsd).trans (by simp : ({a} : Finset V).card ≤ 1); omega
        -- Disjointness consumes BOTH `{b, c}` at `z1` across `C 0, C 1`, leaving `N_2(z1) ⊆ {z2}` (size ≤ 1)!
        have hdisj01_bc : Disjoint (cycleNbrs (C 0) z1 ∩ {b, c}) (cycleNbrs (C 1) z1 ∩ {b, c}) :=
          (three_cycles_nbrs_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) z1).mono inter_subset_left inter_subset_left
        have hu_bc : (cycleNbrs (C 0) z1 ∩ {b, c}) ∪ (cycleNbrs (C 1) z1 ∩ {b, c}) = {b, c} :=
          Finset.eq_of_subset_of_card_le (Finset.union_subset inter_subset_right inter_subset_right)
            (by rw [Finset.card_union_of_disjoint hdisj01_bc, card_pair hbc_ne]; omega)
        have hz1C2 : z1 ∈ C 2 := hA_mem (hA_ne 2) z1 hz1
        have hz1_sub2 : cycleNbrs (C 2) z1 ⊆ {z2} := fun y hy => by
          have h4 := hT_A (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide) hz1 hz2D0 hz12.symm hz1C2 y hy
          simp only [mem_insert, mem_singleton] at h4 ⊢
          rcases h4 with hyb | hyc | hyd | hyz2
          · subst y
            have hb_in : b ∈ (cycleNbrs (C 0) z1 ∩ {b, c}) ∪ (cycleNbrs (C 1) z1 ∩ {b, c}) := by rw [hu_bc]; simp
            rcases mem_union.mp hb_in with h0 | h1
            · exact (Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 2) z1) (mem_inter.mp h0).1 hy).elim
            · exact (Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 2) z1) (mem_inter.mp h1).1 hy).elim
          · subst y
            have hc_in : c ∈ (cycleNbrs (C 0) z1 ∩ {b, c}) ∪ (cycleNbrs (C 1) z1 ∩ {b, c}) := by rw [hu_bc]; simp
            rcases mem_union.mp hc_in with h0 | h1
            · exact (Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 2) z1) (mem_inter.mp h0).1 hy).elim
            · exact (Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 2) z1) (mem_inter.mp h1).1 hy).elim
          · subst y
            exact (hz1_d2 (mem_singleton.mp (hd2_eq ▸ (hd_nbr_iff hz1W).mp hy))).elim
          · exact hyz2
        have := card_cycleNbrs (hC_valid 2).1 (hC_valid 2).2 hz1C2
        have := (card_le_card hz1_sub2).trans (by simp : ({z2} : Finset V).card ≤ 1); omega
  · -- **Dist IV-b (`ac, ad ∈ C 0`, `bd ∈ C 1`):** `|A| = (0, 2, 2)`, `|D| = (1, 1, 2)`.
    have hA0_c : (A 0).card = 0 := by rw [hA_card 0, if_pos hac0, if_pos had0]
    have hA1_c : (A 1).card = 2 := by
      rw [hA_card 1, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) hac0),
        if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) had0)]
    have hA2_c : (A 2).card = 2 := by
      rw [hA_card 2, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 2) hac0),
        if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 2) had0)]
    have hD0_c : (D 0).card = 1 := by
      rw [hD_card 0, if_pos had0, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 0) hbd1)]
    have hD1_c : (D 1).card = 1 := by
      rw [hD_card 1, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) had0), if_pos hbd1]
    have hD2_c : (D 2).card = 2 := by
      rw [hD_card 2, if_neg (three_cycles_edge_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 2) had0),
        if_neg (three_cycles_edge_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 2) hbd1)]
    obtain ⟨d0, hd0_eq⟩ := Finset.card_eq_one.mp hD0_c
    obtain ⟨d1, hd1_eq⟩ := Finset.card_eq_one.mp hD1_c
    have hd0 : d0 ∈ D 0 := hd0_eq ▸ mem_singleton_self d0
    have hd1 : d1 ∈ D 1 := hd1_eq ▸ mem_singleton_self d1
    have hD_ne : ∀ i : Fin 3, (D i).Nonempty := fun i => Finset.card_pos.mp (by
      match i with
      | 0 => rw [hD0_c]; omega
      | 1 => rw [hD1_c]; omega
      | 2 => rw [hD2_c]; omega)
    -- No vertex `z ∉ W` has `a ∈ cycleNbrs (C 0) z` (since `A 0 = ∅`).
    have hno_a0 : ∀ z, z ∉ W → a ∉ cycleNbrs (C 0) z := fun z hzW ha0 => by
      have : z ∈ A 0 := (ha_nbr_iff hzW).mp ha0
      rw [Finset.card_eq_zero.mp hA0_c] at this; exact notMem_empty z this
    -- Capacity 3 at `{b, c}` in `C 0` (`ac ∈ C 0` uses 1 incidence at `c`)!
    have hcap0_3 : ∑ z ∈ insert d1 (D 2), (cycleNbrs (C 0) z ∩ {b, c}).card ≤ 3 := by
      rw [sum_cycleNbrs_inter_pair (C 0) (insert d1 (D 2)) hbc_ne]
      have hb_le2 : (cycleNbrs (C 0) b ∩ insert d1 (D 2)).card ≤ 2 :=
        (card_le_card inter_subset_left).trans (card_cycleNbrs_le_two (hC_valid 0).1 (hC_valid 0).2 b)
      have hsub_c : cycleNbrs (C 0) c ∩ insert d1 (D 2) ⊆ (cycleNbrs (C 0) c).erase a := fun z hz => by
        obtain ⟨h1, h2⟩ := mem_inter.mp hz
        have hzW : z ∉ W := by
          rcases mem_insert.mp h2 with rfl | hD2; exact (mem_sdiff.mp hd1).2; exact (mem_sdiff.mp hD2).2
        exact mem_erase.mpr ⟨fun h => hzW (by simp [W, h]), h1⟩
      have hc_le1 : (cycleNbrs (C 0) c ∩ insert d1 (D 2)).card ≤ 1 := by
        calc _ ≤ ((cycleNbrs (C 0) c).erase a).card := card_le_card hsub_c
          _ = (cycleNbrs (C 0) c).card - 1 := card_erase_of_mem (mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ hac0))
          _ = 1 := by rw [card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 (mem_of_mem_cycleSteps hac0).2]
      omega
    have hD2_bc0 : ∀ z ∈ D 2, (if z ∈ A 1 then 1 else 2) ≤ (cycleNbrs (C 0) z ∩ {b, c}).card := by
      intro z hz2
      have hzC0 : z ∈ C 0 := hD_mem (hD_ne 0) z hz2
      have hzW : z ∉ W := (mem_sdiff.mp hz2).2
      have h2 : (cycleNbrs (C 0) z).card = 2 := card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 hzC0
      by_cases hzA1 : z ∈ A 1
      · rw [if_pos hzA1]
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hzA1, hA1_c]; omega : 0 < ((A 1).erase z).card)
        have hsd : cycleNbrs (C 0) z \ {b, c} ⊆ {y} := fun u hu => by
          obtain ⟨h1, h2'⟩ := mem_sdiff.mp hu
          have h4 := hT_D (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide) hz2 (mem_of_mem_erase hy) (mem_erase.mp hy).1 hzC0 u h1
          simp only [mem_insert, mem_singleton, not_or] at h4 h2' ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact (hno_a0 z hzW h1).elim
          · exact (h2'.1 rfl).elim
          · exact (h2'.2 rfl).elim
          · rfl
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 0) z) ({b, c} : Finset V)
        have := (card_le_card hsd).trans (by simp : ({y} : Finset V).card ≤ 1); omega
      · rw [if_neg hzA1]
        have hbc : cycleNbrs (C 0) z ⊆ {b, c} := fun u hu => by
          have h3 := hT_D_two (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide) hz2 hzC0 hzA1 (by omega) hu
          simp only [mem_insert, mem_singleton] at h3 ⊢
          rcases h3 with rfl | rfl | rfl
          · exact (hno_a0 z hzW hu).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        rw [Finset.inter_eq_left.mpr hbc, h2]
    have hd1_bc0 : (if d1 ∈ A 2 then 1 else 2) ≤ (cycleNbrs (C 0) d1 ∩ {b, c}).card := by
      have hd1C0 : d1 ∈ C 0 := hD_mem (hD_ne 0) d1 hd1
      have hd1W : d1 ∉ W := (mem_sdiff.mp hd1).2
      have h2 : (cycleNbrs (C 0) d1).card = 2 := card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 hd1C0
      by_cases hd1A2 : d1 ∈ A 2
      · rw [if_pos hd1A2]
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hd1A2, hA2_c]; omega : 0 < ((A 2).erase d1).card)
        have hsd : cycleNbrs (C 0) d1 \ {b, c} ⊆ {y} := fun u hu => by
          obtain ⟨h1, h2'⟩ := mem_sdiff.mp hu
          have h4 := hT_D (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide) hd1 (mem_of_mem_erase hy) (mem_erase.mp hy).1 hd1C0 u h1
          simp only [mem_insert, mem_singleton, not_or] at h4 h2' ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact (hno_a0 d1 hd1W h1).elim
          · exact (h2'.1 rfl).elim
          · exact (h2'.2 rfl).elim
          · rfl
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 0) d1) ({b, c} : Finset V)
        have := (card_le_card hsd).trans (by simp : ({y} : Finset V).card ≤ 1); omega
      · rw [if_neg hd1A2]
        have hbc : cycleNbrs (C 0) d1 ⊆ {b, c} := fun u hu => by
          have h3 := hT_D_two (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide) hd1 hd1C0 hd1A2 (by omega) hu
          simp only [mem_insert, mem_singleton] at h3 ⊢
          rcases h3 with rfl | rfl | rfl
          · exact (hno_a0 d1 hd1W hu).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        rw [Finset.inter_eq_left.mpr hbc, h2]
    have hd1_not_D2 : d1 ∉ D 2 := Finset.disjoint_left.mp (hD_disj (by decide : (1 : Fin 3) ≠ 2)) hd1
    rw [Finset.sum_insert hd1_not_D2] at hcap0_3
    have hD2_ge2 : 2 ≤ ∑ z ∈ D 2, (cycleNbrs (C 0) z ∩ {b, c}).card := by
      calc 2 = ∑ _z ∈ D 2, 1 := by simp [hD2_c]
        _ ≤ ∑ z ∈ D 2, (cycleNbrs (C 0) z ∩ {b, c}).card := Finset.sum_le_sum fun z hz => by
            have := hD2_bc0 z hz; split_ifs at this <;> omega
    have hd1_in_A2 : d1 ∈ A 2 := by by_contra h; rw [if_neg h] at hd1_bc0; omega
    have hD2_sub_A1 : D 2 ⊆ A 1 := by
      intro z hz
      by_contra hnot
      have h1 := hD2_bc0 z hz; rw [if_neg hnot] at h1
      have hrest : 1 ≤ ∑ u ∈ (D 2).erase z, (cycleNbrs (C 0) u ∩ {b, c}).card := by
        calc 1 = ∑ _u ∈ (D 2).erase z, 1 := by simp [card_erase_of_mem hz, hD2_c]
          _ ≤ ∑ u ∈ (D 2).erase z, (cycleNbrs (C 0) u ∩ {b, c}).card := Finset.sum_le_sum fun u hu => by
              have := hD2_bc0 u (mem_of_mem_erase hu); split_ifs at this <;> omega
      have hsplit := Finset.add_sum_erase (D 2) (fun u => (cycleNbrs (C 0) u ∩ {b, c}).card) hz
      rw [if_pos hd1_in_A2] at hd1_bc0; omega
    have hD2_eq_A1 : D 2 = A 1 := Finset.eq_of_subset_of_card_le hD2_sub_A1 (by omega)
    have hd1_cnt1 : (cycleNbrs (C 0) d1 ∩ {b, c}).card = 1 := by
      rw [if_pos hd1_in_A2] at hd1_bc0; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hd1_in_A2, hA2_c]; omega : 0 < ((A 2).erase d1).card)
    have hwA2 : w ∈ A 2 := mem_of_mem_erase hw
    have hwd1 : w ≠ d1 := (mem_erase.mp hw).1
    have hA2_eq : A 2 = {d1, w} :=
      (Finset.eq_of_subset_of_card_le
        (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hd1_in_A2; exact hwA2)
        (by rw [card_pair hwd1.symm, hA2_c])).symm
    -- `d1 w ∈ C 0`!
    have hd1C0 : d1 ∈ C 0 := hD_mem (hD_ne 0) d1 hd1
    have hd1W : d1 ∉ W := (mem_sdiff.mp hd1).2
    have hd1w_0 : w ∈ cycleNbrs (C 0) d1 := by
      have hpos : 0 < (cycleNbrs (C 0) d1 \ {b, c}).card := by
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C 0) d1) ({b, c} : Finset V)
        have := card_cycleNbrs (hC_valid 0).1 (hC_valid 0).2 hd1C0; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu
      have h4 := hT_D (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide) hd1 hwA2 hwd1 hd1C0 u hu1
      simp only [mem_insert, mem_singleton, not_or] at h4 hu2
      rcases h4 with rfl | rfl | rfl | rfl
      · exact (hno_a0 d1 hd1W hu1).elim
      · exact (hu2.1 rfl).elim
      · exact (hu2.2 rfl).elim
      · exact hu1
    -- Inspect `d0 ∈ D 0`: `d0 ∉ D 2 = A 1`, so `d0 ∈ A 2` (hence `d0 = w`!), giving `d0 d1 ∈ C 0`!
    have hd0_not_A1 : d0 ∉ A 1 := by
      rw [← hD2_eq_A1]; exact Finset.disjoint_left.mp (hD_disj (by decide : (0 : Fin 3) ≠ 2)) hd0
    have hd0W : d0 ∉ W := (mem_sdiff.mp hd0).2
    have hd0C1 : d0 ∈ C 1 := hD_mem (hD_ne 1) d0 hd0
    have hd0C2 : d0 ∈ C 2 := hD_mem (hD_ne 2) d0 hd0
    have hd0_in_A2 : d0 ∈ A 2 := by
      by_contra hnot
      have hs1 : cycleNbrs (C 1) d0 ⊆ {b, c} := fun u hu => by
        have h3 := hT_D_two (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide) hd0 hd0C1 hnot (by omega) hu
        simp only [mem_insert, mem_singleton] at h3 ⊢
        rcases h3 with rfl | rfl | rfl
        · exact (hd0_not_A1 ((ha_nbr_iff hd0W).mp hu)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hs2 : cycleNbrs (C 2) d0 ⊆ {b, c} := fun u hu => by
        have h3 := hT_D_two (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide) hd0 hd0C2 hd0_not_A1 (by omega) hu
        simp only [mem_insert, mem_singleton] at h3 ⊢
        rcases h3 with rfl | rfl | rfl
        · exact (hnot ((ha_nbr_iff hd0W).mp hu)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact hbc_clash (by decide : (1 : Fin 3) ≠ 2) hd0C1 hd0C2 hs1 hs2
    have hd0_ne_d1 : d0 ≠ d1 := fun h => Finset.disjoint_left.mp (hD_disj (by decide : (0 : Fin 3) ≠ 1)) hd0 (h ▸ hd1)
    have hd0_eq_w : d0 = w := by
      rw [hA2_eq] at hd0_in_A2; simp only [mem_insert, mem_singleton] at hd0_in_A2
      rcases hd0_in_A2 with h | h; exact (hd0_ne_d1 h).elim; exact h
    subst hd0_eq_w
    -- Now `d0 d1 ∈ C 0`, so `d1 ∉ N_1(d0)`, forcing `N_1(d0) = {b, c}`, clashing with `N_2(d0) ⊆ {a, b, c}`!
    have hd1_not1 : d1 ∉ cycleNbrs (C 1) d0 :=
      Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj (by decide : (0 : Fin 3) ≠ 1) d0)
        (mem_cycleNbrs_iff.mpr (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hd1w_0))
    have hd0_bc1 : cycleNbrs (C 1) d0 ⊆ {b, c} := fun u hu => by
      have h4 := hT_D (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide) hd0 hd1_in_A2 hd0_ne_d1.symm hd0C1 u hu
      simp only [mem_insert, mem_singleton] at h4 ⊢
      rcases h4 with rfl | rfl | rfl | rfl
      · exact (hd0_not_A1 ((ha_nbr_iff hd0W).mp hu)).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hd1_not1 hu).elim
    have hd0_eq_bc1 : cycleNbrs (C 1) d0 = {b, c} :=
      Finset.eq_of_subset_of_card_le hd0_bc1
        (by rw [card_pair hbc_ne, card_cycleNbrs (hC_valid 1).1 (hC_valid 1).2 hd0C1])
    have hd0_sub2 : cycleNbrs (C 2) d0 ⊆ {a} := fun u hu => by
      have h3 := hT_D_two (by decide : (0 : Fin 3) ≠ 2) (by decide) (by decide) hd0 hd0C2 hd0_not_A1 (by omega) hu
      simp only [mem_insert, mem_singleton] at h3 ⊢
      rcases h3 with rfl | rfl | rfl
      · rfl
      · exact (Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 2) d0)
          (by rw [hd0_eq_bc1]; simp) hu).elim
      · exact (Finset.disjoint_left.mp (three_cycles_nbrs_disjoint hC_disj (by decide : (1 : Fin 3) ≠ 2) d0)
          (by rw [hd0_eq_bc1]; simp) hu).elim
    have := card_cycleNbrs (hC_valid 2).1 (hC_valid 2).2 hd0C2
    have := (card_le_card hd0_sub2).trans (by simp : ({a} : Finset V).card ≤ 1); omega

/-- **Lemma 2 (`K6_HX3_AND_15_23_UPGRADE.md`, Path-of-4 Plus Three Cycles):**
    Any 4-vertex path `W = [a, b, c, d]` plus 3 pairwise edge-disjoint cycles `C 0, C 1, C 2`
    all containing `c` decomposes into at most 4 simple paths! -/
theorem path4_three_cycles {a b c d : V} {C : Fin 3 → List V}
    (hpatch : Patch [a, b, c, d] [C 0, C 1, C 2])
    (hc : ∀ i : Fin 3, c ∈ C i) :
    PathCover (bag [a, b, c, d] [C 0, C 1, C 2]) 4 := by
  have hC_valid : ∀ i : Fin 3, 3 ≤ (C i).length ∧ (C i).Nodup := fun i =>
    hpatch.2.2.1.1 (C i) (by fin_cases i <;> simp)
  have hC_disj : (cyclesBag [C 0, C 1, C 2]).Nodup := hpatch.2.2.1.2
  have hw_nd : ([a, b, c, d] : List V).Nodup := hpatch.2.1
  let W : Finset V := {a, b, c, d}
  -- **Step 1a:** Some cycle `C i` misses `a`.
  by_cases hmiss_a : ∃ i : Fin 3, a ∉ C i
  · obtain ⟨i, ha_not⟩ := hmiss_a
    obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      fin_cases i
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    have hperm := perm_three_hx (C := C) hij hik hjk
    have hp := patch_perm hpatch hperm
    rw [bag_perm hperm]
    by_cases hb_in : b ∈ C i
    · -- First contact is `b`; `cycleNbrs (C i) b ∩ W ⊆ {d}`, so pick `y ∈ cycleNbrs (C i) b \ W`!
      have hsub_d : cycleNbrs (C i) b ∩ W ⊆ {d} := fun u hu => by
        obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
        simp only [W, mem_insert, mem_singleton] at hu2 ⊢
        rcases hu2 with rfl | rfl | rfl | rfl
        · exact (ha_not (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hu1)).2).elim
        · exact (not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 hb_in hu1).elim
        · exact (patch_step_not_mem_cycle_hx hp List.mem_cons_self (by simp) (mem_cycleNbrs_iff.mp hu1)).elim
        · rfl
      have hpos : 0 < (cycleNbrs (C i) b \ W).card := by
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C i) b) W
        have := card_cycleNbrs (hC_valid i).1 (hC_valid i).2 hb_in
        have := (card_le_card hsub_d).trans (by simp : ({d} : Finset V).card ≤ 1); omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      obtain ⟨hy_nbr, hyW⟩ := mem_sdiff.mp hy
      obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ :=
        open_cycle_at_edge (hC_valid i).1 (hC_valid i).2 (mem_cycleNbrs_iff.mp hy_nbr)
      have ha_noto : a ∉ o := fun h => ha_not ((hom a).mp h)
      have hst_ao : steps (a :: o) = s(a, b) :: steps o := by
        cases o with
        | nil => exact (hone rfl).elim
        | cons u t =>
          have hu : u = b := by simpa using hohd
          rw [hu]; rfl
      have hbag_eq : ↑(steps (a :: o)) + bag [y, b, c, d] [C j, C k] = bag [a, b, c, d] [C i, C j, C k] := by
        simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          ← Multiset.coe_add, hst_ao, steps_cons_cons, steps_singleton, ← Multiset.cons_coe,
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
      exact pathCover_cons (by have := (hC_valid i).1; simp; omega) (List.nodup_cons.mpr ⟨ha_noto, hond⟩)
        (short (x := c) hpatch' (by simp) (fun s hs => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> exact hc _)
          (by simp) (by simp) (by simp))
    · -- `a ∉ C i` and `b ∉ C i`: first contact is `c`, `cycleNbrs (C i) c ∩ W = ∅`!
      have hdisj_W : cycleNbrs (C i) c ∩ W = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
        obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
        simp only [W, mem_insert, mem_singleton] at hu2
        rcases hu2 with rfl | rfl | rfl | rfl
        · exact ha_not (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hu1)).2
        · exact hb_in (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hu1)).2
        · exact not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hc i) hu1
        · exact patch_step_not_mem_cycle_hx hp List.mem_cons_self (by simp) (mem_cycleNbrs_iff.mp hu1)
      have hpos : 0 < (cycleNbrs (C i) c \ W).card := by
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C i) c) W
        rw [hdisj_W, card_empty, card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hc i)] at this; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      obtain ⟨hy_nbr, hyW⟩ := mem_sdiff.mp hy
      obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ :=
        open_cycle_at_edge (hC_valid i).1 (hC_valid i).2 (mem_cycleNbrs_iff.mp hy_nbr)
      have ha_noto : a ∉ o := fun h => ha_not ((hom a).mp h)
      have hb_noto : b ∉ o := fun h => hb_in ((hom b).mp h)
      have hst_abo : steps (a :: b :: o) = s(a, b) :: s(b, c) :: steps o := by
        cases o with
        | nil => exact (hone rfl).elim
        | cons u t =>
          have hu : u = c := by simpa using hohd
          rw [hu]; rfl
      have hbag_eq : ↑(steps (a :: b :: o)) + bag [y, c, d] [C j, C k] = bag [a, b, c, d] [C i, C j, C k] := by
        simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          ← Multiset.coe_add, hst_abo, steps_cons_cons, steps_singleton, ← Multiset.cons_coe,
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
      have hab_ne : a ≠ b := (List.nodup_cons.mp hw_nd).1 |> fun h => fun hEq => h (by simp [hEq])
      rw [← hbag_eq]
      exact pathCover_cons (by simp)
        (List.nodup_cons.mpr ⟨by simp [hab_ne, ha_noto], List.nodup_cons.mpr ⟨hb_noto, hond⟩⟩)
        (short (x := c) hpatch' (by simp) (fun s hs => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> exact hc _)
          (by simp) (by simp) (by simp))
  -- **Step 1b:** Some cycle `C i` misses `d`.
  by_cases hmiss_d : ∃ i : Fin 3, d ∉ C i
  · obtain ⟨i, hd_not⟩ := hmiss_d
    obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      fin_cases i
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    have hperm := perm_three_hx (C := C) hij hik hjk
    have hp := patch_perm hpatch hperm
    rw [bag_perm hperm]
    have hsub_a : cycleNbrs (C i) c ∩ W ⊆ {a} := fun u hu => by
      obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
      simp only [W, mem_insert, mem_singleton] at hu2 ⊢
      rcases hu2 with rfl | rfl | rfl | rfl
      · rfl
      · exact (patch_step_not_mem_cycle_hx hp List.mem_cons_self (by simp) (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hu1)).elim
      · exact (not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hc i) hu1).elim
      · exact (hd_not (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hu1)).2).elim
    have hpos : 0 < (cycleNbrs (C i) c \ W).card := by
      have := Finset.card_sdiff_add_card_inter (cycleNbrs (C i) c) W
      have := card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hc i)
      have := (card_le_card hsub_a).trans (by simp : ({a} : Finset V).card ≤ 1); omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    obtain ⟨hy_nbr, hyW⟩ := mem_sdiff.mp hy
    obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ :=
      open_cycle_at_edge (hC_valid i).1 (hC_valid i).2 (mem_cycleNbrs_iff.mp hy_nbr)
    have hd_noto : d ∉ o := fun h => hd_not ((hom d).mp h)
    have hst_do : steps (d :: o) = s(d, c) :: steps o := by
      cases o with
      | nil => exact (hone rfl).elim
      | cons u t =>
        have hu : u = c := by simpa using hohd
        rw [hu]; rfl
    have hbag_eq : ↑(steps (d :: o)) + bag [a, b, c, y] [C j, C k] = bag [a, b, c, d] [C i, C j, C k] := by
      simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ← Multiset.coe_add, hst_do, steps_cons_cons, steps_singleton, ← Multiset.cons_coe,
        hobag, Sym2.eq_swap (a := d) (b := c), ← Multiset.singleton_add]
      ac_rfl
    have hpatch' : Patch [a, b, c, y] [C j, C k] := by
      have habc_nd : ([a, b, c] : List V).Nodup :=
        hw_nd.sublist (List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.Sublist.cons_cons c (List.nil_sublist [d]))))
      have habcy_nd : ([a, b, c, y] : List V).Nodup := by
        have h := List.nodup_append.mpr ⟨habc_nd, List.nodup_singleton y, fun u hu v hv hEq => by
          rw [List.mem_singleton.mp hv] at hEq; subst hEq
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
          exact hyW (by simp only [W, mem_insert, mem_singleton]; tauto)⟩
        simpa using h
      refine ⟨by simp, habcy_nd, ?_, ?_⟩
      · refine ⟨fun s hs => hp.2.2.1.1 s (List.mem_cons_of_mem _ hs), ?_⟩
        have hnd := hp.2.2.1.2
        simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hnd ⊢
        exact (Multiset.nodup_add.mp hnd).2.1
      · have hnd := hp.2.2.2; change (bag [a, b, c, d] [C i, C j, C k]).Nodup at hnd
        rw [← hbag_eq] at hnd; exact (Multiset.nodup_add.mp hnd).2.1
    rw [← hbag_eq]
    exact pathCover_cons (by have := (hC_valid i).1; simp; omega) (List.nodup_cons.mpr ⟨hd_noto, hond⟩)
      (short (x := c) hpatch' (by simp) (fun s hs => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> exact hc _)
        (by simp) (by simp) (by simp))
  push Not at hmiss_a hmiss_d
  have hmem : ∀ i : Fin 3, a ∈ C i ∧ d ∈ C i ∧ (b ∈ C i ∨ c ∈ C i) := fun i => ⟨hmiss_a i, hmiss_d i, Or.inr (hc i)⟩
  -- **Step 2:** Either `ac` absent or `bd` absent -> `three_color_cover_acd` (after omission splits)!
  have hstep2_no_ac : ∀ {a' b' c' d' : V} {C' : Fin 3 → List V},
      Patch [a', b', c', d'] [C' 0, C' 1, C' 2] →
      (∀ i : Fin 3, a' ∈ C' i ∧ d' ∈ C' i ∧ (b' ∈ C' i ∨ c' ∈ C' i)) →
      (∀ i : Fin 3, s(a', c') ∉ cycleSteps (C' i)) →
      PathCover (bag [a', b', c', d'] [C' 0, C' 1, C' 2]) 4 := by
    intro a' b' c' d' C' hp' hm' hno_ac'
    have hnot3' : ∀ i : Fin 3, ¬ (s(a', c') ∈ cycleSteps (C' i) ∧ s(b', d') ∈ cycleSteps (C' i) ∧ s(a', d') ∈ cycleSteps (C' i)) :=
      fun i h => hno_ac' i h.1
    by_cases hA : ∀ i j : Fin 3, ∀ z, s(a', z) ∈ cycleSteps (C' i) → z ∉ ([a', b', c', d'] : List V) → z ∈ C' j
    · by_cases hD : ∀ i j : Fin 3, ∀ z, s(d', z) ∈ cycleSteps (C' i) → z ∉ ([a', b', c', d'] : List V) →
          (∃ u, s(d', u) ∈ cycleSteps (C' j) ∧ u ∉ ([a', b', c', d'] : List V)) → z ∈ C' j
      · exact three_color_cover_acd hp' hm' hno_ac' hA hD
      · push Not at hD
        obtain ⟨i, j, z, hdz, hzW, ⟨u, hdu, huW⟩, hz_notj⟩ := hD
        have hij : i ≠ j := fun h => hz_notj (h ▸ (mem_of_mem_cycleSteps hdz).2)
        let k := thirdColor i j
        obtain ⟨hik, hjk⟩ := thirdColor_ne hij
        have hperm := perm_three_hx (C := C') hij hik hjk
        have hp_r : Patch [d', c', b', a'] [C' i, C' j, C' k] := by
          simpa using patch_perm (patch_reverse hp') hperm
        have hu_r : u ∉ ([d', c', b', a'] : List V) := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at huW ⊢; tauto
        rw [← bag_reverse, bag_perm hperm]
        simpa using two_cycle_omission_split_hx hp_r hdz hz_notj hdu hu_r
          (fun hp'' => strong_single5_of_missing_chord_right hp'' (hm' k).1 (hnot3' k))
    · push Not at hA
      obtain ⟨i, j, z, haz, hzW, hz_notj⟩ := hA
      have hij : i ≠ j := fun h => hz_notj (h ▸ (mem_of_mem_cycleSteps haz).2)
      let k := thirdColor i j
      obtain ⟨hik, hjk⟩ := thirdColor_ne hij
      have hCj := hp'.2.2.1.1 (C' j) (by fin_cases j <;> simp)
      have hno_ab' : s(a', b') ∉ cycleSteps (C' j) :=
        patch_step_not_mem_cycle_hx hp' (by fin_cases j <;> simp) (by simp [steps])
      have hsub_d' : cycleNbrs (C' j) a' ∩ ({a', b', c', d'} : Finset V) ⊆ {d'} := fun w hw => by
        obtain ⟨hw1, hw2⟩ := mem_inter.mp hw
        simp only [mem_insert, mem_singleton] at hw2 ⊢
        rcases hw2 with rfl | rfl | rfl | rfl
        · exact (not_mem_cycleNbrs_self_of_cycle hCj.1 hCj.2 (hm' j).1 hw1).elim
        · exact (hno_ab' (mem_cycleNbrs_iff.mp hw1)).elim
        · exact (hno_ac' j (mem_cycleNbrs_iff.mp hw1)).elim
        · rfl
      have hpos_u : 0 < (cycleNbrs (C' j) a' \ ({a', b', c', d'} : Finset V)).card := by
        have := Finset.card_sdiff_add_card_inter (cycleNbrs (C' j) a') ({a', b', c', d'} : Finset V)
        have := card_cycleNbrs hCj.1 hCj.2 (hm' j).1
        have := (card_le_card hsub_d').trans (by simp : ({d'} : Finset V).card ≤ 1); omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos_u
      obtain ⟨hu1, hu2⟩ := mem_sdiff.mp hu
      have huW : u ∉ ([a', b', c', d'] : List V) := by simpa using hu2
      have hperm := perm_three_hx (C := C') hij hik hjk
      rw [bag_perm hperm]
      exact two_cycle_omission_split_hx (patch_perm hp' hperm) haz hz_notj
        (mem_cycleNbrs_iff.mp hu1) huW
        (fun hp'' => strong_single5_of_missing_chord_left hp'' (hm' k).1 (hnot3' k))
  by_cases hac_ex : ∃ i : Fin 3, s(a, c) ∈ cycleSteps (C i)
  · by_cases hbd_ex : ∃ j : Fin 3, s(b, d) ∈ cycleSteps (C j)
    · -- **Step 3:** Some cycle contains all three chords `{ac, bd, ad}`!
      by_cases hall3 : ∃ i0 : Fin 3, s(a, c) ∈ cycleSteps (C i0) ∧ s(b, d) ∈ cycleSteps (C i0) ∧ s(a, d) ∈ cycleSteps (C i0)
      · obtain ⟨i0, hac0, hbd0, had0⟩ := hall3
        obtain ⟨i1, i2, h01, h02, h12⟩ : ∃ i1 i2 : Fin 3, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 := by
          fin_cases i0
          · exact ⟨1, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
        let C' : Fin 3 → List V := ![C i0, C i1, C i2]
        have hperm := perm_three_hx (C := C) h01 h02 h12
        rw [bag_perm hperm]
        exact path4_three_cycles_step3 (C := C') (patch_perm hpatch hperm)
          (fun r => by fin_cases r <;> exact hmem _) hac0 hbd0 had0
      -- **Step 4:** Permute `C` (and reverse `W` if `ad` joins `bd` without `ac`) to hit `Dist I..IV-b`!
      push Not at hall3
      obtain ⟨i_ac, hac⟩ := hac_ex
      obtain ⟨i_bd, hbd⟩ := hbd_ex
      by_cases hsame : i_ac = i_bd
      · subst hsame
        by_cases had_ex : ∃ j : Fin 3, s(a, d) ∈ cycleSteps (C j)
        · -- Dist II: `ac, bd ∈ i_ac`, `ad ∈ j` (`j ≠ i_ac`).
          obtain ⟨j, had⟩ := had_ex
          have hij : i_ac ≠ j := fun h => hall3 i_ac hac hbd (h ▸ had)
          let k := thirdColor i_ac j
          obtain ⟨hik, hjk⟩ := thirdColor_ne hij
          let C' : Fin 3 → List V := ![C i_ac, C j, C k]
          have hperm := perm_three_hx (C := C) hij hik hjk
          rw [bag_perm hperm]
          exact path4_three_cycles_step4_ordered (C := C') (patch_perm hpatch hperm)
            (fun r => by fin_cases r <;> exact hmem _)
            (fun r h3 => by fin_cases r <;> exact hall3 _ h3.1 h3.2.1 h3.2.2)
            (Or.inr (Or.inl ⟨hac, hbd, had⟩))
        · -- Dist I: `ac, bd ∈ i_ac`, `ad` absent.
          push Not at had_ex
          obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i_ac ≠ j ∧ i_ac ≠ k ∧ j ≠ k := by
            fin_cases i_ac
            · exact ⟨1, 2, by decide, by decide, by decide⟩
            · exact ⟨0, 2, by decide, by decide, by decide⟩
            · exact ⟨0, 1, by decide, by decide, by decide⟩
          let C' : Fin 3 → List V := ![C i_ac, C j, C k]
          have hperm := perm_three_hx (C := C) hij hik hjk
          rw [bag_perm hperm]
          exact path4_three_cycles_step4_ordered (C := C') (patch_perm hpatch hperm)
            (fun r => by fin_cases r <;> exact hmem _)
            (fun r h3 => by fin_cases r <;> exact hall3 _ h3.1 h3.2.1 h3.2.2)
            (Or.inl ⟨hac, hbd, fun r => by fin_cases r <;> exact had_ex _⟩)
      · let k := thirdColor i_ac i_bd
        obtain ⟨hik, hjk⟩ := thirdColor_ne hsame
        by_cases had_ex : ∃ r : Fin 3, s(a, d) ∈ cycleSteps (C r)
        · obtain ⟨r, had⟩ := had_ex
          rcases fin3_cases_of_distinct hsame hik hjk r with hr | hr | hr
          · -- Dist IV-b directly (`ac, ad ∈ i_ac`, `bd ∈ i_bd`).
            rw [hr] at had
            let C' : Fin 3 → List V := ![C i_ac, C i_bd, C k]
            have hperm := perm_three_hx (C := C) hsame hik hjk
            rw [bag_perm hperm]
            exact path4_three_cycles_step4_ordered (C := C') (patch_perm hpatch hperm)
              (fun t => by fin_cases t <;> exact hmem _)
              (fun t h3 => by fin_cases t <;> exact hall3 _ h3.1 h3.2.1 h3.2.2)
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨hac, had, hbd⟩))))
          · -- `bd, ad ∈ i_bd`, `ac ∈ i_ac`: reverse `W` to `[d, c, b, a]` -> Dist IV-b!
            rw [hr] at had
            let C' : Fin 3 → List V := ![C i_bd, C i_ac, C k]
            have hperm := perm_three_hx (C := C) (Ne.symm hsame) hjk hik
            rw [← bag_reverse, bag_perm hperm]
            simpa [C'] using path4_three_cycles_step4_ordered (C := C')
              (by simpa [C'] using patch_perm (patch_reverse hpatch) hperm)
              (fun t => by fin_cases t <;> exact ⟨(hmem _).2.1, (hmem _).1, (hmem _).2.2.symm⟩)
              (fun t h3 => by
                fin_cases t <;> exact hall3 _ (Sym2.eq_swap ▸ h3.2.1) (Sym2.eq_swap ▸ h3.1) (Sym2.eq_swap ▸ h3.2.2))
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap ▸ hbd, Sym2.eq_swap ▸ had, Sym2.eq_swap ▸ hac⟩))))
          · -- Dist IV-a (`ac ∈ i_ac`, `bd ∈ i_bd`, `ad ∈ k`).
            rw [hr] at had
            let C' : Fin 3 → List V := ![C i_ac, C i_bd, C k]
            have hperm := perm_three_hx (C := C) hsame hik hjk
            rw [bag_perm hperm]
            exact path4_three_cycles_step4_ordered (C := C') (patch_perm hpatch hperm)
              (fun t => by fin_cases t <;> exact hmem _)
              (fun t h3 => by fin_cases t <;> exact hall3 _ h3.1 h3.2.1 h3.2.2)
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨hac, hbd, had⟩))))
        · -- Dist III (`ac ∈ i_ac`, `bd ∈ i_bd`, `ad` absent).
          push Not at had_ex
          let C' : Fin 3 → List V := ![C i_ac, C i_bd, C k]
          have hperm := perm_three_hx (C := C) hsame hik hjk
          rw [bag_perm hperm]
          exact path4_three_cycles_step4_ordered (C := C') (patch_perm hpatch hperm)
            (fun t => by fin_cases t <;> exact hmem _)
            (fun t h3 => by fin_cases t <;> exact hall3 _ h3.1 h3.2.1 h3.2.2)
            (Or.inr (Or.inr (Or.inl ⟨hac, hbd, fun t => by fin_cases t <;> exact had_ex _⟩)))
    · -- `bd` absent: reverse `W` and apply `hstep2_no_ac`!
      push Not at hbd_ex
      rw [← bag_reverse]
      simpa using hstep2_no_ac (by simpa using patch_reverse hpatch)
        (fun i => ⟨(hmem i).2.1, (hmem i).1, (hmem i).2.2.symm⟩)
        (fun i h => hbd_ex i (Sym2.eq_swap ▸ h))
  · -- `ac` absent: apply `hstep2_no_ac` directly!
    push Not at hac_ex
    exact hstep2_no_ac hpatch hmem hac_ex

end Path4ThreeCycles

/-! ## Section 4: Graph-Level K6 `h_x = 3` Reductions (L694 and Lemma 3) -/

section K6Hx3Reductions

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Helper: replace a single edge `s(u, v)` in a path `p` by a 2-step detour `u - x - v`
    when `x ∉ p`, preserving endpoints and `Nodup`. -/
private lemma splice_edge_detour {p : List V} {u v x : V}
    (hlen : 2 ≤ p.length) (hnd : p.Nodup) (hx : x ∉ p) (huv : s(u, v) ∈ steps p) :
    ∃ p' : List V,
      2 ≤ p'.length ∧ p'.Nodup ∧ pathEnds p' = pathEnds p ∧
      (↑(steps p') : Multiset (Sym2 V)) + {s(u, v)} =
        ↑(steps p) + {s(x, u)} + {s(x, v)} := by
  have haux : ∀ l : List V, 2 ≤ l.length → l.Nodup → x ∉ l → s(u, v) ∈ steps l →
      ∃ l' : List V, ∃ (hne : l ≠ []) (hne' : l' ≠ []),
        2 ≤ l'.length ∧ l'.Nodup ∧ l'.head hne' = l.head hne ∧ l'.getLast hne' = l.getLast hne ∧
        (↑(steps l') : Multiset (Sym2 V)) + {s(u, v)} = ↑(steps l) + {s(x, u)} + {s(x, v)} := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons a t ih =>
      intro hlen_l hnd_l hx_l huv_l
      cases t with
      | nil => simp at hlen_l
      | cons b r =>
        simp only [steps_cons_cons, List.mem_cons] at huv_l
        rcases huv_l with hEq | htail
        · refine ⟨a :: x :: b :: r, List.cons_ne_nil _ _, List.cons_ne_nil _ _, by simp, ?_, rfl, ?_, ?_⟩
          · obtain ⟨ha_not, hbr_nd⟩ := List.nodup_cons.mp hnd_l
            refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => hx_l (List.mem_cons_of_mem a h), hbr_nd⟩⟩
            rcases List.mem_cons.mp h with rfl | hbr
            · exact hx_l List.mem_cons_self
            · exact ha_not hbr
          · simp only [List.getLast_cons (List.cons_ne_nil _ _)]
          · rw [Sym2.eq_iff] at hEq
            simp only [steps_cons_cons, coe_cons_hx]
            rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2, Sym2.eq_swap (a := a) (b := x)]; ac_rfl
            · rw [h1, h2, Sym2.eq_swap (a := a) (b := x), Sym2.eq_swap (a := b) (b := a)]; ac_rfl
        · have hbr_len : 2 ≤ (b :: r).length := by
            cases r with
            | nil => simp at htail
            | cons _ _ => simp
          obtain ⟨ha_not, hbr_nd⟩ := List.nodup_cons.mp hnd_l
          have hx_br : x ∉ b :: r := fun h => hx_l (List.mem_cons_of_mem a h)
          obtain ⟨r', hne_br, hne_r', hr'len, hr'nd, hr'hd, hr'lst, hr'bag⟩ := ih hbr_len hbr_nd hx_br htail
          have ha_not_r' : a ∉ r' := by
            intro har'
            have hst_mem : ∃ e ∈ steps r', a ∈ e := by
              cases r' with
              | nil => exact (hne_r' rfl).elim
              | cons c r'' =>
                cases r'' with
                | nil => simp at hr'len
                | cons d r''' =>
                  have hgen : ∀ (p0 q0 : V) (l0 : List V), a ∈ p0 :: q0 :: l0 → ∃ e ∈ steps (p0 :: q0 :: l0), a ∈ e := by
                    intro p0 q0 l0; induction l0 generalizing p0 q0 with
                    | nil =>
                      intro h; simp only [steps_cons_cons, steps_singleton, List.mem_singleton, exists_eq_left]
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                      rcases h with rfl | rfl <;> simp
                    | cons w rest ih0 =>
                      intro h; rcases List.mem_cons.mp h with rfl | htl
                      · exact ⟨s(a, q0), List.mem_cons_self, by simp⟩
                      · obtain ⟨e, he, hae⟩ := ih0 q0 w htl
                        exact ⟨e, List.mem_cons_of_mem _ he, hae⟩
                  exact hgen c d r''' har'
            obtain ⟨e, he, hae⟩ := hst_mem
            have he_in : e ∈ (↑(steps r') : Multiset (Sym2 V)) + {s(u, v)} :=
              Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr he))
            rw [hr'bag] at he_in
            simp only [Multiset.mem_add, Multiset.mem_coe, Multiset.mem_singleton] at he_in
            rcases he_in with (he_br | rfl) | rfl
            · rcases sym2_exists_eq e with ⟨w1, w2, rfl⟩
              have hm := mem_of_mem_steps he_br
              rcases Sym2.mem_iff.mp hae with rfl | rfl; exact ha_not hm.1; exact ha_not hm.2
            · rcases Sym2.mem_iff.mp hae with rfl | rfl
              · exact hx_l List.mem_cons_self
              · exact ha_not (mem_of_mem_steps htail).1
            · rcases Sym2.mem_iff.mp hae with rfl | rfl
              · exact hx_l List.mem_cons_self
              · exact ha_not (mem_of_mem_steps htail).2
          refine ⟨a :: r', List.cons_ne_nil _ _, List.cons_ne_nil _ _, by simp; omega,
            List.nodup_cons.mpr ⟨ha_not_r', hr'nd⟩, rfl, ?_, ?_⟩
          · rw [List.getLast_cons hne_r', hr'lst, List.getLast_cons hne_br]
          · rw [steps_cons_ne_hx a hne_r', hr'hd, List.head_cons, steps_cons_cons]
            simp only [coe_cons_hx]
            calc ({s(a, b)} : Multiset (Sym2 V)) + ↑(steps r') + {s(u, v)}
                = {s(a, b)} + (↑(steps r') + {s(u, v)}) := by ac_rfl
              _ = {s(a, b)} + (↑(steps (b :: r)) + {s(x, u)} + {s(x, v)}) := by rw [hr'bag]
              _ = ({s(a, b)} + ↑(steps (b :: r))) + {s(x, u)} + {s(x, v)} := by ac_rfl
  obtain ⟨p', hne, hne', hp'len, hp'nd, hp'hd, hp'lst, hp'bag⟩ := haux p hlen hnd hx huv
  refine ⟨p', hp'len, hp'nd, ?_, hp'bag⟩
  rw [pathEnds_eq_head_last hp'len hne', pathEnds_eq_head_last hlen hne, hp'hd, hp'lst]

/-- **Odd-Neighbour Assistance (`BOUND_9_14_PARTIAL.md` L694 for `k_x = 5, h_x = 3`):**
    If even vertex `x` has 5 even neighbors `A` and 3 odd neighbors `{u, v, w}` with `¬ G.Adj u v`,
    then `H = addEdges (deleteStar G x (nbr G x)) {s(u, v)}` lifts to `G` at cost `+1`. -/
theorem restore_odd_nbr_assist {G : SimpleGraph V} {x u v w : V}
    (hxE : x ∈ evenActive G)
    (hA5 : (evenNbr G x).card = 5)
    (hu : u ∈ nbr G x) (hv : v ∈ nbr G x) (hw : w ∈ nbr G x)
    (hu_odd : (nbr G u).card % 2 = 1) (hv_odd : (nbr G v).card % 2 = 1) (hw_odd : (nbr G w).card % 2 = 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hnbr_eq : nbr G x = evenNbr G x ∪ {u, v, w})
    (hnonadj : ¬ G.Adj u v) :
    Lift (addEdges (deleteStar G x (nbr G x)) {s(u, v)}) G 1 := by
  intro P hP
  let A := evenNbr G x
  let H0 := deleteStar G x (nbr G x)
  let H := addEdges H0 {s(u, v)}
  have hGxu : G.Adj x u := (mem_nbr G).mp hu
  have hGxv : G.Adj x v := (mem_nbr G).mp hv
  have hGxw : G.Adj x w := (mem_nbr G).mp hw
  have hA_sub : A ⊆ nbr G x := filter_subset _ _
  have hx_not_A : x ∉ A := fun h => ((mem_nbr G).mp (hA_sub h)).ne rfl
  have hu_not_A : u ∉ A := fun h => by have := (mem_evenActive_iff_dk.mp (mem_evenNbr_iff_dk.mp h).2).2; omega
  have hv_not_A : v ∉ A := fun h => by have := (mem_evenActive_iff_dk.mp (mem_evenNbr_iff_dk.mp h).2).2; omega
  have hw_not_A : w ∉ A := fun h => by have := (mem_evenActive_iff_dk.mp (mem_evenNbr_iff_dk.mp h).2).2; omega
  -- `x` is isolated in `H`.
  have hx_iso : ∀ y : V, ¬ H.Adj x y := by
    intro y hxy
    rcases hxy with ⟨hGx, hnot⟩ | ⟨_, hEq⟩
    · exact hnot ⟨y, (mem_nbr G).mpr hGx, rfl⟩
    · simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hGxu.ne h1
      · exact hGxv.ne h1
  -- Find the unique path `p ∈ P` containing `s(u, v)`.
  have hHuv : H.Adj u v := Or.inr ⟨huv, rfl⟩
  have huv_in : s(u, v) ∈ P.flatMap steps := (hP.2.2 _).mpr hHuv
  obtain ⟨p, hpP, huv_p⟩ := List.mem_flatMap.mp huv_in
  obtain ⟨P1, P2, hP_eq⟩ := List.append_of_mem hpP
  have hsp := hP.1 p hpP
  have hx_not_p : x ∉ p := by
    intro hxp
    cases p with
    | nil => simp [SimplePath] at hsp
    | cons a t =>
      cases t with
      | nil => simp [SimplePath] at hsp
      | cons b r =>
        have hex : ∃ e ∈ steps (a :: b :: r), x ∈ e := by
          have hgen : ∀ (p0 q0 : V) (l0 : List V), x ∈ p0 :: q0 :: l0 → ∃ e ∈ steps (p0 :: q0 :: l0), x ∈ e := by
            intro p0 q0 l0; induction l0 generalizing p0 q0 with
            | nil =>
              intro h; simp only [steps_cons_cons, steps_singleton, List.mem_singleton, exists_eq_left]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> simp
            | cons d s ih =>
              intro h; rcases List.mem_cons.mp h with rfl | htl
              · exact ⟨s(x, q0), List.mem_cons_self, by simp⟩
              · obtain ⟨e, he, hxe⟩ := ih q0 d htl; exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩
          exact hgen a b r hxp
        obtain ⟨e, he, hxe⟩ := hex
        rcases sym2_exists_eq e with ⟨y1, y2, rfl⟩
        have hadj : H.Adj y1 y2 := hsp.2.2 _ he
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact hx_iso y2 hadj
        · exact hx_iso y1 hadj.symm
  obtain ⟨p', hp'len, hp'nd, hp'ends, hp'bag⟩ := splice_edge_detour hsp.1 hsp.2.1 hx_not_p huv_p
  let P' := P1 ++ p' :: P2
  let F := addEdges H0 {s(x, u), s(x, v)}
  have hP'_bag : (↑(P'.flatMap steps) : Multiset (Sym2 V)) + {s(u, v)} =
      ↑(P.flatMap steps) + {s(x, u)} + {s(x, v)} := by
    simp only [P', hP_eq, List.flatMap_append, List.flatMap_cons, ← Multiset.coe_add]
    calc (↑(P1.flatMap steps) : Multiset (Sym2 V)) + (↑(steps p') + ↑(P2.flatMap steps)) + {s(u, v)}
        = ↑(P1.flatMap steps) + ↑(P2.flatMap steps) + (↑(steps p') + {s(u, v)}) := by ac_rfl
      _ = ↑(P1.flatMap steps) + ↑(P2.flatMap steps) + (↑(steps p) + {s(x, u)} + {s(x, v)}) := by rw [hp'bag]
      _ = ↑(P1.flatMap steps) + (↑(steps p) + ↑(P2.flatMap steps)) + {s(x, u)} + {s(x, v)} := by ac_rfl
  have hxu_not_H : s(x, u) ∉ H.edgeSet := fun h => hx_iso u h
  have hxv_not_H : s(x, v) ∉ H.edgeSet := fun h => hx_iso v h
  have hxu_ne_xv : s(x, u) ≠ s(x, v) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exact huv h1; exact hGxv.ne h1
  have hP'_nd : (P'.flatMap steps).Nodup := by
    apply Multiset.coe_nodup.mp
    have hnd_rhs : ((↑(P.flatMap steps) : Multiset (Sym2 V)) + {s(x, u)} + {s(x, v)}).Nodup := by
      rw [Multiset.nodup_add, Multiset.nodup_add]
      refine ⟨⟨Multiset.coe_nodup.mpr hP.2.1, Multiset.nodup_singleton _,
          Multiset.disjoint_right.mpr fun {e} he hmem => by
            rw [Multiset.mem_singleton.mp he, Multiset.mem_coe, hP.2.2] at hmem; exact hxu_not_H hmem⟩,
        Multiset.nodup_singleton _,
        Multiset.disjoint_right.mpr fun {e} he hmem => by
          rw [Multiset.mem_singleton.mp he] at hmem
          rcases Multiset.mem_add.mp hmem with h1 | h2
          · rw [Multiset.mem_coe, hP.2.2] at h1; exact hxv_not_H h1
          · exact hxu_ne_xv (Multiset.mem_singleton.mp h2).symm⟩
    rw [← hP'_bag] at hnd_rhs
    exact (Multiset.nodup_add.mp hnd_rhs).1
  have hP'_acc : Accounts F (P'.flatMap steps) := by
    refine ⟨hP'_nd, fun e => ?_⟩
    have hmem_add := iff_of_eq (congrArg (e ∈ ·) hP'_bag)
    simp only [Multiset.mem_add, Multiset.mem_coe, Multiset.mem_singleton, hP.2.2] at hmem_add
    have he_ne_uv_of_P' : e ∈ P'.flatMap steps → e ≠ s(u, v) := by
      intro hm rfl
      have hnd_lhs : ((↑(P'.flatMap steps) : Multiset (Sym2 V)) + {s(u, v)}).Nodup := by
        rw [hP'_bag, Multiset.nodup_add, Multiset.nodup_add]
        refine ⟨⟨Multiset.coe_nodup.mpr hP.2.1, Multiset.nodup_singleton _,
            Multiset.disjoint_right.mpr fun {e'} he' h1 => by
              rw [Multiset.mem_singleton.mp he', Multiset.mem_coe, hP.2.2] at h1; exact hxu_not_H h1⟩,
          Multiset.nodup_singleton _,
          Multiset.disjoint_right.mpr fun {e'} he' h1 => by
            rw [Multiset.mem_singleton.mp he'] at h1
            rcases Multiset.mem_add.mp h1 with h2 | h3
            · rw [Multiset.mem_coe, hP.2.2] at h2; exact hxv_not_H h2
            · exact hxu_ne_xv (Multiset.mem_singleton.mp h3).symm⟩
      exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnd_lhs).2.2 (Multiset.mem_coe.mpr hm) (Multiset.mem_singleton_self _)
    rcases sym2_exists_eq e with ⟨y1, y2, rfl⟩
    simp only [mem_edgeSet, F, addEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hm
      have hne_uv : s(y1, y2) ≠ s(u, v) := he_ne_uv_of_P' hm
      rcases hmem_add.mp (Or.inl hm) with (hH | hEq1) | hEq2
      · rcases hH with hH0 | ⟨_, hEq⟩
        · exact Or.inl hH0
        · exact (hne_uv hEq).elim
      · have hy : y1 ≠ y2 := by
          rintro rfl; rw [Sym2.eq_iff] at hEq1; rcases hEq1 with ⟨rfl, h⟩ | ⟨rfl, h⟩; exact hGxu.ne h; exact hGxu.ne.symm h
        exact Or.inr ⟨hy, Or.inl hEq1⟩
      · have hy : y1 ≠ y2 := by
          rintro rfl; rw [Sym2.eq_iff] at hEq2; rcases hEq2 with ⟨rfl, h⟩ | ⟨rfl, h⟩; exact hGxv.ne h; exact hGxv.ne.symm h
        exact Or.inr ⟨hy, Or.inr hEq2⟩
    · rintro (hH0 | ⟨_, hEq1 | hEq2⟩)
      · have hne_uv : s(y1, y2) ≠ s(u, v) := by
          intro hEq; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hnonadj hH0.1; exact hnonadj hH0.1.symm
        rcases hmem_add.mpr (Or.inl (Or.inl (Or.inl hH0))) with hm | hEq
        · exact hm
        · exact (hne_uv hEq).elim
      · have hne_uv : s(y1, y2) ≠ s(u, v) := by
          intro hEq; rw [hEq1, Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hGxu.ne h1; exact hGxv.ne h1
        rcases hmem_add.mpr (Or.inl (Or.inr hEq1)) with hm | hEq
        · exact hm
        · exact (hne_uv hEq).elim
      · have hne_uv : s(y1, y2) ≠ s(u, v) := by
          intro hEq; rw [hEq2, Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hGxu.ne h1; exact hGxv.ne h1
        rcases hmem_add.mpr (Or.inr hEq2) with hm | hEq
        · exact hm
        · exact (hne_uv hEq).elim
  have hP'_pd : PathDecomposition F P' := by
    refine ⟨fun q hq => ?_, hP'_acc⟩
    have hok : 2 ≤ q.length ∧ q.Nodup := by
      rcases List.mem_append.mp hq with h1 | h2
      · have hqP : q ∈ P := by rw [hP_eq]; exact List.mem_append_left _ h1
        exact ⟨(hP.1 q hqP).1, (hP.1 q hqP).2.1⟩
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact ⟨hp'len, hp'nd⟩
        · have hqP : q ∈ P := by rw [hP_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h3)
          exact ⟨(hP.1 q hqP).1, (hP.1 q hqP).2.1⟩
    exact ⟨hok.1, hok.2, fun e he => (hP'_acc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩
  have hP'_len : P'.length = P.length := by simp [P', hP_eq]
  have hP'_ends : ∀ y : V, ends P' y = ends P y := fun y => by
    simp only [P', hP_eq, ends, List.flatMap_append, List.flatMap_cons, List.count_append, hp'ends]
  -- Apply `star` to `P'` at `(x, A)` (`A.card = 5`)!
  have hfreshA : FreshStar F x A := by
    refine ⟨hx_not_A, fun z hz hF => ?_⟩
    rcases hF with hH0 | ⟨_, hEq | hEq⟩
    · exact hH0.2 ⟨z, hA_sub hz, rfl⟩
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact hu_not_A hz; exact hGxu.ne h1
    · simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩; exact hv_not_A hz; exact hGxv.ne h1
  -- Compute degrees in `H` to show every `y ∈ nbr F x ∪ A` is odd in `H`, hence `0 < ends P' y`!
  have hdegH : ∀ y : V, (nbr H y).card =
      if y = x then 0
      else if y ∈ A then (nbr G y).card - 1
      else if y = w then (nbr G y).card - 1
      else (nbr G y).card := by
    intro y
    have hdegH0 : (nbr H0 y).card =
        if y = x then (nbr G x).card - (nbr G x).card
        else if y ∈ nbr G x then (nbr G y).card - 1
        else (nbr G y).card := card_nbr_deleteStar (Subset.refl _) y
    by_cases hyx : y = x
    · subst hyx; rw [if_pos rfl, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; exact hx_iso z ((mem_nbr H).mp hz)
    · rw [if_neg hyx]
      have hH0_uv : ¬ H0.Adj u v := fun h => hnonadj h.1
      by_cases hyu : y = u
      · subst hyu
        rw [if_neg hu_not_A, if_neg huw]
        have hnbr_u : nbr H y = insert v (nbr H0 y) := by
          ext z; simp only [mem_nbr, mem_insert, H, addEdges, Set.mem_singleton_iff, Sym2.eq_iff]
          constructor
          · rintro (h0 | ⟨_, ⟨_, rfl⟩ | ⟨h1, _⟩⟩); exact Or.inr h0; exact Or.inl rfl; exact (huv h1).elim
          · rintro (rfl | h0); exact Or.inr ⟨huv, Or.inl ⟨True.intro, rfl⟩⟩; exact Or.inl h0
        have hv_not : v ∉ nbr H0 y := fun h => hH0_uv ((mem_nbr H0).mp h)
        rw [hnbr_u, card_insert_of_notMem hv_not, hdegH0, if_neg hyx, if_pos hu]
        have hpos : 0 < (nbr G y).card := Finset.card_pos.mpr ⟨x, (mem_nbr G).mpr hGxu.symm⟩
        omega
      · by_cases hyv : y = v
        · subst hyv
          rw [if_neg hv_not_A, if_neg hvw]
          have hnbr_v : nbr H y = insert u (nbr H0 y) := by
            ext z; simp only [mem_nbr, mem_insert, H, addEdges, Set.mem_singleton_iff, Sym2.eq_iff]
            constructor
            · rintro (h0 | ⟨_, ⟨h1, _⟩ | ⟨_, rfl⟩⟩); exact Or.inr h0; exact (huv h1.symm).elim; exact Or.inl rfl
            · rintro (rfl | h0); exact Or.inr ⟨huv.symm, Or.inr ⟨True.intro, rfl⟩⟩; exact Or.inl h0
          have hu_not : u ∉ nbr H0 y := fun h => hH0_uv ((mem_nbr H0).mp h).symm
          rw [hnbr_v, card_insert_of_notMem hu_not, hdegH0, if_neg hyx, if_pos hv]
          have hpos : 0 < (nbr G y).card := Finset.card_pos.mpr ⟨x, (mem_nbr G).mpr hGxv.symm⟩
          omega
        · have hnbr_eq' : nbr H y = nbr H0 y := by
            ext z; simp only [mem_nbr, H, addEdges, Set.mem_singleton_iff, Sym2.eq_iff]
            refine ⟨fun h => ?_, fun h => Or.inl h⟩
            rcases h with h0 | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩; exact h0; exact (hyu h1).elim; exact (hyv h1).elim
          rw [hnbr_eq', hdegH0, if_neg hyx]
          by_cases hyA : y ∈ A
          · rw [if_pos hyA, if_pos (hA_sub hyA)]
          · rw [if_neg hyA]
            by_cases hyw : y = w
            · subst hyw; rw [if_pos rfl, if_pos hw]
            · change y ∉ evenNbr G x at hyA
              rw [if_neg hyw, if_neg (by rw [hnbr_eq]; simp [hyA, hyu, hyv, hyw])]
  have hends_star : ∀ y ∈ nbr F x ∪ A, 0 < ends P' y := by
    intro y hy
    rw [hP'_ends y]
    apply odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H P).mp hP)
    rw [hdegH y]
    rcases mem_union.mp hy with hF | hyA
    · have hFxy : F.Adj x y := (mem_nbr F).mp hF
      rcases hFxy with hH0 | ⟨_, hEq | hEq⟩
      · exact (hH0.2 ⟨y, (mem_nbr G).mpr hH0.1, rfl⟩).elim
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · rw [if_neg hGxu.ne.symm, if_neg hu_not_A, if_neg huw]; exact hu_odd
        · exact (hGxu.ne h1).elim
      · simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · rw [if_neg hGxv.ne.symm, if_neg hv_not_A, if_neg hvw]; exact hv_odd
        · exact (hGxv.ne h1).elim
    · have hyx : y ≠ x := fun h => hx_not_A (h ▸ hyA)
      rw [if_neg hyx, if_pos hyA]
      have := mem_evenActive_iff_dk.mp (mem_evenNbr_iff_dk.mp hyA).2; omega
  obtain ⟨R, C, hm, hcom, hlen_sum, hC_le, _⟩ := star hP'_pd hfreshA hends_star
  -- `addStar F x A = deleteEdges G {s(x, w)}`!
  have hF_add_eq : addStar F x A = deleteEdges G {s(x, w)} := by
    ext a b
    simp only [addStar, F, H0, addEdges, deleteStar, deleteEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((⟨hG, hnot⟩ | ⟨_, hEq | hEq⟩) | ⟨_, z, hzA, hEq⟩))
      · refine ⟨hG, fun hEq => hnot ⟨w, hw, hEq⟩⟩
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨hGxu, fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exact huw h1; exact hGxw.ne h1⟩
        · refine ⟨hGxu.symm, fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hGxu.ne.symm h1; exact huw h1⟩
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨hGxv, fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exact hvw h1; exact hGxw.ne h1⟩
        · refine ⟨hGxv.symm, fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hGxv.ne.symm h1; exact hvw h1⟩
      · have hGxz : G.Adj x z := (mem_nbr G).mp (hA_sub hzA)
        have hzw : z ≠ w := fun h => hw_not_A (h ▸ hzA)
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨hGxz, fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exact hzw h1; exact hGxw.ne h1⟩
        · refine ⟨hGxz.symm, fun h => by rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hGxz.ne.symm h1; exact hzw h1⟩
    · rintro ⟨hG, hne_xw⟩
      by_cases hx_ab : ∃ z ∈ nbr G x, s(a, b) = s(x, z)
      · obtain ⟨z, hz, hEq⟩ := hx_ab
        rw [hnbr_eq] at hz; simp only [mem_union, mem_insert, mem_singleton] at hz
        rcases hz with hzA | rfl | rfl | rfl
        · exact Or.inr ⟨hG.ne, z, hzA, hEq⟩
        · exact Or.inl (Or.inr ⟨hG.ne, Or.inl hEq⟩)
        · exact Or.inl (Or.inr ⟨hG.ne, Or.inr hEq⟩)
        · exact (hne_xw hEq).elim
      · exact Or.inl (Or.inl ⟨hG, hx_ab⟩)
  rw [hF_add_eq] at hm
  -- Combine `[x, w]` with `C` (`C.length ≤ 2`, via `short` or empty)!
  have hxw_not_del : s(x, w) ∉ (deleteEdges G {s(x, w)}).edgeSet := fun h => h.2 rfl
  have hC_cov : PathCover (bag [x, w] C) (C.length + 1) := by
    by_cases hC0 : C.length = 0
    · rw [List.eq_nil_of_length_eq_zero hC0]
      refine ⟨[[x, w]], by simp, ?_, ?_⟩
      · intro q hq; rw [List.mem_singleton.mp hq]; exact ⟨by simp, by simp [hGxw.ne]⟩
      · simp [bag, cyclesBag]
    · have hpatch_xw : Patch [x, w] C := by
        refine ⟨by simp, by simp [hGxw.ne], cyclePatch_of_mixed hm, ?_⟩
        rw [bag, steps_cons_cons, steps_singleton, coe_cons_hx, Multiset.coe_nil, add_zero,
          Multiset.nodup_add]
        refine ⟨Multiset.nodup_singleton _, (cyclePatch_of_mixed hm).2,
          Multiset.disjoint_left.mpr fun {e} he hbag => ?_⟩
        rw [Multiset.mem_singleton.mp he] at hbag
        have hmem_m : s(x, w) ∈ R.flatMap steps ++ C.flatMap cycleSteps :=
          List.mem_append_right _ (Multiset.mem_coe.mp hbag)
        exact hxw_not_del ((hm.2.2.2 _).mp hmem_m)
      exact short hpatch_xw (by simp) hcom (by omega) (by simp) (by have hA5' : A.card = 5 := hA5; simp; omega)
  obtain ⟨Q, hQlen, hQval, hQbag⟩ := hC_cov
  have hfinal_bag : (↑((R ++ Q).flatMap steps) : Multiset (Sym2 V)) =
      s(x, w) ::ₘ ↑(R.flatMap steps ++ C.flatMap cycleSteps) := by
    simp only [List.flatMap_append, ← Multiset.coe_add, hQbag, bag, steps_cons_cons,
      steps_singleton, coe_cons_hx, Multiset.coe_nil, add_zero, cyclesBag]
    rw [← Multiset.singleton_add]; ac_rfl
  have hfinal_nd : ((R ++ Q).flatMap steps).Nodup := by
    apply Multiset.coe_nodup.mp
    rw [hfinal_bag, Multiset.nodup_cons]
    exact ⟨fun h => hxw_not_del ((hm.2.2.2 _).mp (Multiset.mem_coe.mp h)), Multiset.coe_nodup.mpr hm.2.2.1⟩
  have hfinal_acc : Accounts G ((R ++ Q).flatMap steps) := by
    refine ⟨hfinal_nd, fun e => ?_⟩
    rw [← Multiset.mem_coe, hfinal_bag, Multiset.mem_cons, Multiset.mem_coe, hm.2.2.2]
    rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [mem_edgeSet, deleteEdges, Set.mem_singleton_iff]
    constructor
    · rintro (hEq | ⟨hG, _⟩)
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGxw; exact hGxw.symm
      · exact hG
    · intro hG
      by_cases hEq : s(a, b) = s(x, w); exact Or.inl hEq; exact Or.inr ⟨hG, hEq⟩
  refine ⟨R ++ Q, ⟨fun q hq => ?_, hfinal_acc⟩, by simp only [List.length_append]; omega⟩
  rcases List.mem_append.mp hq with hqR | hqQ
  · exact ⟨(hm.1 q hqR).1, (hm.1 q hqR).2.1, fun e he => (hfinal_acc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩
  · exact ⟨(hQval q hqQ).1, (hQval q hqQ).2, fun e he => (hfinal_acc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩

/-- **Lemma 3 (`K6_HX3_AND_15_23_UPGRADE.md`, K6 `h_x = 3` Triangle Reduction):**
    If even vertex `x` has 5 even neighbors `A` and 3 odd neighbors `{u, v, w}` with `G.Adj u v`,
    then `H = deleteEdges (deleteStar G x (nbr G x)) {s(u, v)}` lifts to `G` at cost `+1`. -/
theorem restore_k6_hx3_triangle {G : SimpleGraph V} {x u v w : V}
    (hxE : x ∈ evenActive G)
    (hA5 : (evenNbr G x).card = 5)
    (hu : u ∈ nbr G x) (hv : v ∈ nbr G x) (hw : w ∈ nbr G x)
    (hu_odd : (nbr G u).card % 2 = 1) (hv_odd : (nbr G v).card % 2 = 1) (hw_odd : (nbr G w).card % 2 = 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hnbr_eq : nbr G x = evenNbr G x ∪ {u, v, w})
    (hadj_uv : G.Adj u v) :
    Lift (deleteEdges (deleteStar G x (nbr G x)) {s(u, v)}) G 1 := by
  intro P hP
  let A := evenNbr G x
  let H0 := deleteStar G x (nbr G x)
  let H := deleteEdges H0 {s(u, v)}
  let Z := insert u A
  have hGxu : G.Adj x u := (mem_nbr G).mp hu
  have hGxv : G.Adj x v := (mem_nbr G).mp hv
  have hGxw : G.Adj x w := (mem_nbr G).mp hw
  have hA_sub : A ⊆ nbr G x := filter_subset _ _
  have hx_not_A : x ∉ A := fun h => ((mem_nbr G).mp (hA_sub h)).ne rfl
  have hu_not_A : u ∉ A := fun h => by have := (mem_evenActive_iff_dk.mp (mem_evenNbr_iff_dk.mp h).2).2; omega
  have hv_not_A : v ∉ A := fun h => by have := (mem_evenActive_iff_dk.mp (mem_evenNbr_iff_dk.mp h).2).2; omega
  have hw_not_A : w ∉ A := fun h => by have := (mem_evenActive_iff_dk.mp (mem_evenNbr_iff_dk.mp h).2).2; omega
  have hZ_card : Z.card = 6 := by rw [card_insert_of_notMem hu_not_A, hA5]
  have hx_iso : ∀ y : V, ¬ H.Adj x y := fun y hxy => hxy.1.2 ⟨y, (mem_nbr G).mpr hxy.1.1, rfl⟩
  have hfreshZ : FreshStar H x Z :=
    ⟨fun h => by rcases mem_insert.mp h with h1 | h2; exact hGxu.ne h1; exact hx_not_A h2,
      fun z _ h => hx_iso z h⟩
  have hH0_uv : H0.Adj u v := by
    refine ⟨hadj_uv, fun ⟨z, _, hEq⟩ => ?_⟩
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨_, h1⟩; exact hGxu.ne.symm h1; exact hGxv.ne.symm h1
  have hends_Z : ∀ y ∈ nbr H x ∪ Z, 0 < ends P y := by
    intro y hy
    rcases mem_union.mp hy with hnbr | hyZ
    · exact (hx_iso y ((mem_nbr H).mp hnbr)).elim
    · apply odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H P).mp hP)
      have hdegH0 : (nbr H0 y).card =
          if y = x then (nbr G x).card - (nbr G x).card
          else if y ∈ nbr G x then (nbr G y).card - 1
          else (nbr G y).card := card_nbr_deleteStar (Subset.refl _) y
      have hdegH : (nbr H y).card = (nbr H0 y).card - (if y = u ∨ y = v then 1 else 0) :=
        card_nbr_deleteEdge hH0_uv y
      rcases mem_insert.mp hyZ with rfl | hyA
      · rw [hdegH, hdegH0, if_neg hGxu.ne.symm, if_pos hu, if_pos (Or.inl rfl)]
        have hge2 : 2 ≤ (nbr G y).card := by
          have hsub2 : ({x, v} : Finset V) ⊆ nbr G y := by
            intro t ht; simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl; exact (mem_nbr G).mpr hGxu.symm; exact (mem_nbr G).mpr hadj_uv
          exact (by rw [card_pair hGxv.ne] : 2 = ({x, v} : Finset V).card).trans_le (card_le_card hsub2)
        omega
      · have hyx : y ≠ x := fun h => hx_not_A (h ▸ hyA)
        have hyu : y ≠ u := fun h => hu_not_A (h ▸ hyA)
        have hyv : y ≠ v := fun h => hv_not_A (h ▸ hyA)
        rw [hdegH, hdegH0, if_neg hyx, if_pos (hA_sub hyA), if_neg (by push Not; exact ⟨hyu, hyv⟩)]
        have := mem_evenActive_iff_dk.mp (mem_evenNbr_iff_dk.mp hyA).2; omega
  obtain ⟨R, C, hm, hcom, hlen_sum, hC_le, _⟩ := star hP hfreshZ hends_Z
  -- The remaining edges of `G` outside `addStar H x Z` are `{s(u, v), s(v, x), s(x, w)} = steps [u, v, x, w]`!
  let W : List V := [u, v, x, w]
  have hW_nd : W.Nodup := by
    simp only [W, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨huv, hGxu.ne.symm, huw⟩, ⟨hGxv.ne.symm, hvw⟩, hGxw.ne⟩
  have hadd_eq : addStar H x Z = deleteEdges G {s(u, v), s(v, x), s(x, w)} := by
    ext a b
    simp only [addStar, H, H0, addEdges, deleteEdges, deleteStar, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨⟨hG, hnotx⟩, hne_uv⟩ | ⟨_, z, hzZ, hEq⟩)
      · refine ⟨hG, ?_⟩
        rintro (h1 | h2 | h3)
        · exact hne_uv h1
        · exact hnotx ⟨v, hv, by rw [h2, Sym2.eq_swap]⟩
        · exact hnotx ⟨w, hw, h3⟩
      · have hz_in : z ∈ nbr G x := by rcases mem_insert.mp hzZ with rfl | hzA; exact hu; exact hA_sub hzA
        have hGxz : G.Adj x z := (mem_nbr G).mp hz_in
        have hzv : z ≠ v := by rcases mem_insert.mp hzZ with rfl | hzA; exact huv; exact fun h => hv_not_A (h ▸ hzA)
        have hzw : z ≠ w := by rcases mem_insert.mp hzZ with rfl | hzA; exact huw; exact fun h => hw_not_A (h ▸ hzA)
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨hGxz, ?_⟩
          rintro (h1 | h2 | h3)
          · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨h, _⟩ | ⟨h, _⟩; exact hGxu.ne h; exact hGxv.ne h
          · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨h, _⟩ | ⟨_, h⟩; exact hGxv.ne h; exact hzv h
          · rw [Sym2.eq_iff] at h3; rcases h3 with ⟨_, h⟩ | ⟨h, _⟩; exact hzw h; exact hGxw.ne h
        · refine ⟨hGxz.symm, ?_⟩
          rintro (h1 | h2 | h3)
          · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨_, h⟩ | ⟨_, h⟩; exact hGxv.ne h; exact hGxu.ne h
          · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨h, _⟩ | ⟨_, h⟩; exact hzv h; exact hGxv.ne h
          · rw [Sym2.eq_iff] at h3; rcases h3 with ⟨h, _⟩ | ⟨h, _⟩; exact hGxz.ne.symm h; exact hzw h
    · rintro ⟨hG, hnot3⟩
      by_cases hx_ab : ∃ z ∈ nbr G x, s(a, b) = s(x, z)
      · obtain ⟨z, hz, hEq⟩ := hx_ab
        rw [hnbr_eq] at hz; simp only [mem_union, mem_insert, mem_singleton] at hz
        rcases hz with hzA | hzu | hzv | hzw
        · exact Or.inr ⟨hG.ne, z, mem_insert_of_mem hzA, hEq⟩
        · rw [hzu] at hEq; exact Or.inr ⟨hG.ne, u, mem_insert_self u A, hEq⟩
        · rw [hzv] at hEq; exact (hnot3 (Or.inr (Or.inl (by rw [hEq, Sym2.eq_swap])))).elim
        · rw [hzw] at hEq; exact (hnot3 (Or.inr (Or.inr hEq))).elim
      · exact Or.inl ⟨⟨hG, hx_ab⟩, fun h1 => hnot3 (Or.inl h1)⟩
  rw [hadd_eq] at hm
  have hW_disj : ∀ e ∈ steps W, e ∉ (deleteEdges G {s(u, v), s(v, x), s(x, w)}).edgeSet := by
    intro e he hmem
    simp only [W, steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hmem.2 (Or.inl rfl)
    · exact hmem.2 (Or.inr (Or.inl rfl))
    · exact hmem.2 (Or.inr (Or.inr rfl))
  have hW_patch : Patch W C := by
    refine ⟨by simp [W], hW_nd, cyclePatch_of_mixed hm, ?_⟩
    rw [bag, Multiset.nodup_add]
    have hWst_nd : (steps W).Nodup := by
      simp only [W, steps_cons_cons, steps_singleton, List.nodup_cons, List.mem_cons,
        List.mem_nil_iff, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
      · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact huv h1; exact hGxu.ne.symm h1
      · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hGxu.ne.symm h1; exact huw h1
      · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hGxv.ne.symm h1; exact hvw h1
    refine ⟨Multiset.coe_nodup.mpr hWst_nd, (cyclePatch_of_mixed hm).2,
      Multiset.disjoint_left.mpr fun {e} he hbag => ?_⟩
    exact hW_disj e (Multiset.mem_coe.mp he) ((hm.2.2.2 e).mp (List.mem_append_right _ (Multiset.mem_coe.mp hbag)))
  -- Cover `bag W C` by `C.length + 1` paths (`C.length ≤ 3`: `0`, `1-2` via `short`, `3` via `path4_three_cycles`)!
  have hC_cov : PathCover (bag W C) (C.length + 1) := by
    by_cases hC0 : C.length = 0
    · rw [List.eq_nil_of_length_eq_zero hC0]
      refine ⟨[W], by simp, ?_, ?_⟩
      · intro q hq; rw [List.mem_singleton.mp hq]; exact ⟨by simp [W], hW_nd⟩
      · simp [bag, cyclesBag]
    · by_cases hC2 : C.length ≤ 2
      · exact short hW_patch (by simp [W]) hcom (by omega) (by simp [W]) (by simp [W]; omega)
      · have hC3 : C.length = 3 := by omega
        cases C with
        | nil => simp at hC3
        | cons C0 r1 =>
          cases r1 with
          | nil => simp at hC3
          | cons C1 r2 =>
            cases r2 with
            | nil => simp at hC3
            | cons C2 r3 =>
              cases r3 with
              | cons _ _ => simp at hC3
              | nil =>
                let Cf : Fin 3 → List V := ![C0, C1, C2]
                have hcf_eq : [Cf 0, Cf 1, Cf 2] = [C0, C1, C2] := rfl
                exact path4_three_cycles (C := Cf) hW_patch
                  (fun i => by fin_cases i <;> exact hcom _ (by simp [Cf]))
  obtain ⟨Q, hQlen, hQval, hQbag⟩ := hC_cov
  have hfinal_bag : (↑((R ++ Q).flatMap steps) : Multiset (Sym2 V)) =
      ↑(steps W) + ↑(R.flatMap steps ++ C.flatMap cycleSteps) := by
    simp only [List.flatMap_append, ← Multiset.coe_add, hQbag, bag, cyclesBag]; ac_rfl
  have hW_steps_nd : (steps W).Nodup := by
    have := (Multiset.nodup_add.mp hW_patch.2.2.2).1
    exact Multiset.coe_nodup.mp this
  have hfinal_nd : ((R ++ Q).flatMap steps).Nodup := by
    apply Multiset.coe_nodup.mp
    rw [hfinal_bag, Multiset.nodup_add]
    refine ⟨Multiset.coe_nodup.mpr hW_steps_nd, Multiset.coe_nodup.mpr hm.2.2.1,
      Multiset.disjoint_left.mpr fun {e} he hmem => ?_⟩
    exact hW_disj e (Multiset.mem_coe.mp he) ((hm.2.2.2 e).mp (Multiset.mem_coe.mp hmem))
  have hfinal_acc : Accounts G ((R ++ Q).flatMap steps) := by
    refine ⟨hfinal_nd, fun e => ?_⟩
    rw [← Multiset.mem_coe, hfinal_bag, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe, hm.2.2.2]
    rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [W, steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false,
      mem_edgeSet, deleteEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((h1 | h2 | h3) | ⟨hG, _⟩)
      · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj_uv; exact hadj_uv.symm
      · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGxv.symm; exact hGxv
      · rw [Sym2.eq_iff] at h3; rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGxw; exact hGxw.symm
      · exact hG
    · intro hG
      by_cases h3 : s(a, b) = s(u, v) ∨ s(a, b) = s(v, x) ∨ s(a, b) = s(x, w)
      · exact Or.inl h3
      · exact Or.inr ⟨hG, h3⟩
  refine ⟨R ++ Q, ⟨fun q hq => ?_, hfinal_acc⟩, by simp only [List.length_append]; omega⟩
  rcases List.mem_append.mp hq with hqR | hqQ
  · exact ⟨(hm.1 q hqR).1, (hm.1 q hqR).2.1, fun e he => (hfinal_acc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩
  · exact ⟨(hQval q hqQ).1, (hQval q hqQ).2, fun e he => (hfinal_acc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩

end K6Hx3Reductions

end
end Gallai
