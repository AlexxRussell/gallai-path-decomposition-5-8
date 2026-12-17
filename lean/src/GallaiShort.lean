import GallaiBridge

/-!
# GallaiShort: Opening Cycles Along a Short Path (§4.1 and §4.2)

Pure list and multiset combinatorial proofs of:
- `single4`: one cycle meeting a path of size at most 4 partitions into 2 paths.
- `single5`: one cycle containing the last 4 vertices of a size-5 path and missing `bd` or `ce`
  partitions into 2 paths.
- `short`: `s ≥ 1` cycles sharing a vertex `x` with a path `p` (`p.length ≤ 4`, `p.length + s ≤ 6`)
  partition into at most `s + 1` paths.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Multiset, Patch, PathCover, and Cycle Arc Helpers -/

private lemma coe_cons_eq {α : Type*} (a : α) (l : List α) :
    (↑(a :: l) : Multiset α) = {a} + ↑l := by
  rw [← Multiset.cons_coe, Multiset.singleton_add]

private lemma nodup_of_coe_eq {α : Type*} {l1 l2 : List α}
    (hnd : l2.Nodup) (h : (↑l1 : Multiset α) = ↑l2) : l1.Nodup :=
  (Multiset.coe_eq_coe.mp h).nodup_iff.mpr hnd

private lemma mem_iff_of_coe_eq {α : Type*} {l1 l2 : List α}
    (h : (↑l1 : Multiset α) = ↑l2) (x : α) : x ∈ l1 ↔ x ∈ l2 :=
  (Multiset.coe_eq_coe.mp h).mem_iff

private lemma steps_cons_of_ne_nil {V : Type*} (a : V) {t : List V} (ht : t ≠ []) :
    steps (a :: t) = s(a, t.head ht) :: steps t := by
  cases t with
  | nil => exact (ht rfl).elim
  | cons b r => rfl

private lemma mem_cycleSteps_of_mem_steps {V : Type*} {c : List V} {e : Sym2 V}
    (he : e ∈ steps c) : e ∈ cycleSteps c := by
  cases c with
  | nil => simp at he
  | cons a t =>
    rw [cycleSteps_eq_snoc (List.cons_ne_nil a t)]
    exact List.mem_append_left _ he

private lemma head_ne_getLast_of_nodup {V : Type*} {l : List V}
    (hlen : 2 ≤ l.length) (hnd : l.Nodup) (hne : l ≠ []) :
    l.head hne ≠ l.getLast hne := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      obtain ⟨ha, _⟩ := List.nodup_cons.mp hnd
      rw [List.head_cons, List.getLast_cons (List.cons_ne_nil b r)]
      intro h
      exact ha (h ▸ List.getLast_mem (List.cons_ne_nil b r))

private lemma pathCover_mono {V : Type*} {L : Multiset (Sym2 V)} {b1 b2 : ℕ}
    (h : PathCover L b1) (hle : b1 ≤ b2) : PathCover L b2 := by
  obtain ⟨P, hPlen, hPvalid, hPbag⟩ := h
  exact ⟨P, le_trans hPlen hle, hPvalid, hPbag⟩

private lemma pathCover_cons {V : Type*} {p : List V} {L : Multiset (Sym2 V)} {b : ℕ}
    (hlen : 2 ≤ p.length) (hnd : p.Nodup) (hcov : PathCover L b) :
    PathCover ((↑(steps p) : Multiset (Sym2 V)) + L) (b + 1) := by
  obtain ⟨P, hPlen, hPvalid, hPbag⟩ := hcov
  refine ⟨p :: P, by simp; omega, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hqP
    · exact ⟨hlen, hnd⟩
    · exact hPvalid q hqP
  · rw [List.flatMap_cons, ← Multiset.coe_add, hPbag]

private lemma pathCover_pair {V : Type*} {p1 p2 : List V} {L : Multiset (Sym2 V)}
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

private lemma pathCover_triple {V : Type*} {p1 p2 p3 : List V} {L : Multiset (Sym2 V)}
    (h1len : 2 ≤ p1.length) (h1nd : p1.Nodup)
    (h2len : 2 ≤ p2.length) (h2nd : p2.Nodup)
    (h3len : 2 ≤ p3.length) (h3nd : p3.Nodup)
    (hbag : (↑(steps p1) : Multiset (Sym2 V)) + ↑(steps p2) + ↑(steps p3) = L) :
    PathCover L 3 := by
  refine ⟨[p1, p2, p3], by simp, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨h1len, h1nd⟩
    · exact ⟨h2len, h2nd⟩
    · exact ⟨h3len, h3nd⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add]
    rw [← add_assoc]
    exact hbag

private lemma cyclesBag_singleton {V : Type*} (c : List V) :
    cyclesBag [c] = ↑(cycleSteps c) := by
  simp [cyclesBag]

private lemma cyclesBag_cons {V : Type*} (c : List V) (C : List (List V)) :
    cyclesBag (c :: C) = ↑(cycleSteps c) + cyclesBag C := by
  simp [cyclesBag, ← Multiset.coe_add]

private lemma cyclesBag_append {V : Type*} (C1 C2 : List (List V)) :
    cyclesBag (C1 ++ C2) = cyclesBag C1 + cyclesBag C2 := by
  simp [cyclesBag, List.flatMap_append, ← Multiset.coe_add]

private lemma cyclesBag_extract {V : Type*} (C1 : List (List V)) (c : List V) (C2 : List (List V)) :
    cyclesBag (C1 ++ c :: C2) = ↑(cycleSteps c) + cyclesBag (C1 ++ C2) := by
  rw [cyclesBag_append, cyclesBag_cons, cyclesBag_append]
  ac_rfl

private lemma bag_reverse {V : Type*} (p : List V) (C : List (List V)) :
    bag p.reverse C = bag p C := by
  simp [bag, steps_reverse_multiset]

private lemma patch_reverse {V : Type*} {p : List V} {C : List (List V)}
    (hp : Patch p C) : Patch p.reverse C := by
  obtain ⟨hne, hnd, hcp, hbag⟩ := hp
  refine ⟨List.reverse_ne_nil_iff.mpr hne, List.nodup_reverse.mpr hnd, hcp, ?_⟩
  rwa [bag_reverse]

private lemma patch_step_not_mem_cycle {V : Type*} {p : List V} {C : List (List V)}
    (hp : Patch p C) {c : List V} (hc : c ∈ C) {e : Sym2 V} (he : e ∈ steps p) :
    e ∉ cycleSteps c := by
  intro hec
  have hdisj := (Multiset.nodup_add.mp hp.2.2.2).2.2
  have hmem_bag : e ∈ cyclesBag C := by
    simp only [cyclesBag, Multiset.mem_coe, List.mem_flatMap]
    exact ⟨c, hc, hec⟩
  exact Multiset.disjoint_left.mp hdisj (Multiset.mem_coe.mpr he) hmem_bag

private lemma bag_swap_two {V : Type*} (p S T : List V) :
    bag p [S, T] = bag p [T, S] := by
  simp only [bag, cyclesBag_cons]
  ac_rfl

private lemma patch_swap_two {V : Type*} {p S T : List V}
    (hp : Patch p [S, T]) : Patch p [T, S] := by
  obtain ⟨hne, hnd, ⟨hCvalid, hCnd⟩, hbag⟩ := hp
  refine ⟨hne, hnd, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with h | h
    · rw [h]; exact hCvalid T (by simp)
    · rw [h]; exact hCvalid S (by simp)
  · have heq : cyclesBag [T, S] = cyclesBag [S, T] := by
      simp only [cyclesBag_cons]; ac_rfl
    rwa [heq]
  · rwa [bag_swap_two p T S]

private lemma patch_two_disjoint {V : Type*} {p S T : List V}
    (hp : Patch p [S, T]) {e : Sym2 V} (he : e ∈ cycleSteps S) :
    e ∉ cycleSteps T := by
  have hcb : cyclesBag [S, T] = ↑(cycleSteps S) + ↑(cycleSteps T) := by
    rw [cyclesBag_cons, cyclesBag_singleton]
  have hnd : (↑(cycleSteps S) + ↑(cycleSteps T) : Multiset (Sym2 V)).Nodup :=
    hcb ▸ hp.2.2.1.2
  have hdisj := (Multiset.nodup_add.mp hnd).2.2
  intro heT
  exact Multiset.disjoint_left.mp hdisj (Multiset.mem_coe.mpr he) (Multiset.mem_coe.mpr heT)

private lemma cycle_third_nbr_eq {V : Type*} {c : List V} (hlen : 3 ≤ c.length) (hnd : c.Nodup)
    {v b x a : V} (hb : s(v, b) ∈ cycleSteps c) (hx : s(v, x) ∈ cycleSteps c)
    (ha : s(v, a) ∈ cycleSteps c) (hbx : b ≠ x) (hab : a ≠ b) : a = x := by
  obtain ⟨y, z, _, _, _, _, _, hnbr⟩ := cycle_two_nbrs hlen hnd (mem_of_mem_cycleSteps hb).1
  rcases (hnbr b).mp hb with rfl | rfl <;>
  rcases (hnbr x).mp hx with rfl | rfl <;>
  rcases (hnbr a).mp ha with rfl | rfl <;>
  first | rfl | exact (hbx rfl).elim | exact (hab rfl).elim

/-- Any `Nodup` path `w` of length at least 2 whose steps all lie in `cycleSteps c`
    extends to a rotated or reversed copy `w ++ X` of the cycle `c`. -/
private lemma cycle_extend_arc {V : Type*} {c w : List V}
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
        -- Base case: `w = [u, a]`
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
          refine ⟨R ++ [z], ?_, ?_, ?_⟩
          · simpa [hc'eq] using hc'nd
          · intro w'; simpa [hc'eq] using hc'mem w'
          · simpa [hc'eq] using hc'bag
        · exact (hu_not (mem_of_mem_steps htail).1).elim
        · have haz : a = z := by
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨huz, _⟩ | ⟨_, rfl⟩
            · exact (hu_not (huz ▸ List.mem_cons_of_mem y
                (List.mem_append_right R List.mem_cons_self))).elim
            · rfl
          subst a
          refine ⟨R.reverse ++ [y], ?_, ?_, ?_⟩
          · refine nodup_of_coe_eq hc'nd ?_
            rw [hc'eq]
            simp only [List.cons_append, List.nil_append, ← Multiset.coe_add,
              Multiset.coe_reverse, coe_cons_eq, Multiset.coe_nil, add_zero]
            ac_rfl
          · intro w'
            have hcoe : (↑([u, z] ++ (R.reverse ++ [y])) : Multiset V) = ↑c' := by
              rw [hc'eq]
              simp only [List.cons_append, List.nil_append, ← Multiset.coe_add,
                Multiset.coe_reverse, coe_cons_eq, Multiset.coe_nil, add_zero]
              ac_rfl
            exact (mem_iff_of_coe_eq hcoe w').trans (hc'mem w')
          · have hrev : c'.reverse = (z :: R.reverse ++ [y]) ++ [u] := by
              rw [hc'eq]; simp [List.append_assoc]
            have hrot := cycleSteps_rotate_multiset (z :: R.reverse ++ [y]) [u]
            rw [← hrev, cycleSteps_reverse_multiset, hc'bag] at hrot
            simpa [List.append_assoc] using hrot
      | cons u2 rest2 =>
        -- Inductive step: `w0 = u :: u2 :: rest2` has length ≥ 2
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
          have hcard : (w0 ++ X).length = c.length := by
            have := (List.nodup_iff_count_le_one.mp hc'nd)
            have hperm : (w0 ++ X).Perm c :=
              (List.perm_ext_iff_of_nodup hc'nd hnd).mpr hc'mem
            exact hperm.length_eq
          omega
        set v := w0.getLast hw0ne
        let w1 := w0.dropLast
        have hw0eq : w0 = w1 ++ [v] := (List.dropLast_append_getLast hw0ne).symm
        have hw1ne : w1 ≠ [] := by
          intro h
          have : w0.length = 1 := by rw [hw0eq, h]; simp
          omega
        set b := w1.getLast hw1ne
        have hbv_step : s(b, v) ∈ steps w0 := by
          rw [hw0eq, steps_snoc hw1ne v]
          exact List.mem_append_right _ List.mem_cons_self
        have hvb_c' : s(v, b) ∈ cycleSteps (w0 ++ X) := by
          rw [Sym2.eq_swap]
          exact (hmem_iff _).mpr (hw0steps _ hbv_step)
        have hva_c' : s(v, a) ∈ cycleSteps (w0 ++ X) := (hmem_iff _).mpr hva
        have hb_mem_w0 : b ∈ w0 := by
          rw [hw0eq]
          exact List.mem_append_left _ (List.getLast_mem hw1ne)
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
            rw [hh0_eq]
            exact (head_ne_getLast_of_nodup hw1len hw1nd hw1ne).symm
          have hah0 : a = h0 := cycle_third_nbr_eq hc'len hc'nd hvb_c' hvh0_c' hva_c' hbh0 hab
          exact (ha_not_w0 (hah0 ▸ List.head_mem hw0ne)).elim
        | cons x X' =>
          have hvx_c' : s(v, x) ∈ cycleSteps (w0 ++ x :: X') := by
            apply mem_cycleSteps_of_mem_steps
            rw [steps_append_of_ne_nil hw0ne (List.cons_ne_nil x X')]
            exact List.mem_append_right _ List.mem_cons_self
          have hx_not_w0 : x ∉ w0 := fun hmem =>
            (List.nodup_append.mp hc'nd).2.2 x hmem x List.mem_cons_self rfl
          have hbx : b ≠ x := fun h => hx_not_w0 (h ▸ hb_mem_w0)
          have hax : a = x := cycle_third_nbr_eq hc'len hc'nd hvb_c' hvx_c' hva_c' hbx hab
          subst hax
          refine ⟨X', ?_, ?_, ?_⟩
          · simpa [List.append_assoc] using hc'nd
          · intro w'; simpa [List.append_assoc] using hc'mem w'
          · simpa [List.append_assoc] using hc'bag

/-! ## Section 2: First-Contact Cut and Blocked-Contact Analysis -/

private lemma first_contact {V : Type*} {p c : List V} (hmeet : ∃ v, v ∈ p ∧ v ∈ c) :
    ∃ L v R, p = L ++ v :: R ∧ v ∈ c ∧ ∀ u ∈ L, u ∉ c := by
  induction p with
  | nil =>
    rcases hmeet with ⟨v, hv, _⟩
    simp at hv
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

/-- First-contact cut step: given `p = L ++ v :: R` with `L` disjoint from `c`,
    `v ∈ c`, and a cycle neighbour `y ∉ p` of `v` in `c`, produce `q1 = L ++ O_c(v, y)`
    and `q2 = y :: v :: R` partitioning `steps p + cycleSteps c`. -/
private lemma first_contact_step {V : Type*} {L R c : List V} {v y : V}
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
    subst heq
    exact hLdisj u hu ((homem u).mp hw)
  have hq2_nd : (y :: v :: R).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun hy => hy_not (List.mem_append_right L hy), hvRnd⟩
  refine ⟨L ++ o, hq1_len, hq1_nd, by simp, hq2_nd, ?_⟩
  cases o with
  | nil => exact (hone rfl).elim
  | cons v0 otail =>
    simp only [List.head_cons] at hohd
    subst v0
    rw [steps_append_cons L v otail, steps_append_cons L v R, steps_cons_cons, hobag]
    rw [Sym2.eq_swap (a := y) (b := v)]
    simp only [← Multiset.coe_add, coe_cons_eq]
    rw [← Multiset.singleton_add]
    ac_rfl

/-- If first-contact cut at `v` fails (every cycle neighbour of `v` in `c` lies in `p = L ++ v :: R`),
    then both distinct cycle neighbours `y1, y2` of `v` lie in `R.tail` (so `3 ≤ R.length` and
    `L.length + 4 ≤ p.length`). -/
private lemma blocked_first_contact_nbrs {V : Type*} {L R c : List V} {v : V}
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
    have hmem := hblock y1 hvy1
    rcases List.mem_append.mp hmem with hL | hvR
    · exact (hLdisj y1 hL hy1c).elim
    · rcases List.mem_cons.mp hvR with rfl | hR
      · exact (hy1v rfl).elim
      · exact hR
  have hy2R : y2 ∈ R := by
    have hmem := hblock y2 hvy2
    rcases List.mem_append.mp hmem with hL | hvR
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
      rcases List.mem_cons.mp hy1R with rfl | h
      · exact (hvw_not hvy1).elim
      · exact h
    have hy2R' : y2 ∈ R' := by
      rcases List.mem_cons.mp hy2R with rfl | h
      · exact (hvw_not hvy2).elim
      · exact h
    exact ⟨w, R', y1, y2, rfl, hy1R', hy2R', hy12, hvy1, hvy2⟩

private lemma two_distinct_mem_length {α : Type*} {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) : 2 ≤ l.length := by
  cases l with
  | nil => simp at hx
  | cons a t =>
    cases t with
    | nil =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
      exact (hxy (hx.trans hy.symm)).elim
    | cons b r => simp

/-! ## Section 3: One Cycle, Size at Most 4 (`single4`) -/

/-- Shared K4 + outside-arc multiset identity used in both `single4` (Eq. 2) and `short`. -/
private lemma k4_arc_steps_eq {V : Type*} (a b c0 d x1 : V) (X' : List V) :
    (↑(steps [a, d, c0, b, x1]) : Multiset (Sym2 V)) +
      ↑(steps ([d, b, a, c0] ++ (x1 :: X').reverse)) =
    ↑(steps [a, b, c0, d]) + ↑(cycleSteps (c0 :: a :: d :: b :: x1 :: X')) := by
  set X := x1 :: X'
  have hXne : X ≠ [] := List.cons_ne_nil x1 X'
  have hXrne : X.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hXne
  have h1 : steps ([d, b, a, c0] ++ X.reverse) =
      s(d, b) :: s(b, a) :: s(a, c0) :: s(c0, X.reverse.head hXrne) :: steps X.reverse := by
    simp only [List.cons_append, List.nil_append, steps_cons_cons]
    rw [steps_cons_of_ne_nil c0 hXrne]
  have hhead : X.reverse.head hXrne = X.getLast hXne := List.head_reverse hXrne
  have h2 : cycleSteps (c0 :: a :: d :: b :: X) =
      s(c0, a) :: s(a, d) :: s(d, b) :: s(b, x1) :: steps X ++ [s(X.getLast hXne, c0)] := by
    have hne : c0 :: a :: d :: b :: X ≠ [] := List.cons_ne_nil _ _
    rw [cycleSteps_eq_snoc hne]
    have hlst : (c0 :: a :: d :: b :: X).getLast hne = X.getLast hXne := by
      simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hXne]
    rw [hlst, List.head_cons]
    simp only [X, steps_cons_cons, List.cons_append]
  rw [h1, hhead, h2]
  simp only [← Multiset.coe_add, steps_reverse_multiset, steps_cons_cons, steps_singleton,
    coe_cons_eq, Multiset.coe_nil, add_zero]
  rw [Sym2.eq_swap (a := d) (b := c0), Sym2.eq_swap (a := c0) (b := b),
    Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := a) (b := c0),
    Sym2.eq_swap (a := c0) (b := X.getLast hXne)]
  ac_rfl

theorem single4 {V : Type*} {p c : List V} (hpatch : Patch p [c])
    (hmeet : ∃ v, v ∈ p ∧ v ∈ c) (hlen : p.length ≤ 4) :
    PathCover (bag p [c]) 2 := by
  have hclen : 3 ≤ c.length := (hpatch.2.2.1.1 c List.mem_cons_self).1
  have hcnd : c.Nodup := (hpatch.2.2.1.1 c List.mem_cons_self).2
  have hbag_eq : bag p [c] = ↑(steps p) + ↑(cycleSteps c) := by
    simp [bag, cyclesBag_singleton]
  -- Try first-contact cut from the front of `p`.
  obtain ⟨L, v, R, hp_eq, hvc, hLdisj⟩ := first_contact hmeet
  by_cases hcut1 : ∃ y, s(v, y) ∈ cycleSteps c ∧ y ∉ p
  · obtain ⟨y, hvy, hy_not⟩ := hcut1
    obtain ⟨q1, hq1l, hq1nd, hq2l, hq2nd, hqbag⟩ :=
      first_contact_step (hp_eq ▸ hpatch.2.1) hclen hcnd hLdisj (hp_eq ▸ hy_not) hvy
    rw [hbag_eq, hp_eq]
    exact pathCover_pair hq1l hq1nd hq2l hq2nd hqbag
  · push Not at hcut1
    have hdisj_p : ∀ e ∈ steps (L ++ v :: R), e ∉ cycleSteps c := fun e he =>
      patch_step_not_mem_cycle hpatch List.mem_cons_self (hp_eq ▸ he)
    obtain ⟨w, R', y1, y2, hR_eq, hy1R', hy2R', hy12, hvy1, hvy2⟩ :=
      blocked_first_contact_nbrs hdisj_p hclen hcnd hvc hLdisj (fun y hy => hp_eq ▸ hcut1 y hy)
    have hR'len : 2 ≤ R'.length := two_distinct_mem_length hy1R' hy2R' hy12
    have hplen_eq : p.length = L.length + 1 + (R'.length + 1) := by
      rw [hp_eq, hR_eq]; simp; omega
    have hL_nil : L = [] := by
      cases L with
      | nil => rfl
      | cons _ _ => simp at hplen_eq; omega
    have hR'len2 : R'.length = 2 := by rw [hL_nil] at hplen_eq; simp at hplen_eq; omega
    cases R' with
    | nil => simp at hR'len2
    | cons c0 rest =>
      cases rest with
      | nil => simp at hR'len2
      | cons d rest2 =>
        cases rest2 with
        | cons _ _ => simp at hR'len2
        | nil =>
          -- `p = [v, w, c0, d]`, rename `a := v`, `b := w`
          set a := v
          set b := w
          have hp4 : p = [a, b, c0, d] := by simpa [hL_nil, hR_eq] using hp_eq
          have hpnd4 : ([a, b, c0, d] : List V).Nodup := hp4 ▸ hpatch.2.1
          -- Front blockage gives `s(a, c0), s(a, d) ∈ cycleSteps c`.
          have ha_nbrs : s(a, c0) ∈ cycleSteps c ∧ s(a, d) ∈ cycleSteps c := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy1R' hy2R'
            rcases hy1R' with rfl | rfl <;> rcases hy2R' with rfl | rfl
            · exact (hy12 rfl).elim
            · exact ⟨hvy1, hvy2⟩
            · exact ⟨hvy2, hvy1⟩
            · exact (hy12 rfl).elim
          -- Try first-contact cut from the reverse `[d, c0, b, a]`.
          have hpatch_rev : Patch [d, c0, b, a] [c] := by
            have := patch_reverse hpatch
            simpa [hp4] using this
          have hmeet_rev : ∃ u, u ∈ ([d, c0, b, a] : List V) ∧ u ∈ c :=
            ⟨a, by simp, hvc⟩
          obtain ⟨Lr, vr, Rr, hrev_eq, hvrc, hLrdisj⟩ := first_contact hmeet_rev
          by_cases hcut2 : ∃ y, s(vr, y) ∈ cycleSteps c ∧ y ∉ ([d, c0, b, a] : List V)
          · obtain ⟨y, hvry, hy_not⟩ := hcut2
            obtain ⟨q1, hq1l, hq1nd, hq2l, hq2nd, hqbag⟩ :=
              first_contact_step (hrev_eq ▸ hpatch_rev.2.1) hclen hcnd hLrdisj
                (hrev_eq ▸ hy_not) hvry
            have hbag_rev : bag p [c] = ↑(steps (Lr ++ vr :: Rr)) + ↑(cycleSteps c) := by
              rw [← bag_reverse, hp4]
              simp [bag, cyclesBag_singleton, hrev_eq]
            rw [hbag_rev]
            exact pathCover_pair hq1l hq1nd hq2l hq2nd hqbag
          · push Not at hcut2
            have hdisj_rev : ∀ e ∈ steps (Lr ++ vr :: Rr), e ∉ cycleSteps c := fun e he =>
              patch_step_not_mem_cycle hpatch_rev List.mem_cons_self (hrev_eq ▸ he)
            obtain ⟨wr, Rr', z1, z2, hRr_eq, hz1R', hz2R', hz12, hvrz1, hvrz2⟩ :=
              blocked_first_contact_nbrs hdisj_rev hclen hcnd hvrc hLrdisj
                (fun y hy => hrev_eq ▸ hcut2 y hy)
            have hRr'len : 2 ≤ Rr'.length := two_distinct_mem_length hz1R' hz2R' hz12
            have hrev_len : 4 = Lr.length + 1 + (Rr'.length + 1) := by
              have h := congrArg List.length hrev_eq
              rw [hRr_eq] at h; simp at h; omega
            have hLr_nil : Lr = [] := by
              cases Lr with
              | nil => rfl
              | cons _ _ => simp at hrev_len; omega
            have hvr_eq : vr = d ∧ Rr' = [b, a] := by
              rw [hLr_nil, hRr_eq] at hrev_eq
              simp only [List.nil_append, List.cons.injEq] at hrev_eq
              exact ⟨hrev_eq.1.symm, hrev_eq.2.2.symm⟩
            obtain ⟨hvr_d, hRr'_eq⟩ := hvr_eq
            subst vr
            subst Rr'
            have hdb : s(d, b) ∈ cycleSteps c := by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz1R' hz2R'
              rcases hz1R' with rfl | rfl <;> rcases hz2R' with rfl | rfl
              · exact (hz12 rfl).elim
              · exact hvrz1
              · exact hvrz2
              · exact (hz12 rfl).elim
            -- Extend the arc `[c0, a, d, b]` around `c`.
            have hw_nd : ([c0, a, d, b] : List V).Nodup := by
              refine nodup_of_coe_eq hpnd4 ?_
              simp only [coe_cons_eq, Multiset.coe_nil, add_zero]; ac_rfl
            have hw_steps : ∀ e ∈ steps [c0, a, d, b], e ∈ cycleSteps c := by
              intro e he
              simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff,
                or_false] at he
              rcases he with rfl | rfl | rfl
              · rw [Sym2.eq_swap]; exact ha_nbrs.1
              · exact ha_nbrs.2
              · exact hdb
            obtain ⟨X, hc'nd, _, hc'bag⟩ := cycle_extend_arc hclen hcnd (by simp) hw_nd hw_steps
            cases X with
            | nil =>
              have hbc_in : s(b, c0) ∈ cycleSteps c := by
                have h1 : s(b, c0) ∈ cycleSteps [c0, a, d, b] := by
                  rw [cycleSteps_eq_snoc (List.cons_ne_nil _ _)]
                  exact List.mem_append_right _ List.mem_cons_self
                have h2 : s(b, c0) ∈ (↑(cycleSteps c) : Multiset (Sym2 V)) := by
                  rw [← hc'bag]; simpa using h1
                exact Multiset.mem_coe.mp h2
              have hbc_step : s(b, c0) ∈ steps p := by rw [hp4]; simp
              exact (patch_step_not_mem_cycle hpatch List.mem_cons_self hbc_step hbc_in).elim
            | cons x1 X' =>
              -- Repaired Eq. (2) paths: `[a, d, c0, b, x1]` and `[d, b, a, c0] ++ (x1 :: X').reverse`
              have hnd5 : ([a, d, c0, b, x1] : List V).Nodup := by
                have hsub : ([c0, a, d, b, x1] : List V).Nodup :=
                  hc'nd.sublist (by
                    change [c0, a, d, b, x1].Sublist ([c0, a, d, b, x1] ++ X')
                    exact List.sublist_append_left _ _)
                refine nodup_of_coe_eq hsub ?_
                simp only [coe_cons_eq, Multiset.coe_nil, add_zero]; ac_rfl
              have hp2_nd : ([d, b, a, c0] ++ (x1 :: X').reverse).Nodup := by
                refine nodup_of_coe_eq hc'nd ?_
                simp only [List.cons_append, List.nil_append, Multiset.coe_reverse, coe_cons_eq]
                ac_rfl
              refine pathCover_pair (by simp) hnd5 (by simp) hp2_nd ?_
              rw [hbag_eq, hp4, ← hc'bag]
              simpa [List.cons_append] using k4_arc_steps_eq a b c0 d x1 X'

/-! ## Section 4: One Cycle, Size 5 With Excluded Chord (`single5`) -/

/-- Row 1 of Table (3): `s' = d :: a :: c :: e :: b :: f :: X'`. -/
private lemma single5_row1 {V : Type*} {a b c d e f : V} {X' s : List V}
    (hs'nd : (d :: a :: c :: e :: b :: f :: X').Nodup)
    (hs'bag : (↑(cycleSteps (d :: a :: c :: e :: b :: f :: X')) : Multiset (Sym2 V)) =
      ↑(cycleSteps s)) :
    PathCover (bag [a, b, c, d, e] [s]) 2 := by
  set X := f :: X'
  have hXne : X ≠ [] := List.cons_ne_nil f X'
  have hp1_nd : ([f, b, a, d, c, e] : List V).Nodup := by
    have hsub : ([d, a, c, e, b, f] : List V).Nodup :=
      hs'nd.sublist (by
        change [d, a, c, e, b, f].Sublist ([d, a, c, e, b, f] ++ X')
        exact List.sublist_append_left _ _)
    refine nodup_of_coe_eq hsub ?_
    simp only [coe_cons_eq, Multiset.coe_nil, add_zero]; ac_rfl
  have hp2_nd : (X ++ [d, e, b, c, a]).Nodup := by
    refine nodup_of_coe_eq hs'nd ?_
    simp only [X, List.cons_append, ← Multiset.coe_add,
      coe_cons_eq, Multiset.coe_nil, add_zero]
    ac_rfl
  refine pathCover_pair (by simp) hp1_nd (by simp) hp2_nd ?_
  rw [bag, cyclesBag_singleton, ← hs'bag]
  have hst2 : steps (X ++ [d, e, b, c, a]) =
      steps X ++ s(X.getLast hXne, d) :: s(d, e) :: s(e, b) :: s(b, c) :: [s(c, a)] := by
    rw [steps_append_of_ne_nil hXne (List.cons_ne_nil _ _)]
    simp [steps_cons_cons]
  have hcyc : cycleSteps (d :: a :: c :: e :: b :: X) =
      s(d, a) :: s(a, c) :: s(c, e) :: s(e, b) :: s(b, f) :: steps X ++
        [s(X.getLast hXne, d)] := by
    have hne : d :: a :: c :: e :: b :: X ≠ [] := List.cons_ne_nil _ _
    rw [cycleSteps_eq_snoc hne]
    have hlst : (d :: a :: c :: e :: b :: X).getLast hne = X.getLast hXne := by
      simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hXne]
    rw [hlst, List.head_cons]
    simp only [X, steps_cons_cons, List.cons_append]
  rw [hst2, hcyc]
  simp only [← Multiset.coe_add, steps_cons_cons, steps_singleton,
    coe_cons_eq, Multiset.coe_nil, add_zero]
  rw [Sym2.eq_swap (a := f) (b := b), Sym2.eq_swap (a := b) (b := a),
    Sym2.eq_swap (a := a) (b := d), Sym2.eq_swap (a := d) (b := c),
    Sym2.eq_swap (a := c) (b := a)]
  ac_rfl

/-- Row 2 of Table (3): `s' = d :: a :: e :: b :: (X ++ c :: Y)` with `X ≠ []`, `Y ≠ []`. -/
private lemma single5_row2 {V : Type*} {a b c d e : V} {X Y s : List V}
    (hXne : X ≠ []) (hYne : Y ≠ [])
    (hs'nd : (d :: a :: e :: b :: (X ++ c :: Y)).Nodup)
    (hs'bag : (↑(cycleSteps (d :: a :: e :: b :: (X ++ c :: Y))) : Multiset (Sym2 V)) =
      ↑(cycleSteps s)) :
    PathCover (bag [a, b, c, d, e] [s]) 2 := by
  set l := X.getLast hXne
  have hl_mem_X : l ∈ X := List.getLast_mem hXne
  have hXrne : X.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hXne
  have hp1_nd : ([l, c, d, e, b, a] : List V).Nodup := by
    obtain ⟨X1, X2, hXeq⟩ := List.append_of_mem hl_mem_X
    have hsub : ([d, a, e, b, l, c] : List V).Nodup := by
      have hsub_all : ([d, a, e, b, l, c] : List V).Sublist (d :: a :: e :: b :: (X ++ c :: Y)) := by
        rw [hXeq]
        refine List.Sublist.cons_cons d (List.Sublist.cons_cons a (List.Sublist.cons_cons e
          (List.Sublist.cons_cons b ?_)))
        rw [List.append_assoc]
        refine List.Sublist.trans ?_ (List.sublist_append_right X1 _)
        exact List.Sublist.cons_cons l (List.Sublist.trans
          (List.Sublist.cons_cons c (List.nil_sublist Y))
          (List.sublist_append_right X2 _))
      exact hs'nd.sublist hsub_all
    refine nodup_of_coe_eq hsub ?_
    simp only [coe_cons_eq, Multiset.coe_nil, add_zero]; ac_rfl
  have hp2_nd : (X.reverse ++ [b, c] ++ Y ++ [d, a, e]).Nodup := by
    refine nodup_of_coe_eq hs'nd ?_
    simp only [List.append_assoc, List.cons_append, List.nil_append, ← Multiset.coe_add,
      Multiset.coe_reverse, coe_cons_eq, Multiset.coe_nil, add_zero]
    ac_rfl
  refine pathCover_pair (by simp) hp1_nd (by simp; omega) hp2_nd ?_
  rw [bag, cyclesBag_singleton, ← hs'bag]
  have hst2 : steps (X.reverse ++ [b, c] ++ Y ++ [d, a, e]) =
      steps X.reverse ++ s(X.head hXne, b) :: s(b, c) :: s(c, Y.head hYne) ::
        (steps Y ++ [s(Y.getLast hYne, d), s(d, a), s(a, e)]) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [steps_append_of_ne_nil hXrne (List.cons_ne_nil _ _)]
    rw [List.getLast_reverse]
    simp only [List.head_cons, steps_cons_cons]
    congr 2
    rw [steps_cons_of_ne_nil c (List.append_ne_nil_of_left_ne_nil hYne _)]
    rw [List.head_append_of_ne_nil hYne]
    congr 1
    rw [steps_append_of_ne_nil hYne (List.cons_ne_nil _ _)]
    simp [steps_cons_cons]
  have hcyc : cycleSteps (d :: a :: e :: b :: (X ++ c :: Y)) =
      s(d, a) :: s(a, e) :: s(e, b) :: s(b, X.head hXne) ::
        (steps X ++ s(l, c) :: s(c, Y.head hYne) :: steps Y) ++ [s(Y.getLast hYne, d)] := by
    have hXYne : X ++ c :: Y ≠ [] := List.append_ne_nil_of_left_ne_nil hXne _
    have hne : d :: a :: e :: b :: (X ++ c :: Y) ≠ [] := List.cons_ne_nil _ _
    rw [cycleSteps_eq_snoc hne]
    have hlst : (d :: a :: e :: b :: (X ++ c :: Y)).getLast hne = Y.getLast hYne := by
      simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hXYne,
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil c Y), List.getLast_cons hYne]
    rw [hlst, List.head_cons]
    congr 1
    simp only [steps_cons_cons]
    congr 3
    rw [steps_cons_of_ne_nil b hXYne, List.head_append_of_ne_nil hXne]
    congr 1
    rw [steps_append_of_ne_nil hXne (List.cons_ne_nil c Y), List.head_cons]
    congr 2
    exact steps_cons_of_ne_nil c hYne
  rw [hst2, hcyc]
  simp only [← Multiset.coe_add, steps_reverse_multiset, steps_cons_cons, steps_singleton,
    coe_cons_eq, Multiset.coe_nil, add_zero]
  rw [Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := X.head hXne) (b := b)]
  ac_rfl

/-- Row 3 of Table (3) (needs no excluded chord; `Y` may be empty). -/
private lemma single5_row3 {V : Type*} {a b c d e : V} {s : List V}
    (hpatch : Patch [a, b, c, d, e] [s]) (hb : b ∈ s)
    (hda : s(d, a) ∈ cycleSteps s) (hae : s(a, e) ∈ cycleSteps s)
    (hec : s(e, c) ∈ cycleSteps s) :
    PathCover (bag [a, b, c, d, e] [s]) 2 := by
  have hslen : 3 ≤ s.length := (hpatch.2.2.1.1 s List.mem_cons_self).1
  have hsnd : s.Nodup := (hpatch.2.2.1.1 s List.mem_cons_self).2
  have hpnd : ([a, b, c, d, e] : List V).Nodup := hpatch.2.1
  have hw_nd : ([d, a, e, c] : List V).Nodup := by
    have hsub : ([a, c, d, e] : List V).Nodup :=
      hpnd.sublist (List.Sublist.cons_cons a (List.Sublist.cons b (List.Sublist.refl [c, d, e])))
    refine nodup_of_coe_eq hsub ?_
    simp only [coe_cons_eq, Multiset.coe_nil, add_zero]; ac_rfl
  have hw_steps : ∀ e' ∈ steps [d, a, e, c], e' ∈ cycleSteps s := by
    intro e' he'
    simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff, or_false] at he'
    rcases he' with rfl | rfl | rfl
    · exact hda
    · exact hae
    · exact hec
  obtain ⟨Z, hs'nd, hs'mem, hs'bag⟩ := cycle_extend_arc hslen hsnd (by simp) hw_nd hw_steps
  have hbZ : b ∈ Z := by
    have hb_in : b ∈ ([d, a, e, c] ++ Z) := (hs'mem b).mpr hb
    rcases List.mem_append.mp hb_in with hb4 | hbZ
    · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false] at hpnd hb4
      tauto
    · exact hbZ
  obtain ⟨X, Y, hZeq, _, _, _, _, _⟩ := split_at_mem (List.nodup_append.mp hs'nd).2.1 hbZ
  subst hZeq
  cases X with
  | nil =>
    have hcb : s(c, b) ∈ cycleSteps s := by
      have h1 : s(c, b) ∈ cycleSteps (d :: a :: e :: c :: b :: Y) := by
        apply mem_cycleSteps_of_mem_steps
        simp [steps_cons_cons]
      have h2 : s(c, b) ∈ (↑(cycleSteps s) : Multiset (Sym2 V)) := by
        rw [← hs'bag]; simpa using h1
      exact Multiset.mem_coe.mp h2
    have hbc_step : s(b, c) ∈ steps [a, b, c, d, e] := by simp
    rw [Sym2.eq_swap] at hcb
    exact (patch_step_not_mem_cycle hpatch List.mem_cons_self hbc_step hcb).elim
  | cons f X' =>
    set X := f :: X'
    set XBY := X ++ b :: Y
    have hXBYne : XBY ≠ [] := List.cons_ne_nil _ _
    have hp1_nd : ([f, c, b, a, d, e] : List V).Nodup := by
      have hsub : ([d, a, e, c, f, b] : List V).Sublist (d :: a :: e :: c :: (f :: X' ++ b :: Y)) := by
        refine List.Sublist.cons_cons d (List.Sublist.cons_cons a (List.Sublist.cons_cons e
          (List.Sublist.cons_cons c ?_)))
        simp only [List.cons_append]
        exact List.Sublist.cons_cons f (List.Sublist.trans
          (List.Sublist.cons_cons b (List.nil_sublist Y))
          (List.sublist_append_right X' _))
      refine nodup_of_coe_eq (hs'nd.sublist hsub) ?_
      simp only [coe_cons_eq, Multiset.coe_nil, add_zero]; ac_rfl
    have hp2_nd : (XBY ++ [d, c, e, a]).Nodup := by
      refine nodup_of_coe_eq hs'nd ?_
      simp only [XBY, X, List.append_assoc, List.cons_append, List.nil_append,
        ← Multiset.coe_add, coe_cons_eq, Multiset.coe_nil, add_zero]
      ac_rfl
    refine pathCover_pair (by simp) hp1_nd (by simp) hp2_nd ?_
    rw [bag, cyclesBag_singleton, ← hs'bag]
    have hst2 : steps (XBY ++ [d, c, e, a]) =
        steps XBY ++ [s(XBY.getLast hXBYne, d), s(d, c), s(c, e), s(e, a)] := by
      rw [steps_append_of_ne_nil hXBYne (List.cons_ne_nil _ _)]
      simp [steps_cons_cons]
    have hcyc : cycleSteps ([d, a, e, c] ++ XBY) =
        s(d, a) :: s(a, e) :: s(e, c) :: s(c, f) :: steps XBY ++ [s(XBY.getLast hXBYne, d)] := by
      have hne : [d, a, e, c] ++ XBY ≠ [] := List.cons_ne_nil _ _
      rw [cycleSteps_eq_snoc hne]
      have hlst : ([d, a, e, c] ++ XBY).getLast hne = XBY.getLast hXBYne :=
        List.getLast_append_of_ne_nil _ hXBYne
      rw [hlst]
      have hhd : ([d, a, e, c] ++ XBY).head hne = d := rfl
      rw [hhd]
      simp only [XBY, X, List.cons_append, List.nil_append, steps_cons_cons]
    rw [hst2, hcyc]
    simp only [← Multiset.coe_add, steps_cons_cons, steps_singleton,
      coe_cons_eq, Multiset.coe_nil, add_zero]
    rw [Sym2.eq_swap (a := f) (b := c), Sym2.eq_swap (a := c) (b := b),
      Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := a) (b := d),
      Sym2.eq_swap (a := d) (b := c), Sym2.eq_swap (a := c) (b := e),
      Sym2.eq_swap (a := e) (b := a)]
    ac_rfl

theorem single5 {V : Type*} {a b c d e : V} {s : List V}
    (hpatch : Patch [a, b, c, d, e] [s])
    (hsub : b ∈ s ∧ c ∈ s ∧ d ∈ s ∧ e ∈ s)
    (hmiss : s(b, d) ∉ cycleSteps s ∨ s(c, e) ∉ cycleSteps s) :
    PathCover (bag [a, b, c, d, e] [s]) 2 := by
  have hslen : 3 ≤ s.length := (hpatch.2.2.1.1 s List.mem_cons_self).1
  have hsnd : s.Nodup := (hpatch.2.2.1.1 s List.mem_cons_self).2
  have hpnd : ([a, b, c, d, e] : List V).Nodup := hpatch.2.1
  have hbag_eq : bag [a, b, c, d, e] [s] = ↑(steps [a, b, c, d, e]) + ↑(cycleSteps s) := by
    simp [bag, cyclesBag_singleton]
  -- Extract pairwise inequalities of a, b, c, d, e
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hpnd
    tauto
  -- First try first-contact cut from the front `[a, b, c, d, e]`
  obtain ⟨L, v, R, hp_eq, hvs, hLdisj⟩ := first_contact (p := [a, b, c, d, e]) ⟨b, by simp, hsub.1⟩
  by_cases hcut1 : ∃ y, s(v, y) ∈ cycleSteps s ∧ y ∉ ([a, b, c, d, e] : List V)
  · obtain ⟨y, hvy, hy_not⟩ := hcut1
    obtain ⟨q1, hq1l, hq1nd, hq2l, hq2nd, hqbag⟩ :=
      first_contact_step (hp_eq ▸ hpnd) hslen hsnd hLdisj (hp_eq ▸ hy_not) hvy
    rw [hbag_eq, hp_eq]
    exact pathCover_pair hq1l hq1nd hq2l hq2nd hqbag
  · push Not at hcut1
    -- Also try first-contact cut from the back `[e, d, c, b, a]` (note `e ∈ s`, so first contact is `e`)
    have hpatch_rev : Patch [e, d, c, b, a] [s] := by
      have := patch_reverse hpatch
      simpa using this
    by_cases hcut2 : ∃ y, s(e, y) ∈ cycleSteps s ∧ y ∉ ([e, d, c, b, a] : List V)
    · obtain ⟨y, hey, hy_not⟩ := hcut2
      obtain ⟨q1, hq1l, hq1nd, hq2l, hq2nd, hqbag⟩ :=
        first_contact_step (L := []) (R := [d, c, b, a]) hpatch_rev.2.1 hslen hsnd (by simp)
          hy_not hey
      rw [← bag_reverse]
      simpa [bag, cyclesBag_singleton] using pathCover_pair hq1l hq1nd hq2l hq2nd hqbag
    · push Not at hcut2
      -- Both cuts are blocked!
      have hdisj_f : ∀ e' ∈ steps (L ++ v :: R), e' ∉ cycleSteps s := fun e' he' =>
        patch_step_not_mem_cycle hpatch List.mem_cons_self (hp_eq ▸ he')
      obtain ⟨w, R', y1, y2, hR_eq, hy1R', hy2R', hy12, hvy1, hvy2⟩ :=
        blocked_first_contact_nbrs hdisj_f hslen hsnd hvs hLdisj (fun y hy => hp_eq ▸ hcut1 y hy)
      have hdisj_r : ∀ e' ∈ steps ([] ++ e :: [d, c, b, a]), e' ∉ cycleSteps s := fun e' he' =>
        patch_step_not_mem_cycle hpatch_rev List.mem_cons_self he'
      obtain ⟨wr, Rr', e1, e2, hRr_eq, he1R', he2R', he12, hee1, hee2⟩ :=
        blocked_first_contact_nbrs hdisj_r hslen hsnd hsub.2.2.2 (by simp) hcut2
      simp only [List.cons.injEq] at hRr_eq
      obtain ⟨_, hRr'_eq⟩ := hRr_eq
      subst Rr'
      -- `e1, e2 ∈ [c, b, a]` with `e1 ≠ e2`
      -- Prove `a ∈ s`: if `a ∉ s`, then `L = [a], v = b, R' = [d, e]`, forcing `bd` and `ce`!
      have ha_in : a ∈ s := by
        by_contra ha_not
        have hL1 : L = [a] ∧ v = b ∧ R' = [d, e] := by
          cases L with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hp_eq
            exact (ha_not (hp_eq.1 ▸ hvs)).elim
          | cons l1 L' =>
            cases L' with
            | nil =>
              rw [hR_eq] at hp_eq
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp_eq
              exact ⟨congrArg (fun z => [z]) hp_eq.1.symm, hp_eq.2.1.symm, hp_eq.2.2.2.symm⟩
            | cons l2 L'' =>
              have hlen_R' : 2 ≤ R'.length := two_distinct_mem_length hy1R' hy2R' hy12
              have hlen_eq := congrArg List.length hp_eq
              rw [hR_eq] at hlen_eq
              simp at hlen_eq
              omega
        obtain ⟨_, hv_b, hR'_de⟩ := hL1
        subst v
        subst R'
        have hbd : s(b, d) ∈ cycleSteps s := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy1R' hy2R'
          rcases hy1R' with rfl | rfl <;> rcases hy2R' with rfl | rfl
          · exact (hy12 rfl).elim
          · exact hvy1
          · exact hvy2
          · exact (hy12 rfl).elim
        have he1_ne_a : e1 ≠ a := fun h => ha_not (h ▸ (mem_of_mem_cycleSteps hee1).2)
        have he2_ne_a : e2 ≠ a := fun h => ha_not (h ▸ (mem_of_mem_cycleSteps hee2).2)
        have hce : s(c, e) ∈ cycleSteps s := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he1R' he2R'
          rcases he1R' with rfl | rfl | rfl
          · rw [Sym2.eq_swap]; exact hee1
          · rcases he2R' with rfl | rfl | rfl
            · rw [Sym2.eq_swap]; exact hee2
            · exact (he12 rfl).elim
            · exact (he2_ne_a rfl).elim
          · exact (he1_ne_a rfl).elim
        rcases hmiss with h | h
        · exact h hbd
        · exact h hce
      -- Since `a ∈ s`, `L = []`, `v = a`, `R' = [c, d, e]`!
      have hL0 : L = [] ∧ v = a ∧ R' = [c, d, e] := by
        cases L with
        | nil =>
          rw [hR_eq] at hp_eq
          simp only [List.nil_append, List.cons.injEq] at hp_eq
          exact ⟨rfl, hp_eq.1.symm, hp_eq.2.2.symm⟩
        | cons l1 L' =>
          have h1 : l1 = a := by
            simp only [List.cons_append, List.cons.injEq] at hp_eq
            exact hp_eq.1.symm
          exact (hLdisj l1 List.mem_cons_self (h1 ▸ ha_in)).elim
      obtain ⟨_, hv_a, hR'_cde⟩ := hL0
      subst v
      subst R'
      -- Now `y1, y2 ∈ [c, d, e]` (`y1 ≠ y2`) and `e1, e2 ∈ [c, b, a]` (`e1 ≠ e2`).
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy1R' hy2R' he1R' he2R'
      by_cases hae : s(a, e) ∈ cycleSteps s
      · -- Case `s(a, e) ∈ cycleSteps s`
        have ha_other : s(a, c) ∈ cycleSteps s ∨ s(a, d) ∈ cycleSteps s := by
          rcases hy1R' with rfl | rfl | rfl
          · exact Or.inl hvy1
          · exact Or.inr hvy1
          · rcases hy2R' with rfl | rfl | rfl
            · exact Or.inl hvy2
            · exact Or.inr hvy2
            · exact (hy12 rfl).elim
        have he_other : s(e, c) ∈ cycleSteps s ∨ s(e, b) ∈ cycleSteps s := by
          rcases he1R' with rfl | rfl | rfl
          · exact Or.inl hee1
          · exact Or.inr hee1
          · rcases he2R' with rfl | rfl | rfl
            · exact Or.inl hee2
            · exact Or.inr hee2
            · exact (he12 rfl).elim
        rcases ha_other with hac | had <;> rcases he_other with hec | heb
        · -- Subcase `(c, c)`: triangle `{a, e, c}` closes and omits `b`!
          have hclosed : ∀ u ∈ s, (u = a ∨ u = e ∨ u = c) →
              ∀ z, s(u, z) ∈ cycleSteps s → z = a ∨ z = e ∨ z = c := by
            intro u _ hu z huz
            rcases hu with rfl | rfl | rfl
            · by_cases hze : z = e
              · exact Or.inr (Or.inl hze)
              · exact Or.inr (Or.inr (cycle_third_nbr_eq hslen hsnd hae hac huz hne.2.2.2.2.2.2.2.2.1.symm hze))
            · by_cases hza : z = a
              · exact Or.inl hza
              · exact Or.inr (Or.inr (cycle_third_nbr_eq hslen hsnd
                  (by rw [Sym2.eq_swap]; exact hae) hec huz hne.2.1 hza))
            · by_cases hza : z = a
              · exact Or.inl hza
              · exact Or.inr (Or.inl (cycle_third_nbr_eq hslen hsnd
                  (by rw [Sym2.eq_swap]; exact hac) (by rw [Sym2.eq_swap]; exact hec) huz
                  hne.2.2.2.1 hza))
          have hb_tri := cycle_closed_subset hslen hsnd (fun u => u = a ∨ u = e ∨ u = c)
            ⟨a, ha_in, Or.inl rfl⟩ hclosed b hsub.1
          rcases hb_tri with h | h | h
          · exact (hne.1 h.symm).elim
          · exact (hne.2.2.2.2.2.2.1 h).elim
          · exact (hne.2.2.2.2.1 h).elim
        · -- Subcase `(c, b)`: reverse path and apply Row 3!
          rw [← bag_reverse]
          exact single5_row3 hpatch_rev hsub.2.2.1 (by rw [Sym2.eq_swap]; exact heb)
            (by rw [Sym2.eq_swap]; exact hae) hac
        · -- Subcase `(d, c)`: Row 3 directly!
          exact single5_row3 hpatch hsub.1 (by rw [Sym2.eq_swap]; exact had) hae hec
        · -- Subcase `(d, b)`: Row 2!
          have hw_nd : ([d, a, e, b] : List V).Nodup := by
            have hsub4 : ([a, b, d, e] : List V).Nodup :=
              hpnd.sublist (List.Sublist.cons_cons a (List.Sublist.cons_cons b
                (List.Sublist.cons c (List.Sublist.refl [d, e]))))
            refine nodup_of_coe_eq hsub4 ?_
            simp only [coe_cons_eq, Multiset.coe_nil, add_zero]; ac_rfl
          have hw_steps : ∀ e' ∈ steps [d, a, e, b], e' ∈ cycleSteps s := by
            intro e' he'
            simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff,
              or_false] at he'
            rcases he' with rfl | rfl | rfl
            · rw [Sym2.eq_swap]; exact had
            · exact hae
            · exact heb
          obtain ⟨Z, hs'nd, hs'mem, hs'bag⟩ := cycle_extend_arc hslen hsnd (by simp) hw_nd hw_steps
          have hcZ : c ∈ Z := by
            have hc_in : c ∈ ([d, a, e, b] ++ Z) := (hs'mem c).mpr hsub.2.1
            rcases List.mem_append.mp hc_in with hc4 | hcZ
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc4
              rcases hc4 with h | h | h | h
              · exact (hne.2.2.2.2.2.2.2.1 h).elim
              · exact (hne.2.1 h.symm).elim
              · exact (hne.2.2.2.2.2.2.2.2.1 h).elim
              · exact (hne.2.2.2.2.1 h.symm).elim
            · exact hcZ
          obtain ⟨X, Y, hZeq, _, _, _, _, _⟩ := split_at_mem (List.nodup_append.mp hs'nd).2.1 hcZ
          subst hZeq
          have hXne : X ≠ [] := by
            intro hX
            subst hX
            have hbc : s(b, c) ∈ cycleSteps s := by
              have h1 : s(b, c) ∈ cycleSteps (d :: a :: e :: b :: c :: Y) := by
                apply mem_cycleSteps_of_mem_steps; simp [steps_cons_cons]
              have h2 : s(b, c) ∈ (↑(cycleSteps s) : Multiset (Sym2 V)) := by
                rw [← hs'bag]; simpa using h1
              exact Multiset.mem_coe.mp h2
            exact patch_step_not_mem_cycle hpatch List.mem_cons_self (by simp) hbc
          have hYne : Y ≠ [] := by
            intro hY
            subst hY
            have hcd : s(c, d) ∈ cycleSteps s := by
              have hne' : d :: a :: e :: b :: (X ++ [c]) ≠ [] := List.cons_ne_nil _ _
              have h1 : s(c, d) ∈ cycleSteps (d :: a :: e :: b :: (X ++ [c])) := by
                rw [cycleSteps_eq_snoc hne']
                have hlst : (d :: a :: e :: b :: (X ++ [c])).getLast hne' = c := by
                  have hXc : X ++ [c] ≠ [] := List.append_ne_nil_of_right_ne_nil X (List.cons_ne_nil c [])
                  simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hXc,
                    List.getLast_append_singleton]
                rw [hlst, List.head_cons]
                exact List.mem_append_right _ List.mem_cons_self
              have h2 : s(c, d) ∈ (↑(cycleSteps s) : Multiset (Sym2 V)) := by
                rw [← hs'bag]; simpa using h1
              exact Multiset.mem_coe.mp h2
            exact patch_step_not_mem_cycle hpatch List.mem_cons_self (by simp) hcd
          exact single5_row2 hXne hYne (by simpa using hs'nd) (by simpa using hs'bag)
      · -- Case `s(a, e) ∉ cycleSteps s`: Row 1!
        have hac_had : s(a, c) ∈ cycleSteps s ∧ s(a, d) ∈ cycleSteps s := by
          rcases hy1R' with rfl | rfl | rfl
          · rcases hy2R' with rfl | rfl | rfl
            · exact (hy12 rfl).elim
            · exact ⟨hvy1, hvy2⟩
            · exact (hae hvy2).elim
          · rcases hy2R' with rfl | rfl | rfl
            · exact ⟨hvy2, hvy1⟩
            · exact (hy12 rfl).elim
            · exact (hae hvy2).elim
          · exact (hae hvy1).elim
        have hec_heb : s(e, c) ∈ cycleSteps s ∧ s(e, b) ∈ cycleSteps s := by
          rcases he1R' with rfl | rfl | rfl
          · rcases he2R' with rfl | rfl | rfl
            · exact (he12 rfl).elim
            · exact ⟨hee1, hee2⟩
            · exact (hae (by rw [Sym2.eq_swap]; exact hee2)).elim
          · rcases he2R' with rfl | rfl | rfl
            · exact ⟨hee2, hee1⟩
            · exact (he12 rfl).elim
            · exact (hae (by rw [Sym2.eq_swap]; exact hee2)).elim
          · exact (hae (by rw [Sym2.eq_swap]; exact hee1)).elim
        have hbd_not : s(b, d) ∉ cycleSteps s := by
          rcases hmiss with h | h
          · exact h
          · exact (h (by rw [Sym2.eq_swap]; exact hec_heb.1)).elim
        have hw_nd : ([d, a, c, e, b] : List V).Nodup := by
          refine nodup_of_coe_eq hpnd ?_
          simp only [coe_cons_eq, Multiset.coe_nil, add_zero]; ac_rfl
        have hw_steps : ∀ e' ∈ steps [d, a, c, e, b], e' ∈ cycleSteps s := by
          intro e' he'
          simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff,
            or_false] at he'
          rcases he' with rfl | rfl | rfl | rfl
          · rw [Sym2.eq_swap]; exact hac_had.2
          · exact hac_had.1
          · rw [Sym2.eq_swap]; exact hec_heb.1
          · exact hec_heb.2
        obtain ⟨X, hs'nd, _, hs'bag⟩ := cycle_extend_arc hslen hsnd (by simp) hw_nd hw_steps
        cases X with
        | nil =>
          have hbd_in : s(b, d) ∈ cycleSteps s := by
            have h1 : s(b, d) ∈ cycleSteps [d, a, c, e, b] := by
              rw [cycleSteps_eq_snoc (List.cons_ne_nil _ _)]
              exact List.mem_append_right _ List.mem_cons_self
            have h2 : s(b, d) ∈ (↑(cycleSteps s) : Multiset (Sym2 V)) := by
              rw [← hs'bag]; simpa using h1
            exact Multiset.mem_coe.mp h2
          exact (hbd_not hbd_in).elim
        | cons f X' =>
          exact single5_row1 (by simpa using hs'nd) (by simpa using hs'bag)

/-! ## Section 5: Several Cycles Along a Short Path (`short`) -/

/-- Good outside-neighbour pair for `p = [a, b, z, d]` and `[S, T]`:
    distinct `u ∈ N_S(a) \ p` and `v ∈ N_T(d) \ p`. -/
private lemma short_four_two_good {V : Type*} {a b z d u v : V} {S T : List V}
    (hpatch : Patch [a, b, z, d] [S, T])
    (hu_not : u ∉ ([a, b, z, d] : List V)) (hv_not : v ∉ ([a, b, z, d] : List V))
    (huv : u ≠ v)
    (hau : s(a, u) ∈ cycleSteps S) (hdv : s(d, v) ∈ cycleSteps T) :
    PathCover (bag [a, b, z, d] [S, T]) 3 := by
  have hSvalid := hpatch.2.2.1.1 S (by simp)
  have hTvalid := hpatch.2.2.1.1 T (by simp)
  obtain ⟨oS, hoSlen, hoSnd, _, _, hoSbag⟩ := open_cycle_at_edge hSvalid.1 hSvalid.2 hau
  obtain ⟨oT, hoTlen, hoTnd, _, _, hoTbag⟩ := open_cycle_at_edge hTvalid.1 hTvalid.2 hdv
  have hp1_nd : ([u, a, b, z, d, v] : List V).Nodup := by
    have h1 : ([a, b, z, d] ++ [v]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hpatch.2.1, List.nodup_singleton v, fun w hw w' hw' heq => by
        rw [List.mem_singleton.mp hw'] at heq
        exact hv_not (heq ▸ hw)⟩
    rw [List.nodup_cons]
    refine ⟨fun hu => ?_, h1⟩
    have hu' : u ∈ [a, b, z, d] ++ [v] := hu
    rcases List.mem_append.mp hu' with h4 | hv'
    · exact hu_not h4
    · exact huv (List.mem_singleton.mp hv')
  refine pathCover_triple (by simp) hp1_nd (by omega) hoSnd (by omega) hoTnd ?_
  rw [bag, cyclesBag_cons, cyclesBag_singleton, hoSbag, hoTbag]
  simp only [steps_cons_cons, steps_singleton, coe_cons_eq, Multiset.coe_nil, add_zero]
  rw [← Multiset.singleton_add, ← Multiset.singleton_add]
  rw [Sym2.eq_swap (a := u) (b := a)]
  ac_rfl

/-- Length-4, 2-cycle case when `s(a, d) ∈ cycleSteps S` and neither `(S, T)` nor `(T, S)`
    has a good outside-neighbour pair. -/
private lemma short_four_two_ordered {V : Type*} {a b z d : V} {S T : List V}
    (hpatch : Patch [a, b, z, d] [S, T])
    (haT : a ∈ T) (hdT : d ∈ T)
    (hadS : s(a, d) ∈ cycleSteps S)
    (hnoST : ∀ u v, u ∉ ([a, b, z, d] : List V) → v ∉ ([a, b, z, d] : List V) →
      s(a, u) ∈ cycleSteps S → s(d, v) ∈ cycleSteps T → u = v)
    (hnoTS : ∀ u v, u ∉ ([a, b, z, d] : List V) → v ∉ ([a, b, z, d] : List V) →
      s(a, u) ∈ cycleSteps T → s(d, v) ∈ cycleSteps S → u = v) :
    PathCover (bag [a, b, z, d] [S, T]) 3 := by
  have hpnd : ([a, b, z, d] : List V).Nodup := hpatch.2.1
  have hne : a ≠ b ∧ a ≠ z ∧ a ≠ d ∧ b ≠ z ∧ b ≠ d ∧ z ≠ d := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hpnd
    tauto
  have hSvalid := hpatch.2.2.1.1 S (by simp)
  have hTvalid := hpatch.2.2.1.1 T (by simp)
  have haS : a ∈ S := (mem_of_mem_cycleSteps hadS).1
  have hdS : d ∈ S := (mem_of_mem_cycleSteps hadS).2
  have hadT : s(a, d) ∉ cycleSteps T := patch_two_disjoint hpatch hadS
  have habS : s(a, b) ∉ cycleSteps S := patch_step_not_mem_cycle hpatch (by simp) (by simp)
  have habT : s(a, b) ∉ cycleSteps T := patch_step_not_mem_cycle hpatch (by simp) (by simp)
  have hzdS : s(z, d) ∉ cycleSteps S := patch_step_not_mem_cycle hpatch (by simp) (by simp)
  have hzdT : s(z, d) ∉ cycleSteps T := patch_step_not_mem_cycle hpatch (by simp) (by simp)
  -- Other neighbour of `a` in `S` (besides `d`), and other neighbour of `d` in `S` (besides `a`).
  obtain ⟨aS1, aS2, _, _, haS12, haS1a, haS2a, haSnbr⟩ := cycle_two_nbrs hSvalid.1 hSvalid.2 haS
  obtain ⟨aS, haS_in, haS_ne_d, haS_ne_a⟩ :
      ∃ aS, s(a, aS) ∈ cycleSteps S ∧ aS ≠ d ∧ aS ≠ a := by
    rcases (haSnbr d).mp hadS with rfl | rfl
    · exact ⟨aS2, (haSnbr aS2).mpr (Or.inr rfl), haS12.symm, haS2a⟩
    · exact ⟨aS1, (haSnbr aS1).mpr (Or.inl rfl), haS12, haS1a⟩
  obtain ⟨dS1, dS2, _, _, hdS12, hdS1d, hdS2d, hdSnbr⟩ := cycle_two_nbrs hSvalid.1 hSvalid.2 hdS
  obtain ⟨dS, hdS_in, hdS_ne_a, hdS_ne_d⟩ :
      ∃ dS, s(d, dS) ∈ cycleSteps S ∧ dS ≠ a ∧ dS ≠ d := by
    have hdaS : s(d, a) ∈ cycleSteps S := by rw [Sym2.eq_swap]; exact hadS
    rcases (hdSnbr a).mp hdaS with rfl | rfl
    · exact ⟨dS2, (hdSnbr dS2).mpr (Or.inr rfl), hdS12.symm, hdS2d⟩
    · exact ⟨dS1, (hdSnbr dS1).mpr (Or.inl rfl), hdS12, hdS1d⟩
  -- Two distinct neighbours of `a` in `T`, and two distinct neighbours of `d` in `T`.
  obtain ⟨aT1, aT2, _, _, haT12, haT1a, haT2a, haTnbr⟩ := cycle_two_nbrs hTvalid.1 hTvalid.2 haT
  obtain ⟨dT1, dT2, _, _, hdT12, hdT1d, hdT2d, hdTnbr⟩ := cycle_two_nbrs hTvalid.1 hTvalid.2 hdT
  have haT_out : ∀ w, s(a, w) ∈ cycleSteps T → w ≠ z → w ∉ ([a, b, z, d] : List V) := by
    intro w hw hwz hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h | h | h
    · subst w
      rcases (haTnbr a).mp hw with h' | h'
      · exact haT1a h'.symm
      · exact haT2a h'.symm
    · subst w; exact habT hw
    · exact hwz h
    · subst w; exact hadT hw
  have hdT_out : ∀ w, s(d, w) ∈ cycleSteps T → w ≠ b → w ∉ ([a, b, z, d] : List V) := by
    intro w hw hwb hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h | h | h
    · subst w; exact hadT (by rw [Sym2.eq_swap]; exact hw)
    · exact hwb h
    · subst w; exact hzdT (by rw [Sym2.eq_swap]; exact hw)
    · subst w
      rcases (hdTnbr d).mp hw with h' | h'
      · exact hdT1d h'.symm
      · exact hdT2d h'.symm
  have haS_out : aS ≠ z → aS ∉ ([a, b, z, d] : List V) := by
    intro hne_z hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h | h | h
    · exact haS_ne_a h
    · exact habS (h ▸ haS_in)
    · exact hne_z h
    · exact haS_ne_d h
  have hdS_out : dS ≠ b → dS ∉ ([a, b, z, d] : List V) := by
    intro hne_b hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h | h | h
    · exact hdS_ne_a h
    · exact hne_b h
    · exact hzdS (by rw [Sym2.eq_swap]; exact h ▸ hdS_in)
    · exact hdS_ne_d h
  by_cases haSz : aS = z
  · -- `s(a, z) ∈ cycleSteps S`, so both `aT1, aT2` are outside `p`!
    subst aS
    have haT1_in : s(a, aT1) ∈ cycleSteps T := (haTnbr aT1).mpr (Or.inl rfl)
    have haT2_in : s(a, aT2) ∈ cycleSteps T := (haTnbr aT2).mpr (Or.inr rfl)
    have hazT : s(a, z) ∉ cycleSteps T := patch_two_disjoint hpatch haS_in
    have haT1_out : aT1 ∉ ([a, b, z, d] : List V) :=
      haT_out aT1 haT1_in (fun h => hazT (h ▸ haT1_in))
    have haT2_out : aT2 ∉ ([a, b, z, d] : List V) :=
      haT_out aT2 haT2_in (fun h => hazT (h ▸ haT2_in))
    by_cases hdSb : dS = b
    · -- **Both blocked**: `s(z, a), s(a, d), s(d, b) ∈ cycleSteps S`.
      subst dS
      have hw_nd : ([z, a, d, b] : List V).Nodup := by
        refine nodup_of_coe_eq hpnd ?_
        simp only [coe_cons_eq, Multiset.coe_nil, add_zero]; ac_rfl
      have hw_steps : ∀ e' ∈ steps [z, a, d, b], e' ∈ cycleSteps S := by
        intro e' he'
        simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff,
          or_false] at he'
        rcases he' with rfl | rfl | rfl
        · rw [Sym2.eq_swap]; exact haS_in
        · exact hadS
        · exact hdS_in
      obtain ⟨X, hS'nd, _, hS'bag⟩ :=
        cycle_extend_arc hSvalid.1 hSvalid.2 (by simp) hw_nd hw_steps
      cases X with
      | nil =>
        have hbz : s(b, z) ∈ cycleSteps S := by
          have h1 : s(b, z) ∈ cycleSteps [z, a, d, b] := by
            rw [cycleSteps_eq_snoc (List.cons_ne_nil _ _)]
            exact List.mem_append_right _ List.mem_cons_self
          have h2 : s(b, z) ∈ (↑(cycleSteps S) : Multiset (Sym2 V)) := by
            rw [← hS'bag]; simpa using h1
          exact Multiset.mem_coe.mp h2
        exact (patch_step_not_mem_cycle hpatch (by simp) (by simp) hbz).elim
      | cons x1 X' =>
        -- Pick `u ∈ {aT1, aT2}` with `u ≠ x1`.
        obtain ⟨u, hu_in, hu_out, hux1⟩ :
            ∃ u, s(a, u) ∈ cycleSteps T ∧ u ∉ ([a, b, z, d] : List V) ∧ u ≠ x1 := by
          by_cases h1 : aT1 = x1
          · exact ⟨aT2, haT2_in, haT2_out, fun h2 => haT12 (h1.trans h2.symm)⟩
          · exact ⟨aT1, haT1_in, haT1_out, h1⟩
        obtain ⟨oT, hoTlen, hoTnd, _, _, hoTbag⟩ := open_cycle_at_edge hTvalid.1 hTvalid.2 hu_in
        have hnd5 : ([a, d, z, b, x1] : List V).Nodup := by
          have hsub : ([z, a, d, b, x1] : List V).Nodup :=
            hS'nd.sublist (by
              change [z, a, d, b, x1].Sublist ([z, a, d, b, x1] ++ X')
              exact List.sublist_append_left _ _)
          refine nodup_of_coe_eq hsub ?_
          simp only [coe_cons_eq, Multiset.coe_nil, add_zero]; ac_rfl
        have hp1_nd : ([u, a, d, z, b, x1] : List V).Nodup := by
          rw [List.nodup_cons]
          refine ⟨fun hu => ?_, hnd5⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
          rcases hu with h | h | h | h | h
          · exact hu_out (h ▸ by simp)
          · exact hu_out (h ▸ by simp)
          · exact hu_out (h ▸ by simp)
          · exact hu_out (h ▸ by simp)
          · exact hux1 h
        have hp2_nd : ([d, b, a, z] ++ (x1 :: X').reverse).Nodup := by
          refine nodup_of_coe_eq hS'nd ?_
          simp only [List.cons_append, List.nil_append, Multiset.coe_reverse, coe_cons_eq]
          ac_rfl
        refine pathCover_triple (by simp) hp1_nd (by simp) hp2_nd (by omega) hoTnd ?_
        rw [bag, cyclesBag_cons, cyclesBag_singleton, ← hS'bag, hoTbag]
        have hk4 := k4_arc_steps_eq a b z d x1 X'
        have h1 : (↑(steps [u, a, d, z, b, x1]) : Multiset (Sym2 V)) =
            {s(a, u)} + ↑(steps [a, d, z, b, x1]) := by
          rw [steps_cons_cons, coe_cons_eq, Sym2.eq_swap]
        rw [h1, ← Multiset.singleton_add]
        have hS'eq : [z, a, d, b] ++ x1 :: X' = z :: a :: d :: b :: x1 :: X' := rfl
        rw [hS'eq]
        calc
          ({s(a, u)} : Multiset (Sym2 V)) + ↑(steps [a, d, z, b, x1]) +
              ↑(steps ([d, b, a, z] ++ (x1 :: X').reverse)) + ↑(steps oT)
            = ((↑(steps [a, d, z, b, x1]) : Multiset (Sym2 V)) +
                ↑(steps ([d, b, a, z] ++ (x1 :: X').reverse))) + ({s(a, u)} + ↑(steps oT)) := by
              ac_rfl
          _ = (↑(steps [a, b, z, d]) : Multiset (Sym2 V)) +
              ↑(cycleSteps (z :: a :: d :: b :: x1 :: X')) + ({s(a, u)} + ↑(steps oT)) := by
            rw [hk4]
          _ = ↑(steps [a, b, z, d]) + (↑(cycleSteps (z :: a :: d :: b :: x1 :: X')) +
              ({s(a, u)} + ↑(steps oT))) := by ac_rfl
    · -- `dS ≠ b`, so `(aT1, dS)` or `(aT2, dS)` contradicts `hnoTS`!
      have hdS_not : dS ∉ ([a, b, z, d] : List V) := hdS_out hdSb
      have h1 : aT1 = dS := hnoTS aT1 dS haT1_out hdS_not haT1_in hdS_in
      have h2 : aT2 = dS := hnoTS aT2 dS haT2_out hdS_not haT2_in hdS_in
      exact (haT12 (h1.trans h2.symm)).elim
  · -- `aS ≠ z`, so `v := aS ∉ p`.
    have haS_not : aS ∉ ([a, b, z, d] : List V) := haS_out haSz
    by_cases hdSb : dS = b
    · -- `s(d, b) ∈ cycleSteps S`, so both `dT1, dT2` are outside `p`, contradicting `hnoST`!
      subst dS
      have hdT1_in : s(d, dT1) ∈ cycleSteps T := (hdTnbr dT1).mpr (Or.inl rfl)
      have hdT2_in : s(d, dT2) ∈ cycleSteps T := (hdTnbr dT2).mpr (Or.inr rfl)
      have hdbT : s(d, b) ∉ cycleSteps T := patch_two_disjoint hpatch hdS_in
      have hdT1_out : dT1 ∉ ([a, b, z, d] : List V) :=
        hdT_out dT1 hdT1_in (fun h => hdbT (h ▸ hdT1_in))
      have hdT2_out : dT2 ∉ ([a, b, z, d] : List V) :=
        hdT_out dT2 hdT2_in (fun h => hdbT (h ▸ hdT2_in))
      have h1 : aS = dT1 := hnoST aS dT1 haS_not hdT1_out haS_in hdT1_in
      have h2 : aS = dT2 := hnoST aS dT2 haS_not hdT2_out haS_in hdT2_in
      exact (hdT12 (h1.symm.trans h2)).elim
    · -- **Crossed pair**: `v := aS ∉ p`, `u := dS ∉ p`, and `s(a, u) ∈ cycleSteps T`!
      set v := aS
      set u := dS
      have hu_not : u ∉ ([a, b, z, d] : List V) := hdS_out hdSb
      -- At least one of `aT1, aT2` is `≠ z`, hence outside `p`, and by `hnoTS` must equal `u`!
      have hauT : s(a, u) ∈ cycleSteps T := by
        by_cases h1 : aT1 = z
        · have haT2_in : s(a, aT2) ∈ cycleSteps T := (haTnbr aT2).mpr (Or.inr rfl)
          have haT2_out : aT2 ∉ ([a, b, z, d] : List V) :=
            haT_out aT2 haT2_in (fun h2 => haT12 (h1.trans h2.symm))
          have heq : aT2 = u := hnoTS aT2 u haT2_out hu_not haT2_in hdS_in
          exact heq ▸ haT2_in
        · have haT1_in : s(a, aT1) ∈ cycleSteps T := (haTnbr aT1).mpr (Or.inl rfl)
          have haT1_out : aT1 ∉ ([a, b, z, d] : List V) := haT_out aT1 haT1_in h1
          have heq : aT1 = u := hnoTS aT1 u haT1_out hu_not haT1_in hdS_in
          exact heq ▸ haT1_in
      have huv : u ≠ v := by
        intro h
        subst h
        exact patch_two_disjoint hpatch haS_in hauT
      -- Extend `[d, a, v]` around `S` to `d :: a :: V`, where `V = v :: X0` ends at `u`.
      have hw_nd : ([d, a, v] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hne.2.2.1.symm, fun h => haS_not (by rw [← h]; simp)⟩,
          fun h => haS_not (by rw [← h]; simp)⟩
      have hw_steps : ∀ e' ∈ steps [d, a, v], e' ∈ cycleSteps S := by
        intro e' he'
        simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff,
          or_false] at he'
        rcases he' with rfl | rfl
        · rw [Sym2.eq_swap]; exact hadS
        · exact haS_in
      obtain ⟨X0, hS'nd, hS'mem, hS'bag⟩ :=
        cycle_extend_arc hSvalid.1 hSvalid.2 (by simp) hw_nd hw_steps
      set V0 := v :: X0
      have hV0ne : V0 ≠ [] := List.cons_ne_nil v X0
      have hV0rne : V0.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hV0ne
      have hS'nd' : (d :: a :: V0).Nodup := hS'nd
      have hS'mem' : ∀ w, w ∈ d :: a :: V0 ↔ w ∈ S := hS'mem
      have hS'bag' : (↑(cycleSteps (d :: a :: V0)) : Multiset (Sym2 V)) = ↑(cycleSteps S) := hS'bag
      have hS'len : 3 ≤ (d :: a :: V0).length := by
        have hperm : (d :: a :: V0).Perm S :=
          (List.perm_ext_iff_of_nodup hS'nd' hSvalid.2).mpr hS'mem'
        rw [hperm.length_eq]; exact hSvalid.1
      -- Closing edge of `d :: a :: V0` is `s(V0.getLast, d) ∈ cycleSteps S`, forcing `V0.getLast = u`.
      have hV0lst : V0.getLast hV0ne = u := by
        have hne' : d :: a :: V0 ≠ [] := List.cons_ne_nil _ _
        have hda' : s(d, a) ∈ cycleSteps (d :: a :: V0) := by
          apply mem_cycleSteps_of_mem_steps; simp
        have hdu' : s(d, u) ∈ cycleSteps (d :: a :: V0) := by
          have : s(d, u) ∈ (↑(cycleSteps (d :: a :: V0)) : Multiset (Sym2 V)) := by
            rw [hS'bag']; exact Multiset.mem_coe.mpr hdS_in
          exact Multiset.mem_coe.mp this
        have hdl' : s(d, V0.getLast hV0ne) ∈ cycleSteps (d :: a :: V0) := by
          rw [cycleSteps_eq_snoc hne']
          have hlst : (d :: a :: V0).getLast hne' = V0.getLast hV0ne := by
            simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hV0ne]
          rw [hlst, List.head_cons, Sym2.eq_swap]
          exact List.mem_append_right _ List.mem_cons_self
        have hl_ne_a : V0.getLast hV0ne ≠ a := by
          obtain ⟨_, hnd1⟩ := List.nodup_cons.mp hS'nd'
          obtain ⟨ha_not, _⟩ := List.nodup_cons.mp hnd1
          intro h
          exact ha_not (h ▸ List.getLast_mem hV0ne)
        exact (cycle_third_nbr_eq hS'len hS'nd' hda' hdl' hdu' hl_ne_a.symm hdS_ne_a).symm
      obtain ⟨oT, hoTlen, hoTnd, _, _, hoTbag⟩ := open_cycle_at_edge hTvalid.1 hTvalid.2 hauT
      -- Output paths: `[u, d, z, b, a, v]`, `d :: a :: V0.reverse`, `oT`
      have hp1_nd : ([u, d, z, b, a, v] : List V).Nodup := by
        have hrev4 : ([d, z, b, a] : List V).Nodup := by
          refine nodup_of_coe_eq hpnd ?_
          simp only [coe_cons_eq, Multiset.coe_nil, add_zero]; ac_rfl
        have h1 : ([d, z, b, a] ++ [v]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hrev4, List.nodup_singleton v, fun w hw w' hw' heq => by
            rw [List.mem_singleton.mp hw'] at heq
            subst heq
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
            exact haS_not (by simp; tauto)⟩
        rw [List.nodup_cons]
        refine ⟨fun hu => ?_, h1⟩
        have hu' : u ∈ [d, z, b, a] ++ [v] := hu
        rcases List.mem_append.mp hu' with h4 | hv'
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h4
          exact hu_not (by simp; tauto)
        · exact huv (List.mem_singleton.mp hv')
      have hp2_nd : (d :: a :: V0.reverse).Nodup := by
        refine nodup_of_coe_eq hS'nd' ?_
        simp only [coe_cons_eq, Multiset.coe_reverse]
      refine pathCover_triple (by simp) hp1_nd (by simp) hp2_nd (by omega) hoTnd ?_
      rw [bag, cyclesBag_cons, cyclesBag_singleton, ← hS'bag, hoTbag]
      have hS'eq : [d, a, v] ++ X0 = d :: a :: V0 := rfl
      rw [hS'eq]
      have hst2 : steps (d :: a :: V0.reverse) =
          s(d, a) :: s(a, u) :: steps V0.reverse := by
        rw [steps_cons_cons, steps_cons_of_ne_nil a hV0rne, List.head_reverse, hV0lst]
      have hcyc : cycleSteps (d :: a :: V0) =
          s(d, a) :: s(a, v) :: steps V0 ++ [s(u, d)] := by
        have hne' : d :: a :: V0 ≠ [] := List.cons_ne_nil _ _
        rw [cycleSteps_eq_snoc hne']
        have hlst : (d :: a :: V0).getLast hne' = u := by
          simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hV0ne, hV0lst]
        rw [hlst, List.head_cons]
        simp only [V0, steps_cons_cons, List.cons_append]
      rw [hst2, hcyc]
      simp only [← Multiset.coe_add, steps_reverse_multiset, steps_cons_cons, steps_singleton,
        coe_cons_eq, Multiset.coe_nil, add_zero]
      rw [← Multiset.singleton_add]
      rw [Sym2.eq_swap (a := d) (b := z), Sym2.eq_swap (a := z) (b := b),
        Sym2.eq_swap (a := b) (b := a)]
      ac_rfl

/-- Complete length-4, 2-cycle case when both endpoints `a, d` lie in both cycles `S0, T0`. -/
private lemma short_four_two {V : Type*} {a b z d : V} {S0 T0 : List V}
    (hpatch : Patch [a, b, z, d] [S0, T0])
    (haS : a ∈ S0) (hdS : d ∈ S0) (haT : a ∈ T0) (hdT : d ∈ T0) :
    PathCover (bag [a, b, z, d] [S0, T0]) 3 := by
  by_cases hgood1 : ∃ u v, u ∉ ([a, b, z, d] : List V) ∧ v ∉ ([a, b, z, d] : List V) ∧
      u ≠ v ∧ s(a, u) ∈ cycleSteps S0 ∧ s(d, v) ∈ cycleSteps T0
  · obtain ⟨u, v, hu, hv, huv, hau, hdv⟩ := hgood1
    exact short_four_two_good hpatch hu hv huv hau hdv
  · by_cases hgood2 : ∃ u v, u ∉ ([a, b, z, d] : List V) ∧ v ∉ ([a, b, z, d] : List V) ∧
        u ≠ v ∧ s(a, u) ∈ cycleSteps T0 ∧ s(d, v) ∈ cycleSteps S0
    · obtain ⟨u, v, hu, hv, huv, hau, hdv⟩ := hgood2
      rw [bag_swap_two]
      exact short_four_two_good (patch_swap_two hpatch) hu hv huv hau hdv
    · push Not at hgood1 hgood2
      by_cases hadS : s(a, d) ∈ cycleSteps S0
      · exact short_four_two_ordered hpatch haT hdT hadS
          (fun u v hu hv hau hdv => by by_contra huv; exact hgood1 u v hu hv huv hau hdv)
          (fun u v hu hv hau hdv => by by_contra huv; exact hgood2 u v hu hv huv hau hdv)
      · by_cases hadT : s(a, d) ∈ cycleSteps T0
        · rw [bag_swap_two]
          exact short_four_two_ordered (patch_swap_two hpatch) haS hdS hadT
            (fun u v hu hv hau hdv => by by_contra huv; exact hgood2 u v hu hv huv hau hdv)
            (fun u v hu hv hau hdv => by by_contra huv; exact hgood1 u v hu hv huv hau hdv)
        · -- Neither `S0` nor `T0` contains `s(a, d)`: contradiction with `hgood1` and `hgood2`!
          have hSvalid := hpatch.2.2.1.1 S0 (by simp)
          have hTvalid := hpatch.2.2.1.1 T0 (by simp)
          have habS : s(a, b) ∉ cycleSteps S0 := patch_step_not_mem_cycle hpatch (by simp) (by simp)
          have habT : s(a, b) ∉ cycleSteps T0 := patch_step_not_mem_cycle hpatch (by simp) (by simp)
          have hzdS : s(z, d) ∉ cycleSteps S0 := patch_step_not_mem_cycle hpatch (by simp) (by simp)
          have hzdT : s(z, d) ∉ cycleSteps T0 := patch_step_not_mem_cycle hpatch (by simp) (by simp)
          -- Helper: if a cycle misses `s(a, d)` and `s(a, z)`, both `a`-neighbours are outside `p`;
          -- the other cycle misses `s(a, d)`, so it has at least one outside `d`-neighbour.
          obtain ⟨aS1, aS2, _, _, haS12, haS1a, haS2a, haSnbr⟩ :=
            cycle_two_nbrs hSvalid.1 hSvalid.2 haS
          obtain ⟨aT1, aT2, _, _, haT12, haT1a, haT2a, haTnbr⟩ :=
            cycle_two_nbrs hTvalid.1 hTvalid.2 haT
          obtain ⟨dS1, dS2, _, _, hdS12, hdS1d, hdS2d, hdSnbr⟩ :=
            cycle_two_nbrs hSvalid.1 hSvalid.2 hdS
          obtain ⟨dT1, dT2, _, _, hdT12, hdT1d, hdT2d, hdTnbr⟩ :=
            cycle_two_nbrs hTvalid.1 hTvalid.2 hdT
          by_cases hazS : s(a, z) ∈ cycleSteps S0
          · -- `s(a, z) ∉ cycleSteps T0`, so both `aT1, aT2` are outside `p`, and `S0` has an outside `d`-neighbour.
            have hazT : s(a, z) ∉ cycleSteps T0 := patch_two_disjoint hpatch hazS
            have haT1_in : s(a, aT1) ∈ cycleSteps T0 := (haTnbr aT1).mpr (Or.inl rfl)
            have haT2_in : s(a, aT2) ∈ cycleSteps T0 := (haTnbr aT2).mpr (Or.inr rfl)
            have haT_out : ∀ w, s(a, w) ∈ cycleSteps T0 → w ∉ ([a, b, z, d] : List V) := by
              intro w hw hmem
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
              rcases hmem with h | h | h | h
              · subst w
                rcases (haTnbr a).mp hw with h' | h'
                · exact haT1a h'.symm
                · exact haT2a h'.symm
              · subst w; exact habT hw
              · subst w; exact hazT hw
              · subst w; exact hadT hw
            obtain ⟨v, hv_in, hv_out⟩ :
                ∃ v, s(d, v) ∈ cycleSteps S0 ∧ v ∉ ([a, b, z, d] : List V) := by
              have h_out : ∀ w, s(d, w) ∈ cycleSteps S0 → w ≠ b → w ∉ ([a, b, z, d] : List V) := by
                intro w hw hwb hmem
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
                rcases hmem with h | h | h | h
                · subst w; exact hadS (by rw [Sym2.eq_swap]; exact hw)
                · exact hwb h
                · subst w; exact hzdS (by rw [Sym2.eq_swap]; exact hw)
                · subst w
                  rcases (hdSnbr d).mp hw with h' | h'
                  · exact hdS1d h'.symm
                  · exact hdS2d h'.symm
              by_cases h1 : dS1 = b
              · have hdS2_in := (hdSnbr dS2).mpr (Or.inr rfl)
                exact ⟨dS2, hdS2_in, h_out dS2 hdS2_in (fun h2 => hdS12 (h1.trans h2.symm))⟩
              · have hdS1_in := (hdSnbr dS1).mpr (Or.inl rfl)
                exact ⟨dS1, hdS1_in, h_out dS1 hdS1_in h1⟩
            by_cases h1 : aT1 = v
            · exact (hgood2 aT2 v (haT_out aT2 haT2_in) hv_out
                (fun h2 => haT12 (h1.trans h2.symm)) haT2_in hv_in).elim
            · exact (hgood2 aT1 v (haT_out aT1 haT1_in) hv_out h1 haT1_in hv_in).elim
          · -- `s(a, z) ∉ cycleSteps S0`, so both `aS1, aS2` are outside `p`, and `T0` has an outside `d`-neighbour.
            have haS1_in : s(a, aS1) ∈ cycleSteps S0 := (haSnbr aS1).mpr (Or.inl rfl)
            have haS2_in : s(a, aS2) ∈ cycleSteps S0 := (haSnbr aS2).mpr (Or.inr rfl)
            have haS_out : ∀ w, s(a, w) ∈ cycleSteps S0 → w ∉ ([a, b, z, d] : List V) := by
              intro w hw hmem
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
              rcases hmem with h | h | h | h
              · subst w
                rcases (haSnbr a).mp hw with h' | h'
                · exact haS1a h'.symm
                · exact haS2a h'.symm
              · subst w; exact habS hw
              · subst w; exact hazS hw
              · subst w; exact hadS hw
            obtain ⟨v, hv_in, hv_out⟩ :
                ∃ v, s(d, v) ∈ cycleSteps T0 ∧ v ∉ ([a, b, z, d] : List V) := by
              have h_out : ∀ w, s(d, w) ∈ cycleSteps T0 → w ≠ b → w ∉ ([a, b, z, d] : List V) := by
                intro w hw hwb hmem
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
                rcases hmem with h | h | h | h
                · subst w; exact hadT (by rw [Sym2.eq_swap]; exact hw)
                · exact hwb h
                · subst w; exact hzdT (by rw [Sym2.eq_swap]; exact hw)
                · subst w
                  rcases (hdTnbr d).mp hw with h' | h'
                  · exact hdT1d h'.symm
                  · exact hdT2d h'.symm
              by_cases h1 : dT1 = b
              · have hdT2_in := (hdTnbr dT2).mpr (Or.inr rfl)
                exact ⟨dT2, hdT2_in, h_out dT2 hdT2_in (fun h2 => hdT12 (h1.trans h2.symm))⟩
              · have hdT1_in := (hdTnbr dT1).mpr (Or.inl rfl)
                exact ⟨dT1, hdT1_in, h_out dT1 hdT1_in h1⟩
            by_cases h1 : aS1 = v
            · exact (hgood1 aS2 v (haS_out aS2 haS2_in) hv_out
                (fun h2 => haS12 (h1.trans h2.symm)) haS2_in hv_in).elim
            · exact (hgood1 aS1 v (haS_out aS1 haS1_in) hv_out h1 haS1_in hv_in).elim

/-- Recursive peeling step when a cycle `S` in `C = C1 ++ S :: C2` misses the head of `p`. -/
private lemma short_missing_head_step {V : Type*} {p : List V} {C1 C2 : List (List V)}
    {S : List V} {x : V}
    (hpatch : Patch p (C1 ++ S :: C2))
    (hxp : x ∈ p) (hcom : Common x (C1 ++ S :: C2))
    (hplen : p.length ≤ 4) (hhead_miss : p.head hpatch.1 ∉ S) :
    ∃ (q1 q2 : List V),
      2 ≤ q1.length ∧ q1.Nodup ∧
      Patch q2 (C1 ++ C2) ∧ x ∈ q2 ∧ Common x (C1 ++ C2) ∧
      q2.length ≤ p.length ∧
      bag p (C1 ++ S :: C2) = ↑(steps q1) + bag q2 (C1 ++ C2) := by
  have hSvalid := hpatch.2.2.1.1 S (by simp)
  have hxS : x ∈ S := hcom S (by simp)
  obtain ⟨L, v, R, hp_eq, hvS, hLdisj⟩ := first_contact ⟨x, hxp, hxS⟩
  have hLne : L ≠ [] := by
    intro hL
    have : p.head hpatch.1 = v := by
      conv_lhs => simp only [hp_eq, hL, List.nil_append]
      rfl
    exact hhead_miss (this ▸ hvS)
  have hLlen : 1 ≤ L.length := List.length_pos_iff.mpr hLne
  -- Find an outside neighbour `y` of `v` in `S` (since `R.length ≤ 2`).
  have hex : ∃ y, s(v, y) ∈ cycleSteps S ∧ y ∉ p := by
    by_contra hall
    push Not at hall
    have hdisj : ∀ e ∈ steps (L ++ v :: R), e ∉ cycleSteps S := fun e he =>
      patch_step_not_mem_cycle hpatch (by simp) (hp_eq ▸ he)
    obtain ⟨w, R', y1, y2, hR_eq, hy1R', hy2R', hy12, _, _⟩ :=
      blocked_first_contact_nbrs hdisj hSvalid.1 hSvalid.2 hvS hLdisj
        (fun y hy => hp_eq ▸ hall y hy)
    have hR'len : 2 ≤ R'.length := two_distinct_mem_length hy1R' hy2R' hy12
    have hlen_eq : p.length = L.length + 1 + (R'.length + 1) := by
      rw [hp_eq, hR_eq]; simp; omega
    omega
  obtain ⟨y, hvy, hy_not⟩ := hex
  obtain ⟨q1, hq1l, hq1nd, _, hq2nd, hqbag⟩ :=
    first_contact_step (hp_eq ▸ hpatch.2.1) hSvalid.1 hSvalid.2 hLdisj (hp_eq ▸ hy_not) hvy
  set q2 := y :: v :: R
  have hbag_split : bag p (C1 ++ S :: C2) = ↑(steps q1) + bag q2 (C1 ++ C2) := by
    rw [bag, bag, cyclesBag_extract, hp_eq]
    calc
      ↑(steps (L ++ v :: R)) + (↑(cycleSteps S) + cyclesBag (C1 ++ C2))
        = (↑(steps (L ++ v :: R)) + ↑(cycleSteps S)) + cyclesBag (C1 ++ C2) := by ac_rfl
      _ = (↑(steps q1) + ↑(steps q2)) + cyclesBag (C1 ++ C2) := by rw [← hqbag]
      _ = ↑(steps q1) + (↑(steps q2) + cyclesBag (C1 ++ C2)) := by ac_rfl
  have hC'valid : CyclePatch (C1 ++ C2) := by
    refine ⟨fun c hc => hpatch.2.2.1.1 c ?_, ?_⟩
    · rcases List.mem_append.mp hc with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem S h2)
    · have hnd := hpatch.2.2.1.2
      rw [cyclesBag_extract] at hnd
      exact (Multiset.nodup_add.mp hnd).2.1
  have hq2_bag_nd : (bag q2 (C1 ++ C2)).Nodup := by
    have hnd := hpatch.2.2.2
    rw [hbag_split] at hnd
    exact (Multiset.nodup_add.mp hnd).2.1
  have hxq2 : x ∈ q2 := by
    rw [hp_eq] at hxp
    rcases List.mem_append.mp hxp with hxL | hxvR
    · exact (hLdisj x hxL hxS).elim
    · exact List.mem_cons_of_mem y hxvR
  have hcom' : Common x (C1 ++ C2) := fun c hc => by
    apply hcom c
    rcases List.mem_append.mp hc with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_cons_of_mem S h2)
  have hq2_len : q2.length ≤ p.length := by
    have hp_len_eq : p.length = L.length + 1 + R.length := by rw [hp_eq]; simp; omega
    simp only [q2, List.length_cons]
    omega
  exact ⟨q1, q2, hq1l, hq1nd, ⟨List.cons_ne_nil _ _, hq2nd, hC'valid, hq2_bag_nd⟩,
    hxq2, hcom', hq2_len, hbag_split⟩

theorem short {V : Type*} {p : List V} {C : List (List V)} {x : V}
    (hpatch : Patch p C) (hxp : x ∈ p) (hcom : Common x C)
    (hC1 : 1 ≤ C.length) (hplen : p.length ≤ 4) (hsum : p.length + C.length ≤ 6) :
    PathCover (bag p C) (C.length + 1) := by
  generalize hk : C.length = k
  induction k generalizing p C with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- `C.length = 1`: single cycle, apply `single4`!
      cases C with
      | nil => simp at hk
      | cons c rest =>
        cases rest with
        | cons _ _ => simp at hk
        | nil =>
          exact single4 hpatch ⟨x, hxp, hcom c List.mem_cons_self⟩ hplen
    | succ m' =>
      -- `C.length = m' + 2 ≥ 2`
      set m := m' + 1
      -- Case 1: some cycle misses the head of `p`
      by_cases hmissH : ∃ S ∈ C, p.head hpatch.1 ∉ S
      · obtain ⟨S, hSC, hnot⟩ := hmissH
        obtain ⟨C1, C2, rfl⟩ := List.append_of_mem hSC
        obtain ⟨q1, q2, hq1l, hq1nd, hq2p, hxq2, hcom', hq2len, hbag_split⟩ :=
          short_missing_head_step hpatch hxp hcom hplen hnot
        have hC'len : (C1 ++ C2).length = m := by
          simp only [List.length_append, List.length_cons] at hk ⊢; omega
        have hcov' : PathCover (bag q2 (C1 ++ C2)) (m + 1) := by
          have := ih hq2p hxq2 hcom' (by omega) (le_trans hq2len hplen) (by omega) hC'len
          simpa [hC'len] using this
        rw [hbag_split]
        exact pathCover_cons hq1l hq1nd hcov'
      · -- Case 2: some cycle misses the last vertex of `p`
        by_cases hmissL : ∃ S ∈ C, p.getLast hpatch.1 ∉ S
        · obtain ⟨S, hSC, hnot⟩ := hmissL
          obtain ⟨C1, C2, rfl⟩ := List.append_of_mem hSC
          have hpatch_r : Patch p.reverse (C1 ++ S :: C2) := patch_reverse hpatch
          have hxr : x ∈ p.reverse := List.mem_reverse.mpr hxp
          have hrl : p.reverse.length = p.length := List.length_reverse
          have hrlen : p.reverse.length ≤ 4 := by omega
          have hhead_r : p.reverse.head hpatch_r.1 ∉ S := by
            rwa [List.head_reverse]
          obtain ⟨q1, q2, hq1l, hq1nd, hq2p, hxq2, hcom', hq2len, hbag_split⟩ :=
            short_missing_head_step hpatch_r hxr hcom hrlen hhead_r
          have hC'len : (C1 ++ C2).length = m := by
            simp only [List.length_append, List.length_cons] at hk ⊢; omega
          have hcov' : PathCover (bag q2 (C1 ++ C2)) (m + 1) := by
            have := ih hq2p hxq2 hcom' (by omega) (le_trans hq2len hrlen) (by omega) hC'len
            simpa [hC'len] using this
          rw [← bag_reverse, hbag_split]
          exact pathCover_cons hq1l hq1nd hcov'
        · push Not at hmissH hmissL
          -- Both endpoints of `p` belong to ALL cycles in `C`.
          by_cases hlt4 : p.length < 4
          · -- Peel the first cycle `S` at `a = p.head` using an outside neighbour `u`.
            cases C with
            | nil => simp at hk
            | cons S C' =>
              have hSvalid := hpatch.2.2.1.1 S List.mem_cons_self
              have hC'len : C'.length = m := by simp at hk; omega
              cases hp_eq : p with
              | nil => exact (hpatch.1 hp_eq).elim
              | cons a R =>
                have haS : a ∈ S := by
                  have h := hmissH S List.mem_cons_self
                  simpa [hp_eq] using h
                have hRlen : R.length ≤ 2 := by rw [hp_eq] at hlt4; simp at hlt4; omega
                have hex : ∃ u, s(a, u) ∈ cycleSteps S ∧ u ∉ a :: R := by
                  by_contra hall
                  push Not at hall
                  have hdisj : ∀ e ∈ steps ([] ++ a :: R), e ∉ cycleSteps S := fun e he =>
                    patch_step_not_mem_cycle hpatch List.mem_cons_self (by simpa [hp_eq] using he)
                  obtain ⟨w, R', y1, y2, hR_eq, hy1R', hy2R', hy12, _, _⟩ :=
                    blocked_first_contact_nbrs hdisj hSvalid.1 hSvalid.2 haS (by simp) hall
                  have hR'len : 2 ≤ R'.length := two_distinct_mem_length hy1R' hy2R' hy12
                  rw [hR_eq] at hRlen; simp at hRlen; omega
                obtain ⟨u, hau, hu_not⟩ := hex
                obtain ⟨q1, hq1l, hq1nd, _, hq2nd, hqbag⟩ :=
                  first_contact_step (L := []) (R := R) (hp_eq ▸ hpatch.2.1)
                    hSvalid.1 hSvalid.2 (by simp) hu_not hau
                simp only [List.nil_append] at hqbag
                set q2 := u :: a :: R
                have hbag_split : bag (a :: R) (S :: C') = ↑(steps q1) + bag q2 C' := by
                  rw [bag, bag, cyclesBag_cons]
                  calc
                    ↑(steps (a :: R)) + (↑(cycleSteps S) + cyclesBag C')
                      = (↑(steps (a :: R)) + ↑(cycleSteps S)) + cyclesBag C' := by ac_rfl
                    _ = (↑(steps q1) + ↑(steps q2)) + cyclesBag C' := by rw [← hqbag]
                    _ = ↑(steps q1) + (↑(steps q2) + cyclesBag C') := by ac_rfl
                have hC'cp : CyclePatch C' := by
                  refine ⟨fun c hc => hpatch.2.2.1.1 c (List.mem_cons_of_mem S hc), ?_⟩
                  have hnd := hpatch.2.2.1.2
                  rw [cyclesBag_cons] at hnd
                  exact (Multiset.nodup_add.mp hnd).2.1
                have hq2_bag_nd : (bag q2 C').Nodup := by
                  have hnd := hpatch.2.2.2
                  rw [hp_eq, hbag_split] at hnd
                  exact (Multiset.nodup_add.mp hnd).2.1
                have hq2p : Patch q2 C' := ⟨List.cons_ne_nil _ _, hq2nd, hC'cp, hq2_bag_nd⟩
                have hxq2 : x ∈ q2 := List.mem_cons_of_mem u (hp_eq ▸ hxp)
                have hcom' : Common x C' := fun c hc => hcom c (List.mem_cons_of_mem S hc)
                have hq2len : q2.length = p.length + 1 := by rw [hp_eq]; simp [q2]
                have hcov' : PathCover (bag q2 C') (m + 1) := by
                  have := ih hq2p hxq2 hcom' (by omega) (by omega) (by omega) hC'len
                  simpa [hC'len] using this
                rw [hbag_split]
                exact pathCover_cons hq1l hq1nd hcov'
          · -- `p.length = 4` and `C.length = 2`!
            have hplen4 : p.length = 4 := by omega
            have hClen2 : C.length = 2 := by omega
            have hm3 : m + 1 + 1 = 3 := by omega
            cases p with
            | nil => simp at hplen4
            | cons a p1 =>
              cases p1 with
              | nil => simp at hplen4
              | cons b p2 =>
                cases p2 with
                | nil => simp at hplen4
                | cons z p3 =>
                  cases p3 with
                  | nil => simp at hplen4
                  | cons d p4 =>
                    cases p4 with
                    | cons _ _ => simp at hplen4
                    | nil =>
                      cases C with
                      | nil => simp at hClen2
                      | cons S0 C1 =>
                        cases C1 with
                        | nil => simp at hClen2
                        | cons T0 C2 =>
                          cases C2 with
                          | cons _ _ => simp at hClen2
                          | nil =>
                            have haS : a ∈ S0 := by simpa using hmissH S0 (by simp)
                            have haT : a ∈ T0 := by simpa using hmissH T0 (by simp)
                            have hdS : d ∈ S0 := by simpa using hmissL S0 (by simp)
                            have hdT : d ∈ T0 := by simpa using hmissL T0 (by simp)
                            rw [hm3]
                            exact short_four_two hpatch haS hdS haT hdT

end

end Gallai
