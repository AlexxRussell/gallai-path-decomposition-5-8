import GallaiBridge
import Mathlib.Algebra.BigOperators.Fin

/-!
# GallaiRotations: Simultaneous Endpoint Transport (`single_route`, `star`, `one`, `triple`)

Formalizes §2 of `BOUND_33_50_COMPLETE.md` via simultaneous reversal of marked arms on a
frozen `PathDecomposition F P`, with exact multiset edge and endpoint telescoping.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Endpoint Occurrences, `ends_eq_card_occ`, and `predBefore` Injection -/

section Occurrences

variable {V : Type*}

/-- An endpoint occurrence in a path family `P`: path index `i` and side (`false` = head, `true` = last). -/
abbrev EndOcc (P : List (List V)) := Fin P.length × Bool

/-- Orient path `P[i]` so that the selected occurrence is at the head. -/
def orient (P : List (List V)) (o : EndOcc P) : List V :=
  if o.2 then (P.get o.1).reverse else P.get o.1

lemma get_ne_nil {P : List (List V)} (hP : ∀ p ∈ P, 2 ≤ p.length) (i : Fin P.length) :
    P.get i ≠ [] := by
  have hlen := hP _ (List.get_mem P i)
  intro h; rw [h] at hlen; simp at hlen

lemma orient_ne_nil {P : List (List V)} (hP : ∀ p ∈ P, 2 ≤ p.length) (o : EndOcc P) :
    orient P o ≠ [] := by
  have hne := get_ne_nil hP o.1
  unfold orient
  split_ifs
  · exact List.reverse_ne_nil_iff.mpr hne
  · exact hne

lemma orient_length {P : List (List V)} (o : EndOcc P) :
    (orient P o).length = (P.get o.1).length := by
  unfold orient; split_ifs <;> simp

lemma orient_nodup {P : List (List V)} {o : EndOcc P} (hnd : (P.get o.1).Nodup) :
    (orient P o).Nodup := by
  unfold orient; split_ifs
  · exact List.nodup_reverse.mpr hnd
  · exact hnd

lemma mem_orient_iff {P : List (List V)} (o : EndOcc P) (v : V) :
    v ∈ orient P o ↔ v ∈ P.get o.1 := by
  unfold orient; split_ifs <;> simp

lemma steps_orient_multiset {P : List (List V)} (o : EndOcc P) :
    (↑(steps (orient P o)) : Multiset (Sym2 V)) = ↑(steps (P.get o.1)) := by
  unfold orient; split_ifs
  · exact steps_reverse_multiset _
  · rfl

lemma mem_steps_orient_iff {P : List (List V)} (o : EndOcc P) (e : Sym2 V) :
    e ∈ steps (orient P o) ↔ e ∈ steps (P.get o.1) := by
  have := iff_of_eq (congrArg (e ∈ ·) (steps_orient_multiset o))
  simpa only [Multiset.mem_coe] using this

/-- The vertex sitting at endpoint occurrence `o`. -/
def occVertex {P : List (List V)} (hP : ∀ p ∈ P, 2 ≤ p.length) (o : EndOcc P) : V :=
  (orient P o).head (orient_ne_nil hP o)

lemma occVertex_false {P : List (List V)} (hP : ∀ p ∈ P, 2 ≤ p.length) (i : Fin P.length) :
    occVertex hP (i, false) = (P.get i).head (get_ne_nil hP i) := rfl

lemma occVertex_true {P : List (List V)} (hP : ∀ p ∈ P, 2 ≤ p.length) (i : Fin P.length) :
    occVertex hP (i, true) = (P.get i).getLast (get_ne_nil hP i) := by
  simp only [occVertex, orient, ite_true, List.head_reverse]

lemma pathEnds_eq_head_last {p : List V} (h : 2 ≤ p.length) (hne : p ≠ []) :
    pathEnds p = [p.head hne, p.getLast hne] := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b r =>
      rw [pathEnds_cons_cons, List.head_cons, List.getLast_cons (List.cons_ne_nil b r)]

lemma ends_eq_sum_fin {P : List (List V)} (v : V) :
    ends P v = ∑ i : Fin P.length, (pathEnds (P.get i)).count v := by
  induction P with
  | nil => simp [ends]
  | cons p t ih =>
    change ends (p :: t) v = ∑ i : Fin (t.length + 1), (pathEnds ((p :: t).get i)).count v
    rw [Fin.sum_univ_succ]
    simp only [ends, List.flatMap_cons, List.count_append, List.get_eq_getElem] at ih ⊢
    exact congrArg ((pathEnds p).count v + ·) ih

/-- Exact bijection between endpoint multiplicity `ends P v` and occurrences `o : EndOcc P` at `v`. -/
lemma ends_eq_card_occ {P : List (List V)} (hP : ∀ p ∈ P, 2 ≤ p.length) (v : V) :
    ends P v = ((Finset.univ : Finset (EndOcc P)).filter fun o => occVertex hP o = v).card := by
  rw [ends_eq_sum_fin, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlen : 2 ≤ (P.get i).length := hP _ (List.get_mem P i)
  rw [pathEnds_eq_head_last hlen (get_ne_nil hP i), Fintype.sum_bool]
  simp only [List.count_cons, List.count_nil, beq_iff_eq, occVertex_false, occVertex_true]
  split_ifs <;> simp_all

lemma ends_pos_iff_exists_occ {P : List (List V)} (hP : ∀ p ∈ P, 2 ≤ p.length) (v : V) :
    0 < ends P v ↔ ∃ o : EndOcc P, occVertex hP o = v := by
  rw [ends_eq_card_occ hP v, Finset.card_pos]
  simp [Finset.Nonempty]

/-- Canonical designated endpoint occurrence at `v` whenever `0 < ends P v`. -/
def canonOcc {P : List (List V)} (hP : ∀ p ∈ P, 2 ≤ p.length) (v : V) (h : 0 < ends P v) :
    EndOcc P :=
  Classical.choose ((ends_pos_iff_exists_occ hP v).mp h)

lemma occVertex_canonOcc {P : List (List V)} (hP : ∀ p ∈ P, 2 ≤ p.length)
    (v : V) (h : 0 < ends P v) :
    occVertex hP (canonOcc hP v h) = v :=
  Classical.choose_spec ((ends_pos_iff_exists_occ hP v).mp h)

/-- The vertex immediately preceding `x` in a vertex list `q` (or `none` if `x` is absent or at head). -/
def predBefore (x : V) : List V → Option V
  | [] => none
  | [_] => none
  | a :: b :: r => if b = x then some a else predBefore x (b :: r)

lemma predBefore_mem_steps {x y : V} {q : List V} (h : predBefore x q = some y) :
    s(y, x) ∈ steps q := by
  induction q with
  | nil => simp [predBefore] at h
  | cons a t ih =>
    cases t with
    | nil => simp [predBefore] at h
    | cons b r =>
      simp only [predBefore] at h
      by_cases hbx : b = x
      · rw [if_pos hbx] at h
        have hay : a = y := Option.some.inj h
        subst hay; subst hbx
        rw [steps_cons_cons]; exact List.mem_cons_self
      · rw [if_neg hbx] at h
        rw [steps_cons_cons]; exact List.mem_cons_of_mem _ (ih h)

lemma predBefore_of_not_mem {x : V} {q : List V} (hnot : x ∉ q) :
    predBefore x q = none := by
  induction q with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      have hbx : b ≠ x := fun h => hnot (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))
      simp only [predBefore, if_neg hbx]
      exact ih (fun h => hnot (List.mem_cons_of_mem a h))

lemma predBefore_append_cons {x : V} (L R : List V) (hnoL : x ∉ L) (hnoR : x ∉ R) :
    predBefore x (L ++ x :: R) = if h : L = [] then none else some (L.getLast h) := by
  induction L with
  | nil =>
    simp only [List.nil_append, dite_true]
    cases R with
    | nil => rfl
    | cons b r =>
      have hbx : b ≠ x := fun h => hnoR (h ▸ List.mem_cons_self)
      simp only [predBefore, if_neg hbx]
      exact predBefore_of_not_mem hnoR
  | cons a t ih =>
    simp only [List.cons_append, List.cons_ne_nil, dite_false]
    cases t with
    | nil => simp [predBefore]
    | cons b s =>
      have hbx : b ≠ x := fun h => hnoL (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))
      simp only [List.cons_append, predBefore, if_neg hbx]
      have ht := ih (fun h => hnoL (List.mem_cons_of_mem a h))
      simp only [List.cons_ne_nil, dite_false] at ht
      change predBefore x ((b :: s) ++ x :: R) = _
      rw [ht, List.getLast_cons (List.cons_ne_nil b s)]

lemma flatMap_steps_nodup_index_eq {P : List (List V)} (hnd : (P.flatMap steps).Nodup)
    {i j : Fin P.length} {e : Sym2 V} (hi : e ∈ steps (P.get i)) (hj : e ∈ steps (P.get j)) :
    i = j := by
  by_contra hne
  have haux : ∀ (L : List (List V)), (L.flatMap steps).Nodup →
      ∀ (a b : Fin L.length), a ≠ b → ∀ e, e ∈ steps (L.get a) → e ∉ steps (L.get b) := by
    intro L; induction L with
    | nil => intro _ a; exact Fin.elim0 a
    | cons p t ih =>
      intro hndl a b hab e hea heb
      rw [List.flatMap_cons, List.nodup_append] at hndl
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact hab rfl
        | succ b' =>
          exact hndl.2.2 e hea e (List.mem_flatMap.mpr ⟨t.get b', List.get_mem t b', heb⟩) rfl
      | succ a' =>
        cases b using Fin.cases with
        | zero =>
          exact hndl.2.2 e heb e (List.mem_flatMap.mpr ⟨t.get a', List.get_mem t a', hea⟩) rfl
        | succ b' =>
          exact ih hndl.2.1 a' b' (fun h => hab (congrArg Fin.succ h)) e hea heb
  exact haux P hnd i j hne e hi hj

/-- **Key Incoming-Edge Injection (`BOUND_33_50_COMPLETE.md` §2.1):**
    In any edge-disjoint family of `Nodup` paths, the vertex `y` immediately preceding `x`
    along `orient P o` uniquely determines the endpoint occurrence `o = (i, side)`. -/
lemma predBefore_orient_inj {P : List (List V)} (hnd_paths : ∀ p ∈ P, p.Nodup)
    (hnd_edges : (P.flatMap steps).Nodup) (x : V) {o1 o2 : EndOcc P} {y : V}
    (h1 : predBefore x (orient P o1) = some y)
    (h2 : predBefore x (orient P o2) = some y) :
    o1 = o2 := by
  have he1 : s(y, x) ∈ steps (P.get o1.1) := (mem_steps_orient_iff o1 _).mp (predBefore_mem_steps h1)
  have he2 : s(y, x) ∈ steps (P.get o2.1) := (mem_steps_orient_iff o2 _).mp (predBefore_mem_steps h2)
  have hidx : o1.1 = o2.1 := flatMap_steps_nodup_index_eq hnd_edges he1 he2
  rcases o1 with ⟨i1, b1⟩
  rcases o2 with ⟨i2, b2⟩
  dsimp only at hidx; subst hidx
  have hx_mem : x ∈ P.get i1 := (mem_of_mem_steps he1).2
  obtain ⟨L, R, hp_eq, hnoL, hnoR, _, _, hdisj⟩ := split_at_mem (hnd_paths _ (List.get_mem P i1)) hx_mem
  have hfalse : ∀ h : predBefore x (orient P (i1, false)) = some y, y ∈ L := by
    intro hf
    simp only [orient, Bool.false_eq_true, ite_false, hp_eq] at hf
    rw [predBefore_append_cons L R hnoL hnoR] at hf
    by_cases hL : L = []
    · rw [dif_pos hL] at hf; cases hf
    · rw [dif_neg hL] at hf
      have hy := Option.some.inj hf
      exact hy ▸ List.getLast_mem hL
  have htrue : ∀ h : predBefore x (orient P (i1, true)) = some y, y ∈ R := by
    intro ht
    simp only [orient, ite_true, hp_eq, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append] at ht
    have hnoRr : x ∉ R.reverse := by simpa using hnoR
    have hnoLr : x ∉ L.reverse := by simpa using hnoL
    rw [predBefore_append_cons R.reverse L.reverse hnoRr hnoLr] at ht
    by_cases hRr : R.reverse = []
    · rw [dif_pos hRr] at ht; cases ht
    · rw [dif_neg hRr] at ht
      have hy := Option.some.inj ht
      have hym : y ∈ R.reverse := hy ▸ List.getLast_mem hRr
      exact List.mem_reverse.mp hym
  cases b1 <;> cases b2
  · rfl
  · exact (hdisj y (hfalse h1) (htrue h2)).elim
  · exact (hdisj y (hfalse h2) (htrue h1)).elim
  · rfl

end Occurrences

/-! ## Section 2: Abstract Injective Option-Map Chains & Multiset Telescoping -/

section AbstractChains

variable {α β : Type*}

/-- `n`-fold iteration of an option-valued map `step : α → Option α` from `s`. -/
def iterStep (step : α → Option α) (s : α) : ℕ → Option α
  | 0 => some s
  | n + 1 => (iterStep step s n).bind step

/-- Trace list `[s, step s, ...]` of up to `fuel` steps, stopping when `step` returns `none`. -/
def traceAux (step : α → Option α) : ℕ → α → List α
  | 0, a => [a]
  | k + 1, a =>
    match step a with
    | none => [a]
    | some b => a :: traceAux step k b

lemma traceAux_ne_nil (step : α → Option α) (k : ℕ) (a : α) :
    traceAux step k a ≠ [] := by
  cases k with
  | zero => exact List.cons_ne_nil _ _
  | succ k' =>
    dsimp only [traceAux]
    cases step a <;> exact List.cons_ne_nil _ _

lemma traceAux_head (step : α → Option α) (k : ℕ) (a : α) :
    (traceAux step k a).head (traceAux_ne_nil step k a) = a := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases h : step a <;> simp [traceAux, h]

lemma iterStep_succ_eq_some {step : α → Option α} {s b : α} {n : ℕ}
    (h : iterStep step s (n + 1) = some b) :
    ∃ a, iterStep step s n = some a ∧ step a = some b := by
  simp only [iterStep] at h
  cases hn : iterStep step s n with
  | none => rw [hn] at h; simp at h
  | some a => rw [hn] at h; exact ⟨a, rfl, h⟩

lemma iterStep_shift (step : α → Option α) {a b : α} (h : step a = some b) (m : ℕ) :
    iterStep step a (m + 1) = iterStep step b m := by
  induction m with
  | zero => simp [iterStep, h]
  | succ m' ih =>
    change (iterStep step a (m' + 1)).bind step = (iterStep step b m').bind step
    rw [ih]

lemma mem_traceAux_iff (step : α → Option α) :
    ∀ (k : ℕ) (a x : α), x ∈ traceAux step k a ↔ ∃ m ≤ k, iterStep step a m = some x := by
  intro k
  induction k with
  | zero =>
    intro a x
    simp only [traceAux, List.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨0, rfl, rfl⟩
    · rintro ⟨m, rfl, hm⟩; exact (Option.some.inj hm).symm
  | succ k' ih =>
    intro a x
    dsimp only [traceAux]
    cases hs : step a with
    | none =>
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, Nat.zero_le _, rfl⟩
      · rintro ⟨m, _, hm⟩
        cases m with
        | zero => exact (Option.some.inj hm).symm
        | succ m' =>
          have h1 : iterStep step a 1 = none := by simp [iterStep, hs]
          have hnone : ∀ r, iterStep step a (r + 1) = none := by
            intro r; induction r with
            | zero => exact h1
            | succ r' ihr =>
              change (iterStep step a (r' + 1)).bind step = none
              rw [ihr]; rfl
          rw [hnone m'] at hm; cases hm
    | some b =>
      rw [List.mem_cons, ih b x]
      constructor
      · rintro (rfl | ⟨m, hm, hiter⟩)
        · exact ⟨0, Nat.zero_le _, rfl⟩
        · exact ⟨m + 1, Nat.succ_le_succ hm, by rw [iterStep_shift step hs, hiter]⟩
      · rintro ⟨m, hm, hiter⟩
        cases m with
        | zero => exact Or.inl (Option.some.inj hiter).symm
        | succ m' =>
          rw [iterStep_shift step hs] at hiter
          exact Or.inr ⟨m', Nat.le_of_succ_le_succ hm, hiter⟩

lemma traceAux_last_none (step : α → Option α) :
    ∀ (k : ℕ) (a : α), iterStep step a (k + 1) = none →
      step ((traceAux step k a).getLast (traceAux_ne_nil step k a)) = none := by
  intro k
  induction k with
  | zero =>
    intro a h
    simpa [iterStep, traceAux] using h
  | succ k' ih =>
    intro a h
    cases hs : step a with
    | none => simp [traceAux, hs]
    | some b =>
      have hlast : (traceAux step (k' + 1) a).getLast (traceAux_ne_nil step (k' + 1) a) =
          (traceAux step k' b).getLast (traceAux_ne_nil step k' b) := by
        simp [traceAux, hs, List.getLast_cons (traceAux_ne_nil step k' b)]
      rw [hlast]
      rw [iterStep_shift step hs] at h
      exact ih b h

lemma traceAux_chain (step : α → Option α) :
    ∀ (k : ℕ) (a : α), (traceAux step k a).IsChain (fun u v => step u = some v) := by
  intro k
  induction k with
  | zero => intro a; exact List.isChain_singleton a
  | succ k' ih =>
    intro a
    cases hs : step a with
    | none => simp [traceAux, hs]
    | some b =>
      have hne := traceAux_ne_nil step k' b
      have hhd := traceAux_head step k' b
      have htr : traceAux step (k' + 1) a = a :: traceAux step k' b := by simp [traceAux, hs]
      rw [htr]
      cases ht : traceAux step k' b with
      | nil => exact (hne ht).elim
      | cons c r =>
        have hbc : b = c := by simpa [ht] using hhd.symm
        subst hbc
        exact (List.isChain_cons_cons (R := fun u v => step u = some v)).mpr ⟨hs, ht ▸ ih b⟩

/-- Injectivity of `iterStep` on any start not in the image of an injective option map `step`. -/
lemma iterStep_inj {step : α → Option α}
    (hinj : ∀ a b c, step a = some c → step b = some c → a = b)
    {s : α} (hstart : ∀ a, step a ≠ some s) :
    ∀ {i j : ℕ} {x : α}, iterStep step s i = some x → iterStep step s j = some x → i = j := by
  intro i
  induction i with
  | zero =>
    intro j x hi hj
    have hxs : s = x := Option.some.inj hi
    subst hxs
    cases j with
    | zero => rfl
    | succ j' =>
      obtain ⟨a, _, ha⟩ := iterStep_succ_eq_some hj
      exact (hstart a ha).elim
  | succ i' ih =>
    intro j x hi hj
    cases j with
    | zero =>
      have hxs : s = x := Option.some.inj hj
      subst hxs
      obtain ⟨a, _, ha⟩ := iterStep_succ_eq_some hi
      exact (hstart a ha).elim
    | succ j' =>
      obtain ⟨a, ha, hsa⟩ := iterStep_succ_eq_some hi
      obtain ⟨b, hb, hsb⟩ := iterStep_succ_eq_some hj
      have hab : a = b := hinj a b x hsa hsb
      subst hab
      exact congrArg Nat.succ (ih ha hb)

/-- Disjointness of `iterStep` from two distinct starts neither in the image of `step`. -/
lemma iterStep_disj {step : α → Option α}
    (hinj : ∀ a b c, step a = some c → step b = some c → a = b)
    {s1 s2 : α} (hne : s1 ≠ s2)
    (hs1 : ∀ a, step a ≠ some s1) (hs2 : ∀ a, step a ≠ some s2) :
    ∀ {i j : ℕ} {x : α}, iterStep step s1 i = some x → iterStep step s2 j ≠ some x := by
  intro i
  induction i with
  | zero =>
    intro j x hi hj
    have hxs : s1 = x := Option.some.inj hi
    subst hxs
    cases j with
    | zero => exact hne (Option.some.inj hj).symm
    | succ j' =>
      obtain ⟨a, _, ha⟩ := iterStep_succ_eq_some hj
      exact hs1 a ha
  | succ i' ih =>
    intro j x hi hj
    cases j with
    | zero =>
      have hxs : s2 = x := Option.some.inj hj
      subst hxs
      obtain ⟨a, _, ha⟩ := iterStep_succ_eq_some hi
      exact hs2 a ha
    | succ j' =>
      obtain ⟨a, ha, hsa⟩ := iterStep_succ_eq_some hi
      obtain ⟨b, hb, hsb⟩ := iterStep_succ_eq_some hj
      have hab : a = b := hinj a b x hsa hsb
      subst hab
      exact ih ha hb

/-- Every valid start terminates strictly within `Fintype.card α` steps! -/
lemma iterStep_terminates [Fintype α] {step : α → Option α}
    (hinj : ∀ a b c, step a = some c → step b = some c → a = b)
    {s : α} (hstart : ∀ a, step a ≠ some s) :
    iterStep step s (Fintype.card α) = none := by
  by_contra hne
  have hsome : ∀ m ≤ Fintype.card α, (iterStep step s m).isSome := by
    intro m hm
    have hback : ∀ d, (iterStep step s (m + d)).isSome → (iterStep step s m).isSome := by
      intro d; induction d with
      | zero => intro h; exact h
      | succ d' ihd =>
        intro h
        apply ihd
        cases hcur : iterStep step s (m + d') with
        | none =>
          have hnext : iterStep step s (m + d' + 1) = none := by simp [iterStep, hcur]
          rw [show m + (d' + 1) = m + d' + 1 from by omega, hnext] at h
          simp at h
        | some _ => simp
    have hpos : (iterStep step s (Fintype.card α)).isSome := Option.isSome_iff_ne_none.mpr hne
    exact hback (Fintype.card α - m) (by rwa [Nat.add_sub_cancel' hm])
  let f : Fin (Fintype.card α + 1) → α := fun i =>
    (iterStep step s i.val).get (hsome i.val (Nat.le_of_lt_succ i.isLt))
  have hfinj : Function.Injective f := by
    intro i j hEq
    have hi : iterStep step s i.val = some (f i) := (Option.some_get _).symm
    have hj : iterStep step s j.val = some (f j) := (Option.some_get _).symm
    rw [hEq] at hi
    exact Fin.ext (iterStep_inj hinj hstart hi hj)
  have hle := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin] at hle
  omega

lemma traceAux_nodup {step : α → Option α}
    (hinj : ∀ a b c, step a = some c → step b = some c → a = b)
    {s : α} (hstart : ∀ a, step a ≠ some s) (k : ℕ) :
    (traceAux step k s).Nodup := by
  -- Prove a shifted version for every `m` along `iterStep step s m`!
  have hgen : ∀ (r m : ℕ) (a : α), iterStep step s m = some a → (traceAux step r a).Nodup := by
    intro r
    induction r with
    | zero => intro _ a _; exact List.nodup_singleton a
    | succ r' ihr =>
      intro m a hma
      dsimp only [traceAux]
      cases hs : step a with
      | none => exact List.nodup_singleton a
      | some b =>
        have hmb : iterStep step s (m + 1) = some b := by simp [iterStep, hma, hs]
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, ihr (m + 1) b hmb⟩
        obtain ⟨j, _, hj⟩ := (mem_traceAux_iff step r' b a).mp hmem
        have htot : iterStep step s (m + 1 + j) = some a := by
          have hshift : ∀ t m0 x, iterStep step s m0 = some x →
              iterStep step s (m0 + t) = iterStep step x t := by
            intro t; induction t with
            | zero => intro m0 x hx; exact hx
            | succ t' iht =>
              intro m0 x hx
              rw [show m0 + (t' + 1) = (m0 + t') + 1 from by omega]
              change (iterStep step s (m0 + t')).bind step = (iterStep step x t').bind step
              rw [iht m0 x hx]
          rw [hshift j (m + 1) b hmb, hj]
        have hEq := iterStep_inj hinj hstart hma htot
        omega
  exact hgen k 0 s rfl

/-- Universal 5-line multiset telescoping lemma along any `step`-chain! -/
lemma chain_telescope {step : α → Option α} {f g : α → Multiset β}
    (hfg : ∀ u v, step u = some v → g u = f v) :
    ∀ (l : List α) (hne : l ≠ []), l.IsChain (fun u v => step u = some v) →
      (l.map f).sum + g (l.getLast hne) = f (l.head hne) + (l.map g).sum := by
  intro l
  induction l with
  | nil => intro hne; exact (hne rfl).elim
  | cons a t ih =>
    intro _ hch
    cases t with
    | nil => simp
    | cons b r =>
      have htne : b :: r ≠ [] := List.cons_ne_nil b r
      obtain ⟨hab, hcht⟩ := List.isChain_cons_cons.mp hch
      have iht := ih htne hcht
      simp only [List.map_cons, List.sum_cons, List.head_cons, List.getLast_cons htne] at iht ⊢
      rw [add_assoc, iht, ← hfg a b hab]

/-- Along any `step`-chain, every element except `getLast` has `step ≠ none`. -/
lemma chain_mem_step_ne_none {step : α → Option α} :
    ∀ (l : List α) (hne : l ≠ []), l.IsChain (fun u v => step u = some v) →
      ∀ o ∈ l, o ≠ l.getLast hne → step o ≠ none := by
  intro l
  induction l with
  | nil => intro hne; exact (hne rfl).elim
  | cons a t ih =>
    intro _ hch o ho hne_last
    cases t with
    | nil =>
      rw [List.mem_singleton] at ho
      exact (hne_last ho).elim
    | cons b r =>
      have htne : b :: r ≠ [] := List.cons_ne_nil b r
      obtain ⟨hab, hcht⟩ := List.isChain_cons_cons.mp hch
      rw [List.getLast_cons htne] at hne_last
      rcases List.mem_cons.mp ho with rfl | hot
      · rw [hab]; simp
      · exact ih htne hcht o hot hne_last

lemma list_map_sum_eq_toFinset_sum {γ : Type*} [AddCommMonoid γ] [DecidableEq α]
    {l : List α} (hnd : l.Nodup) (f : α → γ) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, hndt⟩ := List.nodup_cons.mp hnd
    have hnot : a ∉ t.toFinset := by simpa using ha
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hndt]

lemma sum_finRange_eq {γ : Type*} [AddCommMonoid γ] (n : ℕ) (g : Fin n → γ) :
    ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
  rw [list_map_sum_eq_toFinset_sum (List.nodup_finRange n) g]
  congr 1; ext i; simp

lemma flatMap_coe_multiset {α' β' : Type*} (L : List α') (g : α' → List β') :
    (↑(L.flatMap g) : Multiset β') = (L.map fun a => (↑(g a) : Multiset β')).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← Multiset.coe_add, ih]

lemma sum_pair_inter_finset {γ : Type*} [AddCommMonoid γ] [DecidableEq α]
    {a b : α} (hab : a ≠ b) (M : Finset α) (f : α → γ) :
    ∑ o ∈ (({a, b} : Finset α) ∩ M), f o =
      (if a ∈ M then f a else 0) + (if b ∈ M then f b else 0) := by
  by_cases ha : a ∈ M <;> by_cases hb : b ∈ M
  · have heq : ({a, b} : Finset α) ∩ M = {a, b} := by
      ext o; simp only [mem_inter, mem_insert, mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> assumption
    rw [heq, Finset.sum_pair hab, if_pos ha, if_pos hb]
  · have heq : ({a, b} : Finset α) ∩ M = {a} := by
      ext o; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, ho⟩; rfl; exact (hb ho).elim
      · rintro rfl; exact ⟨Or.inl rfl, ha⟩
    rw [heq, Finset.sum_singleton, if_pos ha, if_neg hb, add_zero]
  · have heq : ({a, b} : Finset α) ∩ M = {b} := by
      ext o; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, ho⟩; exact (ha ho).elim; rfl
      · rintro rfl; exact ⟨Or.inr rfl, hb⟩
    rw [heq, Finset.sum_singleton, if_neg ha, if_pos hb, zero_add]
  · have heq : ({a, b} : Finset α) ∩ M = ∅ := by
      ext o; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [heq, Finset.sum_empty, if_neg ha, if_neg hb, add_zero]

end AbstractChains

/-! ## Section 3: Simultaneous Local Edit & Master Multiset Telescoping -/

section SimultaneousEdit

variable {V : Type*}

/-- Simultaneous local edit on path `i`: returns output paths (0 or 1) and output cycles (0 or 1). -/
def editLocal (p : List V) (x : V) (ml mr : Bool) : List (List V) × List (List V) :=
  if hx : x ∈ p then
    if hnd : p.Nodup then
      let L := Classical.choose (split_at_mem hnd hx)
      let R := Classical.choose (Classical.choose_spec (split_at_mem hnd hx))
      let L' := if ml then L.reverse else L
      let R' := if mr then R.reverse else R
      ([L' ++ x :: R'], [])
    else ([p], [])
  else
    match ml, mr with
    | false, false => ([p], [])
    | true,  false => ([x :: p], [])
    | false, true  => ([p ++ [x]], [])
    | true,  true  => ([], [x :: p])

/-- Auxiliary: exact multiset identity for reversing an optional left arm `L ++ [x]`. -/
lemma steps_arm_left_edit {L : List V} {x : V} (ml : Bool)
    (hLne : ml = true → L ≠ []) :
    (↑(steps ((if ml then L.reverse else L) ++ [x])) : Multiset (Sym2 V)) +
      (if h : ml = true then {s(x, L.getLast (hLne h))} else 0) =
    ↑(steps (L ++ [x])) +
      (if h : ml = true then {s(x, L.head (hLne h))} else 0) := by
  cases ml with
  | false => simp
  | true =>
    have hne : L ≠ [] := hLne rfl
    have hne_r : L.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
    simp only [ite_true, dite_true]
    rw [steps_snoc hne_r x, steps_snoc hne x, List.getLast_reverse, steps_reverse]
    simp only [← Multiset.coe_add, Multiset.coe_reverse, ← Multiset.cons_coe, Multiset.coe_nil,
      Multiset.add_cons, Multiset.add_zero,
      Sym2.eq_swap (a := L.head hne) (b := x), Sym2.eq_swap (a := L.getLast hne) (b := x)]
    rw [add_comm _ ({s(x, L.getLast hne)} : Multiset (Sym2 V)), Multiset.singleton_add,
      add_comm _ ({s(x, L.head hne)} : Multiset (Sym2 V)), Multiset.singleton_add, Multiset.cons_swap]

/-- Auxiliary: exact multiset identity for reversing an optional right arm `x :: R`. -/
lemma steps_arm_right_edit {R : List V} {x : V} (mr : Bool)
    (hRne : mr = true → R ≠ []) :
    (↑(steps (x :: if mr then R.reverse else R)) : Multiset (Sym2 V)) +
      (if h : mr = true then {s(x, R.head (hRne h))} else 0) =
    ↑(steps (x :: R)) +
      (if h : mr = true then {s(x, R.getLast (hRne h))} else 0) := by
  cases mr with
  | false => simp
  | true =>
    have hne : R ≠ [] := hRne rfl
    have hne_r : R.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
    have hcons_st : ∀ (l : List V) (hl : l ≠ []), steps (x :: l) = s(x, l.head hl) :: steps l := by
      intro l; cases l with
      | nil => intro hl; exact (hl rfl).elim
      | cons z t => intro _; rfl
    simp only [ite_true, dite_true]
    have h1 : steps (x :: R.reverse) = s(x, R.getLast hne) :: steps R.reverse := by
      rw [hcons_st R.reverse hne_r, List.head_reverse hne_r]
    have h2 : steps (x :: R) = s(x, R.head hne) :: steps R := hcons_st R hne
    rw [h1, h2, steps_reverse]
    simp only [← Multiset.cons_coe, Multiset.coe_reverse]
    rw [add_comm _ ({s(x, R.head hne)} : Multiset (Sym2 V)), Multiset.singleton_add,
      add_comm _ ({s(x, R.getLast hne)} : Multiset (Sym2 V)), Multiset.singleton_add, Multiset.cons_swap]

/-- Exact local properties of `editLocal p x ml mr` for a single path `p = P.get i`! -/
lemma editLocal_spec {P : List (List V)} (hP2 : ∀ p ∈ P, 2 ≤ p.length)
    (hndP : ∀ p ∈ P, p.Nodup) (x : V) (M : Finset (EndOcc P))
    (hM_ne : ∀ o ∈ M, occVertex hP2 o ≠ x) (i : Fin P.length) :
    let p := P.get i
    let ml := decide ((i, false) ∈ M)
    let mr := decide ((i, true) ∈ M)
    let res := editLocal p x ml mr
    let Mi := ({(i, false), (i, true)} : Finset (EndOcc P)) ∩ M
    let occAdd := fun o : EndOcc P => ({s(x, occVertex hP2 o)} : Multiset (Sym2 V))
    let occRem := fun o : EndOcc P =>
      match predBefore x (orient P o) with | some y => ({s(x, y)} : Multiset (Sym2 V)) | none => 0
    let occLost := fun o : EndOcc P => ({occVertex hP2 o} : Multiset V)
    let occGain := fun o : EndOcc P =>
      match predBefore x (orient P o) with | some y => ({y} : Multiset V) | none => ({x} : Multiset V)
    (∀ q ∈ res.1, 2 ≤ q.length ∧ q.Nodup) ∧
    (∀ c ∈ res.2, 3 ≤ c.length ∧ c.Nodup ∧ x ∈ c) ∧
    res.1.length + res.2.length = 1 ∧
    2 * res.2.length ≤ (Mi.filter fun o => predBefore x (orient P o) = none).card ∧
    (↑(res.1.flatMap steps) : Multiset (Sym2 V)) + ↑(res.2.flatMap cycleSteps) +
      ∑ o ∈ Mi, occRem o = ↑(steps p) + ∑ o ∈ Mi, occAdd o ∧
    (↑(res.1.flatMap pathEnds) : Multiset V) + ∑ o ∈ Mi, occLost o +
      Multiset.replicate (2 * res.2.length) x = ↑(pathEnds p) + ∑ o ∈ Mi, occGain o := by
  intro p ml mr res Mi occAdd occRem occLost occGain
  have hplen : 2 ≤ p.length := hP2 p (List.get_mem P i)
  have hpnd : p.Nodup := hndP p (List.get_mem P i)
  have hpne : p ≠ [] := get_ne_nil hP2 i
  have hpair_ne : (i, false) ≠ (i, true) := by simp
  have hMi_sum_edge : ∀ (f : EndOcc P → Multiset (Sym2 V)),
      ∑ o ∈ Mi, f o = (if ml = true then f (i, false) else 0) +
        (if mr = true then f (i, true) else 0) := fun f => by
    simpa only [ml, mr, decide_eq_true_eq] using sum_pair_inter_finset hpair_ne M f
  have hMi_sum_vert : ∀ (f : EndOcc P → Multiset V),
      ∑ o ∈ Mi, f o = (if ml = true then f (i, false) else 0) +
        (if mr = true then f (i, true) else 0) := fun f => by
    simpa only [ml, mr, decide_eq_true_eq] using sum_pair_inter_finset hpair_ne M f
  have hml_ne : ml = true → occVertex hP2 (i, false) ≠ x := fun h => hM_ne _ (decide_eq_true_eq.mp h)
  have hmr_ne : mr = true → occVertex hP2 (i, true) ≠ x := fun h => hM_ne _ (decide_eq_true_eq.mp h)
  by_cases hx : x ∈ p
  · -- Case 1: `x ∈ p`, split `p = L ++ x :: R`.
    set L := Classical.choose (split_at_mem hpnd hx)
    set R := Classical.choose (Classical.choose_spec (split_at_mem hpnd hx))
    have hsp : p = L ++ x :: R ∧ x ∉ L ∧ x ∉ R ∧ L.Nodup ∧ R.Nodup ∧ (∀ z ∈ L, z ∉ R) :=
      Classical.choose_spec (Classical.choose_spec (split_at_mem hpnd hx))
    obtain ⟨hp_eq, hnoL, hnoR, hndL, hndR, hdisj⟩ := hsp
    have hres : res = ([ (if ml then L.reverse else L) ++ x :: (if mr then R.reverse else R) ], []) := by
      simp [res, editLocal, hx, hpnd, L, R]
    set L' := if ml then L.reverse else L
    set R' := if mr then R.reverse else R
    have hLne : ml = true → L ≠ [] := by
      intro hml hL0
      apply hml_ne hml
      rw [occVertex_false]
      change p.head hpne = x
      have hp0 : p = x :: R := by rw [hp_eq, hL0]; rfl
      simp [hp0]
    have hRne : mr = true → R ≠ [] := by
      intro hmr hR0
      apply hmr_ne hmr
      rw [occVertex_true]
      change p.getLast hpne = x
      have hp0 : p = L ++ [x] := by rw [hp_eq, hR0]
      simp [hp0]
    have hL'_len : L'.length = L.length := by dsimp [L']; split_ifs <;> simp
    have hR'_len : R'.length = R.length := by dsimp [R']; split_ifs <;> simp
    have hL'_mem : ∀ z, z ∈ L' ↔ z ∈ L := fun z => by dsimp [L']; split_ifs <;> simp
    have hR'_mem : ∀ z, z ∈ R' ↔ z ∈ R := fun z => by dsimp [R']; split_ifs <;> simp
    have hq_len : 2 ≤ (L' ++ x :: R').length := by
      have : p.length = L.length + 1 + R.length := by rw [hp_eq]; simp; omega
      simp only [List.length_append, List.length_cons, hL'_len, hR'_len]; omega
    have hq_nd : (L' ++ x :: R').Nodup := by
      rw [List.nodup_append, List.nodup_cons]
      refine ⟨by dsimp [L']; split_ifs; exact List.nodup_reverse.mpr hndL; exact hndL,
        ⟨fun h => hnoR ((hR'_mem x).mp h), by dsimp [R']; split_ifs; exact List.nodup_reverse.mpr hndR; exact hndR⟩,
        fun a ha b hb hEq => ?_⟩
      subst hEq
      have haL : a ∈ L := (hL'_mem a).mp ha
      rcases List.mem_cons.mp hb with rfl | hbR
      · exact hnoL haL
      · exact hdisj a haL ((hR'_mem a).mp hbR)
    have hpred_l : predBefore x (orient P (i, false)) = if h : L = [] then none else some (L.getLast h) := by
      simp only [orient, Bool.false_eq_true, ite_false]
      change predBefore x p = _
      rw [hp_eq]
      exact predBefore_append_cons L R hnoL hnoR
    have hpred_r : predBefore x (orient P (i, true)) = if h : R = [] then none else some (R.head h) := by
      simp only [orient, ite_true]
      change predBefore x p.reverse = _
      rw [hp_eq, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [predBefore_append_cons R.reverse L.reverse (by simpa using hnoR) (by simpa using hnoL)]
      by_cases hR0 : R = []
      · simp [hR0]
      · have hRr0 : R.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hR0
        simp only [dif_neg hR0, dif_neg hRr0, List.getLast_reverse]
    have hocc_l : ∀ h : ml = true, occVertex hP2 (i, false) = L.head (hLne h) := by
      intro h
      rw [occVertex_false]
      change p.head hpne = L.head (hLne h)
      simp only [hp_eq, List.head_append_of_ne_nil (hLne h)]
    have hocc_r : ∀ h : mr = true, occVertex hP2 (i, true) = R.getLast (hRne h) := by
      intro h
      rw [occVertex_true]
      change p.getLast hpne = R.getLast (hRne h)
      simp only [hp_eq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil x R), List.getLast_cons (hRne h)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq; rw [hres] at hq; simp only [List.mem_singleton] at hq; rw [hq]; exact ⟨hq_len, hq_nd⟩
    · intro c hc; rw [hres] at hc; simp at hc
    · rw [hres]; simp
    · rw [hres]; simp
    · -- Edge multiset identity!
      rw [hres, hMi_sum_edge occRem, hMi_sum_edge occAdd]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Multiset.coe_nil, add_zero]
      rw [steps_append_cons L' x R', hp_eq, steps_append_cons L x R]
      simp only [← Multiset.coe_add]
      have hL_id := steps_arm_left_edit (x := x) ml hLne
      have hR_id := steps_arm_right_edit (x := x) mr hRne
      have hrem_l : (if ml = true then occRem (i, false) else 0) =
          if h : ml = true then {s(x, L.getLast (hLne h))} else 0 := by
        by_cases h : ml = true
        · simp only [h, ite_true, dite_true, occRem, hpred_l, dif_neg (hLne h)]
        · simp [h]
      have hrem_r : (if mr = true then occRem (i, true) else 0) =
          if h : mr = true then {s(x, R.head (hRne h))} else 0 := by
        by_cases h : mr = true
        · simp only [h, ite_true, dite_true, occRem, hpred_r, dif_neg (hRne h)]
        · simp [h]
      have hadd_l : (if ml = true then occAdd (i, false) else 0) =
          if h : ml = true then {s(x, L.head (hLne h))} else 0 := by
        by_cases h : ml = true
        · simp only [h, ite_true, dite_true, occAdd, hocc_l h]
        · simp [h]
      have hadd_r : (if mr = true then occAdd (i, true) else 0) =
          if h : mr = true then {s(x, R.getLast (hRne h))} else 0 := by
        by_cases h : mr = true
        · simp only [h, ite_true, dite_true, occAdd, hocc_r h]
        · simp [h]
      rw [hrem_l, hrem_r, hadd_l, hadd_r]
      calc ((↑(steps (L' ++ [x])) : Multiset (Sym2 V)) + ↑(steps (x :: R'))) +
            ((if h : ml = true then {s(x, L.getLast (hLne h))} else 0) +
             (if h : mr = true then {s(x, R.head (hRne h))} else 0))
          = ((↑(steps (L' ++ [x])) : Multiset (Sym2 V)) + (if h : ml = true then {s(x, L.getLast (hLne h))} else 0)) +
            ((↑(steps (x :: R')) : Multiset (Sym2 V)) + (if h : mr = true then {s(x, R.head (hRne h))} else 0)) := by ac_rfl
        _ = ((↑(steps (L ++ [x])) : Multiset (Sym2 V)) + (if h : ml = true then {s(x, L.head (hLne h))} else 0)) +
            ((↑(steps (x :: R)) : Multiset (Sym2 V)) + (if h : mr = true then {s(x, R.getLast (hRne h))} else 0)) := by
              rw [hL_id, hR_id]
        _ = ((↑(steps (L ++ [x])) : Multiset (Sym2 V)) + ↑(steps (x :: R))) +
            ((if h : ml = true then {s(x, L.head (hLne h))} else 0) +
             (if h : mr = true then {s(x, R.getLast (hRne h))} else 0)) := by ac_rfl
    · -- Endpoint multiset identity!
      rw [hres, hMi_sum_vert occLost, hMi_sum_vert occGain]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_nil,
        mul_zero, Multiset.replicate_zero, add_zero]
      have hqne : L' ++ x :: R' ≠ [] := by intro h; rw [h] at hq_len; simp at hq_len
      rw [pathEnds_eq_head_last hq_len hqne, pathEnds_eq_head_last hplen hpne]
      have hhd_eq : ({(L' ++ x :: R').head hqne} : Multiset V) +
          (if ml = true then occLost (i, false) else 0) =
          {p.head hpne} + (if ml = true then occGain (i, false) else 0) := by
        cases hml : ml with
        | false =>
          simp only [Bool.false_eq_true, ite_false, add_zero]
          congr 1
          have hL'_eq : L' = L := by simp [L', hml]
          cases hL : L with
          | nil => simp [hL'_eq, hp_eq, hL]
          | cons a t => simp [hL'_eq, hp_eq, hL]
        | true =>
          have hneL := hLne hml
          simp only [ite_true, occLost, occGain, hocc_l hml, hpred_l, dif_neg hneL]
          have hL'_eq : L' = L.reverse := by simp [L', hml]
          have h1 : (L' ++ x :: R').head hqne = L.getLast hneL := by
            simp only [hL'_eq, List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hneL), List.head_reverse]
          have h2 : p.head hpne = L.head hneL := by
            have := hocc_l hml; rw [occVertex_false] at this; exact this
          rw [h1, h2, add_comm]
      have hlst_eq : ({(L' ++ x :: R').getLast hqne} : Multiset V) +
          (if mr = true then occLost (i, true) else 0) =
          {p.getLast hpne} + (if mr = true then occGain (i, true) else 0) := by
        cases hmr : mr with
        | false =>
          simp only [Bool.false_eq_true, ite_false, add_zero]
          congr 1
          have hR'_eq : R' = R := by simp [R', hmr]
          cases hR : R with
          | nil => simp [hR'_eq, hp_eq, hR]
          | cons a t => simp [hR'_eq, hp_eq, hR]
        | true =>
          have hneR := hRne hmr
          simp only [ite_true, occLost, occGain, hocc_r hmr, hpred_r, dif_neg hneR]
          have hR'_eq : R' = R.reverse := by simp [R', hmr]
          have h1 : (L' ++ x :: R').getLast hqne = R.head hneR := by
            simp only [hR'_eq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast_cons (List.reverse_ne_nil_iff.mpr hneR), List.getLast_reverse]
          have h2 : p.getLast hpne = R.getLast hneR := by
            have := hocc_r hmr; rw [occVertex_true] at this; exact this
          rw [h1, h2, add_comm]
      have hpair_ms : ∀ a b : V, (↑([a, b]) : Multiset V) = {a} + {b} := fun a b => by
        simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.singleton_add]; rfl
      rw [hpair_ms, hpair_ms]
      calc ({(L' ++ x :: R').head hqne} + {(L' ++ x :: R').getLast hqne}) +
            ((if ml = true then occLost (i, false) else 0) + (if mr = true then occLost (i, true) else 0))
          = ({(L' ++ x :: R').head hqne} + (if ml = true then occLost (i, false) else 0)) +
            ({(L' ++ x :: R').getLast hqne} + (if mr = true then occLost (i, true) else 0)) := by ac_rfl
        _ = ({p.head hpne} + (if ml = true then occGain (i, false) else 0)) +
            ({p.getLast hpne} + (if mr = true then occGain (i, true) else 0)) := by rw [hhd_eq, hlst_eq]
        _ = ({p.head hpne} + {p.getLast hpne}) +
            ((if ml = true then occGain (i, false) else 0) + (if mr = true then occGain (i, true) else 0)) := by ac_rfl
  · -- Case 2: `x ∉ p`! Both `predBefore` are `none`!
    have hx_get : x ∉ P.get i := hx
    have hpred_l : predBefore x (orient P (i, false)) = none :=
      predBefore_of_not_mem (by simpa [orient] using hx_get)
    have hpred_r : predBefore x (orient P (i, true)) = none :=
      predBefore_of_not_mem (by simpa [orient] using hx_get)
    have hrem_l : occRem (i, false) = 0 := by simp [occRem, hpred_l]
    have hrem_r : occRem (i, true) = 0 := by simp [occRem, hpred_r]
    have hgain_l : occGain (i, false) = {x} := by simp [occGain, hpred_l]
    have hgain_r : occGain (i, true) = {x} := by simp [occGain, hpred_r]
    have hst_cons_gen : ∀ (l : List V) (hl : l ≠ []), steps (x :: l) = s(x, l.head hl) :: steps l := by
      intro l; cases l with
      | nil => intro hl; exact (hl rfl).elim
      | cons a t => intro _; rfl
    have hst_cons : steps (x :: p) = s(x, p.head hpne) :: steps p := hst_cons_gen p hpne
    have hpair_ms : ∀ a b : V, (↑([a, b]) : Multiset V) = {a} + {b} := fun a b => by
      simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.singleton_add]; rfl
    cases hml : ml <;> cases hmr : mr
    · -- `(false, false)`
      have hres : res = ([p], []) := by simp [res, editLocal, hx, hml, hmr]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq; rw [hres] at hq; simp at hq; rw [hq]; exact ⟨hplen, hpnd⟩
      · intro c hc; rw [hres] at hc; simp at hc
      · rw [hres]; simp
      · rw [hres]; simp
      · rw [hres, hMi_sum_edge occRem, hMi_sum_edge occAdd]; simp [hml, hmr]
      · rw [hres, hMi_sum_vert occLost, hMi_sum_vert occGain]; simp [hml, hmr]
    · -- `(false, true)` -> `[p ++ [x]]`
      have hres : res = ([p ++ [x]], []) := by simp [res, editLocal, hx, hml, hmr]
      have hpx_len : 2 ≤ (p ++ [x]).length := by simp; omega
      have hpx_nd : (p ++ [x]).Nodup := by
        rw [List.nodup_append]; exact ⟨hpnd, List.nodup_singleton x, fun a ha b hb hEq => by
          rw [List.mem_singleton.mp hb] at hEq; exact hx (hEq ▸ ha)⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq; rw [hres] at hq; simp at hq; rw [hq]; exact ⟨hpx_len, hpx_nd⟩
      · intro c hc; rw [hres] at hc; simp at hc
      · rw [hres]; simp
      · rw [hres]; simp
      · rw [hres, hMi_sum_edge occRem, hMi_sum_edge occAdd]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Multiset.coe_nil, add_zero,
          hml, hmr, Bool.false_eq_true, ite_false, ite_true, zero_add, hrem_r]
        dsimp only [occAdd]
        rw [steps_snoc hpne x, occVertex_true, Sym2.eq_swap]
        simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil,
          Multiset.add_cons, Multiset.add_zero]
        rw [add_comm _ ({s(x, p.getLast hpne)} : Multiset (Sym2 V)), Multiset.singleton_add]
      · rw [hres, hMi_sum_vert occLost, hMi_sum_vert occGain]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_nil,
          mul_zero, Multiset.replicate_zero, add_zero, hml, hmr, Bool.false_eq_true, ite_false,
          ite_true, zero_add, occLost, occVertex_true, hgain_r]
        have hpx_ne : p ++ [x] ≠ [] := by simp
        rw [pathEnds_eq_head_last hpx_len hpx_ne, pathEnds_eq_head_last hplen hpne,
          List.head_append_of_ne_nil hpne, List.getLast_append_singleton, hpair_ms, hpair_ms]
        ac_rfl
    · -- `(true, false)` -> `[x :: p]`
      have hres : res = ([x :: p], []) := by simp [res, editLocal, hx, hml, hmr]
      have hxp_len : 2 ≤ (x :: p).length := by simp; omega
      have hxp_nd : (x :: p).Nodup := List.nodup_cons.mpr ⟨hx, hpnd⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq; rw [hres] at hq; simp at hq; rw [hq]; exact ⟨hxp_len, hxp_nd⟩
      · intro c hc; rw [hres] at hc; simp at hc
      · rw [hres]; simp
      · rw [hres]; simp
      · rw [hres, hMi_sum_edge occRem, hMi_sum_edge occAdd]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Multiset.coe_nil, add_zero,
          hml, hmr, Bool.false_eq_true, ite_false, ite_true, hrem_l]
        dsimp only [occAdd]
        rw [hst_cons, occVertex_false]
        simp only [← Multiset.cons_coe]
        rw [add_comm _ ({s(x, p.head hpne)} : Multiset (Sym2 V)), Multiset.singleton_add]
      · rw [hres, hMi_sum_vert occLost, hMi_sum_vert occGain]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_nil,
          mul_zero, Multiset.replicate_zero, add_zero, hml, hmr, Bool.false_eq_true, ite_false,
          ite_true, occLost, occVertex_false, hgain_l]
        have hxp_ne : x :: p ≠ [] := List.cons_ne_nil _ _
        rw [pathEnds_eq_head_last hxp_len hxp_ne, pathEnds_eq_head_last hplen hpne,
          List.head_cons, List.getLast_cons hpne, hpair_ms, hpair_ms]
        ac_rfl
    · -- `(true, true)` -> `([], [x :: p])`!
      have hres : res = ([], [x :: p]) := by simp [res, editLocal, hx, hml, hmr]
      have hxp_len : 3 ≤ (x :: p).length := by simp; omega
      have hxp_nd : (x :: p).Nodup := List.nodup_cons.mpr ⟨hx, hpnd⟩
      have hflt_card : 2 ≤ (Mi.filter fun o => predBefore x (orient P o) = none).card := by
        have hsub : ({(i, false), (i, true)} : Finset (EndOcc P)) ⊆
            Mi.filter fun o => predBefore x (orient P o) = none := by
          intro o ho
          simp only [mem_insert, mem_singleton] at ho
          rcases ho with rfl | rfl
          · exact mem_filter.mpr ⟨mem_inter.mpr ⟨by simp, decide_eq_true_eq.mp hml⟩, hpred_l⟩
          · exact mem_filter.mpr ⟨mem_inter.mpr ⟨by simp, decide_eq_true_eq.mp hmr⟩, hpred_r⟩
        calc 2 = ({(i, false), (i, true)} : Finset (EndOcc P)).card := (card_pair hpair_ne).symm
          _ ≤ (Mi.filter fun o => predBefore x (orient P o) = none).card := card_le_card hsub
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq; rw [hres] at hq; simp at hq
      · intro c hc; rw [hres] at hc; simp at hc; rw [hc]; exact ⟨hxp_len, hxp_nd, List.mem_cons_self⟩
      · rw [hres]; simp
      · rw [hres]; simpa using hflt_card
      · rw [hres, hMi_sum_edge occRem, hMi_sum_edge occAdd]
        simp only [List.flatMap_nil, List.flatMap_cons, List.append_nil, Multiset.coe_nil, zero_add,
          hml, hmr, ite_true, hrem_l, hrem_r, add_zero]
        dsimp only [occAdd]
        rw [cycleSteps_eq_snoc (List.cons_ne_nil x p), List.head_cons, List.getLast_cons hpne,
          hst_cons, occVertex_false, occVertex_true, Sym2.eq_swap (a := p.getLast hpne) (b := x)]
        simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.singleton_add,
          Multiset.add_cons, Multiset.add_zero]
        rw [add_comm _ ({s(x, p.getLast hpne)} : Multiset (Sym2 V)), Multiset.singleton_add,
          Multiset.cons_swap]
      · rw [hres, hMi_sum_vert occLost, hMi_sum_vert occGain]
        simp only [List.flatMap_nil, Multiset.coe_nil, zero_add, List.length_singleton, mul_one,
          hml, hmr, ite_true, occLost, occVertex_false, occVertex_true, hgain_l, hgain_r]
        rw [pathEnds_eq_head_last hplen hpne, hpair_ms]
        have hrep2 : Multiset.replicate 2 x = {x} + {x} := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Multiset.replicate_add, Multiset.replicate_one]
        rw [hrep2]

/-- Helper: partition a sum over `M : Finset (Fin n × Bool)` by first coordinate `i : Fin n`. -/
lemma sum_fin_bool_partition {n : ℕ} {γ : Type*} [AddCommMonoid γ]
    (M : Finset (Fin n × Bool)) (f : Fin n × Bool → γ) :
    ∑ i : Fin n, ∑ o ∈ (({(i, false), (i, true)} : Finset (Fin n × Bool)) ∩ M), f o =
      ∑ o ∈ M, f o := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun i => ({(i, false), (i, true)} : Finset (Fin n × Bool)) ∩ M) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro o ho1 ho2
    simp only [mem_inter, mem_insert, mem_singleton] at ho1 ho2
    rcases ho1.1 with rfl | rfl <;> rcases ho2.1 with h | h <;> exact hij (congrArg Prod.fst h)
  rw [← Finset.sum_biUnion hdisj]
  congr 1
  ext ⟨i, b⟩
  simp only [Finset.mem_biUnion, mem_univ, true_and, mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨_, _, hm⟩; exact hm
  · intro hm; cases b <;> exact ⟨i, by simp, hm⟩

/-- **Global Simultaneous Edit Theorem (`simultaneous_edit`):**
    Applies `editLocal` across all `i : Fin P.length` for ANY set `M` of marked occurrences
    away from `x`, summing edge and endpoint multiset identities over `M`. -/
lemma simultaneous_edit {P : List (List V)} (hP2 : ∀ p ∈ P, 2 ≤ p.length)
    (hndP : ∀ p ∈ P, p.Nodup) (x : V) (M : Finset (EndOcc P))
    (hM_ne : ∀ o ∈ M, occVertex hP2 o ≠ x) :
    let occAdd := fun o : EndOcc P => ({s(x, occVertex hP2 o)} : Multiset (Sym2 V))
    let occRem := fun o : EndOcc P =>
      match predBefore x (orient P o) with | some y => ({s(x, y)} : Multiset (Sym2 V)) | none => 0
    let occLost := fun o : EndOcc P => ({occVertex hP2 o} : Multiset V)
    let occGain := fun o : EndOcc P =>
      match predBefore x (orient P o) with | some y => ({y} : Multiset V) | none => ({x} : Multiset V)
    ∃ R C : List (List V),
      (∀ q ∈ R, 2 ≤ q.length ∧ q.Nodup) ∧
      (∀ c ∈ C, 3 ≤ c.length ∧ c.Nodup ∧ x ∈ c) ∧
      R.length + C.length = P.length ∧
      2 * C.length ≤ (M.filter fun o => predBefore x (orient P o) = none).card ∧
      (↑(R.flatMap steps) : Multiset (Sym2 V)) + ↑(C.flatMap cycleSteps) +
        ∑ o ∈ M, occRem o = ↑(P.flatMap steps) + ∑ o ∈ M, occAdd o ∧
      (↑(R.flatMap pathEnds) : Multiset V) + ∑ o ∈ M, occLost o +
        Multiset.replicate (2 * C.length) x = ↑(P.flatMap pathEnds) + ∑ o ∈ M, occGain o := by
  intro occAdd occRem occLost occGain
  let fR : Fin P.length → List (List V) := fun i =>
    (editLocal (P.get i) x (decide ((i, false) ∈ M)) (decide ((i, true) ∈ M))).1
  let fC : Fin P.length → List (List V) := fun i =>
    (editLocal (P.get i) x (decide ((i, false) ∈ M)) (decide ((i, true) ∈ M))).2
  let R := (List.finRange P.length).flatMap fR
  let C := (List.finRange P.length).flatMap fC
  have hspec := fun i : Fin P.length => editLocal_spec hP2 hndP x M hM_ne i
  have hP_steps : (↑(P.flatMap steps) : Multiset (Sym2 V)) =
      ∑ i : Fin P.length, (↑(steps (P.get i)) : Multiset (Sym2 V)) := by
    have hP_eq : P = (List.finRange P.length).map P.get := by
      refine List.ext_getElem (by simp) fun k h1 h2 => by simp
    conv_lhs => rw [hP_eq]
    rw [List.flatMap_map, flatMap_coe_multiset, sum_finRange_eq]
  have hP_ends : (↑(P.flatMap pathEnds) : Multiset V) =
      ∑ i : Fin P.length, (↑(pathEnds (P.get i)) : Multiset V) := by
    have hP_eq : P = (List.finRange P.length).map P.get := by
      refine List.ext_getElem (by simp) fun k h1 h2 => by simp
    conv_lhs => rw [hP_eq]
    rw [List.flatMap_map, flatMap_coe_multiset, sum_finRange_eq]
  have hR_steps : (↑(R.flatMap steps) : Multiset (Sym2 V)) =
      ∑ i : Fin P.length, (↑((fR i).flatMap steps) : Multiset (Sym2 V)) := by
    rw [show R = (List.finRange P.length).flatMap fR from rfl, List.flatMap_assoc,
      flatMap_coe_multiset, sum_finRange_eq]
  have hC_steps : (↑(C.flatMap cycleSteps) : Multiset (Sym2 V)) =
      ∑ i : Fin P.length, (↑((fC i).flatMap cycleSteps) : Multiset (Sym2 V)) := by
    rw [show C = (List.finRange P.length).flatMap fC from rfl, List.flatMap_assoc,
      flatMap_coe_multiset, sum_finRange_eq]
  have hR_ends : (↑(R.flatMap pathEnds) : Multiset V) =
      ∑ i : Fin P.length, (↑((fR i).flatMap pathEnds) : Multiset V) := by
    rw [show R = (List.finRange P.length).flatMap fR from rfl, List.flatMap_assoc,
      flatMap_coe_multiset, sum_finRange_eq]
  have hR_len : R.length = ∑ i : Fin P.length, (fR i).length := by
    rw [show R = (List.finRange P.length).flatMap fR from rfl, List.length_flatMap, sum_finRange_eq]
  have hC_len : C.length = ∑ i : Fin P.length, (fC i).length := by
    rw [show C = (List.finRange P.length).flatMap fC from rfl, List.length_flatMap, sum_finRange_eq]
  refine ⟨R, C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, hqi⟩ := List.mem_flatMap.mp hq
    exact (hspec i).1 q hqi
  · intro c hc
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    exact (hspec i).2.1 c hci
  · rw [hR_len, hC_len, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin P.length, (fR i).length + (fC i).length = 1 := fun i => (hspec i).2.2.1
    simp [h1]
  · rw [hC_len, Finset.mul_sum]
    calc ∑ i : Fin P.length, 2 * (fC i).length
        ≤ ∑ i : Fin P.length, ((({(i, false), (i, true)} : Finset (EndOcc P)) ∩ M).filter
            fun o => predBefore x (orient P o) = none).card :=
          Finset.sum_le_sum fun i _ => (hspec i).2.2.2.1
      _ = ∑ i : Fin P.length, ∑ o ∈ (({(i, false), (i, true)} : Finset (EndOcc P)) ∩ M),
            (if predBefore x (orient P o) = none then 1 else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
      _ = ∑ o ∈ M, (if predBefore x (orient P o) = none then 1 else 0) :=
          sum_fin_bool_partition M _
      _ = (M.filter fun o => predBefore x (orient P o) = none).card :=
          (Finset.card_filter _ _).symm
  · rw [hR_steps, hC_steps, hP_steps, ← sum_fin_bool_partition M occRem, ← sum_fin_bool_partition M occAdd,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hspec i).2.2.2.2.1
  · rw [hR_ends, hP_ends, ← sum_fin_bool_partition M occLost, ← sum_fin_bool_partition M occGain]
    have hrep_sum : Multiset.replicate (2 * C.length) x =
        ∑ i : Fin P.length, Multiset.replicate (2 * (fC i).length) x := by
      rw [hC_len, Finset.mul_sum]
      clear hspec
      induction (Finset.univ : Finset (Fin P.length)) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.replicate_add, ih]
    rw [hrep_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hspec i).2.2.2.2.2

end SimultaneousEdit

/-! ## Section 4: Traced Simultaneous Rotation, `single_route_or_blocked`, `star`, and `one` -/

section Rotations

variable {V : Type*} [Fintype V]

/-- Non-neighbour fresh star at `x` with leaf set `Z`. -/
def FreshStar (F : SimpleGraph V) (x : V) (Z : Finset V) : Prop :=
  x ∉ Z ∧ ∀ z ∈ Z, ¬ F.Adj x z

/-- Additive endpoint balance of `star` with leaf set `Z` and `q` residual cycles through `x`. -/
def StarEnds (P R : List (List V)) (x : V) (Z : Finset V) (q : ℕ) : Prop :=
  ∀ v : V, ends R v + (if v ∈ Z then 1 else 0) + (if v = x then 2 * q else 0) =
    ends P v + (if v = x then Z.card else 0)

/-- Additive endpoint transfer of `one` moving one endpoint from `a` to `x`. -/
def TransferEnd (P R : List (List V)) (a x : V) : Prop :=
  ∀ v : V, ends R v + (if v = a then 1 else 0) = ends P v + (if v = x then 1 else 0)

/-- Neighbours of `x` in `F` that currently lack endpoints in `P`. -/
def Miss (F : SimpleGraph V) (P : List (List V)) (x : V) : Finset V :=
  (nbr F x).filter fun y => ends P y = 0

/-- **Master Traced Rotation Lemma:**
    Given ANY `PathDecomposition F P`, centre `x`, and Finset `S` of start occurrences
    at non-neighbours `≠ x`, tracing and simultaneously executing all routes from `S`
    yields `(R, C)` with exact telescoped edge & endpoint multisets and injective blocked stops! -/
lemma traced_simultaneous_rotate {F : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition F P) (x : V) (S : Finset (EndOcc P))
    (hS : ∀ s ∈ S, occVertex (fun p hp => (hP.1 p hp).1) s ≠ x ∧
      ¬ F.Adj x (occVertex (fun p hp => (hP.1 p hp).1) s)) :
    let hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hP.1 p hp).1
    let stepOcc : EndOcc P → Option (EndOcc P) := fun o =>
      match predBefore x (orient P o) with
      | none => none
      | some y => if h : 0 < ends P y then some (canonOcc hP2 y h) else none
    let lastOf : EndOcc P → EndOcc P := fun s =>
      (traceAux stepOcc (Fintype.card (EndOcc P)) s).getLast
        (traceAux_ne_nil stepOcc (Fintype.card (EndOcc P)) s)
    let occRem := fun o : EndOcc P =>
      match predBefore x (orient P o) with | some y => ({s(x, y)} : Multiset (Sym2 V)) | none => 0
    let occGain := fun o : EndOcc P =>
      match predBefore x (orient P o) with | some y => ({y} : Multiset V) | none => ({x} : Multiset V)
    (∀ s ∈ S, ∀ y, predBefore x (orient P (lastOf s)) = some y → y ∈ Miss F P x) ∧
    (∀ s1 ∈ S, ∀ s2 ∈ S, ∀ y,
      predBefore x (orient P (lastOf s1)) = some y →
      predBefore x (orient P (lastOf s2)) = some y → s1 = s2) ∧
    ∃ R C : List (List V),
      (∀ q ∈ R, 2 ≤ q.length ∧ q.Nodup) ∧
      (∀ c ∈ C, 3 ≤ c.length ∧ c.Nodup ∧ x ∈ c) ∧
      R.length + C.length = P.length ∧
      2 * C.length ≤ S.card ∧
      (↑(R.flatMap steps) : Multiset (Sym2 V)) + ↑(C.flatMap cycleSteps) +
        ∑ s ∈ S, occRem (lastOf s) =
      ↑(P.flatMap steps) + ∑ s ∈ S, ({s(x, occVertex hP2 s)} : Multiset (Sym2 V)) ∧
      (↑(R.flatMap pathEnds) : Multiset V) + ∑ s ∈ S, ({occVertex hP2 s} : Multiset V) +
        Multiset.replicate (2 * C.length) x =
      ↑(P.flatMap pathEnds) + ∑ s ∈ S, occGain (lastOf s) := by
  intro hP2 stepOcc lastOf occRem occGain
  have hndP : ∀ p ∈ P, p.Nodup := fun p hp => (hP.1 p hp).2.1
  have hstep_inj : ∀ o1 o2 o', stepOcc o1 = some o' → stepOcc o2 = some o' → o1 = o2 := by
    intro o1 o2 o' h1 h2
    dsimp only [stepOcc] at h1 h2
    cases hp1 : predBefore x (orient P o1) with
    | none => rw [hp1] at h1; cases h1
    | some y1 =>
      rw [hp1] at h1; dsimp only at h1
      split_ifs at h1 with hy1
      cases hp2 : predBefore x (orient P o2) with
      | none => rw [hp2] at h2; cases h2
      | some y2 =>
        rw [hp2] at h2; dsimp only at h2
        split_ifs at h2 with hy2
        have heq1 : canonOcc hP2 y1 hy1 = o' := Option.some.inj h1
        have heq2 : canonOcc hP2 y2 hy2 = o' := Option.some.inj h2
        have hy_eq : y1 = y2 := by
          calc y1 = occVertex hP2 (canonOcc hP2 y1 hy1) := (occVertex_canonOcc hP2 y1 hy1).symm
            _ = occVertex hP2 (canonOcc hP2 y2 hy2) := by rw [heq1, heq2]
            _ = y2 := occVertex_canonOcc hP2 y2 hy2
        subst hy_eq
        exact predBefore_orient_inj hndP hP.2.1 x hp1 hp2
  have hpred_adj : ∀ o y, predBefore x (orient P o) = some y → F.Adj x y := by
    intro o y hpy
    have hst : s(y, x) ∈ steps (P.get o.1) := (mem_steps_orient_iff o _).mp (predBefore_mem_steps hpy)
    have hedge : s(y, x) ∈ F.edgeSet := (hP.1 _ (List.get_mem P o.1)).2.2 _ hst
    exact hedge.symm
  have hno_start : ∀ s ∈ S, ∀ a, stepOcc a ≠ some s := by
    intro s hs a hEq
    dsimp only [stepOcc] at hEq
    cases hpa : predBefore x (orient P a) with
    | none => rw [hpa] at hEq; cases hEq
    | some y =>
      rw [hpa] at hEq; dsimp only at hEq
      split_ifs at hEq with hy
      have hcs : canonOcc hP2 y hy = s := Option.some.inj hEq
      have hv : occVertex hP2 s = y := by rw [← hcs]; exact occVertex_canonOcc hP2 y hy
      exact (hS s hs).2 (hv.symm ▸ hpred_adj a y hpa)
  let N := Fintype.card (EndOcc P)
  let tr : EndOcc P → List (EndOcc P) := fun s => traceAux stepOcc N s
  have htr_term : ∀ s ∈ S, stepOcc (lastOf s) = none := fun s hs =>
    traceAux_last_none stepOcc N s (by
      have hN : iterStep stepOcc s N = none := iterStep_terminates hstep_inj (hno_start s hs)
      change (iterStep stepOcc s N).bind stepOcc = none
      rw [hN]; rfl)
  have htr_nodup : ∀ s ∈ S, (tr s).Nodup := fun s hs =>
    traceAux_nodup hstep_inj (hno_start s hs) N
  have htr_disj : Set.PairwiseDisjoint (S : Set (EndOcc P)) (fun s => (tr s).toFinset) := by
    intro s1 hs1 s2 hs2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro o ho1 ho2
    rw [List.mem_toFinset, mem_traceAux_iff] at ho1 ho2
    obtain ⟨i, _, hi⟩ := ho1
    obtain ⟨j, _, hj⟩ := ho2
    exact iterStep_disj hstep_inj hne (hno_start s1 hs1) (hno_start s2 hs2) hi hj
  -- Blocked properties:
  have hblk_miss : ∀ s ∈ S, ∀ y, predBefore x (orient P (lastOf s)) = some y → y ∈ Miss F P x := by
    intro s hs y hpy
    have hnone := htr_term s hs
    dsimp only [stepOcc] at hnone
    rw [hpy] at hnone; dsimp only at hnone
    have hy0 : ends P y = 0 := by
      by_contra hne0
      have hpos : 0 < ends P y := Nat.pos_of_ne_zero hne0
      rw [dif_pos hpos] at hnone; cases hnone
    exact mem_filter.mpr ⟨(mem_nbr F).mpr (hpred_adj _ y hpy), hy0⟩
  have hblk_inj : ∀ s1 ∈ S, ∀ s2 ∈ S, ∀ y,
      predBefore x (orient P (lastOf s1)) = some y →
      predBefore x (orient P (lastOf s2)) = some y → s1 = s2 := by
    intro s1 hs1 s2 hs2 y h1 h2
    have hlast_eq : lastOf s1 = lastOf s2 := predBefore_orient_inj hndP hP.2.1 x h1 h2
    by_contra hne
    have h1m : lastOf s1 ∈ (tr s1).toFinset := List.mem_toFinset.mpr (List.getLast_mem _)
    have h2m : lastOf s1 ∈ (tr s2).toFinset := by
      rw [hlast_eq]; exact List.mem_toFinset.mpr (List.getLast_mem _)
    exact Finset.disjoint_left.mp (htr_disj hs1 hs2 hne) h1m h2m
  refine ⟨hblk_miss, hblk_inj, ?_⟩
  -- Build marked set `M := S.biUnion (fun s => (tr s).toFinset)`!
  let M : Finset (EndOcc P) := S.biUnion fun s => (tr s).toFinset
  have hM_ne : ∀ o ∈ M, occVertex hP2 o ≠ x := by
    intro o ho
    obtain ⟨s, hs, hos⟩ := Finset.mem_biUnion.mp ho
    rw [List.mem_toFinset, mem_traceAux_iff] at hos
    obtain ⟨m, _, hm⟩ := hos
    cases m with
    | zero =>
      have hso : s = o := Option.some.inj hm
      exact hso ▸ (hS s hs).1
    | succ m' =>
      obtain ⟨a, _, ha⟩ := iterStep_succ_eq_some hm
      dsimp only [stepOcc] at ha
      cases hpa : predBefore x (orient P a) with
      | none => rw [hpa] at ha; cases ha
      | some y =>
        rw [hpa] at ha; dsimp only at ha
        split_ifs at ha with hy
        have hco : canonOcc hP2 y hy = o := Option.some.inj ha
        rw [← hco, occVertex_canonOcc]
        exact (hpred_adj a y hpa).ne.symm
  -- Apply `simultaneous_edit` to `M`!
  obtain ⟨R, C, hRvalid, hCvalid, hlen_sum, hC_le_flt, hedge_M, hend_M⟩ :=
    simultaneous_edit hP2 hndP x M hM_ne
  -- Step 1: bound `(M.filter (predBefore = none)).card ≤ S.card`!
  have hflt_le : (M.filter fun o => predBefore x (orient P o) = none).card ≤ S.card := by
    have hsub : (M.filter fun o => predBefore x (orient P o) = none) ⊆ S.image lastOf := by
      intro o ho
      obtain ⟨hoM, hpred0⟩ := mem_filter.mp ho
      obtain ⟨s, hs, hos⟩ := Finset.mem_biUnion.mp hoM
      have hos' : o ∈ tr s := List.mem_toFinset.mp hos
      have hstep0 : stepOcc o = none := by simp [stepOcc, hpred0]
      have ho_last : o = lastOf s := by
        by_contra hne_l
        exact chain_mem_step_ne_none (tr s) (traceAux_ne_nil stepOcc N s)
          (traceAux_chain stepOcc N s) o hos' hne_l hstep0
      exact mem_image.mpr ⟨s, hs, ho_last.symm⟩
    exact (card_le_card hsub).trans Finset.card_image_le
  -- Step 2: telescope edges and endpoints on EACH trace `tr s`, then sum over `s ∈ S`!
  let occAdd := fun o : EndOcc P => ({s(x, occVertex hP2 o)} : Multiset (Sym2 V))
  let occLost := fun o : EndOcc P => ({occVertex hP2 o} : Multiset V)
  have hstep_edge : ∀ u v, stepOcc u = some v → occRem u = occAdd v := by
    intro u v huv
    dsimp only [stepOcc] at huv
    cases hpu : predBefore x (orient P u) with
    | none => rw [hpu] at huv; cases huv
    | some y =>
      rw [hpu] at huv; dsimp only at huv
      split_ifs at huv with hy
      have hcv : canonOcc hP2 y hy = v := Option.some.inj huv
      simp only [occRem, occAdd, hpu, ← hcv, occVertex_canonOcc]
  have hstep_end : ∀ u v, stepOcc u = some v → occGain u = occLost v := by
    intro u v huv
    dsimp only [stepOcc] at huv
    cases hpu : predBefore x (orient P u) with
    | none => rw [hpu] at huv; cases huv
    | some y =>
      rw [hpu] at huv; dsimp only at huv
      split_ifs at huv with hy
      have hcv : canonOcc hP2 y hy = v := Option.some.inj huv
      simp only [occGain, occLost, hpu, ← hcv, occVertex_canonOcc]
  have htele_edge : ∑ o ∈ M, occAdd o + ∑ s ∈ S, occRem (lastOf s) =
      ∑ s ∈ S, ({s(x, occVertex hP2 s)} : Multiset (Sym2 V)) + ∑ o ∈ M, occRem o := by
    simp only [M, Finset.sum_biUnion htr_disj, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← list_map_sum_eq_toFinset_sum (htr_nodup s hs) occAdd,
      ← list_map_sum_eq_toFinset_sum (htr_nodup s hs) occRem]
    have ht := chain_telescope hstep_edge (tr s) (traceAux_ne_nil stepOcc N s) (traceAux_chain stepOcc N s)
    rw [traceAux_head] at ht
    exact ht
  have htele_end : ∑ o ∈ M, occLost o + ∑ s ∈ S, occGain (lastOf s) =
      ∑ s ∈ S, ({occVertex hP2 s} : Multiset V) + ∑ o ∈ M, occGain o := by
    simp only [M, Finset.sum_biUnion htr_disj, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← list_map_sum_eq_toFinset_sum (htr_nodup s hs) occLost,
      ← list_map_sum_eq_toFinset_sum (htr_nodup s hs) occGain]
    have ht := chain_telescope hstep_end (tr s) (traceAux_ne_nil stepOcc N s) (traceAux_chain stepOcc N s)
    rw [traceAux_head] at ht
    exact ht
  -- Cancel `∑ o ∈ M, occRem o` from `hedge_M` + `htele_edge`, and `∑ o ∈ M, occGain o` from `hend_M` + `htele_end`!
  have hedge_final : (↑(R.flatMap steps) : Multiset (Sym2 V)) + ↑(C.flatMap cycleSteps) +
      ∑ s ∈ S, occRem (lastOf s) =
      ↑(P.flatMap steps) + ∑ s ∈ S, ({s(x, occVertex hP2 s)} : Multiset (Sym2 V)) := by
    apply add_right_cancel (b := ∑ o ∈ M, occRem o)
    calc (↑(R.flatMap steps) + ↑(C.flatMap cycleSteps) + ∑ s ∈ S, occRem (lastOf s)) + ∑ o ∈ M, occRem o
        = (↑(R.flatMap steps) + ↑(C.flatMap cycleSteps) + ∑ o ∈ M, occRem o) + ∑ s ∈ S, occRem (lastOf s) := by ac_rfl
      _ = (↑(P.flatMap steps) + ∑ o ∈ M, occAdd o) + ∑ s ∈ S, occRem (lastOf s) := by rw [hedge_M]
      _ = ↑(P.flatMap steps) + (∑ o ∈ M, occAdd o + ∑ s ∈ S, occRem (lastOf s)) := by ac_rfl
      _ = ↑(P.flatMap steps) + (∑ s ∈ S, ({s(x, occVertex hP2 s)} : Multiset (Sym2 V)) + ∑ o ∈ M, occRem o) := by
            rw [htele_edge]
      _ = (↑(P.flatMap steps) + ∑ s ∈ S, ({s(x, occVertex hP2 s)} : Multiset (Sym2 V))) + ∑ o ∈ M, occRem o := by ac_rfl
  have hend_final : (↑(R.flatMap pathEnds) : Multiset V) + ∑ s ∈ S, ({occVertex hP2 s} : Multiset V) +
      Multiset.replicate (2 * C.length) x =
      ↑(P.flatMap pathEnds) + ∑ s ∈ S, occGain (lastOf s) := by
    apply add_right_cancel (b := ∑ o ∈ M, occGain o)
    calc (↑(R.flatMap pathEnds) + ∑ s ∈ S, {occVertex hP2 s} + Multiset.replicate (2 * C.length) x) + ∑ o ∈ M, occGain o
        = ↑(R.flatMap pathEnds) + (∑ s ∈ S, {occVertex hP2 s} + ∑ o ∈ M, occGain o) +
            Multiset.replicate (2 * C.length) x := by ac_rfl
      _ = ↑(R.flatMap pathEnds) + (∑ o ∈ M, occLost o + ∑ s ∈ S, occGain (lastOf s)) +
            Multiset.replicate (2 * C.length) x := by rw [← htele_end]
      _ = (↑(R.flatMap pathEnds) + ∑ o ∈ M, occLost o + Multiset.replicate (2 * C.length) x) +
            ∑ s ∈ S, occGain (lastOf s) := by ac_rfl
      _ = (↑(P.flatMap pathEnds) + ∑ o ∈ M, occGain o) + ∑ s ∈ S, occGain (lastOf s) := by rw [hend_M]
      _ = (↑(P.flatMap pathEnds) + ∑ s ∈ S, occGain (lastOf s)) + ∑ o ∈ M, occGain o := by ac_rfl
  exact ⟨R, C, hRvalid, hCvalid, hlen_sum, hC_le_flt.trans hflt_le, hedge_final, hend_final⟩

/-- **Single Route Theorem (`single_route_or_blocked`, used by Lemma 3 & `one`):**
    Tracing a single route from an endpoint occurrence `s0` at `a ≠ x` (`¬ F.Adj x a`)
    produces EITHER a successful path decomposition of `F + {xa}` transferring one end `a → x`,
    OR a blocked path decomposition of `(F - {xy}) + {xa}` at some `y ∈ Miss F P x`! -/
theorem single_route_or_blocked {F : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition F P) {x : V} (s0 : EndOcc P)
    (hne : occVertex (fun p hp => (hP.1 p hp).1) s0 ≠ x)
    (hnadj : ¬ F.Adj x (occVertex (fun p hp => (hP.1 p hp).1) s0)) :
    let a := occVertex (fun p hp => (hP.1 p hp).1) s0
    (∃ R : List (List V), PathDecomposition (addEdges F {s(x, a)}) R ∧
      R.length = P.length ∧ TransferEnd P R a x) ∨
    (∃ (y : V) (R : List (List V)), y ∈ Miss F P x ∧
      PathDecomposition (addEdges (deleteEdges F {s(x, y)}) {s(x, a)}) R ∧
      R.length = P.length) := by
  intro a
  have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hP.1 p hp).1
  obtain ⟨hblk_miss, _, R, C, hRvalid, _, hlen_sum, hC_le, hedge_eq, hend_eq⟩ :=
    traced_simultaneous_rotate hP x {s0} (by intro s hs; rw [mem_singleton.mp hs]; exact ⟨hne, hnadj⟩)
  have hC0 : C = [] := by
    have : C.length = 0 := by simp at hC_le; omega
    exact List.eq_nil_of_length_eq_zero this
  subst hC0
  have hRlen : R.length = P.length := by simpa using hlen_sum
  simp only [List.flatMap_nil, Multiset.coe_nil, add_zero, Finset.sum_singleton,
    List.length_nil, mul_zero, Multiset.replicate_zero] at hedge_eq hend_eq
  set last := (traceAux (fun o =>
    match predBefore x (orient P o) with
    | none => none
    | some y => if h : 0 < ends P y then some (canonOcc hP2 y h) else none)
    (Fintype.card (EndOcc P)) s0).getLast _
  cases hlast : predBefore x (orient P last) with
  | none =>
    left
    simp only [hlast, add_zero] at hedge_eq hend_eq
    have hxa_not : s(x, a) ∉ P.flatMap steps := by
      rw [hP.2.2, mem_edgeSet]; exact hnadj
    have hR_nd : (R.flatMap steps).Nodup := by
      have hrhs : (↑(P.flatMap steps) + ({s(x, a)} : Multiset (Sym2 V))).Nodup := by
        rw [add_comm, Multiset.singleton_add, Multiset.nodup_cons]
        exact ⟨by simpa using hxa_not, Multiset.coe_nodup.mpr hP.2.1⟩
      exact Multiset.coe_nodup.mp (hedge_eq ▸ hrhs)
    have hR_acc : Accounts (addEdges F {s(x, a)}) (R.flatMap steps) := by
      refine ⟨hR_nd, fun e => ?_⟩
      have hmem := iff_of_eq (congrArg (e ∈ ·) hedge_eq)
      simp only [Multiset.mem_coe, Multiset.mem_add, Multiset.mem_singleton, hP.2.2] at hmem
      rw [hmem]
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      simp only [mem_edgeSet, addEdges, Set.mem_singleton_iff]
      constructor
      · rintro (hF | hEq)
        · exact Or.inl hF
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨hne.symm, rfl⟩
          · exact Or.inr ⟨hne, Sym2.eq_swap⟩
      · rintro (hF | ⟨_, hEq⟩)
        · exact Or.inl hF
        · exact Or.inr hEq
    refine ⟨R, ⟨fun q hq => ⟨(hRvalid q hq).1, (hRvalid q hq).2, fun e he =>
      (hR_acc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩, hR_acc⟩, hRlen, fun v => ?_⟩
    have hc := congrArg (Multiset.count v) hend_eq
    simp only [Multiset.count_add, Multiset.coe_count, Multiset.count_singleton] at hc
    simpa only [ends, eq_comm] using hc
  | some y =>
    right
    have hy_miss : y ∈ Miss F P x := hblk_miss s0 (mem_singleton_self s0) y hlast
    have hxy_adj : F.Adj x y := (mem_nbr F).mp (mem_filter.mp hy_miss).1
    simp only [hlast] at hedge_eq
    have hxa_not : s(x, a) ∉ P.flatMap steps := by
      rw [hP.2.2, mem_edgeSet]; exact hnadj
    have hxy_in : s(x, y) ∈ P.flatMap steps := (hP.2.2 _).mpr hxy_adj
    have hne_edges : s(x, y) ≠ s(x, a) := fun hEq => hxa_not (hEq ▸ hxy_in)
    have hrhs_nd : (↑(P.flatMap steps) + ({s(x, a)} : Multiset (Sym2 V))).Nodup := by
      rw [add_comm, Multiset.singleton_add, Multiset.nodup_cons]
      exact ⟨by simpa using hxa_not, Multiset.coe_nodup.mpr hP.2.1⟩
    have hlhs_nd : ((↑(R.flatMap steps) : Multiset (Sym2 V)) + {s(x, y)}).Nodup := hedge_eq ▸ hrhs_nd
    rw [add_comm, Multiset.singleton_add, Multiset.nodup_cons] at hlhs_nd
    have hR_nd : (R.flatMap steps).Nodup := Multiset.coe_nodup.mp hlhs_nd.2
    have hxy_notR : s(x, y) ∉ R.flatMap steps := by simpa using hlhs_nd.1
    have hR_acc : Accounts (addEdges (deleteEdges F {s(x, y)}) {s(x, a)}) (R.flatMap steps) := by
      refine ⟨hR_nd, fun e => ?_⟩
      have hmem := iff_of_eq (congrArg (e ∈ ·) hedge_eq)
      simp only [Multiset.mem_add, Multiset.mem_coe, Multiset.mem_singleton, hP.2.2] at hmem
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      simp only [mem_edgeSet, addEdges, deleteEdges, Set.mem_singleton_iff]
      constructor
      · intro heR
        have hne_y : s(u, v) ≠ s(x, y) := fun h => hxy_notR (h ▸ heR)
        rcases hmem.mp (Or.inl heR) with hF | hEq
        · exact Or.inl ⟨hF, hne_y⟩
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨hne.symm, rfl⟩
          · exact Or.inr ⟨hne, Sym2.eq_swap⟩
      · rintro (⟨hF, hne_y⟩ | ⟨_, hEq⟩)
        · rcases hmem.mpr (Or.inl hF) with hR | hEq'
          · exact hR
          · exact (hne_y hEq').elim
        · rcases hmem.mpr (Or.inr hEq) with hR | hEq'
          · exact hR
          · exact (hne_edges (hEq'.symm.trans hEq)).elim
    exact ⟨y, R, hy_miss, ⟨fun q hq => ⟨(hRvalid q hq).1, (hRvalid q hq).2, fun e he =>
      (hR_acc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩, hR_acc⟩, hRlen⟩

/-- **Star Theorem (`BOUND_33_50_COMPLETE.md` §2.2):**
    If every vertex of `nbr F x ∪ Z` has an endpoint in `P`, adding the fresh star `xZ`
    produces a mixed decomposition `(R, C)` of `addStar F x Z` with `Common x C`,
    `R.length + C.length = P.length`, `2 * C.length ≤ Z.card`, and exact `StarEnds`. -/
theorem star {F : SimpleGraph V} {P : List (List V)} (hP : PathDecomposition F P)
    {x : V} {Z : Finset V} (hfresh : FreshStar F x Z)
    (hends : ∀ v ∈ nbr F x ∪ Z, 0 < ends P v) :
    ∃ R C : List (List V),
      Mixed (addStar F x Z) R C ∧
      Common x C ∧
      R.length + C.length = P.length ∧
      2 * C.length ≤ Z.card ∧
      StarEnds P R x Z C.length := by
  have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hP.1 p hp).1
  let pick : {z : V // z ∈ Z} → EndOcc P := fun z =>
    canonOcc hP2 z.val (hends z.val (mem_union_right _ z.property))
  have hpick_v : ∀ z : {z : V // z ∈ Z}, occVertex hP2 (pick z) = z.val := fun z =>
    occVertex_canonOcc hP2 z.val (hends z.val (mem_union_right _ z.property))
  have hpick_inj : Function.Injective pick := fun z1 z2 hEq =>
    Subtype.ext (by rw [← hpick_v z1, ← hpick_v z2, hEq])
  let S : Finset (EndOcc P) := Z.attach.image pick
  have hScard : S.card = Z.card := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach]
  have hS_valid : ∀ s ∈ S, occVertex hP2 s ≠ x ∧ ¬ F.Adj x (occVertex hP2 s) := by
    intro s hs
    obtain ⟨z, _, rfl⟩ := mem_image.mp hs
    rw [hpick_v z]
    exact ⟨fun hzx => hfresh.1 (hzx ▸ z.property), hfresh.2 z.val z.property⟩
  obtain ⟨hblk_miss, _, R, C, hRvalid, hCvalid, hlen_sum, hC_le, hedge_eq, hend_eq⟩ :=
    traced_simultaneous_rotate hP x S hS_valid
  -- NO route can be blocked because `Miss F P x = ∅`!
  let stepOcc : EndOcc P → Option (EndOcc P) := fun o =>
    match predBefore x (orient P o) with
    | none => none
    | some y => if h : 0 < ends P y then some (canonOcc hP2 y h) else none
  let lastOf : EndOcc P → EndOcc P := fun s =>
    (traceAux stepOcc (Fintype.card (EndOcc P)) s).getLast
      (traceAux_ne_nil stepOcc (Fintype.card (EndOcc P)) s)
  have hno_blk : ∀ s ∈ S, predBefore x (orient P (lastOf s)) = none := by
    intro s hs
    cases hp : predBefore x (orient P (lastOf s)) with
    | none => rfl
    | some y =>
      have hym := hblk_miss s hs y hp
      have hpos : 0 < ends P y := hends y (mem_union_left _ (mem_filter.mp hym).1)
      have h0 : ends P y = 0 := (mem_filter.mp hym).2
      omega
  -- Simplify `∑ s ∈ S, occRem (lastOf s) = 0` and `∑ s ∈ S, occGain (lastOf s) = replicate Z.card x`!
  have hrem0 : ∑ s ∈ S, (match predBefore x (orient P (lastOf s)) with
      | some y => ({s(x, y)} : Multiset (Sym2 V)) | none => 0) = 0 :=
    Finset.sum_eq_zero fun s hs => by rw [hno_blk s hs]
  have hgain_x : ∑ s ∈ S, (match predBefore x (orient P (lastOf s)) with
      | some y => ({y} : Multiset V) | none => ({x} : Multiset V)) =
      Multiset.replicate Z.card x := by
    calc ∑ s ∈ S, _ = ∑ _s ∈ S, ({x} : Multiset V) := Finset.sum_congr rfl fun s hs => by rw [hno_blk s hs]
      _ = S.card • ({x} : Multiset V) := Finset.sum_const _
      _ = Multiset.replicate Z.card x := by
            rw [hScard]; induction Z.card with
            | zero => simp
            | succ k ih => rw [add_nsmul, one_nsmul, ih, Multiset.replicate_succ, add_comm, Multiset.singleton_add]
  have hS_edges : ∑ s ∈ S, ({s(x, occVertex hP2 s)} : Multiset (Sym2 V)) =
      ∑ z ∈ Z, ({s(x, z)} : Multiset (Sym2 V)) := by
    rw [Finset.sum_image (fun a _ b _ h => hpick_inj h)]
    calc ∑ z ∈ Z.attach, ({s(x, occVertex hP2 (pick z))} : Multiset (Sym2 V))
        = ∑ z ∈ Z.attach, ({s(x, z.val)} : Multiset (Sym2 V)) :=
          Finset.sum_congr rfl fun z _ => by rw [hpick_v z]
      _ = ∑ z ∈ Z, ({s(x, z)} : Multiset (Sym2 V)) := Finset.sum_attach Z (fun z => {s(x, z)})
  have hS_verts : ∑ s ∈ S, ({occVertex hP2 s} : Multiset V) = ∑ z ∈ Z, ({z} : Multiset V) := by
    rw [Finset.sum_image (fun a _ b _ h => hpick_inj h)]
    calc ∑ z ∈ Z.attach, ({occVertex hP2 (pick z)} : Multiset V)
        = ∑ z ∈ Z.attach, ({z.val} : Multiset V) :=
          Finset.sum_congr rfl fun z _ => by rw [hpick_v z]
      _ = ∑ z ∈ Z, ({z} : Multiset V) := Finset.sum_attach Z (fun z => ({z} : Multiset V))
  change (↑(R.flatMap steps) : Multiset (Sym2 V)) + ↑(C.flatMap cycleSteps) +
      ∑ s ∈ S, (match predBefore x (orient P (lastOf s)) with | some y => {s(x, y)} | none => 0) =
      ↑(P.flatMap steps) + ∑ s ∈ S, {s(x, occVertex hP2 s)} at hedge_eq
  change (↑(R.flatMap pathEnds) : Multiset V) + ∑ s ∈ S, {occVertex hP2 s} +
      Multiset.replicate (2 * C.length) x =
      ↑(P.flatMap pathEnds) + ∑ s ∈ S, (match predBefore x (orient P (lastOf s)) with | some y => {y} | none => {x}) at hend_eq
  rw [hrem0, add_zero, hS_edges] at hedge_eq
  rw [hS_verts, hgain_x] at hend_eq
  -- Prove `∑ z ∈ Z, {s(x, z)}` is `Nodup` and disjoint from `P.flatMap steps`!
  have hstar_ms : ∑ z ∈ Z, ({s(x, z)} : Multiset (Sym2 V)) = Z.val.map fun z => s(x, z) := by
    have hgen : ∀ T : Finset V, ∑ z ∈ T, ({s(x, z)} : Multiset (Sym2 V)) = T.val.map fun z => s(x, z) := by
      intro T; induction T using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.singleton_add]
    exact hgen Z
  have hstar_nd : (Z.val.map fun z => s(x, z)).Nodup := by
    refine Multiset.Nodup.map (fun z1 z2 hEq => ?_) Z.nodup
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hstar_disj : ∀ e ∈ Z.val.map (fun z => s(x, z)), e ∉ P.flatMap steps := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp he
    rw [hP.2.2, mem_edgeSet]; exact hfresh.2 z hz
  have hbag_nd : (R.flatMap steps ++ C.flatMap cycleSteps).Nodup := by
    have h1 : (↑(R.flatMap steps ++ C.flatMap cycleSteps) : Multiset (Sym2 V)) =
        ↑(P.flatMap steps) + Z.val.map (fun z => s(x, z)) := by
      rw [← Multiset.coe_add, hedge_eq, hstar_ms]
    apply Multiset.coe_nodup.mp
    rw [h1, Multiset.nodup_add]
    refine ⟨Multiset.coe_nodup.mpr hP.2.1, hstar_nd,
      Multiset.disjoint_left.mpr fun {e} he1 he2 => hstar_disj e he2 (Multiset.mem_coe.mp he1)⟩
  have hacc : Accounts (addStar F x Z) (R.flatMap steps ++ C.flatMap cycleSteps) := by
    refine ⟨hbag_nd, fun e => ?_⟩
    have hmem := iff_of_eq (congrArg (e ∈ ·) hedge_eq)
    rw [hstar_ms] at hmem
    rw [← Multiset.mem_coe, ← Multiset.coe_add, hmem, Multiset.mem_add, Multiset.mem_coe,
      Multiset.mem_map, hP.2.2]
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    simp only [mem_edgeSet, addStar, addEdges, Finset.mem_val]
    constructor
    · rintro (hF | ⟨z, hz, hEq⟩)
      · exact Or.inl hF
      · have hxz : x ≠ z := fun h => hfresh.1 (h ▸ hz)
        have huv : u ≠ v := by
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxz
          · exact hxz.symm
        exact Or.inr ⟨huv, z, hz, hEq.symm⟩
    · rintro (hF | ⟨_, z, hz, hEq⟩)
      · exact Or.inl hF
      · exact Or.inr ⟨z, hz, hEq.symm⟩
  refine ⟨R, C, ⟨fun q hq => ⟨(hRvalid q hq).1, (hRvalid q hq).2, fun e he =>
      (hacc.2 e).mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, he⟩))⟩,
    fun c hc => ⟨(hCvalid c hc).1, (hCvalid c hc).2.1, fun e he =>
      (hacc.2 e).mp (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, he⟩))⟩,
    hacc⟩, fun c hc => (hCvalid c hc).2.2, hlen_sum, hScard ▸ hC_le, fun v => ?_⟩
  have hc := congrArg (Multiset.count v) hend_eq
  have hZ_cnt : Multiset.count v (∑ z ∈ Z, ({z} : Multiset V)) = if v ∈ Z then 1 else 0 := by
    have hZ_ms : ∑ z ∈ Z, ({z} : Multiset V) = Z.val := by
      have hgen : ∀ T : Finset V, ∑ z ∈ T, ({z} : Multiset V) = T.val := by
        intro T; induction T using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ih, Finset.insert_val_of_notMem ha, Multiset.singleton_add]
      exact hgen Z
    rw [hZ_ms]
    by_cases hv : v ∈ Z
    · rw [if_pos hv]; exact Multiset.count_eq_one_of_mem Z.nodup hv
    · rw [if_neg hv]; exact Multiset.count_eq_zero_of_notMem hv
  simp only [Multiset.count_add, Multiset.coe_count, Multiset.count_replicate, hZ_cnt] at hc
  simpa only [ends, eq_comm] using hc

/-- **One Theorem (`BOUND_33_50_COMPLETE.md` §2.2):**
    Given a Finset `L` of distinct candidate start occurrences at non-neighbours `≠ x`
    with `(Miss F P x).card < L.card`, at least one candidate succeeds, adding `xa`
    at zero path cost with exact `TransferEnd P R a x`! -/
theorem one {F : SimpleGraph V} {P : List (List V)} (hP : PathDecomposition F P)
    {x : V} (L : Finset (EndOcc P))
    (hL : ∀ s ∈ L, occVertex (fun p hp => (hP.1 p hp).1) s ≠ x ∧
      ¬ F.Adj x (occVertex (fun p hp => (hP.1 p hp).1) s))
    (hcard : (Miss F P x).card < L.card) :
    ∃ s ∈ L, ∃ R : List (List V),
      PathDecomposition (addEdges F {s(x, occVertex (fun p hp => (hP.1 p hp).1) s)}) R ∧
      R.length = P.length ∧
      TransferEnd P R (occVertex (fun p hp => (hP.1 p hp).1) s) x := by
  have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hP.1 p hp).1
  obtain ⟨hblk_miss, hblk_inj, _⟩ := traced_simultaneous_rotate hP x L hL
  set lastOf := fun s : EndOcc P =>
    (traceAux (fun o =>
      match predBefore x (orient P o) with
      | none => none
      | some y => if h : 0 < ends P y then some (canonOcc hP2 y h) else none)
      (Fintype.card (EndOcc P)) s).getLast _
  -- At least one `s ∈ L` MUST have `predBefore x (orient P (lastOf s)) = none`!
  have hex : ∃ s ∈ L, predBefore x (orient P (lastOf s)) = none := by
    by_contra hall
    push Not at hall
    -- Every `s ∈ L` is blocked at some `y ∈ Miss F P x`, giving an injection `L → Miss F P x`!
    let blk : EndOcc P → V := fun s =>
      match predBefore x (orient P (lastOf s)) with
      | some y => y
      | none => x
    have hmaps : ∀ s ∈ L, blk s ∈ Miss F P x := by
      intro s hs
      cases hp : predBefore x (orient P (lastOf s)) with
      | none => exact (hall s hs hp).elim
      | some y =>
        simp only [blk, hp]
        exact hblk_miss s hs y hp
    have hinj : Set.InjOn blk (L : Set (EndOcc P)) := by
      intro s1 hs1 s2 hs2 hEq
      cases hp1 : predBefore x (orient P (lastOf s1)) with
      | none => exact (hall s1 hs1 hp1).elim
      | some y1 =>
        cases hp2 : predBefore x (orient P (lastOf s2)) with
        | none => exact (hall s2 hs2 hp2).elim
        | some y2 =>
          simp only [blk, hp1, hp2] at hEq
          subst hEq
          exact hblk_inj s1 hs1 s2 hs2 y1 hp1 hp2
    have hle := Finset.card_le_card_of_injOn blk hmaps hinj
    omega
  obtain ⟨s, hs, hnone⟩ := hex
  -- Execute `single_route_or_blocked` on this `s` — wait, just run `traced_simultaneous_rotate` on `{s}`
  -- since `lastOf s` is the EXACT SAME trace!
  obtain ⟨_, _, R, C, hRvalid, _, hlen_sum, hC_le, hedge_eq, hend_eq⟩ :=
    traced_simultaneous_rotate hP x {s} (fun t ht => by rw [mem_singleton.mp ht]; exact hL s hs)
  have hC0 : C = [] := List.eq_nil_of_length_eq_zero (by simp at hC_le; omega)
  subst hC0
  have hRlen : R.length = P.length := by simpa using hlen_sum
  simp only [List.flatMap_nil, Multiset.coe_nil, add_zero, Finset.sum_singleton,
    List.length_nil, mul_zero, Multiset.replicate_zero] at hedge_eq hend_eq
  rw [hnone] at hedge_eq hend_eq
  simp only [add_zero] at hedge_eq
  set a := occVertex hP2 s
  have hne : a ≠ x := (hL s hs).1
  have hnadj : ¬ F.Adj x a := (hL s hs).2
  have hxa_not : s(x, a) ∉ P.flatMap steps := by rw [hP.2.2, mem_edgeSet]; exact hnadj
  have hR_nd : (R.flatMap steps).Nodup := by
    have hrhs : (↑(P.flatMap steps) + ({s(x, a)} : Multiset (Sym2 V))).Nodup := by
      rw [add_comm, Multiset.singleton_add, Multiset.nodup_cons]
      exact ⟨by simpa using hxa_not, Multiset.coe_nodup.mpr hP.2.1⟩
    exact Multiset.coe_nodup.mp (hedge_eq ▸ hrhs)
  have hR_acc : Accounts (addEdges F {s(x, a)}) (R.flatMap steps) := by
    refine ⟨hR_nd, fun e => ?_⟩
    have hmem := iff_of_eq (congrArg (e ∈ ·) hedge_eq)
    simp only [Multiset.mem_coe, Multiset.mem_add, Multiset.mem_singleton, hP.2.2] at hmem
    rw [hmem]
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    simp only [mem_edgeSet, addEdges, Set.mem_singleton_iff]
    constructor
    · rintro (hF | hEq)
      · exact Or.inl hF
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨hne.symm, rfl⟩
        · exact Or.inr ⟨hne, Sym2.eq_swap⟩
    · rintro (hF | ⟨_, hEq⟩)
      · exact Or.inl hF
      · exact Or.inr hEq
  refine ⟨s, hs, R, ⟨fun q hq => ⟨(hRvalid q hq).1, (hRvalid q hq).2, fun e he =>
    (hR_acc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩, hR_acc⟩, hRlen, fun v => ?_⟩
  have hc := congrArg (Multiset.count v) hend_eq
  simp only [Multiset.count_add, Multiset.coe_count, Multiset.count_singleton] at hc
  simpa only [ends, eq_comm] using hc

end Rotations

/-! ## Section 5: Zero-Cost Triple Restoration (`triple`) -/

section Triple

variable {V : Type*} [Fintype V]

/-- Precondition for zero-cost triple restoration (`BOUND_33_50_COMPLETE.md` §2.2). -/
def TripleReady (G : SimpleGraph V) (x : V) (Z : Finset V) : Prop :=
  0 < (nbr G x).card ∧ (nbr G x).card % 2 = 0 ∧
  Z.card = 3 ∧ Z ⊆ nbr G x ∧
  (∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0) ∧
  (∀ y ∈ nbr G x, y ∉ Z → (nbr G y).card % 2 = 1) ∧
  (Z.filter fun z => 3 < ((nbr G z).filter fun w => 0 < (nbr G w).card ∧ (nbr G w).card % 2 = 0).card).card ≤ 1

/-- Helper: adding a single missing edge `s(x, a)` changes `nbr` only at `x` and `a`. -/
lemma card_nbr_addEdge {F : SimpleGraph V} {x a : V} (hne : x ≠ a) (hnadj : ¬ F.Adj x a) (v : V) :
    (nbr (addEdges F {s(x, a)}) v).card =
      (nbr F v).card + (if v = x ∨ v = a then 1 else 0) := by
  by_cases hvx : v = x
  · subst hvx
    have heq : nbr (addEdges F {s(v, a)}) v = insert a (nbr F v) := by
      ext y; simp only [mem_nbr, mem_insert, addEdges, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro (hF | ⟨hvy, ⟨_, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact Or.inr hF
        · exact Or.inl rfl
        · exact (hvy rfl).elim
      · rintro (rfl | hF)
        · exact Or.inr ⟨hne, Or.inl ⟨trivial, rfl⟩⟩
        · exact Or.inl hF
    rw [heq, card_insert_of_notMem (by simp [mem_nbr, hnadj])]; simp
  · by_cases hva : v = a
    · subst hva
      have heq : nbr (addEdges F {s(x, v)}) v = insert x (nbr F v) := by
        ext y; simp only [mem_nbr, mem_insert, addEdges, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro (hF | ⟨hvy, ⟨rfl, rfl⟩ | ⟨_, rfl⟩⟩)
          · exact Or.inr hF
          · exact (hvy rfl).elim
          · exact Or.inl rfl
        · rintro (rfl | hF)
          · exact Or.inr ⟨hne.symm, Or.inr ⟨trivial, rfl⟩⟩
          · exact Or.inl hF
      have hnadj' : ¬ F.Adj v x := fun h => hnadj h.symm
      rw [heq, card_insert_of_notMem (by simp [mem_nbr, hnadj'])]; simp
    · have heq : nbr (addEdges F {s(x, a)}) v = nbr F v := by
        ext y; simp only [mem_nbr, addEdges, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro (hF | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩)
          · exact hF
          · exact (hvx h1).elim
          · exact (hva h2).elim
        · exact Or.inl
      rw [heq]; simp [hvx, hva]

/-- Helper: exact degree change under `deleteStar G x Z` when `Z ⊆ nbr G x`. -/
lemma card_nbr_deleteStar {G : SimpleGraph V} {x : V} {Z : Finset V} (hZ : Z ⊆ nbr G x) (v : V) :
    (nbr (deleteStar G x Z) v).card =
      if v = x then (nbr G x).card - Z.card
      else if v ∈ Z then (nbr G v).card - 1
      else (nbr G v).card := by
  have hxZ : x ∉ Z := fun hx => (mem_nbr G).mp (hZ hx) |>.ne rfl
  by_cases hvx : v = x
  · subst hvx
    have heq : nbr (deleteStar G v Z) v = nbr G v \ Z := by
      ext y; simp only [mem_nbr, mem_sdiff, deleteStar, deleteEdges]
      constructor
      · rintro ⟨hG, hnot⟩
        refine ⟨hG, fun hyZ => hnot ⟨y, hyZ, rfl⟩⟩
      · rintro ⟨hG, hyZ⟩
        refine ⟨hG, ?_⟩
        rintro ⟨z, hz, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hyZ hz
        · exact hxZ hz
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hZ]; simp
  · by_cases hvZ : v ∈ Z
    · have hvG : G.Adj x v := (mem_nbr G).mp (hZ hvZ)
      have heq : nbr (deleteStar G x Z) v = (nbr G v).erase x := by
        ext y; simp only [mem_nbr, mem_erase, deleteStar, deleteEdges]
        constructor
        · rintro ⟨hG, hnot⟩
          exact ⟨fun hyx => hnot ⟨v, hvZ, hyx ▸ Sym2.eq_swap⟩, hG⟩
        · rintro ⟨hyx, hG⟩
          refine ⟨hG, ?_⟩
          rintro ⟨z, _, hEq⟩
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨hvx', _⟩ | ⟨_, hyx'⟩
          · exact hvx hvx'
          · exact hyx hyx'
      rw [heq, Finset.card_erase_of_mem ((mem_nbr G).mpr hvG.symm), if_neg hvx, if_pos hvZ]
    · have heq : nbr (deleteStar G x Z) v = nbr G v := by
        ext y; simp only [mem_nbr, deleteStar, deleteEdges]
        constructor
        · exact fun h => h.1
        · intro hG; refine ⟨hG, ?_⟩
          rintro ⟨z, hz, hEq⟩
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨hvx', _⟩ | ⟨hvz', _⟩
          · exact hvx hvx'
          · exact hvZ (hvz' ▸ hz)
      rw [heq, if_neg hvx, if_neg hvZ]

/-- **Triple Theorem (`BOUND_33_50_COMPLETE.md` §2.2):**
    Deleting the three star edges `xZ` of a `TripleReady G x Z` centre can ALWAYS be restored
    with ZERO extra paths (`Lift (deleteStar G x Z) G 0`)! -/
theorem triple {G : SimpleGraph V} {x : V} {Z : Finset V} (hT : TripleReady G x Z) :
    Lift (deleteStar G x Z) G 0 := by
  obtain ⟨hxpos, hxeven, hZ3, hZsub, hZeven, hXodd, hExc⟩ := hT
  have hxZ : x ∉ Z := fun hx => ((mem_nbr G).mp (hZsub hx)).ne rfl
  -- Order `Z = {z1, z2, z3}` so that any exceptional vertex (`> 3` even neighbours in `G`) is `z1`!
  let badZ := Z.filter fun z =>
    3 < ((nbr G z).filter fun w => 0 < (nbr G w).card ∧ (nbr G w).card % 2 = 0).card
  have hex_z1 : ∃ z1 ∈ Z, ∀ z ∈ Z, z ≠ z1 → z ∉ badZ := by
    by_cases hbe : badZ.Nonempty
    · obtain ⟨z1, hz1⟩ := hbe
      refine ⟨z1, (mem_filter.mp hz1).1, fun z _ hne hzb => ?_⟩
      have hpair : ({z1, z} : Finset V) ⊆ badZ := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have h2 : 2 ≤ badZ.card := by
        calc 2 = ({z1, z} : Finset V).card := (card_pair hne.symm).symm
          _ ≤ badZ.card := card_le_card hpair
      have hle1 : badZ.card ≤ 1 := hExc
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hbe
      obtain ⟨z1, hz1⟩ := card_pos.mp (by omega : 0 < Z.card)
      exact ⟨z1, hz1, fun z _ _ hzb => by rw [hbe] at hzb; simp at hzb⟩
  obtain ⟨z1, hz1Z, hz1_exc⟩ := hex_z1
  have hZ_rem2 : (Z.erase z1).card = 2 := by rw [card_erase_of_mem hz1Z, hZ3]
  obtain ⟨z2, z3, hz23_ne, hZ_pair⟩ := Finset.card_eq_two.mp hZ_rem2
  have hz2Z : z2 ∈ Z := mem_of_mem_erase (hZ_pair ▸ mem_insert_self z2 {z3})
  have hz3Z : z3 ∈ Z := mem_of_mem_erase (hZ_pair ▸ mem_insert_of_mem (mem_singleton_self z3))
  have hz21 : z2 ≠ z1 := (mem_erase.mp (hZ_pair ▸ mem_insert_self z2 {z3})).1
  have hz31 : z3 ≠ z1 := (mem_erase.mp (hZ_pair ▸ mem_insert_of_mem (mem_singleton_self z3))).1
  have hZ_eq : Z = {z1, z2, z3} := by
    ext w
    by_cases hw1 : w = z1
    · subst hw1; simp [hz1Z]
    · simp only [mem_insert, mem_singleton, hw1, false_or]
      have : w ∈ Z.erase z1 ↔ w ∈ ({z2, z3} : Finset V) := by rw [hZ_pair]
      simpa [mem_erase, hw1] using this
  have hxz1 : x ≠ z1 := fun h => hxZ (h ▸ hz1Z)
  have hxz2 : x ≠ z2 := fun h => hxZ (h ▸ hz2Z)
  have hxz3 : x ≠ z3 := fun h => hxZ (h ▸ hz3Z)
  -- Start from ANY `PathDecomposition H0 P0` where `H0 = deleteStar G x Z`.
  intro P0 hP0
  let H0 := deleteStar G x Z
  have hP0_2 : ∀ p ∈ P0, 2 ≤ p.length := fun p hp => (hP0.1 p hp).1
  have hH0_nadj : ∀ z ∈ Z, ¬ H0.Adj x z := fun z hz h => h.2 ⟨z, hz, rfl⟩
  have hH0_x_odd : (nbr H0 x).card % 2 = 1 := by
    rw [card_nbr_deleteStar hZsub x, if_pos rfl]
    have h3le : 3 ≤ (nbr G x).card := hZ3 ▸ card_le_card hZsub
    omega
  have hH0_Z_odd : ∀ z ∈ Z, (nbr H0 z).card % 2 = 1 := by
    intro z hz
    rw [card_nbr_deleteStar hZsub z, if_neg (fun h : z = x => hxZ (h ▸ hz)), if_pos hz]
    have := hZeven z hz; omega
  have hH0_nbrx_odd : ∀ y ∈ nbr H0 x, (nbr H0 y).card % 2 = 1 := by
    intro y hy
    have hGy : G.Adj x y := ((mem_nbr H0).mp hy).1
    have hyZ : y ∉ Z := fun hy' => ((mem_nbr H0).mp hy).2 ⟨y, hy', rfl⟩
    rw [card_nbr_deleteStar hZsub y, if_neg hGy.ne.symm, if_neg hyZ]
    exact hXodd y ((mem_nbr G).mpr hGy) hyZ
  -- **Step 1: Restore `s(x, z1)` via `one` at `x` (`Miss H0 P0 x = ∅`, 1 start at `z1`)!**
  have hz1_pos : 0 < ends P0 z1 := odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H0 P0).mp hP0) (hH0_Z_odd z1 hz1Z)
  let s1 := canonOcc hP0_2 z1 hz1_pos
  have hMiss0 : (Miss H0 P0 x).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    have h1 := (mem_filter.mp hy).1
    have h2 := (mem_filter.mp hy).2
    have hpos := odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H0 P0).mp hP0) (hH0_nbrx_odd y h1)
    omega
  obtain ⟨_, hs1_mem, P1, hP1_raw, hP1_len, htr1⟩ := one hP0 {s1}
    (fun s hs => by
      rw [mem_singleton.mp hs, occVertex_canonOcc]
      exact ⟨hxz1.symm, hH0_nadj z1 hz1Z⟩)
    (by change (Miss H0 P0 x).card < ({s1} : Finset (EndOcc P0)).card; simp [hMiss0])
  rw [mem_singleton.mp hs1_mem, occVertex_canonOcc] at hP1_raw htr1
  let H1 := addEdges H0 {s(x, z1)}
  have hP1 : PathDecomposition H1 P1 := hP1_raw
  have hP1_2 : ∀ p ∈ P1, 2 ≤ p.length := fun p hp => (hP1.1 p hp).1
  -- **Step 2: Restore one of `{s(x, z2), s(x, z3)}` via `one` at `x` (`(Miss H1 P1 x).card ≤ 1 < 2`)!**
  have hH1_nadj2 : ¬ H1.Adj x z2 := by
    rintro (h0 | ⟨_, hEq⟩)
    · exact hH0_nadj z2 hz2Z h0
    · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hz21 h
      · exact hxz1 h
  have hH1_nadj3 : ¬ H1.Adj x z3 := by
    rintro (h0 | ⟨_, hEq⟩)
    · exact hH0_nadj z3 hz3Z h0
    · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hz31 h
      · exact hxz1 h
  have hz2_pos1 : 0 < ends P1 z2 := by
    have h0 := odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H0 P0).mp hP0) (hH0_Z_odd z2 hz2Z)
    have ht := htr1 z2; simp [hz21, hxz2.symm] at ht; omega
  have hz3_pos1 : 0 < ends P1 z3 := by
    have h0 := odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H0 P0).mp hP0) (hH0_Z_odd z3 hz3Z)
    have ht := htr1 z3; simp [hz31, hxz3.symm] at ht; omega
  let s2 := canonOcc hP1_2 z2 hz2_pos1
  let s3 := canonOcc hP1_2 z3 hz3_pos1
  have hs23_ne : s2 ≠ s3 := fun hEq => hz23_ne (by
    calc z2 = occVertex hP1_2 s2 := (occVertex_canonOcc hP1_2 z2 hz2_pos1).symm
      _ = occVertex hP1_2 s3 := by rw [hEq]
      _ = z3 := occVertex_canonOcc hP1_2 z3 hz3_pos1)
  have hMiss1 : (Miss H1 P1 x).card ≤ 1 := by
    have hsub : Miss H1 P1 x ⊆ {z1} := by
      intro y hy
      obtain ⟨hy_nbr, hy_end0⟩ := mem_filter.mp hy
      have hy_adj : H1.Adj x y := (mem_nbr H1).mp hy_nbr
      rcases hy_adj with h0 | ⟨_, hEq⟩
      · have hpos0 := odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H0 P0).mp hP0)
          (hH0_nbrx_odd y ((mem_nbr H0).mpr h0))
        have hyz1 : y ≠ z1 := fun h => hH0_nadj z1 hz1Z (h ▸ h0)
        have ht := htr1 y; simp [hyz1, h0.ne.symm] at ht; omega
      · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, hy1⟩ | ⟨h, _⟩
        · exact hy1 ▸ mem_singleton_self z1
        · exact (hxz1 h).elim
    exact (card_le_card hsub).trans (by simp)
  obtain ⟨sc, hsc_mem, P2, hP2_raw, hP2_len, htr2⟩ := one hP1 {s2, s3}
    (fun s hs => by
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · rw [occVertex_canonOcc]; exact ⟨hxz2.symm, hH1_nadj2⟩
      · rw [occVertex_canonOcc]; exact ⟨hxz3.symm, hH1_nadj3⟩)
    (by rw [card_pair hs23_ne]; omega)
  -- Name `za` = restored leaf (`z2` or `z3`), `zb` = remaining leaf (`z3` or `z2`)!
  have hchoice : ∃ za zb : V,
      ((za = z2 ∧ zb = z3) ∨ (za = z3 ∧ zb = z2)) ∧
      occVertex hP1_2 sc = za := by
    simp only [mem_insert, mem_singleton] at hsc_mem
    rcases hsc_mem with rfl | rfl
    · exact ⟨z2, z3, Or.inl ⟨rfl, rfl⟩, occVertex_canonOcc hP1_2 z2 hz2_pos1⟩
    · exact ⟨z3, z2, Or.inr ⟨rfl, rfl⟩, occVertex_canonOcc hP1_2 z3 hz3_pos1⟩
  obtain ⟨za, zb, hzab_cases, hsc_eq⟩ := hchoice
  rw [hsc_eq] at hP2_raw htr2
  let H2 := addEdges H1 {s(x, za)}
  have hP2 : PathDecomposition H2 P2 := hP2_raw
  have hP2_2 : ∀ p ∈ P2, 2 ≤ p.length := fun p hp => (hP2.1 p hp).1
  have hzbZ : zb ∈ Z := by rcases hzab_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hzb_ne1 : zb ≠ z1 := by rcases hzab_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hzb_nea : zb ≠ za := by rcases hzab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hz23_ne.symm; exact hz23_ne
  have hxzb : x ≠ zb := fun h => hxZ (h ▸ hzbZ)
  have hxza : x ≠ za := by rcases hzab_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hH2_nadj_b : ¬ H2.Adj zb x := by
    intro h; have h' := h.symm
    rcases h' with (h0 | ⟨_, hEq⟩) | ⟨_, hEq⟩
    · exact hH0_nadj zb hzbZ h0
    · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h1⟩ | ⟨h1, _⟩
      · exact hzb_ne1 h1
      · exact hxz1 h1
    · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h1⟩ | ⟨h1, _⟩
      · exact hzb_nea h1
      · exact hxza h1
  -- **Step 3: Restore `s(zb, x)` via `one` centred at `zb` with `≥ 3` occurrences at `x`!**
  have hx_ends2 : 3 ≤ ends P2 x := by
    have hx0 : 1 ≤ ends P0 x := odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H0 P0).mp hP0) hH0_x_odd
    have ht1 := htr1 x; simp [hxz1] at ht1
    have ht2 := htr2 x; simp [hxza] at ht2
    omega
  let Lx : Finset (EndOcc P2) := Finset.univ.filter fun o => occVertex hP2_2 o = x
  have hLx_card : 3 ≤ Lx.card := by rwa [← ends_eq_card_occ hP2_2 x]
  -- Bound `(Miss H2 P2 zb).card ≤ 2`!
  -- Any `w ∈ Miss H2 P2 zb` has `H2.Adj zb w` (hence `G.Adj zb w`, `w ≠ x`) AND `ends P2 w = 0`,
  -- so `deg_{H2}(w)` is EVEN! Since `H2 = G - {s(x, zb)}`, for every `w ≠ x, zb`, `deg_{H2}(w) = deg_G(w)`!
  -- Thus `w` is an EVEN neighbour of `zb` in `G` OTHER than `x`! Since `zb ∉ badZ`, there are `≤ 2` such `w`!
  have hH2_eq_del : H2 = deleteEdges G {s(x, zb)} := by
    ext u v
    simp only [H2, H1, H0, addEdges, deleteStar, deleteEdges, Set.mem_singleton_iff]
    have hZ_mem : ∀ z, z ∈ Z ↔ z = z1 ∨ z = za ∨ z = zb := fun z => by
      rw [hZ_eq]; rcases hzab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [or_comm]
    have hG_z1 : G.Adj x z1 := (mem_nbr G).mp (hZsub hz1Z)
    have hG_za : G.Adj x za := (mem_nbr G).mp (hZsub (by rcases hzab_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption))
    constructor
    · rintro ((⟨hG, hnotZ⟩ | ⟨_, hEq⟩) | ⟨_, hEq⟩)
      · exact ⟨hG, fun hEq => hnotZ ⟨zb, hzbZ, hEq⟩⟩
      · have hG : G.Adj u v := by
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hG_z1
          · exact hG_z1.symm
        refine ⟨hG, fun hEq2 => ?_⟩
        have h12 : s(x, z1) = s(x, zb) := hEq.symm.trans hEq2
        rw [Sym2.eq_iff] at h12
        rcases h12 with ⟨_, h⟩ | ⟨h, _⟩
        · exact hzb_ne1 h.symm
        · exact hxzb h
      · have hG : G.Adj u v := by
          rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hG_za
          · exact hG_za.symm
        refine ⟨hG, fun hEq2 => ?_⟩
        have h12 : s(x, za) = s(x, zb) := hEq.symm.trans hEq2
        rw [Sym2.eq_iff] at h12
        rcases h12 with ⟨_, h⟩ | ⟨h, _⟩
        · exact hzb_nea h.symm
        · exact hxzb h
    · rintro ⟨hG, hne_b⟩
      by_cases h1 : s(u, v) = s(x, z1)
      · exact Or.inl (Or.inr ⟨hG.ne, h1⟩)
      · by_cases h2 : s(u, v) = s(x, za)
        · exact Or.inr ⟨hG.ne, h2⟩
        · left; left; refine ⟨hG, ?_⟩
          rintro ⟨z, hz, hEq⟩
          rcases (hZ_mem z).mp hz with rfl | rfl | rfl
          · exact h1 hEq
          · exact h2 hEq
          · exact hne_b hEq
  have hMiss2 : (Miss H2 P2 zb).card ≤ 2 := by
    let evZ := (nbr G zb).filter fun w => 0 < (nbr G w).card ∧ (nbr G w).card % 2 = 0
    have hnotbad : zb ∉ badZ := hz1_exc zb hzbZ hzb_ne1
    have hev_le3 : evZ.card ≤ 3 := by
      simp only [badZ, mem_filter, not_and, not_lt] at hnotbad
      exact hnotbad hzbZ
    have hx_in_ev : x ∈ evZ := mem_filter.mpr ⟨(mem_nbr G).mpr ((mem_nbr G).mp (hZsub hzbZ)).symm, hxpos, hxeven⟩
    have hsub : Miss H2 P2 zb ⊆ evZ.erase x := by
      intro w hw
      obtain ⟨hw_nbr, hw_end0⟩ := mem_filter.mp hw
      have hH2_adj : H2.Adj zb w := (mem_nbr H2).mp hw_nbr
      have hwx : w ≠ x := fun h => hH2_nadj_b (h ▸ hH2_adj)
      have hG_adj : G.Adj zb w := by rw [hH2_eq_del] at hH2_adj; exact hH2_adj.1
      -- `deg_{H2} w` is EVEN since `ends P2 w = 0`!
      have hdeg2_even : (nbr H2 w).card % 2 = 0 := by
        have hm := mixed_degree_eq ((pathDecomposition_iff_mixed_nil H2 P2).mp hP2) w
        rw [hw_end0] at hm; omega
      -- Since `w ≠ x` and `w ≠ zb`, `nbr H2 w = nbr G w`!
      have hnbr_eq : nbr H2 w = nbr G w := by
        ext u; rw [mem_nbr, mem_nbr, hH2_eq_del, deleteEdges]
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, and_iff_left_iff_imp]
        intro _; rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact hwx h1
        · exact hG_adj.ne.symm h2
      rw [hnbr_eq] at hdeg2_even
      have hw_pos : 0 < (nbr G w).card := Finset.card_pos.mpr ⟨zb, (mem_nbr G).mpr hG_adj.symm⟩
      exact mem_erase.mpr ⟨hwx, mem_filter.mpr ⟨(mem_nbr G).mpr hG_adj, hw_pos, hdeg2_even⟩⟩
    calc (Miss H2 P2 zb).card ≤ (evZ.erase x).card := card_le_card hsub
      _ = evZ.card - 1 := card_erase_of_mem hx_in_ev
      _ ≤ 2 := by omega
  obtain ⟨s_fin, hs_fin, P3, hP3_raw, hP3_len, _⟩ := one hP2 Lx
    (fun s hs => by
      have hsv : occVertex hP2_2 s = x := (mem_filter.mp hs).2
      rw [hsv]; exact ⟨hxzb, hH2_nadj_b⟩)
    (by omega)
  have hsv_fin : occVertex hP2_2 s_fin = x := (mem_filter.mp hs_fin).2
  rw [hsv_fin] at hP3_raw
  -- Finally `addEdges H2 {s(zb, x)} = G`!
  have hG_eq : addEdges H2 {s(zb, x)} = G := by
    ext u v
    rw [hH2_eq_del]
    simp only [addEdges, deleteEdges, Set.mem_singleton_iff]
    have hG_xb : G.Adj zb x := ((mem_nbr G).mp (hZsub hzbZ)).symm
    constructor
    · rintro (⟨hG, _⟩ | ⟨_, hEq⟩)
      · exact hG
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hG_xb
        · exact hG_xb.symm
    · intro hG
      by_cases hEq : s(u, v) = s(x, zb)
      · exact Or.inr ⟨hG.ne, hEq.trans Sym2.eq_swap⟩
      · exact Or.inl ⟨hG, hEq⟩
  rw [hG_eq] at hP3_raw
  exact ⟨P3, hP3_raw, by omega⟩

end Triple

end
end Gallai
