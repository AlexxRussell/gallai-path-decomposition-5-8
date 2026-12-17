import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Tauto

/-!
# GallaiBridge: Core Primitives, Bag Accounting, Components, and Official Walk Bridge

Foundation module for the zero-computer formalization of
`200 * pn(G) + 25 * o(G) ≤ 132 * n(G) + 4 * t(G)` and `pn(G) ≤ ⌊33n / 50⌋`.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Pure List & Multiset Edge-Step Primitives -/

section ListSteps

variable {V W : Type*}

lemma sym2_exists_eq (e : Sym2 V) : ∃ u v : V, e = s(u, v) :=
  Sym2.ind (fun u v => ⟨u, v, rfl⟩) e

/-- Unordered edges along a vertex list. -/
def steps (p : List V) : List (Sym2 V) :=
  (p.zip p.tail).map fun xy => s(xy.1, xy.2)

/-- Unordered edges around a cyclic vertex list (including the closing edge). -/
def cycleSteps (c : List V) : List (Sym2 V) :=
  steps (c ++ c.take 1)

/-- Multiset of all edges across a list of cycles. -/
def cyclesBag (C : List (List V)) : Multiset (Sym2 V) :=
  ↑(C.flatMap cycleSteps)

/-- Combined edge multiset of a working path `p` and cycle family `C`. -/
def bag (p : List V) (C : List (List V)) : Multiset (Sym2 V) :=
  (↑(steps p) : Multiset (Sym2 V)) + cyclesBag C

@[simp] lemma steps_nil : steps ([] : List V) = [] := rfl
@[simp] lemma steps_singleton (x : V) : steps [x] = [] := rfl
@[simp] lemma steps_cons_cons (x y : V) (t : List V) :
    steps (x :: y :: t) = s(x, y) :: steps (y :: t) := rfl

lemma steps_length (p : List V) : (steps p).length = p.length - 1 := by
  cases p with
  | nil => rfl
  | cons x t =>
    induction t generalizing x with
    | nil => rfl
    | cons y r ih =>
      simp only [steps_cons_cons, List.length_cons]
      have h := ih y
      simp only [List.length_cons] at h
      omega

lemma steps_append_cons (p : List V) (x : V) (q : List V) :
    steps (p ++ x :: q) = steps (p ++ [x]) ++ steps (x :: q) := by
  induction p with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      simp only [List.cons_append, steps_cons_cons]
      exact congrArg (s(a, b) :: ·) ih

lemma steps_append_of_ne_nil {p q : List V} (hp : p ≠ []) (hq : q ≠ []) :
    steps (p ++ q) = steps p ++ s(p.getLast hp, q.head hq) :: steps q := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      cases q with
      | nil => exact (hq rfl).elim
      | cons b r => simp
    | cons b r =>
      have ht : b :: r ≠ [] := List.cons_ne_nil _ _
      simp only [List.cons_append, steps_cons_cons, List.getLast_cons ht]
      exact congrArg (s(a, b) :: ·) (ih ht)

lemma steps_snoc {p : List V} (hp : p ≠ []) (x : V) :
    steps (p ++ [x]) = steps p ++ [s(p.getLast hp, x)] := by
  simpa using steps_append_of_ne_nil hp (List.cons_ne_nil x [])

lemma steps_reverse (p : List V) : steps p.reverse = (steps p).reverse := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      have hne : (b :: r).reverse ≠ [] := by simp
      rw [List.reverse_cons, steps_snoc hne a, ih]
      have hlast : (b :: r).reverse.getLast hne = b := by
        rw [List.getLast_reverse]; rfl
      rw [hlast, steps_cons_cons, List.reverse_cons, Sym2.eq_swap]

lemma steps_reverse_multiset (p : List V) :
    (↑(steps p.reverse) : Multiset (Sym2 V)) = ↑(steps p) := by
  rw [steps_reverse, Multiset.coe_reverse]

lemma map_steps (f : V → W) (p : List V) :
    steps (p.map f) = (steps p).map (Sym2.map f) := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b r =>
      simp only [List.map_cons, steps_cons_cons] at ih ⊢
      rw [ih]; rfl

lemma mem_of_mem_steps {p : List V} {u v : V} (h : s(u, v) ∈ steps p) :
    u ∈ p ∧ v ∈ p := by
  induction p with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b r =>
      rw [steps_cons_cons, List.mem_cons] at h
      rcases h with heq | htail
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · obtain ⟨hu, hv⟩ := ih htail
        exact ⟨List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hv⟩

lemma mem_left_of_mem_steps {p : List V} {x : V} {e : Sym2 V} (he : e ∈ steps p) (hx : x ∈ e) :
    x ∈ p := by
  rcases sym2_exists_eq e with ⟨u, v, rfl⟩
  obtain ⟨hu, hv⟩ := mem_of_mem_steps he
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

lemma ne_of_mem_steps_nodup {p : List V} (hnd : p.Nodup) {u v : V} (h : s(u, v) ∈ steps p) :
    u ≠ v := by
  induction p with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b r =>
      obtain ⟨ha, hndt⟩ := List.nodup_cons.mp hnd
      rw [steps_cons_cons, List.mem_cons] at h
      rcases h with heq | htail
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro heq; subst heq; exact ha List.mem_cons_self
        · intro heq; subst heq; exact ha List.mem_cons_self
      · exact ih hndt htail

lemma steps_nodup_of_nodup {p : List V} (hnd : p.Nodup) : (steps p).Nodup := by
  induction p with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      obtain ⟨ha, hndt⟩ := List.nodup_cons.mp hnd
      rw [steps_cons_cons, List.nodup_cons]
      refine ⟨fun hmem => ha (mem_of_mem_steps hmem).1, ih hndt⟩

lemma mem_of_mem_cycleSteps {c : List V} {u v : V} (h : s(u, v) ∈ cycleSteps c) :
    u ∈ c ∧ v ∈ c := by
  obtain ⟨hu, hv⟩ := mem_of_mem_steps h
  have hsub : ∀ x ∈ c ++ c.take 1, x ∈ c := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact h1
    · exact List.mem_of_mem_take h2
  exact ⟨hsub u hu, hsub v hv⟩

lemma cycleSteps_eq_snoc {c : List V} (hc : c ≠ []) :
    cycleSteps c = steps c ++ [s(c.getLast hc, c.head hc)] := by
  cases c with
  | nil => exact (hc rfl).elim
  | cons a t =>
    simp only [cycleSteps, List.take_succ_cons, List.take_zero, List.head_cons]
    exact steps_snoc (List.cons_ne_nil a t) a

lemma cycleSteps_nodup_of_nodup {c : List V} (hlen : 3 ≤ c.length) (hnd : c.Nodup) :
    (cycleSteps c).Nodup := by
  have hc : c ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  rw [cycleSteps_eq_snoc hc, List.nodup_append]
  refine ⟨steps_nodup_of_nodup hnd, List.nodup_singleton _, ?_⟩
  intro e he e' he' hEq; subst hEq
  rw [List.mem_singleton.mp he'] at he
  cases c with
  | nil => exact (hc rfl).elim
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      cases r with
      | nil => simp at hlen
      | cons d s =>
        simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b (d :: s))] at he
        set z := (b :: d :: s).getLast (List.cons_ne_nil b (d :: s))
        obtain ⟨ha_not, hnd1⟩ := List.nodup_cons.mp hnd
        rw [steps_cons_cons, List.mem_cons] at he
        rcases he with heq | htail
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hz, _⟩ | ⟨hz, _⟩
          · exact ha_not (hz ▸ List.getLast_mem (List.cons_ne_nil b (d :: s)))
          · obtain ⟨hb_not, _⟩ := List.nodup_cons.mp hnd1
            have hz_in : z ∈ d :: s := by
              rw [show z = (d :: s).getLast (List.cons_ne_nil d s) from List.getLast_cons (List.cons_ne_nil d s)]
              exact List.getLast_mem (List.cons_ne_nil d s)
            exact hb_not (hz ▸ hz_in)
        · exact ha_not (mem_of_mem_steps htail).2

lemma cycleSteps_rotate_multiset (L R : List V) :
    (↑(cycleSteps (R ++ L)) : Multiset (Sym2 V)) = ↑(cycleSteps (L ++ R)) := by
  by_cases hL : L = []
  · subst hL; simp
  · by_cases hR : R = []
    · subst hR; simp
    · have hLR : L ++ R ≠ [] := List.append_ne_nil_of_left_ne_nil hL R
      have hRL : R ++ L ≠ [] := List.append_ne_nil_of_left_ne_nil hR L
      rw [cycleSteps_eq_snoc hRL, cycleSteps_eq_snoc hLR]
      rw [steps_append_of_ne_nil hR hL, steps_append_of_ne_nil hL hR]
      rw [List.head_append_of_ne_nil hR, List.getLast_append_of_ne_nil _ hL]
      rw [List.head_append_of_ne_nil hL, List.getLast_append_of_ne_nil _ hR]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil,
        Multiset.add_cons, Multiset.add_zero]
      rw [Multiset.cons_swap]
      ac_rfl

lemma cycleSteps_reverse_multiset (c : List V) :
    (↑(cycleSteps c.reverse) : Multiset (Sym2 V)) = ↑(cycleSteps c) := by
  by_cases hc : c = []
  · subst hc; simp [cycleSteps]
  · have hcr : c.reverse ≠ [] := by simpa using hc
    rw [cycleSteps_eq_snoc hcr, cycleSteps_eq_snoc hc, steps_reverse]
    rw [List.getLast_reverse, List.head_reverse, Sym2.eq_swap]
    simp only [← Multiset.coe_add, Multiset.coe_reverse]

/-- Split a `Nodup` list at any member `x ∈ p` into `L ++ x :: R`. -/
lemma split_at_mem {p : List V} (hnd : p.Nodup) {x : V} (hx : x ∈ p) :
    ∃ L R : List V, p = L ++ x :: R ∧ x ∉ L ∧ x ∉ R ∧ L.Nodup ∧ R.Nodup ∧
      (∀ z ∈ L, z ∉ R) := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hx
  rw [List.nodup_append] at hnd
  obtain ⟨hL, hR', hdisj⟩ := hnd
  obtain ⟨hxR, hR⟩ := List.nodup_cons.mp hR'
  refine ⟨L, R, rfl, fun hxL => hdisj x hxL x List.mem_cons_self rfl, hxR, hL, hR,
    fun z hzL hzR => hdisj z hzL z (List.mem_cons_of_mem x hzR) rfl⟩

/-- Rotate a `Nodup` cycle `c` of length `≥ 3` so that `x ∈ c` is the head: `c' = x :: y :: R ++ [z]`. -/
lemma cycle_rotate_to_head {c : List V} (hlen : 3 ≤ c.length) (hnd : c.Nodup)
    {x : V} (hx : x ∈ c) :
    ∃ (c' : List V) (y z : V) (R : List V),
      c' = x :: y :: R ++ [z] ∧
      c'.length = c.length ∧ c'.Nodup ∧ (∀ w, w ∈ c' ↔ w ∈ c) ∧
      (↑(cycleSteps c') : Multiset (Sym2 V)) = ↑(cycleSteps c) := by
  obtain ⟨L, R0, rfl, _, _, _, _, _⟩ := split_at_mem hnd hx
  let c' := (x :: R0) ++ L
  have hlen' : c'.length = (L ++ x :: R0).length := by simp [c']; omega
  have hperm : c'.Perm (L ++ x :: R0) := List.perm_append_comm
  have hnd' : c'.Nodup := hperm.nodup_iff.mpr hnd
  have hmem' : ∀ w, w ∈ c' ↔ w ∈ L ++ x :: R0 := fun w => hperm.mem_iff
  have hbag' : (↑(cycleSteps c') : Multiset (Sym2 V)) = ↑(cycleSteps (L ++ x :: R0)) :=
    cycleSteps_rotate_multiset L (x :: R0)
  -- Since `c' = x :: (R0 ++ L)` has length `≥ 3`, `R0 ++ L` has length `≥ 2`, so split off first and last!
  have htail_len : 2 ≤ (R0 ++ L).length := by
    rw [List.length_append]
    simp only [c', List.length_append, List.length_cons] at hlen' hlen
    omega
  cases hRL : R0 ++ L with
  | nil => rw [hRL] at htail_len; simp at htail_len
  | cons y rest =>
    rw [hRL] at htail_len
    have hrest_ne : rest ≠ [] := by intro h; subst h; simp at htail_len
    let z := rest.getLast hrest_ne
    let R := rest.dropLast
    have hrest_eq : rest = R ++ [z] := (List.dropLast_append_getLast hrest_ne).symm
    refine ⟨c', y, z, R, ?_, hlen', hnd', hmem', hbag'⟩
    change x :: (R0 ++ L) = x :: (y :: R) ++ [z]
    rw [hRL, hrest_eq]; simp

/-- Exact characterization of the two distinct cycle neighbours of `x ∈ c`! -/
lemma cycle_two_nbrs {c : List V} (hlen : 3 ≤ c.length) (hnd : c.Nodup)
    {x : V} (hx : x ∈ c) :
    ∃ y z : V, y ∈ c ∧ z ∈ c ∧ y ≠ z ∧ y ≠ x ∧ z ≠ x ∧
      ∀ w : V, s(x, w) ∈ cycleSteps c ↔ w = y ∨ w = z := by
  obtain ⟨c', y, z, R, hc'eq, hlen', hnd', hmem', hbag'⟩ := cycle_rotate_to_head hlen hnd hx
  have hmem_iff : ∀ e, e ∈ cycleSteps c' ↔ e ∈ cycleSteps c := fun e => by
    have := iff_of_eq (congrArg (e ∈ ·) hbag')
    simpa only [Multiset.mem_coe] using this
  have hc'ne : c' ≠ [] := by rw [hc'eq]; exact List.cons_ne_nil _ _
  have hnd_full : (x :: y :: (R ++ [z])).Nodup := by simpa [hc'eq] using hnd'
  obtain ⟨hx_not, hnd1⟩ := List.nodup_cons.mp hnd_full
  obtain ⟨hy_not, _⟩ := List.nodup_cons.mp hnd1
  have hz_mem_tail : z ∈ R ++ [z] := List.mem_append_right R List.mem_cons_self
  have hy_in : y ∈ c := (hmem' y).mp (by rw [hc'eq]; simp)
  have hz_in : z ∈ c := (hmem' z).mp (by rw [hc'eq]; simp)
  have hyz : y ≠ z := fun h => hy_not (h ▸ hz_mem_tail)
  have hyx : y ≠ x := fun h => hx_not (h ▸ List.mem_cons_self)
  have hzx : z ≠ x := fun h => hx_not (h ▸ List.mem_cons_of_mem y hz_mem_tail)
  refine ⟨y, z, hy_in, hz_in, hyz, hyx, hzx, fun w => ?_⟩
  rw [← hmem_iff, cycleSteps_eq_snoc hc'ne]
  have hhd : c'.head hc'ne = x := by simp [hc'eq]
  have hlst : c'.getLast hc'ne = z := by simp [hc'eq]
  rw [hhd, hlst, List.mem_append, List.mem_singleton]
  have hsteps : steps c' = s(x, y) :: steps (y :: (R ++ [z])) := by simp [hc'eq]
  rw [hsteps, List.mem_cons]
  constructor
  · rintro ((heq | htail) | heq)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact (hyx rfl).elim
    · exact (hx_not (mem_of_mem_steps htail).1).elim
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hxz, _⟩ | ⟨_, hwz⟩
      · exact (hzx hxz.symm).elim
      · exact Or.inr hwz
  · rintro (rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr Sym2.eq_swap

/-- Open a simple cycle `c` at any edge `s(u, v) ∈ cycleSteps c` to obtain `O_c(u, v)` from `u` to `v`! -/
lemma open_cycle_at_edge {c : List V} (hlen : 3 ≤ c.length) (hnd : c.Nodup)
    {u v : V} (hedge : s(u, v) ∈ cycleSteps c) :
    ∃ o : List V, o.length = c.length ∧ o.Nodup ∧ (∀ w, w ∈ o ↔ w ∈ c) ∧
      (∃ hne : o ≠ [], o.head hne = u ∧ o.getLast hne = v) ∧
      (↑(cycleSteps c) : Multiset (Sym2 V)) = s(u, v) ::ₘ ↑(steps o) := by
  have hu : u ∈ c := (mem_of_mem_cycleSteps hedge).1
  obtain ⟨c', y, z, R, hc'eq, hlen', hnd', hmem', hbag'⟩ := cycle_rotate_to_head hlen hnd hu
  have hmem_iff : ∀ e, e ∈ cycleSteps c' ↔ e ∈ cycleSteps c := fun e => by
    have := iff_of_eq (congrArg (e ∈ ·) hbag')
    simpa only [Multiset.mem_coe] using this
  have hc'ne : c' ≠ [] := by rw [hc'eq]; exact List.cons_ne_nil _ _
  have hhd : c'.head hc'ne = u := by simp [hc'eq]
  have hlst : c'.getLast hc'ne = z := by simp [hc'eq]
  have hnd_full : (u :: y :: (R ++ [z])).Nodup := by simpa [hc'eq] using hnd'
  obtain ⟨hu_not, _⟩ := List.nodup_cons.mp hnd_full
  have hsteps : steps c' = s(u, y) :: steps (y :: (R ++ [z])) := by simp [hc'eq]
  have hedge' : s(u, v) ∈ cycleSteps c' := (hmem_iff _).mpr hedge
  rw [cycleSteps_eq_snoc hc'ne, hhd, hlst, hsteps, List.mem_append, List.mem_cons, List.mem_singleton] at hedge'
  rcases hedge' with (heq | htail) | heq
  · -- `s(u, v) = s(u, y)` -> `v = y`, so orient in reverse: `o := u :: z :: R.reverse ++ [y]`, i.e., `(y :: R ++ [z] ++ [u]).reverse`!
    have hvy : v = y := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨huy, rfl⟩
      · rfl
      · exact (hu_not (huy ▸ List.mem_cons_self)).elim
    subst v
    let c'' := (y :: (R ++ [z])) ++ [u]
    have hperm : c''.Perm c' := by
      rw [hc'eq]
      simpa [c'', List.append_assoc] using (List.perm_append_comm (l₁ := [u]) (l₂ := y :: (R ++ [z]))).symm
    have hc''ne : c'' ≠ [] := List.cons_ne_nil _ _
    have hc''bag : (↑(cycleSteps c'') : Multiset (Sym2 V)) = ↑(cycleSteps c') := by
      simpa [c'', hc'eq] using (cycleSteps_rotate_multiset [u] (y :: (R ++ [z])))
    let o := c''.reverse
    have hone : o ≠ [] := List.reverse_ne_nil_iff.mpr hc''ne
    refine ⟨o, by simp [o, hperm.length_eq, hlen'], List.nodup_reverse.mpr (hperm.nodup_iff.mpr hnd'),
      fun w => by simp [o, hperm.mem_iff, hmem'], ⟨hone, ?_, ?_⟩, ?_⟩
    · rw [List.head_reverse]; simp [c'']
    · rw [List.getLast_reverse]; rfl
    · rw [← hbag', ← hc''bag, cycleSteps_eq_snoc hc''ne]
      have h1 : c''.getLast hc''ne = u := by simp [c'']
      have h2 : c''.head hc''ne = y := rfl
      rw [h1, h2, steps_reverse_multiset]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.add_cons, Multiset.add_zero]
  · exact (hu_not (mem_of_mem_steps htail).1).elim
  · -- `s(u, v) = s(z, u)` -> `v = z`, so `o := c'` directly!
    have hvz : v = z := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨huz, rfl⟩ | ⟨_, rfl⟩
      · exact (hu_not (huz ▸ List.mem_cons_of_mem y (List.mem_append_right R List.mem_cons_self))).elim
      · rfl
    subst v
    refine ⟨c', hlen', hnd', hmem', ⟨hc'ne, hhd, hlst⟩, ?_⟩
    rw [← hbag', cycleSteps_eq_snoc hc'ne, hhd, hlst, Sym2.eq_swap]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.add_cons, Multiset.add_zero]

/-- Cycle closure lemma: any nonempty subset of a simple cycle closed under cycle-neighbours
    contains the entire cycle! -/
lemma cycle_closed_subset {c : List V} (hlen : 3 ≤ c.length) (hnd : c.Nodup)
    (P : V → Prop) (hnon : ∃ x ∈ c, P x)
    (hclosed : ∀ x ∈ c, P x → ∀ w, s(x, w) ∈ cycleSteps c → P w) :
    ∀ x ∈ c, P x := by
  obtain ⟨x0, hx0, hPx0⟩ := hnon
  obtain ⟨c', y, z, R, hc'eq, _, _, hmem', hbag'⟩ := cycle_rotate_to_head hlen hnd hx0
  have hmem_iff : ∀ e, e ∈ cycleSteps c' ↔ e ∈ cycleSteps c := fun e => by
    have := iff_of_eq (congrArg (e ∈ ·) hbag')
    simpa only [Multiset.mem_coe] using this
  have hstep_in : ∀ e ∈ steps c', e ∈ cycleSteps c := fun e he => by
    rw [← hmem_iff, cycleSteps_eq_snoc (by rw [hc'eq]; exact List.cons_ne_nil _ _)]
    exact List.mem_append_left _ he
  have hwalk : ∀ (l : List V), (∀ e ∈ steps l, e ∈ cycleSteps c) →
      (∀ w ∈ l, w ∈ c) → ∀ (hne : l ≠ []), P (l.head hne) → ∀ w ∈ l, P w := by
    intro l
    induction l with
    | nil => intro _ _ hne; exact (hne rfl).elim
    | cons a t ih =>
      intro hst hsub _ hPa w hw
      rcases List.mem_cons.mp hw with rfl | hwt
      · exact hPa
      · cases t with
        | nil => simp at hwt
        | cons b r =>
          have hab : s(a, b) ∈ cycleSteps c := hst _ (by rw [steps_cons_cons]; exact List.mem_cons_self)
          have hPb : P b := hclosed a (hsub a List.mem_cons_self) hPa b hab
          exact ih (fun e he => hst e (by rw [steps_cons_cons]; exact List.mem_cons_of_mem _ he))
            (fun u hu => hsub u (List.mem_cons_of_mem a hu)) (List.cons_ne_nil b r) hPb w hwt
  intro x hx
  have hxc' : x ∈ c' := (hmem' x).mpr hx
  have hc'ne : c' ≠ [] := by rw [hc'eq]; exact List.cons_ne_nil _ _
  have hhd : P (c'.head hc'ne) := by simpa [hc'eq] using hPx0
  exact hwalk c' hstep_in (fun w hw => (hmem' w).mp hw) hc'ne hhd x hxc'

end ListSteps

/-! ## Section 2: Path/Cycle Decompositions, Incidence & Endpoint Accounting -/

section Decompositions

variable {V W : Type*}

def SimplePath (G : SimpleGraph V) (p : List V) : Prop :=
  2 ≤ p.length ∧ p.Nodup ∧ ∀ e ∈ steps p, e ∈ G.edgeSet

def SimpleCycle (G : SimpleGraph V) (c : List V) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ ∀ e ∈ cycleSteps c, e ∈ G.edgeSet

def Accounts (G : SimpleGraph V) (es : List (Sym2 V)) : Prop :=
  es.Nodup ∧ ∀ e, e ∈ es ↔ e ∈ G.edgeSet

def PathDecomposition (G : SimpleGraph V) (P : List (List V)) : Prop :=
  (∀ p ∈ P, SimplePath G p) ∧ Accounts G (P.flatMap steps)

def Mixed (G : SimpleGraph V) (P C : List (List V)) : Prop :=
  (∀ p ∈ P, SimplePath G p) ∧ (∀ c ∈ C, SimpleCycle G c) ∧
  Accounts G (P.flatMap steps ++ C.flatMap cycleSteps)

def Common (x : V) (C : List (List V)) : Prop :=
  ∀ c ∈ C, x ∈ c

def CyclePatch (C : List (List V)) : Prop :=
  (∀ c ∈ C, 3 ≤ c.length ∧ c.Nodup) ∧ (cyclesBag C).Nodup

def Patch (p : List V) (C : List (List V)) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ CyclePatch C ∧ (bag p C).Nodup

def PathCover (L : Multiset (Sym2 V)) (b : ℕ) : Prop :=
  ∃ P : List (List V), P.length ≤ b ∧
    (∀ p ∈ P, 2 ≤ p.length ∧ p.Nodup) ∧
    (↑(P.flatMap steps) : Multiset (Sym2 V)) = L

/-- Endpoint list of a single path (first and last vertex). -/
def pathEnds (p : List V) : List V :=
  p.take 1 ++ p.reverse.take 1

/-- Internal vertex list of a single path (dropping first and last vertex). -/
def pathInside (p : List V) : List V :=
  (p.drop 1).dropLast

lemma pathEnds_cons_cons (a b : V) (r : List V) :
    pathEnds (a :: b :: r) = [a, (b :: r).getLast (List.cons_ne_nil b r)] := by
  simp only [pathEnds, List.take_succ_cons, List.take_zero]
  rw [List.reverse_cons (a := a) (as := b :: r)]
  have hne : (b :: r).reverse ≠ [] := by simp
  have hpos : 1 ≤ (b :: r).reverse.length := List.length_pos_iff.mpr hne
  rw [List.take_append_of_le_length hpos]
  cases h : (b :: r).reverse with
  | nil => exact (hne h).elim
  | cons z t =>
    have hz : z = (b :: r).getLast (List.cons_ne_nil b r) := by
      have h1 : (z :: t).head (List.cons_ne_nil z t) = (b :: r).getLast (List.cons_ne_nil b r) := by
        simpa [h] using (List.head_reverse hne)
      exact h1
    simp [hz]

/-- Endpoint multiplicity of `x` across a path family `P`. -/
def ends (P : List (List V)) (x : V) : ℕ :=
  (P.flatMap pathEnds).count x

/-- Internal visit multiplicity of `x` across a path family `P`. -/
def inside (P : List (List V)) (x : V) : ℕ :=
  (P.flatMap pathInside).count x

lemma inside_singleton_le_one {p : List V} (hnd : p.Nodup) (x : V) : inside [p] x ≤ 1 := by
  simp only [inside, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.nodup_iff_count_le_one.mp
    ((hnd.sublist (List.drop_sublist 1 p)).sublist (List.dropLast_sublist _)) x

/-- Cycle visit multiplicity of `x` across a cycle family `C`. -/
def visits (C : List (List V)) (x : V) : ℕ :=
  (C.flatMap id).count x

/-- Abstract lift relation between path decompositions of `H` and `G` with additive cost `b`. -/
def Lift (H : SimpleGraph W) (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∀ P, PathDecomposition H P →
    ∃ R, PathDecomposition G R ∧ R.length ≤ P.length + b

lemma lift_refl (G : SimpleGraph V) : Lift G G 0 :=
  fun P hP => ⟨P, hP, by omega⟩

lemma lift_trans {U : Type*} {G1 : SimpleGraph U} {G2 : SimpleGraph W} {G3 : SimpleGraph V}
    {b1 b2 : ℕ} (h1 : Lift G1 G2 b1) (h2 : Lift G2 G3 b2) :
    Lift G1 G3 (b1 + b2) := by
  intro P hP
  obtain ⟨Q, hQ, hQl⟩ := h1 P hP
  obtain ⟨R, hR, hRl⟩ := h2 Q hQ
  exact ⟨R, hR, by omega⟩

lemma lift_mono {H : SimpleGraph W} {G : SimpleGraph V} {b1 b2 : ℕ}
    (h : Lift H G b1) (hle : b1 ≤ b2) : Lift H G b2 :=
  fun P hP => let ⟨R, hR, hRl⟩ := h P hP; ⟨R, hR, by omega⟩

lemma pathDecomposition_iff_mixed_nil (G : SimpleGraph V) (P : List (List V)) :
    PathDecomposition G P ↔ Mixed G P [] := by
  simp [PathDecomposition, Mixed]

lemma accounts_of_multiset_eq {G : SimpleGraph V} {es1 es2 : List (Sym2 V)}
    (h1 : Accounts G es1) (hEq : (↑es2 : Multiset (Sym2 V)) = ↑es1) :
    Accounts G es2 := by
  have hperm : es2.Perm es1 := Multiset.coe_eq_coe.mp hEq
  exact ⟨hperm.nodup_iff.mpr h1.1, fun e => hperm.mem_iff.trans (h1.2 e)⟩

/-- Convert a multiset `PathCover` of `G`'s full edge set into a `PathDecomposition G`. -/
lemma pathDecomposition_of_pathCover {G : SimpleGraph V} {L : Multiset (Sym2 V)} {b : ℕ}
    (hL_nd : L.Nodup) (hL_mem : ∀ e, e ∈ L ↔ e ∈ G.edgeSet)
    (hcov : PathCover L b) :
    ∃ P : List (List V), PathDecomposition G P ∧ P.length ≤ b := by
  obtain ⟨P, hPlen, hPvalid, hPbag⟩ := hcov
  have hacc : Accounts G (P.flatMap steps) := by
    refine ⟨?_, fun e => ?_⟩
    · have : (↑(P.flatMap steps) : Multiset (Sym2 V)).Nodup := hPbag ▸ hL_nd
      exact Multiset.coe_nodup.mp this
    · have : e ∈ (↑(P.flatMap steps) : Multiset (Sym2 V)) ↔ e ∈ L := by rw [hPbag]
      simpa only [Multiset.mem_coe] using this.trans (hL_mem e)
  refine ⟨P, ⟨fun p hp => ⟨(hPvalid p hp).1, (hPvalid p hp).2, fun e he => ?_⟩, hacc⟩, hPlen⟩
  exact (hacc.2 e).mp (List.mem_flatMap.mpr ⟨p, hp, he⟩)

/-- Local incidence identity on a single `Nodup` path of length `≥ 2`. -/
lemma path_inc_count {p : List V} (hlen : 2 ≤ p.length) (hnd : p.Nodup) (x : V) :
    (steps p).countP (fun e => decide (x ∈ e)) =
      (pathEnds p).count x + 2 * (pathInside p).count x := by
  induction p with
  | nil => simp at hlen
  | cons a t ih =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      cases r with
      | nil =>
        -- `[a, b]`
        obtain ⟨hab, _⟩ := List.nodup_cons.mp hnd
        have hne : a ≠ b := fun h => hab (h ▸ List.mem_cons_self)
        simp only [steps_cons_cons, steps_singleton, List.countP_cons, List.countP_nil,
          pathEnds, pathInside, List.drop_succ_cons, List.drop_zero, List.dropLast_singleton,
          List.count_nil, mul_zero, add_zero, List.take_succ_cons, List.take_zero,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.count_cons, beq_iff_eq, decide_eq_true_eq, Sym2.mem_iff]
        by_cases h1 : x = a <;> by_cases h2 : x = b
        · exact (hne (h1.symm.trans h2)).elim
        · subst h1; simp [hne, hne.symm]
        · subst h2; simp [hne, hne.symm]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      | cons d s =>
        -- `a :: b :: d :: s`
        obtain ⟨ha_not, hnd1⟩ := List.nodup_cons.mp hnd
        have ih' := ih (by simp) hnd1
        rw [steps_cons_cons, List.countP_cons, ih']
        have hne_ab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
        have hpe1 := pathEnds_cons_cons a b (d :: s)
        have hpe2 := pathEnds_cons_cons b d s
        have hlast_eq : (b :: d :: s).getLast (List.cons_ne_nil _ _) =
            (d :: s).getLast (List.cons_ne_nil d s) := List.getLast_cons (List.cons_ne_nil d s)
        have hpi1 : pathInside (a :: b :: d :: s) = b :: pathInside (b :: d :: s) := by
          simp only [pathInside, List.drop_succ_cons, List.drop_zero]
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil d s)]
        rw [hpe1, hpe2, hlast_eq, hpi1]
        simp only [List.count_cons, List.count_nil, beq_iff_eq, decide_eq_true_eq, Sym2.mem_iff]
        by_cases h1 : x = a <;> by_cases h2 : x = b
        · exact (hne_ab (h1.symm.trans h2)).elim
        · subst h1; simp [hne_ab, hne_ab.symm]; omega
        · subst h2; simp [hne_ab, hne_ab.symm]; omega
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Local incidence identity on a single `Nodup` cycle of length `≥ 3`. -/
lemma cycle_inc_count {c : List V} (hlen : 3 ≤ c.length) (hnd : c.Nodup) (x : V) :
    (cycleSteps c).countP (fun e => decide (x ∈ e)) = 2 * c.count x := by
  have hc : c ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  rw [cycleSteps_eq_snoc hc, List.countP_append, path_inc_count (by omega) hnd x]
  cases c with
  | nil => exact (hc rfl).elim
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      have hne_tr : b :: r ≠ [] := List.cons_ne_nil b r
      set z := (b :: r).getLast hne_tr
      have hlast : (a :: b :: r).getLast (List.cons_ne_nil _ _) = z := List.getLast_cons hne_tr
      have hpe : pathEnds (a :: b :: r) = [a, z] := pathEnds_cons_cons a b r
      have hdecomp : a :: b :: r = a :: pathInside (a :: b :: r) ++ [z] := by
        simp only [pathInside, List.drop_succ_cons, List.drop_zero]
        exact congrArg (a :: ·) (List.dropLast_append_getLast hne_tr).symm
      have hcount_c : (a :: b :: r).count x = [a, z].count x + (pathInside (a :: b :: r)).count x := by
        conv_lhs => rw [hdecomp]
        simp only [List.cons_append, List.count_cons, List.count_append, List.count_nil]; omega
      have ha_ne_z : a ≠ z := by
        obtain ⟨ha_not, _⟩ := List.nodup_cons.mp hnd
        exact fun h => ha_not (h ▸ List.getLast_mem hne_tr)
      rw [hlast, List.head_cons, hpe, hcount_c]
      simp only [List.countP_cons, List.countP_nil, List.count_cons, List.count_nil,
        beq_iff_eq, decide_eq_true_eq, Sym2.mem_iff]
      by_cases h1 : x = a <;> by_cases h2 : x = z
      · exact (ha_ne_z (h1.symm.trans h2)).elim
      · subst h1; simp [ha_ne_z, ha_ne_z.symm]; omega
      · subst h2; simp [ha_ne_z, ha_ne_z.symm]; omega
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

lemma list_countP_flatMap {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.countP_append, ih]

lemma list_count_flatMap {α β : Type*} [BEq β] [LawfulBEq β] (l : List α) (f : α → List β) (x : β) :
    (l.flatMap f).count x = (l.map fun a => (f a).count x).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.count_append, ih]

end Decompositions

/-! ## Section 3: Finite Graph Metrics, Handshaking, Components & Operations -/

section FiniteGraphs

variable {V : Type*} [Fintype V]

def nbr (G : SimpleGraph V) (x : V) : Finset V :=
  Finset.univ.filter fun y => G.Adj x y

def active (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter fun x => 0 < (nbr G x).card

def NonIsolatedCount (G : SimpleGraph V) : ℕ := (active G).card

def OddVertexCount (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter fun x => (nbr G x).card % 2 = 1).card

def TriangleComponent (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.card = 3 ∧ ∀ x ∈ S, ∀ y, G.Adj x y ↔ y ∈ S ∧ y ≠ x

def K3ComponentCount (G : SimpleGraph V) : ℕ :=
  ((Finset.univ : Finset V).powerset.filter (TriangleComponent G)).card

def edgeCount (G : SimpleGraph V) : ℕ :=
  ((Finset.univ : Finset (Sym2 V)).filter fun e => e ∈ G.edgeSet).card

def score (G : SimpleGraph V) : ℤ :=
  132 * (NonIsolatedCount G : ℤ) - 25 * (OddVertexCount G : ℤ) + 4 * (K3ComponentCount G : ℤ)

def Reduction (G : SimpleGraph V) : Prop :=
  ∃ (H : SimpleGraph V) (b : ℕ), edgeCount H < edgeCount G ∧
    score H + 200 * (b : ℤ) ≤ score G ∧ Lift H G b

def ActiveConnected (G : SimpleGraph V) : Prop :=
  ∀ u ∈ active G, ∀ v ∈ active G, G.Reachable u v

lemma mem_nbr (G : SimpleGraph V) {x y : V} : y ∈ nbr G x ↔ G.Adj x y := by
  simp [nbr]

lemma mem_active_iff (G : SimpleGraph V) {x : V} : x ∈ active G ↔ ∃ y, G.Adj x y := by
  simp [active, Finset.card_pos, Finset.Nonempty, mem_nbr]

lemma card_nbr_eq_incident_edges (G : SimpleGraph V) (x : V) :
    (nbr G x).card = ((Finset.univ : Finset (Sym2 V)).filter fun e => e ∈ G.edgeSet ∧ x ∈ e).card := by
  refine Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
  · intro y hy
    have hadj : G.Adj x y := (mem_nbr G).mp hy
    exact mem_filter.mpr ⟨mem_univ _, hadj, Sym2.mem_mk_left x y⟩
  · intro y1 _ y2 _ hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · intro e he
    obtain ⟨_, hmem, hx⟩ := mem_filter.mp he
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ⟨v, (mem_nbr G).mpr hmem, rfl⟩
    · exact ⟨u, (mem_nbr G).mpr hmem.symm, Sym2.eq_swap⟩

/-- Converting `es.countP` on a `Nodup` list `Accounts G es` to a `Finset.filter` card. -/
lemma accounts_countP_eq_card {G : SimpleGraph V} {es : List (Sym2 V)}
    (hacc : Accounts G es) (P : Sym2 V → Prop) [DecidablePred P] :
    es.countP (fun e => decide (P e)) =
      ((Finset.univ : Finset (Sym2 V)).filter fun e => e ∈ G.edgeSet ∧ P e).card := by
  have h1 : es.countP (fun e => decide (P e)) = (es.filter fun e => decide (P e)).length :=
    List.countP_eq_length_filter
  rw [h1]
  have hnd_f : (es.filter fun e => decide (P e)).Nodup := hacc.1.filter _
  rw [← List.toFinset_card_of_nodup hnd_f]
  congr 1
  ext e
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_filter, mem_univ, true_and]
  exact and_congr_left' (hacc.2 e)

/-- **Master Mixed Incidence Identity (`BOUND_33_50_COMPLETE.md` §2):**
    For any `Mixed G P C` and vertex `x`, `deg_G(x) = ends P x + 2 * (inside P x + visits C x)`! -/
lemma mixed_degree_eq {G : SimpleGraph V} {P C : List (List V)}
    (hm : Mixed G P C) (x : V) :
    (nbr G x).card = ends P x + 2 * (inside P x + visits C x) := by
  obtain ⟨hP, hC, hacc⟩ := hm
  have hdeg_cnt : (nbr G x).card = (P.flatMap steps ++ C.flatMap cycleSteps).countP (fun e => decide (x ∈ e)) := by
    rw [card_nbr_eq_incident_edges]
    convert (accounts_countP_eq_card hacc (fun e => x ∈ e)).symm
  rw [hdeg_cnt]
  rw [List.countP_append, list_countP_flatMap, list_countP_flatMap]
  have hPsum : (P.map fun p => (steps p).countP (fun e => decide (x ∈ e))).sum =
      ends P x + 2 * inside P x := by
    have hmap : ∀ (L : List (List V)), (∀ p ∈ L, SimplePath G p) →
        (L.map fun p => (steps p).countP (fun e => decide (x ∈ e))).sum =
        ends L x + 2 * inside L x := by
      intro L; induction L with
      | nil => intro _; simp [ends, inside]
      | cons p t ih =>
        intro hall
        have hp := hall p List.mem_cons_self
        have ht := ih fun q hq => hall q (List.mem_cons_of_mem p hq)
        simp only [List.map_cons, List.sum_cons, ends, inside, List.flatMap_cons, List.count_append] at ht ⊢
        rw [path_inc_count hp.1 hp.2.1 x, ht]; omega
    exact hmap P hP
  have hCsum : (C.map fun c => (cycleSteps c).countP (fun e => decide (x ∈ e))).sum =
      2 * visits C x := by
    have hmap : ∀ (L : List (List V)), (∀ c ∈ L, SimpleCycle G c) →
        (L.map fun c => (cycleSteps c).countP (fun e => decide (x ∈ e))).sum =
        2 * visits L x := by
      intro L; induction L with
      | nil => intro _; simp [visits]
      | cons c t ih =>
        intro hall
        have hc := hall c List.mem_cons_self
        have ht := ih fun q hq => hall q (List.mem_cons_of_mem c hq)
        simp only [List.map_cons, List.sum_cons, visits, List.flatMap_cons, id_eq, List.count_append] at ht ⊢
        rw [cycle_inc_count hc.1 hc.2.1 x, ht]; omega
    exact hmap C hC
  rw [hPsum, hCsum]; omega

lemma odd_imp_ends_pos {G : SimpleGraph V} {P C : List (List V)}
    (hm : Mixed G P C) {x : V} (hodd : (nbr G x).card % 2 = 1) :
    0 < ends P x := by
  have h := mixed_degree_eq hm x; omega

lemma sum_list_count (l : List V) : ∑ x : V, l.count x = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    rw [Finset.sum_add_distrib, ih]
    have h1 : (∑ x : V, if a = x then 1 else 0) = 1 := by simp
    omega

omit [Fintype V] in
lemma pathEnds_length {p : List V} (h : 2 ≤ p.length) : (pathEnds p).length = 2 := by
  simp only [pathEnds, List.length_append, List.length_take, List.length_reverse]
  omega

lemma ends_sum_eq {P : List (List V)} (hP : ∀ p ∈ P, 2 ≤ p.length) :
    ∑ x : V, ends P x = 2 * P.length := by
  simp only [ends, sum_list_count, List.length_flatMap]
  induction P with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [pathEnds_length (hP p List.mem_cons_self), ih (fun q hq => hP q (List.mem_cons_of_mem p hq))]
    omega

/-- Trivial 1-edge-per-path decomposition of any finite simple graph (gives handshaking & base bounds). -/
lemma trivial_pathDecomposition (G : SimpleGraph V) :
    ∃ P : List (List V), PathDecomposition G P ∧ P.length = edgeCount G ∧ ∀ p ∈ P, p.length = 2 := by
  let E := (Finset.univ : Finset (Sym2 V)).filter fun e => e ∈ G.edgeSet
  let es := E.toList
  have hes_nd : es.Nodup := E.nodup_toList
  have hes_mem : ∀ e, e ∈ es ↔ e ∈ G.edgeSet := fun e => by
    simp [es, E]
  have hpair : ∀ e ∈ es, ∃ u v : V, G.Adj u v ∧ e = s(u, v) := by
    intro e he
    have hge : e ∈ G.edgeSet := (hes_mem e).mp he
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    exact ⟨u, v, hge, rfl⟩
  let toPath : Sym2 V → List V := fun e =>
    if h : ∃ u v : V, G.Adj u v ∧ e = s(u, v) then
      let u := Classical.choose h
      let v := Classical.choose (Classical.choose_spec h)
      [u, v]
    else []
  let P := es.map toPath
  have hstep_eq : ∀ e ∈ es, steps (toPath e) = [e] := by
    intro e he
    have hex := hpair e he
    dsimp only [toPath]; rw [dif_pos hex]
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    simp only [steps_cons_cons, steps_singleton]
    rw [← hspec.2]
  have hlen2 : ∀ p ∈ P, p.length = 2 := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have hex := hpair e he
    dsimp only [toPath]; rw [dif_pos hex]; rfl
  have hflat : P.flatMap steps = es := by
    have hgen : ∀ l : List (Sym2 V), (∀ e ∈ l, steps (toPath e) = [e]) → (l.map toPath).flatMap steps = l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a t ih =>
        intro hall
        simp only [List.map_cons, List.flatMap_cons]
        rw [hall a List.mem_cons_self, List.cons_append, List.nil_append]
        exact congrArg (a :: ·) (ih fun e he => hall e (List.mem_cons_of_mem a he))
    exact hgen es hstep_eq
  refine ⟨P, ⟨?_, ?_⟩, ?_, hlen2⟩
  · intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have hex := hpair e he
    dsimp only [toPath]; rw [dif_pos hex]
    set u := Classical.choose hex
    set v := Classical.choose (Classical.choose_spec hex)
    have hspec : G.Adj u v ∧ e = s(u, v) := Classical.choose_spec (Classical.choose_spec hex)
    refine ⟨by simp, ?_, ?_⟩
    · rw [List.nodup_cons, List.mem_singleton]; exact ⟨hspec.1.ne, List.nodup_singleton _⟩
    · intro e' he'
      simp only [steps_cons_cons, steps_singleton, List.mem_singleton] at he'
      rw [he']; exact hspec.1
  · rw [hflat]; exact ⟨hes_nd, hes_mem⟩
  · simp [P, es, edgeCount, E]

/-- Handshaking identity: `∑ x, deg_G(x) = 2 * edgeCount G`! -/
lemma sum_deg_eq_two_edgeCount (G : SimpleGraph V) :
    ∑ x : V, (nbr G x).card = 2 * edgeCount G := by
  obtain ⟨P, hP, hPlen, hP2⟩ := trivial_pathDecomposition G
  have hhm : Mixed G P [] := (pathDecomposition_iff_mixed_nil G P).mp hP
  have hdeg : ∀ x : V, (nbr G x).card = ends P x := by
    intro x
    have h := mixed_degree_eq hhm x
    have hins : inside P x = 0 := by
      simp only [inside, List.count_eq_zero]
      intro hmem
      obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hmem
      have hlen : p.length = 2 := hP2 p hp
      have hemp : pathInside p = [] := by
        cases p with
        | nil => simp at hlen
        | cons a t =>
          cases t with
          | nil => simp at hlen
          | cons b r =>
            cases r with
            | nil => rfl
            | cons c s => simp at hlen
      rw [hemp] at hxp; simp at hxp
    simp [visits, hins] at h; exact h
  rw [Finset.sum_congr rfl fun x _ => hdeg x, ends_sum_eq (fun p hp => (hP.1 p hp).1), hPlen]

/-- Every finite simple graph has an even number of odd-degree vertices! -/
lemma even_oddVertexCount (G : SimpleGraph V) : Even (OddVertexCount G) := by
  have hsum := sum_deg_eq_two_edgeCount G
  have hmod : (∑ x : V, (nbr G x).card % 2) = OddVertexCount G := by
    rw [OddVertexCount, Finset.card_eq_sum_ones]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => (nbr G x).card % 2 = 1) (fun x => (nbr G x).card % 2)]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x => (nbr G x).card % 2 = 1), (nbr G x).card % 2 =
        ∑ _x ∈ Finset.univ.filter (fun x => (nbr G x).card % 2 = 1), 1 :=
      Finset.sum_congr rfl fun x hx => (mem_filter.mp hx).2
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ (nbr G x).card % 2 = 1), (nbr G x).card % 2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have := (mem_filter.mp hx).2; omega
    omega
  have hdiv : (∑ x : V, (nbr G x).card) =
      2 * (∑ x : V, (nbr G x).card / 2) + (∑ x : V, (nbr G x).card % 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by omega
  rw [hsum, hmod] at hdiv
  exact ⟨edgeCount G - ∑ x : V, (nbr G x).card / 2, by omega⟩

/-- Support size is at most `2 * edgeCount G`. -/
lemma active_le_two_edgeCount (G : SimpleGraph V) :
    NonIsolatedCount G ≤ 2 * edgeCount G := by
  rw [NonIsolatedCount, ← sum_deg_eq_two_edgeCount G]
  calc (active G).card = ∑ _x ∈ active G, 1 := by simp
    _ ≤ ∑ x ∈ active G, (nbr G x).card :=
      Finset.sum_le_sum fun x hx => (mem_filter.mp hx).2
    _ ≤ ∑ x : V, (nbr G x).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma edgeCount_eq_zero_iff (G : SimpleGraph V) :
    edgeCount G = 0 ↔ ∀ x y : V, ¬ G.Adj x y := by
  rw [edgeCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h x y hadj
    exact h s(x, y) (mem_filter.mpr ⟨mem_univ _, hadj⟩)
  · intro h e he
    rcases sym2_exists_eq e with ⟨x, y, rfl⟩
    exact h x y (mem_filter.mp he).2

lemma pathDecomposition_empty_of_edgeCount_zero {G : SimpleGraph V} (h0 : edgeCount G = 0) :
    PathDecomposition G [] := by
  have hno := (edgeCount_eq_zero_iff G).mp h0
  refine ⟨fun _ h => by simp at h, List.nodup_nil, fun e => ?_⟩
  simp only [List.flatMap_nil, List.mem_nil_iff, false_iff]
  intro he; rcases sym2_exists_eq e with ⟨x, y, rfl⟩; exact hno x y he

lemma oddVertexCount_le_nonIsolatedCount (G : SimpleGraph V) :
    OddVertexCount G ≤ NonIsolatedCount G := by
  refine Finset.card_le_card fun x hx => ?_
  have hodd : (nbr G x).card % 2 = 1 := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

lemma k3ComponentCount_le_div_three (G : SimpleGraph V) :
    3 * K3ComponentCount G ≤ NonIsolatedCount G := by
  -- Distinct triangle components are pairwise disjoint subsets of `active G` of size `3`.
  let T := (Finset.univ : Finset V).powerset.filter (TriangleComponent G)
  have hpw : Set.PairwiseDisjoint (T : Set (Finset V)) id := by
    intro S1 hS1 S2 hS2 hne
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hT1 : TriangleComponent G S1 := (mem_filter.mp hS1).2
    have hT2 : TriangleComponent G S2 := (mem_filter.mp hS2).2
    apply hne
    ext y
    by_cases hyx : y = x
    · subst hyx; exact ⟨fun _ => hx2, fun _ => hx1⟩
    · constructor
      · intro hy1
        have hadj : G.Adj x y := (hT1.2 x hx1 y).mpr ⟨hy1, hyx⟩
        exact ((hT2.2 x hx2 y).mp hadj).1
      · intro hy2
        have hadj : G.Adj x y := (hT2.2 x hx2 y).mpr ⟨hy2, hyx⟩
        exact ((hT1.2 x hx1 y).mp hadj).1
  have hsub : T.biUnion id ⊆ active G := by
    intro x hx
    obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
    dsimp only [id_eq] at hxS
    have hTS : TriangleComponent G S := (mem_filter.mp hS).2
    have hpos : 0 < (S.erase x).card := by rw [card_erase_of_mem hxS, hTS.1]; omega
    obtain ⟨y, hy⟩ := card_pos.mp hpos
    exact (mem_active_iff G).mpr ⟨y, (hTS.2 x hxS y).mpr ⟨mem_of_mem_erase hy, (mem_erase.mp hy).1⟩⟩
  have hcard : (T.biUnion id).card = 3 * T.card := by
    rw [Finset.card_biUnion hpw]
    dsimp only [id_eq]
    have h3 : ∑ S ∈ T, S.card = ∑ _S ∈ T, 3 := Finset.sum_congr rfl fun S hS => (mem_filter.mp hS).2.1
    rw [h3, Finset.sum_const, smul_eq_mul, mul_comm]
  calc 3 * K3ComponentCount G = (T.biUnion id).card := hcard.symm
    _ ≤ (active G).card := Finset.card_le_card hsub

/-! ### Graph Edge-Set Constructors & Star Operations -/

/-- Build a `SimpleGraph V` from a predicate on unordered pairs (ignoring diagonals). -/
def graphOfSym2 (P : Sym2 V → Prop) : SimpleGraph V where
  Adj x y := x ≠ y ∧ P s(x, y)
  symm := ⟨fun _ _ ⟨hne, hP⟩ => ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

omit [Fintype V] in
lemma mem_edgeSet_graphOfSym2 (P : Sym2 V → Prop) {e : Sym2 V} :
    e ∈ (graphOfSym2 P).edgeSet ↔ ¬ e.IsDiag ∧ P e := by
  rcases sym2_exists_eq e with ⟨x, y, rfl⟩
  simp [graphOfSym2, Sym2.mk_isDiag_iff]

/-- Delete a set of unordered edges `E` from `G`. -/
def deleteEdges (G : SimpleGraph V) (E : Set (Sym2 V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x, y) ∉ E
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ => h1.ne rfl⟩

/-- Add a set of non-diagonal unordered edges `E` to `G`. -/
def addEdges (G : SimpleGraph V) (E : Set (Sym2 V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ s(x, y) ∈ E)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h1 => h1.ne rfl) fun ⟨h1, _⟩ => h1 rfl⟩

/-- Delete the star `xZ` from `G`. -/
def deleteStar (G : SimpleGraph V) (x : V) (Z : Finset V) : SimpleGraph V :=
  deleteEdges G {e | ∃ z ∈ Z, e = s(x, z)}

/-- Add the star `xZ` to `H`. -/
def addStar (H : SimpleGraph V) (x : V) (Z : Finset V) : SimpleGraph V :=
  addEdges H {e | ∃ z ∈ Z, e = s(x, z)}

omit [Fintype V] in
lemma deleteEdges_le (G : SimpleGraph V) (E : Set (Sym2 V)) : deleteEdges G E ≤ G :=
  fun _ _ h => h.1

omit [Fintype V] in
lemma deleteStar_le (G : SimpleGraph V) (x : V) (Z : Finset V) : deleteStar G x Z ≤ G :=
  deleteEdges_le G _

lemma edgeCount_lt_of_le_of_exists {H G : SimpleGraph V} (hle : H ≤ G)
    {u v : V} (hG : G.Adj u v) (hH : ¬ H.Adj u v) :
    edgeCount H < edgeCount G := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨s(u, v), mem_filter.mpr ⟨mem_univ _, hG⟩, fun hm => hH (mem_filter.mp hm).2⟩
  · intro e he
    rcases sym2_exists_eq e with ⟨x, y, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, hle (mem_filter.mp he).2⟩

/-! ### Active Component Split & New-Triangle Charging Lemma -/

/-- If `G` has edges and is NOT active-connected, split `G` into two edge-disjoint graphs `G1, G2`
    on `V` with disjoint active sets, strictly fewer edges each, and exact additivity of all metrics! -/
lemma split_nonconnected {G : SimpleGraph V} (hnc : ¬ ActiveConnected G) :
    ∃ G1 G2 : SimpleGraph V,
      edgeCount G1 < edgeCount G ∧ edgeCount G2 < edgeCount G ∧
      edgeCount G1 + edgeCount G2 = edgeCount G ∧
      NonIsolatedCount G1 + NonIsolatedCount G2 = NonIsolatedCount G ∧
      OddVertexCount G1 + OddVertexCount G2 = OddVertexCount G ∧
      K3ComponentCount G1 + K3ComponentCount G2 = K3ComponentCount G ∧
      (∀ P1 P2, PathDecomposition G1 P1 → PathDecomposition G2 P2 → PathDecomposition G (P1 ++ P2)) := by
  simp only [ActiveConnected, not_forall] at hnc
  obtain ⟨u0, hu0, v0, hv0, hnotreach⟩ := hnc
  let C1 : Finset V := Finset.univ.filter fun x => G.Reachable u0 x
  let G1 : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ∈ C1 ∧ y ∈ C1
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => h1.ne rfl⟩ }
  let G2 : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ∉ C1 ∧ y ∉ C1
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => h1.ne rfl⟩ }
  have hclosed : ∀ x y : V, G.Adj x y → (x ∈ C1 ↔ y ∈ C1) := fun x y hadj => by
    simp only [C1, mem_filter, mem_univ, true_and]
    exact ⟨fun hr => hr.trans hadj.reachable, fun hr => hr.trans hadj.symm.reachable⟩
  have hedge_part : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ G1.edgeSet ∨ e ∈ G2.edgeSet := by
    intro e; rcases sym2_exists_eq e with ⟨x, y, rfl⟩
    change G.Adj x y ↔ (G.Adj x y ∧ x ∈ C1 ∧ y ∈ C1) ∨ (G.Adj x y ∧ x ∉ C1 ∧ y ∉ C1)
    constructor
    · intro hadj
      by_cases hx : x ∈ C1
      · exact Or.inl ⟨hadj, hx, (hclosed x y hadj).mp hx⟩
      · exact Or.inr ⟨hadj, hx, fun hy => hx ((hclosed x y hadj).mpr hy)⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hedge_disj : ∀ e : Sym2 V, e ∈ G1.edgeSet → e ∉ G2.edgeSet := by
    intro e h1 h2; rcases sym2_exists_eq e with ⟨x, y, rfl⟩; exact h2.2.1 h1.2.1
  have hu0_C1 : u0 ∈ C1 := mem_filter.mpr ⟨mem_univ _, Reachable.refl u0⟩
  have hv0_notC1 : v0 ∉ C1 := fun h => hnotreach (mem_filter.mp h).2
  obtain ⟨u1, hu01⟩ := (mem_active_iff G).mp hu0
  obtain ⟨v1, hv01⟩ := (mem_active_iff G).mp hv0
  have hG1_le : G1 ≤ G := fun _ _ h => h.1
  have hG2_le : G2 ≤ G := fun _ _ h => h.1
  have hlt1 : edgeCount G1 < edgeCount G := edgeCount_lt_of_le_of_exists hG1_le hv01 (fun h => hv0_notC1 h.2.1)
  have hlt2 : edgeCount G2 < edgeCount G := edgeCount_lt_of_le_of_exists hG2_le hu01 (fun h => h.2.1 hu0_C1)
  have he_add : edgeCount G1 + edgeCount G2 = edgeCount G := by
    simp only [edgeCount]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [mem_union, mem_filter, mem_univ, true_and]; exact (hedge_part e).symm
    · rw [Finset.disjoint_left]; intro e h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hedge_disj e h1 h2
  have hnbr1 : ∀ x ∈ C1, nbr G1 x = nbr G x := fun x hx => by
    ext y; simp only [mem_nbr]; exact ⟨fun h => h.1, fun h => ⟨h, hx, (hclosed x y h).mp hx⟩⟩
  have hnbr1_out : ∀ x ∉ C1, nbr G1 x = ∅ := fun x hx => by
    ext y; simp only [mem_nbr, notMem_empty, iff_false]; exact fun h => hx h.2.1
  have hnbr2 : ∀ x ∉ C1, nbr G2 x = nbr G x := fun x hx => by
    ext y; simp only [mem_nbr]; exact ⟨fun h => h.1, fun h => ⟨h, hx, fun hy => hx ((hclosed x y h).mpr hy)⟩⟩
  have hnbr2_in : ∀ x ∈ C1, nbr G2 x = ∅ := fun x hx => by
    ext y; simp only [mem_nbr, notMem_empty, iff_false]; exact fun h => h.2.1 hx
  have hn_add : NonIsolatedCount G1 + NonIsolatedCount G2 = NonIsolatedCount G := by
    simp only [NonIsolatedCount]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_union, active, mem_filter, mem_univ, true_and]
      by_cases hx : x ∈ C1
      · rw [hnbr1 x hx, hnbr2_in x hx]; simp
      · rw [hnbr1_out x hx, hnbr2 x hx]; simp
    · rw [Finset.disjoint_left]; intro x h1 h2
      by_cases hx : x ∈ C1
      · rw [active, mem_filter, hnbr2_in x hx] at h2; simp at h2
      · rw [active, mem_filter, hnbr1_out x hx] at h1; simp at h1
  have ho_add : OddVertexCount G1 + OddVertexCount G2 = OddVertexCount G := by
    simp only [OddVertexCount]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases hx : x ∈ C1
      · rw [hnbr1 x hx, hnbr2_in x hx]; simp
      · rw [hnbr1_out x hx, hnbr2 x hx]; simp
    · rw [Finset.disjoint_left]; intro x h1 h2
      by_cases hx : x ∈ C1
      · rw [mem_filter, hnbr2_in x hx] at h2; simp at h2
      · rw [mem_filter, hnbr1_out x hx] at h1; simp at h1
  have ht_add : K3ComponentCount G1 + K3ComponentCount G2 = K3ComponentCount G := by
    simp only [K3ComponentCount]
    have htri_iff : ∀ S : Finset V, TriangleComponent G S ↔ TriangleComponent G1 S ∨ TriangleComponent G2 S := by
      intro S; constructor
      · rintro ⟨hS3, hSadj⟩
        obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < S.card)
        by_cases hxC : x0 ∈ C1
        · left; refine ⟨hS3, fun x hx y => ?_⟩
          have hx_in : x ∈ C1 := by
            by_cases heq : x = x0
            · exact heq ▸ hxC
            · exact (hclosed x0 x ((hSadj x0 hx0 x).mpr ⟨hx, heq⟩)).mp hxC
          constructor
          · intro h; exact (hSadj x hx y).mp h.1
          · intro hy; have hadj := (hSadj x hx y).mpr hy; exact ⟨hadj, hx_in, (hclosed x y hadj).mp hx_in⟩
        · right; refine ⟨hS3, fun x hx y => ?_⟩
          have hx_out : x ∉ C1 := by
            by_cases heq : x = x0
            · exact heq ▸ hxC
            · intro h; exact hxC ((hclosed x0 x ((hSadj x0 hx0 x).mpr ⟨hx, heq⟩)).mpr h)
          constructor
          · intro h; exact (hSadj x hx y).mp h.1
          · intro hy; have hadj := (hSadj x hx y).mpr hy; exact ⟨hadj, hx_out, fun hyC => hx_out ((hclosed x y hadj).mpr hyC)⟩
      · rintro (⟨hS3, hSadj⟩ | ⟨hS3, hSadj⟩)
        · refine ⟨hS3, fun x hx y => ?_⟩
          obtain ⟨z, hz⟩ := card_pos.mp (by rw [card_erase_of_mem hx, hS3]; omega : 0 < (S.erase x).card)
          have hx_in : x ∈ C1 := ((hSadj x hx z).mpr ⟨mem_of_mem_erase hz, (mem_erase.mp hz).1⟩).2.1
          constructor
          · intro hadj; exact (hSadj x hx y).mp ⟨hadj, hx_in, (hclosed x y hadj).mp hx_in⟩
          · intro hy; exact ((hSadj x hx y).mpr hy).1
        · refine ⟨hS3, fun x hx y => ?_⟩
          obtain ⟨z, hz⟩ := card_pos.mp (by rw [card_erase_of_mem hx, hS3]; omega : 0 < (S.erase x).card)
          have hx_out : x ∉ C1 := ((hSadj x hx z).mpr ⟨mem_of_mem_erase hz, (mem_erase.mp hz).1⟩).2.1
          constructor
          · intro hadj; exact (hSadj x hx y).mp ⟨hadj, hx_out, fun hyC => hx_out ((hclosed x y hadj).mpr hyC)⟩
          · intro hy; exact ((hSadj x hx y).mpr hy).1
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext S; simp only [mem_union, mem_filter, mem_powerset, subset_univ, true_and]; exact (htri_iff S).symm
    · rw [Finset.disjoint_left]; intro S h1 h2
      have hT1 := (mem_filter.mp h1).2; have hT2 := (mem_filter.mp h2).2
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hT1.1]; omega : 0 < S.card)
      obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hx, hT1.1]; omega : 0 < (S.erase x).card)
      have h1e := (hT1.2 x hx y).mpr ⟨mem_of_mem_erase hy, (mem_erase.mp hy).1⟩
      have h2e := (hT2.2 x hx y).mpr ⟨mem_of_mem_erase hy, (mem_erase.mp hy).1⟩
      exact h2e.2.1 h1e.2.1
  refine ⟨G1, G2, hlt1, hlt2, he_add, hn_add, ho_add, ht_add, fun P1 P2 hP1 hP2 => ?_⟩
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hp with h1 | h2
    · have hp1 := hP1.1 p h1
      exact ⟨hp1.1, hp1.2.1, fun e he => (hedge_part e).mpr (Or.inl (hp1.2.2 e he))⟩
    · have hp2 := hP2.1 p h2
      exact ⟨hp2.1, hp2.2.1, fun e he => (hedge_part e).mpr (Or.inr (hp2.2.2 e he))⟩
  · rw [List.flatMap_append, List.nodup_append]
    refine ⟨hP1.2.1, hP2.2.1, fun e1 he1 e2 he2 hEq => ?_⟩
    subst hEq
    exact hedge_disj e1 ((hP1.2.2 e1).mp he1) ((hP2.2.2 e1).mp he2)
  · intro e; rw [List.flatMap_append, List.mem_append, hP1.2.2 e, hP2.2.2 e, hedge_part e]

/-- **New Triangle Charging Lemma (`BOUND_33_50_COMPLETE.md` §8 & `LEAN_33_50_BLUEPRINT.md`):**
    If `K3ComponentCount G = 0` and `H ≤ G`, then EVERY triangle
    component `S` of `H` contains a vertex `v ∈ S` with `deg_H(v) = 2 < deg_G(v)`. -/
lemma newTriangle_hits {G H : SimpleGraph V} (ht0 : K3ComponentCount G = 0)
    (hle : H ≤ G) {S : Finset V} (hS : TriangleComponent H S) :
    ∃ v ∈ S, (nbr H v).card = 2 ∧ (nbr H v).card < (nbr G v).card := by
  have hdegH : ∀ v ∈ S, (nbr H v).card = 2 := by
    intro v hv
    have heq : nbr H v = S.erase v := by
      ext y; simp only [mem_nbr, mem_erase]; rw [hS.2 v hv y]; exact and_comm
    rw [heq, card_erase_of_mem hv, hS.1]
  by_contra hnone
  push Not at hnone
  -- Every vertex in `S` has the EXACT SAME neighbours in `G` as in `H`!
  have hsame_nbr : ∀ v ∈ S, nbr G v = nbr H v := by
    intro v hv
    have hsub : nbr H v ⊆ nbr G v := fun y hy => (mem_nbr G).mpr (hle ((mem_nbr H).mp hy))
    have hle_c : (nbr G v).card ≤ (nbr H v).card := hnone v hv (hdegH v hv)
    exact (Finset.eq_of_subset_of_card_le hsub hle_c).symm
  -- Therefore `S` was ALREADY a `TriangleComponent G S`, contradicting `K3ComponentCount G = 0`!
  have hTG : TriangleComponent G S := by
    refine ⟨hS.1, fun x hx y => ?_⟩
    rw [← mem_nbr G, hsame_nbr x hx, mem_nbr H]
    exact hS.2 x hx y
  have hpos : 0 < K3ComponentCount G :=
    Finset.card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hTG⟩⟩
  omega

/-- Generic triangle-charging bound: if every `TriangleComponent H S` meets a set `T : Finset V`,
    then `K3ComponentCount H ≤ T.card`! -/
lemma k3ComponentCount_le_card_hitting (H : SimpleGraph V) (T : Finset V)
    (hhit : ∀ S : Finset V, TriangleComponent H S → ∃ v ∈ S, v ∈ T) :
    K3ComponentCount H ≤ T.card := by
  let Ts := (Finset.univ : Finset V).powerset.filter (TriangleComponent H)
  have hpw : ∀ S1 ∈ Ts, ∀ S2 ∈ Ts, S1 ≠ S2 → Disjoint S1 S2 := by
    intro S1 hS1 S2 hS2 hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hT1 := (mem_filter.mp hS1).2; have hT2 := (mem_filter.mp hS2).2
    apply hne; ext y
    by_cases hyx : y = x
    · subst hyx; exact ⟨fun _ => hx2, fun _ => hx1⟩
    · exact ⟨fun hy1 => ((hT2.2 x hx2 y).mp ((hT1.2 x hx1 y).mpr ⟨hy1, hyx⟩)).1,
             fun hy2 => ((hT1.2 x hx1 y).mp ((hT2.2 x hx2 y).mpr ⟨hy2, hyx⟩)).1⟩
  change Ts.card ≤ T.card
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun S => Classical.choose (hhit S.val (mem_filter.mp S.property).2))
    (fun S _ => (Classical.choose_spec (hhit S.val (mem_filter.mp S.property).2)).2)
    (fun S1 _ S2 _ hEq => ?_)
  by_contra hne
  have hne_val : S1.val ≠ S2.val := fun h => hne (Subtype.ext h)
  have h1 := (Classical.choose_spec (hhit S1.val (mem_filter.mp S1.property).2)).1
  have h2 := (Classical.choose_spec (hhit S2.val (mem_filter.mp S2.property).2)).1
  dsimp only at hEq
  rw [← hEq] at h2
  exact Finset.disjoint_left.mp (hpw S1.val S1.property S2.val S2.property hne_val) h1 h2

end FiniteGraphs

/-! ## Section 4: `Option V` Leaf Attachment, Clipping & Subdivision Suppression -/

section OptionOps

variable {V : Type*}

/-- Embed `G : SimpleGraph V` into `Option V` with `none` isolated. -/
def embedOption (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | _, _ => False
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | a) h <;> first | exact h | exact h.ne rfl⟩

/-- Attach a single fresh leaf `none` to `b : V` in `Option V`. -/
def attachLeaf (G : SimpleGraph V) (b : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some c => G.Adj a c
    | none, some c => c = b
    | some c, none => c = b
    | none, none => False
  symm := ⟨by rintro (_ | a) (_ | c) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | a) h <;> first | exact h | exact h.ne rfl⟩

/-- Pull back a list of `Option V` containing no `none` to a list of `V`. -/
def pullOption : List (Option V) → List V
  | [] => []
  | none :: t => pullOption t
  | some a :: t => a :: pullOption t

lemma map_some_pullOption {l : List (Option V)} (hno : none ∉ l) :
    (pullOption l).map some = l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | none => exact (hno List.mem_cons_self).elim
    | some a =>
      simp only [pullOption, List.map_cons]
      exact congrArg (some a :: ·) (ih fun h => hno (List.mem_cons_of_mem _ h))

lemma pullOption_length {l : List (Option V)} (hno : none ∉ l) :
    (pullOption l).length = l.length := by
  have := congrArg List.length (map_some_pullOption hno)
  simpa using this

lemma pullOption_nodup {l : List (Option V)} (hno : none ∉ l) (hnd : l.Nodup) :
    (pullOption l).Nodup := by
  rw [← map_some_pullOption hno] at hnd
  exact List.Nodup.of_map some hnd

/-- **Leaf Clipping Lemma (`BOUND_33_50_COMPLETE.md` §7):**
    Any path decomposition `P` of `attachLeaf G b` yields a path decomposition `R` of `G`
    with `R.length ≤ P.length`! -/
lemma clip_leaf [Fintype V] (G : SimpleGraph V) (b : V) (P : List (List (Option V)))
    (hP : PathDecomposition (attachLeaf G b) P) :
    ∃ R : List (List V), PathDecomposition G R ∧ R.length ≤ P.length := by
  have hm : Mixed (attachLeaf G b) P [] := (pathDecomposition_iff_mixed_nil _ _).mp hP
  have hdeg_none : (nbr (attachLeaf G b) none).card = 1 := by
    have heq : nbr (attachLeaf G b) none = {some b} := by
      ext x; cases x <;> simp [mem_nbr, attachLeaf]
    rw [heq, card_singleton]
  have hinc := mixed_degree_eq hm none
  rw [hdeg_none] at hinc
  have hins0 : inside P none = 0 := by simp [visits] at hinc; omega
  have hends1 : ends P none = 1 := by simp [visits] at hinc; omega
  -- Helper: in any `p ∈ P`, `none` cannot appear in `pathInside p`!
  have hno_in : ∀ p ∈ P, none ∉ pathInside p := by
    intro p hp hmem
    have hpos : 0 < inside P none := by
      simp only [inside, List.count_pos_iff]
      exact List.mem_flatMap.mpr ⟨p, hp, hmem⟩
    omega
  -- Trim `none` if it appears at the head or tail of a path `p`, dropping 1-vertex remainders!
  let trim1 : List (Option V) → List (Option V) := fun p =>
    if h : p ≠ [] then
      if p.head h = none then p.tail
      else if p.getLast h = none then p.dropLast
      else p
    else []
  have htrim_no_none : ∀ p ∈ P, none ∉ trim1 p := by
    intro p hp
    have hsp := hP.1 p hp
    have hne : p ≠ [] := by intro h; rw [h] at hsp; simp [SimplePath] at hsp
    have hnd := hsp.2.1
    have hnin := hno_in p hp
    cases p with
    | nil => exact (hne rfl).elim
    | cons a t =>
      cases t with
      | nil => simp [SimplePath] at hsp
      | cons c r =>
        have htne : c :: r ≠ [] := List.cons_ne_nil c r
        have hdecomp : a :: c :: r = a :: pathInside (a :: c :: r) ++ [(c :: r).getLast htne] := by
          simp only [pathInside, List.drop_succ_cons, List.drop_zero]
          exact congrArg (a :: ·) (List.dropLast_append_getLast htne).symm
        by_cases ha : a = none
        · subst ha
          have htr : trim1 (none :: c :: r) = c :: r := by simp [trim1]
          rw [htr]
          exact (List.nodup_cons.mp hnd).1
        · by_cases hl : (a :: c :: r).getLast (List.cons_ne_nil _ _) = none
          · have htr : trim1 (a :: c :: r) = (a :: c :: r).dropLast := by simp [trim1, ha, hl]
            rw [htr]
            have hdl : (a :: c :: r).dropLast = a :: pathInside (a :: c :: r) := by
              simp only [pathInside, List.drop_succ_cons, List.drop_zero, List.dropLast_cons_of_ne_nil htne]
            rw [hdl, List.mem_cons]; push Not; exact ⟨Ne.symm ha, hnin⟩
          · have hl' : (c :: r).getLast htne ≠ none := by simpa [List.getLast_cons htne] using hl
            have htr : trim1 (a :: c :: r) = a :: c :: r := by simp [trim1, ha, hl']
            rw [htr]
            rw [hdecomp, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton]
            push Not
            refine ⟨Ne.symm ha, hnin, ?_⟩
            exact Ne.symm hl'
  have htrim_steps : ∀ p ∈ P,
      (none ∉ p → trim1 p = p ∧ steps (trim1 p) = steps p) ∧
      (none ∈ p → (↑(steps p) : Multiset (Sym2 (Option V))) = s(none, some b) ::ₘ ↑(steps (trim1 p))) := by
    intro p hp
    have hsp := hP.1 p hp
    have hne : p ≠ [] := by intro h; rw [h] at hsp; simp [SimplePath] at hsp
    have hnin := hno_in p hp
    constructor
    · intro hno
      have h1 : p.head hne ≠ none := fun h => hno (h ▸ List.head_mem hne)
      have h2 : p.getLast hne ≠ none := fun h => hno (h ▸ List.getLast_mem hne)
      have heq : trim1 p = p := by dsimp only [trim1]; rw [dif_pos hne, if_neg h1, if_neg h2]
      exact ⟨heq, congrArg steps heq⟩
    · intro hmem
      cases p with
      | nil => exact (hne rfl).elim
      | cons a t =>
        cases t with
        | nil => simp [SimplePath] at hsp
        | cons c r =>
          have htne : c :: r ≠ [] := List.cons_ne_nil c r
          have hdecomp : a :: c :: r = a :: pathInside (a :: c :: r) ++ [(c :: r).getLast htne] := by
            simp only [pathInside, List.drop_succ_cons, List.drop_zero]
            exact congrArg (a :: ·) (List.dropLast_append_getLast htne).symm
          by_cases ha : a = none
          · subst ha
            have htr : trim1 (none :: c :: r) = c :: r := by simp [trim1]
            have hc_eq : c = some b := by
              have hedge : s(none, c) ∈ (attachLeaf G b).edgeSet := hsp.2.2 _ List.mem_cons_self
              cases c with
              | none => exact hedge.elim
              | some u => exact congrArg some hedge
            rw [htr, steps_cons_cons, hc_eq]; rfl
          · have hlast_eq : (a :: c :: r).getLast (List.cons_ne_nil _ _) = none := by
              rw [hdecomp, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at hmem
              rcases hmem with h1 | h1 | h1
              · exact (ha h1.symm).elim
              · exact (hnin h1).elim
              · rw [List.getLast_cons htne]; exact h1.symm
            have htr : trim1 (a :: c :: r) = (a :: c :: r).dropLast := by simp [trim1, ha, hlast_eq]
            have hdl_ne : (a :: c :: r).dropLast ≠ [] := by
              rw [List.dropLast_cons_of_ne_nil htne]; exact List.cons_ne_nil _ _
            have hfull : a :: c :: r = (a :: c :: r).dropLast ++ [none] := by
              rw [← hlast_eq]; exact (List.dropLast_append_getLast (List.cons_ne_nil a (c :: r))).symm
            have hstep_full : steps (a :: c :: r) =
                steps (a :: c :: r).dropLast ++ [s((a :: c :: r).dropLast.getLast hdl_ne, none)] := by
              conv_lhs => rw [hfull]
              exact steps_snoc hdl_ne none
            have hprev_eq : (a :: c :: r).dropLast.getLast hdl_ne = some b := by
              have hedge : s((a :: c :: r).dropLast.getLast hdl_ne, none) ∈ (attachLeaf G b).edgeSet := by
                apply hsp.2.2
                rw [hstep_full]
                exact List.mem_append_right _ List.mem_cons_self
              cases hprev : (a :: c :: r).dropLast.getLast hdl_ne with
              | none => rw [hprev] at hedge; exact hedge.elim
              | some u => rw [hprev] at hedge; exact congrArg some hedge
            rw [htr, hstep_full, hprev_eq, Sym2.eq_swap]
            simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.add_cons, Multiset.add_zero]
  -- Count how many paths in `P` contain `none` — EXACTLY ONE (since `ends P none = 1` and `inside P none = 0`)!
  have hmem_iff_end : ∀ p ∈ P, none ∈ p ↔ 0 < ends [p] none := by
    intro p hp
    have hsp := hP.1 p hp
    have hnin := hno_in p hp
    cases p with
    | nil => simp [SimplePath] at hsp
    | cons a t =>
      cases t with
      | nil => simp [SimplePath] at hsp
      | cons c r =>
        have htne : c :: r ≠ [] := List.cons_ne_nil c r
        have hdecomp : a :: c :: r = a :: pathInside (a :: c :: r) ++ [(c :: r).getLast htne] := by
          simp only [pathInside, List.drop_succ_cons, List.drop_zero]
          exact congrArg (a :: ·) (List.dropLast_append_getLast htne).symm
        have hpe := pathEnds_cons_cons a c r
        simp only [ends, List.flatMap_cons, List.flatMap_nil, List.append_nil, hpe, List.count_pos_iff]
        constructor
        · intro h
          rw [hdecomp, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at h
          rcases h with h1 | h' | h1
          · simp [h1]
          · exact (hnin h').elim
          · simp [h1]
        · intro h; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
          rcases h with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (h' ▸ List.getLast_mem htne)
  -- Therefore the multiset of all trimmed steps + `s(none, some b)` equals `P.flatMap steps`!
  have hbag_trim : (↑(P.flatMap steps) : Multiset (Sym2 (Option V))) =
      s(none, some b) ::ₘ ↑((P.map trim1).flatMap steps) := by
    have hgen : ∀ (L : List (List (Option V))),
        (∀ p ∈ L, (none ∉ p → steps (trim1 p) = steps p) ∧
          (none ∈ p → (↑(steps p) : Multiset (Sym2 (Option V))) = s(none, some b) ::ₘ ↑(steps (trim1 p)))) →
        (∀ p ∈ L, (none ∈ p ↔ 0 < ends [p] none)) →
        (∀ p ∈ L, ends [p] none ≤ 1) →
        (↑(L.flatMap steps) : Multiset (Sym2 (Option V))) =
          Multiset.replicate (ends L none) s(none, some b) + ↑((L.map trim1).flatMap steps) := by
      intro L
      induction L with
      | nil => intro _ _ _; simp [ends]
      | cons p t ih =>
        intro htr hiff hle1
        have hp1 := htr p List.mem_cons_self
        have hp2 := hiff p List.mem_cons_self
        have hp3 := hle1 p List.mem_cons_self
        have iht := ih (fun q hq => htr q (List.mem_cons_of_mem p hq))
          (fun q hq => hiff q (List.mem_cons_of_mem p hq))
          (fun q hq => hle1 q (List.mem_cons_of_mem p hq))
        have hends_cons : ends (p :: t) none = ends [p] none + ends t none := by
          simp only [ends, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
        simp only [List.flatMap_cons, List.map_cons, hends_cons]
        rw [← Multiset.coe_add, ← Multiset.coe_add, iht]
        by_cases hm_p : none ∈ p
        · have hc1 : ends [p] none = 1 := by have := hp2.mp hm_p; omega
          rw [hc1, hp1.2 hm_p, Multiset.replicate_add]
          simp only [Multiset.replicate_one, Multiset.singleton_add, Multiset.cons_add]
          ac_rfl
        · have hc0 : ends [p] none = 0 := by
            by_contra hpos; exact hm_p (hp2.mpr (by omega))
          rw [hc0, Nat.zero_add, hp1.1 hm_p]
          ac_rfl
    have hle1 : ∀ p ∈ P, ends [p] none ≤ 1 := by
      intro p hp
      have hsp := hP.1 p hp
      cases p with
      | nil => simp [SimplePath] at hsp
      | cons a t =>
        cases t with
        | nil => simp [SimplePath] at hsp
        | cons c r =>
          have htne : c :: r ≠ [] := List.cons_ne_nil c r
          have ha_ne : a ≠ (c :: r).getLast htne := by
            obtain ⟨ha_not, _⟩ := List.nodup_cons.mp hsp.2.1
            exact fun h => ha_not (h ▸ List.getLast_mem htne)
          have hpe := pathEnds_cons_cons a c r
          simp only [ends, List.flatMap_cons, List.flatMap_nil, List.append_nil, hpe,
            List.count_cons, List.count_nil, beq_iff_eq]
          by_cases h1 : a = none <;> by_cases h2 : (c :: r).getLast htne = none
          · exact (ha_ne (h1.trans h2.symm)).elim
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
    have hmain := hgen P (fun p hp => ⟨fun hno => ((htrim_steps p hp).1 hno).2,
        (htrim_steps p hp).2⟩) hmem_iff_end hle1
    rw [hends1, Multiset.replicate_one, Multiset.singleton_add] at hmain
    exact hmain
  -- Filter trimmed paths to length `≥ 2` and pull back via `pullOption`!
  let Q := (P.map trim1).filter fun q => decide (2 ≤ q.length)
  let R := Q.map pullOption
  have hQ_len : R.length ≤ P.length := by
    calc R.length = Q.length := by simp [R]
      _ ≤ (P.map trim1).length := List.length_filter_le _ _
      _ = P.length := by simp
  have hQ_steps : Q.flatMap steps = (P.map trim1).flatMap steps := by
    have hgen : ∀ L : List (List (Option V)),
        (L.filter fun q => decide (2 ≤ q.length)).flatMap steps = L.flatMap steps := by
      intro L; induction L with
      | nil => rfl
      | cons q t ih =>
        rw [List.filter_cons, List.flatMap_cons]
        by_cases h2 : 2 ≤ q.length
        · rw [if_pos (decide_eq_true h2), List.flatMap_cons, ih]
        · rw [if_neg (by simpa using h2), ih]
          have hst : steps q = [] := by
            cases q with
            | nil => rfl
            | cons a r => cases r with | nil => rfl | cons _ _ => simp at h2
          rw [hst, List.nil_append]
    exact hgen (P.map trim1)
  have hQ_no_none : ∀ q ∈ Q, none ∉ q := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    exact htrim_no_none p hp
  have hR_map_steps : (R.flatMap steps).map (Sym2.map some) = Q.flatMap steps := by
    have hgen : ∀ L : List (List (Option V)), (∀ q ∈ L, none ∉ q) →
        ((L.map pullOption).flatMap steps).map (Sym2.map some) = L.flatMap steps := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons q t ih =>
        intro hall
        simp only [List.map_cons, List.flatMap_cons, List.map_append]
        rw [← map_steps, map_some_pullOption (hall q List.mem_cons_self),
          ih fun q' hq' => hall q' (List.mem_cons_of_mem q hq')]
    exact hgen Q hQ_no_none
  have htrim_nd : (Q.flatMap steps).Nodup := by
    rw [hQ_steps]
    have hnd_all : (↑(P.flatMap steps) : Multiset (Sym2 (Option V))).Nodup := Multiset.coe_nodup.mpr hP.2.1
    rw [hbag_trim, Multiset.nodup_cons] at hnd_all
    exact Multiset.coe_nodup.mp hnd_all.2
  have htrim_mem : ∀ e : Sym2 (Option V), e ∈ Q.flatMap steps ↔
      e ∈ (attachLeaf G b).edgeSet ∧ e ≠ s(none, some b) := by
    intro e
    have hnd_all : (↑(P.flatMap steps) : Multiset (Sym2 (Option V))).Nodup := Multiset.coe_nodup.mpr hP.2.1
    rw [hbag_trim, Multiset.nodup_cons] at hnd_all
    rw [hQ_steps]
    have hmem_all : e ∈ (attachLeaf G b).edgeSet ↔ e = s(none, some b) ∨ e ∈ (P.map trim1).flatMap steps := by
      rw [← hP.2.2 e]
      have := iff_of_eq (congrArg (e ∈ ·) hbag_trim)
      simpa only [Multiset.mem_coe, Multiset.mem_cons] using this
    constructor
    · intro he
      refine ⟨hmem_all.mpr (Or.inr he), fun hEq => hnd_all.1 (hEq ▸ he)⟩
    · rintro ⟨h1, hne⟩
      rcases hmem_all.mp h1 with rfl | h2
      · exact (hne rfl).elim
      · exact h2
  have hR_acc : Accounts G (R.flatMap steps) := by
    refine ⟨?_, fun e => ?_⟩
    · rw [← hR_map_steps] at htrim_nd
      exact List.Nodup.of_map (Sym2.map some) htrim_nd
    · have hinj : Function.Injective (Sym2.map (some : V → Option V)) := Sym2.map.injective (Option.some_injective V)
      rw [← List.mem_map_of_injective hinj, hR_map_steps, htrim_mem]
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      simp only [Sym2.map_mk, mem_edgeSet, attachLeaf, ne_eq, Sym2.eq_iff,
        reduceCtorEq, false_and, and_false, or_self, not_false_eq_true, and_true]
  refine ⟨R, ⟨fun r hr => ?_, hR_acc⟩, hQ_len⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  have hq_len : 2 ≤ q.length := decide_eq_true_eq.mp (List.mem_filter.mp hq).2
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
  have hq_nd : (trim1 p).Nodup := by
    have hnd := (hP.1 p hp).2.1
    dsimp only [trim1]; split_ifs
    · exact hnd.tail
    · exact hnd.sublist (List.dropLast_sublist _)
    · exact hnd
    · exact List.nodup_nil
  refine ⟨by rw [pullOption_length (hQ_no_none _ hq)]; exact hq_len,
    pullOption_nodup (hQ_no_none _ hq) hq_nd, fun e he => ?_⟩
  exact (hR_acc.2 e).mp (List.mem_flatMap.mpr ⟨pullOption (trim1 p), hr, he⟩)

/-- **Subdivision Suppression Lemma (`BOUND_33_50_COMPLETE.md` §3 / `LEAN_33_50_BLUEPRINT.md`):**
    If `H : SimpleGraph (Option V)` has `none` of degree 2 adjacent ONLY to `some x` and `some z`
    (`x ≠ z`, `¬ G.Adj x z`), agrees with `G` on `some _`, and `P` is a path decomposition of `H`
    with `ends P none = 0`, then suppressing `none` yields a path decomposition of `G + {x, z}`
    with the SAME length! -/
lemma suppress_subdivision [Fintype V] (G : SimpleGraph V) (x z : V) (hxz : x ≠ z) (hnot : ¬ G.Adj x z)
    (H : SimpleGraph (Option V))
    (hH_some : ∀ a b : V, H.Adj (some a) (some b) ↔ G.Adj a b)
    (hH_none : ∀ a : V, H.Adj none (some a) ↔ a = x ∨ a = z)
    (P : List (List (Option V))) (hP : PathDecomposition H P) (hend0 : ends P none = 0) :
    ∃ R : List (List V), PathDecomposition (addEdges G {s(x, z)}) R ∧ R.length = P.length := by
  have hm : Mixed H P [] := (pathDecomposition_iff_mixed_nil H P).mp hP
  have hdeg_none : (nbr H none).card = 2 := by
    have heq : nbr H none = {some x, some z} := by
      ext y; cases y with
      | none => simp [mem_nbr]
      | some a => simp [mem_nbr, hH_none]
    rw [heq, card_pair (fun h => hxz (Option.some.inj h))]
  have hinc := mixed_degree_eq hm none
  rw [hdeg_none, hend0] at hinc
  have hins1 : inside P none = 1 := by simp [visits] at hinc; omega
  have hno_end : ∀ p ∈ P, none ∉ pathEnds p := fun p hp hmem => by
    have hpos : 0 < ends P none := by
      simp only [ends, List.count_pos_iff]; exact List.mem_flatMap.mpr ⟨p, hp, hmem⟩
    omega
  -- Simply erase `none` from every path via `pullOption`!
  let R := P.map pullOption
  -- For any `p ∈ P` NOT containing `none`, `steps (pullOption p)` maps to `steps p`.
  -- For any `p ∈ P` containing `none` (internally), erasing `none` replaces `[s(some x, none), s(none, some z)]` by `[s(x, z)]`!
  have hpull_eq : ∀ p ∈ P,
      (none ∉ p → (steps (pullOption p)).map (Sym2.map some) = steps p ∧ 2 ≤ (pullOption p).length) ∧
      (none ∈ p → (↑((steps (pullOption p)).map (Sym2.map some)) : Multiset (Sym2 (Option V))) +
          {s(none, some x), s(none, some z)} =
          s(some x, some z) ::ₘ ↑(steps p) ∧ 2 ≤ (pullOption p).length) := by
    intro p hp
    have hsp := hP.1 p hp
    have hne_end := hno_end p hp
    constructor
    · intro hno
      refine ⟨by rw [← map_steps, map_some_pullOption hno], by rw [pullOption_length hno]; exact hsp.1⟩
    · intro hmem
      obtain ⟨L, T, hp_eq, hnoL, hnoT, _, _, _⟩ := split_at_mem hsp.2.1 hmem
      have hLne : L ≠ [] := by
        intro hL0; subst hL0; rw [hp_eq] at hne_end
        apply hne_end; simp [pathEnds]
      have hTne : T ≠ [] := by
        intro hT0; subst hT0; rw [hp_eq] at hne_end
        apply hne_end; simp [pathEnds]
      have hpull_p : pullOption p = pullOption L ++ pullOption T := by
        rw [hp_eq]
        have hgen : ∀ (A B : List (Option V)), none ∉ A → pullOption (A ++ none :: B) = pullOption A ++ pullOption B := by
          intro A B; induction A with
          | nil => intro _; rfl
          | cons a r ih =>
            intro hnoA; cases a with
            | none => exact (hnoA List.mem_cons_self).elim
            | some u =>
              simp only [List.cons_append, pullOption]
              exact congrArg (u :: ·) (ih fun h => hnoA (List.mem_cons_of_mem _ h))
        exact hgen L T hnoL
      have hlen_p : 2 ≤ (pullOption p).length := by
        rw [hpull_p, List.length_append, pullOption_length hnoL, pullOption_length hnoT]
        have h1 : 1 ≤ L.length := List.length_pos_iff.mpr hLne
        have h2 : 1 ≤ T.length := List.length_pos_iff.mpr hTne
        omega
      -- Identify `u := L.getLast hLne` and `v := T.head hTne`: they are distinct neighbours of `none`, so `{u, v} = {some x, some z}`!
      let u := L.getLast hLne
      let v := T.head hTne
      have hu_ne : u ≠ none := fun h => hnoL (h ▸ List.getLast_mem hLne)
      have hv_ne : v ≠ none := fun h => hnoT (h ▸ List.head_mem hTne)
      obtain ⟨u0, hu0⟩ := Option.ne_none_iff_exists'.mp hu_ne
      obtain ⟨v0, hv0⟩ := Option.ne_none_iff_exists'.mp hv_ne
      have hsteps_p : steps p = steps L ++ s(u, none) :: s(none, v) :: steps T := by
        rw [hp_eq, steps_append_of_ne_nil hLne (List.cons_ne_nil none T)]
        cases hT : T with
        | nil => exact (hTne hT).elim
        | cons t0 tr =>
          have hv_t0 : v = t0 := by simp [v, hT]
          rw [steps_cons_cons, List.head_cons, hv_t0]
      have hstep_pull : (steps (pullOption p)).map (Sym2.map some) = steps L ++ s(u, v) :: steps T := by
        rw [hpull_p, ← map_steps, List.map_append, map_some_pullOption hnoL, map_some_pullOption hnoT]
        exact steps_append_of_ne_nil hLne hTne
      have hHu : H.Adj none u := by
        have hm1 : s(u, none) ∈ steps p := by rw [hsteps_p]; simp
        exact (hsp.2.2 _ hm1).symm
      have hHv : H.Adj none v := by
        have hm2 : s(none, v) ∈ steps p := by rw [hsteps_p]; simp
        exact hsp.2.2 _ hm2
      have huv_ne : u ≠ v := by
        have hnd := hsp.2.1
        rw [hp_eq, List.nodup_append] at hnd
        intro heq
        exact hnd.2.2 u (List.getLast_mem hLne) v (List.mem_cons_of_mem none (List.head_mem hTne)) heq
      rw [hu0] at hHu; rw [hv0] at hHv
      have hu_xz := (hH_none u0).mp hHu
      have hv_xz := (hH_none v0).mp hHv
      have hpair_eq : (u0 = x ∧ v0 = z) ∨ (u0 = z ∧ v0 = x) := by
        rcases hu_xz with rfl | rfl <;> rcases hv_xz with rfl | rfl
        · exact (huv_ne (hu0.trans hv0.symm)).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (huv_ne (hu0.trans hv0.symm)).elim
      refine ⟨?_, hlen_p⟩
      rw [hstep_pull, hsteps_p]
      rcases hpair_eq with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
      · rw [hu_eq] at hu0; rw [hv_eq] at hv0
        rw [hu0, hv0]
        change (↑(steps L ++ s(some x, some z) :: steps T) : Multiset (Sym2 (Option V))) +
            (s(none, some x) ::ₘ s(none, some z) ::ₘ 0) =
            s(some x, some z) ::ₘ ↑(steps L ++ s(some x, none) :: s(none, some z) :: steps T)
        simp only [← Multiset.coe_add, ← Multiset.cons_coe, Sym2.eq_swap (a := some x) (b := none),
          Multiset.add_cons, Multiset.add_zero]
        rw [Multiset.cons_swap s(none, some z) s(some x, some z),
          Multiset.cons_swap s(none, some x) s(some x, some z)]
      · rw [hu_eq] at hu0; rw [hv_eq] at hv0
        rw [hu0, hv0]
        change (↑(steps L ++ s(some z, some x) :: steps T) : Multiset (Sym2 (Option V))) +
            (s(none, some x) ::ₘ s(none, some z) ::ₘ 0) =
            s(some x, some z) ::ₘ ↑(steps L ++ s(some z, none) :: s(none, some x) :: steps T)
        simp only [← Multiset.coe_add, ← Multiset.cons_coe,
          Sym2.eq_swap (a := some z) (b := none), Sym2.eq_swap (a := some z) (b := some x),
          Multiset.add_cons, Multiset.add_zero]
        rw [Multiset.cons_swap s(none, some z) s(some x, some z),
          Multiset.cons_swap s(none, some x) s(some x, some z),
          Multiset.cons_swap s(none, some x) s(none, some z)]
  -- Exactly ONE path in `P` contains `none` (since `inside P none = 1` and `ends P none = 0`)!
  have hmem_iff_in : ∀ p ∈ P, none ∈ p ↔ inside [p] none = 1 := by
    intro p hp
    have hsp := hP.1 p hp
    have hne_end := hno_end p hp
    have hle1 : inside [p] none ≤ 1 := inside_singleton_le_one hsp.2.1 none
    cases p with
    | nil => simp [SimplePath] at hsp
    | cons a t =>
      cases t with
      | nil => simp [SimplePath] at hsp
      | cons c r =>
        have htne : c :: r ≠ [] := List.cons_ne_nil c r
        have hdecomp : a :: c :: r = a :: pathInside (a :: c :: r) ++ [(c :: r).getLast htne] := by
          simp only [pathInside, List.drop_succ_cons, List.drop_zero]
          exact congrArg (a :: ·) (List.dropLast_append_getLast htne).symm
        have hpe := pathEnds_cons_cons a c r
        rw [hpe] at hne_end
        have ha_ne : none ≠ a := fun h => hne_end (by simp [h])
        have hl_ne : none ≠ (c :: r).getLast htne := fun h => hne_end (by simp [h])
        constructor
        · intro h
          rw [hdecomp, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at h
          rcases h with h1 | h1 | h1
          · exact (ha_ne h1).elim
          · have hpos : 0 < inside [a :: c :: r] none := by
              simp only [inside, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_pos_iff]
              exact h1
            omega
          · exact (hl_ne h1).elim
        · intro h1
          have h1' : none ∈ pathInside (a :: c :: r) := by
            have hpos : 0 < inside [a :: c :: r] none := by omega
            simp only [inside, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_pos_iff] at hpos
            exact hpos
          rw [hdecomp, List.cons_append, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl h1')
  have hbag_R : (↑((R.flatMap steps).map (Sym2.map some)) : Multiset (Sym2 (Option V))) +
      {s(none, some x), s(none, some z)} = s(some x, some z) ::ₘ ↑(P.flatMap steps) := by
    have hgen : ∀ L : List (List (Option V)),
        (∀ p ∈ L, (none ∉ p → (steps (pullOption p)).map (Sym2.map some) = steps p) ∧
          (none ∈ p → (↑((steps (pullOption p)).map (Sym2.map some)) : Multiset (Sym2 (Option V))) +
            {s(none, some x), s(none, some z)} = s(some x, some z) ::ₘ ↑(steps p))) →
        (∀ p ∈ L, none ∈ p ↔ inside [p] none = 1) →
        (∀ p ∈ L, inside [p] none ≤ 1) →
        (↑(((L.map pullOption).flatMap steps).map (Sym2.map some)) : Multiset (Sym2 (Option V))) +
          Multiset.replicate (inside L none) s(none, some x) +
          Multiset.replicate (inside L none) s(none, some z) =
          Multiset.replicate (inside L none) s(some x, some z) + ↑(L.flatMap steps) := by
      intro L; induction L with
      | nil => intro _ _ _; simp [inside]
      | cons p t ih =>
        intro h1 h2 h3
        have iht := ih (fun q hq => h1 q (List.mem_cons_of_mem p hq))
          (fun q hq => h2 q (List.mem_cons_of_mem p hq))
          (fun q hq => h3 q (List.mem_cons_of_mem p hq))
        have hins_cons : inside (p :: t) none = inside [p] none + inside t none := by
          simp only [inside, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
        simp only [List.map_cons, List.flatMap_cons, List.map_append, hins_cons]
        rw [← Multiset.coe_add, ← Multiset.coe_add]
        by_cases hmp : none ∈ p
        · have hc1 : inside [p] none = 1 := (h2 p List.mem_cons_self).mp hmp
          have hpair := (h1 p List.mem_cons_self).2 hmp
          rw [hc1, Multiset.replicate_add, Multiset.replicate_add, Multiset.replicate_add]
          simp only [Multiset.replicate_one, Multiset.singleton_add]
          have hpair' : (↑((steps (pullOption p)).map (Sym2.map some)) : Multiset (Sym2 (Option V))) +
              s(none, some x) ::ₘ s(none, some z) ::ₘ 0 = s(some x, some z) ::ₘ ↑(steps p) := hpair
          calc
            (↑((steps (pullOption p)).map (Sym2.map some)) : Multiset (Sym2 (Option V))) +
              ↑(((t.map pullOption).flatMap steps).map (Sym2.map some)) +
              (s(none, some x) ::ₘ Multiset.replicate (inside t none) s(none, some x)) +
              (s(none, some z) ::ₘ Multiset.replicate (inside t none) s(none, some z))
              = ((↑((steps (pullOption p)).map (Sym2.map some)) : Multiset (Sym2 (Option V))) +
                  s(none, some x) ::ₘ s(none, some z) ::ₘ 0) +
                (↑(((t.map pullOption).flatMap steps).map (Sym2.map some)) +
                  Multiset.replicate (inside t none) s(none, some x) +
                  Multiset.replicate (inside t none) s(none, some z)) := by
                  simp only [Multiset.add_cons, Multiset.cons_add, Multiset.add_zero]
                  rw [Multiset.cons_swap]; ac_rfl
            _ = (s(some x, some z) ::ₘ ↑(steps p)) +
                (Multiset.replicate (inside t none) s(some x, some z) + ↑(t.flatMap steps)) := by
                  rw [hpair', iht]
            _ = (s(some x, some z) ::ₘ Multiset.replicate (inside t none) s(some x, some z)) +
                (↑(steps p) + ↑(t.flatMap steps)) := by
                  simp only [Multiset.cons_add]; ac_rfl
        · have hc0 : inside [p] none = 0 := by
            have hle := h3 p List.mem_cons_self
            by_contra hne; exact hmp ((h2 p List.mem_cons_self).mpr (by omega))
          rw [hc0, Nat.zero_add, (h1 p List.mem_cons_self).1 hmp]
          calc
            (↑(steps p) : Multiset (Sym2 (Option V))) +
              ↑(((t.map pullOption).flatMap steps).map (Sym2.map some)) +
              Multiset.replicate (inside t none) s(none, some x) +
              Multiset.replicate (inside t none) s(none, some z)
              = ↑(steps p) +
                (↑(((t.map pullOption).flatMap steps).map (Sym2.map some)) +
                  Multiset.replicate (inside t none) s(none, some x) +
                  Multiset.replicate (inside t none) s(none, some z)) := by ac_rfl
            _ = ↑(steps p) +
                (Multiset.replicate (inside t none) s(some x, some z) + ↑(t.flatMap steps)) := by
                  rw [iht]
            _ = Multiset.replicate (inside t none) s(some x, some z) +
                (↑(steps p) + ↑(t.flatMap steps)) := by ac_rfl
    have hmain := hgen P (fun p hp => ⟨fun hno => ((hpull_eq p hp).1 hno).1,
        fun hmem => ((hpull_eq p hp).2 hmem).1⟩) hmem_iff_in
      (fun p hp => inside_singleton_le_one (hP.1 p hp).2.1 none)
    rw [hins1, add_assoc] at hmain
    simpa only [Multiset.replicate_one, Multiset.singleton_add, Multiset.insert_eq_cons] using hmain
  -- From `hbag_R`, deduce `Accounts (addEdges G {s(x, z)}) (R.flatMap steps)`!
  have hxz_notH : s(some x, some z) ∉ P.flatMap steps := by
    rw [hP.2.2, mem_edgeSet, hH_some]; exact hnot
  have hrhs_nd : (s(some x, some z) ::ₘ (↑(P.flatMap steps) : Multiset (Sym2 (Option V)))).Nodup :=
    Multiset.nodup_cons.mpr ⟨by simpa using hxz_notH, Multiset.coe_nodup.mpr hP.2.1⟩
  have hmap_nd : ((R.flatMap steps).map (Sym2.map some)).Nodup := by
    rw [← hbag_R] at hrhs_nd
    exact Multiset.coe_nodup.mp (Multiset.nodup_of_le (Multiset.le_add_right _ _) hrhs_nd)
  have hR_acc : Accounts (addEdges G {s(x, z)}) (R.flatMap steps) := by
    refine ⟨List.Nodup.of_map (Sym2.map some) hmap_nd, fun e => ?_⟩
    have hinj : Function.Injective (Sym2.map (some : V → Option V)) := Sym2.map.injective (Option.some_injective V)
    rw [← List.mem_map_of_injective hinj]
    rcases sym2_exists_eq e with ⟨a, b, rfl⟩
    simp only [Sym2.map_mk]
    have hmem_bag := iff_of_eq (congrArg (s(some a, some b) ∈ ·) hbag_R)
    simp only [Multiset.mem_add, Multiset.mem_coe, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Sym2.eq_iff, reduceCtorEq, false_and, and_false, or_self, or_false] at hmem_bag
    rw [hmem_bag, hP.2.2, mem_edgeSet, mem_edgeSet, hH_some, addEdges]
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, Option.some.injEq]
    constructor
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hG)
      · exact Or.inr ⟨hxz, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hxz.symm, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl hG
    · rintro (hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inr hG
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
  refine ⟨R, ⟨fun r hr => ?_, hR_acc⟩, by simp [R]⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  have hlen : 2 ≤ (pullOption p).length := by
    by_cases hmp : none ∈ p
    · exact ((hpull_eq p hp).2 hmp).2
    · exact ((hpull_eq p hp).1 hmp).2
  have hnd : (pullOption p).Nodup := by
    have hnd_p := (hP.1 p hp).2.1
    have hgen : ∀ l : List (Option V), l.Nodup → (pullOption l).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons y t ih =>
        intro hndl
        obtain ⟨hy, hndt⟩ := List.nodup_cons.mp hndl
        cases y with
        | none => exact ih hndt
        | some u =>
          refine List.nodup_cons.mpr ⟨fun hu => hy ?_, ih hndt⟩
          have hgen2 : ∀ (r : List (Option V)) (u : V), u ∈ pullOption r → some u ∈ r := by
            intro r u; induction r with
            | nil => intro h; simp [pullOption] at h
            | cons w s ihs =>
              cases w with
              | none => intro h; exact List.mem_cons_of_mem none (ihs h)
              | some v =>
                intro h; rcases List.mem_cons.mp h with rfl | h'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ihs h')
          exact hgen2 t u hu
    exact hgen p hnd_p
  exact ⟨hlen, hnd, fun e he => (hR_acc.2 e).mp (List.mem_flatMap.mpr ⟨pullOption p, hr, he⟩)⟩

end OptionOps

/-! ## Section 5: Official Walk & `SimpleGraph.IsDecomposition` Bridge -/

section OfficialBridge

variable {V : Type*}

/-- Helper: convert any nonempty `Nodup` list whose steps lie in `G.edgeSet` into a Mathlib
    `G.Walk u v` that is a `Walk.IsPath` with exact support `p` and exact edge list `steps p`! -/
lemma list_to_walk_of_ne_nil {G : SimpleGraph V} :
    ∀ (p : List V) (hne : p ≠ []), p.Nodup → (∀ e ∈ steps p, e ∈ G.edgeSet) →
      ∃ (w : G.Walk (p.head hne) (p.getLast hne)),
        w.IsPath ∧ w.support = p ∧ w.edges = steps p := by
  intro p
  induction p with
  | nil => intro hne; exact (hne rfl).elim
  | cons a t ih =>
    intro _ hnd hst
    cases t with
    | nil =>
      refine ⟨Walk.nil, Walk.IsPath.nil, rfl, rfl⟩
    | cons b r =>
      have htne : b :: r ≠ [] := List.cons_ne_nil b r
      obtain ⟨ha_not, hndt⟩ := List.nodup_cons.mp hnd
      have hab : G.Adj a b := hst s(a, b) (by rw [steps_cons_cons]; exact List.mem_cons_self)
      obtain ⟨w0, hw0_path, hw0_supp, hw0_edges⟩ :=
        ih htne hndt (fun e he => hst e (by rw [steps_cons_cons]; exact List.mem_cons_of_mem _ he))
      let w0' : G.Walk b ((b :: r).getLast htne) := w0
      let hw : G.Walk a ((b :: r).getLast htne) := Walk.cons hab w0'
      have hsupp : hw.support = a :: b :: r := by
        change (Walk.cons hab w0').support = a :: b :: r
        rw [Walk.support_cons]
        exact congrArg (a :: ·) hw0_supp
      have hpath : hw.IsPath := by
        rw [Walk.isPath_def, hsupp]; exact hnd
      have hedges : hw.edges = steps (a :: b :: r) := by
        change (Walk.cons hab w0').edges = s(a, b) :: steps (b :: r)
        rw [Walk.edges_cons]
        exact congrArg (s(a, b) :: ·) hw0_edges
      exact ⟨hw, hpath, hsupp, hedges⟩

/-- Convert any `SimplePath G p` into a Mathlib `G.Walk u v` path subgraph with exact edge set `steps p`! -/
lemma simplePath_to_walk {G : SimpleGraph V} {p : List V} (hp : SimplePath G p) :
    ∃ (u v : V) (w : G.Walk u v),
      w.IsPath ∧ w.support = p ∧
      (∀ e, e ∈ w.toSubgraph.edgeSet ↔ e ∈ steps p) ∧
      w.toSubgraph.edgeSet.Nonempty := by
  have hne : p ≠ [] := by intro h; rw [h] at hp; simp [SimplePath] at hp
  obtain ⟨w, hpath, hsupp, hedges⟩ := list_to_walk_of_ne_nil p hne hp.2.1 hp.2.2
  have hnon : w.toSubgraph.edgeSet.Nonempty := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons a t =>
      cases t with
      | nil => simp [SimplePath] at hp
      | cons b r =>
        refine ⟨s(a, b), ?_⟩
        rw [Walk.mem_edges_toSubgraph, hedges, steps_cons_cons]
        exact List.mem_cons_self
  exact ⟨p.head hne, p.getLast hne, w, hpath, hsupp,
    fun e => (Walk.mem_edges_toSubgraph w).trans (by rw [hedges]), hnon⟩

/-- **Official Bridge (`toOfficial`):**
    Every `PathDecomposition G P` converts losslessly into a `Finset G.Subgraph` satisfying
    official `SimpleGraph.IsDecomposition G D`, `Walk.IsPath` + `Walk.toSubgraph` (definitionally
    identical to `Erdos583.IsPathSubgraph`), nonempty edge sets, and exact cardinality `D.card = P.length`! -/
theorem toOfficial {G : SimpleGraph V} {P : List (List V)} (hP : PathDecomposition G P) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ H = w.toSubgraph) ∧
      SimpleGraph.IsDecomposition G D ∧
      (∀ H ∈ D, H.edgeSet.Nonempty) ∧
      D.card = P.length := by
  let mkSub : Fin P.length → G.Subgraph := fun i =>
    let p := P.get i
    have hp : SimplePath G p := hP.1 p (List.get_mem P i)
    let u := Classical.choose (simplePath_to_walk hp)
    let v := Classical.choose (Classical.choose_spec (simplePath_to_walk hp))
    let w := Classical.choose (Classical.choose_spec (Classical.choose_spec (simplePath_to_walk hp)))
    w.toSubgraph
  have hmk_spec : ∀ i : Fin P.length,
      (∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ mkSub i = w.toSubgraph) ∧
      (∀ e, e ∈ (mkSub i).edgeSet ↔ e ∈ steps (P.get i)) ∧
      (mkSub i).edgeSet.Nonempty := by
    intro i
    have hp : SimplePath G (P.get i) := hP.1 (P.get i) (List.get_mem P i)
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (simplePath_to_walk hp)))
    exact ⟨⟨_, _, _, hsp.1, rfl⟩, hsp.2.2.1, hsp.2.2.2⟩
  -- Distinct indices in `P` have disjoint step lists (by `(P.flatMap steps).Nodup`)!
  have hstep_disj : ∀ i j : Fin P.length, i ≠ j →
      Disjoint (mkSub i).edgeSet (mkSub j).edgeSet := by
    intro i j hne
    rw [Set.disjoint_left]
    intro e hei hej
    have hi : e ∈ steps (P.get i) := (hmk_spec i).2.1 e |>.mp hei
    have hj : e ∈ steps (P.get j) := (hmk_spec j).2.1 e |>.mp hej
    -- Derive contradiction from `(P.flatMap steps).Nodup`!
    have hnd : (P.flatMap steps).Nodup := hP.2.1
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
  have hmk_inj : Function.Injective mkSub := by
    intro i j hEq
    by_contra hne
    obtain ⟨e, he⟩ := (hmk_spec i).2.2
    exact Set.disjoint_left.mp (hstep_disj i j hne) he (hEq ▸ he)
  let D : Finset G.Subgraph := Finset.univ.image mkSub
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro H hH
    obtain ⟨i, _, rfl⟩ := mem_image.mp hH
    exact (hmk_spec i).1
  · intro H1 hH1 H2 hH2 hne
    obtain ⟨i1, _, rfl⟩ := mem_image.mp hH1
    obtain ⟨i2, _, rfl⟩ := mem_image.mp hH2
    exact hstep_disj i1 i2 (fun h => hne (congrArg mkSub h))
  · ext e
    simp only [Set.mem_iUnion, exists_prop, D, mem_image, mem_univ, true_and]
    rw [← hP.2.2 e, List.mem_flatMap]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, he⟩
      exact ⟨P.get i, List.get_mem P i, (hmk_spec i).2.1 e |>.mp he⟩
    · rintro ⟨p, hp, he⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨mkSub i, ⟨i, rfl⟩, (hmk_spec i).2.1 e |>.mpr he⟩
  · intro H hH
    obtain ⟨i, _, rfl⟩ := mem_image.mp hH
    exact (hmk_spec i).2.2
  · rw [Finset.card_image_of_injective _ hmk_inj, card_univ, Fintype.card_fin]

end OfficialBridge

end
end Gallai



