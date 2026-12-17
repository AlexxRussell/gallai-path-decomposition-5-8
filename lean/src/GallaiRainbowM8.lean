import GallaiBridge

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-!
# GallaiRainbowM8: Unfixed-Start Rainbow Path Lemma for `1 ≤ m ≤ 8` and Equal-Packet Cover

Proves the zero-computer unfixed-start rainbow path lemma (`rainbow_m8`) for `1 ≤ m ≤ 8`
edge-disjoint spanning cycles on a common vertex set `S`, together with the equal-vertex-set
packet covers (`equal_packet` and `equal_packet_list`).
-/

section Definitions

/-- `m` edge-disjoint simple cycles all spanning the same finite vertex set `S`. -/
def SpanningCycles {V : Type*} (S : Finset V) {m : ℕ} (C : Fin m → List V) : Prop :=
  (∀ i : Fin m, 3 ≤ (C i).length ∧ (C i).Nodup ∧ ∀ x, x ∈ C i ↔ x ∈ S) ∧
  (cyclesBag (List.ofFn C)).Nodup

/-- A simple path `p` with aligned distinct cycle colour labels for each of its steps. -/
def Rainbow {V : Type*} {m : ℕ} (C : Fin m → List V) (p : List V) (labels : List (Fin m)) : Prop :=
  p.Nodup ∧ labels.Nodup ∧ List.Forall₂ (fun e i => e ∈ cycleSteps (C i)) (steps p) labels

end Definitions

/-! ## Section 1: Pure List & Step Splitting Helpers -/

section ListHelpers

variable {V α β : Type*}

private lemma steps_cons_of_ne_nil {p : List V} (hp : p ≠ []) (x : V) :
    steps (x :: p) = s(x, p.head hp) :: steps p := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons y r => rfl

private lemma mem_steps_of_mem {p : List V} (h2 : 2 ≤ p.length) {v : V} (hv : v ∈ p) :
    ∃ w : V, s(v, w) ∈ steps p := by
  induction p with
  | nil => simp at h2
  | cons a t ih =>
    cases t with
    | nil => simp at h2
    | cons b r =>
      rcases List.mem_cons.mp hv with rfl | hbt
      · exact ⟨b, by rw [steps_cons_cons]; exact List.mem_cons_self⟩
      · rcases List.mem_cons.mp hbt with rfl | hr
        · exact ⟨a, by rw [steps_cons_cons, Sym2.eq_swap]; exact List.mem_cons_self⟩
        · have h2' : 2 ≤ (b :: r).length := by
            cases r with
            | nil => simp at hr
            | cons c s => simp
          obtain ⟨w, hw⟩ := ih h2' (List.mem_cons_of_mem b hr)
          exact ⟨w, by rw [steps_cons_cons]; exact List.mem_cons_of_mem _ hw⟩

private lemma append_cons_eq_of_nodup {A1 B1 A2 B2 : List α} {x : α}
    (hnd : (A1 ++ x :: B1).Nodup) (heq : A1 ++ x :: B1 = A2 ++ x :: B2) :
    A1 = A2 ∧ B1 = B2 := by
  induction A1 generalizing A2 with
  | nil =>
    cases A2 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.2⟩
    | cons a A2' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      obtain ⟨hx_not, _⟩ := List.nodup_cons.mp (by simpa only [List.nil_append] using hnd)
      rw [heq.2] at hx_not
      exact (hx_not (List.mem_append_right A2' List.mem_cons_self)).elim
  | cons a A1' ih =>
    rw [List.cons_append] at hnd
    obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
    cases A2 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rw [heq.1] at ha_not
      exact (ha_not (List.mem_append_right A1' List.mem_cons_self)).elim
    | cons a' A2' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨hA, hB⟩ := ih hnd' heq.2
      exact ⟨congrArg₂ List.cons heq.1 hA, hB⟩

private lemma forall₂_append {R : α → β → Prop} {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hxy _ ih => exact List.Forall₂.cons hxy ih

private lemma forall₂_reverse {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) : List.Forall₂ R a.reverse b.reverse := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons huv _ ih =>
    simpa only [List.reverse_cons] using forall₂_append ih (List.Forall₂.cons huv List.Forall₂.nil)

private lemma forall₂_exists_of_mem_left {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) {x : α} (hx : x ∈ a) :
    ∃ y ∈ b, R x y := by
  induction h with
  | nil => simp at hx
  | cons huv hrest ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, huv⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx'
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

private lemma forall₂_split_append_cons {R : α → β → Prop} {a1 a2 : List α} {x : α} {b : List β}
    (h : List.Forall₂ R (a1 ++ x :: a2) b) :
    ∃ b1 y b2, b = b1 ++ y :: b2 ∧ b1.length = a1.length ∧
      List.Forall₂ R a1 b1 ∧ R x y ∧ List.Forall₂ R a2 b2 := by
  induction a1 generalizing b with
  | nil =>
    cases h with
    | cons hxy hrest =>
      exact ⟨[], _, _, rfl, rfl, List.Forall₂.nil, hxy, hrest⟩
  | cons u a1' ih =>
    cases h with
    | cons huv hrest =>
      obtain ⟨b1', y, b2, rfl, hlen, h1, hxy, h2⟩ := ih hrest
      exact ⟨_ :: b1', y, b2, rfl, by simp [hlen], List.Forall₂.cons huv h1, hxy, h2⟩

private lemma forall₂_of_split {R : α → β → Prop} {a1 a2 : List α} {x : α}
    {b1 b2 : List β} {y : β}
    (h : List.Forall₂ R (a1 ++ x :: a2) (b1 ++ y :: b2)) (hlen : b1.length = a1.length) :
    List.Forall₂ R a1 b1 ∧ R x y ∧ List.Forall₂ R a2 b2 := by
  obtain ⟨b1', y', b2', heq, hlen', h1, hxy, h2⟩ := forall₂_split_append_cons h
  obtain ⟨rfl, htail⟩ := List.append_inj heq (hlen.trans hlen'.symm)
  obtain ⟨rfl, rfl⟩ := List.cons.inj htail
  exact ⟨h1, hxy, h2⟩

private lemma split_at_two_nonlast {p : List α} (hnd : p.Nodup) (hp : p ≠ [])
    {u1 u2 : α} (hu1 : u1 ∈ p) (hu2 : u2 ∈ p) (hne : u1 ≠ u2)
    (hl1 : u1 ≠ p.getLast hp) (hl2 : u2 ≠ p.getLast hp) :
    ∃ (a b y2 : α) (P1 P2 P3 : List α),
      ((a = u1 ∧ b = u2) ∨ (a = u2 ∧ b = u1)) ∧
      p = P1 ++ a :: (P2 ++ b :: y2 :: P3) := by
  obtain ⟨A, B, hpEq, _, _, hA_nd, hB_nd, _⟩ := split_at_mem hnd hu1
  have hu2' : u2 ∈ A ++ u1 :: B := hpEq ▸ hu2
  rcases List.mem_append.mp hu2' with hu2A | hu2B'
  · obtain ⟨P1, P2, hAEq, _, _, _, _, _⟩ := split_at_mem hA_nd hu2A
    have hBne : B ≠ [] := by
      intro hB0
      apply hl1
      have hlast : p.getLast hp =
          (A ++ [u1]).getLast (List.append_ne_nil_of_right_ne_nil A (List.cons_ne_nil u1 [])) := by
        congr 1; simpa [hB0] using hpEq
      rw [hlast, List.getLast_append_singleton]
    cases hB : B with
    | nil => exact (hBne hB).elim
    | cons y2 P3 =>
      refine ⟨u2, u1, y2, P1, P2, P3, Or.inr ⟨rfl, rfl⟩, ?_⟩
      rw [hpEq, hAEq, hB]
      simp [List.append_assoc]
  · rcases List.mem_cons.mp hu2B' with rfl | hu2B
    · exact (hne rfl).elim
    · obtain ⟨P2, B2, hBEq, _, _, _, _, _⟩ := split_at_mem hB_nd hu2B
      have hB2ne : B2 ≠ [] := by
        intro hB20
        apply hl2
        have hpEq' : p = (A ++ u1 :: P2) ++ [u2] := by
          rw [hpEq, hBEq, hB20]; simp [List.append_assoc]
        have hlast : p.getLast hp =
            ((A ++ u1 :: P2) ++ [u2]).getLast
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil u2 [])) := by
          congr 1
        rw [hlast, List.getLast_append_singleton]
      cases hB2 : B2 with
      | nil => exact (hB2ne hB2).elim
      | cons y2 P3 =>
        refine ⟨u1, u2, y2, A, P2, P3, Or.inl ⟨rfl, rfl⟩, ?_⟩
        rw [hpEq, hBEq, hB2]

private lemma list_ofFn_eq_map_finRange {n : ℕ} (f : Fin n → α) :
    List.ofFn f = (List.finRange n).map f := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp
  · simp

private lemma list_sum_map_nodup {l : List α} (hnd : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ k ∈ l.toFinset, f k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, hndt⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa only [List.mem_toFinset] using ha), ih hndt]

private lemma list_sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  rw [list_sum_map_nodup (List.nodup_finRange n) f]
  exact Finset.sum_congr (by ext k; simp) (fun _ _ => rfl)

private lemma list_perm_flatMap {l1 l2 : List α} (h : l1.Perm l2) (f : α → List β) :
    (l1.flatMap f).Perm (l2.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right (l.flatMap f) List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end ListHelpers

/-! ## Section 2: Spanning Cycle Neighbours and Edge Disjointness -/

section SpanningHelpers

variable {V : Type*}

private lemma spanning_edge_disjoint {S : Finset V} {m : ℕ} {C : Fin m → List V}
    (hC : SpanningCycles S C) {i j : Fin m} (hij : i ≠ j) {e : Sym2 V}
    (hi : e ∈ cycleSteps (C i)) (hj : e ∈ cycleSteps (C j)) : False := by
  have hnd : ((List.ofFn C).flatMap cycleSteps).Nodup := Multiset.coe_nodup.mp hC.2
  have hle1 : ((List.ofFn C).flatMap cycleSteps).count e ≤ 1 :=
    List.nodup_iff_count_le_one.mp hnd e
  have hcnt : ((List.ofFn C).flatMap cycleSteps).count e =
      ∑ k : Fin m, (cycleSteps (C k)).count e := by
    rw [list_count_flatMap, list_ofFn_eq_map_finRange, List.map_map]
    exact list_sum_map_finRange fun k => (cycleSteps (C k)).count e
  have h1 : 1 ≤ (cycleSteps (C i)).count e := List.count_pos_iff.mpr hi
  have h2 : 1 ≤ (cycleSteps (C j)).count e := List.count_pos_iff.mpr hj
  have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_ge : (cycleSteps (C i)).count e + (cycleSteps (C j)).count e ≤
      ∑ k : Fin m, (cycleSteps (C k)).count e := by
    calc (cycleSteps (C i)).count e + (cycleSteps (C j)).count e
        = ∑ k ∈ ({i, j} : Finset (Fin m)), (cycleSteps (C k)).count e := by
            rw [Finset.sum_pair hij]
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin m)), (cycleSteps (C k)).count e :=
            Finset.sum_le_sum_of_subset hsub
  omega

/-- Colour-`i` neighbours of vertex `x` in a spanning cycle family. -/
private def colorNbr [Fintype V] {m : ℕ} (C : Fin m → List V) (i : Fin m) (x : V) : Finset V :=
  Finset.univ.filter fun w => s(x, w) ∈ cycleSteps (C i)

private lemma mem_colorNbr [Fintype V] {m : ℕ} {C : Fin m → List V} {i : Fin m} {x w : V} :
    w ∈ colorNbr C i x ↔ s(x, w) ∈ cycleSteps (C i) := by
  simp [colorNbr]

private lemma colorNbr_card [Fintype V] {S : Finset V} {m : ℕ} {C : Fin m → List V}
    (hC : SpanningCycles S C) (i : Fin m) {x : V} (hx : x ∈ S) :
    (colorNbr C i x).card = 2 := by
  have hxC : x ∈ C i := ((hC.1 i).2.2 x).mpr hx
  obtain ⟨y, z, _, _, hyz, _, _, hiff⟩ := cycle_two_nbrs (hC.1 i).1 (hC.1 i).2.1 hxC
  have heq : colorNbr C i x = {y, z} := by
    ext w
    simp [mem_colorNbr, hiff]
  rw [heq, Finset.card_pair hyz]

private lemma colorNbr_subset_erase [Fintype V] {S : Finset V} {m : ℕ} {C : Fin m → List V}
    (hC : SpanningCycles S C) (i : Fin m) {x : V} (hx : x ∈ S) :
    colorNbr C i x ⊆ S.erase x := by
  have hxC : x ∈ C i := ((hC.1 i).2.2 x).mpr hx
  obtain ⟨y, z, hyC, hzC, _, hyx, hzx, hiff⟩ := cycle_two_nbrs (hC.1 i).1 (hC.1 i).2.1 hxC
  intro w hw
  rw [mem_colorNbr, hiff] at hw
  rcases hw with rfl | rfl
  · exact Finset.mem_erase.mpr ⟨hyx, ((hC.1 i).2.2 w).mp hyC⟩
  · exact Finset.mem_erase.mpr ⟨hzx, ((hC.1 i).2.2 w).mp hzC⟩

private lemma colorNbr_disjoint [Fintype V] {S : Finset V} {m : ℕ} {C : Fin m → List V}
    (hC : SpanningCycles S C) {i j : Fin m} (hij : i ≠ j) (x : V) :
    Disjoint (colorNbr C i x) (colorNbr C j x) := by
  rw [Finset.disjoint_left]
  intro w hwi hwj
  exact spanning_edge_disjoint hC hij (mem_colorNbr.mp hwi) (mem_colorNbr.mp hwj)

private lemma biUnion_colorNbr_card [Fintype V] {S : Finset V} {m : ℕ} {C : Fin m → List V}
    (hC : SpanningCycles S C) (F : Finset (Fin m)) {x : V} (hx : x ∈ S) :
    (F.biUnion fun i => colorNbr C i x).card = 2 * F.card := by
  rw [Finset.card_biUnion]
  · simp [colorNbr_card hC _ hx, mul_comm]
  · intro i _ j _ hij
    exact colorNbr_disjoint hC hij x

private lemma spanning_card_ge [Fintype V] {S : Finset V} {m : ℕ} (hm1 : 1 ≤ m)
    {C : Fin m → List V} (hC : SpanningCycles S C) :
    2 * m + 1 ≤ S.card := by
  let i0 : Fin m := ⟨0, hm1⟩
  have hne : C i0 ≠ [] := by
    intro h
    have hlen := (hC.1 i0).1
    rw [h] at hlen
    simp at hlen
  let x0 : V := (C i0).head hne
  have hx0S : x0 ∈ S := ((hC.1 i0).2.2 x0).mp (List.head_mem hne)
  have hsub : (Finset.univ.biUnion fun i : Fin m => colorNbr C i x0) ⊆ S.erase x0 := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨i, _, hwi⟩
    exact colorNbr_subset_erase hC i hx0S hwi
  have hcard := Finset.card_le_card hsub
  rw [biUnion_colorNbr_card hC Finset.univ hx0S, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem hx0S] at hcard
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x0, hx0S⟩
  omega

private lemma cycle_no_triangle [Fintype V] {S : Finset V} {m : ℕ} {C : Fin m → List V}
    (hC : SpanningCycles S C) (hS : 3 < S.card) (i : Fin m)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : s(a, b) ∈ cycleSteps (C i))
    (h2 : s(a, c) ∈ cycleSteps (C i))
    (h3 : s(b, c) ∈ cycleSteps (C i)) : False := by
  have haC : a ∈ C i := (mem_of_mem_cycleSteps h1).1
  have hclosed : ∀ x ∈ C i, (x = a ∨ x = b ∨ x = c) →
      ∀ w, s(x, w) ∈ cycleSteps (C i) → (w = a ∨ w = b ∨ w = c) := by
    intro x hx hPx w hxw
    obtain ⟨y, z, _, _, _, _, _, hiff⟩ := cycle_two_nbrs (hC.1 i).1 (hC.1 i).2.1 hx
    rcases hPx with rfl | rfl | rfl
    · have hb_yz := (hiff b).mp h1
      have hc_yz := (hiff c).mp h2
      have hw_yz := (hiff w).mp hxw
      rcases hb_yz with rfl | rfl <;> rcases hc_yz with rfl | rfl
      · exact (hbc rfl).elim
      · rcases hw_yz with rfl | rfl <;> tauto
      · rcases hw_yz with rfl | rfl <;> tauto
      · exact (hbc rfl).elim
    · have ha_yz := (hiff a).mp (by rw [Sym2.eq_swap]; exact h1)
      have hc_yz := (hiff c).mp h3
      have hw_yz := (hiff w).mp hxw
      rcases ha_yz with rfl | rfl <;> rcases hc_yz with rfl | rfl
      · exact (hac rfl).elim
      · rcases hw_yz with rfl | rfl <;> tauto
      · rcases hw_yz with rfl | rfl <;> tauto
      · exact (hac rfl).elim
    · have ha_yz := (hiff a).mp (by rw [Sym2.eq_swap]; exact h2)
      have hb_yz := (hiff b).mp (by rw [Sym2.eq_swap]; exact h3)
      have hw_yz := (hiff w).mp hxw
      rcases ha_yz with rfl | rfl <;> rcases hb_yz with rfl | rfl
      · exact (hab rfl).elim
      · rcases hw_yz with rfl | rfl <;> tauto
      · rcases hw_yz with rfl | rfl <;> tauto
      · exact (hab rfl).elim
  have hall : ∀ x ∈ C i, x = a ∨ x = b ∨ x = c :=
    cycle_closed_subset (hC.1 i).1 (hC.1 i).2.1 (fun x => x = a ∨ x = b ∨ x = c)
      ⟨a, haC, Or.inl rfl⟩ hclosed
  have hsub : S ⊆ ({a, b, c} : Finset V) := by
    intro x hxS
    have hxC : x ∈ C i := ((hC.1 i).2.2 x).mpr hxS
    rcases hall x hxC with rfl | rfl | rfl <;> simp
  have hle : S.card ≤ ({a, b, c} : Finset V).card := Finset.card_le_card hsub
  have h3card : ({a, b, c} : Finset V).card ≤ 3 := by
    calc ({a, b, c} : Finset V).card
        ≤ ({b, c} : Finset V).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset V).card + 1 + 1 := by
            have := Finset.card_insert_le b {c}; omega
      _ = 3 := by simp
  omega

end SpanningHelpers

/-! ## Section 3: Rainbow Path Primitives & Posa Rotation -/

section RainbowHelpers

variable {V : Type*}

private lemma rainbow_length_le {m : ℕ} {C : Fin m → List V} {p : List V} {L : List (Fin m)}
    (hR : Rainbow C p L) : L.length ≤ m := by
  have h := hR.2.1.length_le_card
  simpa using h

private lemma rainbow_mem_S {S : Finset V} {m : ℕ} {C : Fin m → List V}
    (hC : SpanningCycles S C) {p : List V} {L : List (Fin m)}
    (hR : Rainbow C p L) (h1 : 1 ≤ L.length) {v : V} (hv : v ∈ p) : v ∈ S := by
  have hplen : 2 ≤ p.length := by
    have hst := hR.2.2.length_eq
    rw [steps_length] at hst
    omega
  obtain ⟨w, hw⟩ := mem_steps_of_mem hplen hv
  obtain ⟨i, _, hi⟩ := forall₂_exists_of_mem_left hR.2.2 hw
  exact ((hC.1 i).2.2 v).mp (mem_of_mem_cycleSteps hi).1

private lemma rainbow_prepend {m : ℕ} {C : Fin m → List V} {p : List V} {L : List (Fin m)}
    (hR : Rainbow C p L) (hp : p ≠ []) {x : V} (hx : x ∉ p) {c : Fin m} (hc : c ∉ L)
    (hedge : s(x, p.head hp) ∈ cycleSteps (C c)) :
    Rainbow C (x :: p) (c :: L) := by
  refine ⟨List.nodup_cons.mpr ⟨hx, hR.1⟩, List.nodup_cons.mpr ⟨hc, hR.2.1⟩, ?_⟩
  rw [steps_cons_of_ne_nil hp x]
  exact List.Forall₂.cons hedge hR.2.2

private lemma rainbow_append {m : ℕ} {C : Fin m → List V} {p : List V} {L : List (Fin m)}
    (hR : Rainbow C p L) (hp : p ≠ []) {x : V} (hx : x ∉ p) {c : Fin m} (hc : c ∉ L)
    (hedge : s(p.getLast hp, x) ∈ cycleSteps (C c)) :
    Rainbow C (p ++ [x]) (L ++ [c]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hR.1, List.nodup_singleton x,
      fun a ha b hb hEq => hx (by simpa [List.mem_singleton.mp hb, hEq] using ha)⟩
  · rw [List.nodup_append]
    exact ⟨hR.2.1, List.nodup_singleton c,
      fun a ha b hb hEq => hc (by simpa [List.mem_singleton.mp hb, hEq] using ha)⟩
  · rw [steps_snoc hp x]
    exact forall₂_append hR.2.2 (List.Forall₂.cons hedge List.Forall₂.nil)

private lemma rainbow_exists_len_one {S : Finset V} {m : ℕ} (hm1 : 1 ≤ m)
    {C : Fin m → List V} (hC : SpanningCycles S C) :
    ∃ (p : List V) (L : List (Fin m)), Rainbow C p L ∧ L.length = 1 := by
  let i0 : Fin m := ⟨0, hm1⟩
  have hlen := (hC.1 i0).1
  have hnd := (hC.1 i0).2.1
  cases hc : C i0 with
  | nil => rw [hc] at hlen; simp at hlen
  | cons a t =>
    cases t with
    | nil => rw [hc] at hlen; simp at hlen
    | cons b r =>
      have hab : a ≠ b := by
        rw [hc] at hnd
        obtain ⟨ha_not, _⟩ := List.nodup_cons.mp hnd
        intro h; subst h; exact ha_not List.mem_cons_self
      have hedge : s(a, b) ∈ cycleSteps (C i0) := by
        rw [hc, cycleSteps_eq_snoc (List.cons_ne_nil a (b :: r)), steps_cons_cons]
        exact List.mem_append_left _ List.mem_cons_self
      refine ⟨[a, b], [i0], ⟨?_, List.nodup_singleton i0, ?_⟩, rfl⟩
      · simp [hab]
      · simp only [steps_cons_cons, steps_singleton]
        exact List.Forall₂.cons hedge List.Forall₂.nil

/-- Posa rotation of a rainbow path `q = A ++ x :: y :: R` with aligned labels `L = L1 ++ col :: L2`
    using an unused colour `c` joining `q.getLast` to `x`. -/
private lemma posa_rotate {m : ℕ} {C : Fin m → List V}
    {A R : List V} {x y : V} {L1 L2 : List (Fin m)} {col c : Fin m}
    (hR : Rainbow C (A ++ x :: y :: R) (L1 ++ col :: L2))
    (hlen : L1.length = A.length)
    (hc : c ∉ L1 ++ col :: L2)
    (hq : A ++ x :: y :: R ≠ [])
    (hedge : s((A ++ x :: y :: R).getLast hq, x) ∈ cycleSteps (C c)) :
    let q' := A ++ x :: (y :: R).reverse
    let L' := L1 ++ c :: L2.reverse
    Rainbow C q' L' ∧
    q'.Perm (A ++ x :: y :: R) ∧
    (∃ hq' : q' ≠ [], q'.head hq' = (A ++ x :: y :: R).head hq ∧ q'.getLast hq' = y) ∧
    col ∉ L' := by
  intro q' L'
  have hsteps_q : steps (A ++ x :: y :: R) =
      steps (A ++ [x]) ++ s(x, y) :: steps (y :: R) := by
    rw [steps_append_cons, steps_cons_cons]
  have hlenA : (steps (A ++ [x])).length = A.length := by
    rw [steps_length, List.length_append, List.length_singleton]; omega
  have hF_orig : List.Forall₂ (fun e i => e ∈ cycleSteps (C i))
      (steps (A ++ [x]) ++ s(x, y) :: steps (y :: R)) (L1 ++ col :: L2) := by
    rw [← hsteps_q]; exact hR.2.2
  obtain ⟨hF1, _, hF2⟩ := forall₂_of_split hF_orig (hlen.trans hlenA.symm)
  have hperm : q'.Perm (A ++ x :: y :: R) :=
    List.Perm.append_left A (List.Perm.cons x (List.reverse_perm _))
  have hq'_nd : q'.Nodup := hperm.nodup_iff.mpr hR.1
  have hL_nd : (L1 ++ col :: L2).Nodup := hR.2.1
  rw [List.nodup_append] at hL_nd
  obtain ⟨hL1_nd, hcolL2_nd, hdisj12⟩ := hL_nd
  obtain ⟨hcol_not_L2, hL2_nd⟩ := List.nodup_cons.mp hcolL2_nd
  have hc_not_L1 : c ∉ L1 := fun h => hc (List.mem_append_left _ h)
  have hc_ne_col : c ≠ col := fun h => hc (List.mem_append_right _ (h ▸ List.mem_cons_self))
  have hc_not_L2 : c ∉ L2 := fun h => hc (List.mem_append_right _ (List.mem_cons_of_mem col h))
  have hL'_nd : L'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hL1_nd, List.nodup_cons.mpr ⟨by simpa using hc_not_L2, List.nodup_reverse.mpr hL2_nd⟩, ?_⟩
    intro a ha b hb hEq
    subst hEq
    rcases List.mem_cons.mp hb with rfl | hb2
    · exact hc_not_L1 ha
    · exact hdisj12 a ha a (List.mem_cons_of_mem col (List.mem_reverse.mp hb2)) rfl
  have hcol_not_L' : col ∉ L' := by
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hdisj12 col h1 col List.mem_cons_self rfl
    · rcases List.mem_cons.mp h2 with hEq | h2'
      · exact hc_ne_col hEq.symm
      · exact hcol_not_L2 (List.mem_reverse.mp h2')
  have hne_Ax : A ++ [x] ≠ [] := List.append_ne_nil_of_right_ne_nil A (List.cons_ne_nil x [])
  have hne_rev : (y :: R).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil y R)
  have hq'_eq : q' = (A ++ [x]) ++ (y :: R).reverse := by simp [q', List.append_assoc]
  have hlast_eq : (A ++ x :: y :: R).getLast hq = (y :: R).getLast (List.cons_ne_nil y R) := by
    have hsplit : A ++ x :: y :: R = (A ++ [x]) ++ (y :: R) := by simp [List.append_assoc]
    have h1 : (A ++ x :: y :: R).getLast hq =
        ((A ++ [x]) ++ (y :: R)).getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil y R)) := by
      congr 1
    rw [h1, List.getLast_append_of_ne_nil _ (List.cons_ne_nil y R)]
  have hsteps_q' : steps q' =
      steps (A ++ [x]) ++ s(x, (A ++ x :: y :: R).getLast hq) :: (steps (y :: R)).reverse := by
    rw [hq'_eq, steps_append_of_ne_nil hne_Ax hne_rev]
    rw [List.getLast_append_singleton, List.head_reverse, hlast_eq, steps_reverse]
  have hF_q' : List.Forall₂ (fun e i => e ∈ cycleSteps (C i)) (steps q') L' := by
    rw [hsteps_q']
    refine forall₂_append hF1 (List.Forall₂.cons ?_ (forall₂_reverse hF2))
    rw [Sym2.eq_swap]
    exact hedge
  have hq'_ne : q' ≠ [] := by
    rw [hq'_eq]
    exact List.append_ne_nil_of_left_ne_nil hne_Ax _
  have hhead_eq : q'.head hq'_ne = (A ++ x :: y :: R).head hq := by
    cases A with
    | nil => simp [q']
    | cons a A' => simp [q']
  have hlast_q' : q'.getLast hq'_ne = y := by
    have h1 : q'.getLast hq'_ne =
        ((A ++ [x]) ++ (y :: R).reverse).getLast (List.append_ne_nil_of_right_ne_nil _ hne_rev) := by
      congr 1
    rw [h1, List.getLast_append_of_ne_nil _ hne_rev, List.getLast_reverse]
    rfl
  exact ⟨⟨hq'_nd, hL'_nd, hF_q'⟩, hperm, ⟨hq'_ne, hhead_eq, hlast_q'⟩, hcol_not_L'⟩

end RainbowHelpers

/-! ## Section 4: Family `Good`, Forced Targets, Rotation Table & `rainbow_m8` -/

section MainRainbow

variable {V : Type*} [Fintype V]

/-- Rainbow paths on vertex set `U` beginning at `v0`. -/
private def GoodPath {m : ℕ} (C : Fin m → List V) (U : Finset V) (v0 : V)
    (q : List V) (L : List (Fin m)) : Prop :=
  Rainbow C q L ∧ q.toFinset = U ∧ ∃ hq : q ≠ [], q.head hq = v0

/-- Colours unused by at least one path in `GoodPath C U v0`. -/
private def FreeColors {m : ℕ} (C : Fin m → List V) (U : Finset V) (v0 : V) : Finset (Fin m) :=
  Finset.univ.filter fun c => ∃ q L, GoodPath C U v0 q L ∧ c ∉ L

omit [Fintype V] in
private lemma rotate_goodPath {m : ℕ} {C : Fin m → List V} {U : Finset V} {v0 : V}
    {A R : List V} {x y : V} {L1 L2 : List (Fin m)} {col c : Fin m}
    (hGq : GoodPath C U v0 (A ++ x :: y :: R) (L1 ++ col :: L2))
    (hlen : L1.length = A.length)
    (hc : c ∉ L1 ++ col :: L2)
    (hq : A ++ x :: y :: R ≠ [])
    (hedge : s((A ++ x :: y :: R).getLast hq, x) ∈ cycleSteps (C c)) :
    GoodPath C U v0 (A ++ x :: (y :: R).reverse) (L1 ++ c :: L2.reverse) ∧
    col ∈ FreeColors C U v0 := by
  obtain ⟨hRq, hqU, _, hqhead⟩ := hGq
  obtain ⟨hR', hperm, ⟨hq'ne, hhead', _⟩, hcol_not⟩ := posa_rotate hRq hlen hc hq hedge
  have hU' : (A ++ x :: (y :: R).reverse).toFinset = U := by
    rw [← hqU]
    ext w
    simpa only [List.mem_toFinset] using hperm.mem_iff
  have hGq' : GoodPath C U v0 (A ++ x :: (y :: R).reverse) (L1 ++ c :: L2.reverse) :=
    ⟨hR', hU', hq'ne, hhead'.trans hqhead⟩
  exact ⟨hGq', Finset.mem_filter.mpr ⟨Finset.mem_univ col, _, _, hGq', hcol_not⟩⟩

/-- Forced-targets lemma: for any `GoodPath` missing `c`, if `FreeColors ⊆ {c, c1, c2}`,
    the two `c`-neighbours of `q.getLast` are the left vertices of the `c1`- and `c2`-steps. -/
private lemma forced_targets_of_good {S : Finset V} {m : ℕ} {C : Fin m → List V}
    (hC : SpanningCycles S C) {U : Finset V} {v0 : V} (hU_sub_S : U ⊆ S)
    (hLastClosed : ∀ {q L}, GoodPath C U v0 q L → ∀ {hq : q ≠ []} {c}, c ∉ L →
      ∀ w, s(q.getLast hq, w) ∈ cycleSteps (C c) → w ∈ U)
    {q : List V} {L : List (Fin m)} (hGq : GoodPath C U v0 q L) (hq : q ≠ [])
    {c c1 c2 : Fin m} (hc : c ∉ L) (hc12 : c1 ≠ c2)
    (hFsub : ∀ k ∈ FreeColors C U v0, k = c ∨ k = c1 ∨ k = c2)
    {x1 x2 : V}
    {A1 R1 : List V} {y1' : V} {K1a K1b : List (Fin m)}
    (hq1 : q = A1 ++ x1 :: y1' :: R1) (hL1 : L = K1a ++ c1 :: K1b) (hlen1 : K1a.length = A1.length)
    {A2 R2 : List V} {y2' : V} {K2a K2b : List (Fin m)}
    (hq2 : q = A2 ++ x2 :: y2' :: R2) (hL2 : L = K2a ++ c2 :: K2b) (hlen2 : K2a.length = A2.length) :
    s(q.getLast hq, x1) ∈ cycleSteps (C c) ∧ s(q.getLast hq, x2) ∈ cycleSteps (C c) := by
  have hx12 : x1 ≠ x2 := by
    intro hEq
    subst hEq
    have hndq : (A1 ++ x1 :: y1' :: R1).Nodup := hq1 ▸ hGq.1.1
    obtain ⟨hAeq, _⟩ := append_cons_eq_of_nodup hndq (hq1.symm.trans hq2)
    have hKlen : K1a.length = K2a.length := by rw [hlen1, hlen2, hAeq]
    obtain ⟨_, htail⟩ := List.append_inj (hL1.symm.trans hL2) hKlen
    exact hc12 (List.cons.inj htail).1
  let z := q.getLast hq
  have hzS : z ∈ S := hU_sub_S (hGq.2.1 ▸ List.mem_toFinset.mpr (List.getLast_mem hq))
  have hsub_nbr : colorNbr C c z ⊆ {x1, x2} := by
    intro w hw
    have hzw : s(z, w) ∈ cycleSteps (C c) := mem_colorNbr.mp hw
    have hwq : w ∈ q := List.mem_toFinset.mp (hGq.2.1.symm ▸ hLastClosed hGq hc w hzw)
    have hwne : w ≠ z :=
      (Finset.mem_erase.mp (colorNbr_subset_erase hC c hzS hw)).1
    obtain ⟨A, B, hqAB, _, _, _, _, _⟩ := split_at_mem hGq.1.1 hwq
    have hBne : B ≠ [] := by
      intro hB0
      apply hwne
      have : z = (A ++ [w]).getLast
          (List.append_ne_nil_of_right_ne_nil A (List.cons_ne_nil w [])) := by
        simp only [z]; congr 1; simpa [hB0] using hqAB
      rw [this, List.getLast_append_singleton]
    cases hB : B with
    | nil => exact (hBne hB).elim
    | cons yw Rw =>
      have hqAB' : q = A ++ w :: yw :: Rw := by rw [hqAB, hB]
      have hsteps_w : steps q = steps (A ++ [w]) ++ s(w, yw) :: steps (yw :: Rw) := by
        rw [hqAB', steps_append_cons, steps_cons_cons]
      obtain ⟨Lw1, col, Lw2, hLw, hLw1_len, _, _, _⟩ :=
        forall₂_split_append_cons (hsteps_w ▸ hGq.1.2.2)
      have hLw1_len' : Lw1.length = A.length := by
        rw [hLw1_len, steps_length, List.length_append, List.length_singleton]; omega
      have hqne' : A ++ w :: yw :: Rw ≠ [] := by simp
      have hGq' : GoodPath C U v0 (A ++ w :: yw :: Rw) (Lw1 ++ col :: Lw2) := by
        simpa [← hqAB', ← hLw] using hGq
      have hedge' : s((A ++ w :: yw :: Rw).getLast hqne', w) ∈ cycleSteps (C c) := by
        have : (A ++ w :: yw :: Rw).getLast hqne' = z := by
          simp only [z]; congr 1; exact hqAB'.symm
        rw [this]; exact hzw
      have hcolF : col ∈ FreeColors C U v0 :=
        (rotate_goodPath hGq' hLw1_len' (hLw ▸ hc) hqne' hedge').2
      have hcol_ne_c : col ≠ c := fun h => hc (by rw [hLw, h]; simp)
      have hcol_cases : col = c1 ∨ col = c2 := by
        rcases hFsub col hcolF with h1 | h2 | h3
        · exact (hcol_ne_c h1).elim
        · exact Or.inl h2
        · exact Or.inr h3
      rcases hcol_cases with rfl | rfl
      · have hndL : (Lw1 ++ col :: Lw2).Nodup := hLw ▸ hGq.1.2.1
        obtain ⟨hLeq, _⟩ := append_cons_eq_of_nodup hndL (hLw.symm.trans hL1)
        have hAlen : A.length = A1.length := by
          rw [← hLw1_len', ← hlen1, hLeq]
        obtain ⟨_, htail⟩ := List.append_inj (hqAB'.symm.trans hq1) hAlen
        rw [(List.cons.inj htail).1]
        simp
      · have hndL : (Lw1 ++ col :: Lw2).Nodup := hLw ▸ hGq.1.2.1
        obtain ⟨hLeq, _⟩ := append_cons_eq_of_nodup hndL (hLw.symm.trans hL2)
        have hAlen : A.length = A2.length := by
          rw [← hLw1_len', ← hlen2, hLeq]
        obtain ⟨_, htail⟩ := List.append_inj (hqAB'.symm.trans hq2) hAlen
        rw [(List.cons.inj htail).1]
        simp
  have hcard_eq : colorNbr C c z = {x1, x2} :=
    Finset.eq_of_subset_of_card_le hsub_nbr (by rw [colorNbr_card hC c hzS, Finset.card_pair hx12])
  exact ⟨mem_colorNbr.mp (hcard_eq ▸ Finset.mem_insert_self x1 {x2}),
    mem_colorNbr.mp (hcard_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x2))⟩

/-- Adjacent-target case (`P2 = []`): rotating at `a` forces `s(b, y2)` into both `C I` and `C J`. -/
private lemma rainbow_adj_contradiction {S : Finset V} {m : ℕ} {C : Fin m → List V}
    (hC : SpanningCycles S C) {U : Finset V} {v0 : V} (hU_sub_S : U ⊆ S)
    (hLastClosed : ∀ {q L}, GoodPath C U v0 q L → ∀ {hq : q ≠ []} {c}, c ∉ L →
      ∀ w, s(q.getLast hq, w) ∈ cycleSteps (C c) → w ∈ U)
    {P1 P3 : List V} {a b y2 : V} {L1 L3 : List (Fin m)} {M I J : Fin m}
    (hGq0 : GoodPath C U v0 (P1 ++ a :: b :: y2 :: P3) (L1 ++ I :: J :: L3))
    (hL1_len : L1.length = P1.length) (hL3_len : L3.length = P3.length)
    (hM_not0 : M ∉ L1 ++ I :: J :: L3)
    (hIJ : I ≠ J) (hMJ : M ≠ J)
    (hF_eq : FreeColors C U v0 = {M, I, J})
    (hq0_ne : P1 ++ a :: b :: y2 :: P3 ≠ [])
    (ha_edge : s((P1 ++ a :: b :: y2 :: P3).getLast hq0_ne, a) ∈ cycleSteps (C M))
    (hby2_J : s(b, y2) ∈ cycleSteps (C J)) : False := by
  obtain ⟨hR2, hperm2, ⟨hq2_ne, hhead2, hlast2⟩, hI_not2⟩ :=
    posa_rotate hGq0.1 hL1_len hM_not0 hq0_ne ha_edge
  have hGq2 : GoodPath C U v0 (P1 ++ a :: (b :: y2 :: P3).reverse)
      (L1 ++ M :: (J :: L3).reverse) := by
    refine ⟨hR2, ?_, hq2_ne, hhead2.trans hGq0.2.2.choose_spec⟩
    rw [← hGq0.2.1]
    ext w
    simpa only [List.mem_toFinset] using hperm2.mem_iff
  have hrev_q2 : (b :: y2 :: P3).reverse = P3.reverse ++ y2 :: b :: [] := by
    simp [List.reverse_cons, List.append_assoc]
  have hq2_eq_y2 : P1 ++ a :: (b :: y2 :: P3).reverse =
      (P1 ++ a :: P3.reverse) ++ y2 :: b :: [] := by
    rw [hrev_q2]; simp [List.append_assoc]
  have hK2_eq_y2 : L1 ++ M :: (J :: L3).reverse =
      (L1 ++ M :: L3.reverse) ++ J :: [] := by
    simp [List.reverse_cons, List.append_assoc]
  have hne_tail2 : P3.reverse ++ y2 :: b :: [] ≠ [] := by simp
  cases htail2 : P3.reverse ++ y2 :: b :: [] with
  | nil => exact (hne_tail2 htail2).elim
  | cons u2' ur2' =>
    have hq2_eq_a : P1 ++ a :: (b :: y2 :: P3).reverse = P1 ++ a :: u2' :: ur2' := by
      rw [hrev_q2, htail2]
    have hFsub_I : ∀ k ∈ FreeColors C U v0, k = I ∨ k = M ∨ k = J := by
      intro k hk
      rw [hF_eq] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      tauto
    have htargets2 := forced_targets_of_good hC hU_sub_S hLastClosed hGq2 hq2_ne hI_not2 hMJ hFsub_I
      hq2_eq_a rfl hL1_len
      hq2_eq_y2 hK2_eq_y2 (by simp [hL1_len, hL3_len])
    have hby2_I : s(b, y2) ∈ cycleSteps (C I) := by
      rw [← hlast2]; exact htargets2.2
    exact spanning_edge_disjoint hC hIJ hby2_I hby2_J

/-- Separated-target case (`P2 = y1 :: P2'`): the 3-row rotation table produces a `J`-triangle
    on `{a, b, y2}`, contradicting `3 < S.card`. -/
private lemma rainbow_sep_contradiction {S : Finset V} {m : ℕ} {C : Fin m → List V}
    (hC : SpanningCycles S C) (hS3 : 3 < S.card) {U : Finset V} {v0 : V} (hU_sub_S : U ⊆ S)
    (hLastClosed : ∀ {q L}, GoodPath C U v0 q L → ∀ {hq : q ≠ []} {c}, c ∉ L →
      ∀ w, s(q.getLast hq, w) ∈ cycleSteps (C c) → w ∈ U)
    {P1 P2' P3 : List V} {a y1 b y2 : V} {L1 L2 L3 : List (Fin m)} {M I J : Fin m}
    (hGq0 : GoodPath C U v0 (P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)) (L1 ++ I :: (L2 ++ J :: L3)))
    (hL1_len : L1.length = P1.length)
    (hL2_len : L2.length = P2'.length + 1)
    (hL3_len : L3.length = P3.length)
    (hM_not0 : M ∉ L1 ++ I :: (L2 ++ J :: L3))
    (hMI : M ≠ I) (hMJ : M ≠ J)
    (hF_eq : FreeColors C U v0 = {M, I, J})
    (hq0_ne : P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3) ≠ [])
    (ha_edge : s((P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)).getLast hq0_ne, a) ∈ cycleSteps (C M))
    (hb_edge : s((P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)).getLast hq0_ne, b) ∈ cycleSteps (C M))
    (hby2_J : s(b, y2) ∈ cycleSteps (C J)) : False := by
  -- Row 1: Rotate `p0` at `b` using `M`.
  have hp0_row1 : P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3) =
      (P1 ++ a :: y1 :: P2') ++ b :: y2 :: P3 := by
    simp [List.append_assoc]
  have hL0_row1 : L1 ++ I :: (L2 ++ J :: L3) = (L1 ++ I :: L2) ++ J :: L3 := by
    simp [List.append_assoc]
  have hlen_row1 : (L1 ++ I :: L2).length = (P1 ++ a :: y1 :: P2').length := by
    simp [hL1_len, hL2_len]
  have hq1_in_ne : (P1 ++ a :: y1 :: P2') ++ b :: y2 :: P3 ≠ [] := by simp
  have hb_edge' : s(((P1 ++ a :: y1 :: P2') ++ b :: y2 :: P3).getLast hq1_in_ne, b) ∈
      cycleSteps (C M) := by
    have : ((P1 ++ a :: y1 :: P2') ++ b :: y2 :: P3).getLast hq1_in_ne =
        (P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)).getLast hq0_ne := by
      congr 1; exact hp0_row1.symm
    rw [this]; exact hb_edge
  obtain ⟨hR1, hperm1, ⟨hq1_ne, hhead1, hlast1⟩, hJ_not1⟩ :=
    posa_rotate (hp0_row1 ▸ hL0_row1 ▸ hGq0.1) hlen_row1 (hL0_row1 ▸ hM_not0) hq1_in_ne hb_edge'
  have hGq1 : GoodPath C U v0 ((P1 ++ a :: y1 :: P2') ++ b :: (y2 :: P3).reverse)
      ((L1 ++ I :: L2) ++ M :: L3.reverse) := by
    refine ⟨hR1, ?_, hq1_ne, hhead1.trans ?_⟩
    · rw [← hGq0.2.1]
      ext w
      simpa only [List.mem_toFinset] using hperm1.mem_iff.trans (by rw [← hp0_row1])
    · have : ((P1 ++ a :: y1 :: P2') ++ b :: y2 :: P3).head hq1_in_ne =
          (P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)).head hq0_ne := by
        congr 1; exact hp0_row1.symm
      rw [this]; exact hGq0.2.2.choose_spec
  have hFsub_J : ∀ k ∈ FreeColors C U v0, k = J ∨ k = I ∨ k = M := by
    intro k hk; rw [hF_eq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; tauto
  have hne_rev1 : (y2 :: P3).reverse ≠ [] := by simp
  have hy2a_J : s(y2, a) ∈ cycleSteps (C J) := by
    cases hrev1 : (y2 :: P3).reverse with
    | nil => exact (hne_rev1 hrev1).elim
    | cons u1' ur1' =>
      have hq1_a : (P1 ++ a :: y1 :: P2') ++ b :: (y2 :: P3).reverse =
          P1 ++ a :: y1 :: (P2' ++ b :: (y2 :: P3).reverse) := by
        simp [List.append_assoc]
      have hK1_a : (L1 ++ I :: L2) ++ M :: L3.reverse =
          L1 ++ I :: (L2 ++ M :: L3.reverse) := by
        simp [List.append_assoc]
      have hq1_b : (P1 ++ a :: y1 :: P2') ++ b :: (y2 :: P3).reverse =
          (P1 ++ a :: y1 :: P2') ++ b :: u1' :: ur1' := by
        rw [hrev1]
      have htargets1 := forced_targets_of_good hC hU_sub_S hLastClosed hGq1 hq1_ne hJ_not1 hMI.symm
        hFsub_J hq1_a hK1_a hL1_len hq1_b rfl hlen_row1
      rw [← hlast1]; exact htargets1.1
  -- Row 2: Rotate `p0` at `a` using `M`.
  obtain ⟨hR2, hperm2, ⟨hq2_ne, hhead2, hlast2⟩, hI_not2⟩ :=
    posa_rotate hGq0.1 hL1_len hM_not0 hq0_ne ha_edge
  have hGq2 : GoodPath C U v0 (P1 ++ a :: (y1 :: (P2' ++ b :: y2 :: P3)).reverse)
      (L1 ++ M :: (L2 ++ J :: L3).reverse) := by
    refine ⟨hR2, ?_, hq2_ne, hhead2.trans hGq0.2.2.choose_spec⟩
    rw [← hGq0.2.1]
    ext w
    simpa only [List.mem_toFinset] using hperm2.mem_iff
  have hrev_q2 : (y1 :: (P2' ++ b :: y2 :: P3)).reverse =
      P3.reverse ++ y2 :: b :: (P2'.reverse ++ [y1]) := by
    simp [List.reverse_cons, List.reverse_append, List.append_assoc]
  have hq2_y2 : P1 ++ a :: (y1 :: (P2' ++ b :: y2 :: P3)).reverse =
      (P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1]) := by
    rw [hrev_q2]; simp [List.append_assoc]
  have hK2_y2 : L1 ++ M :: (L2 ++ J :: L3).reverse =
      (L1 ++ M :: L3.reverse) ++ J :: L2.reverse := by
    simp [List.reverse_cons, List.reverse_append, List.append_assoc]
  have hlen_y2 : (L1 ++ M :: L3.reverse).length = (P1 ++ a :: P3.reverse).length := by
    simp [hL1_len, hL3_len]
  have hFsub_I : ∀ k ∈ FreeColors C U v0, k = I ∨ k = M ∨ k = J := by
    intro k hk; rw [hF_eq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; tauto
  have hne_rev2 : (y1 :: (P2' ++ b :: y2 :: P3)).reverse ≠ [] := by simp
  have hy1y2_I : s(y1, y2) ∈ cycleSteps (C I) := by
    cases hrev2 : (y1 :: (P2' ++ b :: y2 :: P3)).reverse with
    | nil => exact (hne_rev2 hrev2).elim
    | cons u2' ur2' =>
      have hq2_a : P1 ++ a :: (y1 :: (P2' ++ b :: y2 :: P3)).reverse =
          P1 ++ a :: u2' :: ur2' := by rw [hrev2]
      have htargets2 := forced_targets_of_good hC hU_sub_S hLastClosed hGq2 hq2_ne hI_not2 hMJ
        hFsub_I hq2_a rfl hL1_len hq2_y2 hK2_y2 hlen_y2
      rw [← hlast2]; exact htargets2.2
  -- Row 3: Rotate `q2` at `y2` using `I`.
  have hq3_in_ne : (P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1]) ≠ [] := by simp
  have hy1y2_I' : s(((P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1])).getLast hq3_in_ne,
      y2) ∈ cycleSteps (C I) := by
    have hlast_q3in : ((P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1])).getLast
        hq3_in_ne = y1 := by
      have hsplit : (P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1]) =
          ((P1 ++ a :: P3.reverse) ++ y2 :: b :: P2'.reverse) ++ [y1] := by
        simp [List.append_assoc]
      have h1 : ((P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1])).getLast hq3_in_ne =
          (((P1 ++ a :: P3.reverse) ++ y2 :: b :: P2'.reverse) ++ [y1]).getLast
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil y1 [])) := by
        congr 1
      rw [h1, List.getLast_append_singleton]
    rw [hlast_q3in]; exact hy1y2_I
  obtain ⟨hR3, hperm3, ⟨hq3_ne, hhead3, hlast3⟩, hJ_not3⟩ :=
    posa_rotate (hq2_y2 ▸ hK2_y2 ▸ hR2) hlen_y2 (hK2_y2 ▸ hI_not2) hq3_in_ne hy1y2_I'
  have hGq3 : GoodPath C U v0
      ((P1 ++ a :: P3.reverse) ++ y2 :: (b :: (P2'.reverse ++ [y1])).reverse)
      ((L1 ++ M :: L3.reverse) ++ I :: L2.reverse.reverse) := by
    refine ⟨hR3, ?_, hq3_ne, ?_⟩
    · rw [← hGq2.2.1]
      ext w
      have h3 : w ∈ (P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1]) ↔
          w ∈ P1 ++ a :: (y1 :: (P2' ++ b :: y2 :: P3)).reverse := by rw [← hq2_y2]
      simpa only [List.mem_toFinset] using (hperm3.mem_iff (a := w)).trans h3
    · rw [hhead3]
      have : ((P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1])).head hq3_in_ne =
          (P1 ++ a :: (y1 :: (P2' ++ b :: y2 :: P3)).reverse).head hq2_ne := by
        congr 1; exact hq2_y2.symm
      rw [this, hhead2]; exact hGq0.2.2.choose_spec
  have hrev_q3 : (b :: (P2'.reverse ++ [y1])).reverse = y1 :: (P2' ++ [b]) := by
    simp [List.reverse_cons, List.reverse_append]
  have hq3_y2 : (P1 ++ a :: P3.reverse) ++ y2 :: (b :: (P2'.reverse ++ [y1])).reverse =
      (P1 ++ a :: P3.reverse) ++ y2 :: y1 :: (P2' ++ [b]) := by rw [hrev_q3]
  have hFsub_J3 : ∀ k ∈ FreeColors C U v0, k = J ∨ k = M ∨ k = I := by
    intro k hk; rw [hF_eq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; tauto
  have hne_tail3 : P3.reverse ++ y2 :: y1 :: (P2' ++ [b]) ≠ [] := by simp
  have hba_J : s(b, a) ∈ cycleSteps (C J) := by
    cases htail3 : P3.reverse ++ y2 :: y1 :: (P2' ++ [b]) with
    | nil => exact (hne_tail3 htail3).elim
    | cons u3' ur3' =>
      have hq3_a : (P1 ++ a :: P3.reverse) ++ y2 :: (b :: (P2'.reverse ++ [y1])).reverse =
          P1 ++ a :: u3' :: ur3' := by
        rw [hrev_q3, ← htail3]; simp [List.append_assoc]
      have hK3_a : (L1 ++ M :: L3.reverse) ++ I :: L2.reverse.reverse =
          L1 ++ M :: (L3.reverse ++ I :: L2.reverse.reverse) := by
        simp [List.append_assoc]
      have htargets3 := forced_targets_of_good hC hU_sub_S hLastClosed hGq3 hq3_ne hJ_not3 hMI
        hFsub_J3 hq3_a hK3_a hL1_len hq3_y2 rfl hlen_y2
      rw [← hlast3]; exact htargets3.1
  -- `C J` contains the triangle `{a, b, y2}`, contradicting `3 < S.card`.
  have hnd_a : (a :: y1 :: (P2' ++ b :: y2 :: P3)).Nodup :=
    (List.nodup_append.mp hGq0.1.1).2.1
  obtain ⟨ha_not, hnd_y1⟩ := List.nodup_cons.mp hnd_a
  have hnd_b : (b :: y2 :: P3).Nodup := by
    have h1 : ((y1 :: P2') ++ b :: y2 :: P3).Nodup := hnd_y1
    exact (List.nodup_append.mp h1).2.1
  obtain ⟨hb_not, _⟩ := List.nodup_cons.mp hnd_b
  have hab : a ≠ b := fun h => ha_not (h ▸ by simp)
  have hay2 : a ≠ y2 := fun h => ha_not (h ▸ by simp)
  have hby2 : b ≠ y2 := fun h => hb_not (h ▸ List.mem_cons_self)
  exact cycle_no_triangle hC hS3 J hab hay2 hby2
    (by rw [Sym2.eq_swap]; exact hba_J)
    (by rw [Sym2.eq_swap]; exact hy2a_J)
    hby2_J

/-- Zero-computer unfixed-start rainbow path theorem for `1 ≤ m ≤ 8` edge-disjoint spanning cycles. -/
theorem rainbow_m8 {m : ℕ} (hm1 : 1 ≤ m) (hm8 : m ≤ 8)
    {S : Finset V} {C : Fin m → List V} (hC : SpanningCycles S C) :
    ∃ (p : List V) (labels : List (Fin m)), Rainbow C p labels ∧ labels.length = m := by
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    exact rainbow_exists_len_one hm1 hC
  have hm2 : 2 ≤ m := by omega
  have hS5 : 5 ≤ S.card := by
    have := spanning_card_ge hm1 hC
    omega
  -- Maximize `labels.length` globally over all rainbow paths (unfixed starting vertex).
  let T : Finset ℕ := (Finset.range (m + 1)).filter fun k =>
    ∃ (p : List V) (L : List (Fin m)), Rainbow C p L ∧ L.length = k
  have h1T : 1 ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rainbow_exists_len_one hm1 hC⟩
  let t : ℕ := T.max' ⟨1, h1T⟩
  have htT : t ∈ T := Finset.max'_mem T ⟨1, h1T⟩
  have ht_ge1 : 1 ≤ t := Finset.le_max' T 1 h1T
  have ht_le_m : t ≤ m := by
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp htT).1
    omega
  obtain ⟨p0, labels0, hR0, hlen0⟩ := (Finset.mem_filter.mp htT).2
  have hmax : ∀ (q : List V) (L : List (Fin m)), Rainbow C q L → L.length ≤ t := by
    intro q L hRq
    have hLm : L.length ≤ m := rainbow_length_le hRq
    have hmem : L.length ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), q, L, hRq, rfl⟩
    exact Finset.le_max' T L.length hmem
  by_cases htm : t = m
  · exact ⟨p0, labels0, hR0, hlen0.trans htm⟩
  -- Suppose for contradiction that `t < m`, so `1 ≤ t ≤ 7`.
  exfalso
  have ht_lt_m : t < m := by omega
  have ht_le7 : t ≤ 7 := by omega
  have hp0_len : p0.length = t + 1 := by
    have hst := hR0.2.2.length_eq
    rw [steps_length, hlen0] at hst
    omega
  have hp0_ne : p0 ≠ [] := by intro h; rw [h] at hp0_len; simp at hp0_len
  let v0 : V := p0.head hp0_ne
  let U : Finset V := p0.toFinset
  have hU_card : U.card = t + 1 := by
    rw [List.toFinset_card_of_nodup hR0.1, hp0_len]
  have hv0_U : v0 ∈ U := List.mem_toFinset.mpr (List.head_mem hp0_ne)
  have hU_sub_S : U ⊆ S := by
    intro x hx
    exact rainbow_mem_S hC hR0 (by omega) (List.mem_toFinset.mp hx)
  have hGood0 : GoodPath C U v0 p0 labels0 := ⟨hR0, rfl, hp0_ne, rfl⟩
  have hGood_len : ∀ {q L}, GoodPath C U v0 q L → L.length = t := by
    intro q L ⟨hRq, hqU, _⟩
    have hqlen : q.length = t + 1 := by
      rw [← List.toFinset_card_of_nodup hRq.1, hqU, hU_card]
    have hst := hRq.2.2.length_eq
    rw [steps_length, hqlen] at hst
    omega
  -- Global maximality forces all unused-colour neighbours at both endpoints to lie in `U`.
  have hHeadClosed : ∀ {q L}, GoodPath C U v0 q L → ∀ {c}, c ∉ L →
      ∀ w, s(v0, w) ∈ cycleSteps (C c) → w ∈ U := by
    intro q L hGq c hc w hw
    have hLlen := hGood_len hGq
    obtain ⟨hRq, hqU, hqne, hqhead⟩ := hGq
    by_contra hwU
    have hwq : w ∉ q := fun h => hwU (hqU ▸ List.mem_toFinset.mpr h)
    have hedge : s(w, q.head hqne) ∈ cycleSteps (C c) := by
      rw [hqhead, Sym2.eq_swap]; exact hw
    have hR' := rainbow_prepend hRq hqne hwq hc hedge
    have hle := hmax (w :: q) (c :: L) hR'
    simp only [List.length_cons] at hle
    omega
  have hLastClosed : ∀ {q L}, GoodPath C U v0 q L → ∀ {hq : q ≠ []} {c}, c ∉ L →
      ∀ w, s(q.getLast hq, w) ∈ cycleSteps (C c) → w ∈ U := by
    intro q L hGq hq c hc w hw
    have hLlen := hGood_len hGq
    obtain ⟨hRq, hqU, _, _⟩ := hGq
    by_contra hwU
    have hwq : w ∉ q := fun h => hwU (hqU ▸ List.mem_toFinset.mpr h)
    have hR' := rainbow_append hRq hq hwq hc hw
    have hle := hmax (q ++ [w]) (L ++ [c]) hR'
    simp only [List.length_append, List.length_singleton] at hle
    omega
  -- Upper bound `2 * (FreeColors C U v0).card ≤ t ≤ 7`, hence `(FreeColors C U v0).card ≤ 3`.
  have hF_le3 : (FreeColors C U v0).card ≤ 3 := by
    have hsub : ((FreeColors C U v0).biUnion fun c => colorNbr C c v0) ⊆ U.erase v0 := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨c, hcF, hwc⟩
      obtain ⟨q, L, hGq, hcL⟩ := (Finset.mem_filter.mp hcF).2
      have hws : s(v0, w) ∈ cycleSteps (C c) := mem_colorNbr.mp hwc
      have hwU : w ∈ U := hHeadClosed hGq hcL w hws
      have hwne : w ≠ v0 :=
        (Finset.mem_erase.mp (colorNbr_subset_erase hC c (hU_sub_S hv0_U) hwc)).1
      exact Finset.mem_erase.mpr ⟨hwne, hwU⟩
    have hcard := Finset.card_le_card hsub
    rw [biUnion_colorNbr_card hC (FreeColors C U v0) (hU_sub_S hv0_U),
      Finset.card_erase_of_mem hv0_U, hU_card] at hcard
    omega
  -- Pick any unused colour `M` of `labels0`.
  let unused : Finset (Fin m) := Finset.univ \ labels0.toFinset
  have hunused_card : unused.card = m - t := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      List.toFinset_card_of_nodup hR0.2.1, hlen0]
  have hunused_sub_F : unused ⊆ FreeColors C U v0 := by
    intro c hc
    have hcL : c ∉ labels0 := by
      have := (Finset.mem_sdiff.mp hc).2
      simpa [List.mem_toFinset] using this
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, p0, labels0, hGood0, hcL⟩
  have hunused_nonempty : unused.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨M, hM_unused⟩ := hunused_nonempty
  have hM_not0 : M ∉ labels0 := by
    have := (Finset.mem_sdiff.mp hM_unused).2
    simpa [List.mem_toFinset] using this
  -- Locate the two targets `u1, u2` of colour `M` from `z0 = p0.getLast hp0_ne`.
  let z0 : V := p0.getLast hp0_ne
  have hz0_S : z0 ∈ S := hU_sub_S (List.mem_toFinset.mpr (List.getLast_mem hp0_ne))
  obtain ⟨u1, u2, hu12, hM_nbrs⟩ := Finset.card_eq_two.mp (colorNbr_card hC M hz0_S)
  have hu1_edge : s(z0, u1) ∈ cycleSteps (C M) :=
    mem_colorNbr.mp (hM_nbrs ▸ Finset.mem_insert_self u1 {u2})
  have hu2_edge : s(z0, u2) ∈ cycleSteps (C M) :=
    mem_colorNbr.mp (hM_nbrs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u2))
  have hu1_in : u1 ∈ p0 := List.mem_toFinset.mp (hLastClosed hGood0 hM_not0 u1 hu1_edge)
  have hu2_in : u2 ∈ p0 := List.mem_toFinset.mp (hLastClosed hGood0 hM_not0 u2 hu2_edge)
  have hu1_ne_z0 : u1 ≠ z0 :=
    (Finset.mem_erase.mp (colorNbr_subset_erase hC M hz0_S (mem_colorNbr.mpr hu1_edge))).1
  have hu2_ne_z0 : u2 ≠ z0 :=
    (Finset.mem_erase.mp (colorNbr_subset_erase hC M hz0_S (mem_colorNbr.mpr hu2_edge))).1
  -- Order the two targets along `p0` as `p0 = P1 ++ a :: (P2 ++ b :: y2 :: P3)`.
  obtain ⟨a, b, y2, P1, P2, P3, hab_eq, hp0_eq⟩ :=
    split_at_two_nonlast hR0.1 hp0_ne hu1_in hu2_in hu12 hu1_ne_z0 hu2_ne_z0
  have ha_edge : s(z0, a) ∈ cycleSteps (C M) := by
    rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hb_edge : s(z0, b) ∈ cycleSteps (C M) := by
    rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  -- Extract the outgoing colours `I` (at `a`) and `J` (at `b`) from `labels0`.
  have hsteps_a : steps p0 =
      steps (P1 ++ [a]) ++ s(a, (P2 ++ b :: y2 :: P3).head (by simp)) ::
        steps (P2 ++ b :: y2 :: P3) := by
    rw [hp0_eq, steps_append_cons, steps_cons_of_ne_nil (by simp)]
  have hsteps_b : steps p0 =
      steps ((P1 ++ a :: P2) ++ [b]) ++ s(b, y2) :: steps (y2 :: P3) := by
    have hp0_eq_b : p0 = (P1 ++ a :: P2) ++ b :: y2 :: P3 := by
      rw [hp0_eq]; simp [List.append_assoc]
    rw [hp0_eq_b, steps_append_cons, steps_cons_cons]
  obtain ⟨L1_a, I, L2_a, hL0_a, hL1a_len, _, _, _⟩ :=
    forall₂_split_append_cons (hsteps_a ▸ hR0.2.2)
  obtain ⟨L1_b, J, L2_b, hL0_b, hL1b_len, _, hby2_J, _⟩ :=
    forall₂_split_append_cons (hsteps_b ▸ hR0.2.2)
  have hL1a_len' : L1_a.length = P1.length := by
    rw [hL1a_len, steps_length, List.length_append, List.length_singleton]; omega
  have hL1b_len' : L1_b.length = (P1 ++ a :: P2).length := by
    rw [hL1b_len, steps_length, List.length_append, List.length_singleton]; omega
  have hI_in_L0 : I ∈ labels0 := by rw [hL0_a]; simp
  have hJ_in_L0 : J ∈ labels0 := by rw [hL0_b]; simp
  have hIJ : I ≠ J := by
    intro hEq
    subst hEq
    have hnd : (L1_a ++ I :: L2_a).Nodup := hL0_a ▸ hR0.2.1
    have hEqL : L1_a ++ I :: L2_a = L1_b ++ I :: L2_b := hL0_a.symm.trans hL0_b
    obtain ⟨hL1eq, _⟩ := append_cons_eq_of_nodup hnd hEqL
    have hlen_eq : L1_a.length = L1_b.length := congrArg List.length hL1eq
    rw [hL1a_len', hL1b_len', List.length_append, List.length_cons] at hlen_eq
    omega
  have hI_in_F : I ∈ FreeColors C U v0 := by
    have hne_tail : P2 ++ b :: y2 :: P3 ≠ [] := by simp
    cases htail : P2 ++ b :: y2 :: P3 with
    | nil => exact (hne_tail htail).elim
    | cons a_next R_a =>
      have hp0_a' : p0 = P1 ++ a :: a_next :: R_a := by rw [hp0_eq, htail]
      have hGq : GoodPath C U v0 (P1 ++ a :: a_next :: R_a) (L1_a ++ I :: L2_a) := by
        simpa [← hp0_a', ← hL0_a] using hGood0
      have hqne : P1 ++ a :: a_next :: R_a ≠ [] := by simp
      have hedge' : s((P1 ++ a :: a_next :: R_a).getLast hqne, a) ∈ cycleSteps (C M) := by
        have : (P1 ++ a :: a_next :: R_a).getLast hqne = z0 := by
          simp only [z0]; congr 1; exact hp0_a'.symm
        rw [this]; exact ha_edge
      exact (rotate_goodPath hGq hL1a_len' (hL0_a ▸ hM_not0) hqne hedge').2
  have hJ_in_F : J ∈ FreeColors C U v0 := by
    have hp0_b' : p0 = (P1 ++ a :: P2) ++ b :: y2 :: P3 := by
      rw [hp0_eq]; simp [List.append_assoc]
    have hGq : GoodPath C U v0 ((P1 ++ a :: P2) ++ b :: y2 :: P3) (L1_b ++ J :: L2_b) := by
      simpa [← hp0_b', ← hL0_b] using hGood0
    have hqne : (P1 ++ a :: P2) ++ b :: y2 :: P3 ≠ [] := by simp
    have hedge' : s(((P1 ++ a :: P2) ++ b :: y2 :: P3).getLast hqne, b) ∈ cycleSteps (C M) := by
      have : ((P1 ++ a :: P2) ++ b :: y2 :: P3).getLast hqne = z0 := by
        simp only [z0]; congr 1; exact hp0_b'.symm
      rw [this]; exact hb_edge
    exact (rotate_goodPath hGq hL1b_len' (hL0_b ▸ hM_not0) hqne hedge').2
  -- Cardinality squeezing forces `m - t = 1` and `FreeColors C U v0 = {M, I, J}`.
  have hI_not_unused : I ∉ unused := by
    simp [unused, List.mem_toFinset, hI_in_L0]
  have hJ_not_unused : J ∉ unused := by
    simp [unused, List.mem_toFinset, hJ_in_L0]
  have hsub_F : insert I (insert J unused) ⊆ FreeColors C U v0 := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hI_in_F
    · rcases Finset.mem_insert.mp hk' with rfl | hk''
      · exact hJ_in_F
      · exact hunused_sub_F hk''
  have hcard_ins : (insert I (insert J unused)).card = (m - t) + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hJ_not_unused, hunused_card]
    intro hmem
    rcases Finset.mem_insert.mp hmem with hEq | hmem'
    · exact hIJ hEq
    · exact hI_not_unused hmem'
  have hF_ge : (m - t) + 2 ≤ (FreeColors C U v0).card :=
    hcard_ins ▸ Finset.card_le_card hsub_F
  have hF_card3 : (FreeColors C U v0).card = 3 := by omega
  have hMI : M ≠ I := fun h => hM_not0 (h ▸ hI_in_L0)
  have hMJ : M ≠ J := fun h => hM_not0 (h ▸ hJ_in_L0)
  have hF_eq : FreeColors C U v0 = {M, I, J} := by
    have hsub3 : ({M, I, J} : Finset (Fin m)) ⊆ FreeColors C U v0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact hunused_sub_F hM_unused
      · exact hI_in_F
      · exact hJ_in_F
    have hcard3 : ({M, I, J} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hIJ]
      simp [hMI, hMJ]
    exact (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
  -- Dispatch on whether the two targets `a, b` are adjacent or separated along `p0`.
  cases hP2 : P2 with
  | nil =>
    have hp0_adj : p0 = P1 ++ a :: b :: y2 :: P3 := by rw [hp0_eq, hP2]; simp
    have hsteps_adj : steps p0 =
        steps (P1 ++ [a]) ++ s(a, b) :: s(b, y2) :: steps (y2 :: P3) := by
      rw [hp0_adj, steps_append_cons, steps_cons_cons, steps_cons_cons]
    obtain ⟨L1, I', rest, hL0_1, hL1_len, _, _, hF_rest⟩ :=
      forall₂_split_append_cons (hsteps_adj ▸ hR0.2.2)
    obtain ⟨J', L3, hrest_eq, hF3⟩ :
        ∃ (J' : Fin m) (L3 : List (Fin m)), rest = J' :: L3 ∧
          List.Forall₂ (fun e i => e ∈ cycleSteps (C i)) (steps (y2 :: P3)) L3 := by
      cases hF_rest with
      | cons _ hF3' => exact ⟨_, _, rfl, hF3'⟩
    rw [hrest_eq] at hL0_1
    have hL1_len' : L1.length = P1.length := by
      rw [hL1_len, steps_length, List.length_append, List.length_singleton]; omega
    have hL3_len' : L3.length = P3.length := by
      have := hF3.length_eq
      rw [steps_length, List.length_cons] at this
      omega
    have hI'_eq : I' = I := by
      obtain ⟨_, htail⟩ := List.append_inj (hL0_1.symm.trans hL0_a) (hL1_len'.trans hL1a_len'.symm)
      exact (List.cons.inj htail).1
    have hJ'_eq : J' = J := by
      have hL0_b' : labels0 = (L1 ++ [I']) ++ J' :: L3 := by rw [hL0_1]; simp [List.append_assoc]
      have hlen_eq : (L1 ++ [I']).length = L1_b.length := by
        rw [List.length_append, List.length_singleton, hL1_len', hL1b_len', hP2]
        simp
      obtain ⟨_, htail⟩ := List.append_inj (hL0_b'.symm.trans hL0_b) hlen_eq
      exact (List.cons.inj htail).1
    rw [hI'_eq, hJ'_eq] at hL0_1
    have hq0_ne : P1 ++ a :: b :: y2 :: P3 ≠ [] := by simp
    have ha_edge' : s((P1 ++ a :: b :: y2 :: P3).getLast hq0_ne, a) ∈ cycleSteps (C M) := by
      have : (P1 ++ a :: b :: y2 :: P3).getLast hq0_ne = z0 := by
        simp only [z0]; congr 1; exact hp0_adj.symm
      rw [this]; exact ha_edge
    exact rainbow_adj_contradiction hC hU_sub_S hLastClosed
      (hp0_adj ▸ hL0_1 ▸ hGood0) hL1_len' hL3_len' (hL0_1 ▸ hM_not0) hIJ hMJ hF_eq
      hq0_ne ha_edge' hby2_J
  | cons y1 P2' =>
    have hp0_sep : p0 = P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3) := by
      rw [hp0_eq, hP2]; simp
    have hsteps_sep : steps p0 =
        steps (P1 ++ [a]) ++ s(a, y1) ::
          (steps ((y1 :: P2') ++ [b]) ++ s(b, y2) :: steps (y2 :: P3)) := by
      rw [hp0_sep, steps_append_cons, steps_cons_cons]
      have hmid : steps (y1 :: (P2' ++ b :: y2 :: P3)) =
          steps ((y1 :: P2') ++ [b]) ++ s(b, y2) :: steps (y2 :: P3) := by
        change steps ((y1 :: P2') ++ b :: y2 :: P3) = _
        rw [steps_append_cons, steps_cons_cons]
      rw [hmid]
    obtain ⟨L1, I', Lrest, hL0_1, hL1_len, _, _, hF_rest⟩ :=
      forall₂_split_append_cons (hsteps_sep ▸ hR0.2.2)
    obtain ⟨L2, J', L3, hLrest_eq, hL2_len, _, _, hF3⟩ :=
      forall₂_split_append_cons hF_rest
    have hL0_sep : labels0 = L1 ++ I' :: (L2 ++ J' :: L3) := by
      rw [hL0_1, hLrest_eq]
    have hL1_len' : L1.length = P1.length := by
      rw [hL1_len, steps_length, List.length_append, List.length_singleton]; omega
    have hL2_len' : L2.length = P2'.length + 1 := by
      rw [hL2_len, steps_length, List.length_append, List.length_cons, List.length_singleton]; omega
    have hL3_len' : L3.length = P3.length := by
      have := hF3.length_eq
      rw [steps_length, List.length_cons] at this
      omega
    have hI'_eq : I' = I := by
      obtain ⟨_, htail⟩ := List.append_inj (hL0_sep.symm.trans hL0_a) (hL1_len'.trans hL1a_len'.symm)
      exact (List.cons.inj htail).1
    have hJ'_eq : J' = J := by
      have hL0_b' : labels0 = (L1 ++ I' :: L2) ++ J' :: L3 := by
        rw [hL0_sep]; simp [List.append_assoc]
      have hlen_eq : (L1 ++ I' :: L2).length = L1_b.length := by
        rw [hL1b_len', hP2]
        simp [hL1_len', hL2_len']
      obtain ⟨_, htail⟩ := List.append_inj (hL0_b'.symm.trans hL0_b) hlen_eq
      exact (List.cons.inj htail).1
    rw [hI'_eq, hJ'_eq] at hL0_sep
    have hq0_ne : P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3) ≠ [] := by simp
    have ha_edge' : s((P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)).getLast hq0_ne, a) ∈
        cycleSteps (C M) := by
      have : (P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)).getLast hq0_ne = z0 := by
        simp only [z0]; congr 1; exact hp0_sep.symm
      rw [this]; exact ha_edge
    have hb_edge' : s((P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)).getLast hq0_ne, b) ∈
        cycleSteps (C M) := by
      have : (P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)).getLast hq0_ne = z0 := by
        simp only [z0]; congr 1; exact hp0_sep.symm
      rw [this]; exact hb_edge
    exact rainbow_sep_contradiction hC (by omega) hU_sub_S hLastClosed
      (hp0_sep ▸ hL0_sep ▸ hGood0) hL1_len' hL2_len' hL3_len' (hL0_sep ▸ hM_not0)
      hMI hMJ hF_eq hq0_ne ha_edge' hb_edge' hby2_J

end MainRainbow

/-! ## Section 5: Equal-Packet Path Covers (`equal_packet` and `equal_packet_list`) -/

section EqualPacket

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma open_forall₂ {m : ℕ} {C : Fin m → List V}
    (hC_valid : ∀ i : Fin m, 3 ≤ (C i).length ∧ (C i).Nodup)
    {es : List (Sym2 V)} {ls : List (Fin m)}
    (hF : List.Forall₂ (fun e i => e ∈ cycleSteps (C i)) es ls) :
    ∃ O : List (List V),
      O.length = ls.length ∧
      (∀ o ∈ O, 2 ≤ o.length ∧ o.Nodup) ∧
      (↑(O.flatMap steps) : Multiset (Sym2 V)) + ↑es =
        ↑((ls.map C).flatMap cycleSteps) := by
  induction hF with
  | nil => exact ⟨[], rfl, fun _ h => by simp at h, by simp⟩
  | cons he hrest ih =>
    rename_i e i es' ls'
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    obtain ⟨o, holen, hond, _, _, hobag⟩ :=
      open_cycle_at_edge (hC_valid i).1 (hC_valid i).2 he
    obtain ⟨O', hO'len, hO'valid, hO'bag⟩ := ih
    refine ⟨o :: O', by simp [hO'len], ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨by have := (hC_valid i).1; omega, hond⟩
      · exact hO'valid q hq'
    · simp only [List.flatMap_cons, List.map_cons, ← Multiset.coe_add, ← Multiset.cons_coe]
      rw [hobag, ← hO'bag]
      rw [Multiset.add_cons, Multiset.cons_add]
      ac_rfl

/-- Equal-vertex-set packet cover: `1 ≤ m ≤ 8` edge-disjoint spanning cycles decompose into
    at most `m + 1` simple paths. -/
theorem equal_packet {m : ℕ} (hm1 : 1 ≤ m) (hm8 : m ≤ 8)
    {S : Finset V} {C : Fin m → List V} (hC : SpanningCycles S C) :
    PathCover (cyclesBag (List.ofFn C)) (m + 1) := by
  obtain ⟨p, labels, hR, hlen⟩ := rainbow_m8 hm1 hm8 hC
  have hp2 : 2 ≤ p.length := by
    have hst := hR.2.2.length_eq
    rw [steps_length, hlen] at hst
    omega
  obtain ⟨O, hOlen, hOvalid, hObag⟩ :=
    open_forall₂ (fun i => ⟨(hC.1 i).1, (hC.1 i).2.1⟩) hR.2.2
  -- Show `labels` is a permutation of `List.finRange m`.
  have hlabels_all : ∀ i : Fin m, i ∈ labels := by
    have hfin : labels.toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card labels.toFinset ?_
      rw [List.toFinset_card_of_nodup hR.2.1, hlen, Fintype.card_fin]
    intro i
    exact List.mem_toFinset.mp (hfin ▸ Finset.mem_univ i)
  have hperm_idx : labels.Perm (List.finRange m) := by
    rw [List.perm_iff_count]
    intro i
    have h1 : labels.count i = 1 :=
      le_antisymm (List.nodup_iff_count_le_one.mp hR.2.1 i)
        (List.count_pos_iff.mpr (hlabels_all i))
    have h2 : (List.finRange m).count i = 1 :=
      le_antisymm (List.nodup_iff_count_le_one.mp (List.nodup_finRange m) i)
        (List.count_pos_iff.mpr (List.mem_finRange i))
    rw [h1, h2]
  have hperm_C : (labels.map C).Perm (List.ofFn C) := by
    rw [list_ofFn_eq_map_finRange]
    exact hperm_idx.map C
  have hbag_eq : (↑((labels.map C).flatMap cycleSteps) : Multiset (Sym2 V)) =
      cyclesBag (List.ofFn C) := by
    exact Multiset.coe_eq_coe.mpr (list_perm_flatMap hperm_C cycleSteps)
  refine ⟨p :: O, by simp [hOlen, hlen], ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hp2, hR.1⟩
    · exact hOvalid q hq'
  · simp only [List.flatMap_cons, ← Multiset.coe_add]
    rw [add_comm, hObag, hbag_eq]

/-- List wrapper for `equal_packet`: `1 ≤ C.length ≤ 8` edge-disjoint simple cycles sharing the
    same vertex set decompose into at most `C.length + 1` simple paths. -/
theorem equal_packet_list {C : List (List V)}
    (hcp : CyclePatch C) (h1 : 1 ≤ C.length) (h8 : C.length ≤ 8)
    (heq : ∀ c1 ∈ C, ∀ c2 ∈ C, ∀ x, x ∈ c1 ↔ x ∈ c2) :
    PathCover (cyclesBag C) (C.length + 1) := by
  let f : Fin C.length → List V := fun i => C[i]
  have hofFn : List.ofFn f = C := List.ofFn_get C
  let c0 : List V := f ⟨0, by omega⟩
  have hc0_mem : c0 ∈ C := List.getElem_mem (by omega)
  let S : Finset V := c0.toFinset
  have hSpan : SpanningCycles S f := by
    refine ⟨fun i => ?_, ?_⟩
    · have hi_mem : f i ∈ C := List.getElem_mem i.isLt
      obtain ⟨hlen, hnd⟩ := hcp.1 (f i) hi_mem
      refine ⟨hlen, hnd, fun x => ?_⟩
      simpa only [S, List.mem_toFinset] using heq (f i) hi_mem c0 hc0_mem x
    · rw [hofFn]
      exact hcp.2
  simpa only [hofFn] using equal_packet h1 h8 hSpan

end EqualPacket

end
end Gallai
