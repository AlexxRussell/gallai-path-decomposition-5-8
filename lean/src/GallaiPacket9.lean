import GallaiTwoCentre
import GallaiPacket9Tables

/-!
# GallaiPacket9: Long-Cycle Lemma (`r <= 8`), Four/Six-Cycle Lemmas, and Packet of Nine

Formalizes Part III of `papers/paper1-universal-5-8/MANUSCRIPT.md` strictly in stock Lean `4.33.1`
(zero computer assistance outside the kernel-checked `GallaiPacket9Tables`, zero external citations):

- Section 1 (`LongCycleLinks`):
  * `long_cycle_le7`: a path and an edge-disjoint cycle meeting in `1 <= r <= 7` vertices with a
    cycle vertex off the path decompose into `2` simple paths.
  * `long_cycle_path_le7`: convenience wrapper when `P.length <= 7`.
  * `long_cycle_8_or_E`: for an `8`-vertex path `[v1, ..., v8]` and an edge-disjoint cycle meeting
    it with an outside vertex, either `2` paths suffice or `(E)` holds (`s(v1, v4) ∈ cycleSteps C`
    and `v7` has a cycle neighbour off the path).
- Section 2 (`FourCyclesAndSixCycles`):
  * `path4_four_cycles`: `[a, b, c, d]` + `4` cycles sharing `b` or `c` -> `5` paths.
  * `path3_five_cycles`: `[u, v, x]` + `5` cycles sharing `x` -> `6` paths.
  * `edge_six_cycles`: `[u, x]` + `6` cycles sharing `x` -> `7` paths.
  * `path3_six_cycles`: `[u, v, x]` + `6` cycles sharing `x` -> `7` paths.
  * `edge_seven_cycles`: `[u, x]` + `7` cycles sharing `x` -> `8` paths.
- Section 3 (`PacketNine`):
  * `rainbow_m9`, `equal_packet_m9`: `9` edge-disjoint cycles on the same vertex set -> `10` paths.
  * `packet9`, `batch9`, `star_batch9_lift`: `1 <= s <= 9` cycles through `x` -> `s + 1` paths,
    and admissible star restoration at cost `(Z.card / 2 + 8) / 9`.
  * Unified wrappers `edge_le7_cycles`, `path3_le6_cycles`, `path4_le4_cycles`.
-/

open SimpleGraph Finset
open Gallai.Packet9Tables

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Long-Cycle Lemma for `r <= 7` and `r = 8` with Exception `(E)` -/

section LongCycleLinks

variable {V : Type*}

lemma p9_steps_append_of_end {p q : List V} {v : V}
    (hp : p ≠ []) (hq : q ≠ []) (hpe : p.getLast hp = v) (hqh : q.head hq = v) :
    steps (p ++ q.tail) = steps p ++ steps q := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      have hav : a = v := by simpa using hpe
      subst hav
      cases q with
      | nil => exact (hq rfl).elim
      | cons b r =>
        have hba : b = a := by simpa using hqh
        subst hba
        simp [steps]
    | cons b t' =>
      have hne : b :: t' ≠ [] := List.cons_ne_nil b t'
      have hpe' : (b :: t').getLast hne = v := by
        simpa [List.getLast_cons hne] using hpe
      simp only [List.cons_append, steps_cons_cons]
      rw [← List.cons_append, ih hne hpe']

private lemma p9_mem_append_tail {p q : List V} {v : V}
    (hp : p ≠ []) (hq : q ≠ []) (hpe : p.getLast hp = v) (hqh : q.head hq = v) (x : V) :
    x ∈ p ++ q.tail ↔ x ∈ p ∨ x ∈ q := by
  cases q with
  | nil => exact (hq rfl).elim
  | cons b r =>
    have hbv : b = v := by simpa using hqh
    subst hbv
    simp only [List.tail_cons, List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl (hpe ▸ List.getLast_mem hp)
      · exact Or.inr h

private lemma p9_nodup_append_tail {p q : List V} {v : V}
    (hp : p ≠ []) (hq : q ≠ []) (hpe : p.getLast hp = v) (hqh : q.head hq = v)
    (hpnd : p.Nodup) (hqnd : q.Nodup)
    (hdisj : ∀ x, x ∈ p → x ∈ q → x = v) :
    (p ++ q.tail).Nodup := by
  cases q with
  | nil => exact (hq rfl).elim
  | cons b r =>
    have hbv : b = v := by simpa using hqh
    subst hbv
    obtain ⟨hb_not, hrnd⟩ := List.nodup_cons.mp hqnd
    rw [List.tail_cons, List.nodup_append]
    refine ⟨hpnd, hrnd, fun x hxp y hyr hxy => ?_⟩
    subst hxy
    have hxv : x = b := hdisj x hxp (List.mem_cons_of_mem b hyr)
    exact hb_not (hxv ▸ hyr)

private lemma p9_card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma p9_perm_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p ++ l.filter (!p ·)).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a t ih =>
    by_cases h : p a = true
    · simp only [List.filter_cons, h, Bool.not_true]
      exact List.Perm.cons a ih
    · have hf : p a = false := Bool.eq_false_iff.mpr h
      simp only [List.filter_cons, hf, Bool.not_false]
      exact List.perm_middle.trans (List.Perm.cons a ih)

private lemma p9_list_perm_flatMap_congr {α β : Type*} (l : List α) (f g : α → List β)
    (hfg : ∀ a ∈ l, (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a t ih =>
    simp only [List.flatMap_cons]
    exact (hfg a List.mem_cons_self).append (ih fun x hx => hfg x (List.mem_cons_of_mem a hx))

private lemma p9_multiset_flatMap_congr {α β : Type*} (l : List α) (f g : α → List β)
    (hfg : ∀ a ∈ l, (↑(f a) : Multiset β) = ↑(g a)) :
    (↑(l.flatMap f) : Multiset β) = ↑(l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, ← Multiset.coe_add]
    rw [hfg a List.mem_cons_self, ih fun x hx => hfg x (List.mem_cons_of_mem a hx)]

lemma p9_list_perm_flatMap {α β : Type*} {l1 l2 : List α} (h : l1.Perm l2) (f : α → List β) :
    (l1.flatMap f).Perm (l2.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons a _ ih => exact List.Perm.append_left (f a) ih
  | swap a b l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right (l.flatMap f)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma p9_edgeCode_symm (a b : ℕ) : edgeCode a b = edgeCode b a := by
  unfold edgeCode; split_ifs <;> omega

private lemma p9_edgeCode_inj {a b c d : ℕ}
    (ha : 1 ≤ a) (ha8 : a ≤ 8) (hb : 1 ≤ b) (hb8 : b ≤ 8)
    (hc : 1 ≤ c) (hc8 : c ≤ 8) (hd : 1 ≤ d) (hd8 : d ≤ 8)
    (heq : edgeCode a b = edgeCode c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold edgeCode at heq
  split_ifs at heq <;> omega

private lemma p9_edgeCodes_eq_map_zip (w : List ℕ) :
    edgeCodes w = (w.zip w.tail).map fun ab => edgeCode ab.1 ab.2 := by
  induction w with
  | nil => simp [edgeCodes]
  | cons a t ih =>
    cases t with
    | nil => simp [edgeCodes]
    | cons b r =>
      simp only [edgeCodes, List.tail_cons, List.zip_cons_cons, List.map_cons]
      exact congrArg (edgeCode a b :: ·) ih

private lemma p9_edgeCodes_reverse (w : List ℕ) :
    (edgeCodes w.reverse).Perm (edgeCodes w) := by
  induction w with
  | nil => simp [edgeCodes]
  | cons a t ih =>
    cases t with
    | nil => simp [edgeCodes]
    | cons b r =>
      have hrev : (a :: b :: r).reverse = (b :: r).reverse ++ [a] := by simp
      have hne : (b :: r).reverse ≠ [] := by simp
      have hlast : (b :: r).reverse.getLast hne = b := by simp
      have hconcat : ∀ (l : List ℕ) (x : ℕ) (hl : l ≠ []),
          edgeCodes (l ++ [x]) = edgeCodes l ++ [edgeCode (l.getLast hl) x] := fun l x hl => by
        induction l with
        | nil => exact (hl rfl).elim
        | cons u s ihs =>
          cases s with
          | nil => simp [edgeCodes]
          | cons v s' =>
            simp only [List.cons_append, edgeCodes, List.getLast_cons (List.cons_ne_nil v s')]
            rw [← List.cons_append, ihs (List.cons_ne_nil v s')]
      rw [hrev, hconcat _ a hne, hlast, p9_edgeCode_symm b a]
      change (edgeCodes (b :: r).reverse ++ [edgeCode a b]).Perm (edgeCode a b :: edgeCodes (b :: r))
      exact List.perm_append_comm.trans (List.Perm.cons _ ih)

private lemma p9_mem_edgeCodes_imp_mem {w : List ℕ} {a b : ℕ}
    (hrng : ∀ x ∈ w, 1 ≤ x ∧ x ≤ 8) (ha : 1 ≤ a) (ha8 : a ≤ 8) (hb : 1 ≤ b) (hb8 : b ≤ 8)
    (hmem : edgeCode a b ∈ edgeCodes w) : a ∈ w ∧ b ∈ w := by
  induction w with
  | nil => simp [edgeCodes] at hmem
  | cons u s ih =>
    cases s with
    | nil => simp [edgeCodes] at hmem
    | cons v s' =>
      simp only [edgeCodes, List.mem_cons] at hmem
      rcases hmem with heq | htail
      · have hu := hrng u List.mem_cons_self
        have hv := hrng v (List.mem_cons_of_mem u List.mem_cons_self)
        rcases p9_edgeCode_inj ha ha8 hb hb8 hu.1 hu.2 hv.1 hv.2 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih (fun x hx => hrng x (List.mem_cons_of_mem u hx)) htail
        exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem u h2⟩

private lemma p9_edgeCodes_nodup_of_nodup {w : List ℕ}
    (hnd : w.Nodup) (hrng : ∀ x ∈ w, 1 ≤ x ∧ x ≤ 8) :
    (edgeCodes w).Nodup := by
  induction w with
  | nil => simp [edgeCodes]
  | cons a t ih =>
    cases t with
    | nil => simp [edgeCodes]
    | cons b r =>
      obtain ⟨ha_not, hbr_nd⟩ := List.nodup_cons.mp hnd
      simp only [edgeCodes, List.nodup_cons]
      refine ⟨?_, ih hbr_nd (fun x hx => hrng x (List.mem_cons_of_mem a hx))⟩
      intro hmem
      have ha' := hrng a List.mem_cons_self
      have hb' := hrng b (List.mem_cons_of_mem a List.mem_cons_self)
      have hab := p9_mem_edgeCodes_imp_mem (fun x hx => hrng x (List.mem_cons_of_mem a hx))
        ha'.1 ha'.2 hb'.1 hb'.2 hmem
      exact ha_not hab.1

private lemma p9_mem_zip_tail_imp_mem {w : List ℕ} {a b : ℕ} (h : (a, b) ∈ w.zip w.tail) :
    a ∈ w ∧ b ∈ w := by
  induction w with
  | nil => simp at h
  | cons u t ih =>
    cases t with
    | nil => simp at h
    | cons v s =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with heq | htail
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih htail
        exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem u h2⟩

private lemma p9_first_contact_cut_left {P C L R : List V} {v y : V}
    (hpatch : Patch P [C]) (hPeq : P = L ++ v :: R)
    (hLmiss : ∀ w ∈ L, w ∉ C) (hyP : y ∉ P) (hCvy : s(v, y) ∈ cycleSteps C) :
    PathCover (bag P [C]) 2 := by
  have hC := hpatch.2.2.1.1 C List.mem_cons_self
  obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ := open_cycle_at_edge hC.1 hC.2 hCvy
  have hLv_ne : L ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil v [])
  have hLv_last : (L ++ [v]).getLast hLv_ne = v := List.getLast_append_singleton _
  have hPnd : (L ++ v :: R).Nodup := hPeq ▸ hpatch.2.1
  have hLv_nd : (L ++ [v]).Nodup := by
    rw [List.nodup_append] at hPnd ⊢
    refine ⟨hPnd.1, List.nodup_singleton v, fun x hxL z hz hxz => ?_⟩
    have hzv : z = v := List.mem_singleton.mp hz
    exact hPnd.2.2 x hxL v List.mem_cons_self (hxz.trans hzv)
  have hLo_nd : ((L ++ [v]) ++ o.tail).Nodup := by
    apply p9_nodup_append_tail hLv_ne hone hLv_last hohd hLv_nd hond
    intro x hx1 hx2
    rcases List.mem_append.mp hx1 with hxL | hxv
    · exact (hLmiss x hxL ((hom x).mp hx2)).elim
    · exact List.mem_singleton.mp hxv
  have hLo_len : 2 ≤ ((L ++ [v]) ++ o.tail).length := by
    cases o with
    | nil => exact (hone rfl).elim
    | cons a t =>
      simp only [List.length_cons] at holen
      simp only [List.tail_cons, List.length_append, List.length_singleton]; omega
  have hvR_nd : (v :: R).Nodup := (List.nodup_append.mp hPnd).2.1
  have hy_notvR : y ∉ v :: R := fun h => hyP (hPeq ▸ List.mem_append_right L h)
  have hyvR_nd : (y :: v :: R).Nodup := List.nodup_cons.mpr ⟨hy_notvR, hvR_nd⟩
  have hsteps_P : steps P = steps (L ++ [v]) ++ steps (v :: R) := by
    have h := p9_steps_append_of_end hLv_ne (List.cons_ne_nil v R) hLv_last rfl
    simpa [List.append_assoc, hPeq] using h
  have hsteps_Lo : steps ((L ++ [v]) ++ o.tail) = steps (L ++ [v]) ++ steps o :=
    p9_steps_append_of_end hLv_ne hone hLv_last hohd
  refine ⟨[(L ++ [v]) ++ o.tail, y :: v :: R], by simp, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨hLo_len, hLo_nd⟩
    · exact ⟨by simp, hyvR_nd⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add,
      hsteps_Lo, steps_cons_cons, ← Multiset.cons_coe, bag, cyclesBag, hsteps_P, hobag,
      Sym2.eq_swap (a := y) (b := v)]
    simp only [Multiset.add_cons]
    ac_rfl

/-- Interior vertices of a link `L` (removing both endpoints). -/
private def linkInt (L : List V) : List V :=
  L.tail.dropLast

private lemma mem_linkInt_imp_mem {L : List V} {x : V} (hx : x ∈ linkInt L) : x ∈ L :=
  List.tail_subset L (List.dropLast_subset L.tail hx)

private lemma link_eq_endpoints_of_len2 {L : List V} {a b : V}
    (hne : L ≠ []) (hhd : L.head hne = a) (hlst : L.getLast hne = b) (hlen : L.length = 2) :
    L = [a, b] := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons u t =>
    cases t with
    | nil => simp at hlen
    | cons w r =>
      cases r with
      | nil =>
        have hu : u = a := by simpa using hhd
        have hw : w = b := by simpa using hlst
        rw [hu, hw]
      | cons _ _ => simp at hlen

private lemma link_len_ge3_exists_int {L : List V} {a b : V}
    (hne : L ≠ []) (hhd : L.head hne = a) (hlst : L.getLast hne = b) (hlen : 3 ≤ L.length) :
    ∃ x R, L = a :: x :: R ∧ x ∈ linkInt L ∧ R ≠ [] ∧
      (x :: R).getLast (List.cons_ne_nil x R) = b := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons u t =>
    cases t with
    | nil => simp at hlen
    | cons x r =>
      cases r with
      | nil => simp at hlen
      | cons z r' =>
        have hu : u = a := by simpa using hhd
        subst hu
        refine ⟨x, z :: r', rfl, ?_, List.cons_ne_nil z r', ?_⟩
        · simp [linkInt]
        · simpa [List.getLast_cons (List.cons_ne_nil x (z :: r'))] using hlst

private lemma link_mem_iff_ends_or_int {L : List V} {a b : V}
    (hne : L ≠ []) (hhd : L.head hne = a) (hlst : L.getLast hne = b) (hlen : 2 ≤ L.length) (x : V) :
    x ∈ L ↔ x = a ∨ x = b ∨ x ∈ linkInt L := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons u t =>
    have hu : u = a := by simpa using hhd
    subst hu
    have ht_ne : t ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
    have ht_last : t.getLast ht_ne = b := by simpa [List.getLast_cons ht_ne] using hlst
    have ht_eq : t = t.dropLast ++ [b] := by
      simpa [ht_last] using (List.dropLast_append_getLast ht_ne).symm
    conv_lhs => rw [ht_eq]
    simp only [linkInt, List.tail_cons, List.mem_cons, List.mem_append]
    tauto

private lemma linkInt_reverse (L : List V) :
    linkInt L.reverse = (linkInt L).reverse := by
  cases L with
  | nil => simp [linkInt]
  | cons a t =>
    cases t with
    | nil => simp [linkInt]
    | cons b r =>
      have hne : b :: r ≠ [] := List.cons_ne_nil b r
      have hsplit : b :: r = (b :: r).dropLast ++ [(b :: r).getLast hne] :=
        (List.dropLast_append_getLast hne).symm
      unfold linkInt
      conv_lhs => rw [hsplit]
      conv_rhs => rw [hsplit]
      simp [List.reverse_cons, List.reverse_append]

/-- Split a `Nodup` list `P` at all vertices satisfying a predicate `S`. -/
private lemma split_list_at_contacts (S : V → Prop) :
    ∀ (P : List V), P.Nodup → (hK : P.filter (fun v => decide (S v)) ≠ []) →
    ∃ (Ltail Rtail : List V) (segs : List (List V)),
      let K := P.filter fun v => decide (S v)
      have hPne : P ≠ [] := fun h0 => hK (by simp [h0])
      (∃ hL : Ltail ≠ [], Ltail.head hL = P.head hPne ∧ Ltail.getLast hL = K.head hK ∧
        ∀ x ∈ Ltail.dropLast, ¬ S x) ∧
      (∃ hR : Rtail ≠ [], Rtail.head hR = K.getLast hK ∧ Rtail.getLast hR = P.getLast hPne ∧
        ∀ x ∈ Rtail.tail, ¬ S x) ∧
      Ltail.Nodup ∧ Rtail.Nodup ∧
      ∃ _hlen : segs.length + 1 = K.length,
      (∀ (i : ℕ) (hi : i < segs.length),
        let seg := segs[i]
        2 ≤ seg.length ∧ seg.Nodup ∧
        (∃ hne : seg ≠ [], seg.head hne = K[i]'(by omega) ∧ seg.getLast hne = K[i + 1]'(by omega)) ∧
        ∀ x ∈ linkInt seg, ¬ S x) ∧
      (Ltail.dropLast ++ segs.flatMap linkInt ++ Rtail.tail).Nodup ∧
      (∀ x, x ∈ P ↔ x ∈ Ltail.dropLast ∨ x ∈ K ∨ x ∈ segs.flatMap linkInt ∨ x ∈ Rtail.tail) ∧
      steps P = steps Ltail ++ segs.flatMap steps ++ steps Rtail := by
  intro P
  induction P with
  | nil => intro _ hK; simp at hK
  | cons a t ih =>
    intro hnd hK
    obtain ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd
    by_cases hSa : S a
    · have hK_eq : (a :: t).filter (fun v => decide (S v)) = a :: t.filter (fun v => decide (S v)) := by
        simp [hSa]
      by_cases htK : t.filter (fun v => decide (S v)) = []
      · have hK1 : (a :: t).filter (fun v => decide (S v)) = [a] := by rw [hK_eq, htK]
        have ht_noS : ∀ x ∈ t, ¬ S x := fun x hxt hSx => by
          have : x ∈ t.filter (fun v => decide (S v)) := List.mem_filter.mpr ⟨hxt, decide_eq_true hSx⟩
          rw [htK] at this; cases this
        refine ⟨[a], a :: t, [], ?_, ?_, List.nodup_singleton a, hnd, ?_, ?_, ?_, ?_, ?_⟩
        · exact ⟨List.cons_ne_nil a [], rfl, by simp [hK1], by simp⟩
        · exact ⟨List.cons_ne_nil a t, by simp [hK1], rfl, fun x hx => ht_noS x hx⟩
        · simp [hK1]
        · intro i hi; simp at hi
        · simpa using ht_nd
        · intro x; simp [hK1, List.mem_cons]
        · simp [steps]
      · obtain ⟨L', R', segs', ⟨hL'ne, hL'hd, hL'last, hL'noS⟩, ⟨hR'ne, hR'hd, hR'last, hR'noS⟩,
          hL'nd, hR'nd, hlen', hsegs', hflat_nd, hmem_t, hsteps_t⟩ := ih ht_nd htK
        have htne : t ≠ [] := fun h0 => htK (by simp [h0])
        have ha_notL' : a ∉ L' := fun h => by
          have hL'split : L' = L'.dropLast ++ [L'.getLast hL'ne] :=
            (List.dropLast_append_getLast hL'ne).symm
          rw [hL'split] at h
          rcases List.mem_append.mp h with h1 | h2
          · exact ha_not ((hmem_t a).mpr (Or.inl h1))
          · have : a = (t.filter (fun v => decide (S v))).head htK :=
              (List.mem_singleton.mp h2).trans hL'last
            exact ha_not ((hmem_t a).mpr (Or.inr (Or.inl (this ▸ List.head_mem htK))))
        have hseg0_nd : (a :: L').Nodup := List.nodup_cons.mpr ⟨ha_notL', hL'nd⟩
        have hseg0_len : 2 ≤ (a :: L').length := by
          cases L' with
          | nil => exact (hL'ne rfl).elim
          | cons _ _ => simp
        refine ⟨[a], R', (a :: L') :: segs', ?_, ?_, List.nodup_singleton a, hR'nd, ?_, ?_, ?_, ?_, ?_⟩
        · exact ⟨List.cons_ne_nil a [], rfl, by simp [hK_eq], by simp⟩
        · refine ⟨hR'ne, ?_, by simpa [List.getLast_cons htne] using hR'last, hR'noS⟩
          have hlst : ((a :: t).filter (fun v => decide (S v))).getLast hK =
              (t.filter (fun v => decide (S v))).getLast htK := by
            simp only [hK_eq, List.getLast_cons htK]
          exact hR'hd.trans hlst.symm
        · simp [hK_eq, hlen']
        · intro i hi
          cases i with
          | zero =>
            refine ⟨hseg0_len, hseg0_nd, ⟨List.cons_ne_nil a L', ?_, ?_⟩, ?_⟩
            · simp [hK_eq]
            · simp only [List.getElem_cons_zero, List.getLast_cons hL'ne, hL'last, hK_eq,
                List.getElem_cons_succ, List.head_eq_getElem_zero]
            · simpa [linkInt] using hL'noS
          | succ j =>
            have hj : j < segs'.length := by simp at hi; omega
            obtain ⟨h1, h2, ⟨h3ne, h3hd, h3lst⟩, h4⟩ := hsegs' j hj
            refine ⟨h1, h2, ⟨h3ne, ?_, ?_⟩, h4⟩
            · simpa [hK_eq] using h3hd
            · simpa [hK_eq] using h3lst
        · simpa [linkInt, List.flatMap_cons, List.append_assoc] using hflat_nd
        · intro x
          simp only [List.dropLast_singleton, List.flatMap_cons, linkInt,
            List.tail_cons, List.mem_append, hK_eq, List.mem_cons]
          rw [hmem_t x]; tauto
        · cases t with
          | nil => exact (htne rfl).elim
          | cons b t' =>
            cases L' with
            | nil => exact (hL'ne rfl).elim
            | cons u L'' =>
              have hub : u = b := by simpa using hL'hd
              subst hub
              simp only [steps_cons_cons, List.flatMap_cons, steps_singleton, List.nil_append,
                List.cons_append, hsteps_t]
    · have hK_eq : (a :: t).filter (fun v => decide (S v)) = t.filter (fun v => decide (S v)) := by
        simp [hSa]
      have htK : t.filter (fun v => decide (S v)) ≠ [] := by rwa [← hK_eq]
      have htne : t ≠ [] := fun h0 => htK (by simp [h0])
      obtain ⟨L', R', segs', ⟨hL'ne, hL'hd, hL'last, hL'noS⟩, ⟨hR'ne, hR'hd, hR'last, hR'noS⟩,
        hL'nd, hR'nd, hlen', hsegs', hflat_nd, hmem_t, hsteps_t⟩ := ih ht_nd htK
      have ha_notL' : a ∉ L' := fun h => by
        have hL'split : L' = L'.dropLast ++ [L'.getLast hL'ne] :=
          (List.dropLast_append_getLast hL'ne).symm
        rw [hL'split] at h
        rcases List.mem_append.mp h with h1 | h2
        · exact ha_not ((hmem_t a).mpr (Or.inl h1))
        · have : a = (t.filter (fun v => decide (S v))).head htK :=
            (List.mem_singleton.mp h2).trans hL'last
          exact ha_not ((hmem_t a).mpr (Or.inr (Or.inl (this ▸ List.head_mem htK))))
      have ha_notflat : a ∉ L'.dropLast ++ segs'.flatMap linkInt ++ R'.tail := fun h => by
        simp only [List.mem_append] at h
        rcases h with (h1 | h2) | h3
        · exact ha_not ((hmem_t a).mpr (Or.inl h1))
        · exact ha_not ((hmem_t a).mpr (Or.inr (Or.inr (Or.inl h2))))
        · exact ha_not ((hmem_t a).mpr (Or.inr (Or.inr (Or.inr h3))))
      have hdl_eq : (a :: L').dropLast = a :: L'.dropLast := by
        cases L' with
        | nil => exact (hL'ne rfl).elim
        | cons _ _ => rfl
      refine ⟨a :: L', R', segs', ?_, ?_, List.nodup_cons.mpr ⟨ha_notL', hL'nd⟩, hR'nd, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨List.cons_ne_nil a L', rfl, ?_, ?_⟩
        · simpa [List.getLast_cons hL'ne, hK_eq] using hL'last
        · intro x hx
          rw [hdl_eq] at hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hSa
          · exact hL'noS x hx'
      · exact ⟨hR'ne, by simpa [hK_eq] using hR'hd, by simpa [List.getLast_cons htne] using hR'last, hR'noS⟩
      · simp [hK_eq, hlen']
      · simpa [hK_eq] using hsegs'
      · rw [hdl_eq]; simp only [List.cons_append, List.nodup_cons]; exact ⟨ha_notflat, hflat_nd⟩
      · intro x
        rw [hdl_eq, hK_eq]
        simp only [List.mem_cons]
        rw [hmem_t x]; tauto
      · cases t with
        | nil => exact (htne rfl).elim
        | cons b t' =>
          cases L' with
          | nil => exact (hL'ne rfl).elim
          | cons u L'' =>
            have hub : u = b := by simpa using hL'hd
            subst hub
            simp only [steps_cons_cons, List.cons_append, hsteps_t]

/-- Concatenate a nonempty chain of oriented links along a `Nodup` label sequence `W`. -/
private def expandChain (lbl : ℕ → V) (linkFor : ℕ → ℕ → List V) : List ℕ → List V
  | [] => []
  | [a] => [lbl a]
  | a :: b :: rest => (linkFor a b).dropLast ++ expandChain lbl linkFor (b :: rest)

private lemma expandChain_props {r : ℕ} {lbl : ℕ → V} {linkFor : ℕ → ℕ → List V}
    (hlbl_inj : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r → lbl i = lbl j → i = j)
    (W : List ℕ) (hWne : W ≠ []) (hWnd : W.Nodup) (hWrng : ∀ x ∈ W, 1 ≤ x ∧ x ≤ r)
    (hlink : ∀ a b, (a, b) ∈ W.zip W.tail →
      2 ≤ (linkFor a b).length ∧ (linkFor a b).Nodup ∧
      ∃ hne : linkFor a b ≠ [], (linkFor a b).head hne = lbl a ∧ (linkFor a b).getLast hne = lbl b)
    (hInt_nd : ((W.zip W.tail).flatMap fun ab => linkInt (linkFor ab.1 ab.2)).Nodup)
    (hInt_off : ∀ x, x ∈ ((W.zip W.tail).flatMap fun ab => linkInt (linkFor ab.1 ab.2)) →
      ∀ i, 1 ≤ i → i ≤ r → x ≠ lbl i) :
    ∃ hne : expandChain lbl linkFor W ≠ [],
      (expandChain lbl linkFor W).head hne = lbl (W.head hWne) ∧
      (expandChain lbl linkFor W).getLast hne = lbl (W.getLast hWne) ∧
      (expandChain lbl linkFor W).Nodup ∧
      (∀ x, x ∈ expandChain lbl linkFor W ↔
        (∃ i ∈ W, x = lbl i) ∨ x ∈ ((W.zip W.tail).flatMap fun ab => linkInt (linkFor ab.1 ab.2))) ∧
      steps (expandChain lbl linkFor W) = (W.zip W.tail).flatMap fun ab => steps (linkFor ab.1 ab.2) := by
  induction W with
  | nil => exact (hWne rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨List.cons_ne_nil (lbl a) [], rfl, rfl, List.nodup_singleton _, ?_, ?_⟩
      · intro x; simp [expandChain]
      · simp [expandChain, steps]
    | cons b rest =>
      obtain ⟨ha_not, hbr_nd⟩ := List.nodup_cons.mp hWnd
      have hzip_eq : (a :: b :: rest).zip (a :: b :: rest).tail =
          (a, b) :: (b :: rest).zip (b :: rest).tail := by simp
      have hab_in : (a, b) ∈ (a :: b :: rest).zip (a :: b :: rest).tail := by rw [hzip_eq]; simp
      obtain ⟨hL2, hLnd, hLne, hLhd, hLlst⟩ := hlink a b hab_in
      rw [hzip_eq, List.flatMap_cons] at hInt_nd hInt_off ⊢
      obtain ⟨hInt1_nd, hInt2_nd, hInt_disj⟩ := List.nodup_append.mp hInt_nd
      obtain ⟨hrec_ne, hrec_hd, hrec_lst, hrec_nd, hrec_mem, hrec_steps⟩ := ih
        (List.cons_ne_nil b rest) hbr_nd (fun x hx => hWrng x (List.mem_cons_of_mem a hx))
        (fun u v huv => hlink u v (by rw [hzip_eq]; exact List.mem_cons_of_mem _ huv))
        hInt2_nd (fun x hx => hInt_off x (List.mem_append_right _ hx))
      have hLsplit : linkFor a b = (linkFor a b).dropLast ++ [lbl b] := by
        simpa [hLlst] using (List.dropLast_append_getLast hLne).symm
      have hdl_ne : (linkFor a b).dropLast ≠ [] := by
        intro h0; have := congrArg List.length hLsplit; rw [h0] at this; simp at this; omega
      have hdl_hd : (linkFor a b).dropLast.head hdl_ne = lbl a := by
        have h1 : ((linkFor a b).dropLast ++ [lbl b]).head (List.append_ne_nil_of_left_ne_nil hdl_ne _) =
            (linkFor a b).dropLast.head hdl_ne := List.head_append_of_ne_nil hdl_ne
        rw [← h1]; simpa [← hLsplit] using hLhd
      have hdl_mem : ∀ x, x ∈ (linkFor a b).dropLast ↔ x = lbl a ∨ x ∈ linkInt (linkFor a b) := by
        intro x
        cases hL_eq : linkFor a b with
        | nil => exact (hLne hL_eq).elim
        | cons u s =>
          have hua : u = lbl a := by
            have := List.head?_eq_some_head hLne
            rw [hLhd, hL_eq] at this; exact Option.some.inj this
          subst hua
          have hs_ne : s ≠ [] := by intro h0; rw [hL_eq, h0] at hL2; simp at hL2
          have hdl_cons : (lbl a :: s).dropLast = lbl a :: s.dropLast := by
            cases s with
            | nil => exact (hs_ne rfl).elim
            | cons _ _ => rfl
          simp only [hdl_cons, linkInt, List.tail_cons, List.mem_cons]
      have hdl_nd : (linkFor a b).dropLast.Nodup := (List.nodup_append.mp (hLsplit ▸ hLnd)).1
      have hne_out : (linkFor a b).dropLast ++ expandChain lbl linkFor (b :: rest) ≠ [] :=
        List.append_ne_nil_of_left_ne_nil hdl_ne _
      refine ⟨hne_out, ?_, ?_, ?_, ?_, ?_⟩
      · change ((linkFor a b).dropLast ++ expandChain lbl linkFor (b :: rest)).head hne_out = lbl a
        rw [List.head_append_of_ne_nil hdl_ne, hdl_hd]
      · change ((linkFor a b).dropLast ++ expandChain lbl linkFor (b :: rest)).getLast hne_out =
          lbl ((a :: b :: rest).getLast (List.cons_ne_nil a (b :: rest)))
        rw [List.getLast_append_of_ne_nil _ hrec_ne, hrec_lst,
          List.getLast_cons (List.cons_ne_nil b rest)]
      · change ((linkFor a b).dropLast ++ expandChain lbl linkFor (b :: rest)).Nodup
        rw [List.nodup_append]
        refine ⟨hdl_nd, hrec_nd, fun x hx1 y hy2 hxy => ?_⟩
        subst hxy
        rcases (hdl_mem x).mp hx1 with rfl | hx_int
        · rcases (hrec_mem (lbl a)).mp hy2 with ⟨j, hj_in, hlbl_eq⟩ | hy_int
          · have ha' := hWrng a List.mem_cons_self
            have hj' := hWrng j (List.mem_cons_of_mem a hj_in)
            have haj : a = j := hlbl_inj a j ha'.1 ha'.2 hj'.1 hj'.2 hlbl_eq
            exact ha_not (haj ▸ hj_in)
          · have ha' := hWrng a List.mem_cons_self
            exact hInt_off (lbl a) (List.mem_append_right _ hy_int) a ha'.1 ha'.2 rfl
        · rcases (hrec_mem x).mp hy2 with ⟨j, hj_in, rfl⟩ | hy_int
          · have hj' := hWrng j (List.mem_cons_of_mem a hj_in)
            exact hInt_off (lbl j) (List.mem_append_left _ hx_int) j hj'.1 hj'.2 rfl
          · exact hInt_disj x hx_int x hy_int rfl
      · intro x
        change x ∈ (linkFor a b).dropLast ++ expandChain lbl linkFor (b :: rest) ↔ _
        rw [List.mem_append, hdl_mem x, hrec_mem x, List.mem_append]
        simp only [List.mem_cons]
        constructor
        · rintro ((rfl | h1) | (⟨j, hj, rfl⟩ | h2))
          · exact Or.inl ⟨a, Or.inl rfl, rfl⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inl ⟨j, Or.inr hj, rfl⟩
          · exact Or.inr (Or.inr h2)
        · rintro (⟨j, rfl | hj, rfl⟩ | (h1 | h2))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h2)
      · change steps ((linkFor a b).dropLast ++ expandChain lbl linkFor (b :: rest)) =
          steps (linkFor a b) ++ ((b :: rest).zip (b :: rest).tail).flatMap fun ab => steps (linkFor ab.1 ab.2)
        have hstep_eq : (linkFor a b).dropLast ++ expandChain lbl linkFor (b :: rest) =
            linkFor a b ++ (expandChain lbl linkFor (b :: rest)).tail := by
          cases hrec_eq : expandChain lbl linkFor (b :: rest) with
          | nil => exact (hrec_ne hrec_eq).elim
          | cons v vt =>
            have hvb : v = lbl b := by
              have := List.head?_eq_some_head hrec_ne
              rw [hrec_hd, hrec_eq] at this; exact Option.some.inj this
            subst hvb
            conv_rhs => rw [hLsplit]
            rw [List.tail_cons, List.append_assoc, List.singleton_append]
        rw [hstep_eq, p9_steps_append_of_end hLne hrec_ne hLlst (by simpa using hrec_hd), hrec_steps]

/-- Abstract link-bundle representation of a path `P` and edge-disjoint cycle `C` sharing `r` contacts
    (`3 <= r <= 8`). -/
private structure LinkBundle (V : Type*) (r : ℕ) (B : Multiset (Sym2 V)) where
  hr3 : 3 ≤ r
  hr8 : r ≤ 8
  lbl : ℕ → V
  lbl_inj : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r → lbl i = lbl j → i = j
  Ltail : List V
  Rtail : List V
  hLne : Ltail ≠ []
  hRne : Rtail ≠ []
  hLlast : Ltail.getLast hLne = lbl 1
  hRhd : Rtail.head hRne = lbl r
  hLnd : Ltail.Nodup
  hRnd : Rtail.Nodup
  plink : ℕ → List V
  hplink : ∀ i, 1 ≤ i → i < r →
    2 ≤ (plink i).length ∧ (plink i).Nodup ∧
    ∃ hne : (plink i) ≠ [], (plink i).head hne = lbl i ∧ (plink i).getLast hne = lbl (i + 1)
  Qcyc : List ℕ
  hQperm : Qcyc.Perm (iota1 r)
  clink : Fin r → List V
  hclink : ∀ k : Fin r,
    let a := Qcyc[k.1]'(by rw [hQperm.length_eq, length_iota1]; exact k.2)
    let b := Qcyc[(k.1 + 1) % r]'(by rw [hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega))
    2 ≤ (clink k).length ∧ (clink k).Nodup ∧
    ∃ hne : (clink k) ≠ [], (clink k).head hne = lbl a ∧ (clink k).getLast hne = lbl b
  hIntNd : (Ltail.dropLast ++ ((iota1 (r - 1)).flatMap fun i => linkInt (plink i)) ++
    ((List.finRange r).flatMap fun k => linkInt (clink k)) ++ Rtail.tail).Nodup
  hIntOff : ∀ x, x ∈ (Ltail.dropLast ++ ((iota1 (r - 1)).flatMap fun i => linkInt (plink i)) ++
    ((List.finRange r).flatMap fun k => linkInt (clink k)) ++ Rtail.tail) →
    ∀ i, 1 ≤ i → i ≤ r → x ≠ lbl i
  hBag : (↑(steps Ltail) : Multiset (Sym2 V)) +
    ↑((iota1 (r - 1)).flatMap fun i => steps (plink i)) +
    ↑((List.finRange r).flatMap fun k => steps (clink k)) +
    ↑(steps Rtail) = B

/-- Rebuild a genuine `Patch P' [C']` with `bag P' [C'] = B` from a `LinkBundle V r B` when `B.Nodup`,
    preserving `Ltail.dropLast`, all `clink` edges, and `P' ∩ C' = lbl(1..r)`. -/
private lemma rebuild_patch_of_bundle {r : ℕ} {B : Multiset (Sym2 V)}
    (hBnd : B.Nodup) (lb : LinkBundle V r B) :
    ∃ (P' C' : List V) (R' : List V),
      Patch P' [C'] ∧ bag P' [C'] = B ∧
      P' = lb.Ltail.dropLast ++ lb.lbl 1 :: R' ∧
      (∀ x ∈ lb.Ltail.dropLast, x ∉ C') ∧
      (∀ x, x ∈ P' ↔ x ∈ lb.Ltail.dropLast ∨ (∃ i, 1 ≤ i ∧ i ≤ r ∧ x = lb.lbl i) ∨
        x ∈ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ∨ x ∈ lb.Rtail.tail) ∧
      (∀ x, x ∈ C' ↔ (∃ i, 1 ≤ i ∧ i ≤ r ∧ x = lb.lbl i) ∨
        x ∈ ((List.finRange r).flatMap fun k => linkInt (lb.clink k))) ∧
      (↑(cycleSteps C') : Multiset (Sym2 V)) =
        ↑((List.finRange r).flatMap fun k => steps (lb.clink k)) := by
  have hr3 := lb.hr3
  have hQlen : lb.Qcyc.length = r := by rw [lb.hQperm.length_eq, length_iota1]
  have hQnd : lb.Qcyc.Nodup := lb.hQperm.nodup_iff.mpr (nodup_iota1 r)
  -- Build `P_core` along `iota1 r` using `plink`.
  have hzip_iota : (iota1 r).zip (iota1 r).tail = (iota1 (r - 1)).map fun i => (i, i + 1) := by
    refine List.ext_getElem (by simp [length_iota1]) fun j hj1 hj2 => ?_
    simp only [List.getElem_zip, List.getElem_tail, List.getElem_map, iota1, List.getElem_range]
  let pLinkFor : ℕ → ℕ → List V := fun a _ => lb.plink a
  have hInt_parts := List.nodup_append.mp lb.hIntNd
  have hInt_lpc := List.nodup_append.mp hInt_parts.1
  have hInt_lp := List.nodup_append.mp hInt_lpc.1
  have hPInt_eq : ((iota1 r).zip (iota1 r).tail).flatMap (fun ab => linkInt (pLinkFor ab.1 ab.2)) =
      (iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i) := by
    rw [hzip_iota, List.flatMap_map]
  have hPsteps_eq : ((iota1 r).zip (iota1 r).tail).flatMap (fun ab => steps (pLinkFor ab.1 ab.2)) =
      (iota1 (r - 1)).flatMap fun i => steps (lb.plink i) := by
    rw [hzip_iota, List.flatMap_map]
  have hiota_ne : iota1 r ≠ [] := by intro h0; have := congrArg List.length h0; rw [length_iota1] at this; simp at this; omega
  have hiota_hd : (iota1 r).head hiota_ne = 1 := by
    cases r with
    | zero => omega
    | succ k => simp [iota1, List.range_succ_eq_map]
  have hiota_last : (iota1 r).getLast hiota_ne = r := by
    rw [List.getLast_eq_getElem]; simp [iota1]; omega
  obtain ⟨hPcore_ne, hPcore_hd, hPcore_lst, hPcore_nd, hPcore_mem, hPcore_steps⟩ :=
    expandChain_props (linkFor := pLinkFor) lb.lbl_inj (iota1 r) hiota_ne (nodup_iota1 r) (fun x hx => mem_iota1.mp hx)
      (fun a b hab => by
        rw [hzip_iota, List.mem_map] at hab
        obtain ⟨i, hi, hp⟩ := hab
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        have hi' := mem_iota1.mp hi
        exact lb.hplink i hi'.1 (by omega))
      (by rw [hPInt_eq]; exact hInt_lp.2.1)
      (fun x hx i hi1 hir => lb.hIntOff x (by rw [hPInt_eq] at hx; simp [hx]) i hi1 hir)
  rw [hiota_hd] at hPcore_hd
  rw [hiota_last] at hPcore_lst
  rw [hPInt_eq] at hPcore_mem
  rw [hPsteps_eq] at hPcore_steps
  -- Glue `Ltail` + `Pcore.tail` + `Rtail.tail` to form `P'`.
  let Pcore := expandChain lb.lbl pLinkFor (iota1 r)
  let P1 := lb.Ltail ++ Pcore.tail
  have hP1_ne : P1 ≠ [] := List.append_ne_nil_of_left_ne_nil lb.hLne _
  have hP1_lst : P1.getLast hP1_ne = lb.lbl r := by
    cases hPc : Pcore with
    | nil => exact (hPcore_ne hPc).elim
    | cons u s =>
      cases s with
      | nil =>
        have hlen := congrArg List.length hPcore_steps
        change (steps Pcore).length = _ at hlen
        have h1 : (steps [u]).length = 0 := by simp [steps]
        rw [hPc, h1] at hlen
        have hmem1 : 1 ∈ iota1 (r - 1) := mem_iota1.mpr ⟨by omega, by omega⟩
        have hst_pos : 0 < (steps (lb.plink 1)).length := by
          rw [steps_length]; have := (lb.hplink 1 (by omega) (by omega)).1; omega
        have hfm_pos : 0 < ((iota1 (r - 1)).flatMap fun i => steps (lb.plink i)).length := by
          obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hst_pos
          exact List.length_pos_of_mem (List.mem_flatMap.mpr ⟨1, hmem1, he⟩)
        omega
      | cons v s' =>
        have hsne : Pcore.tail ≠ [] := by rw [hPc]; exact List.cons_ne_nil v s'
        have h1 : (lb.Ltail ++ Pcore.tail).getLast hP1_ne = Pcore.tail.getLast hsne :=
          List.getLast_append_of_ne_nil hP1_ne hsne
        have h2 : Pcore.tail.getLast hsne = Pcore.getLast hPcore_ne := by
          have ht1 := List.getLast?_eq_some_getLast hsne
          have ht2 := List.getLast?_eq_some_getLast hPcore_ne
          have hq : Pcore.tail.getLast? = Pcore.getLast? := by
            rw [hPc, List.tail_cons, List.getLast?_cons_cons]
          exact Option.some.inj (ht1.symm.trans (hq.trans ht2))
        exact h1.trans (h2.trans hPcore_lst)
  have hP1_nd : P1.Nodup := by
    apply p9_nodup_append_tail lb.hLne hPcore_ne lb.hLlast hPcore_hd lb.hLnd hPcore_nd
    intro x hxL hxPc
    have hLsp : lb.Ltail = lb.Ltail.dropLast ++ [lb.lbl 1] := by
      simpa [lb.hLlast] using (List.dropLast_append_getLast lb.hLne).symm
    rw [hLsp] at hxL
    rcases List.mem_append.mp hxL with hx_dl | hx1
    · rcases (hPcore_mem x).mp hxPc with ⟨i, hi, rfl⟩ | hx_pi
      · have hi' := mem_iota1.mp hi
        exact (lb.hIntOff (lb.lbl i) (by simp [hx_dl]) i hi'.1 hi'.2 rfl).elim
      · exact (hInt_lp.2.2 x hx_dl x hx_pi rfl).elim
    · exact List.mem_singleton.mp hx1
  have hP1_mem : ∀ x, x ∈ P1 ↔ x ∈ lb.Ltail.dropLast ∨ (∃ i, 1 ≤ i ∧ i ≤ r ∧ x = lb.lbl i) ∨
      x ∈ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) := by
    intro x
    rw [p9_mem_append_tail lb.hLne hPcore_ne lb.hLlast hPcore_hd, hPcore_mem]
    have hLsp : lb.Ltail = lb.Ltail.dropLast ++ [lb.lbl 1] := by
      simpa [lb.hLlast] using (List.dropLast_append_getLast lb.hLne).symm
    constructor
    · rintro (hxL | ⟨i, hi, rfl⟩ | hxpi)
      · rw [hLsp] at hxL
        rcases List.mem_append.mp hxL with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨1, by omega, by omega, List.mem_singleton.mp h2⟩)
      · have hi' := mem_iota1.mp hi
        exact Or.inr (Or.inl ⟨i, hi'.1, hi'.2, rfl⟩)
      · exact Or.inr (Or.inr hxpi)
    · rintro (h1 | ⟨i, hi1, hir, rfl⟩ | h3)
      · exact Or.inl (hLsp ▸ List.mem_append_left _ h1)
      · exact Or.inr (Or.inl ⟨i, mem_iota1.mpr ⟨hi1, hir⟩, rfl⟩)
      · exact Or.inr (Or.inr h3)
  let P' := P1 ++ lb.Rtail.tail
  have hP'_nd : P'.Nodup := by
    apply p9_nodup_append_tail hP1_ne lb.hRne hP1_lst lb.hRhd hP1_nd lb.hRnd
    intro x hx1 hxR
    cases hRt : lb.Rtail with
    | nil => exact (lb.hRne hRt).elim
    | cons u s =>
      have hur : u = lb.lbl r := by
        have := List.head?_eq_some_head lb.hRne
        rw [lb.hRhd, hRt] at this; exact Option.some.inj this
      subst hur
      rw [hRt] at hxR
      rcases List.mem_cons.mp hxR with rfl | hxs
      · rfl
      · have hxs' : x ∈ lb.Rtail.tail := by rw [hRt]; exact hxs
        rcases (hP1_mem x).mp hx1 with hxdl | ⟨i, hi1, hir, rfl⟩ | hxpi
        · exact (hInt_parts.2.2 x (by simp [hxdl]) x hxs' rfl).elim
        · exact (lb.hIntOff (lb.lbl i) (by simp [hxs']) i hi1 hir rfl).elim
        · exact (hInt_parts.2.2 x (by simp [hxpi]) x hxs' rfl).elim
  have hP'_mem : ∀ x, x ∈ P' ↔ x ∈ lb.Ltail.dropLast ∨ (∃ i, 1 ≤ i ∧ i ≤ r ∧ x = lb.lbl i) ∨
      x ∈ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ∨ x ∈ lb.Rtail.tail := by
    intro x
    rw [p9_mem_append_tail hP1_ne lb.hRne hP1_lst lb.hRhd, hP1_mem]
    cases hRt : lb.Rtail with
    | nil => exact (lb.hRne hRt).elim
    | cons u s =>
      have hur : u = lb.lbl r := by
        have := List.head?_eq_some_head lb.hRne
        rw [lb.hRhd, hRt] at this; exact Option.some.inj this
      subst hur
      simp only [List.mem_cons, List.tail_cons]
      constructor
      · rintro ((h1 | h2 | h3) | (rfl | h4))
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inl ⟨r, by omega, le_rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr h4))
      · rintro (h1 | h2 | h3 | h4)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inl h2))
        · exact Or.inl (Or.inr (Or.inr h3))
        · exact Or.inr (Or.inr h4)
  have hP'_steps : steps P' = steps lb.Ltail ++ ((iota1 (r - 1)).flatMap fun i => steps (lb.plink i)) ++
      steps lb.Rtail := by
    rw [p9_steps_append_of_end hP1_ne lb.hRne hP1_lst lb.hRhd,
      p9_steps_append_of_end lb.hLne hPcore_ne lb.hLlast hPcore_hd, hPcore_steps]
  have hP'_split : P' = lb.Ltail.dropLast ++ lb.lbl 1 :: (Pcore.tail ++ lb.Rtail.tail) := by
    have hLsp : lb.Ltail = lb.Ltail.dropLast ++ [lb.lbl 1] := by
      simpa [lb.hLlast] using (List.dropLast_append_getLast lb.hLne).symm
    conv_lhs => dsimp only [P', P1]; rw [hLsp]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  -- Build `C'` by concatenating `(lb.clink k).dropLast` over `k ∈ List.finRange r`.
  let C' : List V := (List.finRange r).flatMap fun k => (lb.clink k).dropLast
  have hdl_clink_mem : ∀ (k : Fin r) (x : V),
      x ∈ (lb.clink k).dropLast ↔
        x = lb.lbl (lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2)) ∨ x ∈ linkInt (lb.clink k) := by
    intro k x
    obtain ⟨hc2, _, hcne, hchd, _⟩ := lb.hclink k
    cases hck : lb.clink k with
    | nil => exact (hcne hck).elim
    | cons u s =>
      have hu : u = lb.lbl (lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2)) := by
        have := List.head?_eq_some_head hcne
        rw [hchd, hck] at this; exact Option.some.inj this
      have hsne : s ≠ [] := by intro h0; rw [hck, h0] at hc2; simp at hc2
      have hdl : (u :: s).dropLast = u :: s.dropLast := by
        cases s with
        | nil => exact (hsne rfl).elim
        | cons _ _ => rfl
      subst hu
      simp only [hdl, linkInt, List.tail_cons, List.mem_cons]
  have hC'_mem : ∀ x, x ∈ C' ↔ (∃ i, 1 ≤ i ∧ i ≤ r ∧ x = lb.lbl i) ∨
      x ∈ ((List.finRange r).flatMap fun k => linkInt (lb.clink k)) := by
    intro x
    simp only [C', List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, hxk⟩
      rcases (hdl_clink_mem k x).mp hxk with rfl | hint
      · have hmem : lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2) ∈ iota1 r :=
          lb.hQperm.subset (List.getElem_mem _)
        have hrng := mem_iota1.mp hmem
        exact Or.inl ⟨_, hrng.1, hrng.2, rfl⟩
      · exact Or.inr ⟨k, hint⟩
    · rintro (⟨i, hi1, hir, rfl⟩ | ⟨k, hint⟩)
      · have hi_in : i ∈ lb.Qcyc := lb.hQperm.mem_iff.mpr (mem_iota1.mpr ⟨hi1, hir⟩)
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hi_in
        let k : Fin r := ⟨idx, by omega⟩
        refine ⟨k, (hdl_clink_mem k (lb.lbl i)).mpr (Or.inl ?_)⟩
        congr 1; exact hget.symm
      · exact ⟨k, (hdl_clink_mem k x).mpr (Or.inr hint)⟩
  have hC'_nd : C'.Nodup := by
    have haux : ∀ (ks : List (Fin r)), ks.Nodup →
        (ks.flatMap fun k => linkInt (lb.clink k)).Nodup →
        (ks.flatMap fun k => (lb.clink k).dropLast).Nodup := fun ks => by
      induction ks with
      | nil => intro _ _; simp
      | cons k rest ih =>
        intro hks_nd hint_nd
        obtain ⟨hk_not, hrest_nd⟩ := List.nodup_cons.mp hks_nd
        rw [List.flatMap_cons, List.nodup_append] at hint_nd
        rw [List.flatMap_cons, List.nodup_append]
        obtain ⟨hc2, hcnd, hcne, hchd, hclst⟩ := lb.hclink k
        have hdl_nd : (lb.clink k).dropLast.Nodup := by
          have hsp := (List.dropLast_append_getLast hcne).symm
          exact (List.nodup_append.mp (hsp ▸ hcnd)).1
        refine ⟨hdl_nd, ih hrest_nd hint_nd.2.1, fun x hx1 y hy2 hxy => ?_⟩
        subst hxy
        rcases List.mem_flatMap.mp hy2 with ⟨k2, hk2_in, hyk2⟩
        have hk_ne : k ≠ k2 := fun h => hk_not (h ▸ hk2_in)
        rcases (hdl_clink_mem k x).mp hx1 with rfl | hx_int
        · rcases (hdl_clink_mem k2 _).mp hyk2 with hlbl_eq | hy_int
          · have h1 := mem_iota1.mp (lb.hQperm.subset (show lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2) ∈ lb.Qcyc from List.getElem_mem _))
            have h2 := mem_iota1.mp (lb.hQperm.subset (show lb.Qcyc[k2.1]'(by rw [hQlen]; exact k2.2) ∈ lb.Qcyc from List.getElem_mem _))
            have hqeq := lb.lbl_inj _ _ h1.1 h1.2 h2.1 h2.2 hlbl_eq
            have hval := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hQnd)
              (a₁ := ⟨k.1, by rw [hQlen]; exact k.2⟩) (a₂ := ⟨k2.1, by rw [hQlen]; exact k2.2⟩) hqeq)
            exact hk_ne (Fin.ext hval)
          · have h1 := mem_iota1.mp (lb.hQperm.subset (show lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2) ∈ lb.Qcyc from List.getElem_mem _))
            exact lb.hIntOff _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k2, List.mem_finRange k2, hy_int⟩))) _ h1.1 h1.2 rfl
        · rcases (hdl_clink_mem k2 x).mp hyk2 with rfl | hy_int
          · have h2 := mem_iota1.mp (lb.hQperm.subset (show lb.Qcyc[k2.1]'(by rw [hQlen]; exact k2.2) ∈ lb.Qcyc from List.getElem_mem _))
            exact lb.hIntOff _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hx_int⟩))) _ h2.1 h2.2 rfl
          · exact hint_nd.2.2 x hx_int x (List.mem_flatMap.mpr ⟨k2, hk2_in, hy_int⟩) rfl
    exact haux (List.finRange r) (List.nodup_finRange r) hInt_lpc.2.1
  have hC'_len : 3 ≤ C'.length := by
    have hsub : ((iota1 r).map lb.lbl).Sublist C' ∨ r ≤ C'.length := by
      right
      have hcard : (iota1 r).length ≤ C'.length := by
        have hmap_nd : ((iota1 r).map lb.lbl).Nodup := by
          rw [List.nodup_map_iff_inj_on (nodup_iota1 r)]
          intro i hi j hj heq
          exact lb.lbl_inj i j (mem_iota1.mp hi).1 (mem_iota1.mp hi).2
            (mem_iota1.mp hj).1 (mem_iota1.mp hj).2 heq
        have hsub_fin : ((iota1 r).map lb.lbl).toFinset ⊆ C'.toFinset := fun x hx => by
          rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨i, hi, rfl⟩
          exact List.mem_toFinset.mpr ((hC'_mem _).mpr (Or.inl ⟨i, (mem_iota1.mp hi).1, (mem_iota1.mp hi).2, rfl⟩))
        have hc := Finset.card_le_card hsub_fin
        rw [List.toFinset_card_of_nodup hmap_nd, List.toFinset_card_of_nodup hC'_nd, List.length_map] at hc
        exact hc
      rw [length_iota1] at hcard; exact hcard
    rcases hsub with h | h
    · have := h.length_le; rw [List.length_map, length_iota1] at this; omega
    · omega
  -- `cycleSteps C'` equals `(List.finRange r).flatMap (fun k => steps (lb.clink k))`!
  have hC'_steps : cycleSteps C' = (List.finRange r).flatMap fun k => steps (lb.clink k) := by
    have hfirst_hd : C'.take 1 = [lb.lbl (lb.Qcyc[0]'(by rw [hQlen]; omega))] := by
      have hfr : List.finRange r = ⟨0, by omega⟩ :: (List.finRange r).drop 1 := by
        have := List.drop_eq_getElem_cons (l := List.finRange r) (i := 0) (by simp; omega)
        simpa using this
      obtain ⟨hc2, _, hcne, hchd, _⟩ := lb.hclink ⟨0, by omega⟩
      have hdl_ne : (lb.clink ⟨0, by omega⟩).dropLast ≠ [] := by
        intro h0
        have hsp := congrArg List.length (List.dropLast_append_getLast hcne)
        rw [h0] at hsp; simp at hsp; omega
      cases hdl_eq : (lb.clink ⟨0, by omega⟩).dropLast with
      | nil => exact (hdl_ne hdl_eq).elim
      | cons u s =>
        have hu : u = lb.lbl (lb.Qcyc[0]'(by rw [hQlen]; omega)) := by
          have hsp := (List.dropLast_append_getLast hcne).symm
          have hh : ((lb.clink ⟨0, by omega⟩).dropLast ++
              [(lb.clink ⟨0, by omega⟩).getLast hcne]).head (by simp [hdl_eq]) = u := by
            simp [hdl_eq]
          have hh2 : (lb.clink ⟨0, by omega⟩).head hcne = u := by
            simpa [← hsp] using hh
          exact hh2.symm.trans hchd
        subst hu
        dsimp only [C']
        rw [hfr, List.flatMap_cons, hdl_eq]
        simp
    -- Show by downward induction from `j = r` to `0` via `m = r - j`!
    have hsuf_m : ∀ (m j : ℕ), j ≤ r → r - j = m →
        steps ((((List.finRange r).drop j).flatMap fun k => (lb.clink k).dropLast) ++
          [lb.lbl (lb.Qcyc[0]'(by rw [hQlen]; omega))]) =
          ((List.finRange r).drop j).flatMap fun k => steps (lb.clink k) := by
      intro m
      induction m with
      | zero =>
        intro j hj hm
        have hdrop : (List.finRange r).drop j = [] := List.drop_eq_nil_of_le (by simp; omega)
        rw [hdrop]; simp [steps]
      | succ m ihm =>
        intro j hj hm
        have hjlt : j < r := by omega
        let k : Fin r := ⟨j, hjlt⟩
        have hdrop : (List.finRange r).drop j = k :: (List.finRange r).drop (j + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; exact hjlt)]
          simp [k]
        rw [hdrop, List.flatMap_cons, List.flatMap_cons, List.append_assoc]
        have hrest_eq := ihm (j + 1) (by omega) (by omega)
        obtain ⟨hc2, _, hcne, hchd, hclst⟩ := lb.hclink k
        have hsp : lb.clink k = (lb.clink k).dropLast ++ [lb.lbl (lb.Qcyc[(j + 1) % r]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)))] := by
          simpa [hclst, k] using (List.dropLast_append_getLast hcne).symm
        have htail_hd : (((List.finRange r).drop (j + 1)).flatMap (fun k => (lb.clink k).dropLast) ++
            [lb.lbl (lb.Qcyc[0]'(by rw [hQlen]; omega))]).head (by simp) =
            lb.lbl (lb.Qcyc[(j + 1) % r]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega))) := by
          by_cases hlast : j + 1 = r
          · have hdrop1 : (List.finRange r).drop (j + 1) = [] := List.drop_eq_nil_of_le (by simp; omega)
            have hmod : (j + 1) % r = 0 := by rw [hlast, Nat.mod_self]
            simp [hdrop1, hmod]
          · have hj1lt : j + 1 < r := by omega
            have hmod : (j + 1) % r = j + 1 := Nat.mod_eq_of_lt hj1lt
            let k1 : Fin r := ⟨j + 1, hj1lt⟩
            have hdrop1 : (List.finRange r).drop (j + 1) = k1 :: (List.finRange r).drop (j + 2) := by
              rw [List.drop_eq_getElem_cons (by simp; exact hj1lt)]; simp [k1]
            obtain ⟨hc12, _, hc1ne, hc1hd, _⟩ := lb.hclink k1
            have hdl1_ne : (lb.clink k1).dropLast ≠ [] := by
              intro h0; have := congrArg List.length (List.dropLast_append_getLast hc1ne)
              rw [h0] at this; simp at this; omega
            have hhd1 : (lb.clink k1).dropLast.head hdl1_ne =
                lb.lbl (lb.Qcyc[j + 1]'(by rw [hQlen]; exact hj1lt)) := by
              have hsp1 := (List.dropLast_append_getLast hc1ne).symm
              have h1 : ((lb.clink k1).dropLast ++ [(lb.clink k1).getLast hc1ne]).head
                  (List.append_ne_nil_of_left_ne_nil hdl1_ne _) = (lb.clink k1).dropLast.head hdl1_ne :=
                List.head_append_of_ne_nil hdl1_ne
              rw [← h1]; simpa [← hsp1, k1] using hc1hd
            simp only [hdrop1, List.flatMap_cons, List.append_assoc, List.head_append_of_ne_nil hdl1_ne,
              hhd1, hmod]
        have hstep_comb : (lb.clink k).dropLast ++
            (((List.finRange r).drop (j + 1)).flatMap (fun k => (lb.clink k).dropLast) ++
              [lb.lbl (lb.Qcyc[0]'(by rw [hQlen]; omega))]) =
            lb.clink k ++
              ((((List.finRange r).drop (j + 1)).flatMap (fun k => (lb.clink k).dropLast) ++
                [lb.lbl (lb.Qcyc[0]'(by rw [hQlen]; omega))])).tail := by
          set rhs := ((List.finRange r).drop (j + 1)).flatMap (fun k => (lb.clink k).dropLast) ++
              [lb.lbl (lb.Qcyc[0]'(by rw [hQlen]; omega))]
          have hrhs_ne : rhs ≠ [] := by simp [rhs]
          cases hr : rhs with
          | nil => exact (hrhs_ne hr).elim
          | cons u ut =>
            have hu : u = lb.lbl (lb.Qcyc[(j + 1) % r]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega))) := by
              simpa [rhs, hr] using htail_hd
            subst hu
            conv_rhs => rw [hsp]
            rw [List.tail_cons, List.append_assoc, List.singleton_append]
        rw [hstep_comb,
          p9_steps_append_of_end hcne (by simp) (by simpa [k] using hclst) htail_hd, hrest_eq]
    unfold cycleSteps
    rw [hfirst_hd]
    simpa [C'] using hsuf_m r 0 (by omega) (by omega)
  have hbag_eq : bag P' [C'] = B := by
    refine Eq.trans ?_ lb.hBag
    simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hP'_steps, hC'_steps, ← Multiset.coe_add]
    ac_rfl
  have hpatch' : Patch P' [C'] := by
    refine ⟨?_, hP'_nd, ⟨fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact ⟨hC'_len, hC'_nd⟩, ?_⟩, ?_⟩
    · rw [hP'_split]; simp
    · have hnd := hbag_eq.symm ▸ hBnd
      exact (Multiset.nodup_add.mp hnd).2.1
    · rw [hbag_eq]; exact hBnd
  refine ⟨P', C', Pcore.tail ++ lb.Rtail.tail, hpatch', hbag_eq, hP'_split, ?_, hP'_mem, hC'_mem, by rw [hC'_steps]⟩
  intro x hxdl hxC
  rcases (hC'_mem x).mp hxC with ⟨i, hi1, hir, rfl⟩ | hxci
  · exact lb.hIntOff (lb.lbl i) (by simp [hxdl]) i hi1 hir rfl
  · exact hInt_lpc.2.2 x (by simp [hxdl]) x hxci rfl

/-- Parallel-link swap on a `LinkBundle`: whenever a cycle link connects consecutive labels `m, m+1`
    and has length `2`, swap it with `plink m` (which MUST have length `>= 3` by `B.Nodup`!). -/
private lemma swap_consecutive_links {r : ℕ} {B : Multiset (Sym2 V)}
    (hBnd : B.Nodup) (lb : LinkBundle V r B) (hhasLong : ∃ k : Fin r, 3 ≤ (lb.clink k).length) :
    ∃ lb' : LinkBundle V r B,
      lb'.lbl = lb.lbl ∧ lb'.Qcyc = lb.Qcyc ∧
      (∀ i, 1 ≤ i → i < r → (lb.plink i).length = 2 → lb'.plink i = lb.plink i) ∧
      (∀ k : Fin r, (∀ i, 1 ≤ i → i < r → (lb.plink i).length = 2) → lb'.clink k = lb.clink k) ∧
      (∀ (i : ℕ), 1 ≤ i → i < r → (lb.plink i).length = 2 → ∀ k : Fin r,
        edgeCode (lb.Qcyc[k.1]'(by rw [lb.hQperm.length_eq, length_iota1]; exact k.2))
          (lb.Qcyc[(k.1 + 1) % r]'(by rw [lb.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by have := lb.hr3; omega))) =
          edgeCode i (i + 1) → lb'.clink k = lb.clink k) ∧
      (∃ k : Fin r, 3 ≤ (lb'.clink k).length) ∧
      (∀ k : Fin r,
        let a := lb'.Qcyc[k.1]'(by rw [lb'.hQperm.length_eq, length_iota1]; exact k.2)
        let b := lb'.Qcyc[(k.1 + 1) % r]'(by rw [lb'.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by have := lb'.hr3; omega))
        (if a ≤ b then b - a else a - b) = 1 → 3 ≤ (lb'.clink k).length) := by
  have hr3 := lb.hr3
  have hr8 := lb.hr8
  have hQlen : lb.Qcyc.length = r := by rw [lb.hQperm.length_eq, length_iota1]
  have hQnd : lb.Qcyc.Nodup := lb.hQperm.nodup_iff.mpr (nodup_iota1 r)
  let qa : Fin r → ℕ := fun k => lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2)
  let qb : Fin r → ℕ := fun k => lb.Qcyc[(k.1 + 1) % r]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega))
  -- For `r >= 3`, no two distinct cycle edges `k1 != k2` share the same unordered pair `{qa k, qb k}`.
  have hcyc_code_inj : ∀ k1 k2 : Fin r, edgeCode (qa k1) (qb k1) = edgeCode (qa k2) (qb k2) → k1 = k2 := by
    intro k1 k2 heq
    have ha1 := mem_iota1.mp (lb.hQperm.subset (show qa k1 ∈ lb.Qcyc from List.getElem_mem _))
    have hb1 := mem_iota1.mp (lb.hQperm.subset (show qb k1 ∈ lb.Qcyc from List.getElem_mem _))
    have ha2 := mem_iota1.mp (lb.hQperm.subset (show qa k2 ∈ lb.Qcyc from List.getElem_mem _))
    have hb2 := mem_iota1.mp (lb.hQperm.subset (show qb k2 ∈ lb.Qcyc from List.getElem_mem _))
    rcases p9_edgeCode_inj ha1.1 (by omega) hb1.1 (by omega) ha2.1 (by omega) hb2.1 (by omega) heq with
      ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hfin : (⟨k1.1, by rw [hQlen]; exact k1.2⟩ : Fin lb.Qcyc.length) =
          ⟨k2.1, by rw [hQlen]; exact k2.2⟩ := List.nodup_iff_injective_getElem.mp hQnd h1
      exact Fin.ext (@congrArg (Fin lb.Qcyc.length) ℕ _ _ Fin.val hfin)
    · have hfin1 : (⟨k1.1, by rw [hQlen]; exact k1.2⟩ : Fin lb.Qcyc.length) =
          ⟨(k2.1 + 1) % r, by rw [hQlen]; exact Nat.mod_lt _ (by omega)⟩ :=
        List.nodup_iff_injective_getElem.mp hQnd h1
      have hfin2 : (⟨(k1.1 + 1) % r, by rw [hQlen]; exact Nat.mod_lt _ (by omega)⟩ : Fin lb.Qcyc.length) =
          ⟨k2.1, by rw [hQlen]; exact k2.2⟩ :=
        List.nodup_iff_injective_getElem.mp hQnd h2
      have hv1 : k1.1 = (k2.1 + 1) % r := congrArg Fin.val hfin1
      have hv2 : (k1.1 + 1) % r = k2.1 := congrArg Fin.val hfin2
      have hk1 := k1.2; have hk2 := k2.2
      by_cases h1r : k1.1 + 1 < r <;> by_cases h2r : k2.1 + 1 < r
      · rw [Nat.mod_eq_of_lt h2r] at hv1; rw [Nat.mod_eq_of_lt h1r] at hv2; omega
      · have h2e : k2.1 + 1 = r := by omega
        rw [h2e, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt h1r] at hv2; omega
      · have h1e : k1.1 + 1 = r := by omega
        rw [Nat.mod_eq_of_lt h2r] at hv1; rw [h1e, Nat.mod_self] at hv2; omega
      · have h1e : k1.1 + 1 = r := by omega
        have h2e : k2.1 + 1 = r := by omega
        rw [h2e, Nat.mod_self] at hv1; rw [h1e, Nat.mod_self] at hv2; omega
  -- If `edgeCode (qa k) (qb k) = edgeCode m (m + 1)` with `1 <= m < r`, then `plink m` and `clink k` cannot BOTH have length 2!
  have hnot_both_2 : ∀ (k : Fin r) (m : ℕ), 1 ≤ m → m < r →
      edgeCode (qa k) (qb k) = edgeCode m (m + 1) →
      (lb.clink k).length = 2 → 3 ≤ (lb.plink m).length := by
    intro k m hm1 hmr hcode hcl2
    by_contra hlt
    obtain ⟨hp2, _, hpne, hphd, hplst⟩ := lb.hplink m hm1 hmr
    obtain ⟨hc2, _, hcne, hchd, hclst⟩ := lb.hclink k
    have hp_len2 : (lb.plink m).length = 2 := by omega
    have hpeq := link_eq_endpoints_of_len2 hpne hphd hplst hp_len2
    have hceq := link_eq_endpoints_of_len2 hcne hchd hclst hcl2
    have ha := mem_iota1.mp (lb.hQperm.subset (show qa k ∈ lb.Qcyc from List.getElem_mem _))
    have hb := mem_iota1.mp (lb.hQperm.subset (show qb k ∈ lb.Qcyc from List.getElem_mem _))
    have he_same : s(lb.lbl (qa k), lb.lbl (qb k)) = s(lb.lbl m, lb.lbl (m + 1)) := by
      rcases p9_edgeCode_inj ha.1 (by omega) hb.1 (by omega) hm1 (by omega) (by omega) (by omega) hcode with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
    have hnd := lb.hBag ▸ hBnd
    have hdisj := (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnd).1).2.2
    have hmem_p : s(lb.lbl m, lb.lbl (m + 1)) ∈
        (↑(steps lb.Ltail) : Multiset (Sym2 V)) + ↑((iota1 (r - 1)).flatMap fun i => steps (lb.plink i)) := by
      apply Multiset.mem_add.mpr; right
      rw [Multiset.mem_coe, List.mem_flatMap]
      exact ⟨m, mem_iota1.mpr ⟨hm1, by omega⟩, by simp [hpeq, steps]⟩
    have hmem_c : s(lb.lbl m, lb.lbl (m + 1)) ∈
        (↑((List.finRange r).flatMap fun j => steps (lb.clink j)) : Multiset (Sym2 V)) := by
      rw [Multiset.mem_coe, List.mem_flatMap]
      exact ⟨k, List.mem_finRange k, by rw [hceq, steps]; exact List.mem_singleton.mpr he_same.symm⟩
    exact Multiset.disjoint_left.mp hdisj hmem_p hmem_c
  -- Define the simultaneous swap predicate: `shouldSwap k m` iff `{qa k, qb k} = {m, m+1}` and `(clink k).length = 2`.
  let swapP : ℕ → List V := fun m =>
    if h : ∃ k : Fin r, edgeCode (qa k) (qb k) = edgeCode m (m + 1) ∧ (lb.clink k).length = 2 then
      if qa h.choose = m then lb.clink h.choose else (lb.clink h.choose).reverse
    else lb.plink m
  let swapC : Fin r → List V := fun k =>
    if h : (if qa k ≤ qb k then qb k - qa k else qa k - qb k) = 1 ∧ (lb.clink k).length = 2 then
      let m := if qa k ≤ qb k then qa k else qb k
      if qa k = m then lb.plink m else (lb.plink m).reverse
    else lb.clink k
  -- Helper: check the swap matches pairwise between `m` and `k`.
  have hswap_bijection : ∀ (m : ℕ), 1 ≤ m → m < r →
      (∀ k : Fin r, edgeCode (qa k) (qb k) = edgeCode m (m + 1) →
        (if qa k ≤ qb k then qb k - qa k else qa k - qb k) = 1 ∧
        (if qa k ≤ qb k then qa k else qb k) = m ∧
        ((qa k = m ∧ qb k = m + 1) ∨ (qa k = m + 1 ∧ qb k = m))) := by
    intro m hm1 hmr k hcode
    have ha := mem_iota1.mp (lb.hQperm.subset (show qa k ∈ lb.Qcyc from List.getElem_mem _))
    have hb := mem_iota1.mp (lb.hQperm.subset (show qb k ∈ lb.Qcyc from List.getElem_mem _))
    rcases p9_edgeCode_inj ha.1 (by omega) hb.1 (by omega) hm1 (by omega) (by omega) (by omega) hcode with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [h1, h2]; simp, by rw [h1, h2]; simp, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨by rw [h1, h2]; simp, by rw [h1, h2]; simp, Or.inr ⟨h1, h2⟩⟩
  have hconsec_code : ∀ (k : Fin r), (if qa k ≤ qb k then qb k - qa k else qa k - qb k) = 1 →
      let m := if qa k ≤ qb k then qa k else qb k
      1 ≤ m ∧ m < r ∧ edgeCode (qa k) (qb k) = edgeCode m (m + 1) := by
    intro k hd1
    have ha := mem_iota1.mp (lb.hQperm.subset (show qa k ∈ lb.Qcyc from List.getElem_mem _))
    have hb := mem_iota1.mp (lb.hQperm.subset (show qb k ∈ lb.Qcyc from List.getElem_mem _))
    by_cases hle : qa k ≤ qb k
    · rw [if_pos hle] at hd1
      refine ⟨by simp [hle]; omega, by simp [hle]; omega, ?_⟩
      simp only [hle, ↓reduceIte]; congr 1; omega
    · rw [if_neg hle] at hd1
      refine ⟨by simp [hle]; omega, by simp [hle]; omega, ?_⟩
      simp only [hle, ↓reduceIte]; rw [p9_edgeCode_symm]; congr 1; omega
  -- Key multiset & interior-permutation identity: swapping disjoint pairs preserves combined `steps` and `linkInt`!
  have hperm_int : (((iota1 (r - 1)).flatMap fun i => linkInt (swapP i)) ++
      ((List.finRange r).flatMap fun k => linkInt (swapC k))).Perm
      (((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
      ((List.finRange r).flatMap fun k => linkInt (lb.clink k))) := by
    -- Partition `iota1 (r - 1)` and `List.finRange r` into swapped vs unswapped indices!
    let isSwappedM : ℕ → Bool := fun m =>
      decide (∃ k : Fin r, edgeCode (qa k) (qb k) = edgeCode m (m + 1) ∧ (lb.clink k).length = 2)
    let isSwappedK : Fin r → Bool := fun k =>
      decide ((if qa k ≤ qb k then qb k - qa k else qa k - qb k) = 1 ∧ (lb.clink k).length = 2)
    have hsplitM := p9_perm_filter_not (iota1 (r - 1)) isSwappedM
    have hsplitK := p9_perm_filter_not (List.finRange r) isSwappedK
    -- On swapped `m`, `linkInt (swapP m)` is `[]` (since `clink k` has length 2!) and `linkInt (swapC k)` is `Perm (linkInt (plink m))`!
    -- Even better: for EVERY swapped `(m, k)` pair, `linkInt (swapP m) ~ linkInt (clink k)` and `linkInt (swapC k) ~ linkInt (plink m)`!
    let mkK : Fin r → ℕ := fun k => if qa k ≤ qb k then qa k else qb k
    have hmap_swapped : (((List.finRange r).filter isSwappedK).map mkK).Perm
        ((iota1 (r - 1)).filter isSwappedM) := by
      have hnd1 : (((List.finRange r).filter isSwappedK).map mkK).Nodup := by
        rw [List.nodup_map_iff_inj_on (List.Nodup.filter _ (List.nodup_finRange r))]
        intro k1 hk1 k2 hk2 hmk
        have h1 := of_decide_eq_true (List.mem_filter.mp hk1).2
        have h2 := of_decide_eq_true (List.mem_filter.mp hk2).2
        have hc1 := hconsec_code k1 h1.1
        have hc2 := hconsec_code k2 h2.1
        dsimp only [mkK] at hmk
        exact hcyc_code_inj k1 k2 (hc1.2.2.trans (by rw [hmk]; exact hc2.2.2.symm))
      have hnd2 : ((iota1 (r - 1)).filter isSwappedM).Nodup := List.Nodup.filter _ (nodup_iota1 (r - 1))
      rw [List.perm_iff_count]
      intro m
      by_cases hm : m ∈ (iota1 (r - 1)).filter isSwappedM
      · have hmf := List.mem_filter.mp hm
        have hmrng := mem_iota1.mp hmf.1
        obtain ⟨k, hcode, hcl2⟩ := of_decide_eq_true hmf.2
        have hsb := hswap_bijection m hmrng.1 (by omega) k hcode
        have hkin : k ∈ (List.finRange r).filter isSwappedK :=
          List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true ⟨hsb.1, hcl2⟩⟩
        have hmin1 : m ∈ ((List.finRange r).filter isSwappedK).map mkK :=
          List.mem_map.mpr ⟨k, hkin, hsb.2.1⟩
        have h1 := le_antisymm (List.nodup_iff_count_le_one.mp hnd1 m) (List.count_pos_iff.mpr hmin1)
        have h2 := le_antisymm (List.nodup_iff_count_le_one.mp hnd2 m) (List.count_pos_iff.mpr hm)
        rw [h1, h2]
      · have hm1 : m ∉ ((List.finRange r).filter isSwappedK).map mkK := by
          intro hin
          rcases List.mem_map.mp hin with ⟨k, hkin, rfl⟩
          have hkf := of_decide_eq_true (List.mem_filter.mp hkin).2
          have hc := hconsec_code k hkf.1
          have hcm : (if qa k ≤ qb k then qa k else qb k) < r := hc.2.1
          exact hm (List.mem_filter.mpr ⟨mem_iota1.mpr ⟨hc.1, by dsimp only [mkK]; omega⟩,
            decide_eq_true ⟨k, hc.2.2, hkf.2⟩⟩)
        rw [List.count_eq_zero.mpr hm1, List.count_eq_zero.mpr hm]
    -- Now combine swapped + unswapped pieces cleanly!
    have hP_unsw : ((iota1 (r - 1)).filter (!isSwappedM ·)).flatMap (fun i => linkInt (swapP i)) =
        ((iota1 (r - 1)).filter (!isSwappedM ·)).flatMap (fun i => linkInt (lb.plink i)) := by
      refine List.flatMap_congr fun i hi => ?_
      have hns : ¬ (∃ k : Fin r, edgeCode (qa k) (qb k) = edgeCode i (i + 1) ∧ (lb.clink k).length = 2) := by
        have := (List.mem_filter.mp hi).2; simpa [isSwappedM] using this
      simp [swapP, hns]
    have hC_unsw : ((List.finRange r).filter (!isSwappedK ·)).flatMap (fun k => linkInt (swapC k)) =
        ((List.finRange r).filter (!isSwappedK ·)).flatMap (fun k => linkInt (lb.clink k)) := by
      refine List.flatMap_congr fun k hk => ?_
      have hns : ¬ ((if qa k ≤ qb k then qb k - qa k else qa k - qb k) = 1 ∧ (lb.clink k).length = 2) := by
        intro hbad; have := (List.mem_filter.mp hk).2; simp [isSwappedK, hbad.1, hbad.2] at this
      simp [swapC, hns]
    have hP_sw : (((iota1 (r - 1)).filter isSwappedM).flatMap fun i => linkInt (swapP i)).Perm
        (((List.finRange r).filter isSwappedK).flatMap fun k => linkInt (lb.clink k)) := by
      have h1 := p9_list_perm_flatMap hmap_swapped.symm (fun i => linkInt (swapP i))
      rw [List.flatMap_map] at h1
      refine h1.trans (List.Perm.trans ?_ (List.Perm.refl _))
      have hper : ∀ k ∈ (List.finRange r).filter isSwappedK,
          (linkInt (swapP (mkK k))).Perm (linkInt (lb.clink k)) := fun k hk => by
        have hkf := of_decide_eq_true (List.mem_filter.mp hk).2
        have hc := hconsec_code k hkf.1
        have hex : ∃ k' : Fin r, edgeCode (qa k') (qb k') = edgeCode (mkK k) (mkK k + 1) ∧ (lb.clink k').length = 2 :=
          ⟨k, hc.2.2, hkf.2⟩
        have hch : hex.choose = k := hcyc_code_inj hex.choose k (hex.choose_spec.1.trans hc.2.2.symm)
        simp only [swapP, dif_pos hex, hch]
        split_ifs
        · exact List.Perm.refl _
        · rw [linkInt_reverse]; exact List.reverse_perm _
      exact p9_list_perm_flatMap_congr _ _ _ hper
    have hC_sw : (((List.finRange r).filter isSwappedK).flatMap fun k => linkInt (swapC k)).Perm
        (((iota1 (r - 1)).filter isSwappedM).flatMap fun i => linkInt (lb.plink i)) := by
      have h1 := p9_list_perm_flatMap hmap_swapped (fun i => linkInt (lb.plink i))
      rw [List.flatMap_map] at h1
      refine (List.Perm.trans ?_ h1)
      refine p9_list_perm_flatMap_congr _ _ _ fun k hk => ?_
      have hkf := of_decide_eq_true (List.mem_filter.mp hk).2
      simp only [swapC, dif_pos hkf]
      dsimp only [mkK]
      split_ifs
      · exact List.Perm.refl _
      · rw [linkInt_reverse]; exact List.reverse_perm _
      · exact List.Perm.refl _
      · rw [linkInt_reverse]; exact List.reverse_perm _
    have hL1 := p9_list_perm_flatMap hsplitM.symm (fun i => linkInt (swapP i))
    have hL2 := p9_list_perm_flatMap hsplitK.symm (fun k => linkInt (swapC k))
    have hR1 := p9_list_perm_flatMap hsplitM.symm (fun i => linkInt (lb.plink i))
    have hR2 := p9_list_perm_flatMap hsplitK.symm (fun k => linkInt (lb.clink k))
    rw [List.flatMap_append] at hL1 hL2 hR1 hR2
    rw [hP_unsw] at hL1
    rw [hC_unsw] at hL2
    -- Combine `(P_sw ++ P_unsw) ++ (C_sw ++ C_unsw) ~ (C_sw ++ P_unsw) ++ (P_sw ++ C_unsw) ~ (P_orig) ++ (C_orig)`!
    refine (hL1.append hL2).trans ?_
    refine ((hP_sw.append (List.Perm.refl _)).append (hC_sw.append (List.Perm.refl _))).trans ?_
    refine List.Perm.trans ?_ (hR1.append hR2).symm
    -- Rearrange `(A ++ B) ++ (C ++ D) ~ (C ++ B) ++ (A ++ D)`
    set A := ((List.finRange r).filter isSwappedK).flatMap fun k => linkInt (lb.clink k)
    set B1 := ((iota1 (r - 1)).filter (!isSwappedM ·)).flatMap fun i => linkInt (lb.plink i)
    set C1 := ((iota1 (r - 1)).filter isSwappedM).flatMap fun i => linkInt (lb.plink i)
    set D1 := ((List.finRange r).filter (!isSwappedK ·)).flatMap fun k => linkInt (lb.clink k)
    have hstep1 : ((A ++ B1) ++ (C1 ++ D1)).Perm ((A ++ C1) ++ (B1 ++ D1)) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left A (by
        rw [← List.append_assoc B1 C1 D1, ← List.append_assoc C1 B1 D1]
        exact List.perm_append_comm.append_right D1)
    have hstep2 : ((A ++ C1) ++ (B1 ++ D1)).Perm ((C1 ++ A) ++ (B1 ++ D1)) :=
      List.perm_append_comm.append_right (B1 ++ D1)
    have hstep3 : ((C1 ++ A) ++ (B1 ++ D1)).Perm ((C1 ++ B1) ++ (A ++ D1)) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left C1 (by
        rw [← List.append_assoc A B1 D1, ← List.append_assoc B1 A D1]
        exact List.perm_append_comm.append_right D1)
    exact hstep1.trans (hstep2.trans hstep3)
  -- Exact same multiset identity for `steps`!
  have hbag_swap : (↑((iota1 (r - 1)).flatMap fun i => steps (swapP i)) : Multiset (Sym2 V)) +
      ↑((List.finRange r).flatMap fun k => steps (swapC k)) =
      ↑((iota1 (r - 1)).flatMap fun i => steps (lb.plink i)) +
      ↑((List.finRange r).flatMap fun k => steps (lb.clink k)) := by
    let isSwappedM : ℕ → Bool := fun m =>
      decide (∃ k : Fin r, edgeCode (qa k) (qb k) = edgeCode m (m + 1) ∧ (lb.clink k).length = 2)
    let isSwappedK : Fin r → Bool := fun k =>
      decide ((if qa k ≤ qb k then qb k - qa k else qa k - qb k) = 1 ∧ (lb.clink k).length = 2)
    let mkK : Fin r → ℕ := fun k => if qa k ≤ qb k then qa k else qb k
    have hsplitM := p9_perm_filter_not (iota1 (r - 1)) isSwappedM
    have hsplitK := p9_perm_filter_not (List.finRange r) isSwappedK
    have hmap_swapped : (((List.finRange r).filter isSwappedK).map mkK).Perm
        ((iota1 (r - 1)).filter isSwappedM) := by
      have hnd1 : (((List.finRange r).filter isSwappedK).map mkK).Nodup := by
        rw [List.nodup_map_iff_inj_on (List.Nodup.filter _ (List.nodup_finRange r))]
        intro k1 hk1 k2 hk2 hmk
        have h1 := of_decide_eq_true (List.mem_filter.mp hk1).2
        have h2 := of_decide_eq_true (List.mem_filter.mp hk2).2
        dsimp only [mkK] at hmk
        exact hcyc_code_inj k1 k2 ((hconsec_code k1 h1.1).2.2.trans (by rw [hmk]; exact (hconsec_code k2 h2.1).2.2.symm))
      have hnd2 : ((iota1 (r - 1)).filter isSwappedM).Nodup := List.Nodup.filter _ (nodup_iota1 (r - 1))
      rw [List.perm_iff_count]; intro m
      by_cases hm : m ∈ (iota1 (r - 1)).filter isSwappedM
      · have hmf := List.mem_filter.mp hm
        have hmrng := mem_iota1.mp hmf.1
        obtain ⟨k, hcode, hcl2⟩ := of_decide_eq_true hmf.2
        have hsb := hswap_bijection m hmrng.1 (by omega) k hcode
        have hkin : k ∈ (List.finRange r).filter isSwappedK :=
          List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true ⟨hsb.1, hcl2⟩⟩
        have hmin1 : m ∈ ((List.finRange r).filter isSwappedK).map mkK := List.mem_map.mpr ⟨k, hkin, hsb.2.1⟩
        rw [le_antisymm (List.nodup_iff_count_le_one.mp hnd1 m) (List.count_pos_iff.mpr hmin1),
            le_antisymm (List.nodup_iff_count_le_one.mp hnd2 m) (List.count_pos_iff.mpr hm)]
      · have hm1 : m ∉ ((List.finRange r).filter isSwappedK).map mkK := fun hin => by
          rcases List.mem_map.mp hin with ⟨k, hkin, rfl⟩
          have hkf := of_decide_eq_true (List.mem_filter.mp hkin).2
          have hc := hconsec_code k hkf.1
          have hcm : (if qa k ≤ qb k then qa k else qb k) < r := hc.2.1
          exact hm (List.mem_filter.mpr ⟨mem_iota1.mpr ⟨hc.1, by dsimp only [mkK]; omega⟩, decide_eq_true ⟨k, hc.2.2, hkf.2⟩⟩)
        rw [List.count_eq_zero.mpr hm1, List.count_eq_zero.mpr hm]
    have hL1 : (↑((iota1 (r - 1)).flatMap fun i => steps (swapP i)) : Multiset (Sym2 V)) =
        ↑(((iota1 (r - 1)).filter isSwappedM).flatMap fun i => steps (swapP i)) +
        ↑(((iota1 (r - 1)).filter (!isSwappedM ·)).flatMap fun i => steps (lb.plink i)) := by
      rw [← Multiset.coe_eq_coe.mpr (p9_list_perm_flatMap hsplitM _), List.flatMap_append, ← Multiset.coe_add]
      congr 1
      refine p9_multiset_flatMap_congr _ _ _ fun i hi => ?_
      have hns : ¬ (∃ k : Fin r, edgeCode (qa k) (qb k) = edgeCode i (i + 1) ∧ (lb.clink k).length = 2) := by
        have := (List.mem_filter.mp hi).2; simpa [isSwappedM] using this
      simp [swapP, hns]
    have hL2 : (↑((List.finRange r).flatMap fun k => steps (swapC k)) : Multiset (Sym2 V)) =
        ↑(((List.finRange r).filter isSwappedK).flatMap fun k => steps (swapC k)) +
        ↑(((List.finRange r).filter (!isSwappedK ·)).flatMap fun k => steps (lb.clink k)) := by
      rw [← Multiset.coe_eq_coe.mpr (p9_list_perm_flatMap hsplitK _), List.flatMap_append, ← Multiset.coe_add]
      congr 1
      refine p9_multiset_flatMap_congr _ _ _ fun k hk => ?_
      have hns : ¬ ((if qa k ≤ qb k then qb k - qa k else qa k - qb k) = 1 ∧ (lb.clink k).length = 2) := by
        intro hbad; have := (List.mem_filter.mp hk).2; simp [isSwappedK, hbad.1, hbad.2] at this
      simp [swapC, hns]
    have hPsw_eq : (↑(((iota1 (r - 1)).filter isSwappedM).flatMap fun i => steps (swapP i)) : Multiset (Sym2 V)) =
        ↑(((List.finRange r).filter isSwappedK).flatMap fun k => steps (lb.clink k)) := by
      rw [← Multiset.coe_eq_coe.mpr (p9_list_perm_flatMap hmap_swapped _), List.flatMap_map]
      refine p9_multiset_flatMap_congr _ _ _ fun k hk => ?_
      have hkf := of_decide_eq_true (List.mem_filter.mp hk).2
      have hc := hconsec_code k hkf.1
      have hex : ∃ k' : Fin r, edgeCode (qa k') (qb k') = edgeCode (mkK k) (mkK k + 1) ∧ (lb.clink k').length = 2 :=
        ⟨k, hc.2.2, hkf.2⟩
      have hch : hex.choose = k := hcyc_code_inj hex.choose k (hex.choose_spec.1.trans hc.2.2.symm)
      simp only [swapP, dif_pos hex, hch]
      split_ifs
      · rfl
      · exact steps_reverse_multiset _
    have hCsw_eq : (↑(((List.finRange r).filter isSwappedK).flatMap fun k => steps (swapC k)) : Multiset (Sym2 V)) =
        ↑(((iota1 (r - 1)).filter isSwappedM).flatMap fun i => steps (lb.plink i)) := by
      rw [← Multiset.coe_eq_coe.mpr (p9_list_perm_flatMap hmap_swapped _), List.flatMap_map]
      refine p9_multiset_flatMap_congr _ _ _ fun k hk => ?_
      have hkf := of_decide_eq_true (List.mem_filter.mp hk).2
      simp only [swapC, dif_pos hkf]
      dsimp only [mkK]
      split_ifs
      · rfl
      · exact steps_reverse_multiset _
      · rfl
      · exact steps_reverse_multiset _
    have hR1 : (↑((iota1 (r - 1)).flatMap fun i => steps (lb.plink i)) : Multiset (Sym2 V)) =
        ↑(((iota1 (r - 1)).filter isSwappedM).flatMap fun i => steps (lb.plink i)) +
        ↑(((iota1 (r - 1)).filter (!isSwappedM ·)).flatMap fun i => steps (lb.plink i)) := by
      rw [← Multiset.coe_eq_coe.mpr (p9_list_perm_flatMap hsplitM _), List.flatMap_append, ← Multiset.coe_add]
    have hR2 : (↑((List.finRange r).flatMap fun k => steps (lb.clink k)) : Multiset (Sym2 V)) =
        ↑(((List.finRange r).filter isSwappedK).flatMap fun k => steps (lb.clink k)) +
        ↑(((List.finRange r).filter (!isSwappedK ·)).flatMap fun k => steps (lb.clink k)) := by
      rw [← Multiset.coe_eq_coe.mpr (p9_list_perm_flatMap hsplitK _), List.flatMap_append, ← Multiset.coe_add]
    rw [hL1, hL2, hPsw_eq, hCsw_eq, hR1, hR2]
    ac_rfl
  let lb' : LinkBundle V r B := {
    hr3 := lb.hr3
    hr8 := lb.hr8
    lbl := lb.lbl
    lbl_inj := lb.lbl_inj
    Ltail := lb.Ltail
    Rtail := lb.Rtail
    hLne := lb.hLne
    hRne := lb.hRne
    hLlast := lb.hLlast
    hRhd := lb.hRhd
    hLnd := lb.hLnd
    hRnd := lb.hRnd
    plink := swapP
    hplink := fun i hi1 hir => by
      dsimp only [swapP]
      by_cases h : ∃ k : Fin r, edgeCode (qa k) (qb k) = edgeCode i (i + 1) ∧ (lb.clink k).length = 2
      · rw [dif_pos h]
        obtain ⟨hc2, hcnd, hcne, hchd, hclst⟩ := lb.hclink h.choose
        have hsb := hswap_bijection i hi1 hir h.choose h.choose_spec.1
        by_cases hq : qa h.choose = i
        · rw [if_pos hq]
          have hqb : qb h.choose = i + 1 := by rcases hsb.2.2 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
          exact ⟨hc2, hcnd, hcne, by simpa [qa, hq] using hchd, by simpa [qb, hqb] using hclst⟩
        · rw [if_neg hq]
          have hqa : qa h.choose = i + 1 := by rcases hsb.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
          have hqb : qb h.choose = i := by rcases hsb.2.2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
          exact ⟨by simpa using hc2, List.nodup_reverse.mpr hcnd, by simpa using hcne,
            by rw [List.head_reverse]; simpa [qb, hqb] using hclst,
            by rw [List.getLast_reverse]; simpa [qa, hqa] using hchd⟩
      · rw [dif_neg h]; exact lb.hplink i hi1 hir
    Qcyc := lb.Qcyc
    hQperm := lb.hQperm
    clink := swapC
    hclink := fun k => by
      dsimp only [swapC]
      by_cases h : (if qa k ≤ qb k then qb k - qa k else qa k - qb k) = 1 ∧ (lb.clink k).length = 2
      · rw [dif_pos h]
        have hc := hconsec_code k h.1
        set m := if qa k ≤ qb k then qa k else qb k
        obtain ⟨hp2, hpnd, hpne, hphd, hplst⟩ := lb.hplink m hc.1 hc.2.1
        by_cases hq : qa k = m
        · rw [if_pos hq]
          have hqb : qb k = m + 1 := by dsimp only [m] at hq ⊢; split_ifs at h hq ⊢ <;> omega
          exact ⟨hp2, hpnd, hpne, by simpa [qa, hq] using hphd, by simpa [qb, hqb] using hplst⟩
        · rw [if_neg hq]
          have hqb : qb k = m := by dsimp only [m] at hq ⊢; split_ifs at h hq ⊢ <;> omega
          have hqa : qa k = m + 1 := by dsimp only [m] at hq ⊢; split_ifs at h hq ⊢ <;> omega
          exact ⟨by simpa using hp2, List.nodup_reverse.mpr hpnd, by simpa using hpne,
            by rw [List.head_reverse]; simpa [qa, hqa] using hplst,
            by rw [List.getLast_reverse]; simpa [qb, hqb] using hphd⟩
      · rw [dif_neg h]; exact lb.hclink k
    hIntNd := by
      have hfull : (lb.Ltail.dropLast ++ (((iota1 (r - 1)).flatMap fun i => linkInt (swapP i)) ++
          ((List.finRange r).flatMap fun k => linkInt (swapC k))) ++ lb.Rtail.tail).Perm
          (lb.Ltail.dropLast ++ (((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
          ((List.finRange r).flatMap fun k => linkInt (lb.clink k))) ++ lb.Rtail.tail) :=
        ((List.Perm.append_left _ hperm_int).append_right _)
      have hnd0 : (lb.Ltail.dropLast ++ (((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
          ((List.finRange r).flatMap fun k => linkInt (lb.clink k))) ++ lb.Rtail.tail).Nodup := by
        simpa [List.append_assoc] using lb.hIntNd
      simpa [List.append_assoc] using hfull.nodup_iff.mpr hnd0
    hIntOff := fun x hx i hi1 hir => by
      have hmem : x ∈ lb.Ltail.dropLast ++ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
          ((List.finRange r).flatMap fun k => linkInt (lb.clink k)) ++ lb.Rtail.tail := by
        simp only [List.mem_append] at hx ⊢
        rcases hx with ((h1 | h2) | h3) | h4
        · exact Or.inl (Or.inl (Or.inl h1))
        · rcases List.mem_append.mp (hperm_int.subset (List.mem_append_left _ h2)) with h' | h'
          · exact Or.inl (Or.inl (Or.inr h'))
          · exact Or.inl (Or.inr h')
        · rcases List.mem_append.mp (hperm_int.subset (List.mem_append_right _ h3)) with h' | h'
          · exact Or.inl (Or.inl (Or.inr h'))
          · exact Or.inl (Or.inr h')
        · exact Or.inr h4
      exact lb.hIntOff x hmem i hi1 hir
    hBag := by
      have h1 : (↑(steps lb.Ltail) : Multiset (Sym2 V)) +
          (↑((iota1 (r - 1)).flatMap fun i => steps (swapP i)) +
           ↑((List.finRange r).flatMap fun k => steps (swapC k))) + ↑(steps lb.Rtail) = B := by
        refine Eq.trans ?_ lb.hBag
        rw [hbag_swap]; ac_rfl
      simpa [add_assoc] using h1
  }
  refine ⟨lb', rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hir hp2
    dsimp only [lb', swapP]
    by_cases h : ∃ k : Fin r, edgeCode (qa k) (qb k) = edgeCode i (i + 1) ∧ (lb.clink k).length = 2
    · exfalso
      have := hnot_both_2 h.choose i hi1 hir h.choose_spec.1 h.choose_spec.2; omega
    · rw [dif_neg h]
  · intro k hall2
    dsimp only [lb', swapC]
    by_cases h : (if qa k ≤ qb k then qb k - qa k else qa k - qb k) = 1 ∧ (lb.clink k).length = 2
    · exfalso
      have hc := hconsec_code k h.1
      have hge3 := hnot_both_2 k _ hc.1 hc.2.1 hc.2.2 h.2
      have h2 := hall2 _ hc.1 hc.2.1
      omega
    · rw [dif_neg h]
  · intro i hi1 hir hp2 k hcode
    dsimp only [lb', swapC]
    by_cases h : (if qa k ≤ qb k then qb k - qa k else qa k - qb k) = 1 ∧ (lb.clink k).length = 2
    · exfalso
      have := hnot_both_2 k i hi1 hir hcode h.2; omega
    · rw [dif_neg h]
  · obtain ⟨k, hk⟩ := hhasLong
    refine ⟨k, ?_⟩
    dsimp only [lb', swapC]
    rw [dif_neg (by omega)]; exact hk
  · dsimp only [lb', swapC]
    intro k hd1
    by_cases hcl2 : (lb.clink k).length = 2
    · rw [dif_pos ⟨hd1, hcl2⟩]
      have hc := hconsec_code k hd1
      have hge3 := hnot_both_2 k _ hc.1 hc.2.1 hc.2.2 hcl2
      by_cases hq : qa k = (if qa k ≤ qb k then qa k else qb k)
      · rw [if_pos hq]; exact hge3
      · rw [if_neg hq]; simpa using hge3
    · rw [dif_neg (by tauto)]
      have hc2 := (lb.hclink k).1
      omega

/-- Reverse the path labelling `i |-> r + 1 - i` on a `LinkBundle`. -/
private def reversePathBundle {r : ℕ} {B : Multiset (Sym2 V)} (lb : LinkBundle V r B) :
    LinkBundle V r B :=
  have hr3 := lb.hr3
  have hQlen : lb.Qcyc.length = r := by rw [lb.hQperm.length_eq, length_iota1]
  {
    hr3 := lb.hr3
    hr8 := lb.hr8
    lbl := fun i => lb.lbl (r + 1 - i)
    lbl_inj := fun i j hi1 hir hj1 hjr heq => by
      have := lb.lbl_inj (r + 1 - i) (r + 1 - j) (by omega) (by omega) (by omega) (by omega) heq
      omega
    Ltail := lb.Rtail.reverse
    Rtail := lb.Ltail.reverse
    hLne := by simpa using lb.hRne
    hRne := by simpa using lb.hLne
    hLlast := by
      have : r + 1 - 1 = r := by omega
      simpa [List.getLast_reverse, this] using lb.hRhd
    hRhd := by
      have : r + 1 - r = 1 := by omega
      simpa [List.head_reverse, this] using lb.hLlast
    hLnd := List.nodup_reverse.mpr lb.hRnd
    hRnd := List.nodup_reverse.mpr lb.hLnd
    plink := fun i => (lb.plink (r - i)).reverse
    hplink := fun i hi1 hir => by
      obtain ⟨h2, hnd, hne, hhd, hlst⟩ := lb.hplink (r - i) (by omega) (by omega)
      have h1 : r - i + 1 = r + 1 - i := by omega
      have h2' : r - i = r + 1 - (i + 1) := by omega
      exact ⟨by simpa using h2, List.nodup_reverse.mpr hnd, by simpa using hne,
        by rw [List.head_reverse, hlst, h1], by rw [List.getLast_reverse, hhd, h2']⟩
    Qcyc := lb.Qcyc.map fun x => r + 1 - x
    hQperm := by
      have hmap : ((iota1 r).map fun x => r + 1 - x).Perm (iota1 r) := by
        have hnd : ((iota1 r).map fun x => r + 1 - x).Nodup := by
          rw [List.nodup_map_iff_inj_on (nodup_iota1 r)]
          intro a ha b hb heq
          have ha' := mem_iota1.mp ha; have hb' := mem_iota1.mp hb; omega
        rw [List.perm_iff_count]; intro x
        by_cases hx : x ∈ iota1 r
        · have hx' := mem_iota1.mp hx
          have hxm : x ∈ (iota1 r).map fun y => r + 1 - y :=
            List.mem_map.mpr ⟨r + 1 - x, mem_iota1.mpr ⟨by omega, by omega⟩, by omega⟩
          rw [le_antisymm (List.nodup_iff_count_le_one.mp hnd x) (List.count_pos_iff.mpr hxm),
              le_antisymm (List.nodup_iff_count_le_one.mp (nodup_iota1 r) x) (List.count_pos_iff.mpr hx)]
        · have hxm : x ∉ (iota1 r).map fun y => r + 1 - y := fun h => by
            rcases List.mem_map.mp h with ⟨y, hy, rfl⟩
            have hy' := mem_iota1.mp hy; exact hx (mem_iota1.mpr ⟨by omega, by omega⟩)
          rw [List.count_eq_zero.mpr hxm, List.count_eq_zero.mpr hx]
      exact (lb.hQperm.map _).trans hmap
    clink := lb.clink
    hclink := fun k => by
      obtain ⟨h2, hnd, hne, hhd, hlst⟩ := lb.hclink k
      have ha := mem_iota1.mp (lb.hQperm.subset (show lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2) ∈ lb.Qcyc from List.getElem_mem _))
      have hb := mem_iota1.mp (lb.hQperm.subset (show lb.Qcyc[(k.1 + 1) % r]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)) ∈ lb.Qcyc from List.getElem_mem _))
      have h1 : r + 1 - (r + 1 - lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2)) = lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2) := by omega
      have h2' : r + 1 - (r + 1 - lb.Qcyc[(k.1 + 1) % r]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega))) =
          lb.Qcyc[(k.1 + 1) % r]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)) := by omega
      exact ⟨h2, hnd, hne, by simp [h1, hhd], by simp [h2', hlst]⟩
    hIntNd := by
      have hdl_R : lb.Rtail.reverse.dropLast = lb.Rtail.tail.reverse := by
        cases hR : lb.Rtail with
        | nil => exact (lb.hRne hR).elim
        | cons a t => simp [List.reverse_cons]
      have htl_L : lb.Ltail.reverse.tail = lb.Ltail.dropLast.reverse := by
        have hsp := (List.dropLast_append_getLast lb.hLne).symm
        conv_lhs => rw [hsp]
        simp [List.reverse_append]
      have hP_rev : ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink (r - i)).reverse).Perm
          ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) := by
        have hmap : ((iota1 (r - 1)).map fun i => r - i).Perm (iota1 (r - 1)) := by
          have hnd : ((iota1 (r - 1)).map fun i => r - i).Nodup := by
            rw [List.nodup_map_iff_inj_on (nodup_iota1 (r - 1))]
            intro a ha b hb heq
            have ha' := mem_iota1.mp ha; have hb' := mem_iota1.mp hb; omega
          rw [List.perm_iff_count]; intro x
          by_cases hx : x ∈ iota1 (r - 1)
          · have hx' := mem_iota1.mp hx
            have hxm : x ∈ (iota1 (r - 1)).map fun y => r - y :=
              List.mem_map.mpr ⟨r - x, mem_iota1.mpr ⟨by omega, by omega⟩, by omega⟩
            rw [le_antisymm (List.nodup_iff_count_le_one.mp hnd x) (List.count_pos_iff.mpr hxm),
                le_antisymm (List.nodup_iff_count_le_one.mp (nodup_iota1 (r - 1)) x) (List.count_pos_iff.mpr hx)]
          · have hxm : x ∉ (iota1 (r - 1)).map fun y => r - y := fun h => by
              rcases List.mem_map.mp h with ⟨y, hy, rfl⟩
              have hy' := mem_iota1.mp hy; exact hx (mem_iota1.mpr ⟨by omega, by omega⟩)
            rw [List.count_eq_zero.mpr hxm, List.count_eq_zero.mpr hx]
        have hfm : ∀ (l : List ℕ), (l.flatMap fun i => linkInt (lb.plink (r - i)).reverse).Perm
            (l.flatMap fun i => linkInt (lb.plink (r - i))) := fun l => by
          induction l with
          | nil => exact List.Perm.nil
          | cons a t ih =>
            simp only [List.flatMap_cons]
            rw [linkInt_reverse]
            exact (List.reverse_perm _).append ih
        refine (hfm _).trans ?_
        have h2 := p9_list_perm_flatMap hmap (fun i => linkInt (lb.plink i))
        rwa [List.flatMap_map] at h2
      have hfull : (lb.Rtail.reverse.dropLast ++ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink (r - i)).reverse) ++
          ((List.finRange r).flatMap fun k => linkInt (lb.clink k)) ++ lb.Ltail.reverse.tail).Perm
          (lb.Ltail.dropLast ++ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
          ((List.finRange r).flatMap fun k => linkInt (lb.clink k)) ++ lb.Rtail.tail) := by
        rw [hdl_R, htl_L]
        have h1 : (lb.Rtail.tail.reverse ++ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink (r - i)).reverse) ++
            ((List.finRange r).flatMap fun k => linkInt (lb.clink k)) ++ lb.Ltail.dropLast.reverse).Perm
            (lb.Rtail.tail ++ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
            ((List.finRange r).flatMap fun k => linkInt (lb.clink k)) ++ lb.Ltail.dropLast) :=
          (((List.reverse_perm _).append hP_rev).append (List.Perm.refl _)).append (List.reverse_perm _)
        refine h1.trans ?_
        set A := lb.Ltail.dropLast
        set M := ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
          ((List.finRange r).flatMap fun k => linkInt (lb.clink k))
        set Z := lb.Rtail.tail
        have hassoc1 : (Z ++ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i))) ++
            ((List.finRange r).flatMap fun k => linkInt (lb.clink k)) ++ A = (Z ++ M) ++ A := by
          simp [M, List.append_assoc]
        have hassoc2 : (A ++ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i))) ++
            ((List.finRange r).flatMap fun k => linkInt (lb.clink k)) ++ Z = (A ++ M) ++ Z := by
          simp [M, List.append_assoc]
        rw [hassoc1, hassoc2]
        exact List.perm_append_comm.trans
          ((List.Perm.append_left A List.perm_append_comm).trans (by rw [← List.append_assoc]))
      exact hfull.nodup_iff.mpr lb.hIntNd
    hIntOff := fun x hx i hi1 hir => by
      have hdl_R : lb.Rtail.reverse.dropLast = lb.Rtail.tail.reverse := by
        cases hR : lb.Rtail with
        | nil => exact (lb.hRne hR).elim
        | cons a t => simp [List.reverse_cons]
      have htl_L : lb.Ltail.reverse.tail = lb.Ltail.dropLast.reverse := by
        have hsp := (List.dropLast_append_getLast lb.hLne).symm
        conv_lhs => rw [hsp]; simp [List.reverse_append]
      rw [hdl_R, htl_L] at hx
      have hmem : x ∈ lb.Ltail.dropLast ++ ((iota1 (r - 1)).flatMap fun j => linkInt (lb.plink j)) ++
          ((List.finRange r).flatMap fun k => linkInt (lb.clink k)) ++ lb.Rtail.tail := by
        simp only [List.mem_append, List.mem_reverse, List.mem_flatMap] at hx ⊢
        rcases hx with ((h1 | ⟨j, hj, hxj⟩) | h3) | h4
        · exact Or.inr h1
        · rw [linkInt_reverse, List.mem_reverse] at hxj
          have hj' := mem_iota1.mp hj
          exact Or.inl (Or.inl (Or.inr ⟨r - j, mem_iota1.mpr ⟨by omega, by omega⟩, hxj⟩))
        · exact Or.inl (Or.inr h3)
        · exact Or.inl (Or.inl (Or.inl h4))
      exact lb.hIntOff x hmem (r + 1 - i) (by omega) (by omega)
    hBag := by
      have hP_steps : (↑((iota1 (r - 1)).flatMap fun i => steps (lb.plink (r - i)).reverse) : Multiset (Sym2 V)) =
          ↑((iota1 (r - 1)).flatMap fun i => steps (lb.plink i)) := by
        have hmap : ((iota1 (r - 1)).map fun i => r - i).Perm (iota1 (r - 1)) := by
          have hnd : ((iota1 (r - 1)).map fun i => r - i).Nodup := by
            rw [List.nodup_map_iff_inj_on (nodup_iota1 (r - 1))]
            intro a ha b hb heq; have ha' := mem_iota1.mp ha; have hb' := mem_iota1.mp hb; omega
          rw [List.perm_iff_count]; intro x
          by_cases hx : x ∈ iota1 (r - 1)
          · have hx' := mem_iota1.mp hx
            have hxm : x ∈ (iota1 (r - 1)).map fun y => r - y :=
              List.mem_map.mpr ⟨r - x, mem_iota1.mpr ⟨by omega, by omega⟩, by omega⟩
            rw [le_antisymm (List.nodup_iff_count_le_one.mp hnd x) (List.count_pos_iff.mpr hxm),
                le_antisymm (List.nodup_iff_count_le_one.mp (nodup_iota1 (r - 1)) x) (List.count_pos_iff.mpr hx)]
          · have hxm : x ∉ (iota1 (r - 1)).map fun y => r - y := fun h => by
              rcases List.mem_map.mp h with ⟨y, hy, rfl⟩
              have hy' := mem_iota1.mp hy; exact hx (mem_iota1.mpr ⟨by omega, by omega⟩)
            rw [List.count_eq_zero.mpr hxm, List.count_eq_zero.mpr hx]
        have hfm : ∀ (l : List ℕ), (↑(l.flatMap fun i => steps (lb.plink (r - i)).reverse) : Multiset (Sym2 V)) =
            ↑(l.flatMap fun i => steps (lb.plink (r - i))) := fun l => by
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.flatMap_cons, ← Multiset.coe_add, steps_reverse_multiset, ih]
        rw [hfm]
        have h2 := p9_list_perm_flatMap hmap (fun i => steps (lb.plink i))
        rw [List.flatMap_map] at h2
        exact Multiset.coe_eq_coe.mpr h2
      refine Eq.trans ?_ lb.hBag
      rw [steps_reverse_multiset, steps_reverse_multiset, hP_steps]
      ac_rfl
  }

set_option maxHeartbeats 800000 in
/-- Core link expansion: given a `LinkBundle V r B`, a cut cycle link `k0 : Fin r` with length `>= 3`,
    a word `Q` obtained by cutting the cycle at `k0` (so `Q.head? = some s`, `Q.getLast? = some t`,
    `edgeCodes Q` equals the edge codes of the remaining `r - 1` cycle links), and a verified
    `(U, V)` decomposition `IsValidUV r Q U V`, construct `PathCover B 2`. -/
private lemma expand_uv_of_bundle {r : ℕ} {B : Multiset (Sym2 V)} (lb : LinkBundle V r B)
    {k0 : Fin r} (hlong : 3 ≤ (lb.clink k0).length)
    {Q U Vw : List ℕ}
    (hQperm : Q.Perm (iota1 r))
    (hQends : let a := lb.Qcyc[k0.1]'(by rw [lb.hQperm.length_eq, length_iota1]; exact k0.2)
              let b := lb.Qcyc[(k0.1 + 1) % r]'(by rw [lb.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by have := lb.hr3; omega))
              (Q.head? = some a ∧ Q.getLast? = some b) ∨ (Q.head? = some b ∧ Q.getLast? = some a))
    (hQedges : (edgeCodes Q).Perm (((List.finRange r).filter (· != k0)).map fun k =>
      edgeCode (lb.Qcyc[k.1]'(by rw [lb.hQperm.length_eq, length_iota1]; exact k.2))
        (lb.Qcyc[(k.1 + 1) % r]'(by rw [lb.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by have := lb.hr3; omega)))))
    (hUV : IsValidUV r Q U Vw) :
    PathCover B 2 := by
  have hr3 := lb.hr3
  have hr8 := lb.hr8
  have hQlen : lb.Qcyc.length = r := by rw [lb.hQperm.length_eq, length_iota1]
  have hQnd : lb.Qcyc.Nodup := lb.hQperm.nodup_iff.mpr (nodup_iota1 r)
  let qa : Fin r → ℕ := fun k => lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2)
  let qb : Fin r → ℕ := fun k => lb.Qcyc[(k.1 + 1) % r]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega))
  let ckCode : Fin r → ℕ := fun k => edgeCode (qa k) (qb k)
  let remKs : List (Fin r) := (List.finRange r).filter (· != k0)
  have hcyc_code_inj : ∀ k1 k2 : Fin r, ckCode k1 = ckCode k2 → k1 = k2 := by
    intro k1 k2 heq
    have ha1 := mem_iota1.mp (lb.hQperm.subset (show qa k1 ∈ lb.Qcyc from List.getElem_mem _))
    have hb1 := mem_iota1.mp (lb.hQperm.subset (show qb k1 ∈ lb.Qcyc from List.getElem_mem _))
    have ha2 := mem_iota1.mp (lb.hQperm.subset (show qa k2 ∈ lb.Qcyc from List.getElem_mem _))
    have hb2 := mem_iota1.mp (lb.hQperm.subset (show qb k2 ∈ lb.Qcyc from List.getElem_mem _))
    rcases p9_edgeCode_inj ha1.1 (by omega) hb1.1 (by omega) ha2.1 (by omega) hb2.1 (by omega) heq with
      ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hfin : (⟨k1.1, by rw [hQlen]; exact k1.2⟩ : Fin lb.Qcyc.length) =
          ⟨k2.1, by rw [hQlen]; exact k2.2⟩ := List.nodup_iff_injective_getElem.mp hQnd h1
      exact Fin.ext (@congrArg (Fin lb.Qcyc.length) ℕ _ _ Fin.val hfin)
    · have hfin1 : (⟨k1.1, by rw [hQlen]; exact k1.2⟩ : Fin lb.Qcyc.length) =
          ⟨(k2.1 + 1) % r, by rw [hQlen]; exact Nat.mod_lt _ (by omega)⟩ :=
        List.nodup_iff_injective_getElem.mp hQnd h1
      have hfin2 : (⟨(k1.1 + 1) % r, by rw [hQlen]; exact Nat.mod_lt _ (by omega)⟩ : Fin lb.Qcyc.length) =
          ⟨k2.1, by rw [hQlen]; exact k2.2⟩ :=
        List.nodup_iff_injective_getElem.mp hQnd h2
      have hv1 : k1.1 = (k2.1 + 1) % r := congrArg Fin.val hfin1
      have hv2 : (k1.1 + 1) % r = k2.1 := congrArg Fin.val hfin2
      have hk1 := k1.2; have hk2 := k2.2
      by_cases h1r : k1.1 + 1 < r <;> by_cases h2r : k2.1 + 1 < r
      · rw [Nat.mod_eq_of_lt h2r] at hv1; rw [Nat.mod_eq_of_lt h1r] at hv2; omega
      · have h2e : k2.1 + 1 = r := by omega
        rw [h2e, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt h1r] at hv2; omega
      · have h1e : k1.1 + 1 = r := by omega
        rw [Nat.mod_eq_of_lt h2r] at hv1; rw [h1e, Nat.mod_self] at hv2; omega
      · have h1e : k1.1 + 1 = r := by omega
        have h2e : k2.1 + 1 = r := by omega
        rw [h2e, Nat.mod_self] at hv1; rw [h1e, Nat.mod_self] at hv2; omega
  obtain ⟨hUperm, hVperm, hUhd, hVhd, hUVends, hUVedges⟩ := hUV
  have hUnd : U.Nodup := hUperm.nodup_iff.mpr (nodup_iota1 r)
  have hVnd : Vw.Nodup := hVperm.nodup_iff.mpr (nodup_iota1 r)
  have hQword_nd : Q.Nodup := hQperm.nodup_iff.mpr (nodup_iota1 r)
  have hUrng : ∀ x ∈ U, 1 ≤ x ∧ x ≤ r := fun x hx => mem_iota1.mp (hUperm.subset hx)
  have hVrng : ∀ x ∈ Vw, 1 ≤ x ∧ x ≤ r := fun x hx => mem_iota1.mp (hVperm.subset hx)
  have hQrng : ∀ x ∈ Q, 1 ≤ x ∧ x ≤ r := fun x hx => mem_iota1.mp (hQperm.subset hx)
  have hEU_nd : (edgeCodes U).Nodup := p9_edgeCodes_nodup_of_nodup hUnd (fun x hx => ⟨(hUrng x hx).1, by have := (hUrng x hx).2; omega⟩)
  have hEV_nd : (edgeCodes Vw).Nodup := p9_edgeCodes_nodup_of_nodup hVnd (fun x hx => ⟨(hVrng x hx).1, by have := (hVrng x hx).2; omega⟩)
  have hEP_nd : (pathEdgeCodes r).Nodup := p9_edgeCodes_nodup_of_nodup (nodup_iota1 r) (fun x hx => ⟨(mem_iota1.mp hx).1, by have := (mem_iota1.mp hx).2; omega⟩)
  have hEQ_nd : (edgeCodes Q).Nodup := p9_edgeCodes_nodup_of_nodup hQword_nd (fun x hx => ⟨(hQrng x hx).1, by have := (hQrng x hx).2; omega⟩)
  -- Deterministic assignment of links to edges of `U` and `Vw`:
  -- `U` takes `plink` whenever `edgeCode a b ∈ pathEdgeCodes r`, else `clink`;
  -- `Vw` takes `clink` whenever `edgeCode a b ∈ edgeCodes Q`, else `plink`.
  let orientP : ℕ → ℕ → List V := fun a b => if a ≤ b then lb.plink a else (lb.plink b).reverse
  let orientC : ℕ → ℕ → List V := fun a b =>
    if h : ∃ k ∈ remKs, ckCode k = edgeCode a b then
      if qa h.choose = a then lb.clink h.choose else (lb.clink h.choose).reverse
    else []
  let linkU : ℕ → ℕ → List V := fun a b =>
    if edgeCode a b ∈ pathEdgeCodes r then orientP a b else orientC a b
  let linkV : ℕ → ℕ → List V := fun a b =>
    if edgeCode a b ∈ edgeCodes Q then orientC a b else orientP a b
  have hpathCodes_eq : pathEdgeCodes r = (iota1 (r - 1)).map fun i => edgeCode i (i + 1) := by
    unfold pathEdgeCodes
    rw [p9_edgeCodes_eq_map_zip]
    have hz : (iota1 r).zip (iota1 r).tail = (iota1 (r - 1)).map fun i => (i, i + 1) := by
      refine List.ext_getElem (by simp [length_iota1]) fun j hj1 hj2 => ?_
      simp [iota1]
    rw [hz, List.map_map]; rfl
  -- Verify every `(a, b) ∈ U.zip U.tail` and `(a, b) ∈ Vw.zip Vw.tail` gets a valid link, and the tagged
  -- assignment `Sum ℕ (Fin r)` is a bijection with `(iota1 (r-1)).map Sum.inl ++ remKs.map Sum.inr`!
  let tagU : ℕ × ℕ → ℕ ⊕ Fin r := fun ab =>
    if edgeCode ab.1 ab.2 ∈ pathEdgeCodes r then Sum.inl (if ab.1 ≤ ab.2 then ab.1 else ab.2)
    else if h : ∃ k ∈ remKs, ckCode k = edgeCode ab.1 ab.2 then Sum.inr h.choose else Sum.inl 0
  let tagV : ℕ × ℕ → ℕ ⊕ Fin r := fun ab =>
    if h : ∃ k ∈ remKs, ckCode k = edgeCode ab.1 ab.2 then Sum.inr h.choose
    else Sum.inl (if ab.1 ≤ ab.2 then ab.1 else ab.2)
  have hmem_EQ_iff : ∀ c, c ∈ edgeCodes Q ↔ ∃ k ∈ remKs, ckCode k = c := fun c => by
    rw [hQedges.mem_iff, List.mem_map]
  have hmem_EP_iff : ∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      (edgeCode a b ∈ pathEdgeCodes r ↔
        (if a ≤ b then a else b) ∈ iota1 (r - 1) ∧ (if a ≤ b then b - a else a - b) = 1) := by
    intro a b ha1 har hb1 hbr
    rw [hpathCodes_eq, List.mem_map]
    constructor
    · rintro ⟨i, hi, heq⟩
      have hi' := mem_iota1.mp hi
      rcases p9_edgeCode_inj hi'.1 (by omega) (by omega) (by omega) ha1 (by omega) hb1 (by omega) heq with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp [hi], by simp⟩
      · exact ⟨by simp [hi], by simp⟩
    · rintro ⟨hm, hd1⟩
      refine ⟨if a ≤ b then a else b, hm, ?_⟩
      by_cases hle : a ≤ b
      · simp only [hle, ↓reduceIte] at hd1 ⊢; congr 1; omega
      · simp only [hle, ↓reduceIte] at hd1 ⊢; rw [p9_edgeCode_symm]; congr 1; omega
  have htag_perm : ((U.zip U.tail).map tagU ++ (Vw.zip Vw.tail).map tagV).Perm
      ((iota1 (r - 1)).map Sum.inl ++ remKs.map Sum.inr) := by
    -- Both lists have the exact same length `2 * (r - 1)`; check count of every `Sum.inl i` and `Sum.inr k`!
    -- Even better: for any `c`, count of `c` in `edgeCodes U ++ edgeCodes Vw` equals count in `pathEdgeCodes r ++ edgeCodes Q`!
    have hcnt_U : ∀ c, (edgeCodes U).count c ≤ 1 := List.nodup_iff_count_le_one.mp hEU_nd
    have hcnt_V : ∀ c, (edgeCodes Vw).count c ≤ 1 := List.nodup_iff_count_le_one.mp hEV_nd
    have hcnt_P : ∀ c, (pathEdgeCodes r).count c ≤ 1 := List.nodup_iff_count_le_one.mp hEP_nd
    have hcnt_Q : ∀ c, (edgeCodes Q).count c ≤ 1 := List.nodup_iff_count_le_one.mp hEQ_nd
    have hcnt_eq : ∀ c, (edgeCodes U).count c + (edgeCodes Vw).count c =
        (pathEdgeCodes r).count c + (edgeCodes Q).count c := fun c => by
      have := (List.perm_iff_count.mp hUVedges) c
      simpa [List.count_append] using this
    -- Show `((U.zip U.tail).map tagU)` and `((Vw.zip Vw.tail).map tagV)` are both `Nodup` and disjoint,
    -- with union equal to `(iota1 (r - 1)).map Sum.inl ++ remKs.map Sum.inr`!
    have hcode_of_tag : ∀ ab, ab ∈ U.zip U.tail ∨ ab ∈ Vw.zip Vw.tail →
        1 ≤ ab.1 ∧ ab.1 ≤ r ∧ 1 ≤ ab.2 ∧ ab.2 ≤ r := fun ab hab => by
      rcases hab with h | h
      · have hm := p9_mem_zip_tail_imp_mem h
        exact ⟨(hUrng _ hm.1).1, (hUrng _ hm.1).2, (hUrng _ hm.2).1, (hUrng _ hm.2).2⟩
      · have hm := p9_mem_zip_tail_imp_mem h
        exact ⟨(hVrng _ hm.1).1, (hVrng _ hm.1).2, (hVrng _ hm.2).1, (hVrng _ hm.2).2⟩
    have hcode_recover_U : ∀ ab ∈ U.zip U.tail,
        (match tagU ab with | Sum.inl i => edgeCode i (i + 1) | Sum.inr k => ckCode k) =
        edgeCode ab.1 ab.2 := fun ab hab => by
      have hr := hcode_of_tag ab (Or.inl hab)
      have hcU : edgeCode ab.1 ab.2 ∈ edgeCodes U := by
        rw [p9_edgeCodes_eq_map_zip]; exact List.mem_map.mpr ⟨ab, hab, rfl⟩
      dsimp only [tagU]
      by_cases hP : edgeCode ab.1 ab.2 ∈ pathEdgeCodes r
      · rw [if_pos hP]
        have h1 := (hmem_EP_iff ab.1 ab.2 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2).mp hP
        by_cases hle : ab.1 ≤ ab.2
        · simp only [hle, ↓reduceIte] at h1 ⊢; congr 1; omega
        · simp only [hle, ↓reduceIte] at h1 ⊢; rw [p9_edgeCode_symm]; congr 1; omega
      · rw [if_neg hP]
        by_cases hQ : ∃ k ∈ remKs, ckCode k = edgeCode ab.1 ab.2
        · rw [dif_pos hQ]; exact hQ.choose_spec.2
        · exfalso
          have hpos : 0 < (edgeCodes U).count (edgeCode ab.1 ab.2) := List.count_pos_iff.mpr hcU
          have hce := hcnt_eq (edgeCode ab.1 ab.2)
          have h0P : (pathEdgeCodes r).count (edgeCode ab.1 ab.2) = 0 := List.count_eq_zero.mpr hP
          have h0Q : (edgeCodes Q).count (edgeCode ab.1 ab.2) = 0 :=
            List.count_eq_zero.mpr (fun h => hQ ((hmem_EQ_iff _).mp h))
          omega
    have hcode_recover_V : ∀ ab ∈ Vw.zip Vw.tail,
        (match tagV ab with | Sum.inl i => edgeCode i (i + 1) | Sum.inr k => ckCode k) =
        edgeCode ab.1 ab.2 := fun ab hab => by
      have hr := hcode_of_tag ab (Or.inr hab)
      have hcV : edgeCode ab.1 ab.2 ∈ edgeCodes Vw := by
        rw [p9_edgeCodes_eq_map_zip]; exact List.mem_map.mpr ⟨ab, hab, rfl⟩
      dsimp only [tagV]
      by_cases hQ : ∃ k ∈ remKs, ckCode k = edgeCode ab.1 ab.2
      · rw [dif_pos hQ]; exact hQ.choose_spec.2
      · rw [dif_neg hQ]
        have hP : edgeCode ab.1 ab.2 ∈ pathEdgeCodes r := by
          have hpos : 0 < (edgeCodes Vw).count (edgeCode ab.1 ab.2) := List.count_pos_iff.mpr hcV
          have hce := hcnt_eq (edgeCode ab.1 ab.2)
          have h0Q : (edgeCodes Q).count (edgeCode ab.1 ab.2) = 0 :=
            List.count_eq_zero.mpr (fun h => hQ ((hmem_EQ_iff _).mp h))
          exact List.count_pos_iff.mp (by omega)
        have h1 := (hmem_EP_iff ab.1 ab.2 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2).mp hP
        by_cases hle : ab.1 ≤ ab.2
        · simp only [hle, ↓reduceIte] at h1 ⊢; congr 1; omega
        · simp only [hle, ↓reduceIte] at h1 ⊢; rw [p9_edgeCode_symm]; congr 1; omega
    have hnd_U_tag : ((U.zip U.tail).map tagU).Nodup := by
      have hmap_nd : ((U.zip U.tail).map fun ab => edgeCode ab.1 ab.2).Nodup := by
        rwa [← p9_edgeCodes_eq_map_zip]
      have hnd_zip : (U.zip U.tail).Nodup := List.Nodup.of_map _ hmap_nd
      rw [List.nodup_map_iff_inj_on hnd_zip]
      intro x hx y hy hteq
      have hceq : edgeCode x.1 x.2 = edgeCode y.1 y.2 := by
        rw [← hcode_recover_U x hx, ← hcode_recover_U y hy, hteq]
      exact (List.nodup_map_iff_inj_on hnd_zip).mp hmap_nd x hx y hy hceq
    have hnd_V_tag : ((Vw.zip Vw.tail).map tagV).Nodup := by
      have hmap_nd : ((Vw.zip Vw.tail).map fun ab => edgeCode ab.1 ab.2).Nodup := by
        rwa [← p9_edgeCodes_eq_map_zip]
      have hnd_zip : (Vw.zip Vw.tail).Nodup := List.Nodup.of_map _ hmap_nd
      rw [List.nodup_map_iff_inj_on hnd_zip]
      intro x hx y hy hteq
      have hceq : edgeCode x.1 x.2 = edgeCode y.1 y.2 := by
        rw [← hcode_recover_V x hx, ← hcode_recover_V y hy, hteq]
      exact (List.nodup_map_iff_inj_on hnd_zip).mp hmap_nd x hx y hy hceq
    have hdisj_UV_tag : ∀ t, t ∈ (U.zip U.tail).map tagU → t ∉ (Vw.zip Vw.tail).map tagV := by
      intro t htU htV
      rcases List.mem_map.mp htU with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp htV with ⟨y, hy, hteq⟩
      have hceq : edgeCode x.1 x.2 = edgeCode y.1 y.2 := by
        rw [← hcode_recover_U x hx, ← hcode_recover_V y hy, hteq]
      have hcU : edgeCode x.1 x.2 ∈ edgeCodes U := by
        rw [p9_edgeCodes_eq_map_zip]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
      have hcV : edgeCode x.1 x.2 ∈ edgeCodes Vw := by
        rw [hceq, p9_edgeCodes_eq_map_zip]; exact List.mem_map.mpr ⟨y, hy, rfl⟩
      have h1U : (edgeCodes U).count (edgeCode x.1 x.2) = 1 :=
        le_antisymm (hcnt_U _) (List.count_pos_iff.mpr hcU)
      have h1V : (edgeCodes Vw).count (edgeCode x.1 x.2) = 1 :=
        le_antisymm (hcnt_V _) (List.count_pos_iff.mpr hcV)
      have hce := hcnt_eq (edgeCode x.1 x.2)
      have h1P := hcnt_P (edgeCode x.1 x.2)
      have h1Q := hcnt_Q (edgeCode x.1 x.2)
      have hinP : edgeCode x.1 x.2 ∈ pathEdgeCodes r := List.count_pos_iff.mp (by omega)
      have hinQ : edgeCode x.1 x.2 ∈ edgeCodes Q := List.count_pos_iff.mp (by omega)
      have hexQ := (hmem_EQ_iff _).mp hinQ
      -- `tagU x` is `Sum.inl ...` (since `hinP`), while `tagV y` is `Sum.inr ...` (since `hexQ`), contradiction!
      have hU_inl : ∃ i, tagU x = Sum.inl i := ⟨if x.1 ≤ x.2 then x.1 else x.2, by dsimp only [tagU]; rw [if_pos hinP]⟩
      have hV_inr : ∃ k, tagV y = Sum.inr k := by
        have hexQy : ∃ k ∈ remKs, ckCode k = edgeCode y.1 y.2 := hceq ▸ hexQ
        exact ⟨hexQy.choose, by dsimp only [tagV]; rw [dif_pos hexQy]⟩
      obtain ⟨i, hi⟩ := hU_inl; obtain ⟨k, hk⟩ := hV_inr
      rw [hi, hk] at hteq; cases hteq
    have hLHS_nd : ((U.zip U.tail).map tagU ++ (Vw.zip Vw.tail).map tagV).Nodup :=
      List.nodup_append.mpr ⟨hnd_U_tag, hnd_V_tag, fun x hx y hy hxy => hdisj_UV_tag x hx (hxy ▸ hy)⟩
    have hRHS_nd : ((iota1 (r - 1)).map Sum.inl ++ remKs.map Sum.inr).Nodup := by
      rw [List.nodup_append]
      refine ⟨List.Nodup.map (fun _ _ h => Sum.inl.inj h) (nodup_iota1 (r - 1)),
        List.Nodup.map (fun _ _ h => Sum.inr.inj h) (List.Nodup.filter _ (List.nodup_finRange r)), ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      cases hxy
    have hLHS_sub : ∀ t, t ∈ (U.zip U.tail).map tagU ++ (Vw.zip Vw.tail).map tagV →
        t ∈ (iota1 (r - 1)).map Sum.inl ++ remKs.map Sum.inr := by
      intro t ht
      rcases List.mem_append.mp ht with htU | htV
      · rcases List.mem_map.mp htU with ⟨ab, hab, rfl⟩
        have hr := hcode_of_tag ab (Or.inl hab)
        have hcU : edgeCode ab.1 ab.2 ∈ edgeCodes U := by
          rw [p9_edgeCodes_eq_map_zip]; exact List.mem_map.mpr ⟨ab, hab, rfl⟩
        dsimp only [tagU]
        by_cases hP : edgeCode ab.1 ab.2 ∈ pathEdgeCodes r
        · rw [if_pos hP]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ((hmem_EP_iff _ _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2).mp hP).1, rfl⟩)
        · rw [if_neg hP]
          by_cases hQ : ∃ k ∈ remKs, ckCode k = edgeCode ab.1 ab.2
          · rw [dif_pos hQ]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hQ.choose_spec.1, rfl⟩)
          · exfalso
            have hpos : 0 < (edgeCodes U).count (edgeCode ab.1 ab.2) := List.count_pos_iff.mpr hcU
            have hce := hcnt_eq (edgeCode ab.1 ab.2)
            have h0P : (pathEdgeCodes r).count (edgeCode ab.1 ab.2) = 0 := List.count_eq_zero.mpr hP
            have h0Q : (edgeCodes Q).count (edgeCode ab.1 ab.2) = 0 :=
              List.count_eq_zero.mpr (fun h => hQ ((hmem_EQ_iff _).mp h))
            omega
      · rcases List.mem_map.mp htV with ⟨ab, hab, rfl⟩
        have hr := hcode_of_tag ab (Or.inr hab)
        have hcV : edgeCode ab.1 ab.2 ∈ edgeCodes Vw := by
          rw [p9_edgeCodes_eq_map_zip]; exact List.mem_map.mpr ⟨ab, hab, rfl⟩
        dsimp only [tagV]
        by_cases hQ : ∃ k ∈ remKs, ckCode k = edgeCode ab.1 ab.2
        · rw [dif_pos hQ]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hQ.choose_spec.1, rfl⟩)
        · rw [dif_neg hQ]
          have hP : edgeCode ab.1 ab.2 ∈ pathEdgeCodes r := by
            have hpos : 0 < (edgeCodes Vw).count (edgeCode ab.1 ab.2) := List.count_pos_iff.mpr hcV
            have hce := hcnt_eq (edgeCode ab.1 ab.2)
            have h0Q : (edgeCodes Q).count (edgeCode ab.1 ab.2) = 0 :=
              List.count_eq_zero.mpr (fun h => hQ ((hmem_EQ_iff _).mp h))
            exact List.count_pos_iff.mp (by omega)
          exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ((hmem_EP_iff _ _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2).mp hP).1, rfl⟩)
    have hremKs_len : remKs.length = r - 1 := by
      have h1 := hQedges.length_eq
      rw [List.length_map, p9_edgeCodes_eq_map_zip, List.length_map, List.length_zip,
        List.length_tail, hQperm.length_eq, length_iota1] at h1
      simp only [Nat.min_def] at h1
      dsimp only [remKs]
      split_ifs at h1 <;> omega
    have hlen_eq : ((U.zip U.tail).map tagU ++ (Vw.zip Vw.tail).map tagV).length =
        ((iota1 (r - 1)).map Sum.inl ++ remKs.map Sum.inr).length := by
      simp only [List.length_append, List.length_map, List.length_zip, List.length_tail,
        hUperm.length_eq, hVperm.length_eq, length_iota1, hremKs_len]
      omega
    -- Two `Nodup` lists of equal length with `LHS ⊆ RHS` are permutations of each other!
    have hfin_eq : ((U.zip U.tail).map tagU ++ (Vw.zip Vw.tail).map tagV).toFinset =
        ((iota1 (r - 1)).map Sum.inl ++ remKs.map Sum.inr).toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun t ht => List.mem_toFinset.mpr (hLHS_sub t (List.mem_toFinset.mp ht))) ?_
      rw [List.toFinset_card_of_nodup hLHS_nd, List.toFinset_card_of_nodup hRHS_nd, hlen_eq]
    rw [List.perm_ext_iff_of_nodup hLHS_nd hRHS_nd]; intro t
    exact ⟨hLHS_sub t, fun ht => List.mem_toFinset.mp (hfin_eq.symm ▸ List.mem_toFinset.mpr ht)⟩
  -- Extract link properties, combined `linkInt` permutation, and combined `steps` multiset equality!
  let tagLink : ℕ ⊕ Fin r → List V := fun t => match t with | Sum.inl i => lb.plink i | Sum.inr k => lb.clink k
  have hlinkU_ok : ∀ a b, (a, b) ∈ U.zip U.tail →
      (2 ≤ (linkU a b).length ∧ (linkU a b).Nodup ∧
        ∃ hne : linkU a b ≠ [], (linkU a b).head hne = lb.lbl a ∧ (linkU a b).getLast hne = lb.lbl b) ∧
      (linkInt (linkU a b)).Perm (linkInt (tagLink (tagU (a, b)))) ∧
      (↑(steps (linkU a b)) : Multiset (Sym2 V)) = ↑(steps (tagLink (tagU (a, b)))) := by
    intro a b hab
    have hm := p9_mem_zip_tail_imp_mem hab
    have ha := hUrng a hm.1; have hb := hUrng b hm.2
    have htag_in := htag_perm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨(a, b), hab, rfl⟩))
    dsimp only [linkU, tagU] at htag_in ⊢
    by_cases hP : edgeCode a b ∈ pathEdgeCodes r
    · simp only [if_pos hP] at htag_in ⊢
      have h1 := (hmem_EP_iff a b ha.1 ha.2 hb.1 hb.2).mp hP
      by_cases hle : a ≤ b
      · have hbe : b = a + 1 := by simp only [hle, ↓reduceIte] at h1; omega
        have hai : a < r := by have := mem_iota1.mp (by simpa [hle] using h1.1); omega
        obtain ⟨h2, hnd, hne, hhd, hlst⟩ := lb.hplink a ha.1 hai
        exact ⟨⟨by simp [orientP, hle, h2], by simp [orientP, hle, hnd], by simp [orientP, hle, hne],
          by simp [orientP, hle, hhd], by simp [orientP, hbe, hlst]⟩,
          by dsimp only [orientP, tagLink]; rw [if_pos hle, if_pos hle],
          by dsimp only [orientP, tagLink]; rw [if_pos hle, if_pos hle]⟩
      · have hae : a = b + 1 := by simp only [hle, ↓reduceIte] at h1; omega
        have hbi : b < r := by have := mem_iota1.mp (by simpa [hle] using h1.1); omega
        obtain ⟨h2, hnd, hne, hhd, hlst⟩ := lb.hplink b hb.1 hbi
        exact ⟨⟨by simp [orientP, hle, h2], by simp [orientP, hle, List.nodup_reverse.mpr hnd],
          by simp [orientP, hle, hne], by simp [orientP, List.head_reverse, hae, hlst],
          by simp [orientP, hle, List.getLast_reverse, hhd]⟩,
          by dsimp only [orientP, tagLink]; rw [if_neg hle, if_neg hle, linkInt_reverse]; exact List.reverse_perm _,
          by dsimp only [orientP, tagLink]; rw [if_neg hle, if_neg hle]; exact steps_reverse_multiset _⟩
    · simp only [if_neg hP] at htag_in ⊢
      have hex : ∃ k ∈ remKs, ckCode k = edgeCode a b := by
        by_contra hno
        rw [dif_neg hno] at htag_in
        simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at htag_in
        obtain ⟨i, hi, h0⟩ := htag_in
        have hi' := mem_iota1.mp hi; cases h0; omega
      simp only [dif_pos hex] at htag_in ⊢
      obtain ⟨h2, hnd, hne, hhd, hlst⟩ := lb.hclink hex.choose
      have hcode := hex.choose_spec.2
      have hqa := mem_iota1.mp (lb.hQperm.subset (show qa hex.choose ∈ lb.Qcyc from List.getElem_mem _))
      have hqb := mem_iota1.mp (lb.hQperm.subset (show qb hex.choose ∈ lb.Qcyc from List.getElem_mem _))
      rcases p9_edgeCode_inj hqa.1 (by omega) hqb.1 (by omega) ha.1 (by omega) hb.1 (by omega) hcode with
        ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · have h1' : lb.Qcyc[hex.choose.1]'(by rw [hQlen]; exact hex.choose.2) = a := h1
        have h2'' : lb.Qcyc[(hex.choose.1 + 1) % r]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)) = b := h2'
        exact ⟨⟨by dsimp only [orientC]; rw [dif_pos hex, if_pos h1]; exact h2,
          by dsimp only [orientC]; rw [dif_pos hex, if_pos h1]; exact hnd,
          by dsimp only [orientC]; rw [dif_pos hex, if_pos h1]; exact hne,
          by dsimp only [orientC]; simp only [dif_pos hex, if_pos h1]; rw [hhd, h1'],
          by dsimp only [orientC]; simp only [dif_pos hex, if_pos h1]; rw [hlst, h2'']⟩,
          by dsimp only [orientC, tagLink]; rw [dif_pos hex, if_pos h1],
          by dsimp only [orientC, tagLink]; rw [dif_pos hex, if_pos h1]⟩
      · have hne_ab : qa hex.choose ≠ a := by
          intro hqeq; have : a = b := hqeq.symm.trans h1
          have hfin : (⟨hex.choose.1, by rw [hQlen]; exact hex.choose.2⟩ : Fin lb.Qcyc.length) =
              ⟨(hex.choose.1 + 1) % r, by rw [hQlen]; exact Nat.mod_lt _ (by omega)⟩ :=
            List.nodup_iff_injective_getElem.mp hQnd (h1.trans (this.symm.trans h2'.symm))
          have hv : hex.choose.1 = (hex.choose.1 + 1) % r := congrArg Fin.val hfin
          have hk := hex.choose.2
          by_cases hlt : hex.choose.1 + 1 < r
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have : hex.choose.1 + 1 = r := by omega
            rw [this, Nat.mod_self] at hv; omega
        have h1' : lb.Qcyc[hex.choose.1]'(by rw [hQlen]; exact hex.choose.2) = b := h1
        have h2'' : lb.Qcyc[(hex.choose.1 + 1) % r]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)) = a := h2'
        exact ⟨⟨by dsimp only [orientC]; rw [dif_pos hex, if_neg hne_ab, List.length_reverse]; exact h2,
          by dsimp only [orientC]; rw [dif_pos hex, if_neg hne_ab]; exact List.nodup_reverse.mpr hnd,
          by dsimp only [orientC]; rw [dif_pos hex, if_neg hne_ab]; exact List.reverse_ne_nil_iff.mpr hne,
          by dsimp only [orientC]; simp only [dif_pos hex, if_neg hne_ab, List.head_reverse]; rw [hlst, h2''],
          by dsimp only [orientC]; simp only [dif_pos hex, if_neg hne_ab, List.getLast_reverse]; rw [hhd, h1']⟩,
          by dsimp only [orientC, tagLink]; rw [dif_pos hex, if_neg hne_ab, linkInt_reverse]; exact List.reverse_perm _,
          by dsimp only [orientC, tagLink]; rw [dif_pos hex, if_neg hne_ab]; exact steps_reverse_multiset _⟩
  have hlinkV_ok : ∀ a b, (a, b) ∈ Vw.zip Vw.tail →
      (2 ≤ (linkV a b).length ∧ (linkV a b).Nodup ∧
        ∃ hne : linkV a b ≠ [], (linkV a b).head hne = lb.lbl a ∧ (linkV a b).getLast hne = lb.lbl b) ∧
      (linkInt (linkV a b)).Perm (linkInt (tagLink (tagV (a, b)))) ∧
      (↑(steps (linkV a b)) : Multiset (Sym2 V)) = ↑(steps (tagLink (tagV (a, b)))) := by
    intro a b hab
    have hm := p9_mem_zip_tail_imp_mem hab
    have ha := hVrng a hm.1; have hb := hVrng b hm.2
    have htag_in := htag_perm.subset (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b), hab, rfl⟩))
    dsimp only [linkV, tagV] at htag_in ⊢
    by_cases hQ : edgeCode a b ∈ edgeCodes Q
    · have hex := (hmem_EQ_iff _).mp hQ
      rw [if_pos hQ, dif_pos hex]
      obtain ⟨h2, hnd, hne, hhd, hlst⟩ := lb.hclink hex.choose
      have hcode := hex.choose_spec.2
      have hqa := mem_iota1.mp (lb.hQperm.subset (show qa hex.choose ∈ lb.Qcyc from List.getElem_mem _))
      have hqb := mem_iota1.mp (lb.hQperm.subset (show qb hex.choose ∈ lb.Qcyc from List.getElem_mem _))
      rcases p9_edgeCode_inj hqa.1 (by omega) hqb.1 (by omega) ha.1 (by omega) hb.1 (by omega) hcode with
        ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · have h1' : lb.Qcyc[hex.choose.1]'(by rw [hQlen]; exact hex.choose.2) = a := h1
        have h2'' : lb.Qcyc[(hex.choose.1 + 1) % r]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)) = b := h2'
        exact ⟨⟨by dsimp only [orientC]; rw [dif_pos hex, if_pos h1]; exact h2,
          by dsimp only [orientC]; rw [dif_pos hex, if_pos h1]; exact hnd,
          by dsimp only [orientC]; rw [dif_pos hex, if_pos h1]; exact hne,
          by dsimp only [orientC]; simp only [dif_pos hex, if_pos h1]; rw [hhd, h1'],
          by dsimp only [orientC]; simp only [dif_pos hex, if_pos h1]; rw [hlst, h2'']⟩,
          by dsimp only [orientC, tagLink]; rw [dif_pos hex, if_pos h1],
          by dsimp only [orientC, tagLink]; rw [dif_pos hex, if_pos h1]⟩
      · have hne_ab : qa hex.choose ≠ a := by
          intro hqeq; have : a = b := hqeq.symm.trans h1
          have hfin : (⟨hex.choose.1, by rw [hQlen]; exact hex.choose.2⟩ : Fin lb.Qcyc.length) =
              ⟨(hex.choose.1 + 1) % r, by rw [hQlen]; exact Nat.mod_lt _ (by omega)⟩ :=
            List.nodup_iff_injective_getElem.mp hQnd (h1.trans (this.symm.trans h2'.symm))
          have hv : hex.choose.1 = (hex.choose.1 + 1) % r := congrArg Fin.val hfin
          have hk := hex.choose.2
          by_cases hlt : hex.choose.1 + 1 < r
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have : hex.choose.1 + 1 = r := by omega
            rw [this, Nat.mod_self] at hv; omega
        have h1' : lb.Qcyc[hex.choose.1]'(by rw [hQlen]; exact hex.choose.2) = b := h1
        have h2'' : lb.Qcyc[(hex.choose.1 + 1) % r]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)) = a := h2'
        exact ⟨⟨by dsimp only [orientC]; rw [dif_pos hex, if_neg hne_ab, List.length_reverse]; exact h2,
          by dsimp only [orientC]; rw [dif_pos hex, if_neg hne_ab]; exact List.nodup_reverse.mpr hnd,
          by dsimp only [orientC]; rw [dif_pos hex, if_neg hne_ab]; exact List.reverse_ne_nil_iff.mpr hne,
          by dsimp only [orientC]; simp only [dif_pos hex, if_neg hne_ab, List.head_reverse]; rw [hlst, h2''],
          by dsimp only [orientC]; simp only [dif_pos hex, if_neg hne_ab, List.getLast_reverse]; rw [hhd, h1']⟩,
          by dsimp only [orientC, tagLink]; rw [dif_pos hex, if_neg hne_ab, linkInt_reverse]; exact List.reverse_perm _,
          by dsimp only [orientC, tagLink]; rw [dif_pos hex, if_neg hne_ab]; exact steps_reverse_multiset _⟩
    · have hno : ¬ ∃ k ∈ remKs, ckCode k = edgeCode a b := fun h => hQ ((hmem_EQ_iff _).mpr h)
      rw [if_neg hQ, dif_neg hno]
      have hP : edgeCode a b ∈ pathEdgeCodes r := by
        have hcV : edgeCode a b ∈ edgeCodes Vw := by
          rw [p9_edgeCodes_eq_map_zip]; exact List.mem_map.mpr ⟨(a, b), hab, rfl⟩
        have hpos : 0 < (edgeCodes Vw).count (edgeCode a b) := List.count_pos_iff.mpr hcV
        have hce := (List.perm_iff_count.mp hUVedges) (edgeCode a b)
        simp only [List.count_append] at hce
        have h0Q : (edgeCodes Q).count (edgeCode a b) = 0 := List.count_eq_zero.mpr hQ
        exact List.count_pos_iff.mp (by omega)
      have h1 := (hmem_EP_iff a b ha.1 ha.2 hb.1 hb.2).mp hP
      by_cases hle : a ≤ b
      · have hbe : b = a + 1 := by simp only [hle, ↓reduceIte] at h1; omega
        have hai : a < r := by have := mem_iota1.mp (by simpa [hle] using h1.1); omega
        obtain ⟨h2, hnd, hne, hhd, hlst⟩ := lb.hplink a ha.1 hai
        exact ⟨⟨by simp [orientP, hle, h2], by simp [orientP, hle, hnd], by simp [orientP, hle, hne],
          by simp [orientP, hle, hhd], by simp [orientP, hbe, hlst]⟩,
          by dsimp only [orientP, tagLink]; rw [if_pos hle, if_pos hle],
          by dsimp only [orientP, tagLink]; rw [if_pos hle, if_pos hle]⟩
      · have hae : a = b + 1 := by simp only [hle, ↓reduceIte] at h1; omega
        have hbi : b < r := by have := mem_iota1.mp (by simpa [hle] using h1.1); omega
        obtain ⟨h2, hnd, hne, hhd, hlst⟩ := lb.hplink b hb.1 hbi
        exact ⟨⟨by simp [orientP, hle, h2], by simp [orientP, hle, List.nodup_reverse.mpr hnd],
          by simp [orientP, hle, hne], by simp [orientP, List.head_reverse, hae, hlst],
          by simp [orientP, hle, List.getLast_reverse, hhd]⟩,
          by dsimp only [orientP, tagLink]; rw [if_neg hle, if_neg hle, linkInt_reverse]; exact List.reverse_perm _,
          by dsimp only [orientP, tagLink]; rw [if_neg hle, if_neg hle]; exact steps_reverse_multiset _⟩
  -- Split `List.finRange r` at `k0` so `k0`'s interior & steps are separated from `remKs`!
  have hk0_split : (List.finRange r).Perm (k0 :: remKs) := by
    have h1 := p9_perm_filter_not (List.finRange r) (fun k : Fin r => k == k0)
    have hf1 : (List.finRange r).filter (fun k : Fin r => k == k0) = [k0] := by
      have hnd := List.Nodup.filter (fun k : Fin r => k == k0) (List.nodup_finRange r)
      have hmem : k0 ∈ (List.finRange r).filter (fun k : Fin r => k == k0) :=
        List.mem_filter.mpr ⟨List.mem_finRange k0, by simp⟩
      have hall : ∀ x ∈ (List.finRange r).filter (fun k : Fin r => k == k0), x = k0 := fun x hx =>
        by simpa using (List.mem_filter.mp hx).2
      cases hls : (List.finRange r).filter (fun k : Fin r => k == k0) with
      | nil => rw [hls] at hmem; cases hmem
      | cons u t =>
        have hu : u = k0 := hall u (by rw [hls]; simp)
        subst u
        cases t with
        | nil => rfl
        | cons v _ =>
          have hv : v = k0 := hall v (by rw [hls]; simp)
          rw [hls, hv] at hnd; simp at hnd
    have hf2 : (List.finRange r).filter (fun k : Fin r => !(k == k0)) = remKs := by
      dsimp only [remKs]
      refine List.filter_congr fun k _ => by simp [bne]
    rw [hf1, hf2] at h1; exact h1.symm
  -- Combined interiors permutation: `(U interiors ++ V interiors) ~ (plink interiors ++ remKs interiors)`.
  have hUV_int_perm :
      (((U.zip U.tail).flatMap fun ab => linkInt (linkU ab.1 ab.2)) ++
       ((Vw.zip Vw.tail).flatMap fun ab => linkInt (linkV ab.1 ab.2))).Perm
      (((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
       (remKs.flatMap fun k => linkInt (lb.clink k))) := by
    have h1 : ((U.zip U.tail).flatMap fun ab => linkInt (linkU ab.1 ab.2)).Perm
        (((U.zip U.tail).map tagU).flatMap fun t => linkInt (tagLink t)) := by
      rw [List.flatMap_map]; exact p9_list_perm_flatMap_congr _ _ _ fun ab hab => (hlinkU_ok ab.1 ab.2 hab).2.1
    have h2 : ((Vw.zip Vw.tail).flatMap fun ab => linkInt (linkV ab.1 ab.2)).Perm
        (((Vw.zip Vw.tail).map tagV).flatMap fun t => linkInt (tagLink t)) := by
      rw [List.flatMap_map]; exact p9_list_perm_flatMap_congr _ _ _ fun ab hab => (hlinkV_ok ab.1 ab.2 hab).2.1
    refine (h1.append h2).trans ?_
    rw [← List.flatMap_append]
    refine (p9_list_perm_flatMap htag_perm fun t => linkInt (tagLink t)).trans ?_
    rw [List.flatMap_append, List.flatMap_map, List.flatMap_map]
  -- Combined steps equality!
  have hUV_steps_eq :
      (↑((U.zip U.tail).flatMap fun ab => steps (linkU ab.1 ab.2)) : Multiset (Sym2 V)) +
      ↑((Vw.zip Vw.tail).flatMap fun ab => steps (linkV ab.1 ab.2)) =
      ↑((iota1 (r - 1)).flatMap fun i => steps (lb.plink i)) +
      ↑(remKs.flatMap fun k => steps (lb.clink k)) := by
    have h1 : (↑((U.zip U.tail).flatMap fun ab => steps (linkU ab.1 ab.2)) : Multiset (Sym2 V)) =
        ↑(((U.zip U.tail).map tagU).flatMap fun t => steps (tagLink t)) := by
      rw [List.flatMap_map]; exact p9_multiset_flatMap_congr _ _ _ fun ab hab => (hlinkU_ok ab.1 ab.2 hab).2.2
    have h2 : (↑((Vw.zip Vw.tail).flatMap fun ab => steps (linkV ab.1 ab.2)) : Multiset (Sym2 V)) =
        ↑(((Vw.zip Vw.tail).map tagV).flatMap fun t => steps (tagLink t)) := by
      rw [List.flatMap_map]; exact p9_multiset_flatMap_congr _ _ _ fun ab hab => (hlinkV_ok ab.1 ab.2 hab).2.2
    rw [h1, h2, Multiset.coe_add, ← List.flatMap_append,
      Multiset.coe_eq_coe.mpr (p9_list_perm_flatMap htag_perm fun t => steps (tagLink t)),
      List.flatMap_append, List.flatMap_map, List.flatMap_map, ← Multiset.coe_add]
  -- Overall `Nodup` of `(Ltail.dropLast ++ Rtail.tail ++ linkInt(clink k0) ++ U_int ++ V_int)`.
  have hAllInt_perm :
      (lb.Ltail.dropLast ++ lb.Rtail.tail ++ linkInt (lb.clink k0) ++
        ((U.zip U.tail).flatMap fun ab => linkInt (linkU ab.1 ab.2)) ++
        ((Vw.zip Vw.tail).flatMap fun ab => linkInt (linkV ab.1 ab.2))).Perm
      (lb.Ltail.dropLast ++ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
        ((List.finRange r).flatMap fun k => linkInt (lb.clink k)) ++ lb.Rtail.tail) := by
    have hck_split : ((List.finRange r).flatMap fun k => linkInt (lb.clink k)).Perm
        (linkInt (lb.clink k0) ++ remKs.flatMap fun k => linkInt (lb.clink k)) := by
      simpa [List.flatMap_cons] using p9_list_perm_flatMap hk0_split (fun k => linkInt (lb.clink k))
    have h1 : (lb.Ltail.dropLast ++ lb.Rtail.tail ++ linkInt (lb.clink k0) ++
        (((U.zip U.tail).flatMap fun ab => linkInt (linkU ab.1 ab.2)) ++
         ((Vw.zip Vw.tail).flatMap fun ab => linkInt (linkV ab.1 ab.2)))).Perm
        (lb.Ltail.dropLast ++ lb.Rtail.tail ++ linkInt (lb.clink k0) ++
        (((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
         (remKs.flatMap fun k => linkInt (lb.clink k)))) :=
      List.Perm.append_left _ hUV_int_perm
    have h2 : (lb.Ltail.dropLast ++ lb.Rtail.tail ++ linkInt (lb.clink k0) ++
        (((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
         (remKs.flatMap fun k => linkInt (lb.clink k)))).Perm
        (lb.Ltail.dropLast ++ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
         (linkInt (lb.clink k0) ++ remKs.flatMap fun k => linkInt (lb.clink k)) ++ lb.Rtail.tail) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left lb.Ltail.dropLast ?_
      set R := lb.Rtail.tail
      set K := linkInt (lb.clink k0)
      set P1 := (iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)
      set C1 := remKs.flatMap fun k => linkInt (lb.clink k)
      have ha : (R ++ (K ++ (P1 ++ C1))).Perm ((K ++ (P1 ++ C1)) ++ R) := List.perm_append_comm
      have hb : ((K ++ (P1 ++ C1)) ++ R).Perm ((P1 ++ (K ++ C1)) ++ R) := by
        refine List.Perm.append_right R ?_
        rw [← List.append_assoc K P1 C1, ← List.append_assoc P1 K C1]
        exact List.perm_append_comm.append_right C1
      simpa [List.append_assoc] using ha.trans hb
    have h3 : (lb.Ltail.dropLast ++ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
        (linkInt (lb.clink k0) ++ remKs.flatMap fun k => linkInt (lb.clink k)) ++ lb.Rtail.tail).Perm
        (lb.Ltail.dropLast ++ ((iota1 (r - 1)).flatMap fun i => linkInt (lb.plink i)) ++
        ((List.finRange r).flatMap fun k => linkInt (lb.clink k)) ++ lb.Rtail.tail) :=
      (List.Perm.append_left _ hck_split.symm).append_right _
    simpa [List.append_assoc] using h1.trans (h2.trans h3)
  have hAllInt_nd : (lb.Ltail.dropLast ++ lb.Rtail.tail ++ linkInt (lb.clink k0) ++
        ((U.zip U.tail).flatMap fun ab => linkInt (linkU ab.1 ab.2)) ++
        ((Vw.zip Vw.tail).flatMap fun ab => linkInt (linkV ab.1 ab.2))).Nodup :=
    hAllInt_perm.nodup_iff.mpr lb.hIntNd
  have hAllInt_off : ∀ x, x ∈ lb.Ltail.dropLast ++ lb.Rtail.tail ++ linkInt (lb.clink k0) ++
        ((U.zip U.tail).flatMap fun ab => linkInt (linkU ab.1 ab.2)) ++
        ((Vw.zip Vw.tail).flatMap fun ab => linkInt (linkV ab.1 ab.2)) →
        ∀ i, 1 ≤ i → i ≤ r → x ≠ lb.lbl i := fun x hx =>
    lb.hIntOff x (hAllInt_perm.subset hx)
  -- Expand `U` and `Vw` via `expandChain_props`!
  have hUne : U ≠ [] := by intro h0; rw [h0] at hUhd; cases hUhd
  have hVne : Vw ≠ [] := by intro h0; rw [h0] at hVhd; cases hVhd
  have hUhd_val : U.head hUne = 1 := by
    have := List.head?_eq_some_head hUne; rw [hUhd] at this; exact (Option.some.inj this).symm
  have hVhd_val : Vw.head hVne = r := by
    have := List.head?_eq_some_head hVne; rw [hVhd] at this; exact (Option.some.inj this).symm
  have hnd1 := List.nodup_append.mp hAllInt_nd
  have hnd2 := List.nodup_append.mp hnd1.1
  have hnd3 := List.nodup_append.mp hnd2.1
  have hnd4 := List.nodup_append.mp hnd3.1
  obtain ⟨hUc_ne, hUc_hd, hUc_lst, hUc_nd, hUc_mem, hUc_steps⟩ :=
    expandChain_props lb.lbl_inj U hUne hUnd hUrng
      (fun a b hab => (hlinkU_ok a b hab).1) hnd2.2.1
      (fun x hx => hAllInt_off x (by simp [hx]))
  obtain ⟨hVc_ne, hVc_hd, hVc_lst, hVc_nd, hVc_mem, hVc_steps⟩ :=
    expandChain_props lb.lbl_inj Vw hVne hVnd hVrng
      (fun a b hab => (hlinkV_ok a b hab).1) hnd1.2.1
      (fun x hx => hAllInt_off x (by simp [hx]))
  rw [hUhd_val] at hUc_hd
  rw [hVhd_val] at hVc_hd
  -- Split the long cut link `D = lb.clink k0` (`lbl a0 -> x0 -> ... -> lbl b0`) into `Da = [lbl a0, x0]`
  -- and `Db = (x0 :: R0).reverse` (from `lbl b0` to `x0`)!
  obtain ⟨hD2, hDnd, hDne, hDhd, hDlst⟩ := lb.hclink k0
  obtain ⟨x0, R0, hDeq, hx0_int, hR0_ne, hR0_lst⟩ := link_len_ge3_exists_int hDne hDhd hDlst hlong
  let Da : List V := [lb.lbl (qa k0), x0]
  let Db : List V := (x0 :: R0).reverse
  have hDa_ne : Da ≠ [] := List.cons_ne_nil _ _
  have hDb_ne : Db ≠ [] := by simp [Db]
  have hDa_hd : Da.head hDa_ne = lb.lbl (qa k0) := rfl
  have hDb_hd : Db.head hDb_ne = lb.lbl (qb k0) := by
    dsimp only [Db]; rw [List.head_reverse]; exact hR0_lst
  have hDa_nd : Da.Nodup := by
    have h1 := List.nodup_cons.mp (hDeq ▸ hDnd)
    exact List.nodup_cons.mpr ⟨fun h => h1.1 (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self),
      List.nodup_singleton x0⟩
  have hDb_nd : Db.Nodup := List.nodup_reverse.mpr (List.nodup_cons.mp (hDeq ▸ hDnd)).2
  have hD_steps : (↑(steps Da) : Multiset (Sym2 V)) + ↑(steps Db) = ↑(steps (lb.clink k0)) := by
    rw [hDeq]
    simp only [Da, Db, steps_reverse_multiset, steps_cons_cons, steps_singleton,
      ← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add, Multiset.zero_add]
    rfl
  have hDb_mem_sub : ∀ y ∈ Db, y = lb.lbl (qb k0) ∨ y ∈ linkInt (lb.clink k0) := by
    intro y hy
    have hy' : y ∈ x0 :: R0 := List.mem_reverse.mp hy
    have hsp : x0 :: R0 = (x0 :: R0).dropLast ++ [lb.lbl (qb k0)] := by
      simpa [hR0_lst] using (List.dropLast_append_getLast (List.cons_ne_nil x0 R0)).symm
    rw [hsp] at hy'
    rcases List.mem_append.mp hy' with h1 | h2
    · exact Or.inr (by simp [linkInt, hDeq, h1])
    · exact Or.inl (List.mem_singleton.mp h2)
  -- Determine which of `U.getLast`, `Vw.getLast` equals `qa k0` vs `qb k0`!
  have hUV_end_pairs :
      (U.getLast hUne = qa k0 ∧ Vw.getLast hVne = qb k0) ∨
      (U.getLast hUne = qb k0 ∧ Vw.getLast hVne = qa k0) := by
    have hUlst_opt := List.getLast?_eq_some_getLast hUne
    have hVlst_opt := List.getLast?_eq_some_getLast hVne
    rcases hQends with ⟨hQh, hQl⟩ | ⟨hQh, hQl⟩ <;> rcases hUVends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨Option.some.inj (hUlst_opt.symm.trans (h1.trans hQh)),
        Option.some.inj (hVlst_opt.symm.trans (h2.trans hQl))⟩
    · right; exact ⟨Option.some.inj (hUlst_opt.symm.trans (h1.trans hQl)),
        Option.some.inj (hVlst_opt.symm.trans (h2.trans hQh))⟩
    · right; exact ⟨Option.some.inj (hUlst_opt.symm.trans (h1.trans hQh)),
        Option.some.inj (hVlst_opt.symm.trans (h2.trans hQl))⟩
    · left; exact ⟨Option.some.inj (hUlst_opt.symm.trans (h1.trans hQl)),
        Option.some.inj (hVlst_opt.symm.trans (h2.trans hQh))⟩
  -- Helper to assemble one final path `Tail ++ Core.tail ++ Half.tail`!
  have hassemble : ∀ (Tail Core Half : List V) (vStart vEnd : V) (CoreInt : List V)
      (hTne : Tail ≠ []) (hCne : Core ≠ []) (hHne : Half ≠ [])
      (hTlst : Tail.getLast hTne = vStart) (hChd : Core.head hCne = vStart)
      (hClst : Core.getLast hCne = vEnd) (hHhd : Half.head hHne = vEnd)
      (hTnd : Tail.Nodup) (hCnd : Core.Nodup) (hHnd : Half.Nodup) (hH2 : 2 ≤ Half.length)
      (hTsub : ∀ y ∈ Tail, y = vStart ∨ y ∈ lb.Ltail.dropLast ∨ y ∈ lb.Rtail.tail)
      (hCsub : ∀ y ∈ Core, (∃ i, 1 ≤ i ∧ i ≤ r ∧ y = lb.lbl i) ∨ y ∈ CoreInt)
      (hHsub : ∀ y ∈ Half, y = vEnd ∨ y ∈ linkInt (lb.clink k0))
      (hCoreInt_disj_T : ∀ y, y ∈ CoreInt → y ∉ lb.Ltail.dropLast ∧ y ∉ lb.Rtail.tail)
      (hCoreInt_disj_D : ∀ y, y ∈ CoreInt → y ∉ linkInt (lb.clink k0)),
      let Pout := (Tail ++ Core.tail) ++ Half.tail
      2 ≤ Pout.length ∧ Pout.Nodup ∧
      (↑(steps Pout) : Multiset (Sym2 V)) = ↑(steps Tail) + ↑(steps Core) + ↑(steps Half) := by
    intro Tail Core Half vStart vEnd CoreInt hTne hCne hHne hTlst hChd hClst hHhd
      hTnd hCnd hHnd hH2 hTsub hCsub hHsub hdisjT hdisjD
    have hTC_ne : Tail ++ Core.tail ≠ [] := List.append_ne_nil_of_left_ne_nil hTne _
    have hTC_nd : (Tail ++ Core.tail).Nodup := by
      apply p9_nodup_append_tail hTne hCne hTlst hChd hTnd hCnd
      intro y hyT hyC
      rcases hTsub y hyT with rfl | hyL | hyR
      · rfl
      · rcases hCsub y hyC with ⟨i, hi1, hir, rfl⟩ | hyI
        · exact (hAllInt_off _ (by simp [hyL]) i hi1 hir rfl).elim
        · exact ((hdisjT y hyI).1 hyL).elim
      · rcases hCsub y hyC with ⟨i, hi1, hir, rfl⟩ | hyI
        · exact (hAllInt_off _ (by simp [hyR]) i hi1 hir rfl).elim
        · exact ((hdisjT y hyI).2 hyR).elim
    have hTC_lst : (Tail ++ Core.tail).getLast hTC_ne = vEnd := by
      have ht1 := List.getLast?_eq_some_getLast hTC_ne
      have ht2 := List.getLast?_eq_some_getLast hCne
      rw [hClst] at ht2
      by_cases hct : Core.tail = []
      · have h1 : Core = [vStart] := by
          have hsp := (List.cons_head_tail hCne).symm
          rw [hChd, hct] at hsp; exact hsp
        have hv : vStart = vEnd := by rw [h1] at ht2; exact Option.some.inj ht2
        have htT := List.getLast?_eq_some_getLast hTne
        rw [hTlst] at htT
        have hq : (Tail ++ Core.tail).getLast? = Tail.getLast? := by rw [hct, List.append_nil]
        exact (Option.some.inj (ht1.symm.trans (hq.trans htT))).trans hv
      · have h1 : (Tail ++ Core.tail).getLast? = Core.tail.getLast? :=
          List.getLast?_append_of_ne_nil _ hct
        have h2 : Core.tail.getLast? = Core.getLast? := by
          have hsp := (List.cons_head_tail hCne).symm
          have htl : (Core.head hCne :: Core.tail).getLast? = Core.tail.getLast? := by
            cases htc : Core.tail with
            | nil => exact (hct htc).elim
            | cons _ _ => exact List.getLast?_cons_cons
          exact htl.symm.trans (congrArg List.getLast? hsp.symm)
        exact Option.some.inj (ht1.symm.trans (h1.trans (h2.trans ht2)))
    have hPout_nd : ((Tail ++ Core.tail) ++ Half.tail).Nodup := by
      apply p9_nodup_append_tail hTC_ne hHne hTC_lst hHhd hTC_nd hHnd
      intro y hyTC hyH
      rcases hHsub y hyH with rfl | hyD
      · rfl
      · rcases (p9_mem_append_tail hTne hCne hTlst hChd y).mp hyTC with hyT | hyC
        · rcases hTsub y hyT with rfl | hyL | hyR
          · rcases hCsub y (hChd ▸ List.head_mem hCne) with ⟨i, hi1, hir, rfl⟩ | hyI
            · exact (hAllInt_off _ (by simp [hyD]) i hi1 hir rfl).elim
            · exact (hdisjD y hyI hyD).elim
          · exact (hnd3.2.2 y (by simp [hyL]) y hyD rfl).elim
          · exact (hnd3.2.2 y (by simp [hyR]) y hyD rfl).elim
        · rcases hCsub y hyC with ⟨i, hi1, hir, rfl⟩ | hyI
          · exact (hAllInt_off _ (by simp [hyD]) i hi1 hir rfl).elim
          · exact (hdisjD y hyI hyD).elim
    have hPout_len : 2 ≤ ((Tail ++ Core.tail) ++ Half.tail).length := by
      have h1 : 1 ≤ (Tail ++ Core.tail).length := List.length_pos_of_ne_nil hTC_ne
      have h2 : 1 ≤ Half.tail.length := by rw [List.length_tail]; omega
      rw [List.length_append]; omega
    have hPout_steps : (↑(steps ((Tail ++ Core.tail) ++ Half.tail)) : Multiset (Sym2 V)) =
        ↑(steps Tail) + ↑(steps Core) + ↑(steps Half) := by
      rw [p9_steps_append_of_end hTC_ne hHne hTC_lst hHhd,
        p9_steps_append_of_end hTne hCne hTlst hChd]
      simp only [← Multiset.coe_add]
    exact ⟨hPout_len, hPout_nd, hPout_steps⟩
  -- Check `Tail` sub-membership for `Ltail` and `Rtail.reverse`.
  have hLsub : ∀ y ∈ lb.Ltail, y = lb.lbl 1 ∨ y ∈ lb.Ltail.dropLast ∨ y ∈ lb.Rtail.tail := fun y hy => by
    have hsp : lb.Ltail = lb.Ltail.dropLast ++ [lb.lbl 1] := by
      simpa [lb.hLlast] using (List.dropLast_append_getLast lb.hLne).symm
    rw [hsp] at hy
    rcases List.mem_append.mp hy with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inl (List.mem_singleton.mp h2)
  have hRsub : ∀ y ∈ lb.Rtail.reverse, y = lb.lbl r ∨ y ∈ lb.Ltail.dropLast ∨ y ∈ lb.Rtail.tail := fun y hy => by
    have hy' : y ∈ lb.Rtail := List.mem_reverse.mp hy
    cases hRt : lb.Rtail with
    | nil => exact (lb.hRne hRt).elim
    | cons u s =>
      have hur : u = lb.lbl r := by
        have := List.head?_eq_some_head lb.hRne
        rw [lb.hRhd, hRt] at this; exact Option.some.inj this
      subst hur; rw [hRt] at hy'
      rcases List.mem_cons.mp hy' with rfl | hxs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hxs)
  have hRrev_ne : lb.Rtail.reverse ≠ [] := by simpa using lb.hRne
  have hRrev_lst : lb.Rtail.reverse.getLast hRrev_ne = lb.lbl r := by
    simpa [List.getLast_reverse] using lb.hRhd
  have hU_sub : ∀ y ∈ expandChain lb.lbl linkU U, (∃ i, 1 ≤ i ∧ i ≤ r ∧ y = lb.lbl i) ∨
      y ∈ ((U.zip U.tail).flatMap fun ab => linkInt (linkU ab.1 ab.2)) := fun y hy => by
    rcases (hUc_mem y).mp hy with ⟨i, hi, rfl⟩ | h2
    · exact Or.inl ⟨i, (hUrng i hi).1, (hUrng i hi).2, rfl⟩
    · exact Or.inr h2
  have hV_sub : ∀ y ∈ expandChain lb.lbl linkV Vw, (∃ i, 1 ≤ i ∧ i ≤ r ∧ y = lb.lbl i) ∨
      y ∈ ((Vw.zip Vw.tail).flatMap fun ab => linkInt (linkV ab.1 ab.2)) := fun y hy => by
    rcases (hVc_mem y).mp hy with ⟨i, hi, rfl⟩ | h2
    · exact Or.inl ⟨i, (hVrng i hi).1, (hVrng i hi).2, rfl⟩
    · exact Or.inr h2
  have hU_disjT : ∀ y, y ∈ ((U.zip U.tail).flatMap fun ab => linkInt (linkU ab.1 ab.2)) →
      y ∉ lb.Ltail.dropLast ∧ y ∉ lb.Rtail.tail := fun y hy =>
    ⟨fun hL => hnd2.2.2 y (by simp [hL]) y hy rfl, fun hR => hnd2.2.2 y (by simp [hR]) y hy rfl⟩
  have hU_disjD : ∀ y, y ∈ ((U.zip U.tail).flatMap fun ab => linkInt (linkU ab.1 ab.2)) →
      y ∉ linkInt (lb.clink k0) := fun y hy hD => hnd2.2.2 y (by simp [hD]) y hy rfl
  have hV_disjT : ∀ y, y ∈ ((Vw.zip Vw.tail).flatMap fun ab => linkInt (linkV ab.1 ab.2)) →
      y ∉ lb.Ltail.dropLast ∧ y ∉ lb.Rtail.tail := fun y hy =>
    ⟨fun hL => hnd1.2.2 y (by simp [hL]) y hy rfl, fun hR => hnd1.2.2 y (by simp [hR]) y hy rfl⟩
  have hV_disjD : ∀ y, y ∈ ((Vw.zip Vw.tail).flatMap fun ab => linkInt (linkV ab.1 ab.2)) →
      y ∉ linkInt (lb.clink k0) := fun y hy hD => hnd1.2.2 y (by simp [hD]) y hy rfl
  have hDa_sub : ∀ y ∈ Da, y = lb.lbl (qa k0) ∨ y ∈ linkInt (lb.clink k0) := fun y hy => by
    simp only [Da, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hx0_int
  have hDb_len2 : 2 ≤ Db.length := by
    cases R0 with
    | nil => exact (hR0_ne rfl).elim
    | cons _ _ => simp [Db]
  have hbag_total : (↑(steps lb.Ltail) : Multiset (Sym2 V)) + ↑(steps (expandChain lb.lbl linkU U)) +
      ↑(steps lb.Rtail.reverse) + ↑(steps (expandChain lb.lbl linkV Vw)) +
      (↑(steps Da) + ↑(steps Db)) = B := by
    rw [steps_reverse_multiset, hUc_steps, hVc_steps, hD_steps]
    have hck_steps : (↑((List.finRange r).flatMap fun k => steps (lb.clink k)) : Multiset (Sym2 V)) =
        ↑(steps (lb.clink k0)) + ↑(remKs.flatMap fun k => steps (lb.clink k)) := by
      simpa [List.flatMap_cons, ← Multiset.coe_add] using
        Multiset.coe_eq_coe.mpr (p9_list_perm_flatMap hk0_split fun k => steps (lb.clink k))
    refine Eq.trans ?_ lb.hBag
    rw [hck_steps]
    have hcomb : (↑((U.zip U.tail).flatMap fun ab => steps (linkU ab.1 ab.2)) : Multiset (Sym2 V)) +
        ↑((Vw.zip Vw.tail).flatMap fun ab => steps (linkV ab.1 ab.2)) =
        ↑((iota1 (r - 1)).flatMap fun i => steps (lb.plink i)) +
        ↑(remKs.flatMap fun k => steps (lb.clink k)) := hUV_steps_eq
    have hrear : (↑(steps lb.Ltail) : Multiset (Sym2 V)) +
        ↑((U.zip U.tail).flatMap fun ab => steps (linkU ab.1 ab.2)) + ↑(steps lb.Rtail) +
        ↑((Vw.zip Vw.tail).flatMap fun ab => steps (linkV ab.1 ab.2)) + ↑(steps (lb.clink k0)) =
        ↑(steps lb.Ltail) +
        (↑((U.zip U.tail).flatMap fun ab => steps (linkU ab.1 ab.2)) +
         ↑((Vw.zip Vw.tail).flatMap fun ab => steps (linkV ab.1 ab.2))) +
        ↑(steps (lb.clink k0)) + ↑(steps lb.Rtail) := by ac_rfl
    rw [hrear, hcomb]; ac_rfl
  rcases hUV_end_pairs with ⟨hUa, hVb⟩ | ⟨hUb, hVa⟩
  · obtain ⟨hl1, hndP1, hst1⟩ := hassemble lb.Ltail _ Da (lb.lbl 1) (lb.lbl (qa k0)) _
      lb.hLne hUc_ne hDa_ne lb.hLlast hUc_hd (by simpa [hUa] using hUc_lst) hDa_hd
      lb.hLnd hUc_nd hDa_nd (by simp [Da]) hLsub hU_sub hDa_sub hU_disjT hU_disjD
    obtain ⟨hl2, hndP2, hst2⟩ := hassemble lb.Rtail.reverse _ Db (lb.lbl r) (lb.lbl (qb k0)) _
      hRrev_ne hVc_ne hDb_ne hRrev_lst hVc_hd (by simpa [hVb] using hVc_lst) hDb_hd
      (List.nodup_reverse.mpr lb.hRnd) hVc_nd hDb_nd hDb_len2 hRsub hV_sub hDb_mem_sub hV_disjT hV_disjD
    refine ⟨[(lb.Ltail ++ (expandChain lb.lbl linkU U).tail) ++ Da.tail,
             (lb.Rtail.reverse ++ (expandChain lb.lbl linkV Vw).tail) ++ Db.tail], by simp, ?_, ?_⟩
    · intro q hq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl; exact ⟨hl1, hndP1⟩; exact ⟨hl2, hndP2⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add, hst1, hst2]
      refine Eq.trans ?_ hbag_total; ac_rfl
  · obtain ⟨hl1, hndP1, hst1⟩ := hassemble lb.Ltail _ Db (lb.lbl 1) (lb.lbl (qb k0)) _
      lb.hLne hUc_ne hDb_ne lb.hLlast hUc_hd (by simpa [hUb] using hUc_lst) hDb_hd
      lb.hLnd hUc_nd hDb_nd hDb_len2 hLsub hU_sub hDb_mem_sub hU_disjT hU_disjD
    obtain ⟨hl2, hndP2, hst2⟩ := hassemble lb.Rtail.reverse _ Da (lb.lbl r) (lb.lbl (qa k0)) _
      hRrev_ne hVc_ne hDa_ne hRrev_lst hVc_hd (by simpa [hVa] using hVc_lst) hDa_hd
      (List.nodup_reverse.mpr lb.hRnd) hVc_nd hDa_nd (by simp [Da]) hRsub hV_sub hDa_sub hV_disjT hV_disjD
    refine ⟨[(lb.Ltail ++ (expandChain lb.lbl linkU U).tail) ++ Db.tail,
             (lb.Rtail.reverse ++ (expandChain lb.lbl linkV Vw).tail) ++ Da.tail], by simp, ?_, ?_⟩
    · intro q hq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl; exact ⟨hl1, hndP1⟩; exact ⟨hl2, hndP2⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add, hst1, hst2]
      refine Eq.trans ?_ hbag_total; ac_rfl

/-- Build a `LinkBundle V r (bag P [C])` from `Patch P [C]` when `3 <= r <= 8` and `C` has a vertex off `P`. -/
private lemma mk_link_bundle {P C : List V} (hpatch : Patch P [C])
    (hr3 : 3 ≤ (P.filter fun v => decide (v ∈ C)).length)
    (hr8 : (P.filter fun v => decide (v ∈ C)).length ≤ 8)
    (hout : ∃ w ∈ C, w ∉ P) :
    let K := P.filter fun v => decide (v ∈ C)
    ∃ lb : LinkBundle V K.length (bag P [C]),
      (∀ (i : ℕ) (hi1 : 1 ≤ i) (hir : i ≤ K.length), lb.lbl i = K[i - 1]'(by omega)) ∧
      (∀ i, 1 ≤ i → i < K.length → (P.length = K.length → (lb.plink i).length = 2)) ∧
      (∃ k : Fin K.length, 3 ≤ (lb.clink k).length) ∧
      (∀ k : Fin K.length, ∀ e ∈ steps (lb.clink k), e ∈ cycleSteps C) ∧
      (∀ k : Fin K.length, ∀ x ∈ linkInt (lb.clink k), x ∉ P) := by
  intro K
  change 3 ≤ K.length at hr3
  change K.length ≤ 8 at hr8
  have hKne : K ≠ [] := by intro h0; rw [h0] at hr3; simp at hr3
  have hKnd : K.Nodup := List.Nodup.filter _ hpatch.2.1
  have hK_cls : P.filter (fun v => @decide (v ∈ C) (Classical.propDecidable _)) = K :=
    List.filter_congr fun v _ => by by_cases hv : v ∈ C <;> simp [hv]
  obtain ⟨Ltail, Rtail, psegs, ⟨hLne, _, hLlast, hLnoC⟩, ⟨hRne, hRhd, _, hRnoC⟩,
    hLnd, hRnd, hpsegs_len, hpsegs, hPflat_nd, hPmem, hPsteps⟩ :=
    split_list_at_contacts (· ∈ C) P hpatch.2.1 (by rwa [hK_cls])
  simp only [hK_cls] at hLlast hRhd hpsegs_len hpsegs hPmem
  -- Rotate `C` to start at `v0 = K[0] ∈ C`!
  have hC := hpatch.2.2.1.1 C List.mem_cons_self
  have hv0_in_K : K[0]'(by omega) ∈ K := List.getElem_mem (by omega)
  have hv0_in_C : K[0]'(by omega) ∈ C := of_decide_eq_true (List.mem_filter.mp hv0_in_K).2
  have hv0_in_P : K[0]'(by omega) ∈ P := (List.mem_filter.mp hv0_in_K).1
  obtain ⟨C', yC, zC, RC, hC'eq, hC'len, hC'nd, hC'mem, hC'bag⟩ :=
    cycle_rotate_to_head hC.1 hC.2 hv0_in_C
  let KC := C'.filter fun v => decide (v ∈ P)
  have hKC_ne : KC ≠ [] := by
    intro h0
    have hmem : K[0]'(by omega) ∈ KC :=
      List.mem_filter.mpr ⟨by rw [hC'eq]; simp, decide_eq_true hv0_in_P⟩
    rw [h0] at hmem; cases hmem
  have hKC_cls : C'.filter (fun v => @decide (v ∈ P) (Classical.propDecidable _)) = KC :=
    List.filter_congr fun v _ => by by_cases hv : v ∈ P <;> simp [hv]
  obtain ⟨LC, RC_tail, csegs, ⟨hLCne, hLChd, hLClast, hLCnoP⟩, ⟨hRCne, hRChd, hRClast, hRCnoP⟩,
    hLCnd, hRCnd, hcsegs_len, hcsegs, hCflat_nd, hCmem, hCsteps⟩ :=
    split_list_at_contacts (· ∈ P) C' hC'nd (by rwa [hKC_cls])
  simp only [hKC_cls] at hLClast hRChd hcsegs_len hcsegs hCmem
  have hKC_perm_K : KC.Perm K := by
    have hKCnd : KC.Nodup := List.Nodup.filter _ hC'nd
    rw [List.perm_iff_count]; intro x
    by_cases hx : x ∈ K
    · have hxf := List.mem_filter.mp hx
      have hxKC : x ∈ KC := List.mem_filter.mpr ⟨(hC'mem x).mpr (of_decide_eq_true hxf.2), decide_eq_true hxf.1⟩
      rw [le_antisymm (List.nodup_iff_count_le_one.mp hKCnd x) (List.count_pos_iff.mpr hxKC),
          le_antisymm (List.nodup_iff_count_le_one.mp hKnd x) (List.count_pos_iff.mpr hx)]
    · have hxKC : x ∉ KC := fun h => by
        have hf := List.mem_filter.mp h
        exact hx (List.mem_filter.mpr ⟨of_decide_eq_true hf.2, decide_eq_true ((hC'mem x).mp hf.1)⟩)
      rw [List.count_eq_zero.mpr hxKC, List.count_eq_zero.mpr hx]
  have hKClen : KC.length = K.length := hKC_perm_K.length_eq
  have hLC_eq : LC = [K[0]'(by omega)] := by
    have hKChd : KC.head hKC_ne = K[0]'(by omega) := by
      have : KC = K[0]'(by omega) :: (yC :: RC ++ [zC]).filter (fun v => decide (v ∈ P)) := by
        simp [KC, hC'eq, List.filter_cons, hv0_in_P]
      simp [this]
    have hsp := (List.dropLast_append_getLast hLCne).symm
    have hdl_nil : LC.dropLast = [] := by
      cases hdl : LC.dropLast with
      | nil => rfl
      | cons u _ =>
        have hhd1 : LC.head hLCne = u := by
          have hq : LC.head? = some u := by rw [hsp, hdl]; simp
          exact Option.some.inj ((List.head?_eq_some_head hLCne).symm.trans hq)
        have hhd2 : LC.head hLCne = K[0]'(by omega) := by
          have hq : C'.head? = some (K[0]'(by omega)) := by
            rw [show C'.head? = (K[0]'(by omega) :: yC :: RC ++ [zC]).head? from congrArg List.head? hC'eq]; rfl
          exact hLChd.trans (Option.some.inj ((List.head?_eq_some_head (show C' ≠ [] by rw [hC'eq]; simp)).symm.trans hq))
        exact (hLCnoP u (by rw [hdl]; simp) (hhd1.symm.trans hhd2 ▸ hv0_in_P)).elim
    rw [hdl_nil, List.nil_append, hLClast, hKChd] at hsp; exact hsp
  let v0 := K[0]'(by omega)
  let clast : List V := RC_tail ++ [v0]
  have hv0_not_RC : v0 ∉ RC_tail := by
    intro hmem
    cases hRt : RC_tail with
    | nil => exact (hRCne hRt).elim
    | cons u t =>
      rw [hRt] at hmem
      rcases List.mem_cons.mp hmem with rfl | hxt
      · have hv0_last : v0 = KC.getLast hKC_ne := by
          have h1 := List.head?_eq_some_head hRCne
          rw [hRChd, hRt] at h1; exact Option.some.inj h1
        have hKChd : KC[0]'(by omega) = v0 := by
          have : KC = v0 :: (yC :: RC ++ [zC]).filter (fun v => decide (v ∈ P)) := by
            simp [KC, hC'eq, List.filter_cons, hv0_in_P, v0]
          simp [this]
        have hKClast_eq : KC.getLast hKC_ne = KC[KC.length - 1]'(by omega) := List.getLast_eq_getElem hKC_ne
        have hKCnd : KC.Nodup := List.Nodup.filter _ hC'nd
        have hinj : (⟨0, by omega⟩ : Fin KC.length) = ⟨KC.length - 1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hKCnd) (hKChd.trans (hv0_last.trans hKClast_eq))
        have hv : 0 = KC.length - 1 := congrArg Fin.val hinj
        omega
      · exact hRCnoP v0 (by rw [hRt]; exact hxt) hv0_in_P
  have hclast_nd : clast.Nodup :=
    List.nodup_append.mpr ⟨hRCnd, List.nodup_singleton v0, fun x hx y hy hxy =>
      hv0_not_RC (by rwa [← List.mem_singleton.mp hy, ← hxy])⟩
  have hclast_len : 2 ≤ clast.length := by
    cases RC_tail with
    | nil => exact (hRCne rfl).elim
    | cons _ _ => simp [clast]
  have hclast_int : linkInt clast = RC_tail.tail := by
    cases hRt : RC_tail with
    | nil => exact (hRCne hRt).elim
    | cons _ t => simp [clast, linkInt, hRt]
  have hsteps_concat : ∀ (l : List V) (x : V) (hl : l ≠ []),
      steps (l ++ [x]) = steps l ++ [s(l.getLast hl, x)] := fun l x hl => by
    induction l with
    | nil => exact (hl rfl).elim
    | cons u s ihs =>
      cases s with
      | nil => simp [steps]
      | cons w s' =>
        simp only [List.cons_append, steps_cons_cons, List.getLast_cons (List.cons_ne_nil w s')]
        rw [← List.cons_append, ihs (List.cons_ne_nil w s')]
  have hC'_cyc_steps : cycleSteps C' = csegs.flatMap steps ++ steps clast := by
    unfold cycleSteps
    have hC'ne : C' ≠ [] := by rw [hC'eq]; simp
    have htake : C'.take 1 = [v0] := by simp [hC'eq, v0]
    rw [htake, hsteps_concat C' v0 hC'ne, hCsteps, hLC_eq]
    simp only [steps_singleton, List.nil_append, clast, hsteps_concat RC_tail v0 hRCne,
      List.append_assoc, hRClast]
  -- Define `lbl`, `plink`, `Qcyc`, `clink`!
  let lbl : ℕ → V := fun i => if h : 1 ≤ i ∧ i ≤ K.length then K[i - 1]'(by omega) else v0
  have hlbl_inj : ∀ i j, 1 ≤ i → i ≤ K.length → 1 ≤ j → j ≤ K.length → lbl i = lbl j → i = j := by
    intro i j hi1 hir hj1 hjr heq
    simp only [lbl, dif_pos (⟨hi1, hir⟩ : 1 ≤ i ∧ i ≤ K.length),
      dif_pos (⟨hj1, hjr⟩ : 1 ≤ j ∧ j ≤ K.length)] at heq
    have hv : i - 1 = j - 1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hKnd)
      (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨j - 1, by omega⟩) heq)
    omega
  -- Map each vertex of `KC` to its 1-based index in `K`!
  let idxInK : V → ℕ := fun x =>
    if h : ∃ i : Fin K.length, K[i.1] = x then h.choose.1 + 1 else 0
  have hidxInK_spec : ∀ x ∈ K, 1 ≤ idxInK x ∧ idxInK x ≤ K.length ∧ lbl (idxInK x) = x := by
    intro x hx
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hx
    have hex : ∃ i : Fin K.length, K[i.1] = x := ⟨⟨idx, hidx⟩, hget⟩
    simp only [idxInK, dif_pos hex]
    refine ⟨by omega, by have := hex.choose.2; omega, ?_⟩
    simp only [lbl, dif_pos (⟨by omega, by have := hex.choose.2; omega⟩ : 1 ≤ hex.choose.1 + 1 ∧ hex.choose.1 + 1 ≤ K.length)]
    simpa using hex.choose_spec
  let Qcyc : List ℕ := KC.map idxInK
  have hQcyc_perm : Qcyc.Perm (iota1 K.length) := by
    have h1 : Qcyc.Perm (K.map idxInK) := hKC_perm_K.map idxInK
    have h2 : K.map idxInK = iota1 K.length := by
      refine List.ext_getElem (by simp [length_iota1]) fun j hj1 hj2 => ?_
      simp only [List.getElem_map, iota1, List.getElem_range]
      have hmem : K[j]'(by simp at hj1; exact hj1) ∈ K := List.getElem_mem _
      have hs := hidxInK_spec _ hmem
      have heq := hlbl_inj (idxInK (K[j]'(by simp at hj1; exact hj1))) (j + 1) hs.1 hs.2.1 (by omega) (by simp at hj1; omega)
        (hs.2.2.trans (by simp [lbl, show 1 ≤ j + 1 ∧ j + 1 ≤ K.length by simp at hj1; omega]))
      exact heq
    rw [h2] at h1; exact h1
  let plink : ℕ → List V := fun i =>
    if h : 1 ≤ i ∧ i < K.length then psegs[i - 1]'(by omega) else []
  let clink : Fin K.length → List V := fun k =>
    if h : k.1 < csegs.length then csegs[k.1]'h else clast
  have hPflat_eq : (iota1 (K.length - 1)).flatMap (fun i => linkInt (plink i)) = psegs.flatMap linkInt := by
    have hmap : (iota1 (K.length - 1)).map plink = psegs := by
      refine List.ext_getElem (by simp [length_iota1]; omega) fun j hj1 hj2 => ?_
      simp only [List.getElem_map, iota1, List.getElem_range, plink]
      have hlt : j + 1 < K.length := by omega
      simp [hlt]
    rw [← List.flatMap_map, hmap]
  have hPsteps_eq : (iota1 (K.length - 1)).flatMap (fun i => steps (plink i)) = psegs.flatMap steps := by
    have hmap : (iota1 (K.length - 1)).map plink = psegs := by
      refine List.ext_getElem (by simp [length_iota1]; omega) fun j hj1 hj2 => ?_
      simp only [List.getElem_map, iota1, List.getElem_range, plink]
      have hlt : j + 1 < K.length := by omega
      simp [hlt]
    rw [← List.flatMap_map, hmap]
  have hCmap_eq : (List.finRange K.length).map clink = csegs ++ [clast] := by
    refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_finRange, clink, Fin.val_cast]
    by_cases hlt : j < csegs.length
    · rw [dif_pos hlt, List.getElem_append_left hlt]
    · have hjeq : j = csegs.length := by simp at hj1; omega
      rw [dif_neg hlt, List.getElem_append_right (by omega)]
      simp [hjeq]
  have hCflat_eq : (List.finRange K.length).flatMap (fun k => linkInt (clink k)) =
      csegs.flatMap linkInt ++ RC_tail.tail := by
    rw [← List.flatMap_map, hCmap_eq, List.flatMap_append, List.flatMap_singleton, hclast_int]
  have hCsteps_eq : (List.finRange K.length).flatMap (fun k => steps (clink k)) = cycleSteps C' := by
    rw [← List.flatMap_map, hCmap_eq, List.flatMap_append, List.flatMap_singleton, hC'_cyc_steps]
  have hPints_noC : ∀ x ∈ Ltail.dropLast ++ psegs.flatMap linkInt ++ Rtail.tail, x ∉ C := by
    intro x hx
    simp only [List.mem_append, List.mem_flatMap] at hx
    rcases hx with (h1 | ⟨seg, hseg, hxseg⟩) | h3
    · exact hLnoC x h1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hseg
      exact (hpsegs i hi).2.2.2 x hxseg
    · exact hRnoC x h3
  have hCints_noP : ∀ x ∈ csegs.flatMap linkInt ++ RC_tail.tail, x ∉ P := by
    intro x hx
    simp only [List.mem_append, List.mem_flatMap] at hx
    rcases hx with ⟨seg, hseg, hxseg⟩ | h2
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hseg
      exact (hcsegs i hi).2.2.2 x hxseg
    · exact hRCnoP x h2
  have hPints_inP : ∀ x ∈ Ltail.dropLast ++ psegs.flatMap linkInt ++ Rtail.tail, x ∈ P := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with (h1 | h2) | h3
    · exact (hPmem x).mpr (Or.inl h1)
    · exact (hPmem x).mpr (Or.inr (Or.inr (Or.inl h2)))
    · exact (hPmem x).mpr (Or.inr (Or.inr (Or.inr h3)))
  have hCints_inC : ∀ x ∈ csegs.flatMap linkInt ++ RC_tail.tail, x ∈ C := fun x hx => by
    rw [← hC'mem]
    simp only [List.mem_append] at hx
    rcases hx with h1 | h2
    · exact (hCmem x).mpr (Or.inr (Or.inr (Or.inl h1)))
    · exact (hCmem x).mpr (Or.inr (Or.inr (Or.inr h2)))
  have hCflat_eq2 : LC.dropLast ++ csegs.flatMap linkInt ++ RC_tail.tail = csegs.flatMap linkInt ++ RC_tail.tail := by
    simp [hLC_eq]
  rw [hCflat_eq2] at hCflat_nd
  have hAll_nd : (Ltail.dropLast ++ ((iota1 (K.length - 1)).flatMap fun i => linkInt (plink i)) ++
      ((List.finRange K.length).flatMap fun k => linkInt (clink k)) ++ Rtail.tail).Nodup := by
    rw [hPflat_eq, hCflat_eq]
    have hperm : (Ltail.dropLast ++ psegs.flatMap linkInt ++ (csegs.flatMap linkInt ++ RC_tail.tail) ++ Rtail.tail).Perm
        ((Ltail.dropLast ++ psegs.flatMap linkInt ++ Rtail.tail) ++ (csegs.flatMap linkInt ++ RC_tail.tail)) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left Ltail.dropLast (List.Perm.append_left (psegs.flatMap linkInt) ?_)
      rw [← List.append_assoc]
      exact List.perm_append_comm
    rw [hperm.nodup_iff, List.nodup_append]
    exact ⟨hPflat_nd, hCflat_nd, fun x hxP y hyC hxy => hCints_noP y hyC (hxy ▸ hPints_inP x hxP)⟩
  let lb : LinkBundle V K.length (bag P [C]) := {
    hr3 := hr3
    hr8 := hr8
    lbl := lbl
    lbl_inj := hlbl_inj
    Ltail := Ltail
    Rtail := Rtail
    hLne := hLne
    hRne := hRne
    hLlast := by
      have : K.head hKne = lbl 1 := by
        simp [lbl, show 1 ≤ 1 ∧ 1 ≤ K.length by omega, List.head_eq_getElem_zero]
      exact hLlast.trans this
    hRhd := by
      have : K.getLast hKne = lbl K.length := by
        rw [List.getLast_eq_getElem]; simp [lbl, show 1 ≤ K.length ∧ K.length ≤ K.length by omega]
      exact hRhd.trans this
    hLnd := hLnd
    hRnd := hRnd
    plink := plink
    hplink := fun i hi1 hir => by
      simp only [plink, dif_pos (⟨hi1, hir⟩ : 1 ≤ i ∧ i < K.length)]
      obtain ⟨h2, hnd, ⟨hne, hhd, hlst⟩, _⟩ := hpsegs (i - 1) (by omega)
      refine ⟨h2, hnd, hne, ?_, ?_⟩
      · simp only [lbl, dif_pos (⟨hi1, by omega⟩ : 1 ≤ i ∧ i ≤ K.length)]; exact hhd
      · simp only [lbl, dif_pos (⟨by omega, by omega⟩ : 1 ≤ i + 1 ∧ i + 1 ≤ K.length)]
        have : i - 1 + 1 = i := by omega
        simpa [this] using hlst
    Qcyc := Qcyc
    hQperm := hQcyc_perm
    clink := clink
    hclink := fun k => by
      have hk1 := k.2
      have hqa_lbl : lbl (Qcyc[k.1]'(by simp [Qcyc, hKClen, hk1])) = KC[k.1]'(by omega) := by
        simp only [Qcyc, List.getElem_map]
        exact (hidxInK_spec _ (hKC_perm_K.subset (List.getElem_mem _))).2.2
      have hqb_lbl : lbl (Qcyc[(k.1 + 1) % K.length]'(by simp [Qcyc, hKClen]; exact Nat.mod_lt _ (by omega))) =
          KC[(k.1 + 1) % K.length]'(by rw [hKClen]; exact Nat.mod_lt _ (by omega)) := by
        simp only [Qcyc, List.getElem_map]
        exact (hidxInK_spec _ (hKC_perm_K.subset (List.getElem_mem _))).2.2
      dsimp only [clink]
      by_cases hlt : k.1 < csegs.length
      · rw [dif_pos hlt]
        obtain ⟨h2, hnd, ⟨hne, hhd, hlst⟩, _⟩ := hcsegs k.1 hlt
        have hmod : (k.1 + 1) % K.length = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        refine ⟨h2, hnd, hne, hhd.trans hqa_lbl.symm, ?_⟩
        have hqb' : lbl (Qcyc[(k.1 + 1) % K.length]'(by simp [Qcyc, hKClen]; exact Nat.mod_lt _ (by omega))) =
            KC[k.1 + 1]'(by omega) := by simpa [hmod] using hqb_lbl
        exact hlst.trans hqb'.symm
      · rw [dif_neg hlt]
        have hkeq : k.1 = K.length - 1 := by omega
        have hmod : (k.1 + 1) % K.length = 0 := by
          have hlen1 : K.length - 1 + 1 = K.length := by omega
          rw [hkeq, hlen1, Nat.mod_self]
        have hclast_ne : clast ≠ [] := by simp [clast]
        have hclast_hd : clast.head hclast_ne = KC[k.1]'(by omega) := by
          rw [List.head_append_of_ne_nil hRCne, hRChd, List.getLast_eq_getElem]
          congr 1; omega
        have hclast_lst : clast.getLast hclast_ne = KC[(k.1 + 1) % K.length]'(by rw [hKClen]; exact Nat.mod_lt _ (by omega)) := by
          rw [List.getLast_append_singleton]; simp only [hmod]
          have : KC = v0 :: (yC :: RC ++ [zC]).filter (fun v => decide (v ∈ P)) := by
            simp [KC, hC'eq, List.filter_cons, hv0_in_P, v0]
          simp [this]
        exact ⟨hclast_len, hclast_nd, hclast_ne, hclast_hd.trans hqa_lbl.symm, hclast_lst.trans hqb_lbl.symm⟩
    hIntNd := hAll_nd
    hIntOff := fun x hx i hi1 hir heq => by
      rw [hPflat_eq, hCflat_eq] at hx
      have hlbl_in_K : lbl i ∈ K := by
        simp only [lbl, dif_pos (⟨hi1, hir⟩ : 1 ≤ i ∧ i ≤ K.length)]; exact List.getElem_mem _
      have hlbl_P : lbl i ∈ P := (List.mem_filter.mp hlbl_in_K).1
      have hlbl_C : lbl i ∈ C := of_decide_eq_true (List.mem_filter.mp hlbl_in_K).2
      rw [heq] at hx
      simp only [List.mem_append] at hx
      rcases hx with ((h1 | h2) | (h3 | h4)) | h5
      · exact hLnoC _ h1 hlbl_C
      · exact hPints_noC _ (by simp [h2]) hlbl_C
      · exact hCints_noP _ (by simp [h3]) hlbl_P
      · exact hCints_noP _ (by simp [h4]) hlbl_P
      · exact hRnoC _ h5 hlbl_C
    hBag := by
      rw [hPsteps_eq, hCsteps_eq]
      simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hPsteps, ← Multiset.coe_add, hC'bag]
      ac_rfl
  }
  refine ⟨lb, fun i hi1 hir => by simp [lb, lbl, dif_pos (⟨hi1, hir⟩ : 1 ≤ i ∧ i ≤ K.length)], ?_, ?_, ?_, ?_⟩
  · intro i hi1 hir hPK
    -- `P.length = K.length` forces every vertex of `P` to lie in `K` (hence `linkInt (plink i) = []`)!
    have hP_all_C : ∀ x ∈ P, x ∈ C := by
      have hsub : K.toFinset ⊆ P.toFinset := fun x hx =>
        List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
      have hfeq : K.toFinset = P.toFinset := Finset.eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup hKnd, List.toFinset_card_of_nodup hpatch.2.1, hPK])
      intro x hxP
      have hxK : x ∈ K := List.mem_toFinset.mp (hfeq.symm ▸ List.mem_toFinset.mpr hxP)
      exact of_decide_eq_true (List.mem_filter.mp hxK).2
    obtain ⟨h2, _, hne, _, _⟩ := lb.hplink i hi1 hir
    by_contra hne2
    have hge3 : 3 ≤ (lb.plink i).length := by omega
    obtain ⟨x, _, _, hxint, _, _⟩ := link_len_ge3_exists_int hne rfl rfl hge3
    have hxin : x ∈ psegs.flatMap linkInt := by
      rw [← hPflat_eq, List.mem_flatMap]
      exact ⟨i, mem_iota1.mpr ⟨hi1, by omega⟩, hxint⟩
    exact hPints_noC x (by simp [hxin]) (hP_all_C x (hPints_inP x (by simp [hxin])))
  · obtain ⟨w, hwC, hwP⟩ := hout
    have hwC' : w ∈ C' := (hC'mem w).mpr hwC
    have hw_notKC : w ∉ KC := fun h => hwP (of_decide_eq_true (List.mem_filter.mp h).2)
    have hw_in_int : w ∈ csegs.flatMap linkInt ++ RC_tail.tail := by
      rcases (hCmem w).mp hwC' with h1 | h2 | h3 | h4
      · simp [hLC_eq] at h1
      · exact (hw_notKC h2).elim
      · exact List.mem_append_left _ h3
      · exact List.mem_append_right _ h4
    rw [← hCflat_eq, List.mem_flatMap] at hw_in_int
    obtain ⟨k, _, hwk⟩ := hw_in_int
    refine ⟨k, ?_⟩
    have hpos : 0 < (linkInt (lb.clink k)).length := List.length_pos_of_mem hwk
    simp only [linkInt, List.length_dropLast, List.length_tail] at hpos
    omega
  · intro k e he
    have he' : e ∈ cycleSteps C' := by
      rw [← hCsteps_eq, List.mem_flatMap]; exact ⟨k, List.mem_finRange k, he⟩
    have hm : e ∈ (↑(cycleSteps C') : Multiset (Sym2 V)) := Multiset.mem_coe.mpr he'
    rw [hC'bag] at hm
    exact Multiset.mem_coe.mp hm
  · intro k x hx
    have hx' : x ∈ csegs.flatMap linkInt ++ RC_tail.tail := by
      rw [← hCflat_eq, List.mem_flatMap]; exact ⟨k, List.mem_finRange k, hx⟩
    exact hCints_noP x hx'

private lemma p9_mod_add_inj {r a j1 j2 : ℕ} (hj1 : j1 < r) (hj2 : j2 < r)
    (h : (a + j1) % r = (a + j2) % r) : j1 = j2 := by
  have h1 : (a % r + j1) % r = (a % r + j2) % r := by simpa [Nat.add_mod] using h
  have ha : a % r < r := Nat.mod_lt a (by omega)
  by_cases c1 : a % r + j1 < r <;> by_cases c2 : a % r + j2 < r
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
  · have hsub : a % r + j2 = (a % r + j2 - r) + r := by omega
    have hlt2 : a % r + j2 - r < r := by omega
    rw [Nat.mod_eq_of_lt c1, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at h1; omega
  · have hsub : a % r + j1 = (a % r + j1 - r) + r := by omega
    have hlt1 : a % r + j1 - r < r := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt c2] at h1; omega
  · have hsub1 : a % r + j1 = (a % r + j1 - r) + r := by omega
    have hsub2 : a % r + j2 = (a % r + j2 - r) + r := by omega
    have hlt1 : a % r + j1 - r < r := by omega
    have hlt2 : a % r + j2 - r < r := by omega
    rw [hsub1, hsub2, Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega

private lemma p9_mod_sub_add {r a i : ℕ} (hi : i < r) :
    (a + (i + r - a % r) % r) % r = i := by
  have ha : a % r < r := Nat.mod_lt a (by omega)
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases hle : a % r ≤ i
  · have hm : (i + r - a % r) % r = i - a % r := by
      have h1 : i + r - a % r = (i - a % r) + r := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - a % r < r)]
    rw [hm]
    have h2 : a % r + (i - a % r) = i := by omega
    rw [h2, Nat.mod_eq_of_lt hi]
  · have hm : (i + r - a % r) % r = i + r - a % r :=
      Nat.mod_eq_of_lt (by omega : i + r - a % r < r)
    rw [hm]
    have h2 : a % r + (i + r - a % r) = i + r := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma p9_mod_sub_lt_pred {r k i : ℕ} (hk : k < r) (hi : i < r) (hne : i ≠ k) :
    (i + r - (k + 1) % r) % r < r - 1 := by
  have hlt := Nat.mod_lt (i + r - (k + 1) % r) (by omega : 0 < r)
  by_contra hge
  have heq : (i + r - (k + 1) % r) % r = r - 1 := by omega
  have h1 := p9_mod_sub_add (a := k + 1) hi
  rw [heq] at h1
  have h2 : k + 1 + (r - 1) = k + r := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk] at h1
  exact hne h1.symm

/-- Canonicalize a `LinkBundle` (`4 <= r <= 8`) when no long cycle link touches `1` or `r` and every
    consecutive-pair cycle link is long, producing either a direct/recut `(U, V)` cover OR the
    exceptional `(E)` witness when `r = 8`. -/
private lemma canonical_table_or_E {r : ℕ} {B : Multiset (Sym2 V)}
    (hr4 : 4 ≤ r) (lb0 : LinkBundle V r B)
    (hhasLong : ∃ k : Fin r, 3 ≤ (lb0.clink k).length)
    (hconsecLong : ∀ k : Fin r,
      let a := lb0.Qcyc[k.1]'(by rw [lb0.hQperm.length_eq, length_iota1]; exact k.2)
      let b := lb0.Qcyc[(k.1 + 1) % r]'(by rw [lb0.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by have := lb0.hr3; omega))
      (if a ≤ b then b - a else a - b) = 1 → 3 ≤ (lb0.clink k).length)
    (hnoEndLong : ∀ k : Fin r, 3 ≤ (lb0.clink k).length →
      let a := lb0.Qcyc[k.1]'(by rw [lb0.hQperm.length_eq, length_iota1]; exact k.2)
      let b := lb0.Qcyc[(k.1 + 1) % r]'(by rw [lb0.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by have := lb0.hr3; omega))
      a ≠ 1 ∧ a ≠ r ∧ b ≠ 1 ∧ b ≠ r) :
    PathCover B 2 ∨
    (r = 8 ∧
      (∃ k14 : Fin r, (lb0.clink k14).length = 2 ∧
        edgeCode (lb0.Qcyc[k14.1]'(by rw [lb0.hQperm.length_eq, length_iota1]; exact k14.2))
          (lb0.Qcyc[(k14.1 + 1) % r]'(by rw [lb0.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by have := lb0.hr3; omega))) =
          edgeCode 1 4) ∧
      (∃ k67 : Fin r, 3 ≤ (lb0.clink k67).length ∧
        edgeCode (lb0.Qcyc[k67.1]'(by rw [lb0.hQperm.length_eq, length_iota1]; exact k67.2))
          (lb0.Qcyc[(k67.1 + 1) % r]'(by rw [lb0.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by have := lb0.hr3; omega))) =
          edgeCode 6 7)) := by
  have hr8 := lb0.hr8
  have hr3 := lb0.hr3
  -- Helper: given ANY bundle `lb` (either `lb0` or `reversePathBundle lb0`) with canonical cut `k0`
  -- and canonical word `Q`, apply `table_le7_complete` or `table_8_complete`!
  have happly_canon : ∀ (lb : LinkBundle V r B) (k0 : Fin r) (Q : List ℕ) (s t : ℕ),
      (∀ k : Fin r,
        let a := lb.Qcyc[k.1]'(by rw [lb.hQperm.length_eq, length_iota1]; exact k.2)
        let b := lb.Qcyc[(k.1 + 1) % r]'(by rw [lb.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega))
        (if a ≤ b then b - a else a - b) = 1 → 3 ≤ (lb.clink k).length) →
      (∀ k : Fin r, 3 ≤ (lb.clink k).length →
        let a := lb.Qcyc[k.1]'(by rw [lb.hQperm.length_eq, length_iota1]; exact k.2)
        let b := lb.Qcyc[(k.1 + 1) % r]'(by rw [lb.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega))
        a ≠ 1 ∧ a ≠ r ∧ b ≠ 1 ∧ b ≠ r) →
      3 ≤ (lb.clink k0).length →
      IsCanonWord r s t Q →
      (let a := lb.Qcyc[k0.1]'(by rw [lb.hQperm.length_eq, length_iota1]; exact k0.2)
       let b := lb.Qcyc[(k0.1 + 1) % r]'(by rw [lb.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega))
       (Q.head? = some a ∧ Q.getLast? = some b) ∨ (Q.head? = some b ∧ Q.getLast? = some a)) →
      (edgeCodes Q).Perm (((List.finRange r).filter (· != k0)).map fun k =>
        edgeCode (lb.Qcyc[k.1]'(by rw [lb.hQperm.length_eq, length_iota1]; exact k.2))
          (lb.Qcyc[(k.1 + 1) % r]'(by rw [lb.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega)))) →
      PathCover B 2 ∨ (r = 8 ∧ Q = [2, 7, 6, 1, 4, 5, 8, 3]) := by
    intro lb k0 Q s t hcl_long hnoE hk0_long hcanon hQends hQedges
    have hQlen : lb.Qcyc.length = r := by rw [lb.hQperm.length_eq, length_iota1]
    by_cases hr7 : r ≤ 7
    · obtain ⟨U, Vw, hUV⟩ := table_le7_complete hr7 hcanon
      exact Or.inl (expand_uv_of_bundle lb hk0_long hcanon.2.2.2.2.2.2.1 hQends hQedges hUV)
    · have hr8_eq : r = 8 := by omega
      subst hr8_eq
      rcases table_8_complete hcanon with ⟨U, Vw, hUV⟩ | ⟨Q', U, Vw, ⟨a', b', hQ'h, hQ'l, hd1⟩, hQ'_perm_iota, hcyc_perm, hUV⟩ | hE
      · exact Or.inl (expand_uv_of_bundle lb hk0_long hcanon.2.2.2.2.2.2.1 hQends hQedges hUV)
      · -- Recut at `(a', b')`: `edgeCode a' b'` is in `cycEdgeCodes Q' ~ cycEdgeCodes Q`, hence is `edgeCode (qa k1) (qb k1)` for some `k1 : Fin 8`!
        have hQ'_len : Q'.length = 8 := by simpa [length_iota1] using hQ'_perm_iota.length_eq
        -- Show `cycEdgeCodes Q` is a permutation of `(List.finRange 8).map (fun k => edgeCode (qa k) (qb k))`!
        have hcycQ_perm : (cycEdgeCodes Q).Perm ((List.finRange 8).map fun k =>
            edgeCode (lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2))
              (lb.Qcyc[(k.1 + 1) % 8]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)))) := by
          have hQlen8 : Q.length = 8 := by simpa [length_iota1] using hcanon.2.2.2.2.2.2.1.length_eq
          have hcyc_def : cycEdgeCodes Q =
              edgeCode (lb.Qcyc[k0.1]'(by rw [hQlen]; exact k0.2))
                (lb.Qcyc[(k0.1 + 1) % 8]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega))) :: edgeCodes Q := by
            cases hQeq : Q with
            | nil => rw [hQeq] at hQlen8; simp at hQlen8
            | cons u t =>
              cases t with
              | nil => rw [hQeq] at hQlen8; simp at hQlen8
              | cons v s =>
                change edgeCode ((u :: v :: s).getLast (List.cons_ne_nil _ _)) u :: edgeCodes (u :: v :: s) = _
                congr 1
                have hhd : Q.head? = some u := by rw [hQeq]; rfl
                have hlst : Q.getLast? = some ((u :: v :: s).getLast (List.cons_ne_nil _ _)) := by
                  rw [hQeq]; exact List.getLast?_eq_some_getLast _
                rcases hQends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [Option.some.inj (hlst.symm.trans h2), Option.some.inj (hhd.symm.trans h1), p9_edgeCode_symm]
                · rw [Option.some.inj (hlst.symm.trans h2), Option.some.inj (hhd.symm.trans h1)]
          have hk0_split : (List.finRange 8).Perm (k0 :: (List.finRange 8).filter (· != k0)) := by
            have h1 := p9_perm_filter_not (List.finRange 8) (fun k : Fin 8 => k == k0)
            have hf1 : (List.finRange 8).filter (fun k : Fin 8 => k == k0) = [k0] := by
              have hnd := List.Nodup.filter (fun k : Fin 8 => k == k0) (List.nodup_finRange 8)
              have hmem : k0 ∈ (List.finRange 8).filter (fun k : Fin 8 => k == k0) :=
                List.mem_filter.mpr ⟨List.mem_finRange k0, by simp⟩
              have hall : ∀ x ∈ (List.finRange 8).filter (fun k : Fin 8 => k == k0), x = k0 := fun x hx =>
                by simpa using (List.mem_filter.mp hx).2
              cases hls : (List.finRange 8).filter (fun k : Fin 8 => k == k0) with
              | nil => rw [hls] at hmem; cases hmem
              | cons x xs =>
                have hx : x = k0 := hall x (by rw [hls]; simp)
                subst x; cases xs with
                | nil => rfl
                | cons y _ =>
                  have hy : y = k0 := hall y (by rw [hls]; simp)
                  rw [hls, hy] at hnd; simp at hnd
            have hf2 : (List.finRange 8).filter (fun k : Fin 8 => !(k == k0)) = (List.finRange 8).filter (· != k0) :=
              List.filter_congr fun k _ => by simp [bne]
            rw [hf1, hf2] at h1; exact h1.symm
          rw [hcyc_def]
          have hmap_k0 := hk0_split.symm.map (fun k : Fin 8 =>
            edgeCode (lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2))
              (lb.Qcyc[(k.1 + 1) % 8]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega))))
          exact (List.Perm.cons _ hQedges).trans (by simpa [List.map_cons] using hmap_k0)
        have hcycQ'_def : cycEdgeCodes Q' = edgeCode b' a' :: edgeCodes Q' := by
          cases hQ'eq : Q' with
          | nil => rw [hQ'eq] at hQ'_len; simp at hQ'_len
          | cons u t =>
            cases t with
            | nil => rw [hQ'eq] at hQ'_len; simp at hQ'_len
            | cons v s =>
              have hu : u = a' := Option.some.inj (by rw [hQ'eq] at hQ'h; exact hQ'h)
              have hlst : (u :: v :: s).getLast (List.cons_ne_nil _ _) = b' :=
                Option.some.inj ((List.getLast?_eq_some_getLast _).symm.trans (by rw [hQ'eq] at hQ'l; exact hQ'l))
              change edgeCode ((u :: v :: s).getLast (List.cons_ne_nil _ _)) u :: edgeCodes (u :: v :: s) = _
              rw [hlst, hu]
        have hab'_in : edgeCode b' a' ∈ (List.finRange 8).map fun k =>
            edgeCode (lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2))
              (lb.Qcyc[(k.1 + 1) % 8]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega))) := by
          exact (hcyc_perm.trans hcycQ_perm).subset (by rw [hcycQ'_def]; exact List.mem_cons_self)
        rcases List.mem_map.mp hab'_in with ⟨k1, _, hk1_code⟩
        have ha'_rng : 1 ≤ a' ∧ a' ≤ 8 := mem_iota1.mp (hQ'_perm_iota.subset (List.mem_of_head? hQ'h))
        have hb'_rng : 1 ≤ b' ∧ b' ≤ 8 := mem_iota1.mp (hQ'_perm_iota.subset (List.mem_of_getLast? hQ'l))
        have hka := mem_iota1.mp (lb.hQperm.subset (show lb.Qcyc[k1.1]'(by rw [hQlen]; exact k1.2) ∈ lb.Qcyc from List.getElem_mem _))
        have hkb := mem_iota1.mp (lb.hQperm.subset (show lb.Qcyc[(k1.1 + 1) % 8]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)) ∈ lb.Qcyc from List.getElem_mem _))
        have hk1_ends : (lb.Qcyc[k1.1]'(by rw [hQlen]; exact k1.2) = a' ∧ lb.Qcyc[(k1.1 + 1) % 8]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)) = b') ∨
            (lb.Qcyc[k1.1]'(by rw [hQlen]; exact k1.2) = b' ∧ lb.Qcyc[(k1.1 + 1) % 8]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)) = a') := by
          rcases p9_edgeCode_inj hka.1 hka.2 hkb.1 hkb.2 hb'_rng.1 hb'_rng.2 ha'_rng.1 ha'_rng.2 hk1_code with h | h
          · exact Or.inr h
          · exact Or.inl h
        have hk1_long : 3 ≤ (lb.clink k1).length := by
          apply hcl_long k1
          rcases hk1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hd1
          · rw [h1, h2]; split_ifs at hd1 ⊢ <;> omega
        have hQ'_ends : (Q'.head? = some (lb.Qcyc[k1.1]'(by rw [hQlen]; exact k1.2)) ∧
              Q'.getLast? = some (lb.Qcyc[(k1.1 + 1) % 8]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)))) ∨
            (Q'.head? = some (lb.Qcyc[(k1.1 + 1) % 8]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega))) ∧
              Q'.getLast? = some (lb.Qcyc[k1.1]'(by rw [hQlen]; exact k1.2))) := by
          rcases hk1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hQ'h.trans (congrArg some h1.symm), hQ'l.trans (congrArg some h2.symm)⟩
          · exact Or.inr ⟨hQ'h.trans (congrArg some h2.symm), hQ'l.trans (congrArg some h1.symm)⟩
        have hQ'_edges : (edgeCodes Q').Perm (((List.finRange 8).filter (· != k1)).map fun k =>
            edgeCode (lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2))
              (lb.Qcyc[(k.1 + 1) % 8]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega)))) := by
          have hk1_split : (List.finRange 8).Perm (k1 :: (List.finRange 8).filter (· != k1)) := by
            have h1 := p9_perm_filter_not (List.finRange 8) (fun k : Fin 8 => k == k1)
            have hf1 : (List.finRange 8).filter (fun k : Fin 8 => k == k1) = [k1] := by
              have hnd := List.Nodup.filter (fun k : Fin 8 => k == k1) (List.nodup_finRange 8)
              have hmem : k1 ∈ (List.finRange 8).filter (fun k : Fin 8 => k == k1) :=
                List.mem_filter.mpr ⟨List.mem_finRange k1, by simp⟩
              have hall : ∀ x ∈ (List.finRange 8).filter (fun k : Fin 8 => k == k1), x = k1 := fun x hx =>
                by simpa using (List.mem_filter.mp hx).2
              cases hls : (List.finRange 8).filter (fun k : Fin 8 => k == k1) with
              | nil => rw [hls] at hmem; cases hmem
              | cons x xs =>
                have hx : x = k1 := hall x (by rw [hls]; simp)
                subst x; cases xs with
                | nil => rfl
                | cons y _ =>
                  have hy : y = k1 := hall y (by rw [hls]; simp)
                  rw [hls, hy] at hnd; simp at hnd
            have hf2 : (List.finRange 8).filter (fun k : Fin 8 => !(k == k1)) = (List.finRange 8).filter (· != k1) :=
              List.filter_congr fun k _ => by simp [bne]
            rw [hf1, hf2] at h1; exact h1.symm
          have hperm_full : (edgeCode b' a' :: edgeCodes Q').Perm
              (edgeCode b' a' :: (((List.finRange 8).filter (· != k1)).map fun k =>
                edgeCode (lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2))
                  (lb.Qcyc[(k.1 + 1) % 8]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega))))) := by
            rw [← hcycQ'_def]
            refine (hcyc_perm.trans hcycQ_perm).trans ?_
            have := hk1_split.map (fun k : Fin 8 =>
              edgeCode (lb.Qcyc[k.1]'(by rw [hQlen]; exact k.2))
                (lb.Qcyc[(k.1 + 1) % 8]'(by rw [hQlen]; exact Nat.mod_lt _ (by omega))))
            simpa [hk1_code] using this
          exact (List.perm_cons (edgeCode b' a')).mp hperm_full
        exact Or.inl (expand_uv_of_bundle lb hk1_long hQ'_perm_iota hQ'_ends hQ'_edges hUV)
      · exact Or.inr ⟨rfl, hE⟩
  -- Pick canonical cut `k0` on `lb0`, orient `(lb, Q)` into `IsCanonWord r s t Q`, and dispatch!
  have hQ0len : lb0.Qcyc.length = r := by rw [lb0.hQperm.length_eq, length_iota1]
  have hQ0nd : lb0.Qcyc.Nodup := lb0.hQperm.nodup_iff.mpr (nodup_iota1 r)
  let qa0 : Fin r → ℕ := fun k => lb0.Qcyc[k.1]'(by rw [hQ0len]; exact k.2)
  let qb0 : Fin r → ℕ := fun k => lb0.Qcyc[(k.1 + 1) % r]'(by rw [hQ0len]; exact Nat.mod_lt _ (by omega))
  let isConsec : Fin r → Prop := fun k => (if qa0 k ≤ qb0 k then qb0 k - qa0 k else qa0 k - qb0 k) = 1
  let distEnd : Fin r → ℕ := fun k =>
    let m := if qa0 k ≤ qb0 k then qa0 k else qb0 k
    min m (r - m)
  obtain ⟨k0, hk0_long, hk0_rule⟩ :
      ∃ k0 : Fin r, 3 ≤ (lb0.clink k0).length ∧
        ((isConsec k0 ∧ ∀ k : Fin r, isConsec k → distEnd k0 ≤ distEnd k) ∨
         (¬ isConsec k0 ∧ ∀ k : Fin r, ¬ isConsec k)) := by
    by_cases hex : ∃ k : Fin r, isConsec k
    · let S : Finset (Fin r) := Finset.univ.filter fun k => isConsec k
      have hSne : S.Nonempty := by
        obtain ⟨k, hk⟩ := hex; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      obtain ⟨k0, hk0S, hk0min⟩ := Finset.exists_min_image S distEnd hSne
      have hk0c : isConsec k0 := (Finset.mem_filter.mp hk0S).2
      exact ⟨k0, hconsecLong k0 hk0c,
        Or.inl ⟨hk0c, fun k hk => hk0min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩⟩
    · push Not at hex
      obtain ⟨k0, hk0l⟩ := hhasLong
      exact ⟨k0, hk0l, Or.inr ⟨hex k0, hex⟩⟩
  -- Build raw cut word `Qraw` starting at `qb0 k0` and ending at `qa0 k0`.
  let Qraw : List ℕ := (List.range r).map fun j => lb0.Qcyc[(k0.1 + 1 + j) % r]'(by rw [hQ0len]; exact Nat.mod_lt _ (by omega))
  have hQraw_perm : Qraw.Perm (iota1 r) := by
    have hQraw_nd : Qraw.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro j1 hj1 j2 hj2 heq
      have hj1' := List.mem_range.mp hj1; have hj2' := List.mem_range.mp hj2
      have hfin : (⟨(k0.1 + 1 + j1) % r, by rw [hQ0len]; exact Nat.mod_lt _ (by omega)⟩ : Fin lb0.Qcyc.length) =
          ⟨(k0.1 + 1 + j2) % r, by rw [hQ0len]; exact Nat.mod_lt _ (by omega)⟩ :=
        List.nodup_iff_injective_getElem.mp hQ0nd heq
      exact p9_mod_add_inj hj1' hj2' (congrArg Fin.val hfin)
    have h1 : Qraw.Perm lb0.Qcyc := by
      rw [List.perm_iff_count]; intro x
      by_cases hx : x ∈ lb0.Qcyc
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hxin : lb0.Qcyc[i] ∈ Qraw := by
          simp only [Qraw, List.mem_map, List.mem_range]
          refine ⟨(i + r - (k0.1 + 1) % r) % r, Nat.mod_lt _ (by omega), ?_⟩
          congr 1; exact p9_mod_sub_add (by omega)
        rw [le_antisymm (List.nodup_iff_count_le_one.mp hQraw_nd _) (List.count_pos_iff.mpr hxin),
            le_antisymm (List.nodup_iff_count_le_one.mp hQ0nd _) (List.count_pos_iff.mpr hx)]
      · have hnot : x ∉ Qraw := fun h => by rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact hx (List.getElem_mem _)
        rw [List.count_eq_zero.mpr hnot, List.count_eq_zero.mpr hx]
    exact h1.trans lb0.hQperm
  have hQraw_ne : Qraw ≠ [] := by intro h0; have := congrArg List.length h0; simp [Qraw] at this; omega
  have hQraw_hd : Qraw.head? = some (qb0 k0) := by
    rw [List.head?_eq_some_head hQraw_ne]; congr 1
    simp [Qraw, qb0, List.head_eq_getElem_zero]
  have hQraw_lst : Qraw.getLast? = some (qa0 k0) := by
    rw [List.getLast?_eq_some_getLast hQraw_ne, List.getLast_eq_getElem]; congr 1
    simp only [Qraw, List.getElem_map, List.getElem_range, List.length_map, List.length_range, qa0]
    congr 1; have hk := k0.2
    have hsum : k0.1 + 1 + (r - 1) = k0.1 + r := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hQraw_edges : (edgeCodes Qraw).Perm (((List.finRange r).filter (· != k0)).map fun k => edgeCode (qa0 k) (qb0 k)) := by
    let idxOf : ℕ → Fin r := fun j => ⟨(k0.1 + 1 + j) % r, Nat.mod_lt _ (by omega)⟩
    have hzip : Qraw.zip Qraw.tail = (List.range (r - 1)).map fun j => (qa0 (idxOf j), qb0 (idxOf j)) := by
      refine List.ext_getElem (by simp [Qraw]) fun j hj1 hj2 => ?_
      simp only [List.getElem_zip, List.getElem_tail, List.getElem_map, List.getElem_range, Qraw, qa0, qb0, idxOf]
      congr 1; congr 1
      rw [Nat.mod_add_mod]; congr 1
    have hidx_perm : ((List.range (r - 1)).map idxOf).Perm ((List.finRange r).filter (· != k0)) := by
      have hnd1 : ((List.range (r - 1)).map idxOf).Nodup := by
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro j1 hj1 j2 hj2 heq
        have hj1' := List.mem_range.mp hj1; have hj2' := List.mem_range.mp hj2
        have hv : (k0.1 + 1 + j1) % r = (k0.1 + 1 + j2) % r := congrArg Fin.val heq
        exact p9_mod_add_inj (by omega) (by omega) hv
      have hnd2 := List.Nodup.filter (· != k0) (List.nodup_finRange r)
      rw [List.perm_iff_count]; intro k
      by_cases hk : k = k0
      · subst hk
        have hnot1 : k ∉ (List.range (r - 1)).map idxOf := fun h => by
          rcases List.mem_map.mp h with ⟨j, hj, heq⟩
          have hj' := List.mem_range.mp hj
          have hv : (k.1 + 1 + j) % r = k.1 := congrArg Fin.val heq
          have hsum : (k.1 + 1 + (r - 1)) % r = k.1 := by
            have : k.1 + 1 + (r - 1) = k.1 + r := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
          have := p9_mod_add_inj (by omega) (by omega) (hv.trans hsum.symm)
          omega
        rw [List.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr (by simp)]
      · have hin1 : k ∈ (List.range (r - 1)).map idxOf := by
          simp only [List.mem_map, List.mem_range]
          have hkne : k.1 ≠ k0.1 := fun h => hk (Fin.ext h)
          refine ⟨(k.1 + r - (k0.1 + 1) % r) % r, p9_mod_sub_lt_pred k0.2 k.2 hkne,
            Fin.ext (p9_mod_sub_add k.2)⟩
        have hin2 : k ∈ (List.finRange r).filter (· != k0) := by simp [List.mem_finRange, hk]
        rw [le_antisymm (List.nodup_iff_count_le_one.mp hnd1 k) (List.count_pos_iff.mpr hin1),
            le_antisymm (List.nodup_iff_count_le_one.mp hnd2 k) (List.count_pos_iff.mpr hin2)]
    rw [p9_edgeCodes_eq_map_zip, hzip, List.map_map]
    have hmap := hidx_perm.map (fun k => edgeCode (qa0 k) (qb0 k))
    rw [List.map_map] at hmap
    exact hmap
  -- Orient `Q1` so `s0 < t0` (`s0 = min (qa0 k0) (qb0 k0)`, `t0 = max (qa0 k0) (qb0 k0)`).
  have hqa0_ne_qb0 : qa0 k0 ≠ qb0 k0 := by
    intro hEq
    have hfin : (⟨k0.1, by rw [hQ0len]; exact k0.2⟩ : Fin lb0.Qcyc.length) =
        ⟨(k0.1 + 1) % r, by rw [hQ0len]; exact Nat.mod_lt _ (by omega)⟩ :=
      List.nodup_iff_injective_getElem.mp hQ0nd hEq
    have hv : k0.1 = (k0.1 + 1) % r := congrArg Fin.val hfin
    have hk := k0.2
    by_cases hlt : k0.1 + 1 < r
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : k0.1 + 1 = r := by omega
      rw [this, Nat.mod_self] at hv; omega
  let Q1 : List ℕ := if qb0 k0 < qa0 k0 then Qraw else Qraw.reverse
  let s0 : ℕ := if qb0 k0 < qa0 k0 then qb0 k0 else qa0 k0
  let t0 : ℕ := if qb0 k0 < qa0 k0 then qa0 k0 else qb0 k0
  have hqa0_rng := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[k0.1]'(by rw [hQ0len]; exact k0.2) ∈ lb0.Qcyc from List.getElem_mem _))
  have hqb0_rng := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[(k0.1 + 1) % r]'(by rw [hQ0len]; exact Nat.mod_lt _ (by omega)) ∈ lb0.Qcyc from List.getElem_mem _))
  have hnoE0 := hnoEndLong k0 hk0_long
  have hs0_bounds : 2 ≤ s0 ∧ s0 < t0 ∧ t0 < r := by
    dsimp only [s0, t0, qa0, qb0] at hqa0_ne_qb0 ⊢; split_ifs <;> omega
  have hQ1_perm : Q1.Perm (iota1 r) := by
    dsimp only [Q1]; split_ifs
    · exact hQraw_perm
    · exact (List.reverse_perm Qraw).trans hQraw_perm
  have hQ1_hd : Q1.head? = some s0 := by
    dsimp only [Q1, s0]; split_ifs
    · exact hQraw_hd
    · rw [List.head?_reverse]; exact hQraw_lst
  have hQ1_lst : Q1.getLast? = some t0 := by
    dsimp only [Q1, t0]; split_ifs
    · exact hQraw_lst
    · rw [List.getLast?_reverse]; exact hQraw_hd
  have hQ1_edges : (edgeCodes Q1).Perm (((List.finRange r).filter (· != k0)).map fun k => edgeCode (qa0 k) (qb0 k)) := by
    dsimp only [Q1]; split_ifs
    · exact hQraw_edges
    · exact (p9_edgeCodes_reverse Qraw).trans hQraw_edges
  -- Helper: check `allOkEdges` from `edgeCodes` membership!
  have hallOk_of_edges : ∀ (s t : ℕ) (w : List ℕ),
      (∀ a b, (a, b) ∈ w.zip w.tail → okEdge r s t a b = true) → allOkEdges r s t w := by
    intro s t w
    induction w with
    | nil => intro _; trivial
    | cons a l ih =>
      cases l with
      | nil => intro _; trivial
      | cons b rest =>
        intro h
        exact ⟨h a b (by simp), ih fun u v huv => h u v (List.mem_cons_of_mem _ huv)⟩
  have hlistLe_total : ∀ (w1 w2 : List ℕ), w1.length = w2.length →
      listLe w1 w2 = true ∨ listLe w2 w1 = true := by
    intro w1
    induction w1 with
    | nil => intro w2 _; left; simp [listLe]
    | cons a l1 ih =>
      intro w2 hlen
      cases w2 with
      | nil => simp at hlen
      | cons b l2 =>
        simp only [listLe]
        by_cases hlt : a < b
        · left; rw [if_pos hlt]
        · by_cases heq : a = b
          · subst heq
            simp only [lt_irrefl, ↓reduceIte, beq_self_eq_true]
            exact ih l2 (by simpa using hlen)
          · right; rw [if_pos (by omega)]
  have hrevComp_invol : ∀ (w : List ℕ), (∀ x ∈ w, 1 ≤ x ∧ x ≤ r) → revComp r (revComp r w) = w := by
    intro w hw
    unfold revComp
    rw [← List.map_reverse, List.reverse_reverse, List.map_map]
    have hcomp : ∀ x ∈ w, r + 1 - (r + 1 - x) = x := fun x hx => by have := hw x hx; omega
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left fun x hx => by simp [hcomp x hx]
  -- Helper: check `allOkEdges r s t Q` when `Q` is obtained by cutting `lb` at `k0` satisfying `hk0_rule`!
  have hQ1_allOk : s0 + t0 ≤ r + 1 → allOkEdges r s0 t0 Q1 := by
    intro hsum
    apply hallOk_of_edges
    intro a b hab
    have hcode_in : edgeCode a b ∈ ((List.finRange r).filter (· != k0)).map fun k => edgeCode (qa0 k) (qb0 k) :=
      hQ1_edges.subset (by rw [p9_edgeCodes_eq_map_zip]; exact List.mem_map.mpr ⟨(a, b), hab, rfl⟩)
    rcases List.mem_map.mp hcode_in with ⟨k, _, hkcode⟩
    have hm := p9_mem_zip_tail_imp_mem hab
    have ha := mem_iota1.mp (hQ1_perm.subset hm.1)
    have hb := mem_iota1.mp (hQ1_perm.subset hm.2)
    have hqa := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[k.1]'(by rw [hQ0len]; exact k.2) ∈ lb0.Qcyc from List.getElem_mem _))
    have hqb := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[(k.1 + 1) % r]'(by rw [hQ0len]; exact Nat.mod_lt _ (by omega)) ∈ lb0.Qcyc from List.getElem_mem _))
    have hab_eq : (a = qa0 k ∧ b = qb0 k) ∨ (a = qb0 k ∧ b = qa0 k) :=
      (p9_edgeCode_inj hqa.1 (by omega) hqb.1 (by omega) ha.1 (by omega) hb.1 (by omega) hkcode).elim
        (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩) (fun h => Or.inr ⟨h.2.symm, h.1.symm⟩)
    unfold okEdge
    by_cases hd1 : (if a ≤ b then b - a else a - b) = 1
    · have hkc : isConsec k := by
        dsimp only [isConsec]
        rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hd1
        · split_ifs at hd1 ⊢ <;> omega
      rcases hk0_rule with ⟨hk0c, hk0min⟩ | ⟨_, hnoc⟩
      · have ht0_eq : t0 = s0 + 1 := by
          dsimp only [isConsec, s0, t0] at hk0c ⊢
          split_ifs at hk0c ⊢ <;> omega
        have hdk : distEnd k0 ≤ distEnd k := hk0min k hkc
        have hd0 : distEnd k0 = s0 := by
          dsimp only [distEnd, s0, t0] at hsum ⊢
          split_ifs at hsum ⊢ <;> omega
        have hdk_eq : distEnd k = min (if a ≤ b then a else b) (r - (if a ≤ b then a else b)) := by
          dsimp only [distEnd]
          rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · by_cases hle : qa0 k ≤ qb0 k <;> by_cases hle2 : qb0 k ≤ qa0 k <;> simp [hle, hle2] <;> omega
        have hm_rng : s0 ≤ (if a ≤ b then a else b) ∧ (if a ≤ b then a else b) ≤ r - s0 := by
          rw [hd0, hdk_eq] at hdk; omega
        simp only [hd1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [if_neg (by omega)]
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
        exact hm_rng
      · exact (hnoc k hkc).elim
    · have hbne : ((if a ≤ b then b - a else a - b) != 1) = true := by simp [hd1]
      simp [hbne]
  -- Helper: finish `wasRev = false` or `wasRev = true` from `happly_canon`!
  have hrev_consec : ∀ k : Fin r,
      let lbR := reversePathBundle lb0
      let a := lbR.Qcyc[k.1]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact k.2)
      let b := lbR.Qcyc[(k.1 + 1) % r]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega))
      (if a ≤ b then b - a else a - b) = 1 → 3 ≤ (lbR.clink k).length := by
    intro k
    dsimp only
    intro hd1
    have hqa := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[k.1]'(by rw [hQ0len]; exact k.2) ∈ lb0.Qcyc from List.getElem_mem _))
    have hqb := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[(k.1 + 1) % r]'(by rw [hQ0len]; exact Nat.mod_lt _ (by omega)) ∈ lb0.Qcyc from List.getElem_mem _))
    have hQrev0 : (reversePathBundle lb0).Qcyc = lb0.Qcyc.map fun x => r + 1 - x := rfl
    change 3 ≤ (lb0.clink k).length
    apply hconsecLong k
    simp only [hQrev0, List.getElem_map] at hd1
    split_ifs at hd1 ⊢ <;> omega
  have hrev_noEnd : ∀ k : Fin r, 3 ≤ ((reversePathBundle lb0).clink k).length →
      let lbR := reversePathBundle lb0
      let a := lbR.Qcyc[k.1]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact k.2)
      let b := lbR.Qcyc[(k.1 + 1) % r]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega))
      a ≠ 1 ∧ a ≠ r ∧ b ≠ 1 ∧ b ≠ r := by
    intro k h3
    have hno := hnoEndLong k h3
    have hqa := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[k.1]'(by rw [hQ0len]; exact k.2) ∈ lb0.Qcyc from List.getElem_mem _))
    have hqb := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[(k.1 + 1) % r]'(by rw [hQ0len]; exact Nat.mod_lt _ (by omega)) ∈ lb0.Qcyc from List.getElem_mem _))
    have hQrev0 : (reversePathBundle lb0).Qcyc = lb0.Qcyc.map fun x => r + 1 - x := rfl
    simp only [hQrev0, List.getElem_map]; omega
  -- Helper: extract `(E)` witness on `lb0` from `Q1 = [2, 7, 6, 1, 4, 5, 8, 3]` (unreversed) OR `revComp 8 Q1 = [2, 7, 6, 1, 4, 5, 8, 3]` (reversed)!
  have hE_unrev : r = 8 → Q1 = [2, 7, 6, 1, 4, 5, 8, 3] →
      (∃ k14 : Fin r, (lb0.clink k14).length = 2 ∧
        edgeCode (qa0 k14) (qb0 k14) = edgeCode 1 4) ∧
      (∃ k67 : Fin r, 3 ≤ (lb0.clink k67).length ∧
        edgeCode (qa0 k67) (qb0 k67) = edgeCode 6 7) := by
    intro hr8_eq hQ1E
    have h14_in : edgeCode 1 4 ∈ ((List.finRange r).filter (· != k0)).map fun k => edgeCode (qa0 k) (qb0 k) :=
      hQ1_edges.subset (by rw [hQ1E]; decide)
    have h67_in : edgeCode 6 7 ∈ ((List.finRange r).filter (· != k0)).map fun k => edgeCode (qa0 k) (qb0 k) :=
      hQ1_edges.subset (by rw [hQ1E]; decide)
    rcases List.mem_map.mp h14_in with ⟨k14, _, hk14⟩
    rcases List.mem_map.mp h67_in with ⟨k67, _, hk67⟩
    refine ⟨⟨k14, ?_, hk14⟩, ⟨k67, ?_, hk67⟩⟩
    · have hc2 := (lb0.hclink k14).1
      by_contra hne2
      have h3 : 3 ≤ (lb0.clink k14).length := by omega
      have hno := hnoEndLong k14 h3
      have ha := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[k14.1]'(by rw [hQ0len]; exact k14.2) ∈ lb0.Qcyc from List.getElem_mem _))
      have hb := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[(k14.1 + 1) % r]'(by rw [hQ0len]; exact Nat.mod_lt _ (by omega)) ∈ lb0.Qcyc from List.getElem_mem _))
      rcases p9_edgeCode_inj ha.1 (by omega) hb.1 (by omega) (by omega) (by omega) (by omega) (by omega) hk14 with
        ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
    · apply hconsecLong k67
      have ha := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[k67.1]'(by rw [hQ0len]; exact k67.2) ∈ lb0.Qcyc from List.getElem_mem _))
      have hb := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[(k67.1 + 1) % r]'(by rw [hQ0len]; exact Nat.mod_lt _ (by omega)) ∈ lb0.Qcyc from List.getElem_mem _))
      rcases p9_edgeCode_inj ha.1 (by omega) hb.1 (by omega) (by omega) (by omega) (by omega) (by omega) hk67 with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; simp)
  -- Dispatch into unreversed (`s0 + t0 < r + 1` or (`s0 + t0 = r + 1` and `listLe Q1 (revComp r Q1)`))
  -- vs reversed (`s0 + t0 > r + 1` or (`s0 + t0 = r + 1` and `¬ listLe Q1 (revComp r Q1)`))!
  by_cases huse_orig : s0 + t0 < r + 1 ∨ (s0 + t0 = r + 1 ∧ listLe Q1 (revComp r Q1) = true)
  · have hsum : s0 + t0 ≤ r + 1 := by omega
    have hcanon : IsCanonWord r s0 t0 Q1 :=
      ⟨hr4, hr8, hs0_bounds.1, hs0_bounds.2.1, hs0_bounds.2.2, hsum,
       hQ1_perm, hQ1_hd, hQ1_lst, hQ1_allOk hsum, fun heq => by
         rcases huse_orig with hlt | ⟨_, hle⟩; omega; exact hle⟩
    have hQ1ends_k0 : (Q1.head? = some (qa0 k0) ∧ Q1.getLast? = some (qb0 k0)) ∨
        (Q1.head? = some (qb0 k0) ∧ Q1.getLast? = some (qa0 k0)) := by
      dsimp only [Q1]; split_ifs
      · exact Or.inr ⟨hQraw_hd, hQraw_lst⟩
      · exact Or.inl ⟨by rw [List.head?_reverse]; exact hQraw_lst, by rw [List.getLast?_reverse]; exact hQraw_hd⟩
    rcases happly_canon lb0 k0 Q1 s0 t0 hconsecLong hnoEndLong hk0_long hcanon hQ1ends_k0 hQ1_edges with hcov | ⟨hr8_eq, hQ1E⟩
    · exact Or.inl hcov
    · exact Or.inr ⟨hr8_eq, hE_unrev hr8_eq hQ1E⟩
  · -- Reversed path bundle `lbR = reversePathBundle lb0`, word `Q2 = revComp r Q1`, endpoints `s2 = r + 1 - t0`, `t2 = r + 1 - s0`!
    let lbR := reversePathBundle lb0
    let Q2 := revComp r Q1
    let s2 := r + 1 - t0
    let t2 := r + 1 - s0
    have hQ1rng : ∀ x ∈ Q1, 1 ≤ x ∧ x ≤ r := fun x hx => mem_iota1.mp (hQ1_perm.subset hx)
    have hs2_bounds : 2 ≤ s2 ∧ s2 < t2 ∧ t2 < r ∧ s2 + t2 ≤ r + 1 := by
      have : r + 1 ≤ s0 + t0 := by
        by_contra hlt; exact huse_orig (Or.inl (by omega))
      dsimp only [s2, t2]; omega
    have hQ2_perm : Q2.Perm (iota1 r) := by
      have hmap : ((iota1 r).map fun x => r + 1 - x).Perm (iota1 r) := by
        have hnd : ((iota1 r).map fun x => r + 1 - x).Nodup := by
          rw [List.nodup_map_iff_inj_on (nodup_iota1 r)]
          intro a ha b hb heq; have ha' := mem_iota1.mp ha; have hb' := mem_iota1.mp hb; omega
        rw [List.perm_iff_count]; intro x
        by_cases hx : x ∈ iota1 r
        · have hx' := mem_iota1.mp hx
          have hxm : x ∈ (iota1 r).map fun y => r + 1 - y :=
            List.mem_map.mpr ⟨r + 1 - x, mem_iota1.mpr ⟨by omega, by omega⟩, by omega⟩
          rw [le_antisymm (List.nodup_iff_count_le_one.mp hnd x) (List.count_pos_iff.mpr hxm),
              le_antisymm (List.nodup_iff_count_le_one.mp (nodup_iota1 r) x) (List.count_pos_iff.mpr hx)]
        · have hxm : x ∉ (iota1 r).map fun y => r + 1 - y := fun h => by
            rcases List.mem_map.mp h with ⟨y, hy, rfl⟩
            have hy' := mem_iota1.mp hy; exact hx (mem_iota1.mpr ⟨by omega, by omega⟩)
          rw [List.count_eq_zero.mpr hxm, List.count_eq_zero.mpr hx]
      exact (((List.reverse_perm Q1).trans hQ1_perm).map _).trans hmap
    have hQ2_hd : Q2.head? = some s2 := by
      unfold Q2 revComp
      rw [List.head?_map, List.head?_reverse, hQ1_lst]; rfl
    have hQ2_lst : Q2.getLast? = some t2 := by
      unfold Q2 revComp
      rw [List.getLast?_map, List.getLast?_reverse, hQ1_hd]; rfl
    have hQ2_edges : (edgeCodes Q2).Perm (((List.finRange r).filter (· != k0)).map fun k =>
        edgeCode (lbR.Qcyc[k.1]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact k.2))
          (lbR.Qcyc[(k.1 + 1) % r]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega)))) := by
      have hmap_ec : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x ∧ x ≤ r) →
          edgeCodes (l.map fun x => r + 1 - x) = (edgeCodes l).map fun c =>
            let u := c / 16; let v := c % 16; edgeCode (r + 1 - u) (r + 1 - v) := fun l hl => by
        induction l with
        | nil => simp [edgeCodes]
        | cons a t ih =>
          cases t with
          | nil => simp [edgeCodes]
          | cons b s =>
            have ha := hl a List.mem_cons_self
            have hb := hl b (List.mem_cons_of_mem a List.mem_cons_self)
            simp only [List.map_cons, edgeCodes]
            congr 1
            · unfold edgeCode
              split_ifs <;> omega
            · exact ih fun x hx => hl x (List.mem_cons_of_mem a hx)
      let fcode : ℕ → ℕ := fun c => edgeCode (r + 1 - c / 16) (r + 1 - c % 16)
      have h1 : edgeCodes Q2 = (edgeCodes Q1.reverse).map fcode :=
        hmap_ec Q1.reverse (fun x hx => hQ1rng x (List.mem_reverse.mp hx))
      rw [h1]
      refine (((p9_edgeCodes_reverse Q1).trans hQ1_edges).map fcode).trans ?_
      rw [List.map_map]
      have hcongr : ∀ k ∈ (List.finRange r).filter (· != k0),
          fcode (edgeCode (qa0 k) (qb0 k)) =
            edgeCode (lbR.Qcyc[k.1]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact k.2))
              (lbR.Qcyc[(k.1 + 1) % r]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega))) := by
        intro k _
        have ha := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[k.1]'(by rw [hQ0len]; exact k.2) ∈ lb0.Qcyc from List.getElem_mem _))
        have hb := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[(k.1 + 1) % r]'(by rw [hQ0len]; exact Nat.mod_lt _ (by omega)) ∈ lb0.Qcyc from List.getElem_mem _))
        have hQrevR : lbR.Qcyc = lb0.Qcyc.map fun x => r + 1 - x := rfl
        simp only [fcode, hQrevR, List.getElem_map, qa0, qb0, edgeCode]
        split_ifs <;> omega
      exact List.Perm.of_eq (List.map_congr_left fun k hk => hcongr k hk)
    have hQ2_allOk : allOkEdges r s2 t2 Q2 := by
      apply hallOk_of_edges
      intro a b hab
      have hcode_in : edgeCode a b ∈ ((List.finRange r).filter (· != k0)).map fun k =>
          edgeCode (lbR.Qcyc[k.1]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact k.2))
            (lbR.Qcyc[(k.1 + 1) % r]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega))) :=
        hQ2_edges.subset (by rw [p9_edgeCodes_eq_map_zip]; exact List.mem_map.mpr ⟨(a, b), hab, rfl⟩)
      rcases List.mem_map.mp hcode_in with ⟨k, _, hkcode⟩
      have hm := p9_mem_zip_tail_imp_mem hab
      have ha := mem_iota1.mp (hQ2_perm.subset hm.1)
      have hb := mem_iota1.mp (hQ2_perm.subset hm.2)
      have hqa := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[k.1]'(by rw [hQ0len]; exact k.2) ∈ lb0.Qcyc from List.getElem_mem _))
      have hqb := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[(k.1 + 1) % r]'(by rw [hQ0len]; exact Nat.mod_lt _ (by omega)) ∈ lb0.Qcyc from List.getElem_mem _))
      have hQrevR : lbR.Qcyc = lb0.Qcyc.map fun x => r + 1 - x := rfl
      simp only [hQrevR, List.getElem_map] at hkcode
      have hab_eq : (a = r + 1 - qa0 k ∧ b = r + 1 - qb0 k) ∨ (a = r + 1 - qb0 k ∧ b = r + 1 - qa0 k) :=
        (p9_edgeCode_inj (by omega) (by omega) (by omega) (by omega) ha.1 (by omega) hb.1 (by omega) hkcode).elim
          (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩) (fun h => Or.inr ⟨h.2.symm, h.1.symm⟩)
      unfold okEdge
      by_cases hd1 : (if a ≤ b then b - a else a - b) = 1
      · have hkc : isConsec k := by
          dsimp only [isConsec]
          rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (split_ifs at hd1 ⊢ <;> omega)
        rcases hk0_rule with ⟨hk0c, hk0min⟩ | ⟨_, hnoc⟩
        · have ht0_eq : t0 = s0 + 1 := by
            dsimp only [isConsec, s0, t0] at hk0c ⊢
            split_ifs at hk0c ⊢ <;> omega
          have ht2_eq : t2 = s2 + 1 := by dsimp only [s2, t2]; omega
          have hdk : distEnd k0 ≤ distEnd k := hk0min k hkc
          have hd0 : distEnd k0 = s2 := by
            have hsum_ge : r + 1 ≤ s0 + t0 := by
              by_contra hlt; exact huse_orig (Or.inl (by omega))
            have hm_eq : (if qa0 k0 ≤ qb0 k0 then qa0 k0 else qb0 k0) = s0 := by
              dsimp only [s0]; split_ifs <;> omega
            dsimp only [distEnd, s2]
            rw [hm_eq]; omega
          have hdk_eq : distEnd k = min (if a ≤ b then a else b) (r - (if a ≤ b then a else b)) := by
            dsimp only [distEnd]
            rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (split_ifs at hd1 ⊢ <;> omega)
          have hm_rng : s2 ≤ (if a ≤ b then a else b) ∧ (if a ≤ b then a else b) ≤ r - s2 := by
            rw [hd0, hdk_eq] at hdk; omega
          simp only [hd1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rw [if_neg (by omega)]
          simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
          exact hm_rng
        · exact (hnoc k hkc).elim
      · have hbne : ((if a ≤ b then b - a else a - b) != 1) = true := by simp [hd1]
        simp [hbne]
    have hQ2_tie : s2 + t2 = r + 1 → listLe Q2 (revComp r Q2) = true := by
      intro hsum_eq
      rw [hrevComp_invol Q1 hQ1rng]
      have hnot_le : listLe Q1 Q2 ≠ true := fun hle => huse_orig (Or.inr ⟨by dsimp only [s2, t2] at hsum_eq; omega, hle⟩)
      have hlen_eq : Q1.length = Q2.length := by simp [Q2, revComp]
      rcases hlistLe_total Q1 Q2 hlen_eq with h1 | h2
      · exact (hnot_le h1).elim
      · exact h2
    have hcanon2 : IsCanonWord r s2 t2 Q2 :=
      ⟨hr4, hr8, hs2_bounds.1, hs2_bounds.2.1, hs2_bounds.2.2.1, hs2_bounds.2.2.2,
       hQ2_perm, hQ2_hd, hQ2_lst, hQ2_allOk, hQ2_tie⟩
    have hQ2ends_k0 : (Q2.head? = some (lbR.Qcyc[k0.1]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact k0.2)) ∧
          Q2.getLast? = some (lbR.Qcyc[(k0.1 + 1) % r]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega)))) ∨
        (Q2.head? = some (lbR.Qcyc[(k0.1 + 1) % r]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega))) ∧
          Q2.getLast? = some (lbR.Qcyc[k0.1]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact k0.2))) := by
      rw [hQ2_hd, hQ2_lst]
      have hQrevR : lbR.Qcyc = lb0.Qcyc.map fun x => r + 1 - x := rfl
      simp only [hQrevR, List.getElem_map, s2, t2, s0, t0]
      split_ifs
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    rcases happly_canon lbR k0 Q2 s2 t2 hrev_consec hrev_noEnd hk0_long hcanon2 hQ2ends_k0 hQ2_edges with
      hcov | ⟨hr8_eq, hQ2E⟩
    · exact Or.inl hcov
    · -- Reversed `(E)`: `5-8` in `Q2` maps to `4-1 = 1-4` on `lb0`, and cut `(2, 3)` maps to `(7, 6) = 6-7` on `lb0`!
      right
      refine ⟨hr8_eq, ?_, ?_⟩
      · have h58_in : edgeCode 5 8 ∈ ((List.finRange r).filter (· != k0)).map fun k =>
            edgeCode (lbR.Qcyc[k.1]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact k.2))
              (lbR.Qcyc[(k.1 + 1) % r]'(by rw [lbR.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega))) :=
          hQ2_edges.subset (by rw [hQ2E]; decide)
        rcases List.mem_map.mp h58_in with ⟨k14, _, hk14⟩
        have hQrevR : lbR.Qcyc = lb0.Qcyc.map fun x => r + 1 - x := rfl
        simp only [hQrevR, List.getElem_map] at hk14
        have ha := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[k14.1]'(by rw [hQ0len]; exact k14.2) ∈ lb0.Qcyc from List.getElem_mem _))
        have hb := mem_iota1.mp (lb0.hQperm.subset (show lb0.Qcyc[(k14.1 + 1) % r]'(by rw [hQ0len]; exact Nat.mod_lt _ (by omega)) ∈ lb0.Qcyc from List.getElem_mem _))
        have hk14_orig : edgeCode (qa0 k14) (qb0 k14) = edgeCode 1 4 := by
          rcases p9_edgeCode_inj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hk14 with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hqa1 : qa0 k14 = 4 := by dsimp [qa0]; omega
            have hqb1 : qb0 k14 = 1 := by dsimp [qb0]; omega
            rw [hqa1, hqb1, p9_edgeCode_symm]
          · have hqa1 : qa0 k14 = 1 := by dsimp [qa0]; omega
            have hqb1 : qb0 k14 = 4 := by dsimp [qb0]; omega
            rw [hqa1, hqb1]
        refine ⟨k14, ?_, hk14_orig⟩
        have hc2 := (lb0.hclink k14).1
        by_contra hne2
        have hno := hnoEndLong k14 (by omega)
        rcases p9_edgeCode_inj ha.1 (by omega) hb.1 (by omega) (by omega) (by omega) (by omega) (by omega) hk14_orig with
          ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
      · -- Cut `(s2, t2) = (2, 3)` maps under `i |-> 9 - i` to `{6, 7}` on `lb0`, which is `k0` (already long)!
        have hs2_2 : s2 = 2 := by have := hQ2_hd; rw [hQ2E] at this; exact (Option.some.inj this).symm
        have ht2_3 : t2 = 3 := by have := hQ2_lst; rw [hQ2E] at this; exact (Option.some.inj this).symm
        have hk0_67 : edgeCode (qa0 k0) (qb0 k0) = edgeCode 6 7 := by
          dsimp only [s2, t2, s0, t0] at hs2_2 ht2_3
          split_ifs at hs2_2 ht2_3
          · have h1 : qb0 k0 = 6 := by omega
            have h2 : qa0 k0 = 7 := by omega
            rw [h1, h2, p9_edgeCode_symm]
          · have h1 : qa0 k0 = 6 := by omega
            have h2 : qb0 k0 = 7 := by omega
            rw [h1, h2]
        exact ⟨k0, hk0_long, hk0_67⟩

/-- Master `r <= 8` link-bundle solver: handles `r = 1, 2, 3` directly and `4 <= r <= 8` via
    parallel-link swap, extreme-contact cut, and `canonical_table_or_E`. -/
private lemma long_cycle_core {P C : List V} (hpatch : Patch P [C])
    (hmeet : ∃ v, v ∈ P ∧ v ∈ C)
    (hr8 : (P.filter fun v => decide (v ∈ C)).length ≤ 8)
    (hP8 : (P.filter fun v => decide (v ∈ C)).length = 8 → P.length = 8)
    (hout : ∃ w ∈ C, w ∉ P) :
    PathCover (bag P [C]) 2 ∨
    (let K := P.filter fun v => decide (v ∈ C)
     ∃ hK8 : K.length = 8, P.length = 8 ∧
      s(K[0]'(by omega), K[3]'(by omega)) ∈ cycleSteps C ∧
      ∃ e' : V, e' ∉ P ∧ s(K[6]'(by omega), e') ∈ cycleSteps C) := by
  let K := P.filter fun v => decide (v ∈ C)
  have hKpos : 1 ≤ K.length := by
    obtain ⟨v, hvP, hvC⟩ := hmeet
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hvP, decide_eq_true hvC⟩)
  have hC := hpatch.2.2.1.1 C List.mem_cons_self
  by_cases hr2 : K.length ≤ 2
  · -- `r = 1` or `r = 2`: the first contact `v1 = K[0]` along `P` has a cycle neighbour `y ∉ P`!
    left
    have hKne : K ≠ [] := by intro h0; rw [h0] at hKpos; simp at hKpos
    have hK_cls : P.filter (fun v => @decide (v ∈ C) (Classical.propDecidable _)) = K :=
      List.filter_congr fun v _ => by by_cases hv : v ∈ C <;> simp [hv]
    obtain ⟨Ltail, _, _, ⟨hLne, _, hLlast, hLnoC⟩, _, _, _, _, _, _, _, _⟩ :=
      split_list_at_contacts (· ∈ C) P hpatch.2.1 (by rwa [hK_cls])
    let v1 := K.head hKne
    have hv1K : v1 ∈ K := List.head_mem hKne
    have hv1P : v1 ∈ P := (List.mem_filter.mp hv1K).1
    have hv1C : v1 ∈ C := of_decide_eq_true (List.mem_filter.mp hv1K).2
    -- Split `P = L1 ++ v1 :: R1` at the first contact `v1`, where `L1` misses `C`!
    obtain ⟨L1, R1, hPeq⟩ := List.append_of_mem hv1P
    have hL1_noC : ∀ w ∈ L1, w ∉ C := by
      intro w hwL hwC
      have hPflt : (L1 ++ v1 :: R1).filter (fun v => decide (v ∈ C)) =
          L1.filter (fun v => decide (v ∈ C)) ++ v1 :: R1.filter (fun v => decide (v ∈ C)) := by
        simp [List.filter_append, hv1C]
      have hwflt : w ∈ L1.filter (fun v => decide (v ∈ C)) :=
        List.mem_filter.mpr ⟨hwL, decide_eq_true hwC⟩
      have hL1flt_ne : L1.filter (fun v => decide (v ∈ C)) ≠ [] := List.ne_nil_of_mem hwflt
      have hKhd_in : K.head hKne ∈ L1.filter (fun v => decide (v ∈ C)) := by
        have h1 : K = L1.filter (fun v => decide (v ∈ C)) ++ v1 :: R1.filter (fun v => decide (v ∈ C)) := by
          simpa [K, hPeq] using hPflt
        cases hlf : L1.filter (fun v => decide (v ∈ C)) with
        | nil => exact (hL1flt_ne hlf).elim
        | cons u ut =>
          have hhd_eq : K.head hKne = u := by simp [h1, hlf]
          rw [hhd_eq]; simp
      have hv1_in_L1 : v1 ∈ L1 := (List.mem_filter.mp hKhd_in).1
      have hnd := List.nodup_append.mp (hPeq ▸ hpatch.2.1)
      exact hnd.2.2 v1 hv1_in_L1 v1 List.mem_cons_self rfl
    obtain ⟨y1, y2, hy1C, hy2C, hy12, hy1v, hy2v, hynbr⟩ := cycle_two_nbrs hC.1 hC.2 hv1C
    have hex_y : ∃ y, y ∉ P ∧ s(v1, y) ∈ cycleSteps C := by
      by_cases hy1P : y1 ∈ P
      · by_cases hy2P : y2 ∈ P
        · exfalso
          have hsub : ({v1, y1, y2} : Finset V) ⊆ K.toFinset := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact List.mem_toFinset.mpr hv1K
            · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hy1P, decide_eq_true hy1C⟩)
            · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hy2P, decide_eq_true hy2C⟩)
          have hcard3 : ({v1, y1, y2} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [Ne.symm hy1v, Ne.symm hy2v]), Finset.card_pair hy12]
          have hle := Finset.card_le_card hsub
          rw [hcard3, List.toFinset_card_of_nodup (List.Nodup.filter _ hpatch.2.1)] at hle
          dsimp only [K] at hr2; omega
        · exact ⟨y2, hy2P, (hynbr y2).mpr (Or.inr rfl)⟩
      · exact ⟨y1, hy1P, (hynbr y1).mpr (Or.inl rfl)⟩
    obtain ⟨y, hyP, hvy⟩ := hex_y
    exact p9_first_contact_cut_left hpatch hPeq hL1_noC hyP hvy
  · -- `3 <= r <= 8`: build the `LinkBundle` and swap consecutive links!
    have hr3 : 3 ≤ K.length := by omega
    obtain ⟨lb0, hlbl0, hplink_len2, hhasLong0, hclink_steps, hclink_offP⟩ :=
      mk_link_bundle hpatch hr3 hr8 hout
    obtain ⟨lb1, hlbl1, hQ1eq, _, hclink_noSwap, _, hhasLong1, hconsecLong1⟩ :=
      swap_consecutive_links hpatch.2.2.2 lb0 hhasLong0
    have hQ1len : lb1.Qcyc.length = K.length := by rw [lb1.hQperm.length_eq, length_iota1]
    -- Helper: if ANY long cycle link on `lb1` touches `1` (or `r`), rebuild `(P', C')` and apply `p9_first_contact_cut_left`!
    have hcut_end : ∀ (lb : LinkBundle V K.length (bag P [C])) (k : Fin K.length),
        3 ≤ (lb.clink k).length →
        (lb.Qcyc[k.1]'(by rw [lb.hQperm.length_eq, length_iota1]; exact k.2) = 1 ∨
         lb.Qcyc[(k.1 + 1) % K.length]'(by rw [lb.hQperm.length_eq, length_iota1]; exact Nat.mod_lt _ (by omega)) = 1) →
        PathCover (bag P [C]) 2 := by
      intro lb k hlong htouch
      obtain ⟨P', C', R', hpatch', hbag', hP'split, hLnoC', hP'mem, hC'mem, hC'steps⟩ :=
        rebuild_patch_of_bundle hpatch.2.2.2 lb
      obtain ⟨hc2, _, hcne, hchd, hclst⟩ := lb.hclink k
      have hy_ex : ∃ y ∈ linkInt (lb.clink k), s(lb.lbl 1, y) ∈ steps (lb.clink k) := by
        rcases htouch with h1 | h2
        · obtain ⟨x, R0, hceq, hxint, _, _⟩ := link_len_ge3_exists_int hcne (by simpa [h1] using hchd) hclst hlong
          exact ⟨x, hxint, by rw [hceq]; simp [steps]⟩
        · have hrev_ne : (lb.clink k).reverse ≠ [] := by simpa using hcne
          have hrev_hd : (lb.clink k).reverse.head hrev_ne = lb.lbl 1 := by
            simpa [List.head_reverse, h2] using hclst
          have hrev_lst : (lb.clink k).reverse.getLast hrev_ne =
              lb.lbl (lb.Qcyc[k.1]'(by rw [lb.hQperm.length_eq, length_iota1]; exact k.2)) := by
            simpa [List.getLast_reverse] using hchd
          obtain ⟨x, R0, hceq, hxint, _, _⟩ :=
            link_len_ge3_exists_int hrev_ne hrev_hd hrev_lst (by simpa using hlong)
          rw [linkInt_reverse, List.mem_reverse] at hxint
          have hst : s(lb.lbl 1, x) ∈ steps (lb.clink k).reverse := by rw [hceq]; simp [steps]
          have hst' : s(lb.lbl 1, x) ∈ steps (lb.clink k) := by
            have := Multiset.mem_coe.mpr hst
            rw [steps_reverse_multiset] at this
            exact Multiset.mem_coe.mp this
          exact ⟨x, hxint, hst'⟩
      obtain ⟨y, hyint, hsy⟩ := hy_ex
      have hy_notP' : y ∉ P' := by
        intro hyP'
        have hInt_parts := List.nodup_append.mp lb.hIntNd
        have hInt_lpc := List.nodup_append.mp hInt_parts.1
        have hy_cint : y ∈ (List.finRange K.length).flatMap fun j => linkInt (lb.clink j) :=
          List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hyint⟩
        rcases (hP'mem y).mp hyP' with h1 | ⟨i, hi1, hir, rfl⟩ | h3 | h4
        · exact hInt_lpc.2.2 y (by simp [h1]) y hy_cint rfl
        · exact lb.hIntOff (lb.lbl i) (by simp [hy_cint]) i hi1 hir rfl
        · exact hInt_lpc.2.2 y (by simp [h3]) y hy_cint rfl
        · exact hInt_parts.2.2 y (by simp [hy_cint]) y h4 rfl
      have hsy_C' : s(lb.lbl 1, y) ∈ cycleSteps C' := by
        have hm : s(lb.lbl 1, y) ∈ (↑(cycleSteps C') : Multiset (Sym2 V)) := by
          rw [hC'steps, Multiset.mem_coe, List.mem_flatMap]
          exact ⟨k, List.mem_finRange k, hsy⟩
        exact Multiset.mem_coe.mp hm
      rw [← hbag']
      exact p9_first_contact_cut_left hpatch' hP'split hLnoC' hy_notP' hsy_C'
    by_cases htouch1 : ∃ k : Fin K.length, 3 ≤ (lb1.clink k).length ∧
        (lb1.Qcyc[k.1]'(by rw [hQ1len]; exact k.2) = 1 ∨
         lb1.Qcyc[(k.1 + 1) % K.length]'(by rw [hQ1len]; exact Nat.mod_lt _ (by omega)) = 1)
    · obtain ⟨k, hkl, hkt⟩ := htouch1
      exact Or.inl (hcut_end lb1 k hkl hkt)
    · by_cases htouchR : ∃ k : Fin K.length, 3 ≤ (lb1.clink k).length ∧
          (lb1.Qcyc[k.1]'(by rw [hQ1len]; exact k.2) = K.length ∨
           lb1.Qcyc[(k.1 + 1) % K.length]'(by rw [hQ1len]; exact Nat.mod_lt _ (by omega)) = K.length)
      · obtain ⟨k, hkl, hkt⟩ := htouchR
        let lbR := reversePathBundle lb1
        refine Or.inl (hcut_end lbR k hkl ?_)
        have hQrev : lbR.Qcyc = lb1.Qcyc.map fun x => K.length + 1 - x := rfl
        simp only [hQrev, List.getElem_map]
        rcases hkt with h1 | h2
        · left; rw [h1]; omega
        · right; rw [h2]; omega
      · -- No long cycle link touches `1` or `r`! In particular `r >= 4` (for `r = 3`, every edge touches `1` or `3`!).
        push Not at htouch1 htouchR
        have hr4 : 4 ≤ K.length := by
          obtain ⟨k, hkl⟩ := hhasLong1
          have ha := mem_iota1.mp (lb1.hQperm.subset (show lb1.Qcyc[k.1]'(by rw [hQ1len]; exact k.2) ∈ lb1.Qcyc from List.getElem_mem _))
          have hb := mem_iota1.mp (lb1.hQperm.subset (show lb1.Qcyc[(k.1 + 1) % K.length]'(by rw [hQ1len]; exact Nat.mod_lt _ (by omega)) ∈ lb1.Qcyc from List.getElem_mem _))
          have h1 := htouch1 k hkl; have h2 := htouchR k hkl
          have hne_ab : lb1.Qcyc[k.1]'(by rw [hQ1len]; exact k.2) ≠
              lb1.Qcyc[(k.1 + 1) % K.length]'(by rw [hQ1len]; exact Nat.mod_lt _ (by omega)) := by
            intro hEq
            have hfin : (⟨k.1, by rw [hQ1len]; exact k.2⟩ : Fin lb1.Qcyc.length) =
                ⟨(k.1 + 1) % K.length, by rw [hQ1len]; exact Nat.mod_lt _ (by omega)⟩ :=
              List.nodup_iff_injective_getElem.mp (lb1.hQperm.nodup_iff.mpr (nodup_iota1 K.length)) hEq
            have hv : k.1 = (k.1 + 1) % K.length := congrArg Fin.val hfin
            have hk : k.1 < K.length := k.2
            by_cases hlt : k.1 + 1 < K.length
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have : k.1 + 1 = K.length := by omega
              rw [this, Nat.mod_self] at hv; omega
          set a0 := lb1.Qcyc[k.1]'(by rw [hQ1len]; exact k.2)
          set b0 := lb1.Qcyc[(k.1 + 1) % K.length]'(by rw [hQ1len]; exact Nat.mod_lt _ (by omega))
          have h1a : a0 ≠ 1 := h1.1
          have h1b : b0 ≠ 1 := h1.2
          have h2a : a0 ≠ K.length := h2.1
          have h2b : b0 ≠ K.length := h2.2
          have ha1 : 1 ≤ a0 ∧ a0 ≤ K.length := ha
          have hb1 : 1 ≤ b0 ∧ b0 ≤ K.length := hb
          have hne : a0 ≠ b0 := hne_ab
          omega
        have hnoEnd1 : ∀ k : Fin K.length, 3 ≤ (lb1.clink k).length →
            let a := lb1.Qcyc[k.1]'(by rw [hQ1len]; exact k.2)
            let b := lb1.Qcyc[(k.1 + 1) % K.length]'(by rw [hQ1len]; exact Nat.mod_lt _ (by omega))
            a ≠ 1 ∧ a ≠ K.length ∧ b ≠ 1 ∧ b ≠ K.length := fun k hkl =>
          ⟨(htouch1 k hkl).1, (htouchR k hkl).1, (htouch1 k hkl).2, (htouchR k hkl).2⟩
        rcases canonical_table_or_E hr4 lb1 hhasLong1 hconsecLong1 hnoEnd1 with
          hcov | ⟨hK8, ⟨k14, hk14_len2, hk14_code⟩, ⟨k67, hk67_long, hk67_code⟩⟩
        · exact Or.inl hcov
        · -- `r = 8` exceptional `(E)`: `P.length = 8 = K.length` forces every `plink` to have length 2,
          -- so no swap occurred (`lb1.clink = lb0.clink`) and both `(E)` witnesses lift directly to `C`!
          right
          have hP8eq : P.length = 8 := hP8 hK8
          have hK8' : K.length = 8 := hK8
          have hK8_flt : (P.filter fun v => decide (v ∈ C)).length = 8 := hK8'
          have hall_p2 : ∀ i, 1 ≤ i → i < K.length → (lb0.plink i).length = 2 :=
            fun i hi1 hir => hplink_len2 i hi1 hir (hP8eq.trans hK8.symm)
          have hk14_eq : lb1.clink k14 = lb0.clink k14 := hclink_noSwap k14 hall_p2
          have hk67_eq : lb1.clink k67 = lb0.clink k67 := hclink_noSwap k67 hall_p2
          refine ⟨hK8', hP8eq, ?_, ?_⟩
          · -- `s(K[0], K[3]) ∈ cycleSteps C` from `k14` having length 2!
            obtain ⟨_, _, hcne, hchd, hclst⟩ := lb1.hclink k14
            have hceq := link_eq_endpoints_of_len2 hcne hchd hclst hk14_len2
            have ha := mem_iota1.mp (lb1.hQperm.subset (show lb1.Qcyc[k14.1]'(by rw [hQ1len]; exact k14.2) ∈ lb1.Qcyc from List.getElem_mem _))
            have hb := mem_iota1.mp (lb1.hQperm.subset (show lb1.Qcyc[(k14.1 + 1) % K.length]'(by rw [hQ1len]; exact Nat.mod_lt _ (by omega)) ∈ lb1.Qcyc from List.getElem_mem _))
            have hsym : s(lb1.lbl (lb1.Qcyc[k14.1]'(by rw [hQ1len]; exact k14.2)),
                lb1.lbl (lb1.Qcyc[(k14.1 + 1) % K.length]'(by rw [hQ1len]; exact Nat.mod_lt _ (by omega)))) =
                s(K[0]'(by omega), K[3]'(by omega)) := by
              have h1 := hlbl0 1 (by omega) (by omega)
              have h4 := hlbl0 4 (by omega) (by omega)
              rw [hlbl1]
              rcases p9_edgeCode_inj ha.1 (by omega) hb.1 (by omega) (by omega) (by omega) (by omega) (by omega) hk14_code with
                ⟨h1', h4'⟩ | ⟨h4', h1'⟩
              · rw [h1', h4', h1, h4]
              · rw [h4', h1', h1, h4, Sym2.eq_swap]
            have hstep_in : s(K[0]'(by omega), K[3]'(by omega)) ∈ steps (lb0.clink k14) := by
              rw [← hk14_eq, hceq, ← hsym]; exact List.mem_singleton.mpr rfl
            exact hclink_steps k14 _ hstep_in
          · -- `∃ e' ∉ P, s(K[6], e') ∈ cycleSteps C` from `k67` having length >= 3!
            obtain ⟨_, _, hcne, hchd, hclst⟩ := lb1.hclink k67
            have ha := mem_iota1.mp (lb1.hQperm.subset (show lb1.Qcyc[k67.1]'(by rw [hQ1len]; exact k67.2) ∈ lb1.Qcyc from List.getElem_mem _))
            have hb := mem_iota1.mp (lb1.hQperm.subset (show lb1.Qcyc[(k67.1 + 1) % K.length]'(by rw [hQ1len]; exact Nat.mod_lt _ (by omega)) ∈ lb1.Qcyc from List.getElem_mem _))
            have h7 : lb0.lbl 7 = K[6]'(by omega) := hlbl0 7 (by omega) (by omega)
            rcases p9_edgeCode_inj ha.1 (by omega) hb.1 (by omega) (by omega) (by omega) (by omega) (by omega) hk67_code with
              ⟨h6', h7'⟩ | ⟨h7', h6'⟩
            · -- `lb1.clink k67` ends at `lbl 7 = K[6]`: reverse to read the interior neighbour of `K[6]`!
              have hrev_ne : (lb1.clink k67).reverse ≠ [] := by simpa using hcne
              have hrev_hd : (lb1.clink k67).reverse.head hrev_ne = K[6]'(by omega) := by
                rw [List.head_reverse, hclst, h7', hlbl1, h7]
              have hrev_lst : (lb1.clink k67).reverse.getLast hrev_ne = lb1.lbl 6 := by
                simpa [List.getLast_reverse, h6'] using hchd
              obtain ⟨e', _, hceq, he'int, _, _⟩ :=
                link_len_ge3_exists_int hrev_ne hrev_hd hrev_lst (by simpa using hk67_long)
              rw [linkInt_reverse, List.mem_reverse, hk67_eq] at he'int
              have hst : s(K[6]'(by omega), e') ∈ steps (lb0.clink k67) := by
                have h1 : s(K[6]'(by omega), e') ∈ steps (lb1.clink k67).reverse := by rw [hceq]; simp [steps]
                have h2 := Multiset.mem_coe.mpr h1
                rw [steps_reverse_multiset, hk67_eq] at h2
                exact Multiset.mem_coe.mp h2
              exact ⟨e', hclink_offP k67 e' he'int, hclink_steps k67 _ hst⟩
            · -- `lb1.clink k67` starts at `lbl 7 = K[6]`!
              have hchd7 : (lb1.clink k67).head hcne = K[6]'(by omega) := by
                rw [hchd, h7', hlbl1, h7]
              obtain ⟨e', _, hceq, he'int, _, _⟩ :=
                link_len_ge3_exists_int hcne hchd7 hclst hk67_long
              rw [hk67_eq] at he'int
              have hst : s(K[6]'(by omega), e') ∈ steps (lb0.clink k67) := by
                rw [← hk67_eq, hceq]; simp [steps]
              exact ⟨e', hclink_offP k67 e' he'int, hclink_steps k67 _ hst⟩

/-- **Long-Cycle Lemma (`r <= 7`):** A simple path `P` and an edge-disjoint simple cycle `C`
    meeting in `1 <= r <= 7` vertices with a cycle vertex off `P` decompose into `2` simple paths. -/
theorem long_cycle_le7 {P C : List V} (hpatch : Patch P [C])
    (hmeet : ∃ v, v ∈ P ∧ v ∈ C)
    (hr7 : (P.filter fun v => decide (v ∈ C)).length ≤ 7)
    (hout : ∃ w ∈ C, w ∉ P) :
    PathCover (bag P [C]) 2 := by
  rcases long_cycle_core hpatch hmeet (by omega) (fun h => by omega) hout with hcov | ⟨h8, _⟩
  · exact hcov
  · omega

/-- **Long-Cycle Lemma (`P.length <= 7`):** Convenient wrapper when the path itself has at most `7` vertices. -/
theorem long_cycle_path_le7 {P C : List V} (hpatch : Patch P [C])
    (hmeet : ∃ v, v ∈ P ∧ v ∈ C) (hP7 : P.length ≤ 7) (hout : ∃ w ∈ C, w ∉ P) :
    PathCover (bag P [C]) 2 :=
  long_cycle_le7 hpatch hmeet (le_trans (List.length_filter_le _ _) hP7) hout

/-- **Eight-Contact Long-Cycle Lemma (`(E)` Alternative):** For an `8`-vertex path
    `P = [v1, v2, v3, v4, v5, v6, v7, v8]` and an edge-disjoint cycle `C` meeting `P` with an
    outside vertex, either `2` paths suffice or `s(v1, v4) ∈ cycleSteps C` and `v7` has a cycle
    neighbour off `P`. -/
theorem long_cycle_8_or_E {v1 v2 v3 v4 v5 v6 v7 v8 : V} {C : List V}
    (hpatch : Patch [v1, v2, v3, v4, v5, v6, v7, v8] [C])
    (hmeet : ∃ v, v ∈ ([v1, v2, v3, v4, v5, v6, v7, v8] : List V) ∧ v ∈ C)
    (hout : ∃ w ∈ C, w ∉ ([v1, v2, v3, v4, v5, v6, v7, v8] : List V)) :
    PathCover (bag [v1, v2, v3, v4, v5, v6, v7, v8] [C]) 2 ∨
    (s(v1, v4) ∈ cycleSteps C ∧
      ∃ e' : V, e' ∉ ([v1, v2, v3, v4, v5, v6, v7, v8] : List V) ∧ s(v7, e') ∈ cycleSteps C) := by
  let P : List V := [v1, v2, v3, v4, v5, v6, v7, v8]
  have hr8 : (P.filter fun v => decide (v ∈ C)).length ≤ 8 :=
    le_trans (List.length_filter_le _ _) (by simp [P])
  rcases long_cycle_core hpatch hmeet hr8 (fun _ => by simp) hout with hcov | ⟨hK8, _, h14, he'⟩
  · exact Or.inl hcov
  · right
    -- When `K.length = 8 = P.length`, `K = P`!
    have hKeq : P.filter (fun v => decide (v ∈ C)) = P := by
      have hsub := List.filter_sublist (l := P) (p := fun v => decide (v ∈ C))
      exact hsub.eq_of_length (by simpa [P] using hK8)
    simpa [hKeq, P] using And.intro h14 he'

end LongCycleLinks



/-! ## Section 2: Four-Cycle, Five-Cycle, Six-Cycle, and Seven-Cycle Patch Lemmas -/

section FourCyclesAndSixCycles

variable {V : Type*}

private lemma p9_patch_no_path_edge_in_head {p S : List V} {C' : List (List V)}
    (hpatch : Patch p (S :: C')) {e : Sym2 V} (he : e ∈ steps p) :
    e ∉ cycleSteps S := by
  intro hS
  have hnd := Multiset.nodup_add.mp hpatch.2.2.2
  have hmem : e ∈ cyclesBag (S :: C') := by
    simp only [cyclesBag, List.flatMap_cons, Multiset.mem_coe, List.mem_append]
    exact Or.inl hS
  exact Multiset.disjoint_left.mp hnd.2.2 (Multiset.mem_coe.mpr he) hmem

private lemma p9_patch_no_path_edge_in_mem {p : List V} {C : List (List V)}
    (hpatch : Patch p C) {S : List V} (hS : S ∈ C) {e : Sym2 V} (he : e ∈ steps p) :
    e ∉ cycleSteps S := by
  obtain ⟨C', hperm, _⟩ := extract_cycle hS
  exact p9_patch_no_path_edge_in_head (patch_perm hpatch hperm) he

private lemma p9_cyclePatch_tail {S : List V} {C' : List (List V)}
    (hcp : CyclePatch (S :: C')) : CyclePatch C' := by
  refine ⟨fun c hc => hcp.1 c (List.mem_cons_of_mem S hc), ?_⟩
  have hnd := hcp.2
  simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hnd
  exact (Multiset.nodup_add.mp hnd).2.1

private lemma p9_cycles_edge_disjoint {C : List (List V)} (hcp : CyclePatch C)
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (hij : i ≠ j)
    {e : Sym2 V} (hei : e ∈ cycleSteps C[i]) : e ∉ cycleSteps C[j] := by
  intro hej
  have hnd := hcp.2
  -- Extract `C[i]` and `C[j]` from `C` using `List.getElem` uniqueness of positions!
  have hmem_pair : ∀ (l : List (List V)) (a b : ℕ) (ha : a < l.length) (hb : b < l.length) (hab : a ≠ b),
      (cyclesBag l).Nodup → e ∈ cycleSteps l[a] → e ∉ cycleSteps l[b] := by
    intro l
    induction l with
    | nil => intro a _ ha; simp at ha
    | cons S rest ih =>
      intro a b ha hb hab hndS h1 h2
      simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hndS
      obtain ⟨_, hrest_nd, hdisj⟩ := Multiset.nodup_add.mp hndS
      cases a with
      | zero =>
        cases b with
        | zero => exact hab rfl
        | succ b' =>
          have hmem : e ∈ cyclesBag rest := by
            simp only [cyclesBag, Multiset.mem_coe, List.mem_flatMap]
            exact ⟨rest[b']'(by simp at hb; omega), List.getElem_mem _, h2⟩
          exact Multiset.disjoint_left.mp hdisj (Multiset.mem_coe.mpr h1) hmem
      | succ a' =>
        cases b with
        | zero =>
          have hmem : e ∈ cyclesBag rest := by
            simp only [cyclesBag, Multiset.mem_coe, List.mem_flatMap]
            exact ⟨rest[a']'(by simp at ha; omega), List.getElem_mem _, h1⟩
          exact Multiset.disjoint_left.mp hdisj (Multiset.mem_coe.mpr h2) hmem
        | succ b' =>
          exact ih a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega) hrest_nd h1 h2
  exact hmem_pair C i j hi hj hij hnd hei hej

private lemma p9_peel_from_head {a v : V} {r S : List V} {C' : List (List V)} {k : ℕ}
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
    refine ⟨by simp, List.nodup_cons.mpr ⟨hv_not, hpatch.2.1⟩, p9_cyclePatch_tail hpatch.2.2.1, ?_⟩
    have hnd := hpatch.2.2.2
    change (bag (a :: r) (S :: C')).Nodup at hnd
    rw [← hbag_eq] at hnd
    exact (Multiset.nodup_add.mp hnd).2.1
  rw [← hbag_eq]
  exact pathCover_cons (by omega) hond (hnext hpatch')

private lemma p9_omission_from_missing_head {a b y : V} {r S : List V} {C' : List (List V)} {k : ℕ}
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
      subst hub; rfl
  have hbag_eq : ↑(steps (a :: o)) + bag (y :: b :: r) C' = bag (a :: b :: r) (S :: C') := by
    simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, hsteps_ao,
      steps_cons_cons, ← Multiset.cons_coe, hobag, Sym2.eq_swap (a := y) (b := b)]
    simp only [Multiset.cons_add, Multiset.add_cons]
    ac_rfl
  have hpatch' : Patch (y :: b :: r) C' := by
    have hbr_nd : (b :: r).Nodup := (List.nodup_cons.mp hpatch.2.1).2
    have hy_notbr : y ∉ b :: r := fun h => hy_not (List.mem_cons_of_mem a h)
    refine ⟨by simp, List.nodup_cons.mpr ⟨hy_notbr, hbr_nd⟩, p9_cyclePatch_tail hpatch.2.2.1, ?_⟩
    have hnd := hpatch.2.2.2
    change (bag (a :: b :: r) (S :: C')).Nodup at hnd
    rw [← hbag_eq] at hnd
    exact (Multiset.nodup_add.mp hnd).2.1
  rw [← hbag_eq]
  exact pathCover_cons (by simp only [List.length_cons]; omega)
    (List.nodup_cons.mpr ⟨ha_noto, hond⟩) (hnext hpatch')

/-- Two-cycle omission split at the head `e` of `e :: r` with any remaining cycle list `C'`. -/
private lemma p9_two_cycle_omission_split {e z q : V} {r S T : List V} {C' : List (List V)} {k : ℕ}
    (hpatch : Patch (e :: r) (S :: T :: C'))
    (hSez : s(e, z) ∈ cycleSteps S) (hz_notT : z ∉ T)
    (hTeq : s(e, q) ∈ cycleSteps T) (hq_not : q ∉ e :: r)
    (hnext : Patch (q :: e :: r) C' → PathCover (bag (q :: e :: r) C') k) :
    PathCover (bag (e :: r) (S :: T :: C')) (k + 2) := by
  have hS := hpatch.2.2.1.1 S (by simp)
  have hT := hpatch.2.2.1.1 T (by simp)
  obtain ⟨oS, hoSlen, hoSnd, _, _, hoSbag⟩ := open_cycle_at_edge hS.1 hS.2 hSez
  obtain ⟨oT, hoTlen, hoTnd, hoTm, ⟨hoTne, hoThd, _⟩, hoTbag⟩ := open_cycle_at_edge hT.1 hT.2 hTeq
  have hz_notoT : z ∉ oT := fun h => hz_notT ((hoTm z).mp h)
  have hsteps_zoT : steps (z :: oT) = s(z, e) :: steps oT := by
    cases oT with
    | nil => exact (hoTne rfl).elim
    | cons u t =>
      have hue : u = e := by simpa using hoThd
      subst hue; rfl
  have hbag_eq : ↑(steps oS) + (↑(steps (z :: oT)) + bag (q :: e :: r) C') =
      bag (e :: r) (S :: T :: C') := by
    simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, hsteps_zoT, steps_cons_cons,
      ← Multiset.cons_coe, hoSbag, hoTbag, Sym2.eq_swap (a := z) (b := e), Sym2.eq_swap (a := q) (b := e)]
    simp only [Multiset.cons_add, Multiset.add_cons]
    ac_rfl
  have hpatch' : Patch (q :: e :: r) C' := by
    refine ⟨by simp, List.nodup_cons.mpr ⟨hq_not, hpatch.2.1⟩,
      p9_cyclePatch_tail (p9_cyclePatch_tail hpatch.2.2.1), ?_⟩
    have hnd := hpatch.2.2.2
    change (bag (e :: r) (S :: T :: C')).Nodup at hnd
    rw [← hbag_eq] at hnd
    exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnd).2.1).2.1
  rw [← hbag_eq]
  exact pathCover_cons (by omega) hoSnd
    (pathCover_cons (by simp only [List.length_cons]; omega)
      (List.nodup_cons.mpr ⟨hz_notoT, hoTnd⟩) (hnext hpatch'))

/-- Open cycle `S` at `s(a, b)` and cycle `T` at `s(b, c)` to prepend `[c, b]` to `a :: r`. -/
private lemma p9_two_step_peel_head {a b c : V} {r S T : List V} {C' : List (List V)} {k : ℕ}
    (hpatch : Patch (a :: r) (S :: T :: C'))
    (hb_not : b ∉ a :: r) (hc_not : c ∉ a :: r) (hcb : c ≠ b)
    (hSab : s(a, b) ∈ cycleSteps S) (hTbc : s(b, c) ∈ cycleSteps T)
    (hnext : Patch (c :: b :: a :: r) C' → PathCover (bag (c :: b :: a :: r) C') k) :
    PathCover (bag (a :: r) (S :: T :: C')) (k + 2) := by
  refine p9_peel_from_head hpatch hb_not hSab fun hpatch1 => ?_
  have hc_not1 : c ∉ b :: a :: r := by
    simp only [List.mem_cons, not_or]; exact ⟨hcb, by simpa using hc_not⟩
  exact p9_peel_from_head hpatch1 hc_not1 hTbc hnext

/-- Helper: extract 2 distinct cycles from a list `C`. -/
private lemma p9_extract_two {C : List (List V)} {S T : List V}
    (hS : S ∈ C) (hT : T ∈ C) (hST : S ≠ T) :
    ∃ C' : List (List V), C.Perm (S :: T :: C') ∧ C'.length + 2 = C.length := by
  obtain ⟨C1, hperm1, hlen1⟩ := extract_cycle hS
  have hT1 : T ∈ C1 := by
    rcases List.mem_cons.mp (hperm1.mem_iff.mp hT) with rfl | h
    · exact (hST rfl).elim
    · exact h
  obtain ⟨C2, hperm2, hlen2⟩ := extract_cycle hT1
  exact ⟨C2, hperm1.trans (List.Perm.cons S hperm2), by omega⟩

/-- Helper: permute a `Fin 4`-indexed list `[C 0, C 1, C 2, C 3]` to put distinct `(i, j, k, l)` first. -/
private lemma p9_perm_four_of_fin4 {C : Fin 4 → List V} {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ([C 0, C 1, C 2, C 3] : List (List V)).Perm [C i, C j, C k, C l] := by
  have h1 : ([0, 1, 2, 3] : List (Fin 4)).Perm [i, j, k, l] := by
    have hnd1 : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
    have hnd2 : ([i, j, k, l] : List (Fin 4)).Nodup := by
      simp [List.nodup_cons, hij, hik, hil, hjk, hjl, hkl]
    have hall : ∀ x : Fin 4, x ∈ ([i, j, k, l] : List (Fin 4)) := fun x => by
      have hsub : ([i, j, k, l] : List (Fin 4)).toFinset = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [List.toFinset_card_of_nodup hnd2]; simp
      exact List.mem_toFinset.mp (hsub ▸ Finset.mem_univ x)
    rw [List.perm_iff_count]; intro x
    have hx1 : x ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases x <;> simp
    rw [le_antisymm (List.nodup_iff_count_le_one.mp hnd1 x) (List.count_pos_iff.mpr hx1),
        le_antisymm (List.nodup_iff_count_le_one.mp hnd2 x) (List.count_pos_iff.mpr (hall x))]
  simpa using h1.map C

/-- Helper: given a 4-element `Fin 4` index `i0`, find the 3 other distinct indices `i1, i2, i3`. -/
private lemma p9_fin4_others (i0 : Fin 4) :
    ∃ i1 i2 i3 : Fin 4, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i0 ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
  fin_cases i0
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Helper: given distinct `i, j : Fin 4`, find the other 2 distinct indices `k, l`. -/
private lemma p9_fin4_other_two {i j : Fin 4} (hij : i ≠ j) :
    ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 600000 in
/-- Helper for `path4_four_cycles`: handle the 5-vertex path `[t, a, b, c, d]` with 2 cycles `[R, S]`
    when we open `S` at `s(d, z)` (`z ∉ [t, a, b, c, d]`) and either `R` has an outside vertex
    (`long_cycle_path_le7`) OR `R` uses only `s(a, d)` among `{s(a, c), s(a, d), s(b, d)}`! -/
private lemma p9_tabcd_open_S_finish {t a b c d z : V} {R S : List V}
    (hpatch : Patch [t, a, b, c, d] [R, S])
    (hcomm : (b ∈ R ∧ b ∈ S) ∨ (c ∈ R ∧ c ∈ S))
    (haR : a ∈ R) (hdR : d ∈ R)
    (hz_not : z ∉ ([t, a, b, c, d] : List V)) (hSdz : s(d, z) ∈ cycleSteps S)
    (hsafe : (∃ w ∈ R, w ∉ ([t, a, b, c, d, z] : List V)) ∨
      (s(a, c) ∉ cycleSteps R ∧ s(b, d) ∉ cycleSteps R ∧ s(a, d) ∈ cycleSteps R)) :
    PathCover (bag [t, a, b, c, d] [R, S]) 3 := by
  -- Peel `S` at the tail `d` using `z` (`patch_reverse` + `p9_peel_from_head`)!
  have hperm_RS : ([R, S] : List (List V)).Perm [S, R] := List.Perm.swap _ _ _
  have hpatch_rev : Patch [d, c, b, a, t] [S, R] := patch_perm (patch_reverse hpatch) hperm_RS
  have hz_not_rev : z ∉ ([d, c, b, a, t] : List V) := fun h => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    exact hz_not (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; tauto)
  rw [← bag_reverse, bag_perm hperm_RS]
  refine p9_peel_from_head hpatch_rev hz_not_rev hSdz fun hpatch6 => ?_
  have hpatch6_fwd : Patch [t, a, b, c, d, z] [R] := by
    simpa using patch_reverse hpatch6
  rw [← bag_reverse]
  change PathCover (bag [t, a, b, c, d, z] [R]) 2
  by_cases hout : ∃ w ∈ R, w ∉ ([t, a, b, c, d, z] : List V)
  · exact long_cycle_path_le7 hpatch6_fwd ⟨a, by simp, haR⟩ (by simp) hout
  · rcases hsafe with h1 | ⟨hno_ac, hno_bd, had⟩
    · exact (hout h1).elim
    · -- `R ⊆ {t, a, b, c, d, z}`, `s(a, d) ∈ cycleSteps R`, `s(a, c), s(b, d) ∉ cycleSteps R`!
      push Not at hout
      have hR := hpatch6_fwd.2.2.1.1 R List.mem_cons_self
      have hno_ta : s(t, a) ∉ cycleSteps R := p9_patch_no_path_edge_in_head hpatch6_fwd (by simp [steps])
      have hno_ab : s(a, b) ∉ cycleSteps R := p9_patch_no_path_edge_in_head hpatch6_fwd (by simp [steps])
      have hno_bc : s(b, c) ∉ cycleSteps R := p9_patch_no_path_edge_in_head hpatch6_fwd (by simp [steps])
      have hno_cd : s(c, d) ∉ cycleSteps R := p9_patch_no_path_edge_in_head hpatch6_fwd (by simp [steps])
      have hno_dz : s(d, z) ∉ cycleSteps R := p9_patch_no_path_edge_in_head hpatch6_fwd (by simp [steps])
      have hnd6 := hpatch6_fwd.2.1
      have hta : t ≠ a := by intro h; rw [h] at hnd6; simp at hnd6
      have htb : t ≠ b := by intro h; rw [h] at hnd6; simp at hnd6
      have htc : t ≠ c := by intro h; rw [h] at hnd6; simp at hnd6
      have htd : t ≠ d := by intro h; rw [h] at hnd6; simp at hnd6
      have htz : t ≠ z := by intro h; rw [h] at hnd6; simp at hnd6
      have hab : a ≠ b := by intro h; rw [h] at hnd6; simp at hnd6
      have hac : a ≠ c := by intro h; rw [h] at hnd6; simp at hnd6
      have had_ne : a ≠ d := by intro h; rw [h] at hnd6; simp at hnd6
      have haz : a ≠ z := by intro h; rw [h] at hnd6; simp at hnd6
      have hbc : b ≠ c := by intro h; rw [h] at hnd6; simp at hnd6
      have hbd : b ≠ d := by intro h; rw [h] at hnd6; simp at hnd6
      have hbz : b ≠ z := by intro h; rw [h] at hnd6; simp at hnd6
      have hcd : c ≠ d := by intro h; rw [h] at hnd6; simp at hnd6
      have hcz : c ≠ z := by intro h; rw [h] at hnd6; simp at hnd6
      have hdz : d ≠ z := by intro h; rw [h] at hnd6; simp at hnd6
      -- Show `a` MUST see `z` on `R`, and `d` MUST see `t` on `R`!
      have haz_R : s(a, z) ∈ cycleSteps R := by
        obtain ⟨u1, u2, hu1R, hu2R, hu12, hu1a, hu2a, hunbr⟩ := cycle_two_nbrs hR.1 hR.2 haR
        have h1 : ∀ u, s(a, u) ∈ cycleSteps R → u = d ∨ u = z := fun u hu => by
          have huW := hout u (mem_of_mem_cycleSteps hu).2
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at huW
          rcases huW with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hno_ta (by rwa [Sym2.eq_swap])).elim
          · rcases (hunbr u).mp hu with h | h
            · exact (hu1a h.symm).elim
            · exact (hu2a h.symm).elim
          · exact (hno_ab hu).elim
          · exact (hno_ac hu).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hu1_e := (hunbr u1).mpr (Or.inl rfl)
        have hu2_e := (hunbr u2).mpr (Or.inr rfl)
        rcases h1 u1 hu1_e with rfl | rfl <;> rcases h1 u2 hu2_e with rfl | rfl
        · exact (hu12 rfl).elim
        · exact hu2_e
        · exact hu1_e
        · exact (hu12 rfl).elim
      have hdt_R : s(d, t) ∈ cycleSteps R := by
        obtain ⟨u1, u2, hu1R, hu2R, hu12, hu1d, hu2d, hunbr⟩ := cycle_two_nbrs hR.1 hR.2 hdR
        have h1 : ∀ u, s(d, u) ∈ cycleSteps R → u = a ∨ u = t := fun u hu => by
          have huW := hout u (mem_of_mem_cycleSteps hu).2
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at huW
          rcases huW with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact (hno_bd (by rwa [Sym2.eq_swap])).elim
          · exact (hno_cd (by rwa [Sym2.eq_swap])).elim
          · rcases (hunbr u).mp hu with h | h
            · exact (hu1d h.symm).elim
            · exact (hu2d h.symm).elim
          · exact (hno_dz hu).elim
        have hu1_e := (hunbr u1).mpr (Or.inl rfl)
        have hu2_e := (hunbr u2).mpr (Or.inr rfl)
        rcases h1 u1 hu1_e with rfl | rfl <;> rcases h1 u2 hu2_e with rfl | rfl
        · exact (hu12 rfl).elim
        · exact hu2_e
        · exact hu1_e
        · exact (hu12 rfl).elim
      -- Helper: if 5 distinct vertices form a 5-cycle inside `R`, then `cycleSteps R` IS that 5-cycle!
      have h5cyc_eq : ∀ {v1 v2 v3 v4 v5 : V},
          ([v1, v2, v3, v4, v5] : List V).Nodup →
          s(v1, v2) ∈ cycleSteps R → s(v2, v3) ∈ cycleSteps R → s(v3, v4) ∈ cycleSteps R →
          s(v4, v5) ∈ cycleSteps R → s(v5, v1) ∈ cycleSteps R →
          (↑(cycleSteps R) : Multiset (Sym2 V)) =
            ↑([s(v1, v2), s(v2, v3), s(v3, v4), s(v4, v5), s(v5, v1)] : List (Sym2 V)) := by
        intro v1 v2 v3 v4 v5 hnd5 h12 h23 h34 h45 h51
        have hPclosed : ∀ x ∈ R, x ∈ ([v1, v2, v3, v4, v5] : List V) → ∀ w, s(x, w) ∈ cycleSteps R →
            w ∈ ([v1, v2, v3, v4, v5] : List V) := by
          intro x hxR hx5 w hxw
          have htwo : ∀ (u : V) {p q : V}, u ∈ R → p ≠ q → s(u, p) ∈ cycleSteps R →
              s(u, q) ∈ cycleSteps R → s(u, w) ∈ cycleSteps R → w = p ∨ w = q := fun u p q huR hpq hup huq huw => by
            obtain ⟨y1, y2, _, _, hy12, _, _, hynbr⟩ := cycle_two_nbrs hR.1 hR.2 huR
            have hp' := (hynbr p).mp hup; have hq' := (hynbr q).mp huq; have hw' := (hynbr w).mp huw
            rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl <;> tauto
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx5 ⊢
          rcases hx5 with rfl | rfl | rfl | rfl | rfl
          · have hne : v2 ≠ v5 := by intro h; rw [h] at hnd5; simp at hnd5
            rcases htwo x hxR hne h12 (by rwa [Sym2.eq_swap]) hxw with rfl | rfl <;> tauto
          · have hne : v1 ≠ v3 := by intro h; rw [h] at hnd5; simp at hnd5
            rcases htwo x hxR hne (by rwa [Sym2.eq_swap]) h23 hxw with rfl | rfl <;> tauto
          · have hne : v2 ≠ v4 := by intro h; rw [h] at hnd5; simp at hnd5
            rcases htwo x hxR hne (by rwa [Sym2.eq_swap]) h34 hxw with rfl | rfl <;> tauto
          · have hne : v3 ≠ v5 := by intro h; rw [h] at hnd5; simp at hnd5
            rcases htwo x hxR hne (by rwa [Sym2.eq_swap]) h45 hxw with rfl | rfl <;> tauto
          · have hne : v4 ≠ v1 := by intro h; rw [h] at hnd5; simp at hnd5
            rcases htwo x hxR hne (by rwa [Sym2.eq_swap]) h51 hxw with rfl | rfl <;> tauto
        have hRsub5 : ∀ x ∈ R, x ∈ ([v1, v2, v3, v4, v5] : List V) :=
          cycle_closed_subset hR.1 hR.2 (· ∈ ([v1, v2, v3, v4, v5] : List V))
            ⟨v1, (mem_of_mem_cycleSteps h12).1, by simp⟩ hPclosed
        have hRlen5 : R.length = 5 := by
          have hsub1 : R.toFinset ⊆ ([v1, v2, v3, v4, v5] : List V).toFinset := fun x hx =>
            List.mem_toFinset.mpr (hRsub5 x (List.mem_toFinset.mp hx))
          have hsub2 : ([v1, v2, v3, v4, v5] : List V).toFinset ⊆ R.toFinset := fun x hx => by
            simp only [List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact (mem_of_mem_cycleSteps h12).1
            · exact (mem_of_mem_cycleSteps h12).2
            · exact (mem_of_mem_cycleSteps h23).2
            · exact (mem_of_mem_cycleSteps h34).2
            · exact (mem_of_mem_cycleSteps h45).2
          have hcard := congrArg Finset.card (Finset.Subset.antisymm hsub1 hsub2)
          rw [List.toFinset_card_of_nodup hR.2, List.toFinset_card_of_nodup hnd5] at hcard
          simpa using hcard
        have he5_nd : ([s(v1, v2), s(v2, v3), s(v3, v4), s(v4, v5), s(v5, v1)] : List (Sym2 V)).Nodup := by
          have h12' : v1 ≠ v2 := by intro h; rw [h] at hnd5; simp at hnd5
          have h13' : v1 ≠ v3 := by intro h; rw [h] at hnd5; simp at hnd5
          have h14' : v1 ≠ v4 := by intro h; rw [h] at hnd5; simp at hnd5
          have h15' : v1 ≠ v5 := by intro h; rw [h] at hnd5; simp at hnd5
          have h23' : v2 ≠ v3 := by intro h; rw [h] at hnd5; simp at hnd5
          have h24' : v2 ≠ v4 := by intro h; rw [h] at hnd5; simp at hnd5
          have h25' : v2 ≠ v5 := by intro h; rw [h] at hnd5; simp at hnd5
          have h34' : v3 ≠ v4 := by intro h; rw [h] at hnd5; simp at hnd5
          have h35' : v3 ≠ v5 := by intro h; rw [h] at hnd5; simp at hnd5
          have h45' : v4 ≠ v5 := by intro h; rw [h] at hnd5; simp at hnd5
          simp [List.nodup_cons, h12', h13', h14', h15', h23', h24', h25', h34', h35', h45',
            h12'.symm, h13'.symm, h14'.symm, h15'.symm]
        have hcs_nd : (cycleSteps R).Nodup := by
          have h1 := hpatch6_fwd.2.2.1.2
          simp only [cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil, Multiset.coe_nodup] at h1
          exact h1
        have hcs_len : (cycleSteps R).length = 5 := by
          unfold cycleSteps; rw [steps_length, List.length_append, List.length_take, hRlen5]; omega
        have hsub_e : ([s(v1, v2), s(v2, v3), s(v3, v4), s(v4, v5), s(v5, v1)] : List (Sym2 V)).toFinset ⊆
            (cycleSteps R).toFinset := fun e he => by
          simp only [List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at he ⊢
          rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption
        have hfeq : ([s(v1, v2), s(v2, v3), s(v3, v4), s(v4, v5), s(v5, v1)] : List (Sym2 V)).toFinset =
            (cycleSteps R).toFinset := Finset.eq_of_subset_of_card_le hsub_e (by
          rw [List.toFinset_card_of_nodup he5_nd, List.toFinset_card_of_nodup hcs_nd, hcs_len]; simp)
        apply Multiset.coe_eq_coe.mpr
        rw [List.perm_iff_count]; intro e
        by_cases he : e ∈ cycleSteps R
        · have he5 : e ∈ ([s(v1, v2), s(v2, v3), s(v3, v4), s(v4, v5), s(v5, v1)] : List (Sym2 V)) :=
            List.mem_toFinset.mp (hfeq.symm ▸ List.mem_toFinset.mpr he)
          rw [le_antisymm (List.nodup_iff_count_le_one.mp hcs_nd e) (List.count_pos_iff.mpr he),
              le_antisymm (List.nodup_iff_count_le_one.mp he5_nd e) (List.count_pos_iff.mpr he5)]
        · have he5 : e ∉ ([s(v1, v2), s(v2, v3), s(v3, v4), s(v4, v5), s(v5, v1)] : List (Sym2 V)) := fun h =>
            he (List.mem_toFinset.mp (hfeq ▸ List.mem_toFinset.mpr h))
          rw [List.count_eq_zero.mpr he, List.count_eq_zero.mpr he5]
      rcases hcomm with ⟨hbR, _⟩ | ⟨hcR, _⟩
      · -- Common vertex `b`: `b`'s two neighbours on `R` MUST be `t` and `z` -> `R = a-d-t-b-z`!
        obtain ⟨u1, u2, _, _, hu12, hu1b, hu2b, hunbr⟩ := cycle_two_nbrs hR.1 hR.2 hbR
        have h1 : ∀ u, s(b, u) ∈ cycleSteps R → u = t ∨ u = z := fun u hu => by
          have huW := hout u (mem_of_mem_cycleSteps hu).2
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at huW
          rcases huW with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hno_ab (by rwa [Sym2.eq_swap])).elim
          · rcases (hunbr u).mp hu with h | h
            · exact (hu1b h.symm).elim
            · exact (hu2b h.symm).elim
          · exact (hno_bc hu).elim
          · exact (hno_bd hu).elim
          · exact Or.inr rfl
        have hbt_R : s(b, t) ∈ cycleSteps R := by
          rcases h1 u1 ((hunbr u1).mpr (Or.inl rfl)) with rfl | rfl <;>
            rcases h1 u2 ((hunbr u2).mpr (Or.inr rfl)) with rfl | rfl
          · exact (hu12 rfl).elim
          · exact (hunbr u1).mpr (Or.inl rfl)
          · exact (hunbr u2).mpr (Or.inr rfl)
          · exact (hu12 rfl).elim
        have hbz_R : s(b, z) ∈ cycleSteps R := by
          rcases h1 u1 ((hunbr u1).mpr (Or.inl rfl)) with rfl | rfl <;>
            rcases h1 u2 ((hunbr u2).mpr (Or.inr rfl)) with rfl | rfl
          · exact (hu12 rfl).elim
          · exact (hunbr u2).mpr (Or.inr rfl)
          · exact (hunbr u1).mpr (Or.inl rfl)
          · exact (hu12 rfl).elim
        have hRbag := h5cyc_eq (v1 := a) (v2 := d) (v3 := t) (v4 := b) (v5 := z)
          (by simp [List.nodup_cons, had_ne, hta.symm, hab, haz, htd.symm, hbd.symm, hdz, htb, htz, hbz])
          had hdt_R (by rwa [Sym2.eq_swap]) hbz_R (by rwa [Sym2.eq_swap])
        -- Two explicit paths `[c, d, a, z, b, t]` and `[c, b, a, t, d, z]`!
        refine ⟨[[c, d, a, z, b, t], [c, b, a, t, d, z]], by simp, ?_, ?_⟩
        · intro q hq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
          rcases hq with rfl | rfl
          · exact ⟨by simp, by simp [List.nodup_cons, hcd, hac.symm, hcz, hbc.symm, htc.symm, had_ne.symm, hdz, hbd.symm, htd.symm, haz, hab, hta.symm, hbz.symm, htz.symm, htb.symm]⟩
          · exact ⟨by simp, by simp [List.nodup_cons, hbc.symm, hac.symm, htc.symm, hcd, hcz, hab.symm, htb.symm, hbd, hbz, hta.symm, had_ne, haz, htd, htz, hdz]⟩
        · simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add, hRbag]
          simp only [steps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
          simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.add_zero, Multiset.add_cons,
            Sym2.eq_swap (a := d) (b := a), Sym2.eq_swap (a := z) (b := b), Sym2.eq_swap (a := b) (b := t),
            Sym2.eq_swap (a := c) (b := b), Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := a) (b := t),
            Sym2.eq_swap (a := t) (b := d), Sym2.eq_swap (a := z) (b := a)]
          simp only [← Multiset.singleton_add]
          ac_rfl
      · -- Common vertex `c`: `c`'s two neighbours on `R` MUST be `t` and `z` -> `R = a-d-t-c-z`!
        obtain ⟨u1, u2, _, _, hu12, hu1c, hu2c, hunbr⟩ := cycle_two_nbrs hR.1 hR.2 hcR
        have h1 : ∀ u, s(c, u) ∈ cycleSteps R → u = t ∨ u = z := fun u hu => by
          have huW := hout u (mem_of_mem_cycleSteps hu).2
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at huW
          rcases huW with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hno_ac (by rwa [Sym2.eq_swap])).elim
          · exact (hno_bc (by rwa [Sym2.eq_swap])).elim
          · rcases (hunbr u).mp hu with h | h
            · exact (hu1c h.symm).elim
            · exact (hu2c h.symm).elim
          · exact (hno_cd hu).elim
          · exact Or.inr rfl
        have hct_R : s(c, t) ∈ cycleSteps R := by
          rcases h1 u1 ((hunbr u1).mpr (Or.inl rfl)) with rfl | rfl <;>
            rcases h1 u2 ((hunbr u2).mpr (Or.inr rfl)) with rfl | rfl
          · exact (hu12 rfl).elim
          · exact (hunbr u1).mpr (Or.inl rfl)
          · exact (hunbr u2).mpr (Or.inr rfl)
          · exact (hu12 rfl).elim
        have hcz_R : s(c, z) ∈ cycleSteps R := by
          rcases h1 u1 ((hunbr u1).mpr (Or.inl rfl)) with rfl | rfl <;>
            rcases h1 u2 ((hunbr u2).mpr (Or.inr rfl)) with rfl | rfl
          · exact (hu12 rfl).elim
          · exact (hunbr u2).mpr (Or.inr rfl)
          · exact (hunbr u1).mpr (Or.inl rfl)
          · exact (hu12 rfl).elim
        have hRbag := h5cyc_eq (v1 := a) (v2 := d) (v3 := t) (v4 := c) (v5 := z)
          (by simp [List.nodup_cons, had_ne, hta.symm, hac, haz, htd.symm, hcd.symm, hdz, htc, htz, hcz])
          had hdt_R (by rwa [Sym2.eq_swap]) hcz_R (by rwa [Sym2.eq_swap])
        -- Two explicit paths `[b, a, d, z, c, t]` and `[b, c, d, t, a, z]`!
        refine ⟨[[b, a, d, z, c, t], [b, c, d, t, a, z]], by simp, ?_, ?_⟩
        · intro q hq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
          rcases hq with rfl | rfl
          · exact ⟨by simp, by simp [List.nodup_cons, hab.symm, hbd, hbz, hbc, htb.symm, had_ne, haz, hac, hta.symm, hdz, hcd.symm, htd.symm, hcz.symm, htz.symm, htc.symm]⟩
          · exact ⟨by simp, by simp [List.nodup_cons, hbc, hbd, htb.symm, hab.symm, hbz, hcd, htc.symm, hac.symm, hcz, htd.symm, had_ne.symm, hdz, hta, htz, haz]⟩
        · simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add, hRbag]
          simp only [steps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
          simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.add_zero, Multiset.add_cons,
            Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := z) (b := c), Sym2.eq_swap (a := c) (b := t),
            Sym2.eq_swap (a := t) (b := a), Sym2.eq_swap (a := z) (b := a)]
          simp only [← Multiset.singleton_add]
          ac_rfl

set_option maxHeartbeats 1600000 in
/-- **Four Vertices and Four Cycles (`MANUSCRIPT.md` Part III):**
    A 4-vertex path `[a, b, c, d]` and 4 edge-disjoint cycles sharing an internal vertex (`b` or `c`)
    decompose into at most `5` simple paths. -/
theorem path4_four_cycles [Fintype V] {a b c d : V} {C : Fin 4 → List V}
    (hpatch : Patch [a, b, c, d] [C 0, C 1, C 2, C 3])
    (hcomm : (∀ i : Fin 4, b ∈ C i) ∨ (∀ i : Fin 4, c ∈ C i)) :
    PathCover (bag [a, b, c, d] [C 0, C 1, C 2, C 3]) 5 := by
  -- First prove the symmetric case assuming all cycles contain `a` and `d` AND `∀ i, (A i).Nonempty` or 3-chord cycle exists.
  -- Handle missing `a` or missing `d` first!
  have hW_nd := hpatch.2.1
  have hab : a ≠ b := by intro h; rw [h] at hW_nd; simp at hW_nd
  have hac : a ≠ c := by intro h; rw [h] at hW_nd; simp at hW_nd
  have had : a ≠ d := by intro h; rw [h] at hW_nd; simp at hW_nd
  have hbc : b ≠ c := by intro h; rw [h] at hW_nd; simp at hW_nd
  have hbd : b ≠ d := by intro h; rw [h] at hW_nd; simp at hW_nd
  have hcd : c ≠ d := by intro h; rw [h] at hW_nd; simp at hW_nd
  have hC_valid : ∀ i : Fin 4, 3 ≤ (C i).length ∧ (C i).Nodup := fun i =>
    hpatch.2.2.1.1 (C i) (by fin_cases i <;> simp)
  have hC_disj : ∀ (i j : Fin 4), i ≠ j → ∀ e, e ∈ cycleSteps (C i) → e ∉ cycleSteps (C j) := by
    intro i j hij e hei hej
    have h1 : e ∈ cycleSteps ([C 0, C 1, C 2, C 3][i.1]'(by simp)) := by fin_cases i <;> exact hei
    have h2 : e ∈ cycleSteps ([C 0, C 1, C 2, C 3][j.1]'(by simp)) := by fin_cases j <;> exact hej
    exact p9_cycles_edge_disjoint hpatch.2.2.1 (i := i.1) (j := j.1) (by simp) (by simp)
      (fun h => hij (Fin.ext h)) h1 h2
  -- Helper: if some cycle misses `a`, first-contact cut from `a` reduces to `path4_three_cycles` or `short`!
  have hmiss_a : ∀ {a' b' c' d' : V} {Cf : Fin 4 → List V},
      Patch [a', b', c', d'] [Cf 0, Cf 1, Cf 2, Cf 3] →
      ((∀ i : Fin 4, b' ∈ Cf i) ∨ (∀ i : Fin 4, c' ∈ Cf i)) →
      (∃ i0 : Fin 4, a' ∉ Cf i0) →
      PathCover (bag [a', b', c', d'] [Cf 0, Cf 1, Cf 2, Cf 3]) 5 := by
    intro a' b' c' d' Cf hp4 hcm ⟨i0, ha0⟩
    obtain ⟨i1, i2, i3, h01, h02, h03, h12, h13, h23⟩ := p9_fin4_others i0
    have hperm := p9_perm_four_of_fin4 (C := Cf) h01 h02 h03 h12 h13 h23
    have hp4' : Patch [a', b', c', d'] [Cf i0, Cf i1, Cf i2, Cf i3] := patch_perm hp4 hperm
    have hS0 := hp4'.2.2.1.1 (Cf i0) List.mem_cons_self
    have hno_ab' : s(a', b') ∉ cycleSteps (Cf i0) := p9_patch_no_path_edge_in_head hp4' (by simp [steps])
    have hno_bc' : s(b', c') ∉ cycleSteps (Cf i0) := p9_patch_no_path_edge_in_head hp4' (by simp [steps])
    have hno_cd' : s(c', d') ∉ cycleSteps (Cf i0) := p9_patch_no_path_edge_in_head hp4' (by simp [steps])
    rw [bag_perm hperm]
    by_cases hb0 : b' ∈ Cf i0
    · obtain ⟨y1, y2, hy1S, hy2S, hy12, hy1b, hy2b, hynbr⟩ := cycle_two_nbrs hS0.1 hS0.2 hb0
      have hex_y : ∃ y, y ∉ ([a', b', c', d'] : List V) ∧ s(b', y) ∈ cycleSteps (Cf i0) := by
        by_cases h1 : y1 = d'
        · refine ⟨y2, ?_, (hynbr y2).mpr (Or.inr rfl)⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
          exact ⟨fun h => ha0 (h ▸ hy2S), hy2b, fun h => hno_bc' (h ▸ (hynbr y2).mpr (Or.inr rfl)), fun h => hy12 (h1.trans h.symm)⟩
        · refine ⟨y1, ?_, (hynbr y1).mpr (Or.inl rfl)⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
          exact ⟨fun h => ha0 (h ▸ hy1S), hy1b, fun h => hno_bc' (h ▸ (hynbr y1).mpr (Or.inl rfl)), h1⟩
      obtain ⟨y, hyW, hby⟩ := hex_y
      refine p9_omission_from_missing_head hp4' ha0 hyW hby fun hp_next => ?_
      let C3 : Fin 3 → List V := fun k => match k with | ⟨0, _⟩ => Cf i1 | ⟨1, _⟩ => Cf i2 | ⟨2, _⟩ => Cf i3
      have hC3eq : [C3 0, C3 1, C3 2] = [Cf i1, Cf i2, Cf i3] := rfl
      rcases hcm with hcm_b | hcm_c
      · have hp_rev : Patch [d', c', b', y] [C3 0, C3 1, C3 2] := by
          simpa [hC3eq] using patch_reverse hp_next
        rw [← bag_reverse, ← hC3eq]
        exact path4_three_cycles hp_rev (fun k => by fin_cases k <;> exact hcm_b _)
      · rw [← hC3eq]
        exact path4_three_cycles (hC3eq ▸ hp_next) (fun k => by fin_cases k <;> exact hcm_c _)
    · -- `b' ∉ Cf i0`, so `c' ∈ Cf i0` (from `hcm`) and EVERY neighbour of `c'` on `Cf i0` is off `[a', b', c', d']`!
      have hc0 : c' ∈ Cf i0 := by rcases hcm with hb | hc; exact (hb0 (hb i0)).elim; exact hc i0
      obtain ⟨y, _, hyS, _, _, hyc, _, hynbr⟩ := cycle_two_nbrs hS0.1 hS0.2 hc0
      have hcy : s(c', y) ∈ cycleSteps (Cf i0) := (hynbr y).mpr (Or.inl rfl)
      have hyW : y ∉ ([a', b', c', d'] : List V) := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨fun h => ha0 (h ▸ hyS), fun h => hb0 (h ▸ hyS), hyc, fun h => hno_cd' (h ▸ hcy)⟩
      obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ := open_cycle_at_edge hS0.1 hS0.2 hcy
      have ha_noto : a' ∉ o := fun h => ha0 ((hom a').mp h)
      have hb_noto : b' ∉ o := fun h => hb0 ((hom b').mp h)
      have hab' : a' ≠ b' := by have hnd := hp4'.2.1; intro h; rw [h] at hnd; simp at hnd
      have hsteps_abo : steps (a' :: b' :: o) = s(a', b') :: s(b', c') :: steps o := by
        cases o with
        | nil => exact (hone rfl).elim
        | cons u t => have huc : u = c' := by simpa using hohd
                      subst huc; rfl
      have hbag_eq : ↑(steps (a' :: b' :: o)) + bag [y, c', d'] [Cf i1, Cf i2, Cf i3] =
          bag [a', b', c', d'] [Cf i0, Cf i1, Cf i2, Cf i3] := by
        simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, hsteps_abo,
          steps_cons_cons, ← Multiset.cons_coe, hobag, Sym2.eq_swap (a := y) (b := c')]
        simp only [← Multiset.singleton_add]; ac_rfl
      have hp3 : Patch [y, c', d'] [Cf i1, Cf i2, Cf i3] := by
        have hnd3 : ([y, c', d'] : List V).Nodup := by
          have hcd_nd : ([c', d'] : List V).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hp4'.2.1).2).2
          exact List.nodup_cons.mpr ⟨fun h => hyW (by simp at h ⊢; tauto), hcd_nd⟩
        refine ⟨by simp, hnd3, p9_cyclePatch_tail hp4'.2.2.1, ?_⟩
        have hnd := hp4'.2.2.2; change (bag [a', b', c', d'] [Cf i0, Cf i1, Cf i2, Cf i3]).Nodup at hnd
        rw [← hbag_eq] at hnd; exact (Multiset.nodup_add.mp hnd).2.1
      have hcom3 : Common c' [Cf i1, Cf i2, Cf i3] := fun S hS => by
        rcases hcm with hb | hc
        · exact (hb0 (hb i0)).elim
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS
          rcases hS with rfl | rfl | rfl <;> exact hc _
      rw [← hbag_eq]
      exact pathCover_cons (by simp only [List.length_cons]; omega)
        (List.nodup_cons.mpr ⟨by simp [hab', ha_noto], List.nodup_cons.mpr ⟨hb_noto, hond⟩⟩)
        (pathCover_mono (short hp3 (by simp) hcom3 (by simp) (by simp) (by simp)) (by simp))
  by_cases ha_all : ∀ i : Fin 4, a ∈ C i
  · by_cases hd_all : ∀ i : Fin 4, d ∈ C i
    · -- All 4 cycles contain `a` and `d`!
      -- Define outside neighbour sets `A i` (at `a`) and `D i` (at `d`).
      let A : Fin 4 → Finset V := fun i => (cycleNbrs (C i) a).filter fun x => x ∉ ([a, b, c, d] : List V)
      let D : Fin 4 → Finset V := fun i => (cycleNbrs (C i) d).filter fun x => x ∉ ([a, b, c, d] : List V)
      have hA_mem : ∀ i x, x ∈ A i ↔ s(a, x) ∈ cycleSteps (C i) ∧ x ∉ ([a, b, c, d] : List V) := fun i x => by
        simp [A, mem_cycleNbrs_iff]
      have hD_mem : ∀ i x, x ∈ D i ↔ s(d, x) ∈ cycleSteps (C i) ∧ x ∉ ([a, b, c, d] : List V) := fun i x => by
        simp [D, mem_cycleNbrs_iff]
      have hA_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (A i) (A j) := fun i j hij =>
        Finset.disjoint_left.mpr fun x hxi hxj =>
          hC_disj i j hij s(a, x) ((hA_mem i x).mp hxi).1 ((hA_mem j x).mp hxj).1
      have hD_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (D i) (D j) := fun i j hij =>
        Finset.disjoint_left.mpr fun x hxi hxj =>
          hC_disj i j hij s(d, x) ((hD_mem i x).mp hxi).1 ((hD_mem j x).mp hxj).1
      have hA_card : ∀ i : Fin 4,
          (A i).card + (if s(a, c) ∈ cycleSteps (C i) then 1 else 0) +
          (if s(a, d) ∈ cycleSteps (C i) then 1 else 0) = 2 := by
        intro i
        have h2 := card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (ha_all i)
        have hno_aa : a ∉ cycleNbrs (C i) a := not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (ha_all i)
        have hno_ab : b ∉ cycleNbrs (C i) a := fun h =>
          p9_patch_no_path_edge_in_mem hpatch (by fin_cases i <;> simp) (by simp [steps]) (mem_cycleNbrs_iff.mp h)
        have hcomp : (cycleNbrs (C i) a).filter (fun x => x ∈ ([a, b, c, d] : List V)) =
            ((if s(a, c) ∈ cycleSteps (C i) then ({c} : Finset V) else ∅) ∪
             (if s(a, d) ∈ cycleSteps (C i) then ({d} : Finset V) else ∅)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_union, List.mem_cons, List.mem_nil_iff, or_false]
          constructor
          · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
            · exact (hno_aa hx).elim
            · exact (hno_ab hx).elim
            · left; rw [if_pos (mem_cycleNbrs_iff.mp hx)]; simp
            · right; rw [if_pos (mem_cycleNbrs_iff.mp hx)]; simp
          · rintro (h | h)
            · split_ifs at h with hc
              · rw [Finset.mem_singleton.mp h]; exact ⟨mem_cycleNbrs_iff.mpr hc, Or.inr (Or.inr (Or.inl rfl))⟩
              · cases h
            · split_ifs at h with hd'
              · rw [Finset.mem_singleton.mp h]; exact ⟨mem_cycleNbrs_iff.mpr hd', Or.inr (Or.inr (Or.inr rfl))⟩
              · cases h
        have hsp := p9_card_filter_add_not (cycleNbrs (C i) a)
          (fun x => x ∈ ([a, b, c, d] : List V))
        rw [h2, hcomp, Finset.card_union_of_disjoint] at hsp
        · have hc1 : (if s(a, c) ∈ cycleSteps (C i) then ({c} : Finset V) else ∅).card =
              if s(a, c) ∈ cycleSteps (C i) then 1 else 0 := by split_ifs <;> simp
          have hd1 : (if s(a, d) ∈ cycleSteps (C i) then ({d} : Finset V) else ∅).card =
              if s(a, d) ∈ cycleSteps (C i) then 1 else 0 := by split_ifs <;> simp
          change (if s(a, c) ∈ cycleSteps (C i) then ({c} : Finset V) else ∅).card +
            (if s(a, d) ∈ cycleSteps (C i) then ({d} : Finset V) else ∅).card + (A i).card = 2 at hsp
          rw [hc1, hd1] at hsp; omega
        · split_ifs <;> simp [hcd]
      have hD_card : ∀ i : Fin 4,
          (D i).card + (if s(a, d) ∈ cycleSteps (C i) then 1 else 0) +
          (if s(b, d) ∈ cycleSteps (C i) then 1 else 0) = 2 := by
        intro i
        have h2 := card_cycleNbrs (hC_valid i).1 (hC_valid i).2 (hd_all i)
        have hno_dd : d ∉ cycleNbrs (C i) d := not_mem_cycleNbrs_self_of_cycle (hC_valid i).1 (hC_valid i).2 (hd_all i)
        have hno_cd : c ∉ cycleNbrs (C i) d := fun h =>
          p9_patch_no_path_edge_in_mem hpatch (S := C i) (by fin_cases i <;> simp) (e := s(c, d)) (by simp [steps]) (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp h)
        have hcomp : (cycleNbrs (C i) d).filter (fun x => x ∈ ([a, b, c, d] : List V)) =
            ((if s(a, d) ∈ cycleSteps (C i) then ({a} : Finset V) else ∅) ∪
             (if s(b, d) ∈ cycleSteps (C i) then ({b} : Finset V) else ∅)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_union, List.mem_cons, List.mem_nil_iff, or_false]
          constructor
          · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
            · left; rw [if_pos (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp hx)]; simp
            · right; rw [if_pos (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp hx)]; simp
            · exact (hno_cd hx).elim
            · exact (hno_dd hx).elim
          · rintro (h | h)
            · split_ifs at h with had'
              · rw [Finset.mem_singleton.mp h]; exact ⟨mem_cycleNbrs_iff.mpr (by rwa [Sym2.eq_swap]), Or.inl rfl⟩
              · cases h
            · split_ifs at h with hbd'
              · rw [Finset.mem_singleton.mp h]; exact ⟨mem_cycleNbrs_iff.mpr (by rwa [Sym2.eq_swap]), Or.inr (Or.inl rfl)⟩
              · cases h
        have hsp := p9_card_filter_add_not (cycleNbrs (C i) d)
          (fun x => x ∈ ([a, b, c, d] : List V))
        rw [h2, hcomp, Finset.card_union_of_disjoint] at hsp
        · have ha1 : (if s(a, d) ∈ cycleSteps (C i) then ({a} : Finset V) else ∅).card =
              if s(a, d) ∈ cycleSteps (C i) then 1 else 0 := by split_ifs <;> simp
          have hb1 : (if s(b, d) ∈ cycleSteps (C i) then ({b} : Finset V) else ∅).card =
              if s(b, d) ∈ cycleSteps (C i) then 1 else 0 := by split_ifs <;> simp
          change (if s(a, d) ∈ cycleSteps (C i) then ({a} : Finset V) else ∅).card +
            (if s(b, d) ∈ cycleSteps (C i) then ({b} : Finset V) else ∅).card + (D i).card = 2 at hsp
          rw [ha1, hb1] at hsp; omega
        · split_ifs <;> simp [hab]
      -- Case split: does some cycle `C i0` use ALL THREE chords `s(a, c), s(a, d), s(b, d)`?
      by_cases h3ch : ∃ i0 : Fin 4, s(a, c) ∈ cycleSteps (C i0) ∧ s(a, d) ∈ cycleSteps (C i0) ∧ s(b, d) ∈ cycleSteps (C i0)
      · obtain ⟨i0, hi0_ac, hi0_ad, hi0_bd⟩ := h3ch
        obtain ⟨i1, i2, i3, h01, h02, h03, h12, h13, h23⟩ := p9_fin4_others i0
        -- Every other cycle `j ≠ i0` has `|A j| = 2` and `|D j| = 2`!
        have hAD_other : ∀ j : Fin 4, j ≠ i0 → (A j).card = 2 ∧ (D j).card = 2 := by
          intro j hji
          have hno1 : s(a, c) ∉ cycleSteps (C j) := hC_disj i0 j hji.symm _ hi0_ac
          have hno2 : s(a, d) ∉ cycleSteps (C j) := hC_disj i0 j hji.symm _ hi0_ad
          have hno3 : s(b, d) ∉ cycleSteps (C j) := hC_disj i0 j hji.symm _ hi0_bd
          have hA' := hA_card j; have hD' := hD_card j
          simp only [hno1, hno2, hno3, ↓reduceIte] at hA' hD'; omega
        -- Extract the outside list `X` of `C i0 = [c, a, d, b] ++ X`!
        have hC0_arc : ∃ X : List V, X ≠ [] ∧ (∀ x ∈ X, x ∉ ([a, b, c, d] : List V)) ∧ X.Nodup ∧
            (↑(cycleSteps (C i0)) : Multiset (Sym2 V)) =
              s(c, a) ::ₘ s(a, d) ::ₘ s(d, b) ::ₘ ↑(steps (b :: X ++ [c])) := by
          -- Rotate `C i0` to `a`, open at `s(a, d)` -> path `o` from `a` to `d`, whose second vertex is `c` and penultimate is `b`!
          obtain ⟨o, holen, hond, hom, ⟨hone, hohd, holst⟩, hobag⟩ :=
            open_cycle_at_edge (hC_valid i0).1 (hC_valid i0).2 hi0_ad
          cases o with
          | nil => exact (hone rfl).elim
          | cons u1 r1 =>
            have hu1 : u1 = a := by simpa using hohd
            subst u1
            cases r1 with
            | nil => simp at holen; have := (hC_valid i0).1; omega
            | cons u2 r2 =>
              -- `s(a, u2) ∈ steps (a :: u2 :: r2) ⊆ cycleSteps (C i0)` and `u2 ≠ d` (else `s(a, d)` appears twice!).
              -- Since `a`'s two neighbours on `C i0` are `c` and `d`, `u2 = c`!
              have hau2 : s(a, u2) ∈ cycleSteps (C i0) := by
                have hm : s(a, u2) ∈ (↑(cycleSteps (C i0)) : Multiset (Sym2 V)) := by
                  rw [hobag]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (by simp [steps]))
                exact Multiset.mem_coe.mp hm
              have hu2_ne_d : u2 ≠ d := by
                intro hEq; subst hEq
                have hnd_cs : (cycleSteps (C i0)).Nodup := by
                  have h1 := hpatch.2.2.1.2
                  rw [cyclesBag_perm (p9_perm_four_of_fin4 (C := C) h01 h02 h03 h12 h13 h23)] at h1
                  simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at h1
                  exact Multiset.coe_nodup.mp (Multiset.nodup_add.mp h1).1
                have hnd_m : (s(a, u2) ::ₘ ↑(steps (a :: u2 :: r2))).Nodup := hobag ▸ Multiset.coe_nodup.mpr hnd_cs
                exact (Multiset.nodup_cons.mp hnd_m).1 (Multiset.mem_coe.mpr (by simp [steps]))
              have hu2_eq_c : u2 = c := by
                obtain ⟨v1, v2, _, _, hv12, _, _, hvnbr⟩ := cycle_two_nbrs (hC_valid i0).1 (hC_valid i0).2 (ha_all i0)
                have hc' := (hvnbr c).mp hi0_ac
                have hd' := (hvnbr d).mp hi0_ad
                have hu' := (hvnbr u2).mp hau2
                rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl <;> tauto
              subst u2
              have hr2_ne : r2 ≠ [] := by
                intro h0; subst h0; have : c = d := by simpa [List.getLast_cons] using holst
                exact hcd this
              have hr2_last : r2.getLast hr2_ne = d := by
                simpa [List.getLast_cons (List.cons_ne_nil c r2), List.getLast_cons hr2_ne] using holst
              have hr2_sp : r2 = r2.dropLast ++ [d] := by
                simpa [hr2_last] using (List.dropLast_append_getLast hr2_ne).symm
              have hdl_ne : r2.dropLast ≠ [] := by
                intro h0; rw [h0] at hr2_sp; simp at hr2_sp; subst hr2_sp
                have : s(c, d) ∈ cycleSteps (C i0) := by
                  have hm : s(c, d) ∈ (↑(cycleSteps (C i0)) : Multiset (Sym2 V)) := by
                    rw [hobag]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (by simp [steps]))
                  exact Multiset.mem_coe.mp hm
                exact p9_patch_no_path_edge_in_mem hpatch (by fin_cases i0 <;> simp) (by simp [steps]) this
              let w := r2.dropLast.getLast hdl_ne
              have hw_eq_b : w = b := by
                have hdw : s(d, w) ∈ cycleSteps (C i0) := by
                  have hsp2 : r2.dropLast = r2.dropLast.dropLast ++ [w] := (List.dropLast_append_getLast hdl_ne).symm
                  have hmem_st : s(w, d) ∈ steps (a :: c :: r2) := by
                    have hcat : a :: c :: r2 = (a :: c :: r2.dropLast.dropLast) ++ [w, d] := by
                      rw [hr2_sp, hsp2]; simp [List.append_assoc]
                    rw [hcat]
                    have haux : ∀ (l : List V), s(w, d) ∈ steps (l ++ [w, d]) := fun l => by
                      induction l with
                      | nil => simp [steps]
                      | cons x s ih => cases s with
                        | nil => simp [steps]
                        | cons y s' => simp only [List.cons_append, steps_cons_cons, List.mem_cons]; exact Or.inr ih
                    exact haux _
                  have hm : s(w, d) ∈ (↑(cycleSteps (C i0)) : Multiset (Sym2 V)) := by
                    rw [hobag]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hmem_st)
                  rw [Sym2.eq_swap]; exact Multiset.mem_coe.mp hm
                have hw_ne_a : w ≠ a := by
                  intro hEq
                  have hnd_a := (List.nodup_cons.mp hond).1
                  exact hnd_a (List.mem_cons_of_mem c (hr2_sp ▸ List.mem_append_left _ (hEq ▸ List.getLast_mem hdl_ne)))
                obtain ⟨v1, v2, _, _, hv12, _, _, hvnbr⟩ := cycle_two_nbrs (hC_valid i0).1 (hC_valid i0).2 (hd_all i0)
                have ha' := (hvnbr a).mp (by rwa [Sym2.eq_swap])
                have hb' := (hvnbr b).mp (by rwa [Sym2.eq_swap])
                have hw' := (hvnbr w).mp hdw
                rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> tauto
              let Xrev := r2.dropLast.dropLast
              have hXrev_eq : r2 = Xrev ++ [b, d] := by
                have hsp2 : r2.dropLast = Xrev ++ [b] := by
                  have hw' : r2.dropLast.getLast hdl_ne = b := hw_eq_b
                  simpa [Xrev, hw'] using (List.dropLast_append_getLast hdl_ne).symm
                rw [hr2_sp, hsp2, List.append_assoc]; rfl
              have hXrev_ne : Xrev ≠ [] := by
                intro h0; rw [h0] at hXrev_eq; simp at hXrev_eq; subst hXrev_eq
                have : s(b, c) ∈ cycleSteps (C i0) := by
                  have hm : s(c, b) ∈ (↑(cycleSteps (C i0)) : Multiset (Sym2 V)) := by
                    rw [hobag]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (by simp [steps]))
                  rw [Sym2.eq_swap]; exact Multiset.mem_coe.mp hm
                exact p9_patch_no_path_edge_in_mem hpatch (by fin_cases i0 <;> simp) (by simp [steps]) this
              have hnd_full : (a :: c :: (Xrev ++ [b, d])).Nodup := hXrev_eq ▸ hond
              have hXrev_nd : Xrev.Nodup :=
                (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd_full).2).2).1
              have hXrev_off : ∀ x ∈ Xrev, x ∉ ([a, b, c, d] : List V) := fun x hx hW => by
                have h1 := List.nodup_cons.mp hnd_full
                have h2 := List.nodup_cons.mp h1.2
                have h3 := List.nodup_append.mp h2.2
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hW
                rcases hW with rfl | rfl | rfl | rfl
                · exact h1.1 (by simp [hx])
                · exact h3.2.2 x hx x (by simp) rfl
                · exact h2.1 (by simp [hx])
                · exact h3.2.2 x hx x (by simp) rfl
              refine ⟨Xrev.reverse, by simpa using hXrev_ne,
                fun x hx => hXrev_off x (List.mem_reverse.mp hx), List.nodup_reverse.mpr hXrev_nd, ?_⟩
              -- Compute `steps (a :: c :: Xrev ++ [b, d])`!
              have hst_eq : (↑(steps (a :: c :: (Xrev ++ [b, d]))) : Multiset (Sym2 V)) =
                  s(c, a) ::ₘ s(d, b) ::ₘ ↑(steps (b :: Xrev.reverse ++ [c])) := by
                have hrev_path : (b :: Xrev.reverse ++ [c]).reverse = c :: Xrev ++ [b] := by
                  simp [List.reverse_append, List.reverse_cons]
                rw [← steps_reverse_multiset (b :: Xrev.reverse ++ [c]), hrev_path]
                have hsplit_d : steps (a :: c :: (Xrev ++ [b, d])) =
                    s(a, c) :: steps ((c :: Xrev ++ [b]) ++ [d]) := by
                  simp [steps_cons_cons, List.append_assoc]
                have hconcat_d : ∀ (l : List V), steps (l ++ [b, d]) = steps (l ++ [b]) ++ [s(b, d)] := fun l => by
                  induction l with
                  | nil => simp [steps]
                  | cons u s ihs => cases s with
                    | nil => simp [steps]
                    | cons v s' => simp only [List.cons_append, steps_cons_cons]; exact congrArg _ ihs
                have hsplit2 : steps ((c :: Xrev ++ [b]) ++ [d]) = steps (c :: Xrev ++ [b]) ++ [s(b, d)] := by
                  simpa [List.append_assoc] using hconcat_d (c :: Xrev)
                rw [hsplit_d, hsplit2]
                simp only [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.coe_nil,
                  Sym2.eq_swap (a := a) (b := c), Sym2.eq_swap (a := b) (b := d)]
                simp only [Multiset.add_cons, Multiset.add_zero]
              rw [hobag, hXrev_eq, hst_eq]
              simp only [← Multiset.singleton_add]; ac_rfl
        obtain ⟨X, hXne, hXoff, hXnd, hC0_bag⟩ := hC0_arc
        by_cases hX5 : X.length ≤ 5
        · -- `h <= 5`: pick `z ∈ D R \ X` (`R ≠ i0`) and `t ∈ A S \ {x1}` (`S ≠ i0, R`), open `R, S`, use `t a d c b x1` + `z d b a c X.reverse` + `long_cycle_path_le7`!
          let U3 : Finset (Fin 4) := {i1, i2, i3}
          have hU3_card : (U3.biUnion D).card = 6 := by
            rw [Finset.card_biUnion (fun p _ q _ hpq => hD_disj p q hpq)]
            have h1 : U3 = insert i1 (insert i2 {i3}) := rfl
            rw [h1, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton,
              (hAD_other i1 h01.symm).2, (hAD_other i2 h02.symm).2, (hAD_other i3 h03.symm).2]
            rfl
          have hex_z : ∃ jR ∈ U3, ∃ z ∈ D jR, z ∉ X := by
            by_contra hall; push Not at hall
            have hsub : U3.biUnion D ⊆ X.toFinset := fun z hz => by
              rcases Finset.mem_biUnion.mp hz with ⟨j, hj, hzj⟩
              exact List.mem_toFinset.mpr (hall j hj z hzj)
            have hc := Finset.card_le_card hsub
            rw [hU3_card, List.toFinset_card_of_nodup hXnd] at hc; omega
          obtain ⟨jR, hjR_U, z, hzD, hz_notX⟩ := hex_z
          have hjR_ne0 : jR ≠ i0 := by
            simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hjR_U
            rcases hjR_U with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
          obtain ⟨jS, jU, h0S, h0U, hRS, hRU, hSU⟩ := p9_fin4_other_two hjR_ne0.symm
          cases hXeq : X with
          | nil => exact (hXne hXeq).elim
          | cons x1 X' =>
            have hAS2 : (A jS).card = 2 := (hAD_other jS h0S.symm).1
            obtain ⟨t, htA, htx1⟩ : ∃ t ∈ A jS, t ≠ x1 := by
              obtain ⟨t1, t2, ht12, hASeq⟩ := Finset.card_eq_two.mp hAS2
              by_cases h1 : t1 = x1
              · exact ⟨t2, hASeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t2), fun h => ht12 (h1.trans h.symm)⟩
              · exact ⟨t1, hASeq ▸ Finset.mem_insert_self t1 {t2}, h1⟩
            have ht_offW : t ∉ ([a, b, c, d] : List V) := ((hA_mem jS t).mp htA).2
            have hz_offW : z ∉ ([a, b, c, d] : List V) := ((hD_mem jR z).mp hzD).2
            have hperm := p9_perm_four_of_fin4 (C := C) h0S h0U (Ne.symm hjR_ne0) hSU hRS.symm hRU.symm
            -- Permute to `[C i0, C jR, C jS, C jU]`!
            have hperm4 := p9_perm_four_of_fin4 (C := C) (Ne.symm hjR_ne0) h0S h0U hRS hRU hSU
            obtain ⟨oR, hoRlen, hoRnd, _, _, hoRbag⟩ :=
              open_cycle_at_edge (hC_valid jR).1 (hC_valid jR).2 ((hD_mem jR z).mp hzD).1
            obtain ⟨oS, hoSlen, hoSnd, _, _, hoSbag⟩ :=
              open_cycle_at_edge (hC_valid jS).1 (hC_valid jS).2 ((hA_mem jS t).mp htA).1
            let P1 : List V := [t, a, d, c, b, x1]
            let P2 : List V := z :: d :: b :: a :: c :: X.reverse
            have hP1_nd : P1.Nodup := by
              have hx1_off : x1 ∉ ([a, b, c, d] : List V) := hXoff x1 (by rw [hXeq]; simp)
              simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at ht_offW hx1_off
              simp [P1, List.nodup_cons, ht_offW.1, ht_offW.2.1, ht_offW.2.2.1, ht_offW.2.2.2,
                Ne.symm hx1_off.1, Ne.symm hx1_off.2.1, Ne.symm hx1_off.2.2.1, Ne.symm hx1_off.2.2.2, htx1,
                hab, hac, had, hbc.symm, hbd.symm, hcd.symm]
            have hP2_nd : P2.Nodup := by
              simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hz_offW
              have hXrev_offW : ∀ w ∈ X.reverse, w ∉ ([z, d, b, a, c] : List V) := fun w hw => by
                have hwX := List.mem_reverse.mp hw
                have hwo := hXoff w hwX
                simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hwo ⊢
                exact ⟨fun h => hz_notX (h ▸ hwX), hwo.2.2.2, hwo.2.1, hwo.1, hwo.2.2.1⟩
              rw [show P2 = [z, d, b, a, c] ++ X.reverse from rfl, List.nodup_append]
              refine ⟨by simp [List.nodup_cons, hz_offW.1, hz_offW.2.1, hz_offW.2.2.1, hz_offW.2.2.2,
                hac, hbc, hab.symm, had.symm, hbd.symm, hcd.symm],
                List.nodup_reverse.mpr hXnd, fun u hu w hw huw => hXrev_offW w hw (huw ▸ hu)⟩
            have hsteps_P12 : (↑(steps P1) : Multiset (Sym2 V)) + ↑(steps P2) =
                ↑(steps [a, b, c, d]) + ↑(cycleSteps (C i0)) + {s(a, t), s(d, z)} := by
              have hXsplit : (↑(steps (b :: X ++ [c])) : Multiset (Sym2 V)) =
                  s(b, x1) ::ₘ ↑(steps (c :: X.reverse)) := by
                have hrev : (c :: X.reverse).reverse = X ++ [c] := by simp [List.reverse_cons]
                rw [← steps_reverse_multiset (c :: X.reverse), hrev, hXeq]
                simp [steps_cons_cons, ← Multiset.cons_coe]
              have hP2_st : steps P2 = s(z, d) :: s(d, b) :: s(b, a) :: s(a, c) :: steps (c :: X.reverse) := by
                cases hXr : X.reverse with
                | nil => have := List.reverse_eq_nil_iff.mp hXr; exact (hXne this).elim
                | cons u s => simp [P2, hXr, steps_cons_cons]
              rw [hC0_bag, hXsplit, hP2_st]
              simp only [P1, steps, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
                List.map_cons, List.map_nil, ← Multiset.cons_coe, Multiset.coe_nil]
              simp only [Multiset.insert_eq_cons,
                Sym2.eq_swap (a := t) (b := a), Sym2.eq_swap (a := d) (b := c), Sym2.eq_swap (a := c) (b := b),
                Sym2.eq_swap (a := z) (b := d), Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := c) (b := a)]
              simp only [← Multiset.singleton_add]; ac_rfl
            have hbag_all : ↑(steps oR) + (↑(steps oS) + (↑(steps P2) + bag P1 [C jU])) =
                bag [a, b, c, d] [C 0, C 1, C 2, C 3] := by
              rw [bag_perm hperm4]
              simp only [bag, cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                ← Multiset.coe_add, hoRbag, hoSbag]
              have h1 : (↑(steps P1) : Multiset (Sym2 V)) + ↑(steps P2) =
                  ↑(steps [a, b, c, d]) + ↑(cycleSteps (C i0)) + (s(a, t) ::ₘ s(d, z) ::ₘ 0) := by
                simpa [Multiset.insert_eq_cons] using hsteps_P12
              have h2 : (↑(steps oR) : Multiset (Sym2 V)) + (↑(steps oS) + (↑(steps P2) + (↑(steps P1) + ↑(cycleSteps (C jU))))) =
                  ↑(steps oR) + ↑(steps oS) + (↑(steps P1) + ↑(steps P2)) + ↑(cycleSteps (C jU)) := by ac_rfl
              rw [h2, h1]
              simp only [← Multiset.singleton_add, Multiset.add_zero]; ac_rfl
            have hpatch_P1 : Patch P1 [C jU] := by
              refine ⟨by simp [P1], hP1_nd, ⟨fun S hS => by simp at hS; subst hS; exact hC_valid jU, ?_⟩, ?_⟩
              · have hnd := hpatch.2.2.2; change (bag [a, b, c, d] [C 0, C 1, C 2, C 3]).Nodup at hnd
                rw [← hbag_all] at hnd
                have hnd_p1 := (Multiset.nodup_add.mp (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnd).2.1).2.1).2.1
                exact (Multiset.nodup_add.mp hnd_p1).2.1
              · have hnd := hpatch.2.2.2; change (bag [a, b, c, d] [C 0, C 1, C 2, C 3]).Nodup at hnd
                rw [← hbag_all] at hnd
                exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnd).2.1).2.1).2.1
            have hout_U : ∃ w ∈ C jU, w ∉ P1 := by
              have hAU2 := (hAD_other jU h0U.symm).1
              obtain ⟨w1, w2, hw12, hAUeq⟩ := Finset.card_eq_two.mp hAU2
              have hw_off : ∀ w ∈ A jU, w ∈ C jU ∧ w ∉ ([t, a, d, c, b] : List V) := fun w hw => by
                have h1 := (hA_mem jU w).mp hw
                have hne_t : w ≠ t := fun h =>
                  Finset.disjoint_left.mp (hA_disj jU jS hSU.symm) hw (h ▸ htA)
                simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h1 ⊢
                exact ⟨(mem_of_mem_cycleSteps h1.1).2, hne_t, h1.2.1, h1.2.2.2.2, h1.2.2.2.1, h1.2.2.1⟩
              by_cases h1 : w1 = x1
              · have hw2 := hw_off w2 (hAUeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))
                refine ⟨w2, hw2.1, ?_⟩
                simp only [P1, List.mem_cons, List.mem_nil_iff, or_false, not_or]
                have := hw2.2; simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at this
                exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2, fun h => hw12 (h1.trans h.symm)⟩
              · have hw1 := hw_off w1 (hAUeq ▸ Finset.mem_insert_self w1 {w2})
                refine ⟨w1, hw1.1, ?_⟩
                simp only [P1, List.mem_cons, List.mem_nil_iff, or_false, not_or]
                have := hw1.2; simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at this
                exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2, h1⟩
            have hcov2 := long_cycle_path_le7 hpatch_P1 ⟨a, by simp [P1], ha_all jU⟩ (by simp [P1]) hout_U
            rw [← hbag_all]
            exact pathCover_cons (by have := (hC_valid jR).1; omega) hoRnd
              (pathCover_cons (by have := (hC_valid jS).1; omega) hoSnd
                (pathCover_cons (by simp [P2]) hP2_nd hcov2))
        · -- `h >= 6`: reserve `C i0` (it has `>= 10` vertices, so off any `<= 7`-vertex path!).
          have hC0_len10 : 10 ≤ (C i0).length := by
            have hsub : ([a, b, c, d] ++ X).toFinset ⊆ (C i0).toFinset := fun w hw => by
              rw [List.mem_toFinset] at hw ⊢
              rcases List.mem_append.mp hw with hW | hX
              · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hW
                rcases hW with rfl | rfl | rfl | rfl
                · exact ha_all i0
                · exact (mem_of_mem_cycleSteps hi0_bd).1
                · exact (mem_of_mem_cycleSteps hi0_ac).2
                · exact hd_all i0
              · have hst_in : w ∈ b :: X ++ [c] := List.mem_append_left _ (List.mem_cons_of_mem b hX)
                have hex_e : ∃ e ∈ steps (b :: X ++ [c]), w ∈ e := by
                  have h2 : 2 ≤ (b :: X ++ [c]).length := by simp
                  have haux : ∀ (l : List V), 2 ≤ l.length → w ∈ l → ∃ e ∈ steps l, w ∈ e := fun l => by
                    induction l with
                    | nil => intro h; simp at h
                    | cons u s ihs =>
                      intro hl hw'
                      cases s with
                      | nil => simp at hl
                      | cons v s' =>
                        rcases List.mem_cons.mp hw' with rfl | hrest
                        · exact ⟨s(w, v), by simp [steps], by simp⟩
                        · cases s' with
                          | nil =>
                            have hEq : w = v := List.mem_singleton.mp hrest
                            exact ⟨s(u, v), by simp [steps], by simp [hEq]⟩
                          | cons z s'' =>
                            obtain ⟨e, he, hwe⟩ := ihs (by simp) hrest
                            exact ⟨e, List.mem_cons_of_mem _ he, hwe⟩
                  exact haux _ h2 hst_in
                obtain ⟨e, he, hwe⟩ := hex_e
                have heC : e ∈ cycleSteps (C i0) := by
                  have hm : e ∈ (↑(cycleSteps (C i0)) : Multiset (Sym2 V)) := by
                    rw [hC0_bag]
                    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr he)))
                  exact Multiset.mem_coe.mp hm
                rcases sym2_exists_eq e with ⟨u, v, rfl⟩
                rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact (mem_of_mem_cycleSteps heC).1
                · exact (mem_of_mem_cycleSteps heC).2
            have hnd10 : ([a, b, c, d] ++ X).Nodup :=
              List.nodup_append.mpr ⟨hW_nd, hXnd, fun u hu w hw huw => hXoff w hw (huw ▸ hu)⟩
            have hc := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup hnd10, List.toFinset_card_of_nodup (hC_valid i0).2] at hc
            simp only [List.length_append, List.length_cons, List.length_nil] at hc; omega
          have hC0_out7 : ∀ P7 : List V, P7.length ≤ 7 → ∃ w ∈ C i0, w ∉ P7 := by
            intro P7 hP7
            by_contra hall; push Not at hall
            have hsub : (C i0).toFinset ⊆ P7.toFinset := fun w hw =>
              List.mem_toFinset.mpr (hall w (List.mem_toFinset.mp hw))
            have hc := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup (hC_valid i0).2] at hc
            have hle := List.toFinset_card_le P7; omega
          -- Check if some `y ∈ A p` misses `C q` (`p, q ≠ i0`, `p ≠ q`)!
          let U3 : Finset (Fin 4) := {i1, i2, i3}
          have hU3_card3 : U3.card = 3 := by
            simp only [U3]
            rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
          have hU3_eq : U3 = Finset.univ.erase i0 := by
            refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
            · simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
              · exact Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩
              · exact Finset.mem_erase.mpr ⟨h03.symm, Finset.mem_univ _⟩
            · rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]; omega
          have hU3_triple : ∀ {x y z : Fin 4}, x ∈ U3 → y ∈ U3 → z ∈ U3 → x ≠ y → x ≠ z → y ≠ z →
              ∀ w ∈ U3, w = x ∨ w = y ∨ w = z := by
            intro x y z hx hy hz hxy hxz hyz w hw
            have hsub : ({x, y, z} : Finset (Fin 4)) ⊆ U3 := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;> assumption
            have hcard : ({x, y, z} : Finset (Fin 4)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
            have heq : ({x, y, z} : Finset (Fin 4)) = U3 := Finset.eq_of_subset_of_card_le hsub (by omega)
            rw [← heq] at hw; simpa using hw
          by_cases habs : ∃ p ∈ U3, ∃ q ∈ U3, ∃ y ∈ A p, y ∉ C q
          · obtain ⟨p, hpU, q, hqU, y, hyA, hy_notq⟩ := habs
            have hp0 : p ≠ i0 := by simp [U3] at hpU; rcases hpU with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
            have hq0 : q ≠ i0 := by simp [U3] at hqU; rcases hqU with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
            have hpq : p ≠ q := fun h => hy_notq (h ▸ (mem_of_mem_cycleSteps ((hA_mem p y).mp hyA).1).2)
            obtain ⟨r, _, hr_ne0, hr_nep, hr_neq⟩ : ∃ r ∈ U3, r ≠ i0 ∧ r ≠ p ∧ r ≠ q := by
              obtain ⟨r1, r2, h1, h2, h3, h4, h5⟩ := p9_fin4_other_two hpq
              by_cases h10 : r1 = i0
              · exact ⟨r2, hU3_eq ▸ Finset.mem_erase.mpr ⟨fun h => h5 (h10.trans h.symm), Finset.mem_univ _⟩,
                  fun h => h5 (h10.trans h.symm), h2.symm, h4.symm⟩
              · exact ⟨r1, hU3_eq ▸ Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩,
                  h10, h1.symm, h3.symm⟩
            obtain ⟨t, htA⟩ := Finset.card_pos.mp (by rw [(hAD_other q hq0).1]; omega : 0 < (A q).card)
            obtain ⟨z, hzD, hzt⟩ : ∃ z ∈ D r, z ≠ t := by
              obtain ⟨z1, z2, hz12, hDeq⟩ := Finset.card_eq_two.mp (hAD_other r hr_ne0).2
              by_cases h1 : z1 = t
              · exact ⟨z2, hDeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z2), fun h => hz12 (h1.trans h.symm)⟩
              · exact ⟨z1, hDeq ▸ Finset.mem_insert_self z1 {z2}, h1⟩
            have hperm := p9_perm_four_of_fin4 (C := C) hpq hr_nep.symm hp0 hr_neq.symm hq0 hr_ne0
            rw [bag_perm hperm]
            refine p9_two_cycle_omission_split (patch_perm hpatch hperm) ((hA_mem p y).mp hyA).1 hy_notq
              ((hA_mem q t).mp htA).1 ((hA_mem q t).mp htA).2 fun hp5 => ?_
            -- Peel `C r` at `d` using `z`!
            have hp5_rev : Patch [d, c, b, a, t] [C r, C i0] := patch_reverse hp5
            have hz_not5 : z ∉ ([d, c, b, a, t] : List V) := fun h => by
              have hzo := ((hD_mem r z).mp hzD).2
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at h hzo; tauto
            rw [← bag_reverse]
            refine p9_peel_from_head hp5_rev hz_not5 ((hD_mem r z).mp hzD).1 fun hp6 => ?_
            exact long_cycle_path_le7 hp6 ⟨a, by simp, ha_all i0⟩ (by simp) (hC0_out7 _ (by simp))
          · -- Every `A`-vertex lies on all 3 cycles `U3`. Check if a 7-vertex extension `[s, y, a, b, c, d, z]` exists!
            push Not at habs
            by_cases hext : ∃ p ∈ U3, ∃ q ∈ U3, ∃ r ∈ U3, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
                ∃ y ∈ A p, ∃ s, s ∉ ([a, b, c, d] : List V) ∧ s ≠ y ∧ s(y, s) ∈ cycleSteps (C q) ∧
                ∃ z ∈ D r, z ≠ y ∧ z ≠ s
            · obtain ⟨p, hpU, q, hqU, r, hrU, hpq, hpr, hqr, y, hyA, s, hsW, hsy, hys, z, hzD, hzy, hzs⟩ := hext
              have hp0 : p ≠ i0 := by simp [U3] at hpU; rcases hpU with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
              have hq0 : q ≠ i0 := by simp [U3] at hqU; rcases hqU with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
              have hr0 : r ≠ i0 := by simp [U3] at hrU; rcases hrU with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
              have hperm := p9_perm_four_of_fin4 (C := C) hpq hpr hp0 hqr hq0 hr0
              rw [bag_perm hperm]
              refine p9_two_step_peel_head (patch_perm hpatch hperm) ((hA_mem p y).mp hyA).2 hsW hsy
                ((hA_mem p y).mp hyA).1 hys fun hp6 => ?_
              have hp6_rev : Patch [d, c, b, a, y, s] [C r, C i0] := patch_reverse hp6
              have hz_not6 : z ∉ ([d, c, b, a, y, s] : List V) := fun h => by
                have hzo := ((hD_mem r z).mp hzD).2
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at h hzo; tauto
              rw [← bag_reverse]
              refine p9_peel_from_head hp6_rev hz_not6 ((hD_mem r z).mp hzD).1 fun hp7 => ?_
              exact long_cycle_path_le7 hp7 ⟨a, by simp, ha_all i0⟩ (by simp) (hC0_out7 _ (by simp))
            · -- Failure of 7-vertex extension forces the derangement `A_p = D_r` + monochromatic cycle omitting `a`!
              exfalso
              push Not at hext
              -- Step 1: For every `p ∈ U3` and `y ∈ A p`, there exist `q, r ∈ U3` (`p, q, r` distinct)
              -- and `s ∉ W, s ≠ y` with `s(y, s) ∈ C q`, forcing `D r = {y, s}`!
              have hforce_D : ∀ p ∈ U3, ∀ y ∈ A p,
                  ∃ q ∈ U3, ∃ r ∈ U3, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
                  ∃ s, s ∉ ([a, b, c, d] : List V) ∧ s ≠ y ∧ s(y, s) ∈ cycleSteps (C q) ∧ D r = {y, s} := by
                intro p hpU y hyA
                have hp0 : p ≠ i0 := by simp [U3] at hpU; rcases hpU with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
                obtain ⟨q1, q2, h1, h2, h3, h4, h5⟩ := p9_fin4_other_two hp0.symm
                have hq1U : q1 ∈ U3 := hU3_eq ▸ Finset.mem_erase.mpr ⟨h1.symm, Finset.mem_univ _⟩
                have hq2U : q2 ∈ U3 := hU3_eq ▸ Finset.mem_erase.mpr ⟨h2.symm, Finset.mem_univ _⟩
                have hy1 : y ∈ C q1 := habs p hpU q1 hq1U y hyA
                have hy2 : y ∈ C q2 := habs p hpU q2 hq2U y hyA
                have hdisj_12 : Disjoint (cycleNbrs (C q1) y) (cycleNbrs (C q2) y) :=
                  Finset.disjoint_left.mpr fun w hw1 hw2 =>
                    hC_disj q1 q2 h5 s(y, w) (mem_cycleNbrs_iff.mp hw1) (mem_cycleNbrs_iff.mp hw2)
                have hcard4 : (cycleNbrs (C q1) y ∪ cycleNbrs (C q2) y).card = 4 := by
                  rw [Finset.card_union_of_disjoint hdisj_12,
                    card_cycleNbrs (hC_valid q1).1 (hC_valid q1).2 hy1,
                    card_cycleNbrs (hC_valid q2).1 (hC_valid q2).2 hy2]
                have ha_not_u : a ∉ cycleNbrs (C q1) y ∪ cycleNbrs (C q2) y := by
                  intro ha_in
                  rcases Finset.mem_union.mp ha_in with h | h
                  · exact hC_disj p q1 h3 s(a, y) ((hA_mem p y).mp hyA).1 (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp h)
                  · exact hC_disj p q2 h4 s(a, y) ((hA_mem p y).mp hyA).1 (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp h)
                have hex_s : ∃ s ∈ cycleNbrs (C q1) y ∪ cycleNbrs (C q2) y, s ∉ ([a, b, c, d] : List V) := by
                  by_contra hsubW; push Not at hsubW
                  have hsub3 : cycleNbrs (C q1) y ∪ cycleNbrs (C q2) y ⊆ ({b, c, d} : Finset V) := fun w hw => by
                    have hwW := hsubW w hw
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hwW
                    rcases hwW with rfl | rfl | rfl | rfl
                    · exact (ha_not_u hw).elim
                    · simp
                    · simp
                    · simp
                  have hc := Finset.card_le_card hsub3
                  have h3c : ({b, c, d} : Finset V).card ≤ 3 := by
                    calc ({b, c, d} : Finset V).card ≤ ({c, d} : Finset V).card + 1 := Finset.card_insert_le _ _
                      _ ≤ ({d} : Finset V).card + 1 + 1 := by linarith [Finset.card_insert_le c ({d} : Finset V)]
                      _ = 3 := by simp
                  omega
                obtain ⟨s, hs_u, hsW⟩ := hex_s
                rcases Finset.mem_union.mp hs_u with hs1 | hs2
                · have hsy : s ≠ y := fun h => not_mem_cycleNbrs_self_of_cycle (hC_valid q1).1 (hC_valid q1).2 hy1 (h ▸ hs1)
                  have hD2 : D q2 = {y, s} := by
                    have hsub : D q2 ⊆ {y, s} := fun z hz => by
                      by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                      exact hnot.2 (hext p hpU q1 hq1U q2 hq2U h3 h4 h5 y hyA s hsW hsy (mem_cycleNbrs_iff.mp hs1) z hz hnot.1)
                    have hpair : ({y, s} : Finset V).card = 2 := Finset.card_pair hsy.symm
                    exact Finset.eq_of_subset_of_card_le hsub (by rw [hpair, (hAD_other q2 h2.symm).2])
                  exact ⟨q1, hq1U, q2, hq2U, h3, h4, h5, s, hsW, hsy, mem_cycleNbrs_iff.mp hs1, hD2⟩
                · have hsy : s ≠ y := fun h => not_mem_cycleNbrs_self_of_cycle (hC_valid q2).1 (hC_valid q2).2 hy2 (h ▸ hs2)
                  have hD1 : D q1 = {y, s} := by
                    have hsub : D q1 ⊆ {y, s} := fun z hz => by
                      by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                      exact hnot.2 (hext p hpU q2 hq2U q1 hq1U h4 h3 h5.symm y hyA s hsW hsy (mem_cycleNbrs_iff.mp hs2) z hz hnot.1)
                    have hpair : ({y, s} : Finset V).card = 2 := Finset.card_pair hsy.symm
                    exact Finset.eq_of_subset_of_card_le hsub (by rw [hpair, (hAD_other q1 h1.symm).2])
                  exact ⟨q2, hq2U, q1, hq1U, h4, h3, h5.symm, s, hsW, hsy, mem_cycleNbrs_iff.mp hs2, hD1⟩
              -- Step 2: `U3.biUnion A = U3.biUnion D` (both have cardinality `6` and `A ⊆ ⋃ D`)!
              have hA_eq_D_union : U3.biUnion A = U3.biUnion D := by
                have hsub : U3.biUnion A ⊆ U3.biUnion D := fun y hy => by
                  rcases Finset.mem_biUnion.mp hy with ⟨p, hpU, hyA⟩
                  obtain ⟨_, _, r, hrU, _, _, _, _, _, _, _, hDr⟩ := hforce_D p hpU y hyA
                  exact Finset.mem_biUnion.mpr ⟨r, hrU, hDr ▸ Finset.mem_insert_self y _⟩
                have hcA : (U3.biUnion A).card = 6 := by
                  rw [Finset.card_biUnion (fun p _ q _ hpq => hA_disj p q hpq)]
                  have h1 : U3 = insert i1 (insert i2 {i3}) := rfl
                  rw [h1, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton,
                    (hAD_other i1 h01.symm).1, (hAD_other i2 h02.symm).1, (hAD_other i3 h03.symm).1]; rfl
                have hcD : (U3.biUnion D).card = 6 := by
                  rw [Finset.card_biUnion (fun p _ q _ hpq => hD_disj p q hpq)]
                  have h1 : U3 = insert i1 (insert i2 {i3}) := rfl
                  rw [h1, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton,
                    (hAD_other i1 h01.symm).2, (hAD_other i2 h02.symm).2, (hAD_other i3 h03.symm).2]; rfl
                exact Finset.eq_of_subset_of_card_le hsub (by omega)
              -- Step 3: For EVERY `p ∈ U3` and `y ∈ A p` with `(q, r, s)` from `hforce_D`,
              -- `y`'s 4 neighbours on `C q, C r` are `{d, s, b, c}` (`d` + one of `{b,c}` on `C r`; `s` + the other on `C q`),
              -- AND `s ∈ A p`, hence `A p = D r = {y, s}`!
              have hpair_match : ∀ p ∈ U3, ∃ q ∈ U3, ∃ r ∈ U3, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ A p = D r ∧
                  ∀ y ∈ A p, ∀ s ∈ A p, y ≠ s →
                    s(y, s) ∈ cycleSteps (C q) ∧ s(d, y) ∈ cycleSteps (C r) ∧ s(d, s) ∈ cycleSteps (C r) ∧
                    ((s(y, b) ∈ cycleSteps (C r) ∧ s(y, c) ∈ cycleSteps (C q)) ∨
                     (s(y, c) ∈ cycleSteps (C r) ∧ s(y, b) ∈ cycleSteps (C q))) := by
                intro p hpU
                have hp0 : p ≠ i0 := by simp [U3] at hpU; rcases hpU with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
                obtain ⟨y0, hy0A⟩ := Finset.card_pos.mp (by rw [(hAD_other p hp0).1]; omega : 0 < (A p).card)
                obtain ⟨q, hqU, r, hrU, hpq, hpr, hqr, s0, hs0W, hs0y0, hy0s0, hDr_eq⟩ := hforce_D p hpU y0 hy0A
                -- Show `s0 ∈ A p`!
                have hs0_in_A : s0 ∈ U3.biUnion A :=
                  hA_eq_D_union.symm ▸ Finset.mem_biUnion.mpr ⟨r, hrU, hDr_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s0)⟩
                rcases Finset.mem_biUnion.mp hs0_in_A with ⟨p', hp'U, hs0Ap'⟩
                obtain ⟨q', hq'U, r', hr'U, hp'q', hp'r', hq'r', s', hs'W, hs's0, hs0s', hDr'_eq⟩ := hforce_D p' hp'U s0 hs0Ap'
                have hr'_eq_r : r' = r := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hD_disj r' r hne)
                    (hDr'_eq ▸ Finset.mem_insert_self s0 _) (hDr_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s0))
                subst r'
                have hp'_eq_p : p' = p := by
                  -- `p' ∈ U3`, `p' ≠ r`, so `p' = p` or `p' = q`!
                  -- If `p' = q`, then `q' = p`, so `s(s0, s') ∈ C p` AND `s(s0, y0) ∈ C q = C p'` ->
                  -- WAIT: `s0 ∈ A p'`, so `s(a, s0) ∈ C p' = C q` AND `s(y0, s0) ∈ C q`!
                  -- Also `s(d, s0) ∈ C r`, so on `C q`, `s0`'s two neighbours are `a` and `y0`, leaving `s0` with `s'` on `C p` (`s' = y0` since `D r = {y0, s0} = {s0, s'}`!).
                  -- Wait: if `s' = y0`, then `s(s0, y0) ∈ C q' = C p` AND `s(s0, y0) ∈ C q`, contradicting edge-disjointness `p ≠ q`!!
                  by_contra hne
                  have hp'q : p' = q := by
                    rcases hU3_triple hpU hqU hrU hpq hpr hqr p' hp'U with h | h | h
                    · exact (hne h).elim
                    · exact h
                    · exact (hp'r' h).elim
                  subst p'
                  have hq'p : q' = p := by
                    rcases hU3_triple hpU hqU hrU hpq hpr hqr q' hq'U with h | h | h
                    · exact h
                    · exact (hp'q'.symm h).elim
                    · exact (hq'r' h).elim
                  subst q'
                  have hs'_eq_y0 : s' = y0 := by
                    have hm : s' ∈ ({y0, s0} : Finset V) :=
                      hDr_eq ▸ (hDr'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s'))
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with rfl | hEq; rfl; exact (hs's0 hEq).elim
                  subst s'
                  exact hC_disj p q hpq s(y0, s0) (by rwa [Sym2.eq_swap]) hy0s0
                subst p'
                have hAp_eq : A p = {y0, s0} := by
                  have hsub : ({y0, s0} : Finset V) ⊆ A p := by
                    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with rfl | rfl; exact hy0A; exact hs0Ap'
                  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hs0y0.symm, (hAD_other p hp0).1])).symm
                refine ⟨q, hqU, r, hrU, hpq, hpr, hqr, hAp_eq.trans hDr_eq.symm, ?_⟩
                intro y hyA s hsA hys
                have hy_in : y = y0 ∨ y = s0 := by rw [hAp_eq] at hyA; simpa using hyA
                have hs_in : s = y0 ∨ s = s0 := by rw [hAp_eq] at hsA; simpa using hsA
                have hys_pair : (y = y0 ∧ s = s0) ∨ (y = s0 ∧ s = y0) := by
                  rcases hy_in with rfl | rfl <;> rcases hs_in with rfl | rfl <;> tauto
                have hys_q : s(y, s) ∈ cycleSteps (C q) := by
                  rcases hys_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hy0s0; rwa [Sym2.eq_swap]
                have hdy_r : s(d, y) ∈ cycleSteps (C r) :=
                  ((hD_mem r y).mp (hDr_eq ▸ (hAp_eq ▸ hyA))).1
                have hds_r : s(d, s) ∈ cycleSteps (C r) :=
                  ((hD_mem r s).mp (hDr_eq ▸ (hAp_eq ▸ hsA))).1
                refine ⟨hys_q, hdy_r, hds_r, ?_⟩
                -- Every other neighbour of `y` on `C q` and `C r` must lie in `{b, c}` (cannot be `a` or outside `W \ {s}`)!
                have h4_eq : cycleNbrs (C q) y ∪ cycleNbrs (C r) y = {s, d, b, c} := by
                  have hyq := habs p hpU q hqU y hyA
                  have hyr := habs p hpU r hrU y hyA
                  have hdisj_qr : Disjoint (cycleNbrs (C q) y) (cycleNbrs (C r) y) :=
                    Finset.disjoint_left.mpr fun w hw1 hw2 =>
                      hC_disj q r hqr s(y, w) (mem_cycleNbrs_iff.mp hw1) (mem_cycleNbrs_iff.mp hw2)
                  have hcard4 : (cycleNbrs (C q) y ∪ cycleNbrs (C r) y).card = 4 := by
                    rw [Finset.card_union_of_disjoint hdisj_qr,
                      card_cycleNbrs (hC_valid q).1 (hC_valid q).2 hyq,
                      card_cycleNbrs (hC_valid r).1 (hC_valid r).2 hyr]
                  have hsub4 : cycleNbrs (C q) y ∪ cycleNbrs (C r) y ⊆ {s, d, b, c} := fun w hw => by
                    by_cases hwW : w ∈ ([a, b, c, d] : List V)
                    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hwW
                      rcases hwW with rfl | rfl | rfl | rfl
                      · exfalso
                        rcases Finset.mem_union.mp hw with h | h
                        · exact hC_disj p q hpq s(w, y) ((hA_mem p y).mp hyA).1 (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp h)
                        · exact hC_disj p r hpr s(w, y) ((hA_mem p y).mp hyA).1 (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp h)
                      · simp
                      · simp
                      · simp
                    · -- `w ∉ W`: must be `s`!
                      have hwy : w ≠ y := fun h => by
                        rcases Finset.mem_union.mp hw with h1 | h2
                        · exact not_mem_cycleNbrs_self_of_cycle (hC_valid q).1 (hC_valid q).2 hyq (h ▸ h1)
                        · exact not_mem_cycleNbrs_self_of_cycle (hC_valid r).1 (hC_valid r).2 hyr (h ▸ h2)
                      rcases Finset.mem_union.mp hw with hwq | hwr
                      · have : s ∉ D r ∨ w = s := by
                          by_contra hcon; push Not at hcon
                          exact hcon.2.symm (hext p hpU q hqU r hrU hpq hpr hqr y hyA w hwW hwy (mem_cycleNbrs_iff.mp hwq)
                            s (hDr_eq ▸ (hAp_eq ▸ hsA)) hys.symm)
                        rcases this with hno | rfl
                        · exact (hno (hDr_eq ▸ (hAp_eq ▸ hsA))).elim
                        · simp
                      · -- `w ∈ cycleNbrs (C r) y` with `w ∉ W`: then `hext p r q` forces `D q ⊆ {y, w}`,
                        -- impossible since `y ∈ D r` and `D q ∩ D r = ∅`!
                        exfalso
                        have hq0 : q ≠ i0 := by simp [U3] at hqU; rcases hqU with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
                        obtain ⟨z1, z2, hz12, hDq_eq⟩ := Finset.card_eq_two.mp (hAD_other q hq0).2
                        have hz_ney : ∀ z ∈ D q, z ≠ y := fun z hz h =>
                          Finset.disjoint_left.mp (hD_disj q r hqr) hz (h ▸ (hDr_eq ▸ (hAp_eq ▸ hyA)))
                        by_cases h1 : z1 = w
                        · exact (fun h => hz12 (h1.trans h.symm)) (hext p hpU r hrU q hqU hpr hpq hqr.symm y hyA w hwW hwy (mem_cycleNbrs_iff.mp hwr)
                            z2 (hDq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z2))
                            (hz_ney z2 (hDq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z2))))
                        · exact h1 (hext p hpU r hrU q hqU hpr hpq hqr.symm y hyA w hwW hwy (mem_cycleNbrs_iff.mp hwr)
                            z1 (hDq_eq ▸ Finset.mem_insert_self z1 {z2})
                            (hz_ney z1 (hDq_eq ▸ Finset.mem_insert_self z1 {z2})))
                  have hs_off := ((hA_mem p s).mp hsA).2
                  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hs_off
                  have hc4 : ({s, d, b, c} : Finset V).card = 4 := by
                    rw [Finset.card_insert_of_notMem (by simp [hs_off.2.1, hs_off.2.2.1, hs_off.2.2.2]),
                      Finset.card_insert_of_notMem (by simp [hbd.symm, hcd.symm]), Finset.card_pair hbc]
                  exact Finset.eq_of_subset_of_card_le hsub4 (by omega)
                have hb_in : b ∈ cycleNbrs (C q) y ∪ cycleNbrs (C r) y := h4_eq.symm ▸ by simp
                have hc_in : c ∈ cycleNbrs (C q) y ∪ cycleNbrs (C r) y := h4_eq.symm ▸ by simp
                have hs_in_q : s ∈ cycleNbrs (C q) y := mem_cycleNbrs_iff.mpr hys_q
                have hd_in_r : d ∈ cycleNbrs (C r) y := mem_cycleNbrs_iff.mpr (by rwa [Sym2.eq_swap])
                have hq2 := card_cycleNbrs (hC_valid q).1 (hC_valid q).2 (habs p hpU q hqU y hyA)
                have hr2 := card_cycleNbrs (hC_valid r).1 (hC_valid r).2 (habs p hpU r hrU y hyA)
                have hsb : s ≠ b := by have := ((hA_mem p s).mp hsA).2; simp at this; exact this.2.1
                have hsc : s ≠ c := by have := ((hA_mem p s).mp hsA).2; simp at this; exact this.2.2.1
                rcases Finset.mem_union.mp hb_in with hbq | hbr
                · right
                  have hc_notq : c ∉ cycleNbrs (C q) y := by
                    intro hcq
                    have hsub3 : ({s, b, c} : Finset V) ⊆ cycleNbrs (C q) y := by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl | rfl <;> assumption
                    have h3 := Finset.card_le_card hsub3
                    rw [Finset.card_insert_of_notMem (by simp [hsb, hsc]), Finset.card_pair hbc, hq2] at h3; omega
                  have hcr : c ∈ cycleNbrs (C r) y := by
                    rcases Finset.mem_union.mp hc_in with h | h; exact (hc_notq h).elim; exact h
                  exact ⟨mem_cycleNbrs_iff.mp hcr, mem_cycleNbrs_iff.mp hbq⟩
                · left
                  have hc_notr : c ∉ cycleNbrs (C r) y := by
                    intro hcr
                    have hsub3 : ({d, b, c} : Finset V) ⊆ cycleNbrs (C r) y := by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl | rfl <;> assumption
                    have h3 := Finset.card_le_card hsub3
                    rw [Finset.card_insert_of_notMem (by simp [hbd.symm, hcd.symm]), Finset.card_pair hbc, hr2] at h3; omega
                  have hcq : c ∈ cycleNbrs (C q) y := by
                    rcases Finset.mem_union.mp hc_in with h | h; exact h; exact (hc_notr h).elim
                  exact ⟨mem_cycleNbrs_iff.mp hbr, mem_cycleNbrs_iff.mp hcq⟩
              -- Step 4: Pick `i1 ∈ U3`, get `(q1, r1)` from `hpair_match i1` (`A i1 = D r1`), and `(q2, r2)` from `hpair_match r1` (`A r1 = D r2`, so `q2 = i1`? Wait: `A i1 = D r1`, `r1 ≠ i1`, so `A r1 = D q1` or `D i1`!):
              -- On `C r1`, we have BOTH its `D r1 = A i1 = {y1, y2}` AND the pair `A p2 = {t1, t2}` whose outside edge `s(t1, t2)` lies on `C r1`!
              obtain ⟨q1, hq1U, r1, hr1U, h1q1, h1r1, hq1r1, hA1_eq, hspec1⟩ := hpair_match i1 (by simp [U3])
              -- Find `p2 ∈ U3` whose `q` in `hpair_match` is `r1`!
              obtain ⟨q2, hq2U, r2, hr2U, hq1q2, hq1r2, hq2r2, hAq1_eq, hspec2⟩ := hpair_match q1 hq1U
              obtain ⟨q3, hq3U, r3, hr3U, hr1q3, hr1r3, hq3r3, hAr1_eq, hspec3⟩ := hpair_match r1 hr1U
              -- Since `r1, r2, r3` are pairwise distinct (as `A i1, A q1, A r1` are pairwise disjoint!), `r1 ≠ r2`, `r1 ≠ r3`, `r2 ≠ r3`!
              have hr2_ne_r1 : r2 ≠ r1 := fun h => by
                obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [(hAD_other i1 h01.symm).1]; omega : 0 < (A i1).card)
                exact Finset.disjoint_left.mp (hA_disj i1 q1 h1q1) hw (hAq1_eq.symm ▸ (h ▸ (hA1_eq ▸ hw)))
              have hr2_eq_i1 : r2 = i1 := by
                rcases hU3_triple (by simp [U3] : i1 ∈ U3) hq1U hr1U h1q1 h1r1 hq1r1 r2 hr2U with h | h | h
                · exact h
                · exact (hq1r2.symm h).elim
                · exact (hr2_ne_r1 h).elim
              have hq2_eq_r1 : q2 = r1 := by
                rcases hU3_triple (by simp [U3] : i1 ∈ U3) hq1U hr1U h1q1 h1r1 hq1r1 q2 hq2U with h | h | h
                · exact (hq2r2 (h.trans hr2_eq_i1.symm)).elim
                · exact (hq1q2.symm h).elim
                · exact h
              -- Now on `C r1`: `A i1 = D r1 = {y1, y2}` and `A q1 = {t1, t2}` with `s(t1, t2) ∈ C r1`!
              obtain ⟨y1, y2, hy12, hA1_pair⟩ := Finset.card_eq_two.mp (hAD_other i1 h01.symm).1
              have hq1_ne0 : q1 ≠ i0 := by simp [U3] at hq1U; rcases hq1U with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
              obtain ⟨t1, t2, ht12, hAq1_pair⟩ := Finset.card_eq_two.mp (hAD_other q1 hq1_ne0).1
              have hy1A : y1 ∈ A i1 := hA1_pair ▸ Finset.mem_insert_self y1 {y2}
              have hy2A : y2 ∈ A i1 := hA1_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y2)
              have ht1A : t1 ∈ A q1 := hAq1_pair ▸ Finset.mem_insert_self t1 {t2}
              have ht2A : t2 ∈ A q1 := hAq1_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t2)
              have hs_y1 := hspec1 y1 hy1A y2 hy2A hy12
              have hs_y2 := hspec1 y2 hy2A y1 hy1A hy12.symm
              have hs_t1 := hspec2 t1 ht1A t2 ht2A ht12
              have hs_t2 := hspec2 t2 ht2A t1 ht1A ht12.symm
              rw [hq2_eq_r1] at hs_t1 hs_t2
              -- Both `y1, y2` cannot see the same vertex of `{b, c}` on `C r1` (else 4-cycle `d-y1-b-y2-d` omitting `a`!).
              -- And `t1, t2` likewise see `{b, c}` on `C r1` (otherwise `d-t1-b-t2-d` on `C r2 = C i1` omitting `a`!)!
              -- Thus `S7 = {b, c, d, y1, y2, t1, t2}` is CLOSED under `cycleSteps (C r1)` and omits `a`!
              have hno_same_4cyc : ∀ (idx : Fin 4) (u1 u2 w : V), u1 ≠ u2 → u1 ≠ d → u2 ≠ d → u1 ≠ w → u2 ≠ w → d ≠ w →
                  w ≠ a → u1 ≠ a → u2 ≠ a →
                  s(d, u1) ∈ cycleSteps (C idx) → s(d, u2) ∈ cycleSteps (C idx) →
                  s(u1, w) ∈ cycleSteps (C idx) → s(u2, w) ∈ cycleSteps (C idx) → False := by
                intro idx u1 u2 w hu12 hu1d hu2d hu1w hu2w hdw hwa hu1a hu2a hdu1 hdu2 hu1w_e hu2w_e
                have hcl : ∀ x ∈ C idx, x ∈ ([d, u1, w, u2] : List V) → ∀ v, s(x, v) ∈ cycleSteps (C idx) →
                    v ∈ ([d, u1, w, u2] : List V) := by
                  intro x hxC hx4 v hxv
                  have htwo : ∀ (z : V) {p q : V}, z ∈ C idx → p ≠ q →
                      s(z, p) ∈ cycleSteps (C idx) → s(z, q) ∈ cycleSteps (C idx) →
                      s(z, v) ∈ cycleSteps (C idx) → v = p ∨ v = q := fun z p q hzC hpq hzp hzq hzv => by
                    obtain ⟨z1, z2, _, _, hz12, _, _, hznbr⟩ := cycle_two_nbrs (hC_valid idx).1 (hC_valid idx).2 hzC
                    have hp' := (hznbr p).mp hzp; have hq' := (hznbr q).mp hzq; have hv' := (hznbr v).mp hzv
                    rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
                    · exact (hpq rfl).elim
                    · exact hv'
                    · exact hv'.symm
                    · exact (hpq rfl).elim
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx4 ⊢
                  rcases hx4 with rfl | rfl | rfl | rfl
                  · rcases htwo x hxC hu12 hdu1 hdu2 hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC hdw (by rwa [Sym2.eq_swap]) hu1w_e hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC hu12 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC hdw (by rwa [Sym2.eq_swap]) hu2w_e hxv with rfl | rfl <;> simp
                have ha4 := cycle_closed_subset (hC_valid idx).1 (hC_valid idx).2
                  (· ∈ ([d, u1, w, u2] : List V)) ⟨d, hd_all idx, by simp⟩ hcl a (ha_all idx)
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha4
                rcases ha4 with h | h | h | h
                · exact had h
                · exact hu1a h.symm
                · exact hwa h.symm
                · exact hu2a h.symm
              have hy1_off := ((hA_mem i1 y1).mp hy1A).2
              have hy2_off := ((hA_mem i1 y2).mp hy2A).2
              have ht1_off := ((hA_mem q1 t1).mp ht1A).2
              have ht2_off := ((hA_mem q1 t2).mp ht2A).2
              simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hy1_off hy2_off ht1_off ht2_off
              -- `y1, y2` see opposite members of `{b, c}` on `C r1`, and `t1, t2` see opposite members of `{b, c}` on `C r1`!
              have hy_opp : (s(y1, b) ∈ cycleSteps (C r1) ∧ s(y2, c) ∈ cycleSteps (C r1)) ∨
                  (s(y1, c) ∈ cycleSteps (C r1) ∧ s(y2, b) ∈ cycleSteps (C r1)) := by
                rcases hs_y1.2.2.2 with ⟨hy1b, _⟩ | ⟨hy1c, _⟩ <;> rcases hs_y2.2.2.2 with ⟨hy2b, _⟩ | ⟨hy2c, _⟩
                · exact (hno_same_4cyc r1 y1 y2 b hy12 hy1_off.2.2.2 hy2_off.2.2.2 hy1_off.2.1 hy2_off.2.1 hbd.symm hab.symm hy1_off.1 hy2_off.1 hs_y1.2.1 hs_y1.2.2.1 hy1b hy2b).elim
                · exact Or.inl ⟨hy1b, hy2c⟩
                · exact Or.inr ⟨hy1c, hy2b⟩
                · exact (hno_same_4cyc r1 y1 y2 c hy12 hy1_off.2.2.2 hy2_off.2.2.2 hy1_off.2.2.1 hy2_off.2.2.1 hcd.symm hac.symm hy1_off.1 hy2_off.1 hs_y1.2.1 hs_y1.2.2.1 hy1c hy2c).elim
              have ht_opp : (s(t1, b) ∈ cycleSteps (C r1) ∧ s(t2, c) ∈ cycleSteps (C r1)) ∨
                  (s(t1, c) ∈ cycleSteps (C r1) ∧ s(t2, b) ∈ cycleSteps (C r1)) := by
                rcases hs_t1.2.2.2 with ⟨ht1b_r2, ht1c_r1⟩ | ⟨ht1c_r2, ht1b_r1⟩ <;>
                  rcases hs_t2.2.2.2 with ⟨ht2b_r2, ht2c_r1⟩ | ⟨ht2c_r2, ht2b_r1⟩
                · exact (hno_same_4cyc r2 t1 t2 b ht12 ht1_off.2.2.2 ht2_off.2.2.2 ht1_off.2.1 ht2_off.2.1 hbd.symm hab.symm ht1_off.1 ht2_off.1 hs_t1.2.1 hs_t1.2.2.1 ht1b_r2 ht2b_r2).elim
                · exact Or.inr ⟨ht1c_r1, ht2b_r1⟩
                · exact Or.inl ⟨ht1b_r1, ht2c_r1⟩
                · exact (hno_same_4cyc r2 t1 t2 c ht12 ht1_off.2.2.2 ht2_off.2.2.2 ht1_off.2.2.1 ht2_off.2.2.1 hcd.symm hac.symm ht1_off.1 ht2_off.1 hs_t1.2.1 hs_t1.2.2.1 ht1c_r2 ht2c_r2).elim
              -- Every vertex of `S7 = [d, y1, y2, b, c, t1, t2]` has TWO distinct neighbours in `S7` on `C r1`,
              -- so `cycle_closed_subset` puts `a ∈ S7`, contradiction!
              have hyt_disj : ∀ y ∈ A i1, ∀ t ∈ A q1, y ≠ t := fun y hy t ht h =>
                Finset.disjoint_left.mp (hA_disj i1 q1 h1q1) hy (h ▸ ht)
              have hy1t1 := hyt_disj y1 hy1A t1 ht1A
              have hy1t2 := hyt_disj y1 hy1A t2 ht2A
              have hy2t1 := hyt_disj y2 hy2A t1 ht1A
              have hy2t2 := hyt_disj y2 hy2A t2 ht2A
              have hS7_closed : ∀ x ∈ C r1, x ∈ ([d, y1, y2, b, c, t1, t2] : List V) →
                  ∀ v, s(x, v) ∈ cycleSteps (C r1) → v ∈ ([d, y1, y2, b, c, t1, t2] : List V) := by
                intro x hxC hx7 v hxv
                have htwo : ∀ (z : V) {p q : V}, z ∈ C r1 → p ≠ q →
                    s(z, p) ∈ cycleSteps (C r1) → s(z, q) ∈ cycleSteps (C r1) →
                    s(z, v) ∈ cycleSteps (C r1) → v = p ∨ v = q := fun z p q hzC hpq hzp hzq hzv => by
                  obtain ⟨z1, z2, _, _, hz12, _, _, hznbr⟩ := cycle_two_nbrs (hC_valid r1).1 (hC_valid r1).2 hzC
                  have hp' := (hznbr p).mp hzp; have hq' := (hznbr q).mp hzq; have hv' := (hznbr v).mp hzv
                  rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
                  · exact (hpq rfl).elim
                  · exact hv'
                  · exact hv'.symm
                  · exact (hpq rfl).elim
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx7 ⊢
                rcases hx7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · rcases htwo x hxC hy12 hs_y1.2.1 hs_y1.2.2.1 hxv with rfl | rfl <;> simp
                · rcases hy_opp with ⟨hy1b, _⟩ | ⟨hy1c, _⟩
                  · rcases htwo x hxC hbd.symm (by rw [Sym2.eq_swap]; exact hs_y1.2.1) hy1b hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC hcd.symm (by rw [Sym2.eq_swap]; exact hs_y1.2.1) hy1c hxv with rfl | rfl <;> simp
                · rcases hy_opp with ⟨_, hy2c⟩ | ⟨_, hy2b⟩
                  · rcases htwo x hxC hcd.symm (by rw [Sym2.eq_swap]; exact hs_y1.2.2.1) hy2c hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC hbd.symm (by rw [Sym2.eq_swap]; exact hs_y1.2.2.1) hy2b hxv with rfl | rfl <;> simp
                · rcases hy_opp with ⟨hy1b, _⟩ | ⟨_, hy2b⟩ <;> rcases ht_opp with ⟨ht1b, _⟩ | ⟨_, ht2b⟩
                  · rcases htwo x hxC hy1t1 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC hy1t2 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC hy2t1 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC hy2t2 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hxv with rfl | rfl <;> simp
                · rcases hy_opp with ⟨_, hy2c⟩ | ⟨hy1c, _⟩ <;> rcases ht_opp with ⟨_, ht2c⟩ | ⟨ht1c, _⟩
                  · rcases htwo x hxC hy2t2 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC hy2t1 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC hy1t2 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC hy1t1 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hxv with rfl | rfl <;> simp
                · rcases ht_opp with ⟨ht1b, _⟩ | ⟨ht1c, _⟩
                  · rcases htwo x hxC ht2_off.2.1 hs_t1.1 ht1b hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC ht2_off.2.2.1 hs_t1.1 ht1c hxv with rfl | rfl <;> simp
                · rcases ht_opp with ⟨_, ht2c⟩ | ⟨_, ht2b⟩
                  · rcases htwo x hxC ht1_off.2.2.1 hs_t2.1 ht2c hxv with rfl | rfl <;> simp
                  · rcases htwo x hxC ht1_off.2.1 hs_t2.1 ht2b hxv with rfl | rfl <;> simp
              have ha7 := cycle_closed_subset (hC_valid r1).1 (hC_valid r1).2
                (· ∈ ([d, y1, y2, b, c, t1, t2] : List V)) ⟨d, hd_all r1, by simp⟩ hS7_closed a (ha_all r1)
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha7
              rcases ha7 with h | h | h | h | h | h | h
              · exact had h
              · exact hy1_off.1 h.symm
              · exact hy2_off.1 h.symm
              · exact hab h
              · exact hac h
              · exact ht1_off.1 h.symm
              · exact ht2_off.1 h.symm
      · -- **Subcase 2: NO cycle uses all 3 chords `ac, ad, bd`!**
        push Not at h3ch
        -- Prove helper assuming `∀ i, (A i).Nonempty`; if some `A i` is empty, reverse `W` so all `D i` (new `A i`) are nonempty!
        have hno3_of_allA_nonempty : ∀ {a' b' c' d' : V} {Cf : Fin 4 → List V},
            Patch [a', b', c', d'] [Cf 0, Cf 1, Cf 2, Cf 3] →
            ((∀ i : Fin 4, b' ∈ Cf i) ∨ (∀ i : Fin 4, c' ∈ Cf i)) →
            (∀ i : Fin 4, a' ∈ Cf i) → (∀ i : Fin 4, d' ∈ Cf i) →
            (∀ i : Fin 4, ¬ (s(a', c') ∈ cycleSteps (Cf i) ∧ s(a', d') ∈ cycleSteps (Cf i) ∧ s(b', d') ∈ cycleSteps (Cf i))) →
            (∀ i : Fin 4, ((cycleNbrs (Cf i) a').filter fun x => x ∉ ([a', b', c', d'] : List V)).Nonempty) →
            PathCover (bag [a', b', c', d'] [Cf 0, Cf 1, Cf 2, Cf 3]) 5 := by
          intro a' b' c' d' Cf hp4 hcm ha' hd' hno3' hA_ne'
          let A' : Fin 4 → Finset V := fun i => (cycleNbrs (Cf i) a').filter fun x => x ∉ ([a', b', c', d'] : List V)
          let D' : Fin 4 → Finset V := fun i => (cycleNbrs (Cf i) d').filter fun x => x ∉ ([a', b', c', d'] : List V)
          have hCf_val : ∀ i : Fin 4, 3 ≤ (Cf i).length ∧ (Cf i).Nodup := fun i => hp4.2.2.1.1 (Cf i) (by fin_cases i <;> simp)
          have hCf_disj : ∀ (i j : Fin 4), i ≠ j → ∀ e, e ∈ cycleSteps (Cf i) → e ∉ cycleSteps (Cf j) := by
            intro i j hij e hei hej
            have h1 : e ∈ cycleSteps ([Cf 0, Cf 1, Cf 2, Cf 3][i.1]'(by simp)) := by fin_cases i <;> exact hei
            have h2 : e ∈ cycleSteps ([Cf 0, Cf 1, Cf 2, Cf 3][j.1]'(by simp)) := by fin_cases j <;> exact hej
            exact p9_cycles_edge_disjoint hp4.2.2.1 (i := i.1) (j := j.1) (by simp) (by simp)
              (fun h => hij (Fin.ext h)) h1 h2
          have hA'_mem : ∀ i x, x ∈ A' i ↔ s(a', x) ∈ cycleSteps (Cf i) ∧ x ∉ ([a', b', c', d'] : List V) := fun i x => by
            simp [A', mem_cycleNbrs_iff]
          have hD'_mem : ∀ i x, x ∈ D' i ↔ s(d', x) ∈ cycleSteps (Cf i) ∧ x ∉ ([a', b', c', d'] : List V) := fun i x => by
            simp [D', mem_cycleNbrs_iff]
          have hA'_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (A' i) (A' j) := fun i j hij =>
            Finset.disjoint_left.mpr fun x hxi hxj =>
              hCf_disj i j hij s(a', x) ((hA'_mem i x).mp hxi).1 ((hA'_mem j x).mp hxj).1
          have hD'_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (D' i) (D' j) := fun i j hij =>
            Finset.disjoint_left.mpr fun x hxi hxj =>
              hCf_disj i j hij s(d', x) ((hD'_mem i x).mp hxi).1 ((hD'_mem j x).mp hxj).1
          have hW'nd := hp4.2.1
          have hab' : a' ≠ b' := by intro h; rw [h] at hW'nd; simp at hW'nd
          have hcd' : c' ≠ d' := by intro h; rw [h] at hW'nd; simp at hW'nd
          have hA'_card : ∀ i : Fin 4,
              (A' i).card + (if s(a', c') ∈ cycleSteps (Cf i) then 1 else 0) +
              (if s(a', d') ∈ cycleSteps (Cf i) then 1 else 0) = 2 := by
            intro i
            have h2 := card_cycleNbrs (hCf_val i).1 (hCf_val i).2 (ha' i)
            have hno_aa := not_mem_cycleNbrs_self_of_cycle (hCf_val i).1 (hCf_val i).2 (ha' i)
            have hno_ab : b' ∉ cycleNbrs (Cf i) a' := fun h =>
              p9_patch_no_path_edge_in_mem hp4 (by fin_cases i <;> simp) (by simp [steps]) (mem_cycleNbrs_iff.mp h)
            have hcomp : (cycleNbrs (Cf i) a').filter (fun x => x ∈ ([a', b', c', d'] : List V)) =
                ((if s(a', c') ∈ cycleSteps (Cf i) then ({c'} : Finset V) else ∅) ∪
                 (if s(a', d') ∈ cycleSteps (Cf i) then ({d'} : Finset V) else ∅)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_union, List.mem_cons, List.mem_nil_iff, or_false]
              constructor
              · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
                · exact (hno_aa hx).elim
                · exact (hno_ab hx).elim
                · left; rw [if_pos (mem_cycleNbrs_iff.mp hx)]; simp
                · right; rw [if_pos (mem_cycleNbrs_iff.mp hx)]; simp
              · rintro (h | h) <;> split_ifs at h with hc
                · rw [Finset.mem_singleton.mp h]; exact ⟨mem_cycleNbrs_iff.mpr hc, Or.inr (Or.inr (Or.inl rfl))⟩
                · cases h
                · rw [Finset.mem_singleton.mp h]; exact ⟨mem_cycleNbrs_iff.mpr hc, Or.inr (Or.inr (Or.inr rfl))⟩
                · cases h
            have hsp := p9_card_filter_add_not (cycleNbrs (Cf i) a')
              (fun x => x ∈ ([a', b', c', d'] : List V))
            rw [h2, hcomp, Finset.card_union_of_disjoint (by split_ifs <;> simp [hcd'])] at hsp
            have hc1 : (if s(a', c') ∈ cycleSteps (Cf i) then ({c'} : Finset V) else ∅).card =
                if s(a', c') ∈ cycleSteps (Cf i) then 1 else 0 := by split_ifs <;> simp
            have hd1 : (if s(a', d') ∈ cycleSteps (Cf i) then ({d'} : Finset V) else ∅).card =
                if s(a', d') ∈ cycleSteps (Cf i) then 1 else 0 := by split_ifs <;> simp
            change (if s(a', c') ∈ cycleSteps (Cf i) then ({c'} : Finset V) else ∅).card +
              (if s(a', d') ∈ cycleSteps (Cf i) then ({d'} : Finset V) else ∅).card + (A' i).card = 2 at hsp
            rw [hc1, hd1] at hsp; omega
          have hD'_card : ∀ i : Fin 4,
              (D' i).card + (if s(a', d') ∈ cycleSteps (Cf i) then 1 else 0) +
              (if s(b', d') ∈ cycleSteps (Cf i) then 1 else 0) = 2 := by
            intro i
            have h2 := card_cycleNbrs (hCf_val i).1 (hCf_val i).2 (hd' i)
            have hno_dd := not_mem_cycleNbrs_self_of_cycle (hCf_val i).1 (hCf_val i).2 (hd' i)
            have hno_cd : c' ∉ cycleNbrs (Cf i) d' := fun h =>
              p9_patch_no_path_edge_in_mem hp4 (S := Cf i) (by fin_cases i <;> simp) (e := s(c', d')) (by simp [steps]) (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp h)
            have hcomp : (cycleNbrs (Cf i) d').filter (fun x => x ∈ ([a', b', c', d'] : List V)) =
                ((if s(a', d') ∈ cycleSteps (Cf i) then ({a'} : Finset V) else ∅) ∪
                 (if s(b', d') ∈ cycleSteps (Cf i) then ({b'} : Finset V) else ∅)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_union, List.mem_cons, List.mem_nil_iff, or_false]
              constructor
              · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
                · left; rw [if_pos (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp hx)]; simp
                · right; rw [if_pos (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp hx)]; simp
                · exact (hno_cd hx).elim
                · exact (hno_dd hx).elim
              · rintro (h | h) <;> split_ifs at h with hc
                · rw [Finset.mem_singleton.mp h]; exact ⟨mem_cycleNbrs_iff.mpr (by rwa [Sym2.eq_swap]), Or.inl rfl⟩
                · cases h
                · rw [Finset.mem_singleton.mp h]; exact ⟨mem_cycleNbrs_iff.mpr (by rwa [Sym2.eq_swap]), Or.inr (Or.inl rfl)⟩
                · cases h
            have hsp := p9_card_filter_add_not (cycleNbrs (Cf i) d')
              (fun x => x ∈ ([a', b', c', d'] : List V))
            rw [h2, hcomp, Finset.card_union_of_disjoint (by split_ifs <;> simp [hab'])] at hsp
            have ha1 : (if s(a', d') ∈ cycleSteps (Cf i) then ({a'} : Finset V) else ∅).card =
                if s(a', d') ∈ cycleSteps (Cf i) then 1 else 0 := by split_ifs <;> simp
            have hb1 : (if s(b', d') ∈ cycleSteps (Cf i) then ({b'} : Finset V) else ∅).card =
                if s(b', d') ∈ cycleSteps (Cf i) then 1 else 0 := by split_ifs <;> simp
            change (if s(a', d') ∈ cycleSteps (Cf i) then ({a'} : Finset V) else ∅).card +
              (if s(b', d') ∈ cycleSteps (Cf i) then ({b'} : Finset V) else ∅).card + (D' i).card = 2 at hsp
            rw [ha1, hb1] at hsp; omega
          have hsum_A'_ge6 : 6 ≤ (Finset.univ.biUnion A').card := by
            rw [Finset.card_biUnion (fun p _ q _ hpq => hA'_disj p q hpq)]
            have hsum_ac : ∑ i : Fin 4, (if s(a', c') ∈ cycleSteps (Cf i) then 1 else 0) ≤ 1 := by
              by_cases hex : ∃ i : Fin 4, s(a', c') ∈ cycleSteps (Cf i)
              · obtain ⟨i, hi⟩ := hex
                rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg (hCf_disj i j hji.symm _ hi)])
                  (fun h => (h (Finset.mem_univ i)).elim), if_pos hi]
              · push Not at hex; simp [hex]
            have hsum_ad : ∑ i : Fin 4, (if s(a', d') ∈ cycleSteps (Cf i) then 1 else 0) ≤ 1 := by
              by_cases hex : ∃ i : Fin 4, s(a', d') ∈ cycleSteps (Cf i)
              · obtain ⟨i, hi⟩ := hex
                rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg (hCf_disj i j hji.symm _ hi)])
                  (fun h => (h (Finset.mem_univ i)).elim), if_pos hi]
              · push Not at hex; simp [hex]
            have htot : ∑ i : Fin 4, ((A' i).card + (if s(a', c') ∈ cycleSteps (Cf i) then 1 else 0) +
                (if s(a', d') ∈ cycleSteps (Cf i) then 1 else 0)) = 8 := by
              trans ∑ _i : Fin 4, (2 : ℕ)
              · exact Finset.sum_congr rfl fun i _ => hA'_card i
              · simp
            simp only [Finset.sum_add_distrib] at htot; omega
          have hsum_D'_ge6 : 6 ≤ (Finset.univ.biUnion D').card := by
            rw [Finset.card_biUnion (fun p _ q _ hpq => hD'_disj p q hpq)]
            have hsum_ad : ∑ i : Fin 4, (if s(a', d') ∈ cycleSteps (Cf i) then 1 else 0) ≤ 1 := by
              by_cases hex : ∃ i : Fin 4, s(a', d') ∈ cycleSteps (Cf i)
              · obtain ⟨i, hi⟩ := hex
                rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg (hCf_disj i j hji.symm _ hi)])
                  (fun h => (h (Finset.mem_univ i)).elim), if_pos hi]
              · push Not at hex; simp [hex]
            have hsum_bd : ∑ i : Fin 4, (if s(b', d') ∈ cycleSteps (Cf i) then 1 else 0) ≤ 1 := by
              by_cases hex : ∃ i : Fin 4, s(b', d') ∈ cycleSteps (Cf i)
              · obtain ⟨i, hi⟩ := hex
                rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg (hCf_disj i j hji.symm _ hi)])
                  (fun h => (h (Finset.mem_univ i)).elim), if_pos hi]
              · push Not at hex; simp [hex]
            have htot : ∑ i : Fin 4, ((D' i).card + (if s(a', d') ∈ cycleSteps (Cf i) then 1 else 0) +
                (if s(b', d') ∈ cycleSteps (Cf i) then 1 else 0)) = 8 := by
              trans ∑ _i : Fin 4, (2 : ℕ)
              · exact Finset.sum_congr rfl fun i _ => hD'_card i
              · simp
            simp only [Finset.sum_add_distrib] at htot; omega
          -- Helper: any cycle containing all `A'`-vertices has length `>= 8`!
          have hlen8_of_allA : ∀ l : Fin 4, (∀ p : Fin 4, ∀ y ∈ A' p, y ∈ Cf l) → 8 ≤ (Cf l).length := by
            intro l hall
            have hsub : insert a' (insert d' (Finset.univ.biUnion A')) ⊆ (Cf l).toFinset := by
              intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact List.mem_toFinset.mpr (ha' l)
              · rcases Finset.mem_insert.mp hw' with rfl | hw''
                · exact List.mem_toFinset.mpr (hd' l)
                · rcases Finset.mem_biUnion.mp hw'' with ⟨p, _, hwp⟩
                  exact List.mem_toFinset.mpr (hall p w hwp)
            have ha_notU : a' ∉ Finset.univ.biUnion A' := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨p, _, hp⟩; exact ((hA'_mem p a').mp hp).2 (by simp)
            have hd_notU : d' ∉ Finset.univ.biUnion A' := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨p, _, hp⟩; exact ((hA'_mem p d').mp hp).2 (by simp)
            have had' : a' ≠ d' := by intro h; rw [h] at hW'nd; simp at hW'nd
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [had', ha_notU]),
              Finset.card_insert_of_notMem hd_notU, List.toFinset_card_of_nodup (hCf_val l).2] at hc
            omega
          by_cases habs : ∃ j i : Fin 4, ∃ y ∈ A' j, y ∉ Cf i
          · -- Absence exists! Handle `D' l = ∅` first, then all `D'` nonempty!
            by_cases hD_empty : ∃ l : Fin 4, D' l = ∅
            · obtain ⟨l, hDl_empty⟩ := hD_empty
              -- If some absence involves `l` as `i` or `j`, the remaining two `D'`-sets BOTH have size 2!
              -- If NO absence involves `l`, `Cf l` contains every `A'`-vertex (length `>= 8`), so reserve `Cf l` as `R`!
              by_cases hl_inv : ∃ j i : Fin 4, (j = l ∨ i = l) ∧ ∃ y ∈ A' j, y ∉ Cf i
              · obtain ⟨j, i, hji_l, y, hyA, hy_noti⟩ := hl_inv
                have hji : j ≠ i := fun h => hy_noti (h ▸ (mem_of_mem_cycleSteps ((hA'_mem j y).mp hyA).1).2)
                obtain ⟨R_idx, S_idx, hjR, hjS, hiR, hiS, hRS⟩ := p9_fin4_other_two hji
                have hRl : R_idx ≠ l := by rcases hji_l with rfl | rfl; exact hjR.symm; exact hiR.symm
                have hSl : S_idx ≠ l := by rcases hji_l with rfl | rfl; exact hjS.symm; exact hiS.symm
                -- Since `D' l = ∅`, `Cf l` uses BOTH `s(a', d')` and `s(b', d')`, so `|D' R_idx| = |D' S_idx| = 2`!
                have hl_both : s(a', d') ∈ cycleSteps (Cf l) ∧ s(b', d') ∈ cycleSteps (Cf l) := by
                  have h := hD'_card l; rw [hDl_empty, Finset.card_empty] at h
                  split_ifs at h with h1 h2
                  · exact ⟨h1, h2⟩
                  · omega
                  · omega
                  · omega
                have hDS2 : (D' S_idx).card = 2 := by
                  have h := hD'_card S_idx
                  rw [if_neg (hCf_disj l S_idx hSl.symm _ hl_both.1),
                    if_neg (hCf_disj l S_idx hSl.symm _ hl_both.2)] at h; omega
                have hDR2 : (D' R_idx).card = 2 := by
                  have h := hD'_card R_idx
                  rw [if_neg (hCf_disj l R_idx hRl.symm _ hl_both.1),
                    if_neg (hCf_disj l R_idx hRl.symm _ hl_both.2)] at h; omega
                obtain ⟨t, htA⟩ := hA_ne' i
                obtain ⟨z, hzD, hzt⟩ : ∃ z ∈ D' S_idx, z ≠ t := by
                  obtain ⟨z1, z2, hz12, hDeq⟩ := Finset.card_eq_two.mp hDS2
                  by_cases h1 : z1 = t
                  · exact ⟨z2, hDeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z2), fun h => hz12 (h1.trans h.symm)⟩
                  · exact ⟨z1, hDeq ▸ Finset.mem_insert_self z1 {z2}, h1⟩
                have hperm := p9_perm_four_of_fin4 (C := Cf) hji hjR hjS hiR hiS hRS
                rw [bag_perm hperm]
                refine p9_two_cycle_omission_split (patch_perm hp4 hperm) ((hA'_mem j y).mp hyA).1 hy_noti
                  ((hA'_mem i t).mp htA).1 ((hA'_mem i t).mp htA).2 fun hp5 => ?_
                have hR_out : ∃ w ∈ Cf R_idx, w ∉ ([t, a', b', c', d', z] : List V) := by
                  obtain ⟨w1, w2, hw12, hDeq⟩ := Finset.card_eq_two.mp hDR2
                  have hw_off : ∀ w ∈ D' R_idx, w ∈ Cf R_idx ∧ w ∉ ([a', b', c', d', z] : List V) := fun w hw => by
                    have h1 := (hD'_mem R_idx w).mp hw
                    have hne_z : w ≠ z := fun h => Finset.disjoint_left.mp (hD'_disj R_idx S_idx hRS) hw (h ▸ hzD)
                    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h1 ⊢
                    exact ⟨(mem_of_mem_cycleSteps h1.1).2, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, hne_z⟩
                  by_cases h1 : w1 = t
                  · have hw2 := hw_off w2 (hDeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))
                    have hw2t : w2 ≠ t := fun h => hw12 (h1.trans h.symm)
                    exact ⟨w2, hw2.1, by simp [hw2.2, hw2t]⟩
                  · have hw1 := hw_off w1 (hDeq ▸ Finset.mem_insert_self w1 {w2})
                    exact ⟨w1, hw1.1, by simp [hw1.2, h1]⟩
                have hcm2 : (b' ∈ Cf R_idx ∧ b' ∈ Cf S_idx) ∨ (c' ∈ Cf R_idx ∧ c' ∈ Cf S_idx) := by
                  rcases hcm with hb | hc; exact Or.inl ⟨hb R_idx, hb S_idx⟩; exact Or.inr ⟨hc R_idx, hc S_idx⟩
                have hz_not5 : z ∉ ([t, a', b', c', d'] : List V) := by
                  have h1 := ((hD'_mem S_idx z).mp hzD).2; simp [hzt, h1]
                exact p9_tabcd_open_S_finish hp5 hcm2 (ha' R_idx) (hd' R_idx) hz_not5 ((hD'_mem S_idx z).mp hzD).1 (Or.inl hR_out)
              · -- No absence involves `l`: `Cf l` has length `>= 8`! Take any absence `(j, i, y)` (`j, i ≠ l`) and reserve `Cf l` as `R`!
                push Not at hl_inv
                obtain ⟨j, i, y, hyA, hy_noti⟩ := habs
                have hji : j ≠ i := fun h => hy_noti (h ▸ (mem_of_mem_cycleSteps ((hA'_mem j y).mp hyA).1).2)
                have hjl : j ≠ l := fun h => hy_noti (hl_inv j i (Or.inl h) y hyA)
                have hil : i ≠ l := fun h => hy_noti (hl_inv j i (Or.inr h) y hyA)
                obtain ⟨S_idx, hSj, hSi, hSl⟩ : ∃ S_idx : Fin 4, S_idx ≠ j ∧ S_idx ≠ i ∧ S_idx ≠ l := by
                  obtain ⟨r1, r2, h1, h2, h3, h4, h5⟩ := p9_fin4_other_two hji
                  by_cases h1l : r1 = l
                  · exact ⟨r2, h2.symm, h4.symm, fun h => h5 (h1l.trans h.symm)⟩
                  · exact ⟨r1, h1.symm, h3.symm, h1l⟩
                have hl_both : s(a', d') ∈ cycleSteps (Cf l) ∧ s(b', d') ∈ cycleSteps (Cf l) := by
                  have h := hD'_card l; rw [hDl_empty, Finset.card_empty] at h
                  split_ifs at h with h1 h2 <;> [exact ⟨h1, h2⟩; omega; omega; omega]
                have hDS2 : (D' S_idx).card = 2 := by
                  have h := hD'_card S_idx
                  rw [if_neg (hCf_disj l S_idx hSl.symm _ hl_both.1),
                    if_neg (hCf_disj l S_idx hSl.symm _ hl_both.2)] at h; omega
                obtain ⟨t, htA⟩ := hA_ne' i
                obtain ⟨z, hzD, hzt⟩ : ∃ z ∈ D' S_idx, z ≠ t := by
                  obtain ⟨z1, z2, hz12, hDeq⟩ := Finset.card_eq_two.mp hDS2
                  by_cases h1 : z1 = t
                  · exact ⟨z2, hDeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z2), fun h => hz12 (h1.trans h.symm)⟩
                  · exact ⟨z1, hDeq ▸ Finset.mem_insert_self z1 {z2}, h1⟩
                have hlen_l : 8 ≤ (Cf l).length :=
                  hlen8_of_allA l fun p w hw => hl_inv p l (Or.inr rfl) w hw
                have hperm := p9_perm_four_of_fin4 (C := Cf) hji hjl hSj.symm hil hSi.symm hSl.symm
                rw [bag_perm hperm]
                refine p9_two_cycle_omission_split (patch_perm hp4 hperm) ((hA'_mem j y).mp hyA).1 hy_noti
                  ((hA'_mem i t).mp htA).1 ((hA'_mem i t).mp htA).2 fun hp5 => ?_
                have hR_out : ∃ w ∈ Cf l, w ∉ ([t, a', b', c', d', z] : List V) := by
                  by_contra hall; push Not at hall
                  have hsub : (Cf l).toFinset ⊆ ([t, a', b', c', d', z] : List V).toFinset := fun w hw =>
                    List.mem_toFinset.mpr (hall w (List.mem_toFinset.mp hw))
                  have hc := Finset.card_le_card hsub
                  rw [List.toFinset_card_of_nodup (hCf_val l).2] at hc
                  have hle := List.toFinset_card_le [t, a', b', c', d', z]; simp only [List.length_cons, List.length_nil] at hle; omega
                have hcm2 : (b' ∈ Cf l ∧ b' ∈ Cf S_idx) ∨ (c' ∈ Cf l ∧ c' ∈ Cf S_idx) := by
                  rcases hcm with hb | hc; exact Or.inl ⟨hb l, hb S_idx⟩; exact Or.inr ⟨hc l, hc S_idx⟩
                have hz_not5 : z ∉ ([t, a', b', c', d'] : List V) := by
                  have h1 := ((hD'_mem S_idx z).mp hzD).2; simp [hzt, h1]
                exact p9_tabcd_open_S_finish hp5 hcm2 (ha' l) (hd' l) hz_not5 ((hD'_mem S_idx z).mp hzD).1 (Or.inl hR_out)
            · -- All `A'` and `D'` sets are nonempty! Use exact singleton `(A', D')` dispatch (`MANUSCRIPT.md` line 935)!
              push Not at hD_empty
              have hD_ne' : ∀ k : Fin 4, (D' k).Nonempty := hD_empty
              obtain ⟨j, i, y, hyA, hy_noti⟩ := habs
              have hji : j ≠ i := fun h => hy_noti (h ▸ (mem_of_mem_cycleSteps ((hA'_mem j y).mp hyA).1).2)
              obtain ⟨R_idx, S_idx, hjR, hjS, hiR, hiS, hRS⟩ := p9_fin4_other_two hji
              -- Helper: given a choice of `(t ∈ A' i, R0, S0)` with `{R0, S0} = {R_idx, S_idx}` and `z ∈ D' S0 \ {t}`,
              -- if either `|A' R0| = 2` or `|D' R0| = 2` or `(z ∉ A' R0)` or `(t ∉ D' R0)` or `R0` uses only `s(a', d')`, we finish!
              have hfinish_RS : ∀ (R0 S0 : Fin 4) (hjR0 : j ≠ R0) (hjS0 : j ≠ S0) (hiR0 : i ≠ R0) (hiS0 : i ≠ S0) (hRS0 : R0 ≠ S0)
                  (t : V) (htA : t ∈ A' i) (z : V) (hzD : z ∈ D' S0) (hzt : z ≠ t),
                  ((∃ w ∈ Cf R0, w ∉ ([t, a', b', c', d', z] : List V)) ∨
                   (s(a', c') ∉ cycleSteps (Cf R0) ∧ s(b', d') ∉ cycleSteps (Cf R0) ∧ s(a', d') ∈ cycleSteps (Cf R0))) →
                  PathCover (bag [a', b', c', d'] [Cf 0, Cf 1, Cf 2, Cf 3]) 5 := by
                intro R0 S0 hjR0 hjS0 hiR0 hiS0 hRS0 t htA z hzD hzt hsafe
                have hperm := p9_perm_four_of_fin4 (C := Cf) hji hjR0 hjS0 hiR0 hiS0 hRS0
                rw [bag_perm hperm]
                refine p9_two_cycle_omission_split (patch_perm hp4 hperm) ((hA'_mem j y).mp hyA).1 hy_noti
                  ((hA'_mem i t).mp htA).1 ((hA'_mem i t).mp htA).2 fun hp5 => ?_
                have hcm2 : (b' ∈ Cf R0 ∧ b' ∈ Cf S0) ∨ (c' ∈ Cf R0 ∧ c' ∈ Cf S0) := by
                  rcases hcm with hb | hc; exact Or.inl ⟨hb R0, hb S0⟩; exact Or.inr ⟨hc R0, hc S0⟩
                have hz_not5 : z ∉ ([t, a', b', c', d'] : List V) := by
                  have h1 := ((hD'_mem S0 z).mp hzD).2; simp [hzt, h1]
                exact p9_tabcd_open_S_finish hp5 hcm2 (ha' R0) (hd' R0) hz_not5 ((hD'_mem S0 z).mp hzD).1 hsafe
              -- Helper: if `(A' R0).card = 2`, or `∃ w ∈ A' R0, w ≠ z`, or `(D' R0).card = 2`, or `∃ w ∈ D' R0, w ≠ t`,
              -- then `Cf R0` has a vertex off `[t, a', b', c', d', z]`!
              have hout_of_AR : ∀ (R0 S0 : Fin 4), i ≠ R0 → R0 ≠ S0 → ∀ (t : V), t ∈ A' i → ∀ (z : V), z ∈ D' S0 →
                  ((∃ w ∈ A' R0, w ≠ z) ∨ (∃ w ∈ D' R0, w ≠ t)) →
                  ∃ w ∈ Cf R0, w ∉ ([t, a', b', c', d', z] : List V) := by
                intro R0 S0 hiR0 hRS0 t htA z hzD hchoice
                rcases hchoice with ⟨w, hwA, hwz⟩ | ⟨w, hwD, hwt⟩
                · have h1 := (hA'_mem R0 w).mp hwA
                  have hwt : w ≠ t := fun h => Finset.disjoint_left.mp (hA'_disj R0 i hiR0.symm) hwA (h ▸ htA)
                  refine ⟨w, (mem_of_mem_cycleSteps h1.1).2, ?_⟩
                  have := h1.2; simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at this ⊢; tauto
                · have h1 := (hD'_mem R0 w).mp hwD
                  have hwz : w ≠ z := fun h => Finset.disjoint_left.mp (hD'_disj R0 S0 hRS0) hwD (h ▸ hzD)
                  refine ⟨w, (mem_of_mem_cycleSteps h1.1).2, ?_⟩
                  have := h1.2; simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at this ⊢; tauto
              -- Helper: classify singleton `(A' k, D' k)` (`|A' k| = 1 ∧ |D' k| = 1`): either `only ad`, or `ac + bd`!
              let isBothSing : Fin 4 → Prop := fun k => (A' k).card = 1 ∧ (D' k).card = 1
              have hsing_class : ∀ k : Fin 4, isBothSing k →
                  (s(a', c') ∉ cycleSteps (Cf k) ∧ s(b', d') ∉ cycleSteps (Cf k) ∧ s(a', d') ∈ cycleSteps (Cf k)) ∨
                  (s(a', c') ∈ cycleSteps (Cf k) ∧ s(b', d') ∈ cycleSteps (Cf k) ∧ s(a', d') ∉ cycleSteps (Cf k)) := by
                intro k ⟨hA1, hD1⟩
                have hA := hA'_card k; have hD := hD'_card k
                rw [hA1] at hA; rw [hD1] at hD
                by_cases had_k : s(a', d') ∈ cycleSteps (Cf k)
                · rw [if_pos had_k] at hA hD
                  have hno_ac : s(a', c') ∉ cycleSteps (Cf k) := by intro h; rw [if_pos h] at hA; omega
                  have hno_bd : s(b', d') ∉ cycleSteps (Cf k) := by intro h; rw [if_pos h] at hD; omega
                  exact Or.inl ⟨hno_ac, hno_bd, had_k⟩
                · rw [if_neg had_k] at hA hD
                  have hac_k : s(a', c') ∈ cycleSteps (Cf k) := by by_contra h; rw [if_neg h] at hA; omega
                  have hbd_k : s(b', d') ∈ cycleSteps (Cf k) := by by_contra h; rw [if_neg h] at hD; omega
                  exact Or.inr ⟨hac_k, hbd_k, had_k⟩
              -- Now dispatch on `isBothSing R_idx` and `isBothSing S_idx`!
              have hnotSing_card2 : ∀ k : Fin 4, ¬ isBothSing k → (A' k).card = 2 ∨ (D' k).card = 2 := by
                intro k hns
                have hA := hA'_card k; have hD := hD'_card k
                have hA1 : 1 ≤ (A' k).card := Finset.card_pos.mpr (hA_ne' k)
                have hD1 : 1 ≤ (D' k).card := Finset.card_pos.mpr (hD_ne' k)
                by_cases hA2 : (A' k).card = 2
                · exact Or.inl hA2
                · by_cases hD2 : (D' k).card = 2
                  · exact Or.inr hD2
                  · exfalso; exact hns ⟨by split_ifs at hA <;> omega, by split_ifs at hD <;> omega⟩
              have hex_z_of_two : ∀ (R0 S0 : Fin 4) (t : V), t ∈ A' i →
                  (¬ isBothSing R0) → (∃ z ∈ D' S0, z ≠ t) →
                  ∃ z ∈ D' S0, z ≠ t ∧ ((∃ w ∈ A' R0, w ≠ z) ∨ (∃ w ∈ D' R0, w ≠ t)) := by
                intro R0 S0 t htA hns ⟨z, hzD, hzt⟩
                refine ⟨z, hzD, hzt, ?_⟩
                rcases hnotSing_card2 R0 hns with hA2 | hD2
                · left
                  obtain ⟨w1, w2, hw12, hEq⟩ := Finset.card_eq_two.mp hA2
                  by_cases h1 : w1 = z
                  · exact ⟨w2, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2), fun h => hw12 (h1.trans h.symm)⟩
                  · exact ⟨w1, hEq ▸ Finset.mem_insert_self w1 {w2}, h1⟩
                · right
                  obtain ⟨w1, w2, hw12, hEq⟩ := Finset.card_eq_two.mp hD2
                  by_cases h1 : w1 = t
                  · exact ⟨w2, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2), fun h => hw12 (h1.trans h.symm)⟩
                  · exact ⟨w1, hEq ▸ Finset.mem_insert_self w1 {w2}, h1⟩
              -- Helper: given `S0` with `isBothSing S0` and `R0` with `¬ isBothSing R0`, handle opening `S0` or `R0`!
              have hhandle_one_sing : ∀ (R0 S0 : Fin 4), j ≠ R0 → j ≠ S0 → i ≠ R0 → i ≠ S0 → R0 ≠ S0 →
                  ¬ isBothSing R0 → isBothSing S0 →
                  PathCover (bag [a', b', c', d'] [Cf 0, Cf 1, Cf 2, Cf 3]) 5 := by
                intro R0 S0 hjR0 hjS0 hiR0 hiS0 hRS0 hnsR hsS
                obtain ⟨t0, ht0A⟩ := hA_ne' i
                by_cases hex_z : ∃ z ∈ D' S0, z ≠ t0
                · obtain ⟨z, hzD, hzt, hw⟩ := hex_z_of_two R0 S0 t0 ht0A hnsR hex_z
                  exact hfinish_RS R0 S0 hjR0 hjS0 hiR0 hiS0 hRS0 t0 ht0A z hzD hzt
                    (Or.inl (hout_of_AR R0 S0 hiR0 hRS0 t0 ht0A z hzD hw))
                · -- `D' S0 = {t0}`!
                  push Not at hex_z
                  have hDS0_eq : D' S0 = {t0} := by
                    obtain ⟨z0, hz0⟩ := hD_ne' S0
                    have hz0t : z0 = t0 := hex_z z0 hz0
                    subst hz0t
                    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hz0, hex_z⟩
                  rcases hsing_class S0 hsS with hS_ad | hS_acbd
                  · -- `S0` is the `ad`-cycle: reserve `S0`, open `R0` at any `z ∈ D' R0` (`z ≠ t0` since `D' R0 ∩ D' S0 = ∅`!)!
                    obtain ⟨z, hzD⟩ := hD_ne' R0
                    have hzt : z ≠ t0 := fun h =>
                      Finset.disjoint_left.mp (hD'_disj R0 S0 hRS0) hzD (h ▸ (hDS0_eq ▸ Finset.mem_singleton_self t0))
                    exact hfinish_RS S0 R0 hjS0 hjR0 hiS0 hiR0 hRS0.symm t0 ht0A z hzD hzt (Or.inr hS_ad)
                  · -- `S0` uses `ac, bd`: if `|A' i| = 2`, choose `t1 ∈ A' i \ {t0}` and open `S0` at `t0 ∈ D' S0`!
                    by_cases hAi2 : (A' i).card = 2
                    · obtain ⟨t1, ht1A, ht10⟩ : ∃ t1 ∈ A' i, t1 ≠ t0 := by
                        obtain ⟨u1, u2, hu12, hEq⟩ := Finset.card_eq_two.mp hAi2
                        by_cases h1 : u1 = t0
                        · exact ⟨u2, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u2), fun h => hu12 (h1.trans h.symm)⟩
                        · exact ⟨u1, hEq ▸ Finset.mem_insert_self u1 {u2}, h1⟩
                      have hz0_in : t0 ∈ D' S0 := hDS0_eq ▸ Finset.mem_singleton_self t0
                      obtain ⟨z, hzD, hzt, hw⟩ := hex_z_of_two R0 S0 t1 ht1A hnsR ⟨t0, hz0_in, ht10.symm⟩
                      exact hfinish_RS R0 S0 hjR0 hjS0 hiR0 hiS0 hRS0 t1 ht1A z hzD hzt
                        (Or.inl (hout_of_AR R0 S0 hiR0 hRS0 t1 ht1A z hzD hw))
                    · -- `|A' i| = 1`, and `S0` uses `ac`, so `Cf i` MUST use `ad`!
                      -- Then `R0` uses neither `ad` (in `i`) nor `bd` (in `S0`), so `|D' R0| = 2`, both `≠ t0` (since `D' S0 = {t0}`!).
                      -- Choose `z ∈ D' R0 \ A' S0` (possible since `|A' S0| = 1`!) and reserve `S0`!
                      have hAi1 : (A' i).card = 1 := by
                        have hA := hA'_card i; have h1 : 0 < (A' i).card := Finset.card_pos.mpr (hA_ne' i)
                        split_ifs at hA <;> omega
                      have hi_ad : s(a', d') ∈ cycleSteps (Cf i) := by
                        have hA := hA'_card i
                        rw [hAi1, if_neg (hCf_disj S0 i hiS0.symm _ hS_acbd.1)] at hA
                        by_contra hno; rw [if_neg hno] at hA; omega
                      have hDR0_2 : (D' R0).card = 2 := by
                        have hD := hD'_card R0
                        rw [if_neg (hCf_disj i R0 hiR0 _ hi_ad), if_neg (hCf_disj S0 R0 hRS0.symm _ hS_acbd.2.1)] at hD
                        omega
                      obtain ⟨w0, hw0A⟩ := hA_ne' S0
                      obtain ⟨z, hzD, hzw0⟩ : ∃ z ∈ D' R0, z ≠ w0 := by
                        obtain ⟨z1, z2, hz12, hEq⟩ := Finset.card_eq_two.mp hDR0_2
                        by_cases h1 : z1 = w0
                        · exact ⟨z2, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z2), fun h => hz12 (h1.trans h.symm)⟩
                        · exact ⟨z1, hEq ▸ Finset.mem_insert_self z1 {z2}, h1⟩
                      have hzt0 : z ≠ t0 := fun h =>
                        Finset.disjoint_left.mp (hD'_disj R0 S0 hRS0) hzD (h ▸ (hDS0_eq ▸ Finset.mem_singleton_self t0))
                      exact hfinish_RS S0 R0 hjS0 hjR0 hiS0 hiR0 hRS0.symm t0 ht0A z hzD hzt0
                        (Or.inl (hout_of_AR S0 R0 hiS0 hRS0.symm t0 ht0A z hzD (Or.inl ⟨w0, hw0A, hzw0.symm⟩)))
              by_cases hsR : isBothSing R_idx
              · by_cases hsS : isBothSing S_idx
                · -- Both `R_idx` and `S_idx` are both-singletons: one is `ad`, the other is `ac + bd`, so `|A' i| = 2`!
                  have hAi2 : (A' i).card = 2 := by
                    rcases hsing_class R_idx hsR with hRad | hRac <;> rcases hsing_class S_idx hsS with hSad | hSac
                    · exact (hCf_disj R_idx S_idx hRS _ hRad.2.2 hSad.2.2).elim
                    · have hA := hA'_card i
                      rw [if_neg (hCf_disj S_idx i hiS.symm _ hSac.1), if_neg (hCf_disj R_idx i hiR.symm _ hRad.2.2)] at hA; omega
                    · have hA := hA'_card i
                      rw [if_neg (hCf_disj R_idx i hiR.symm _ hRac.1), if_neg (hCf_disj S_idx i hiS.symm _ hSad.2.2)] at hA; omega
                    · exact (hCf_disj R_idx S_idx hRS _ hRac.1 hSac.1).elim
                  rcases hsing_class R_idx hsR with hRad | hRac
                  · -- Reserve `R_idx` (`ad`-cycle), pick `z ∈ D' S_idx`, pick `t ∈ A' i \ {z}`!
                    obtain ⟨z, hzD⟩ := hD_ne' S_idx
                    obtain ⟨t, htA, htz⟩ : ∃ t ∈ A' i, t ≠ z := by
                      obtain ⟨u1, u2, hu12, hEq⟩ := Finset.card_eq_two.mp hAi2
                      by_cases h1 : u1 = z
                      · exact ⟨u2, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u2), fun h => hu12 (h1.trans h.symm)⟩
                      · exact ⟨u1, hEq ▸ Finset.mem_insert_self u1 {u2}, h1⟩
                    exact hfinish_RS R_idx S_idx hjR hjS hiR hiS hRS t htA z hzD htz.symm (Or.inr hRad)
                  · -- `S_idx` must be the `ad`-cycle!
                    have hSad : s(a', c') ∉ cycleSteps (Cf S_idx) ∧ s(b', d') ∉ cycleSteps (Cf S_idx) ∧
                        s(a', d') ∈ cycleSteps (Cf S_idx) := by
                      rcases hsing_class S_idx hsS with h | h
                      · exact h
                      · exact (hCf_disj R_idx S_idx hRS _ hRac.1 h.1).elim
                    obtain ⟨z, hzD⟩ := hD_ne' R_idx
                    obtain ⟨t, htA, htz⟩ : ∃ t ∈ A' i, t ≠ z := by
                      obtain ⟨u1, u2, hu12, hEq⟩ := Finset.card_eq_two.mp hAi2
                      by_cases h1 : u1 = z
                      · exact ⟨u2, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u2), fun h => hu12 (h1.trans h.symm)⟩
                      · exact ⟨u1, hEq ▸ Finset.mem_insert_self u1 {u2}, h1⟩
                    exact hfinish_RS S_idx R_idx hjS hjR hiS hiR hRS.symm t htA z hzD htz.symm (Or.inr hSad)
                · exact hhandle_one_sing S_idx R_idx hjS hjR hiS hiR hRS.symm hsS hsR
              · by_cases hsS : isBothSing S_idx
                · exact hhandle_one_sing R_idx S_idx hjR hjS hiR hiS hRS hsR hsS
                · -- Neither `R_idx` nor `S_idx` is a both-singleton: pick `t ∈ A' i`, pick `z ≠ t` from `D' R_idx ∪ D' S_idx`!
                  obtain ⟨t, htA⟩ := hA_ne' i
                  obtain ⟨zR, hzR⟩ := hD_ne' R_idx
                  obtain ⟨zS, hzS⟩ := hD_ne' S_idx
                  by_cases h1 : zS = t
                  · have hzRt : zR ≠ t := fun h =>
                      Finset.disjoint_left.mp (hD'_disj R_idx S_idx hRS) hzR (h ▸ (h1 ▸ hzS))
                    obtain ⟨z, hzD, hzt, hw⟩ := hex_z_of_two S_idx R_idx t htA hsS ⟨zR, hzR, hzRt⟩
                    exact hfinish_RS S_idx R_idx hjS hjR hiS hiR hRS.symm t htA z hzD hzt
                      (Or.inl (hout_of_AR S_idx R_idx hiS hRS.symm t htA z hzD hw))
                  · obtain ⟨z, hzD, hzt, hw⟩ := hex_z_of_two R_idx S_idx t htA hsR ⟨zS, hzS, h1⟩
                    exact hfinish_RS R_idx S_idx hjR hjS hiR hiS hRS t htA z hzD hzt
                      (Or.inl (hout_of_AR R_idx S_idx hiR hRS t htA z hzD hw))
          · -- NO absence: every `A'`-vertex lies on every cycle -> every cycle has length `>= 8`!
            push Not at habs
            -- Choose `i0` using a chord at `d'` if one exists (else `0`)!
            obtain ⟨i0, hi0_spec⟩ : ∃ i0 : Fin 4,
                (s(a', d') ∈ cycleSteps (Cf i0) ∨ s(b', d') ∈ cycleSteps (Cf i0)) ∨
                (∀ k : Fin 4, s(a', d') ∉ cycleSteps (Cf k) ∧ s(b', d') ∉ cycleSteps (Cf k)) := by
              by_cases hex : ∃ k : Fin 4, s(a', d') ∈ cycleSteps (Cf k) ∨ s(b', d') ∈ cycleSteps (Cf k)
              · obtain ⟨k, hk⟩ := hex; exact ⟨k, Or.inl hk⟩
              · push Not at hex; exact ⟨0, Or.inr hex⟩
            obtain ⟨y, hyA⟩ := hA_ne' i0
            obtain ⟨i1, i2, i3, h01, h02, h03, h12, h13, h23⟩ := p9_fin4_others i0
            -- `y` lies on `Cf i1, Cf i2, Cf i3` with 6 distinct neighbours (none is `a'`), so `∃ s ∉ W` on one of them!
            have hdisj_12 : Disjoint (cycleNbrs (Cf i1) y) (cycleNbrs (Cf i2) y) :=
              Finset.disjoint_left.mpr fun w h1 h2 => hCf_disj i1 i2 h12 s(y, w) (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2)
            have hdisj_13 : Disjoint (cycleNbrs (Cf i1) y) (cycleNbrs (Cf i3) y) :=
              Finset.disjoint_left.mpr fun w h1 h2 => hCf_disj i1 i3 h13 s(y, w) (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2)
            have hdisj_23 : Disjoint (cycleNbrs (Cf i2) y) (cycleNbrs (Cf i3) y) :=
              Finset.disjoint_left.mpr fun w h1 h2 => hCf_disj i2 i3 h23 s(y, w) (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2)
            let NY : Finset V := cycleNbrs (Cf i1) y ∪ cycleNbrs (Cf i2) y ∪ cycleNbrs (Cf i3) y
            have hNY_card : NY.card = 6 := by
              rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_13, hdisj_23⟩),
                Finset.card_union_of_disjoint hdisj_12,
                card_cycleNbrs (hCf_val i1).1 (hCf_val i1).2 (habs i0 i1 y hyA),
                card_cycleNbrs (hCf_val i2).1 (hCf_val i2).2 (habs i0 i2 y hyA),
                card_cycleNbrs (hCf_val i3).1 (hCf_val i3).2 (habs i0 i3 y hyA)]
            have hex_s : ∃ k ∈ ({i1, i2, i3} : Finset (Fin 4)), ∃ s, s ∉ ([a', b', c', d'] : List V) ∧ s ≠ y ∧ s(y, s) ∈ cycleSteps (Cf k) := by
              have hnot_sub : ∃ s ∈ NY, s ∉ ([a', b', c', d'] : List V) := by
                by_contra hsub; push Not at hsub
                have hc := Finset.card_le_card (fun w hw => List.mem_toFinset.mpr (hsub w hw))
                have hle := List.toFinset_card_le [a', b', c', d']; simp only [List.length_cons, List.length_nil] at hle; omega
              obtain ⟨s, hsNY, hsW⟩ := hnot_sub
              rcases Finset.mem_union.mp hsNY with hs12 | hs3
              · rcases Finset.mem_union.mp hs12 with hs1 | hs2
                · exact ⟨i1, by simp, s, hsW, fun h => not_mem_cycleNbrs_self_of_cycle (hCf_val i1).1 (hCf_val i1).2 (habs i0 i1 y hyA) (h ▸ hs1), mem_cycleNbrs_iff.mp hs1⟩
                · exact ⟨i2, by simp, s, hsW, fun h => not_mem_cycleNbrs_self_of_cycle (hCf_val i2).1 (hCf_val i2).2 (habs i0 i2 y hyA) (h ▸ hs2), mem_cycleNbrs_iff.mp hs2⟩
              · exact ⟨i3, by simp, s, hsW, fun h => not_mem_cycleNbrs_self_of_cycle (hCf_val i3).1 (hCf_val i3).2 (habs i0 i3 y hyA) (h ▸ hs3), mem_cycleNbrs_iff.mp hs3⟩
            obtain ⟨k, hk_in, s, hsW, hsy, hys⟩ := hex_s
            have hk0 : k ≠ i0 := by simp at hk_in; rcases hk_in with rfl | rfl | rfl <;> exact Ne.symm (by assumption)
            obtain ⟨r1, r2, h0r1, h0r2, hkr1, hkr2, hr12⟩ := p9_fin4_other_two hk0.symm
            -- Together `D' r1 ∪ D' r2` has cardinality `>= 3` (since at most one chord at `d'` lies in `{r1, r2}`!)
            have hD_r12_ge3 : 3 ≤ (D' r1 ∪ D' r2).card := by
              rw [Finset.card_union_of_disjoint (hD'_disj r1 r2 hr12)]
              have h1 := hD'_card r1; have h2 := hD'_card r2
              rcases hi0_spec with (hi0_ad | hi0_bd) | hnone
              · rw [if_neg (hCf_disj i0 r1 h0r1 _ hi0_ad)] at h1
                rw [if_neg (hCf_disj i0 r2 h0r2 _ hi0_ad)] at h2
                by_cases hbd1 : s(b', d') ∈ cycleSteps (Cf r1)
                · rw [if_pos hbd1] at h1; rw [if_neg (hCf_disj r1 r2 hr12 _ hbd1)] at h2; omega
                · rw [if_neg hbd1] at h1; split_ifs at h2 <;> omega
              · rw [if_neg (hCf_disj i0 r1 h0r1 _ hi0_bd)] at h1
                rw [if_neg (hCf_disj i0 r2 h0r2 _ hi0_bd)] at h2
                by_cases had1 : s(a', d') ∈ cycleSteps (Cf r1)
                · rw [if_pos had1] at h1; rw [if_neg (hCf_disj r1 r2 hr12 _ had1)] at h2; omega
                · rw [if_neg had1] at h1; split_ifs at h2 <;> omega
              · rw [if_neg (hnone r1).1, if_neg (hnone r1).2] at h1
                rw [if_neg (hnone r2).1, if_neg (hnone r2).2] at h2; omega
            have hex_z : ∃ z ∈ D' r1 ∪ D' r2, z ≠ y ∧ z ≠ s := by
              by_contra hsub2; push Not at hsub2
              have hsub : D' r1 ∪ D' r2 ⊆ {y, s} := fun z hz => by
                by_cases hzy : z = y
                · simp [hzy]
                · simp [hsub2 z hz hzy]
              have hc := Finset.card_le_card hsub
              have h2c : ({y, s} : Finset V).card ≤ 2 := Finset.card_le_two
              omega
            obtain ⟨z, hz_u, hzy, hzs⟩ := hex_z
            -- Open `Cf i0` at `s(a', y)`, `Cf k` at `s(y, s)`, and whichever of `Cf r1, Cf r2` owns `z` at `s(d', z)`!
            have hfinish7 : ∀ (jD jL : Fin 4), i0 ≠ jD → i0 ≠ jL → k ≠ jD → k ≠ jL → jD ≠ jL → z ∈ D' jD →
                PathCover (bag [a', b', c', d'] [Cf 0, Cf 1, Cf 2, Cf 3]) 5 := by
              intro jD jL h0D h0L hkD hkL hDL hzD
              have hperm := p9_perm_four_of_fin4 (C := Cf) hk0.symm h0D h0L hkD hkL hDL
              rw [bag_perm hperm]
              refine p9_two_step_peel_head (patch_perm hp4 hperm) ((hA'_mem i0 y).mp hyA).2 hsW hsy
                ((hA'_mem i0 y).mp hyA).1 hys fun hp6 => ?_
              have hp6_rev : Patch [d', c', b', a', y, s] [Cf jD, Cf jL] := patch_reverse hp6
              have hz_not6 : z ∉ ([d', c', b', a', y, s] : List V) := fun h => by
                have hzo := ((hD'_mem jD z).mp hzD).2
                simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h hzo
                rcases h with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hzo.2.2.2 rfl
                · exact hzo.2.2.1 rfl
                · exact hzo.2.1 rfl
                · exact hzo.1 rfl
                · exact hzy rfl
                · exact hzs rfl
              rw [← bag_reverse]
              refine p9_peel_from_head hp6_rev hz_not6 ((hD'_mem jD z).mp hzD).1 fun hp7 => ?_
              have hlen_L : 8 ≤ (Cf jL).length := hlen8_of_allA jL (fun p y hy => habs p jL y hy)
              have hout_L : ∃ w ∈ Cf jL, w ∉ ([z, d', c', b', a', y, s] : List V) := by
                by_contra hall; push Not at hall
                have hc := Finset.card_le_card (fun w hw => List.mem_toFinset.mpr (hall w (List.mem_toFinset.mp hw)))
                rw [List.toFinset_card_of_nodup (hCf_val jL).2] at hc
                have hle := List.toFinset_card_le [z, d', c', b', a', y, s]; simp only [List.length_cons, List.length_nil] at hle; omega
              exact long_cycle_path_le7 hp7 ⟨a', by simp, ha' jL⟩ (by simp) hout_L
            rcases Finset.mem_union.mp hz_u with hz1 | hz2
            · exact hfinish7 r1 r2 h0r1 h0r2 hkr1 hkr2 hr12 hz1
            · exact hfinish7 r2 r1 h0r2 h0r1 hkr2 hkr1 hr12.symm hz2
        -- Now check if every `A i` is nonempty; if some `A i0 = ∅`, reverse `W` so every `D i` is nonempty!
        by_cases hA_all : ∀ i : Fin 4, (A i).Nonempty
        · exact hno3_of_allA_nonempty hpatch hcomm ha_all hd_all (fun i ⟨h1, h2, h3⟩ => h3ch i h1 h2 h3) hA_all
        · -- Some `A i0 = ∅`, so `C i0` uses BOTH `s(a, c)` and `s(a, d)`, hence NOT `s(b, d)`.
          -- Thus NO cycle uses both `s(a, d)` and `s(b, d)`, so EVERY `D i` is nonempty!
          push Not at hA_all
          obtain ⟨i0, hi0_emp⟩ := hA_all
          have hi0_acad : s(a, c) ∈ cycleSteps (C i0) ∧ s(a, d) ∈ cycleSteps (C i0) := by
            have h := hA_card i0; rw [hi0_emp, Finset.card_empty] at h
            split_ifs at h with h1 h2 <;> [exact ⟨h1, h2⟩; omega; omega; omega]
          have hD_all : ∀ i : Fin 4, ((cycleNbrs (C i) d).filter fun x => x ∉ ([d, c, b, a] : List V)).Nonempty := by
            intro i
            have hfilt_eq : (cycleNbrs (C i) d).filter (fun x => x ∉ ([d, c, b, a] : List V)) = D i := by
              ext x; simp only [D, Finset.mem_filter, List.mem_cons, List.mem_nil_iff, or_false]; tauto
            rw [hfilt_eq]
            apply Finset.card_pos.mp
            have hD := hD_card i
            by_cases hi : i = i0
            · subst hi
              have hno_bd : s(b, d) ∉ cycleSteps (C i) := fun h => h3ch i hi0_acad.1 hi0_acad.2 h
              rw [if_pos hi0_acad.2, if_neg hno_bd] at hD; omega
            · rw [if_neg (hC_disj i0 i (Ne.symm hi) _ hi0_acad.2)] at hD
              split_ifs at hD <;> omega
          rw [← bag_reverse]
          exact hno3_of_allA_nonempty (patch_reverse hpatch) hcomm.symm hd_all ha_all
            (fun i ⟨hdb, hda, hca⟩ => h3ch i (by rwa [Sym2.eq_swap] at hca) (by rwa [Sym2.eq_swap] at hda) (by rwa [Sym2.eq_swap] at hdb))
            hD_all
    · push Not at hd_all
      rw [← bag_reverse]
      exact hmiss_a (patch_reverse hpatch) hcomm.symm hd_all
  · push Not at ha_all
    exact hmiss_a hpatch hcomm ha_all

set_option maxHeartbeats 800000 in
/-- **Three Vertices and Five Cycles (`MANUSCRIPT.md` Part III):**
    A 3-vertex path `[u, v, x]` and 5 edge-disjoint cycles through `x` decompose into at most `6` paths. -/
theorem path3_five_cycles [Fintype V] {u v x : V} {C : List (List V)}
    (hpatch : Patch [u, v, x] C) (hcom : Common x C) (hlen : C.length = 5) :
    PathCover (bag [u, v, x] C) 6 := by
  have hW_nd := hpatch.2.1
  have huv : u ≠ v := by intro h; rw [h] at hW_nd; simp at hW_nd
  have hux : u ≠ x := by intro h; rw [h] at hW_nd; simp at hW_nd
  have hvx : v ≠ x := by intro h; rw [h] at hW_nd; simp at hW_nd
  -- Step 1: If some cycle `S ∈ C` misses `u`, first-contact cut from `u` reduces to `path3_four_cycles` or `short`!
  by_cases hu_all : ∀ S ∈ C, u ∈ S
  · -- Step 2: Check if any outside neighbour of `u` (or `x`) on `S ∈ C` misses another `T ∈ C`!
    by_cases habs_u : ∃ S ∈ C, ∃ T ∈ C, ∃ z, s(u, z) ∈ cycleSteps S ∧ z ∉ ([u, v, x] : List V) ∧ z ∉ T
    · obtain ⟨S, hS, T, hT, z, hSuz, hzW, hz_notT⟩ := habs_u
      have hST : S ≠ T := fun h => hz_notT (h ▸ (mem_of_mem_cycleSteps hSuz).2)
      obtain ⟨C', hperm, hC'len⟩ := p9_extract_two hS hT hST
      have hTval := hpatch.2.2.1.1 T hT
      have hno_uvT : s(u, v) ∉ cycleSteps T := p9_patch_no_path_edge_in_mem hpatch hT (by simp [steps])
      obtain ⟨y1, y2, _, _, hy12, hy1u, hy2u, hynbr⟩ := cycle_two_nbrs hTval.1 hTval.2 (hu_all T hT)
      have hex_y : ∃ y, y ∉ ([u, v, x] : List V) ∧ s(u, y) ∈ cycleSteps T := by
        by_cases h1 : y1 = x
        · refine ⟨y2, ?_, (hynbr y2).mpr (Or.inr rfl)⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
          exact ⟨hy2u, fun h => hno_uvT (h ▸ (hynbr y2).mpr (Or.inr rfl)), fun h => hy12 (h1.trans h.symm)⟩
        · refine ⟨y1, ?_, (hynbr y1).mpr (Or.inl rfl)⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
          exact ⟨hy1u, fun h => hno_uvT (h ▸ (hynbr y1).mpr (Or.inl rfl)), h1⟩
      obtain ⟨y, hyW, hTuy⟩ := hex_y
      rw [bag_perm hperm]
      refine p9_two_cycle_omission_split (patch_perm hpatch hperm) hSuz hz_notT hTuy hyW fun hp4 => ?_
      match C' with
      | [C0, C1, C2] =>
        let Cf : Fin 3 → List V := fun k => match k with | ⟨0, _⟩ => C0 | ⟨1, _⟩ => C1 | ⟨2, _⟩ => C2
        have hCfeq : [Cf 0, Cf 1, Cf 2] = [C0, C1, C2] := rfl
        have hcom_u : ∀ k : Fin 3, u ∈ Cf k := fun k =>
          hu_all (Cf k) (hperm.mem_iff.mpr (List.mem_cons_of_mem S (List.mem_cons_of_mem T (by rw [← hCfeq]; fin_cases k <;> simp))))
        have hp4_rev : Patch [x, v, u, y] [Cf 0, Cf 1, Cf 2] := by simpa [hCfeq] using patch_reverse hp4
        rw [← bag_reverse, ← hCfeq]
        exact path4_three_cycles hp4_rev hcom_u
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hC'len; omega
    · by_cases habs_x : ∃ S ∈ C, ∃ T ∈ C, ∃ z, s(x, z) ∈ cycleSteps S ∧ z ∉ ([u, v, x] : List V) ∧ z ∉ T
      · obtain ⟨S, hS, T, hT, z, hSxz, hzW, hz_notT⟩ := habs_x
        have hST : S ≠ T := fun h => hz_notT (h ▸ (mem_of_mem_cycleSteps hSxz).2)
        obtain ⟨C', hperm, hC'len⟩ := p9_extract_two hS hT hST
        have hTval := hpatch.2.2.1.1 T hT
        have hno_vxT : s(v, x) ∉ cycleSteps T := p9_patch_no_path_edge_in_mem hpatch hT (by simp [steps])
        obtain ⟨y1, y2, _, _, hy12, hy1x, hy2x, hynbr⟩ := cycle_two_nbrs hTval.1 hTval.2 (hcom T hT)
        have hex_y : ∃ y, y ∉ ([x, v, u] : List V) ∧ s(x, y) ∈ cycleSteps T := by
          by_cases h1 : y1 = u
          · refine ⟨y2, ?_, (hynbr y2).mpr (Or.inr rfl)⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
            exact ⟨hy2x, fun h => hno_vxT (by rw [Sym2.eq_swap]; exact h ▸ (hynbr y2).mpr (Or.inr rfl)), fun h => hy12 (h1.trans h.symm)⟩
          · refine ⟨y1, ?_, (hynbr y1).mpr (Or.inl rfl)⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
            exact ⟨hy1x, fun h => hno_vxT (by rw [Sym2.eq_swap]; exact h ▸ (hynbr y1).mpr (Or.inl rfl)), h1⟩
        obtain ⟨y, hyW, hTxy⟩ := hex_y
        rw [← bag_reverse, bag_perm hperm]
        refine p9_two_cycle_omission_split (patch_perm (patch_reverse hpatch) hperm) hSxz hz_notT hTxy hyW fun hp4 => ?_
        match C' with
        | [C0, C1, C2] =>
          let Cf : Fin 3 → List V := fun k => match k with | ⟨0, _⟩ => C0 | ⟨1, _⟩ => C1 | ⟨2, _⟩ => C2
          have hCfeq : [Cf 0, Cf 1, Cf 2] = [C0, C1, C2] := rfl
          have hcom_x : ∀ k : Fin 3, x ∈ Cf k := fun k =>
            hcom (Cf k) (hperm.mem_iff.mpr (List.mem_cons_of_mem S (List.mem_cons_of_mem T (by rw [← hCfeq]; fin_cases k <;> simp))))
          have hp4_fwd : Patch [u, v, x, y] [Cf 0, Cf 1, Cf 2] := by simpa [hCfeq] using patch_reverse hp4
          rw [← bag_reverse, ← hCfeq]
          exact path4_three_cycles hp4_fwd hcom_x
        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hC'len; omega
      · -- Step 3: Every outside neighbour of `u` or `x` on any of the 5 cycles lies on ALL 5 cycles!
        -- So every cycle has `>= 11` vertices (counting `u, x` + `>= 9` outside neighbours of `u`)!
        push Not at habs_u habs_x
        match hCeq : C with
        | [C0, C1, C2, C3, C4] =>
          let Cf : Fin 5 → List V := fun k =>
            match k with | ⟨0, _⟩ => C0 | ⟨1, _⟩ => C1 | ⟨2, _⟩ => C2 | ⟨3, _⟩ => C3 | ⟨4, _⟩ => C4
          have hCfeq : [Cf 0, Cf 1, Cf 2, Cf 3, Cf 4] = [C0, C1, C2, C3, C4] := rfl
          have hCf_val : ∀ k : Fin 5, 3 ≤ (Cf k).length ∧ (Cf k).Nodup := fun k =>
            hpatch.2.2.1.1 (Cf k) (by rw [← hCfeq]; fin_cases k <;> simp)
          have hCf_disj : ∀ k1 k2 : Fin 5, k1 ≠ k2 → ∀ e, e ∈ cycleSteps (Cf k1) → e ∉ cycleSteps (Cf k2) := by
            intro k1 k2 hk e he1 he2
            have h1 : e ∈ cycleSteps ([C0, C1, C2, C3, C4][k1.1]'(by simp)) := by fin_cases k1 <;> exact he1
            have h2 : e ∈ cycleSteps ([C0, C1, C2, C3, C4][k2.1]'(by simp)) := by fin_cases k2 <;> exact he2
            exact p9_cycles_edge_disjoint hpatch.2.2.1 (i := k1.1) (j := k2.1) (by simp) (by simp)
              (fun h => hk (Fin.ext h)) h1 h2
          have hu_Cf : ∀ k : Fin 5, u ∈ Cf k := fun k => hu_all (Cf k) (by rw [← hCfeq]; fin_cases k <;> simp)
          have hx_Cf : ∀ k : Fin 5, x ∈ Cf k := fun k => hcom (Cf k) (by rw [← hCfeq]; fin_cases k <;> simp)
          let Uout : Fin 5 → Finset V := fun k => (cycleNbrs (Cf k) u).filter fun w => w ∉ ([u, v, x] : List V)
          let Xout : Fin 5 → Finset V := fun k => (cycleNbrs (Cf k) x).filter fun w => w ∉ ([u, v, x] : List V)
          have hUout_disj : ∀ k1 k2 : Fin 5, k1 ≠ k2 → Disjoint (Uout k1) (Uout k2) := fun k1 k2 hk =>
            Finset.disjoint_left.mpr fun w h1 h2 =>
              hCf_disj k1 k2 hk s(u, w) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h1).1) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h2).1)
          have hXout_disj : ∀ k1 k2 : Fin 5, k1 ≠ k2 → Disjoint (Xout k1) (Xout k2) := fun k1 k2 hk =>
            Finset.disjoint_left.mpr fun w h1 h2 =>
              hCf_disj k1 k2 hk s(x, w) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h1).1) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h2).1)
          have hUout_card : ∀ k : Fin 5, (Uout k).card + (if s(u, x) ∈ cycleSteps (Cf k) then 1 else 0) = 2 := by
            intro k
            have h2 := card_cycleNbrs (hCf_val k).1 (hCf_val k).2 (hu_Cf k)
            have hno_u := not_mem_cycleNbrs_self_of_cycle (hCf_val k).1 (hCf_val k).2 (hu_Cf k)
            have hno_v : v ∉ cycleNbrs (Cf k) u := fun h =>
              p9_patch_no_path_edge_in_mem hpatch (by rw [← hCfeq]; fin_cases k <;> simp) (by simp [steps]) (mem_cycleNbrs_iff.mp h)
            have hcomp : (cycleNbrs (Cf k) u).filter (fun w => w ∈ ([u, v, x] : List V)) =
                if s(u, x) ∈ cycleSteps (Cf k) then {x} else ∅ := by
              ext w; simp only [Finset.mem_filter, List.mem_cons, List.mem_nil_iff, or_false]
              constructor
              · rintro ⟨hw, rfl | rfl | rfl⟩
                · exact (hno_u hw).elim
                · exact (hno_v hw).elim
                · rw [if_pos (mem_cycleNbrs_iff.mp hw)]; simp
              · intro h; split_ifs at h with hux_c
                · rw [Finset.mem_singleton.mp h]; exact ⟨mem_cycleNbrs_iff.mpr hux_c, Or.inr (Or.inr rfl)⟩
                · cases h
            have hsp := p9_card_filter_add_not (cycleNbrs (Cf k) u)
              (fun w => w ∈ ([u, v, x] : List V))
            rw [h2, hcomp] at hsp
            change (if s(u, x) ∈ cycleSteps (Cf k) then ({x} : Finset V) else ∅).card + (Uout k).card = 2 at hsp
            by_cases hux_c : s(u, x) ∈ cycleSteps (Cf k) <;> simp [hux_c] at hsp ⊢ <;> omega
          have hXout_card : ∀ k : Fin 5, (Xout k).card + (if s(u, x) ∈ cycleSteps (Cf k) then 1 else 0) = 2 := by
            intro k
            have h2 := card_cycleNbrs (hCf_val k).1 (hCf_val k).2 (hx_Cf k)
            have hno_x := not_mem_cycleNbrs_self_of_cycle (hCf_val k).1 (hCf_val k).2 (hx_Cf k)
            have hno_v : v ∉ cycleNbrs (Cf k) x := fun h =>
              p9_patch_no_path_edge_in_mem hpatch (S := Cf k) (by rw [← hCfeq]; fin_cases k <;> simp) (e := s(v, x)) (by simp [steps]) (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp h)
            have hcomp : (cycleNbrs (Cf k) x).filter (fun w => w ∈ ([u, v, x] : List V)) =
                if s(u, x) ∈ cycleSteps (Cf k) then {u} else ∅ := by
              ext w; simp only [Finset.mem_filter, List.mem_cons, List.mem_nil_iff, or_false]
              constructor
              · rintro ⟨hw, rfl | rfl | rfl⟩
                · rw [if_pos (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp hw)]; simp
                · exact (hno_v hw).elim
                · exact (hno_x hw).elim
              · intro h; split_ifs at h with hux_c
                · rw [Finset.mem_singleton.mp h]; exact ⟨mem_cycleNbrs_iff.mpr (by rwa [Sym2.eq_swap]), Or.inl rfl⟩
                · cases h
            have hsp := p9_card_filter_add_not (cycleNbrs (Cf k) x)
              (fun w => w ∈ ([u, v, x] : List V))
            rw [h2, hcomp] at hsp
            change (if s(u, x) ∈ cycleSteps (Cf k) then ({u} : Finset V) else ∅).card + (Xout k).card = 2 at hsp
            by_cases hux_c : s(u, x) ∈ cycleSteps (Cf k) <;> simp [hux_c] at hsp ⊢ <;> omega
          have hlen11 : ∀ k : Fin 5, 11 ≤ (Cf k).length := by
            intro k
            have hsum_U : 9 ≤ (Finset.univ.biUnion Uout).card := by
              rw [Finset.card_biUnion (fun a _ b _ hab => hUout_disj a b hab)]
              have hsum_ux : ∑ i : Fin 5, (if s(u, x) ∈ cycleSteps (Cf i) then 1 else 0) ≤ 1 := by
                by_cases hex : ∃ i : Fin 5, s(u, x) ∈ cycleSteps (Cf i)
                · obtain ⟨i, hi⟩ := hex
                  rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg (hCf_disj i j hji.symm _ hi)])
                    (fun h => (h (Finset.mem_univ i)).elim), if_pos hi]
                · push Not at hex; simp [hex]
              have htot : ∑ i : Fin 5, ((Uout i).card + (if s(u, x) ∈ cycleSteps (Cf i) then 1 else 0)) = 10 := by
                trans ∑ _i : Fin 5, (2 : ℕ)
                · exact Finset.sum_congr rfl fun i _ => hUout_card i
                · simp
              rw [Finset.sum_add_distrib] at htot; omega
            have hsub : insert u (insert x (Finset.univ.biUnion Uout)) ⊆ (Cf k).toFinset := fun w hw => by
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact List.mem_toFinset.mpr (hu_Cf k)
              · rcases Finset.mem_insert.mp hw' with rfl | hw''
                · exact List.mem_toFinset.mpr (hx_Cf k)
                · rcases Finset.mem_biUnion.mp hw'' with ⟨i, _, hwi⟩
                  have h1 := Finset.mem_filter.mp hwi
                  exact List.mem_toFinset.mpr (habs_u (Cf i) (by rw [← hCfeq]; fin_cases i <;> simp)
                    (Cf k) (by rw [← hCfeq]; fin_cases k <;> simp) w (mem_cycleNbrs_iff.mp h1.1) h1.2)
            have hu_not : u ∉ Finset.univ.biUnion Uout := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact (Finset.mem_filter.mp hi).2 (by simp)
            have hx_not : x ∉ Finset.univ.biUnion Uout := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact (Finset.mem_filter.mp hi).2 (by simp)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hux, hu_not]), Finset.card_insert_of_notMem hx_not,
              List.toFinset_card_of_nodup (hCf_val k).2] at hc
            omega
          -- Pick `z ∈ Uout 0`, then `d ∈ Xout 1 \ {z}` (since `|Xout 1| + |Xout 2| >= 3` -> pick `kX ∈ {1, 2}` and `d ∈ Xout kX \ {z}`)!
          obtain ⟨z, hz0⟩ := Finset.card_pos.mp (by have := hUout_card 0; split_ifs at this <;> omega : 0 < (Uout 0).card)
          have hz_notW : z ∉ ([u, v, x] : List V) := (Finset.mem_filter.mp hz0).2
          have hzu_e : s(u, z) ∈ cycleSteps (Cf 0) := mem_cycleNbrs_iff.mp (Finset.mem_filter.mp hz0).1
          obtain ⟨d1, hd1_in⟩ := Finset.card_pos.mp (by have := hXout_card 1; split_ifs at this <;> omega : 0 < (Xout 1).card)
          obtain ⟨d2, hd2_in⟩ := Finset.card_pos.mp (by have := hXout_card 2; split_ifs at this <;> omega : 0 < (Xout 2).card)
          obtain ⟨kX, hkX_ne0, d, hd_in, hdz⟩ : ∃ kX : Fin 5, kX ≠ 0 ∧ ∃ d ∈ Xout kX, d ≠ z := by
            by_cases h1 : d1 = z
            · have h2 : d2 ≠ z := fun h =>
                Finset.disjoint_left.mp (hXout_disj 1 2 (by decide)) hd1_in (h1 ▸ h ▸ hd2_in)
              exact ⟨2, by decide, d2, hd2_in, h2⟩
            · exact ⟨1, by decide, d1, hd1_in, h1⟩
          -- Peel `Cf 0` at `u` (using `z`) and `Cf kX` at `x` (using `d`) -> `W5 = [z, u, v, x, d]` + 3 remaining cycles `r1, r2, r3`!
          have hex3 : ∃ r1 r2 r3 : Fin 5,
              ([Cf 0, Cf 1, Cf 2, Cf 3, Cf 4] : List (List V)).Perm [Cf 0, Cf kX, Cf r1, Cf r2, Cf r3] ∧
              r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ r1 ≠ 0 ∧ r2 ≠ 0 ∧ r3 ≠ 0 ∧ r1 ≠ kX ∧ r2 ≠ kX ∧ r3 ≠ kX := by
            fin_cases kX
            · exact (hkX_ne0 rfl).elim
            · exact ⟨2, 3, 4, List.Perm.refl _, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · exact ⟨1, 3, 4, List.Perm.cons _ (List.Perm.swap _ _ _), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · exact ⟨1, 2, 4, (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans (List.Perm.cons _ (List.Perm.swap _ _ _)), by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            · exact ⟨1, 2, 3, (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))).trans
                ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans (List.Perm.cons _ (List.Perm.swap _ _ _))),
                by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
          obtain ⟨r1, r2, r3, hperm5, hr12, hr13, hr23, hr10, hr20, hr30, hr1X, hr2X, hr3X⟩ := hex3
          rw [← hCfeq, bag_perm hperm5]
          refine p9_peel_from_head (patch_perm (hCfeq.symm ▸ hpatch) hperm5) hz_notW hzu_e fun hp4 => ?_
          have hp4_rev : Patch [x, v, u, z] [Cf kX, Cf r1, Cf r2, Cf r3] := patch_reverse hp4
          have hd_not4 : d ∉ ([x, v, u, z] : List V) := fun h => by
            have hdo := (Finset.mem_filter.mp hd_in).2
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at h hdo; tauto
          rw [← bag_reverse]
          refine p9_peel_from_head hp4_rev hd_not4 (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp hd_in).1) fun hp5 => ?_
          -- Now `W5 = [d, x, v, u, z]` and 3 cycles `[Cf r1, Cf r2, Cf r3]`, ALL containing `d` and `z`!
          have hz_in_r : ∀ r ∈ ({r1, r2, r3} : Finset (Fin 5)), z ∈ Cf r := fun r _ =>
            habs_u (Cf 0) (by rw [← hCfeq]; simp) (Cf r) (by rw [← hCfeq]; fin_cases r <;> simp) z hzu_e hz_notW
          have hd_in_r : ∀ r ∈ ({r1, r2, r3} : Finset (Fin 5)), d ∈ Cf r := fun r _ =>
            habs_x (Cf kX) (by rw [← hCfeq]; fin_cases kX <;> simp) (Cf r) (by rw [← hCfeq]; fin_cases r <;> simp)
              d (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp hd_in).1) (Finset.mem_filter.mp hd_in).2
          -- Outside neighbours of `d` and `z` on `[Cf r1, Cf r2, Cf r3]` off `W5`:
          let D5 : Fin 3 → Finset V := fun i =>
            let r := match i with | ⟨0, _⟩ => r1 | ⟨1, _⟩ => r2 | ⟨2, _⟩ => r3
            (cycleNbrs (Cf r) d).filter fun w => w ∉ ([d, x, v, u, z] : List V)
          let Z5 : Fin 3 → Finset V := fun i =>
            let r := match i with | ⟨0, _⟩ => r1 | ⟨1, _⟩ => r2 | ⟨2, _⟩ => r3
            (cycleNbrs (Cf r) z).filter fun w => w ∉ ([d, x, v, u, z] : List V)
          let rf : Fin 3 → Fin 5 := fun i => match i with | ⟨0, _⟩ => r1 | ⟨1, _⟩ => r2 | ⟨2, _⟩ => r3
          have hrf_inj : Function.Injective rf := by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp [rf] at hij <;> first | rfl | exact (hr12 hij).elim | exact (hr13 hij).elim | exact (hr23 hij).elim | exact (hr12 hij.symm).elim | exact (hr13 hij.symm).elim | exact (hr23 hij.symm).elim
          have hD5_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (D5 i) (D5 j) := fun i j hij =>
            Finset.disjoint_left.mpr fun w h1 h2 =>
              hCf_disj (rf i) (rf j) (fun h => hij (hrf_inj h)) s(d, w)
                (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h1).1) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h2).1)
          have hZ5_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (Z5 i) (Z5 j) := fun i j hij =>
            Finset.disjoint_left.mpr fun w h1 h2 =>
              hCf_disj (rf i) (rf j) (fun h => hij (hrf_inj h)) s(z, w)
                (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h1).1) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h2).1)
          have hD5_sum : 3 ≤ (Finset.univ.biUnion D5).card := by
            -- The 6 distinct neighbours of `d` on `rf 0, rf 1, rf 2` avoid `d` and `x` (`s(d, x)` is a path edge!),
            -- so at most 3 lie in `{v, u, z}`, hence at least 3 lie off `W5`!
            have htot6 : (Finset.univ.biUnion fun i : Fin 3 => cycleNbrs (Cf (rf i)) d).card = 6 := by
              rw [Finset.card_biUnion (fun i _ j _ hij =>
                Finset.disjoint_left.mpr fun w h1 h2 =>
                  hCf_disj (rf i) (rf j) (fun h => hij (hrf_inj h)) s(d, w) (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2))]
              trans ∑ _i : Fin 3, (2 : ℕ)
              · refine Finset.sum_congr rfl fun i _ => card_cycleNbrs (hCf_val (rf i)).1 (hCf_val (rf i)).2 (hd_in_r (rf i) (by fin_cases i <;> simp [rf]))
              · simp
            have hdiff : (Finset.univ.biUnion fun i : Fin 3 => cycleNbrs (Cf (rf i)) d) \ ({v, u, z} : Finset V) ⊆
                Finset.univ.biUnion D5 := by
              intro w hw
              obtain ⟨hwu, hw_not3⟩ := Finset.mem_sdiff.mp hw
              rcases Finset.mem_biUnion.mp hwu with ⟨i, _, hwi⟩
              refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hwi, fun hwW => ?_⟩⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hwW
              rcases hwW with rfl | rfl | rfl | rfl | rfl
              · exact not_mem_cycleNbrs_self_of_cycle (hCf_val (rf i)).1 (hCf_val (rf i)).2 (hd_in_r (rf i) (by fin_cases i <;> simp [rf])) hwi
              · exact p9_patch_no_path_edge_in_mem hp5 (by fin_cases i <;> simp [rf]) (by simp [steps]) (mem_cycleNbrs_iff.mp hwi)
              · exact hw_not3 (by simp)
              · exact hw_not3 (by simp)
              · exact hw_not3 (by simp)
            have h3le : ({v, u, z} : Finset V).card ≤ 3 := by
              calc ({v, u, z} : Finset V).card ≤ ({u, z} : Finset V).card + 1 := Finset.card_insert_le _ _
                _ ≤ 2 + 1 := by linarith [Finset.card_le_two (a := u) (b := z)]
                _ = 3 := rfl
            have hcard := Finset.card_le_card hdiff
            have hsdiff := Finset.le_card_sdiff ({v, u, z} : Finset V) (Finset.univ.biUnion fun i : Fin 3 => cycleNbrs (Cf (rf i)) d)
            omega
          have hZ5_sum : 3 ≤ (Finset.univ.biUnion Z5).card := by
            have htot6 : (Finset.univ.biUnion fun i : Fin 3 => cycleNbrs (Cf (rf i)) z).card = 6 := by
              rw [Finset.card_biUnion (fun i _ j _ hij =>
                Finset.disjoint_left.mpr fun w h1 h2 =>
                  hCf_disj (rf i) (rf j) (fun h => hij (hrf_inj h)) s(z, w) (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2))]
              trans ∑ _i : Fin 3, (2 : ℕ)
              · refine Finset.sum_congr rfl fun i _ => card_cycleNbrs (hCf_val (rf i)).1 (hCf_val (rf i)).2 (hz_in_r (rf i) (by fin_cases i <;> simp [rf]))
              · simp
            have hdiff : (Finset.univ.biUnion fun i : Fin 3 => cycleNbrs (Cf (rf i)) z) \ ({d, x, v} : Finset V) ⊆
                Finset.univ.biUnion Z5 := by
              intro w hw
              obtain ⟨hwu, hw_not3⟩ := Finset.mem_sdiff.mp hw
              rcases Finset.mem_biUnion.mp hwu with ⟨i, _, hwi⟩
              refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hwi, fun hwW => ?_⟩⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hwW
              rcases hwW with rfl | rfl | rfl | rfl | rfl
              · exact hw_not3 (by simp)
              · exact hw_not3 (by simp)
              · exact hw_not3 (by simp)
              · exact p9_patch_no_path_edge_in_mem hp5 (S := Cf (rf i)) (by fin_cases i <;> simp [rf]) (e := s(w, z)) (by simp [steps]) (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp hwi)
              · exact not_mem_cycleNbrs_self_of_cycle (hCf_val (rf i)).1 (hCf_val (rf i)).2 (hz_in_r (rf i) (by fin_cases i <;> simp [rf])) hwi
            have h3le : ({d, x, v} : Finset V).card ≤ 3 := by
              calc ({d, x, v} : Finset V).card ≤ ({x, v} : Finset V).card + 1 := Finset.card_insert_le _ _
                _ ≤ 2 + 1 := by linarith [Finset.card_le_two (a := x) (b := v)]
                _ = 3 := rfl
            have hcard := Finset.card_le_card hdiff
            have hsdiff := Finset.le_card_sdiff ({d, x, v} : Finset V) (Finset.univ.biUnion fun i : Fin 3 => cycleNbrs (Cf (rf i)) z)
            omega
          -- Pick distinct colours `iD ≠ iZ` and distinct vertices `aD ∈ D5 iD`, `aZ ∈ Z5 iZ`!
          have hex_pair : ∃ iD iZ : Fin 3, iD ≠ iZ ∧ ∃ aD ∈ D5 iD, ∃ aZ ∈ Z5 iZ, aD ≠ aZ := by
            have hD_le2 : ∀ i : Fin 3, (D5 i).card ≤ 2 := fun i =>
              le_trans (Finset.card_filter_le _ _) (le_of_eq (card_cycleNbrs (hCf_val (rf i)).1 (hCf_val (rf i)).2 (hd_in_r (rf i) (by fin_cases i <;> simp [rf]))))
            have hZ_le2 : ∀ i : Fin 3, (Z5 i).card ≤ 2 := fun i =>
              le_trans (Finset.card_filter_le _ _) (le_of_eq (card_cycleNbrs (hCf_val (rf i)).1 (hCf_val (rf i)).2 (hz_in_r (rf i) (by fin_cases i <;> simp [rf]))))
            by_cases hD2 : ∃ i : Fin 3, (D5 i).card = 2
            · obtain ⟨iD, hiD2⟩ := hD2
              -- Since `∑ |Z5| >= 3` and `|Z5 iD| <= 2`, some `iZ ≠ iD` has `Z5 iZ` nonempty!
              have hex_Z : ∃ iZ : Fin 3, iZ ≠ iD ∧ (Z5 iZ).Nonempty := by
                by_contra hno; push Not at hno
                have hsub : Finset.univ.biUnion Z5 ⊆ Z5 iD := fun w hw => by
                  rcases Finset.mem_biUnion.mp hw with ⟨j, _, hwj⟩
                  by_cases hj : j = iD
                  · exact hj ▸ hwj
                  · exact (Finset.notMem_empty w (hno j hj ▸ hwj)).elim
                have := Finset.card_le_card hsub; have := hZ_le2 iD; omega
              obtain ⟨iZ, hiZD, aZ, haZ⟩ := hex_Z
              obtain ⟨d1, d2, hd12, hEq⟩ := Finset.card_eq_two.mp hiD2
              by_cases h1 : d1 = aZ
              · exact ⟨iD, iZ, hiZD.symm, d2, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d2), aZ, haZ, fun h => hd12 (h1.trans h.symm)⟩
              · exact ⟨iD, iZ, hiZD.symm, d1, hEq ▸ Finset.mem_insert_self d1 {d2}, aZ, haZ, h1⟩
            · -- No `D5 i` has size 2, so all 3 `D5 i` have size 1!
              push Not at hD2
              have hD_all1 : ∀ i : Fin 3, (D5 i).card = 1 := by
                intro i
                by_contra hne1
                have hi0 : (D5 i).card = 0 := by have := hD_le2 i; have := hD2 i; omega
                have hsum_le2 : (Finset.univ.biUnion D5).card ≤ 2 := by
                  rw [Finset.card_biUnion (fun a _ b _ hab => hD5_disj a b hab)]
                  have h1 : ∀ j : Fin 3, (D5 j).card ≤ 1 := fun j => by have := hD_le2 j; have := hD2 j; omega
                  fin_cases i <;> simp [Fin.sum_univ_three] at * <;> have := h1 0 <;> have := h1 1 <;> have := h1 2 <;> omega
                omega
              obtain ⟨aZ, haZ_u⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.biUnion Z5).card)
              rcases Finset.mem_biUnion.mp haZ_u with ⟨iZ, _, haZ⟩
              -- The OTHER two colours `j1, j2 ≠ iZ` have disjoint singletons `D5 j1`, `D5 j2`, so at least one avoids `aZ`!
              obtain ⟨j1, j2, hj1Z, hj2Z, hj12⟩ : ∃ j1 j2 : Fin 3, j1 ≠ iZ ∧ j2 ≠ iZ ∧ j1 ≠ j2 := by
                fin_cases iZ
                · exact ⟨1, 2, by decide, by decide, by decide⟩
                · exact ⟨0, 2, by decide, by decide, by decide⟩
                · exact ⟨0, 1, by decide, by decide, by decide⟩
              obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by rw [hD_all1 j1]; omega : 0 < (D5 j1).card)
              obtain ⟨a2, ha2⟩ := Finset.card_pos.mp (by rw [hD_all1 j2]; omega : 0 < (D5 j2).card)
              by_cases h1 : a1 = aZ
              · exact ⟨j2, iZ, hj2Z, a2, ha2, aZ, haZ, fun h => Finset.disjoint_left.mp (hD5_disj j1 j2 hj12) ha1 (h1 ▸ h ▸ ha2)⟩
              · exact ⟨j1, iZ, hj1Z, a1, ha1, aZ, haZ, h1⟩
          obtain ⟨iD, iZ, hiDZ, aD, haD, aZ, haZ, haDZ⟩ := hex_pair
          let iL := thirdColor iD iZ
          obtain ⟨hiDL, hiZL⟩ := thirdColor_ne hiDZ
          have hperm3 : ([Cf r1, Cf r2, Cf r3] : List (List V)).Perm [Cf (rf iD), Cf (rf iZ), Cf (rf iL)] := by
            have h1 : ([0, 1, 2] : List (Fin 3)).Perm [iD, iZ, iL] := by
              fin_cases iD <;> fin_cases iZ <;>
                first
                | exact (hiDZ rfl).elim
                | (dsimp only [iL, thirdColor]; decide)
            simpa [rf] using h1.map (fun i => Cf (rf i))
          rw [bag_perm hperm3]
          refine p9_peel_from_head (patch_perm hp5 hperm3) (Finset.mem_filter.mp haD).2
            (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp haD).1) fun hp6 => ?_
          have hp6_rev : Patch [z, u, v, x, d, aD] [Cf (rf iZ), Cf (rf iL)] := patch_reverse hp6
          have haZ_not6 : aZ ∉ ([z, u, v, x, d, aD] : List V) := fun h => by
            have h1 := (Finset.mem_filter.mp haZ).2
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at h h1; tauto
          rw [← bag_reverse]
          refine p9_peel_from_head hp6_rev haZ_not6 (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp haZ).1) fun hp7 => ?_
          have hout_L : ∃ w ∈ Cf (rf iL), w ∉ ([aZ, z, u, v, x, d, aD] : List V) := by
            by_contra hall; push Not at hall
            have hc := Finset.card_le_card (fun w hw => List.mem_toFinset.mpr (hall w (List.mem_toFinset.mp hw)))
            rw [List.toFinset_card_of_nodup (hCf_val (rf iL)).2] at hc
            have hle := List.toFinset_card_le [aZ, z, u, v, x, d, aD]; have h11 := hlen11 (rf iL); simp only [List.length_cons, List.length_nil] at hle; omega
          exact long_cycle_path_le7 hp7 ⟨x, by simp, hx_Cf (rf iL)⟩ (by simp) hout_L
        | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
  · -- Some cycle `S ∈ C` misses `u`: first-contact cut from `u`!
    push Not at hu_all
    obtain ⟨S, hS_in, hu_notS⟩ := hu_all
    obtain ⟨C1, hperm1, hC1len⟩ := extract_cycle hS_in
    have hC1_4 : C1.length = 4 := by omega
    have hpatch' : Patch [u, v, x] (S :: C1) := patch_perm hpatch hperm1
    have hS := hpatch'.2.2.1.1 S List.mem_cons_self
    have hcom1 : Common x C1 := fun c hc => hcom c (hperm1.mem_iff.mpr (List.mem_cons_of_mem S hc))
    rw [bag_perm hperm1]
    by_cases hvS : v ∈ S
    · -- First contact is `v`: `v` sees outside `y` on `S` (since `s(v, x)` is a path edge and `u ∉ S`)!
      have hno_vx : s(v, x) ∉ cycleSteps S := p9_patch_no_path_edge_in_head hpatch' (by simp [steps])
      obtain ⟨y, _, hyS, _, _, hyv, _, hynbr⟩ := cycle_two_nbrs hS.1 hS.2 hvS
      have hvy : s(v, y) ∈ cycleSteps S := (hynbr y).mpr (Or.inl rfl)
      have hyW : y ∉ ([u, v, x] : List V) := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨fun h => hu_notS (h ▸ hyS), hyv, fun h => hno_vx (h ▸ hvy)⟩
      refine p9_omission_from_missing_head hpatch' hu_notS hyW hvy fun hp3 => ?_
      exact path3_four_cycles hp3 hcom1 hC1_4
    · -- First contact is `x` (`u, v ∉ S`): open `S` at `s(x, y)` (`y ∉ [u, v, x]`), set aside `u :: v :: o`, leave `[y, x]` + 4 cycles -> `short`!
      obtain ⟨y, _, hyS, _, _, hyx, _, hynbr⟩ := cycle_two_nbrs hS.1 hS.2 (hcom S hS_in)
      have hxy : s(x, y) ∈ cycleSteps S := (hynbr y).mpr (Or.inl rfl)
      have hyW : y ∉ ([u, v, x] : List V) := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨fun h => hu_notS (h ▸ hyS), fun h => hvS (h ▸ hyS), hyx⟩
      obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ := open_cycle_at_edge hS.1 hS.2 hxy
      have hu_noto : u ∉ o := fun h => hu_notS ((hom u).mp h)
      have hv_noto : v ∉ o := fun h => hvS ((hom v).mp h)
      have hsteps_uvo : steps (u :: v :: o) = s(u, v) :: s(v, x) :: steps o := by
        cases o with
        | nil => exact (hone rfl).elim
        | cons a t => have hax : a = x := by simpa using hohd
                      subst hax; rfl
      have hbag_eq : ↑(steps (u :: v :: o)) + bag [y, x] C1 = bag [u, v, x] (S :: C1) := by
        simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, hsteps_uvo,
          steps_cons_cons, ← Multiset.cons_coe, hobag, Sym2.eq_swap (a := y) (b := x)]
        simp only [Multiset.cons_add, Multiset.add_cons]; ac_rfl
      have hp2 : Patch [y, x] C1 := by
        refine ⟨by simp, by simp [hyx], p9_cyclePatch_tail hpatch'.2.2.1, ?_⟩
        have hnd := hpatch'.2.2.2; change (bag [u, v, x] (S :: C1)).Nodup at hnd
        rw [← hbag_eq] at hnd; exact (Multiset.nodup_add.mp hnd).2.1
      rw [← hbag_eq]
      exact pathCover_cons (by simp only [List.length_cons]; omega)
        (List.nodup_cons.mpr ⟨by simp [huv, hu_noto], List.nodup_cons.mpr ⟨hv_noto, hond⟩⟩)
        (pathCover_mono (short hp2 (by simp) hcom1 (by omega) (by simp) (by simp [hC1_4])) (by omega))

/-- **Edge and Six Cycles (`MANUSCRIPT.md` Part III):**
    An edge `[u, x]` and 6 edge-disjoint cycles through `x` decompose into at most `7` paths. -/
theorem edge_six_cycles [Fintype V] {u x : V} {C : List (List V)}
    (hpatch : Patch [u, x] C) (hcom : Common x C) (hlen : C.length = 6) :
    PathCover (bag [u, x] C) 7 := by
  by_cases hu_all : ∀ S ∈ C, u ∈ S
  · cases C with
    | nil => simp at hlen
    | cons S1 C1 =>
      have hC1len : C1.length = 5 := by simp at hlen; omega
      have hS1 := hpatch.2.2.1.1 S1 List.mem_cons_self
      have hno_ux : s(u, x) ∉ cycleSteps S1 := p9_patch_no_path_edge_in_head hpatch (by simp [steps])
      obtain ⟨v, _, _, _, _, hvu, _, hvnbr⟩ := cycle_two_nbrs hS1.1 hS1.2 (hu_all S1 List.mem_cons_self)
      have huv : s(u, v) ∈ cycleSteps S1 := (hvnbr v).mpr (Or.inl rfl)
      have hv_not : v ∉ ([u, x] : List V) := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨hvu, fun h => hno_ux (h ▸ huv)⟩
      refine p9_peel_from_head hpatch hv_not huv fun hp3 => ?_
      exact path3_five_cycles hp3 (fun c hc => hcom c (List.mem_cons_of_mem S1 hc)) hC1len
  · push Not at hu_all
    obtain ⟨S1, hS1_in, hu_notS1⟩ := hu_all
    obtain ⟨C1, hperm1, hC1len⟩ := extract_cycle hS1_in
    have hC1_5 : C1.length = 5 := by omega
    have hpatch' : Patch [u, x] (S1 :: C1) := patch_perm hpatch hperm1
    have hS1 := hpatch'.2.2.1.1 S1 List.mem_cons_self
    obtain ⟨y, _, hyS1, _, _, hyx, _, hynbr⟩ := cycle_two_nbrs hS1.1 hS1.2 (hcom S1 hS1_in)
    have hxy : s(x, y) ∈ cycleSteps S1 := (hynbr y).mpr (Or.inl rfl)
    have hy_not : y ∉ ([u, x] : List V) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨fun h => hu_notS1 (h ▸ hyS1), hyx⟩
    rw [bag_perm hperm1]
    refine p9_omission_from_missing_head hpatch' hu_notS1 hy_not hxy fun hp2 => ?_
    exact five_edge hp2 (fun c hc => hcom c (hperm1.mem_iff.mpr (List.mem_cons_of_mem S1 hc))) hC1_5

set_option maxHeartbeats 800000 in
/-- **Three Vertices and Six Cycles (`MANUSCRIPT.md` Part III):**
    A 3-vertex path `[u, v, x]` and 6 edge-disjoint cycles through `x` decompose into at most `7` paths. -/
theorem path3_six_cycles [Fintype V] {u v x : V} {C : List (List V)}
    (hpatch : Patch [u, v, x] C) (hcom : Common x C) (hlen : C.length = 6) :
    PathCover (bag [u, v, x] C) 7 := by
  have hW_nd := hpatch.2.1
  have huv : u ≠ v := by intro h; rw [h] at hW_nd; simp at hW_nd
  have hux : u ≠ x := by intro h; rw [h] at hW_nd; simp at hW_nd
  have hvx : v ≠ x := by intro h; rw [h] at hW_nd; simp at hW_nd
  -- Step 1: If some cycle misses `u`, first-contact cut reduces to `path3_five_cycles` or `five_edge`!
  by_cases hu_all : ∀ S ∈ C, u ∈ S
  · -- Step 2: If an outside neighbour of `u` or `x` on `S ∈ C` misses another `T ∈ C`,
    -- two-cycle omission split reduces to `path4_four_cycles`!
    by_cases habs_u : ∃ S ∈ C, ∃ T ∈ C, ∃ z, s(u, z) ∈ cycleSteps S ∧ z ∉ ([u, v, x] : List V) ∧ z ∉ T
    · obtain ⟨S, hS, T, hT, z, hSuz, hzW, hz_notT⟩ := habs_u
      have hST : S ≠ T := fun h => hz_notT (h ▸ (mem_of_mem_cycleSteps hSuz).2)
      obtain ⟨C', hperm, hC'len⟩ := p9_extract_two hS hT hST
      have hTval := hpatch.2.2.1.1 T hT
      have hno_uvT : s(u, v) ∉ cycleSteps T := p9_patch_no_path_edge_in_mem hpatch hT (by simp [steps])
      obtain ⟨y1, y2, _, _, hy12, hy1u, hy2u, hynbr⟩ := cycle_two_nbrs hTval.1 hTval.2 (hu_all T hT)
      have hex_y : ∃ y, y ∉ ([u, v, x] : List V) ∧ s(u, y) ∈ cycleSteps T := by
        by_cases h1 : y1 = x
        · refine ⟨y2, ?_, (hynbr y2).mpr (Or.inr rfl)⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
          exact ⟨hy2u, fun h => hno_uvT (h ▸ (hynbr y2).mpr (Or.inr rfl)), fun h => hy12 (h1.trans h.symm)⟩
        · refine ⟨y1, ?_, (hynbr y1).mpr (Or.inl rfl)⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
          exact ⟨hy1u, fun h => hno_uvT (h ▸ (hynbr y1).mpr (Or.inl rfl)), h1⟩
      obtain ⟨y, hyW, hTuy⟩ := hex_y
      rw [bag_perm hperm]
      refine p9_two_cycle_omission_split (patch_perm hpatch hperm) hSuz hz_notT hTuy hyW fun hp4 => ?_
      match C' with
      | [C0, C1, C2, C3] =>
        let Cf : Fin 4 → List V := fun k => match k with | ⟨0, _⟩ => C0 | ⟨1, _⟩ => C1 | ⟨2, _⟩ => C2 | ⟨3, _⟩ => C3
        have hCfeq : [Cf 0, Cf 1, Cf 2, Cf 3] = [C0, C1, C2, C3] := rfl
        have hcom_u : ∀ k : Fin 4, u ∈ Cf k := fun k =>
          hu_all (Cf k) (hperm.mem_iff.mpr (List.mem_cons_of_mem S (List.mem_cons_of_mem T (by rw [← hCfeq]; fin_cases k <;> simp))))
        rw [← hCfeq]
        exact path4_four_cycles (hCfeq ▸ hp4) (Or.inl hcom_u)
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hC'len; omega
    · by_cases habs_x : ∃ S ∈ C, ∃ T ∈ C, ∃ z, s(x, z) ∈ cycleSteps S ∧ z ∉ ([u, v, x] : List V) ∧ z ∉ T
      · obtain ⟨S, hS, T, hT, z, hSxz, hzW, hz_notT⟩ := habs_x
        have hST : S ≠ T := fun h => hz_notT (h ▸ (mem_of_mem_cycleSteps hSxz).2)
        obtain ⟨C', hperm, hC'len⟩ := p9_extract_two hS hT hST
        have hTval := hpatch.2.2.1.1 T hT
        have hno_vxT : s(v, x) ∉ cycleSteps T := p9_patch_no_path_edge_in_mem hpatch hT (by simp [steps])
        obtain ⟨y1, y2, _, _, hy12, hy1x, hy2x, hynbr⟩ := cycle_two_nbrs hTval.1 hTval.2 (hcom T hT)
        have hex_y : ∃ y, y ∉ ([x, v, u] : List V) ∧ s(x, y) ∈ cycleSteps T := by
          by_cases h1 : y1 = u
          · refine ⟨y2, ?_, (hynbr y2).mpr (Or.inr rfl)⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
            exact ⟨hy2x, fun h => hno_vxT (by rw [Sym2.eq_swap]; exact h ▸ (hynbr y2).mpr (Or.inr rfl)), fun h => hy12 (h1.trans h.symm)⟩
          · refine ⟨y1, ?_, (hynbr y1).mpr (Or.inl rfl)⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
            exact ⟨hy1x, fun h => hno_vxT (by rw [Sym2.eq_swap]; exact h ▸ (hynbr y1).mpr (Or.inl rfl)), h1⟩
        obtain ⟨y, hyW, hTxy⟩ := hex_y
        rw [← bag_reverse, bag_perm hperm]
        refine p9_two_cycle_omission_split (patch_perm (patch_reverse hpatch) hperm) hSxz hz_notT hTxy hyW fun hp4 => ?_
        match C' with
        | [C0, C1, C2, C3] =>
          let Cf : Fin 4 → List V := fun k => match k with | ⟨0, _⟩ => C0 | ⟨1, _⟩ => C1 | ⟨2, _⟩ => C2 | ⟨3, _⟩ => C3
          have hCfeq : [Cf 0, Cf 1, Cf 2, Cf 3] = [C0, C1, C2, C3] := rfl
          have hcom_x : ∀ k : Fin 4, x ∈ Cf k := fun k =>
            hcom (Cf k) (hperm.mem_iff.mpr (List.mem_cons_of_mem S (List.mem_cons_of_mem T (by rw [← hCfeq]; fin_cases k <;> simp))))
          rw [← hCfeq]
          exact path4_four_cycles (hCfeq ▸ hp4) (Or.inl hcom_x)
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hC'len; omega
      · -- Step 3: Every outside neighbour of `u, x` lies on ALL 6 cycles (each cycle has length `>= 13`!).
        push Not at habs_u habs_x
        match hCeq : C with
        | [C0, C1, C2, C3, C4, C5] =>
          let Cf : Fin 6 → List V := fun k =>
            match k with
            | ⟨0, _⟩ => C0 | ⟨1, _⟩ => C1 | ⟨2, _⟩ => C2
            | ⟨3, _⟩ => C3 | ⟨4, _⟩ => C4 | ⟨5, _⟩ => C5
          have hCfeq : [Cf 0, Cf 1, Cf 2, Cf 3, Cf 4, Cf 5] = [C0, C1, C2, C3, C4, C5] := rfl
          have hCf_val : ∀ k : Fin 6, 3 ≤ (Cf k).length ∧ (Cf k).Nodup := fun k =>
            hpatch.2.2.1.1 (Cf k) (by rw [← hCfeq]; fin_cases k <;> simp)
          have hCf_disj : ∀ k1 k2 : Fin 6, k1 ≠ k2 → ∀ e, e ∈ cycleSteps (Cf k1) → e ∉ cycleSteps (Cf k2) := by
            intro k1 k2 hk e he1 he2
            have h1 : e ∈ cycleSteps ([C0, C1, C2, C3, C4, C5][k1.1]'(by simp)) := by fin_cases k1 <;> exact he1
            have h2 : e ∈ cycleSteps ([C0, C1, C2, C3, C4, C5][k2.1]'(by simp)) := by fin_cases k2 <;> exact he2
            exact p9_cycles_edge_disjoint hpatch.2.2.1 (i := k1.1) (j := k2.1) (by simp) (by simp)
              (fun h => hk (Fin.ext h)) h1 h2
          have hu_Cf : ∀ k : Fin 6, u ∈ Cf k := fun k => hu_all (Cf k) (by rw [← hCfeq]; fin_cases k <;> simp)
          have hx_Cf : ∀ k : Fin 6, x ∈ Cf k := fun k => hcom (Cf k) (by rw [← hCfeq]; fin_cases k <;> simp)
          let Uout : Fin 6 → Finset V := fun k => (cycleNbrs (Cf k) u).filter fun w => w ∉ ([u, v, x] : List V)
          let Xout : Fin 6 → Finset V := fun k => (cycleNbrs (Cf k) x).filter fun w => w ∉ ([u, v, x] : List V)
          have hUout_disj : ∀ k1 k2 : Fin 6, k1 ≠ k2 → Disjoint (Uout k1) (Uout k2) := fun k1 k2 hk =>
            Finset.disjoint_left.mpr fun w h1 h2 =>
              hCf_disj k1 k2 hk s(u, w) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h1).1) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h2).1)
          have hXout_disj : ∀ k1 k2 : Fin 6, k1 ≠ k2 → Disjoint (Xout k1) (Xout k2) := fun k1 k2 hk =>
            Finset.disjoint_left.mpr fun w h1 h2 =>
              hCf_disj k1 k2 hk s(x, w) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h1).1) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h2).1)
          have hUout_card : ∀ k : Fin 6, (Uout k).card + (if s(u, x) ∈ cycleSteps (Cf k) then 1 else 0) = 2 := by
            intro k
            have h2 := card_cycleNbrs (hCf_val k).1 (hCf_val k).2 (hu_Cf k)
            have hno_u := not_mem_cycleNbrs_self_of_cycle (hCf_val k).1 (hCf_val k).2 (hu_Cf k)
            have hno_v : v ∉ cycleNbrs (Cf k) u := fun h =>
              p9_patch_no_path_edge_in_mem hpatch (by rw [← hCfeq]; fin_cases k <;> simp) (by simp [steps]) (mem_cycleNbrs_iff.mp h)
            have hcomp : (cycleNbrs (Cf k) u).filter (fun w => w ∈ ([u, v, x] : List V)) =
                if s(u, x) ∈ cycleSteps (Cf k) then {x} else ∅ := by
              ext w; simp only [Finset.mem_filter, List.mem_cons, List.mem_nil_iff, or_false]
              constructor
              · rintro ⟨hw, rfl | rfl | rfl⟩
                · exact (hno_u hw).elim
                · exact (hno_v hw).elim
                · rw [if_pos (mem_cycleNbrs_iff.mp hw)]; simp
              · intro h; split_ifs at h with hux_c
                · rw [Finset.mem_singleton.mp h]; exact ⟨mem_cycleNbrs_iff.mpr hux_c, Or.inr (Or.inr rfl)⟩
                · cases h
            have hsp := p9_card_filter_add_not (cycleNbrs (Cf k) u)
              (fun w => w ∈ ([u, v, x] : List V))
            rw [h2, hcomp] at hsp
            change (if s(u, x) ∈ cycleSteps (Cf k) then ({x} : Finset V) else ∅).card + (Uout k).card = 2 at hsp
            by_cases hux_c : s(u, x) ∈ cycleSteps (Cf k) <;> simp [hux_c] at hsp ⊢ <;> omega
          have hXout_card : ∀ k : Fin 6, (Xout k).card + (if s(u, x) ∈ cycleSteps (Cf k) then 1 else 0) = 2 := by
            intro k
            have h2 := card_cycleNbrs (hCf_val k).1 (hCf_val k).2 (hx_Cf k)
            have hno_x := not_mem_cycleNbrs_self_of_cycle (hCf_val k).1 (hCf_val k).2 (hx_Cf k)
            have hno_v : v ∉ cycleNbrs (Cf k) x := fun h =>
              p9_patch_no_path_edge_in_mem hpatch (S := Cf k) (by rw [← hCfeq]; fin_cases k <;> simp) (e := s(v, x)) (by simp [steps]) (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp h)
            have hcomp : (cycleNbrs (Cf k) x).filter (fun w => w ∈ ([u, v, x] : List V)) =
                if s(u, x) ∈ cycleSteps (Cf k) then {u} else ∅ := by
              ext w; simp only [Finset.mem_filter, List.mem_cons, List.mem_nil_iff, or_false]
              constructor
              · rintro ⟨hw, rfl | rfl | rfl⟩
                · rw [if_pos (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp hw)]; simp
                · exact (hno_v hw).elim
                · exact (hno_x hw).elim
              · intro h; split_ifs at h with hux_c
                · rw [Finset.mem_singleton.mp h]; exact ⟨mem_cycleNbrs_iff.mpr (by rwa [Sym2.eq_swap]), Or.inl rfl⟩
                · cases h
            have hsp := p9_card_filter_add_not (cycleNbrs (Cf k) x)
              (fun w => w ∈ ([u, v, x] : List V))
            rw [h2, hcomp] at hsp
            change (if s(u, x) ∈ cycleSteps (Cf k) then ({u} : Finset V) else ∅).card + (Xout k).card = 2 at hsp
            by_cases hux_c : s(u, x) ∈ cycleSteps (Cf k) <;> simp [hux_c] at hsp ⊢ <;> omega
          have hsum_U11 : 11 ≤ (Finset.univ.biUnion Uout).card := by
            rw [Finset.card_biUnion (fun a _ b _ hab => hUout_disj a b hab)]
            have hsum_ux : ∑ i : Fin 6, (if s(u, x) ∈ cycleSteps (Cf i) then 1 else 0) ≤ 1 := by
              by_cases hex : ∃ i : Fin 6, s(u, x) ∈ cycleSteps (Cf i)
              · obtain ⟨i, hi⟩ := hex
                rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg (hCf_disj i j hji.symm _ hi)])
                  (fun h => (h (Finset.mem_univ i)).elim), if_pos hi]
              · push Not at hex; simp [hex]
            have htot : ∑ i : Fin 6, ((Uout i).card + (if s(u, x) ∈ cycleSteps (Cf i) then 1 else 0)) = 12 := by
              trans ∑ _i : Fin 6, (2 : ℕ)
              · exact Finset.sum_congr rfl fun i _ => hUout_card i
              · simp
            rw [Finset.sum_add_distrib] at htot; omega
          have hlen13 : ∀ k : Fin 6, 13 ≤ (Cf k).length := by
            intro k
            have hsub : insert u (insert x (Finset.univ.biUnion Uout)) ⊆ (Cf k).toFinset := fun w hw => by
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact List.mem_toFinset.mpr (hu_Cf k)
              · rcases Finset.mem_insert.mp hw' with rfl | hw''
                · exact List.mem_toFinset.mpr (hx_Cf k)
                · rcases Finset.mem_biUnion.mp hw'' with ⟨i, _, hwi⟩
                  have h1 := Finset.mem_filter.mp hwi
                  exact List.mem_toFinset.mpr (habs_u (Cf i) (by rw [← hCfeq]; fin_cases i <;> simp)
                    (Cf k) (by rw [← hCfeq]; fin_cases k <;> simp) w (mem_cycleNbrs_iff.mp h1.1) h1.2)
            have hu_not : u ∉ Finset.univ.biUnion Uout := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact (Finset.mem_filter.mp hi).2 (by simp)
            have hx_not : x ∉ Finset.univ.biUnion Uout := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact (Finset.mem_filter.mp hi).2 (by simp)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hux, hu_not]), Finset.card_insert_of_notMem hx_not,
              List.toFinset_card_of_nodup (hCf_val k).2] at hc
            omega
          -- Step 3a: Open distinct cycles `kU, kX` at `u` (getting `a`) and `x` (getting `d`) so the remaining 4 cycles omit `s(a, x)`!
          obtain ⟨kU, a, haU, ha_no_ux⟩ : ∃ kU : Fin 6, ∃ a ∈ Uout kU,
              ∀ k : Fin 6, s(u, x) ∈ cycleSteps (Cf k) → s(a, x) ∉ cycleSteps (Cf k) := by
            by_cases hex_ux : ∃ k : Fin 6, s(u, x) ∈ cycleSteps (Cf k)
            · obtain ⟨k0, hk0⟩ := hex_ux
              have hdiff_pos : 0 < ((Finset.univ.biUnion Uout) \ cycleNbrs (Cf k0) x).card := by
                have h2 := card_cycleNbrs (hCf_val k0).1 (hCf_val k0).2 (hx_Cf k0)
                have hs := Finset.le_card_sdiff (cycleNbrs (Cf k0) x) (Finset.univ.biUnion Uout); omega
              obtain ⟨a, ha_sd⟩ := Finset.card_pos.mp hdiff_pos
              obtain ⟨ha_u, ha_notk0⟩ := Finset.mem_sdiff.mp ha_sd
              rcases Finset.mem_biUnion.mp ha_u with ⟨kU, _, haU⟩
              refine ⟨kU, a, haU, fun k hk hax => ?_⟩
              have hkeq : k = k0 := by
                by_contra hne; exact hCf_disj k k0 hne s(u, x) hk hk0
              subst hkeq
              exact ha_notk0 (mem_cycleNbrs_iff.mpr (by rwa [Sym2.eq_swap]))
            · push Not at hex_ux
              obtain ⟨a, ha_u⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.biUnion Uout).card)
              rcases Finset.mem_biUnion.mp ha_u with ⟨kU, _, haU⟩
              exact ⟨kU, a, haU, fun k hk => (hex_ux k hk).elim⟩
          obtain ⟨kX, hkX_ne, d, hdX, hda, hno_ax_rem⟩ :
              ∃ kX : Fin 6, kX ≠ kU ∧ ∃ d ∈ Xout kX, d ≠ a ∧
                ∀ k : Fin 6, k ≠ kU → k ≠ kX → s(a, x) ∉ cycleSteps (Cf k) := by
            by_cases hex_ax : ∃ k : Fin 6, k ≠ kU ∧ s(a, x) ∈ cycleSteps (Cf k)
            · obtain ⟨kX, hkX_ne, hkX_ax⟩ := hex_ax
              have hkX_no_ux : s(u, x) ∉ cycleSteps (Cf kX) := fun h => ha_no_ux kX h hkX_ax
              have hcard2 : (Xout kX).card = 2 := by have := hXout_card kX; rw [if_neg hkX_no_ux] at this; omega
              obtain ⟨d1, d2, hd12, hEq⟩ := Finset.card_eq_two.mp hcard2
              obtain ⟨d, hdX, hda⟩ : ∃ d ∈ Xout kX, d ≠ a := by
                by_cases h1 : d1 = a
                · exact ⟨d2, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d2), fun h => hd12 (h1.trans h.symm)⟩
                · exact ⟨d1, hEq ▸ Finset.mem_insert_self d1 {d2}, h1⟩
              exact ⟨kX, hkX_ne, d, hdX, hda, fun k _ hkkX => hCf_disj kX k hkkX.symm _ hkX_ax⟩
            · push Not at hex_ax
              -- Pick any `kX ≠ kU` with `∃ d ∈ Xout kX, d ≠ a`!
              have hex_kX : ∃ kX : Fin 6, kX ≠ kU ∧ ∃ d ∈ Xout kX, d ≠ a := by
                have hcard_other : 9 ≤ ((Finset.univ.erase kU).biUnion Xout).card := by
                  rw [Finset.card_biUnion (fun p _ q _ hpq => hXout_disj p q hpq)]
                  have hsum_all : 11 ≤ ∑ k : Fin 6, (Xout k).card := by
                    have hsum_ux : ∑ i : Fin 6, (if s(u, x) ∈ cycleSteps (Cf i) then 1 else 0) ≤ 1 := by
                      by_cases hex : ∃ i : Fin 6, s(u, x) ∈ cycleSteps (Cf i)
                      · obtain ⟨i, hi⟩ := hex
                        rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg (hCf_disj i j hji.symm _ hi)])
                          (fun h => (h (Finset.mem_univ i)).elim), if_pos hi]
                      · push Not at hex; simp [hex]
                    have htot : ∑ i : Fin 6, ((Xout i).card + (if s(u, x) ∈ cycleSteps (Cf i) then 1 else 0)) = 12 := by
                      trans ∑ _i : Fin 6, (2 : ℕ)
                      · exact Finset.sum_congr rfl fun i _ => hXout_card i
                      · simp
                    rw [Finset.sum_add_distrib] at htot; omega
                  have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin 6 => (Xout k).card) (Finset.mem_univ kU)
                  have hkU_le2 : (Xout kU).card ≤ 2 := by have := hXout_card kU; split_ifs at this <;> omega
                  omega
                have hpos : 0 < (((Finset.univ.erase kU).biUnion Xout).erase a).card := by
                  have := Finset.card_erase_le (s := (Finset.univ.erase kU).biUnion Xout) (a := a)
                  by_cases hm : a ∈ (Finset.univ.erase kU).biUnion Xout
                  · rw [Finset.card_erase_of_mem hm]; omega
                  · rw [Finset.erase_eq_of_notMem hm]; omega
                obtain ⟨d, hd_er⟩ := Finset.card_pos.mp hpos
                obtain ⟨hda, hd_u⟩ := Finset.mem_erase.mp hd_er
                rcases Finset.mem_biUnion.mp hd_u with ⟨kX, hkX_er, hdX⟩
                exact ⟨kX, (Finset.mem_erase.mp hkX_er).1, d, hdX, hda⟩
              obtain ⟨kX, hkX_ne, d, hdX, hda⟩ := hex_kX
              exact ⟨kX, hkX_ne, d, hdX, hda, fun k hku _ => hex_ax k hku⟩
          -- Extract the 4 remaining indices `r0, r1, r2, r3` and peel `Cf kU` at `u` and `Cf kX` at `x`!
          have hex_rem4 : ∃ (rf : Fin 4 → Fin 6), Function.Injective rf ∧
              (∀ i : Fin 4, rf i ≠ kU ∧ rf i ≠ kX) ∧
              ([Cf 0, Cf 1, Cf 2, Cf 3, Cf 4, Cf 5] : List (List V)).Perm
                [Cf kU, Cf kX, Cf (rf 0), Cf (rf 1), Cf (rf 2), Cf (rf 3)] := by
            let remL : List (Fin 6) := (List.finRange 6).filter fun k => k != kU && k != kX
            have hrem_nd : remL.Nodup := List.Nodup.filter _ (List.nodup_finRange 6)
            have hrem_len : remL.length = 4 := by
              have hfin : remL.toFinset = (Finset.univ.erase kU).erase kX := by
                ext k; simp [remL, and_comm]
              rw [← List.toFinset_card_of_nodup hrem_nd, hfin,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkX_ne, Finset.mem_univ kX⟩),
                Finset.card_erase_of_mem (Finset.mem_univ kU)]; simp
            let rf : Fin 4 → Fin 6 := fun i => remL[i.1]'(by omega)
            have hrf_inj : Function.Injective rf := fun i j hij => by
              have hfin : (⟨i.1, by omega⟩ : Fin remL.length) = ⟨j.1, by omega⟩ :=
                List.nodup_iff_injective_getElem.mp hrem_nd hij
              exact Fin.ext (@congrArg (Fin remL.length) ℕ _ _ Fin.val hfin)
            have hrf_ne : ∀ i : Fin 4, rf i ≠ kU ∧ rf i ≠ kX := fun i => by
              have hm : rf i ∈ remL := List.getElem_mem _
              have hf := (List.mem_filter.mp hm).2
              simpa [Bool.and_eq_true, bne_iff_ne] using hf
            have hperm6 : (List.finRange 6).Perm [kU, kX, rf 0, rf 1, rf 2, rf 3] := by
              have hnd2 : ([kU, kX, rf 0, rf 1, rf 2, rf 3] : List (Fin 6)).Nodup := by
                have hne_01 : rf 0 ≠ rf 1 := fun h => by have := hrf_inj h; omega
                have hne_02 : rf 0 ≠ rf 2 := fun h => by have := hrf_inj h; omega
                have hne_03 : rf 0 ≠ rf 3 := fun h => by have := hrf_inj h; omega
                have hne_12 : rf 1 ≠ rf 2 := fun h => by have := hrf_inj h; omega
                have hne_13 : rf 1 ≠ rf 3 := fun h => by have := hrf_inj h; omega
                have hne_23 : rf 2 ≠ rf 3 := fun h => by have := hrf_inj h; omega
                simp [List.nodup_cons, hkX_ne.symm, (hrf_ne 0).1.symm, (hrf_ne 1).1.symm, (hrf_ne 2).1.symm, (hrf_ne 3).1.symm,
                  (hrf_ne 0).2.symm, (hrf_ne 1).2.symm, (hrf_ne 2).2.symm, (hrf_ne 3).2.symm,
                  hne_01, hne_02, hne_03, hne_12, hne_13, hne_23]
              have hsub : ([kU, kX, rf 0, rf 1, rf 2, rf 3] : List (Fin 6)).toFinset = Finset.univ := by
                refine Finset.eq_univ_of_card _ ?_
                rw [List.toFinset_card_of_nodup hnd2]; simp
              rw [List.perm_iff_count]; intro k
              have hm2 : k ∈ ([kU, kX, rf 0, rf 1, rf 2, rf 3] : List (Fin 6)) :=
                List.mem_toFinset.mp (hsub ▸ Finset.mem_univ k)
              rw [le_antisymm (List.nodup_iff_count_le_one.mp (List.nodup_finRange 6) k) (List.count_pos_iff.mpr (List.mem_finRange k)),
                  le_antisymm (List.nodup_iff_count_le_one.mp hnd2 k) (List.count_pos_iff.mpr hm2)]
            have hmap_fr : (List.finRange 6).map Cf = [Cf 0, Cf 1, Cf 2, Cf 3, Cf 4, Cf 5] := rfl
            exact ⟨rf, hrf_inj, hrf_ne, hmap_fr ▸ hperm6.map Cf⟩
          obtain ⟨rf, hrf_inj, hrf_ne, hperm6⟩ := hex_rem4
          rw [← hCfeq, bag_perm hperm6]
          refine p9_peel_from_head (patch_perm (hCfeq.symm ▸ hpatch) hperm6)
            (Finset.mem_filter.mp haU).2 (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp haU).1) fun hp4 => ?_
          have hp4_rev : Patch [x, v, u, a] [Cf kX, Cf (rf 0), Cf (rf 1), Cf (rf 2), Cf (rf 3)] := patch_reverse hp4
          have hd_not4 : d ∉ ([x, v, u, a] : List V) := fun h => by
            have hdo := (Finset.mem_filter.mp hdX).2
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at h hdo; tauto
          rw [← bag_reverse]
          refine p9_peel_from_head hp4_rev hd_not4 (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp hdX).1) fun hp5_rev => ?_
          have hp5 : Patch [a, u, v, x, d] [Cf (rf 0), Cf (rf 1), Cf (rf 2), Cf (rf 3)] := patch_reverse hp5_rev
          rw [← bag_reverse]
          change PathCover (bag [a, u, v, x, d] [Cf (rf 0), Cf (rf 1), Cf (rf 2), Cf (rf 3)]) 5
          -- Now `W5 = [a, u, v, x, d]`, 4 cycles `G i := Cf (rf i)`, ALL containing `a, u, x, d`, NONE containing `s(a, x)`,
          -- each of length `>= 13`, and every outside neighbour of `u, x` off `[u, v, x]` lies in all 4 cycles!
          let G : Fin 4 → List V := fun i => Cf (rf i)
          have hG_val : ∀ i : Fin 4, 3 ≤ (G i).length ∧ (G i).Nodup := fun i => hCf_val (rf i)
          have hG_len13 : ∀ i : Fin 4, 13 ≤ (G i).length := fun i => hlen13 (rf i)
          have hG_disj : ∀ i j : Fin 4, i ≠ j → ∀ e, e ∈ cycleSteps (G i) → e ∉ cycleSteps (G j) := fun i j hij =>
            hCf_disj (rf i) (rf j) (fun h => hij (hrf_inj h))
          have hG_mem : ∀ i : Fin 4, G i ∈ [C0, C1, C2, C3, C4, C5] := fun i => by
            rw [← hCfeq]; dsimp only [G]; generalize rf i = k; fin_cases k <;> simp
          have ha_G : ∀ i : Fin 4, a ∈ G i := fun i =>
            habs_u (Cf kU) (by rw [← hCfeq]; fin_cases kU <;> simp) (G i) (hG_mem i)
              a (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp haU).1) (Finset.mem_filter.mp haU).2
          have hd_G : ∀ i : Fin 4, d ∈ G i := fun i =>
            habs_x (Cf kX) (by rw [← hCfeq]; fin_cases kX <;> simp) (G i) (hG_mem i)
              d (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp hdX).1) (Finset.mem_filter.mp hdX).2
          have hu_G : ∀ i : Fin 4, u ∈ G i := fun i => hu_Cf (rf i)
          have hx_G : ∀ i : Fin 4, x ∈ G i := fun i => hx_Cf (rf i)
          have hno_ax_G : ∀ i : Fin 4, s(a, x) ∉ cycleSteps (G i) := fun i =>
            hno_ax_rem (rf i) (hrf_ne i).1 (hrf_ne i).2
          -- Helper: finish `[a', u', v', x', d']` + 4 cycles `[G' 0, G' 1, G' 2, G' 3]` assuming `∑ |E'| >= 6` and `∑ |B'| >= 5`!
          have hfinish_5_4 : ∀ {a' u' v' x' d' : V} {G' : Fin 4 → List V},
              Patch [a', u', v', x', d'] [G' 0, G' 1, G' 2, G' 3] →
              (∀ i : Fin 4, a' ∈ G' i ∧ u' ∈ G' i ∧ x' ∈ G' i ∧ d' ∈ G' i) →
              (∀ i : Fin 4, 13 ≤ (G' i).length) →
              (∀ i j : Fin 4, ∀ w, s(u', w) ∈ cycleSteps (G' i) → w ∉ ([u', v', x'] : List V) → w ∈ G' j) →
              (∀ i j : Fin 4, ∀ w, s(x', w) ∈ cycleSteps (G' i) → w ∉ ([u', v', x'] : List V) → w ∈ G' j) →
              5 ≤ (Finset.univ.biUnion fun i : Fin 4 => (cycleNbrs (G' i) a').filter fun w => w ∉ ([a', u', v', x', d'] : List V)).card →
              6 ≤ (Finset.univ.biUnion fun i : Fin 4 => (cycleNbrs (G' i) d').filter fun w => w ∉ ([a', u', v', x', d'] : List V)).card →
              PathCover (bag [a', u', v', x', d'] [G' 0, G' 1, G' 2, G' 3]) 5 := by
            intro a' u' v' x' d' G' hp5' hmem' hlen13' hall_u' hall_x' hB5 hE6
            let B : Fin 4 → Finset V := fun i => (cycleNbrs (G' i) a').filter fun w => w ∉ ([a', u', v', x', d'] : List V)
            let E : Fin 4 → Finset V := fun i => (cycleNbrs (G' i) d').filter fun w => w ∉ ([a', u', v', x', d'] : List V)
            have hG'v : ∀ i : Fin 4, 3 ≤ (G' i).length ∧ (G' i).Nodup := fun i => hp5'.2.2.1.1 (G' i) (by fin_cases i <;> simp)
            have hG'd : ∀ i j : Fin 4, i ≠ j → ∀ e, e ∈ cycleSteps (G' i) → e ∉ cycleSteps (G' j) := by
              intro i j hij e he1 he2
              have h1 : e ∈ cycleSteps ([G' 0, G' 1, G' 2, G' 3][i.1]'(by simp)) := by fin_cases i <;> exact he1
              have h2 : e ∈ cycleSteps ([G' 0, G' 1, G' 2, G' 3][j.1]'(by simp)) := by fin_cases j <;> exact he2
              exact p9_cycles_edge_disjoint hp5'.2.2.1 (i := i.1) (j := j.1) (by simp) (by simp)
                (fun h => hij (Fin.ext h)) h1 h2
            have hB_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j) := fun i j hij =>
              Finset.disjoint_left.mpr fun w h1 h2 =>
                hG'd i j hij s(a', w) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h1).1) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h2).1)
            have hE_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (E i) (E j) := fun i j hij =>
              Finset.disjoint_left.mpr fun w h1 h2 =>
                hG'd i j hij s(d', w) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h1).1) (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp h2).1)
            have hE_le2 : ∀ i : Fin 4, (E i).card ≤ 2 := fun i =>
              le_trans (Finset.card_filter_le _ _) (le_of_eq (card_cycleNbrs (hG'v i).1 (hG'v i).2 (hmem' i).2.2.2))
            have hB_le2 : ∀ i : Fin 4, (B i).card ≤ 2 := fun i =>
              le_trans (Finset.card_filter_le _ _) (le_of_eq (card_cycleNbrs (hG'v i).1 (hG'v i).2 (hmem' i).1))
            have hE_pair_ge2 : ∀ i j : Fin 4, i ≠ j → 2 ≤ (E i ∪ E j).card := by
              intro i j hij
              obtain ⟨p, q, hip, hiq, hjp, hjq, hpq⟩ := p9_fin4_other_two hij
              rw [Finset.card_union_of_disjoint (hE_disj i j hij)]
              have hsum := hE6
              rw [Finset.card_biUnion (fun m _ n _ hmn => hE_disj m n hmn)] at hsum
              have h4 : ∑ m : Fin 4, (E m).card = (E i).card + (E j).card + (E p).card + (E q).card := by
                have hu : (Finset.univ : Finset (Fin 4)) = {i, j, p, q} :=
                  (Finset.eq_univ_of_card _ (by
                    rw [Finset.card_insert_of_notMem (by simp [hij, hip, hiq]),
                        Finset.card_insert_of_notMem (by simp [hjp, hjq]),
                        Finset.card_pair hpq]; simp)).symm
                rw [hu, Finset.sum_insert (by simp [hij, hip, hiq]), Finset.sum_insert (by simp [hjp, hjq]),
                  Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]; omega
              have hp2 := hE_le2 p; have hq2 := hE_le2 q; omega
            have hG'_out8 : ∀ (k : Fin 4) (P8 : List V), P8.length ≤ 8 → ∃ w ∈ G' k, w ∉ P8 := fun k P8 hP8 => by
              by_contra hall; push Not at hall
              have hc := Finset.card_le_card (fun w hw => List.mem_toFinset.mpr (hall w (List.mem_toFinset.mp hw)))
              rw [List.toFinset_card_of_nodup (hG'v k).2] at hc
              have hle := List.toFinset_card_le P8; have h13 := hlen13' k; omega
            -- Pick any `b1 ∈ B i`!
            have hB5' : 5 ≤ (Finset.univ.biUnion B).card := hB5
            obtain ⟨b1, hb1_u⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.biUnion B).card)
            rcases Finset.mem_biUnion.mp hb1_u with ⟨i, _, hb1_B⟩
            have hb1_e : s(a', b1) ∈ cycleSteps (G' i) := mem_cycleNbrs_iff.mp (Finset.mem_filter.mp hb1_B).1
            have hb1_off : b1 ∉ ([a', u', v', x', d'] : List V) := (Finset.mem_filter.mp hb1_B).2
            -- Case 1: `b1` misses some `G' j` with `(B j).Nonempty` -> two-cycle omission split + extend at `d'` -> 7-vertex path + `long_cycle_path_le7`!
            by_cases habs_b : ∃ j : Fin 4, (B j).Nonempty ∧ b1 ∉ G' j
            · obtain ⟨j, ⟨t, htB⟩, hb1_notj⟩ := habs_b
              have hij : i ≠ j := fun h => hb1_notj (h ▸ (mem_of_mem_cycleSteps hb1_e).2)
              obtain ⟨p, q, hip, hiq, hjp, hjq, hpq⟩ := p9_fin4_other_two hij
              have hEpq := hE_pair_ge2 p q hpq
              obtain ⟨e, he_u, het⟩ : ∃ e ∈ E p ∪ E q, e ≠ t := by
                have hpos : 0 < ((E p ∪ E q).erase t).card := by
                  by_cases hm : t ∈ E p ∪ E q
                  · rw [Finset.card_erase_of_mem hm]; omega
                  · rw [Finset.erase_eq_of_notMem hm]; omega
                obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
                exact ⟨e, (Finset.mem_erase.mp he).2, (Finset.mem_erase.mp he).1⟩
              have hfin7 : ∀ (jE jL : Fin 4), i ≠ jE → i ≠ jL → j ≠ jE → j ≠ jL → jE ≠ jL → e ∈ E jE →
                  PathCover (bag [a', u', v', x', d'] [G' 0, G' 1, G' 2, G' 3]) 5 := by
                intro jE jL hiE hiL hjE hjL hEL heE
                have hperm := p9_perm_four_of_fin4 (C := G') hij hiE hiL hjE hjL hEL
                rw [bag_perm hperm]
                refine p9_two_cycle_omission_split (patch_perm hp5' hperm) hb1_e hb1_notj
                  (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp htB).1) (Finset.mem_filter.mp htB).2 fun hp6 => ?_
                have hp6_rev : Patch [d', x', v', u', a', t] [G' jE, G' jL] := patch_reverse hp6
                have he_not6 : e ∉ ([d', x', v', u', a', t] : List V) := fun h => by
                  have heo := (Finset.mem_filter.mp heE).2
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h heo; tauto
                rw [← bag_reverse]
                refine p9_peel_from_head hp6_rev he_not6 (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp heE).1) fun hp7 => ?_
                exact long_cycle_path_le7 hp7 ⟨x', by simp, (hmem' jL).2.2.1⟩ (by simp) (hG'_out8 jL _ (by simp))
              rcases Finset.mem_union.mp he_u with hep | heq
              · exact hfin7 p q hip hiq hjp hjq hpq hep
              · exact hfin7 q p hiq hip hjq hjp hpq.symm heq
            · -- Case 2: `b1` lies on EVERY `G' j` with `(B j).Nonempty`!
              -- Find `(j, c1)` (`j ≠ i`, `c1 ∉ W5`, `c1 ≠ b1`, `s(b1, c1) ∈ G' j`) AND `(k, e1)` (`k ≠ i, j`, `e1 ∈ E k \ {b1, c1}`)!
              push Not at habs_b
              -- First show `∃ (c1 c2 : V) (j1 j2 : Fin 4)` with 2 distinct choices of `(j, c)` off `W5`!
              let Cset : Finset (V × Fin 4) :=
                (Finset.univ.erase i).biUnion fun j =>
                  ((cycleNbrs (G' j) b1).filter fun w => w ∉ ([a', u', v', x', d'] : List V) ∧ w ≠ b1).image fun w => (w, j)
              have hC_ge2 : 2 ≤ (Cset.image Prod.fst).card := by
                -- If `b1` is on all 4 cycles, `b1` has 6 distinct neighbours on the 3 cycles `≠ i`, excluding `a'`, so `>= 2` off `W5`!
                -- If `b1` misses some `G' l`, then `B l = ∅` (unique such `l`, since `∑ |B| >= 5` -> at most ONE `B l = ∅`!).
                -- On the other two cycles `j1, j2 ≠ i, l`, `b1` has 4 distinct neighbours avoiding `a'`, AND avoiding `u', x'`
                -- (because any outside neighbour of `u'` or `x'` off `[u', v', x']` lies on ALL 4 cycles including `G' l`, while `b1 ∉ G' l`!!),
                -- so only `v', d'` can obstruct them -> `>= 4 - 2 = 2` choices off `W5`!
                by_cases hb1_all : ∀ j : Fin 4, b1 ∈ G' j
                · have hdisj_3 : Set.PairwiseDisjoint (Finset.univ.erase i : Set (Fin 4)) (fun j => cycleNbrs (G' j) b1) :=
                    fun j1 _ j2 _ hj12 => Finset.disjoint_left.mpr fun w h1 h2 =>
                      hG'd j1 j2 hj12 s(b1, w) (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2)
                  have hcard6 : ((Finset.univ.erase i).biUnion fun j => cycleNbrs (G' j) b1).card = 6 := by
                    rw [Finset.card_biUnion hdisj_3]
                    trans ∑ _j ∈ Finset.univ.erase i, (2 : ℕ)
                    · refine Finset.sum_congr rfl fun j _ => card_cycleNbrs (hG'v j).1 (hG'v j).2 (hb1_all j)
                    · simp
                  have hdiff : ((Finset.univ.erase i).biUnion fun j => cycleNbrs (G' j) b1) \ ({u', v', x', d'} : Finset V) ⊆
                      Cset.image Prod.fst := by
                    intro w hw
                    obtain ⟨hwu, hw4⟩ := Finset.mem_sdiff.mp hw
                    rcases Finset.mem_biUnion.mp hwu with ⟨j, hjer, hwj⟩
                    have hji : j ≠ i := (Finset.mem_erase.mp hjer).1
                    have hwa' : w ≠ a' := fun h => hG'd i j hji.symm s(a', b1) hb1_e (by rw [Sym2.eq_swap]; exact h ▸ mem_cycleNbrs_iff.mp hwj)
                    have hwb1 : w ≠ b1 := fun h => not_mem_cycleNbrs_self_of_cycle (hG'v j).1 (hG'v j).2 (hb1_all j) (h ▸ hwj)
                    have hwW : w ∉ ([a', u', v', x', d'] : List V) := fun hm => by
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
                      rcases hm with rfl | rfl | rfl | rfl | rfl
                      · exact hwa' rfl
                      · exact hw4 (by simp)
                      · exact hw4 (by simp)
                      · exact hw4 (by simp)
                      · exact hw4 (by simp)
                    exact Finset.mem_image.mpr ⟨(w, j), Finset.mem_biUnion.mpr ⟨j, hjer,
                      Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwj, hwW, hwb1⟩, rfl⟩⟩, rfl⟩
                  have h4le : ({u', v', x', d'} : Finset V).card ≤ 4 := by
                    calc ({u', v', x', d'} : Finset V).card ≤ ({v', x', d'} : Finset V).card + 1 := Finset.card_insert_le _ _
                      _ ≤ ({x', d'} : Finset V).card + 1 + 1 := by linarith [Finset.card_insert_le v' ({x', d'} : Finset V)]
                      _ ≤ 2 + 1 + 1 := by linarith [Finset.card_le_two (a := x') (b := d')]
                      _ = 4 := rfl
                  have hc := Finset.card_le_card hdiff
                  have hs := Finset.le_card_sdiff ({u', v', x', d'} : Finset V) ((Finset.univ.erase i).biUnion fun j => cycleNbrs (G' j) b1)
                  omega
                · push Not at hb1_all
                  obtain ⟨l, hb1_notl⟩ := hb1_all
                  have hli : l ≠ i := fun h => hb1_notl (h ▸ (mem_of_mem_cycleSteps hb1_e).2)
                  obtain ⟨j1, j2, hlj1, hlj2, hij1, hij2, hj12⟩ := p9_fin4_other_two hli
                  have hBl0 : (B l).card = 0 := by
                    by_contra hpos
                    exact hb1_notl (habs_b l (Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)))
                  have hBj_ne : ∀ j ∈ ({j1, j2} : Finset (Fin 4)), (B j).Nonempty := by
                    intro j hj
                    apply Finset.card_pos.mp
                    by_contra h0; push Not at h0
                    have hj0 : (B j).card = 0 := Nat.eq_zero_of_le_zero h0
                    have hsum := hB5
                    rw [Finset.card_biUnion (fun p _ q _ hpq => hB_disj p q hpq)] at hsum
                    have h4 : ∑ m : Fin 4, (B m).card = (B i).card + (B l).card + (B j1).card + (B j2).card := by
                      have hu : (Finset.univ : Finset (Fin 4)) = {i, l, j1, j2} :=
                        (Finset.eq_univ_of_card _ (by
                          rw [Finset.card_insert_of_notMem (by simp [hli.symm, hij1, hij2]),
                              Finset.card_insert_of_notMem (by simp [hlj1, hlj2]),
                              Finset.card_pair hj12]; simp)).symm
                      rw [hu, Finset.sum_insert (by simp [hli.symm, hij1, hij2]), Finset.sum_insert (by simp [hlj1, hlj2]),
                        Finset.sum_insert (by simp [hj12]), Finset.sum_singleton]; omega
                    have hbi := hB_le2 i; have hbj1 := hB_le2 j1; have hbj2 := hB_le2 j2
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                    rcases hj with rfl | rfl <;> omega
                  have hb1_j1 : b1 ∈ G' j1 := habs_b j1 (hBj_ne j1 (by simp))
                  have hb1_j2 : b1 ∈ G' j2 := habs_b j2 (hBj_ne j2 (by simp))
                  have hcard4 : (cycleNbrs (G' j1) b1 ∪ cycleNbrs (G' j2) b1).card = 4 := by
                    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w h1 h2 =>
                      hG'd j1 j2 hj12 s(b1, w) (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2)),
                      card_cycleNbrs (hG'v j1).1 (hG'v j1).2 hb1_j1,
                      card_cycleNbrs (hG'v j2).1 (hG'v j2).2 hb1_j2]
                  have hb1_off3 : b1 ∉ ([u', v', x'] : List V) := fun h => hb1_off (by simp at h ⊢; tauto)
                  have hdiff : (cycleNbrs (G' j1) b1 ∪ cycleNbrs (G' j2) b1) \ ({v', d'} : Finset V) ⊆
                      Cset.image Prod.fst := by
                    intro w hw
                    obtain ⟨hwu, hw2⟩ := Finset.mem_sdiff.mp hw
                    have hpick : ∃ j ∈ ({j1, j2} : Finset (Fin 4)), w ∈ cycleNbrs (G' j) b1 := by
                      rcases Finset.mem_union.mp hwu with h1 | h2
                      · exact ⟨j1, by simp, h1⟩
                      · exact ⟨j2, by simp, h2⟩
                    obtain ⟨j, hj12m, hwj⟩ := hpick
                    have hji : j ≠ i := by simp at hj12m; rcases hj12m with rfl | rfl; exact hij1.symm; exact hij2.symm
                    have hb1_j : b1 ∈ G' j := by simp at hj12m; rcases hj12m with rfl | rfl; exact hb1_j1; exact hb1_j2
                    have hwb1 : w ≠ b1 := fun h => not_mem_cycleNbrs_self_of_cycle (hG'v j).1 (hG'v j).2 hb1_j (h ▸ hwj)
                    have hwW : w ∉ ([a', u', v', x', d'] : List V) := fun hm => by
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
                      rcases hm with rfl | rfl | rfl | rfl | rfl
                      · exact hG'd i j hji.symm s(w, b1) hb1_e (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp hwj)
                      · exact hb1_notl (hall_u' j l b1 (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp hwj) hb1_off3)
                      · exact hw2 (by simp)
                      · exact hb1_notl (hall_x' j l b1 (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp hwj) hb1_off3)
                      · exact hw2 (by simp)
                    exact Finset.mem_image.mpr ⟨(w, j), Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
                      Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwj, hwW, hwb1⟩, rfl⟩⟩, rfl⟩
                  have hc := Finset.card_le_card hdiff
                  have hs := Finset.le_card_sdiff ({v', d'} : Finset V) (cycleNbrs (G' j1) b1 ∪ cycleNbrs (G' j2) b1)
                  have h2le : ({v', d'} : Finset V).card ≤ 2 := Finset.card_le_two
                  omega
              -- Now find `(c1, j)` in `Cset` AND `(e1, k)` (`k ≠ i, j`, `e1 ∈ E k \ {b1, c1}`)!
              have hex_good : ∃ (c1 : V) (j : Fin 4), j ≠ i ∧ c1 ∉ ([a', u', v', x', d'] : List V) ∧ c1 ≠ b1 ∧
                  s(b1, c1) ∈ cycleSteps (G' j) ∧ ∃ (k : Fin 4), k ≠ i ∧ k ≠ j ∧ ∃ e1 ∈ E k, e1 ≠ b1 ∧ e1 ≠ c1 := by
                by_contra hno; push Not at hno
                obtain ⟨c1, hc1, c2, hc2, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Cset.image Prod.fst).card)
                rcases Finset.mem_image.mp hc1 with ⟨⟨w1, j1⟩, hm1, rfl⟩
                rcases Finset.mem_image.mp hc2 with ⟨⟨w2, j2⟩, hm2, rfl⟩
                rcases Finset.mem_biUnion.mp hm1 with ⟨j1', hj1'er, hj1m⟩
                rcases Finset.mem_image.mp hj1m with ⟨w1', hw1'f, hp1⟩
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp1
                rcases Finset.mem_biUnion.mp hm2 with ⟨j2', hj2'er, hj2m⟩
                rcases Finset.mem_image.mp hj2m with ⟨w2', hw2'f, hp2⟩
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp2
                have hj1i : j1' ≠ i := (Finset.mem_erase.mp hj1'er).1
                have hj2i : j2' ≠ i := (Finset.mem_erase.mp hj2'er).1
                have h1f := Finset.mem_filter.mp hw1'f
                have h2f := Finset.mem_filter.mp hw2'f
                -- For `(w1', j1')`: the other two `E`-sets `E p1 ∪ E q1` have union `⊆ {b1, w1'}` AND card `>= 2` -> `E p1 ∪ E q1 = {b1, w1'}`!
                have hunion_eq : ∀ (w : V) (j : Fin 4), j ≠ i → w ∉ ([a', u', v', x', d'] : List V) → w ≠ b1 →
                    s(b1, w) ∈ cycleSteps (G' j) →
                    ∀ p q : Fin 4, i ≠ p → i ≠ q → j ≠ p → j ≠ q → p ≠ q →
                    E p ∪ E q = {b1, w} ∧ (E i).card = 2 ∧ (E j).card = 2 := by
                  intro w j hji hwW hwb hbw p q hip hiq hjp hjq hpq
                  have hsub : E p ∪ E q ⊆ {b1, w} := fun e he => by
                    rcases Finset.mem_union.mp he with hep | heq
                    · by_cases h1 : e = b1; simp [h1]; simp [hno w j hji hwW hwb hbw p hip.symm hjp.symm e hep h1]
                    · by_cases h1 : e = b1; simp [h1]; simp [hno w j hji hwW hwb hbw q hiq.symm hjq.symm e heq h1]
                  have heq_u : E p ∪ E q = {b1, w} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwb.symm]; exact hE_pair_ge2 p q hpq)
                  have hcard_pq : (E p).card + (E q).card = 2 := by
                    rw [← Finset.card_union_of_disjoint (hE_disj p q hpq), heq_u, Finset.card_pair hwb.symm]
                  have hsum := hE6
                  rw [Finset.card_biUnion (fun m _ n _ hmn => hE_disj m n hmn)] at hsum
                  have h4 : ∑ m : Fin 4, (E m).card = (E i).card + (E j).card + (E p).card + (E q).card := by
                    have hu : (Finset.univ : Finset (Fin 4)) = {i, j, p, q} :=
                      (Finset.eq_univ_of_card _ (by
                        rw [Finset.card_insert_of_notMem (by simp [hji.symm, hip, hiq]),
                            Finset.card_insert_of_notMem (by simp [hjp, hjq]),
                            Finset.card_pair hpq]; simp)).symm
                    rw [hu, Finset.sum_insert (by simp [hji.symm, hip, hiq]), Finset.sum_insert (by simp [hjp, hjq]),
                      Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]; omega
                  have hi2 := hE_le2 i; have hj2 := hE_le2 j
                  exact ⟨heq_u, by omega, by omega⟩
                obtain ⟨p1, q1, hip1, hiq1, hj1p1, hj1q1, hp1q1⟩ := p9_fin4_other_two hj1i.symm
                have hspec1 := hunion_eq w1' j1' hj1i h1f.2.1 h1f.2.2 (mem_cycleNbrs_iff.mp h1f.1) p1 q1 hip1 hiq1 hj1p1 hj1q1 hp1q1
                have hj12_ne : j1' ≠ j2' := by
                  intro hEq; subst hEq
                  have hspec2 := hunion_eq w2' j1' hj2i h2f.2.1 h2f.2.2 (mem_cycleNbrs_iff.mp h2f.1) p1 q1 hip1 hiq1 hj1p1 hj1q1 hp1q1
                  have hpair_eq : ({b1, w1'} : Finset V) = {b1, w2'} := hspec1.1.symm.trans hspec2.1
                  have hm : w1' ∈ ({b1, w2'} : Finset V) := hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w1')
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h | h; exact h1f.2.2 h; exact hc12 h
                -- Since `j1' ≠ j2'`, let `r4` be the 4th colour (`≠ i, j1', j2'`)!
                -- For `(w1', j1')`: `E j2' ∪ E r4 = {b1, w1'}`, and `|E j2'| = 2` (from `hspec2`), so `E j2' = {b1, w1'}` -> `b1 ∈ E j2'`!
                -- Symmetrically `E j1' = {b1, w2'}` -> `b1 ∈ E j1'`, contradicting `Disjoint (E j1') (E j2')`!!
                obtain ⟨r4, hir4, hj1r4, hj2r4⟩ : ∃ r4 : Fin 4, i ≠ r4 ∧ j1' ≠ r4 ∧ j2' ≠ r4 := by
                  obtain ⟨a1, a2, h1, h2, h3, h4, h5⟩ := p9_fin4_other_two hj12_ne
                  by_cases hi1 : i = a1
                  · exact ⟨a2, by rw [hi1]; exact h5, h2, h4⟩
                  · exact ⟨a1, hi1, h1, h3⟩
                have hs1 := hunion_eq w1' j1' hj1i h1f.2.1 h1f.2.2 (mem_cycleNbrs_iff.mp h1f.1) j2' r4 hj2i.symm hir4 hj12_ne hj1r4 hj2r4
                have hs2 := hunion_eq w2' j2' hj2i h2f.2.1 h2f.2.2 (mem_cycleNbrs_iff.mp h2f.1) j1' r4 hj1i.symm hir4 hj12_ne.symm hj2r4 hj1r4
                have hEj2_eq : E j2' = {b1, w1'} := Finset.eq_of_subset_of_card_le
                  (hs1.1 ▸ Finset.subset_union_left) (by rw [Finset.card_pair h1f.2.2.symm, hs2.2.2])
                have hEj1_eq : E j1' = {b1, w2'} := Finset.eq_of_subset_of_card_le
                  (hs2.1 ▸ Finset.subset_union_left) (by rw [Finset.card_pair h2f.2.2.symm, hs1.2.2])
                exact Finset.disjoint_left.mp (hE_disj j1' j2' hj12_ne)
                  (hEj1_eq ▸ Finset.mem_insert_self b1 _) (hEj2_eq ▸ Finset.mem_insert_self b1 _)
              obtain ⟨c1, j, hji, hc1W, hc1b1, hb1c1, k, hki, hkj, e1, he1E, he1b1, he1c1⟩ := hex_good
              -- Find the 4th colour `l` (`≠ i, j, k`)!
              obtain ⟨l, hil, hjl, hkl⟩ : ∃ l : Fin 4, i ≠ l ∧ j ≠ l ∧ k ≠ l := by
                obtain ⟨r1, r2, h1, h2, h3, h4, h5⟩ := p9_fin4_other_two hji.symm
                by_cases hk1 : k = r1
                · exact ⟨r2, h2, h4, by rw [hk1]; exact h5⟩
                · exact ⟨r1, h1, h3, hk1⟩
              -- Open `G' i` at `a'-b1`, `G' j` at `b1-c1`, leaving `[c1, b1, a', u', v', x', d']` + `[G' k, G' l]`!
              have hperm := p9_perm_four_of_fin4 (C := G') hji.symm hki.symm hil hkj.symm hjl hkl
              rw [bag_perm hperm]
              refine p9_two_step_peel_head (patch_perm hp5' hperm) hb1_off hc1W hc1b1 hb1_e hb1c1 fun hp7 => ?_
              -- Now `[c1, b1, a', u', v', x', d']` + `[G' k, G' l]`: try opening `G' k` at `s(d', e1)` first!
              have hp7_rev : Patch [d', x', v', u', a', b1, c1] [G' k, G' l] := patch_reverse hp7
              have he1_not7 : e1 ∉ ([d', x', v', u', a', b1, c1] : List V) := fun h => by
                have heo := (Finset.mem_filter.mp he1E).2
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at h heo; tauto
              -- Check `long_cycle_8_or_E` on `[c1, b1, a', u', v', x', d', e1]` + `[G' l]`!
              -- Build `Patch [c1, b1, a', u', v', x', d', e1] [G' l]` indirectly via `p9_peel_from_head`!
              -- Actually check directly whether `s(c1, u') ∈ cycleSteps (G' l) ∧ ∃ e', e' ∉ [c1, b1, a', u', v', x', d', e1] ∧ s(d', e') ∈ cycleSteps (G' l)`!
              by_cases hE_hit : s(c1, u') ∈ cycleSteps (G' l) ∧
                  ∃ e' : V, e' ∉ ([c1, b1, a', u', v', x', d', e1] : List V) ∧ s(d', e') ∈ cycleSteps (G' l)
              · -- Swap! Open `G' l` on `s(d', e')` instead of `G' k`, leaving `[c1, b1, a', u', v', x', d', e']` + `[G' k]`!
                obtain ⟨hc1u_l, e', he'_not8, hde'_l⟩ := hE_hit
                have hperm_lk : ([G' k, G' l] : List (List V)).Perm [G' l, G' k] := List.Perm.swap _ _ _
                have hp7_rev_lk : Patch [d', x', v', u', a', b1, c1] [G' l, G' k] := patch_perm hp7_rev hperm_lk
                have he'_not7 : e' ∉ ([d', x', v', u', a', b1, c1] : List V) := fun h => by
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
                  exact he'_not8 (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; tauto)
                rw [← bag_reverse, bag_perm hperm_lk]
                refine p9_peel_from_head hp7_rev_lk he'_not7 hde'_l fun hp8_rev => ?_
                have hp8 : Patch [c1, b1, a', u', v', x', d', e'] [G' k] := patch_reverse hp8_rev
                rw [← bag_reverse]
                rcases long_cycle_8_or_E hp8 ⟨x', by simp, (hmem' k).2.2.1⟩ (hG'_out8 k _ (by simp)) with hcov | ⟨hc1u_k, _⟩
                · exact hcov
                · exact (hG'd l k hkl.symm s(c1, u') hc1u_l hc1u_k).elim
              · -- Open `G' k` at `s(d', e1)`: `long_cycle_8_or_E` CANNOT hit `(E)` by `hE_hit`!
                rw [← bag_reverse]
                refine p9_peel_from_head hp7_rev he1_not7 (mem_cycleNbrs_iff.mp (Finset.mem_filter.mp he1E).1) fun hp8_rev => ?_
                have hp8 : Patch [c1, b1, a', u', v', x', d', e1] [G' l] := patch_reverse hp8_rev
                rw [← bag_reverse]
                rcases long_cycle_8_or_E hp8 ⟨x', by simp, (hmem' l).2.2.1⟩ (hG'_out8 l _ (by simp)) with hcov | hhit
                · exact hcov
                · exact (hE_hit hhit).elim
          -- Compute `∑ |B_orig| >= 6` and `∑ |E_orig| >= 5`, then apply `hfinish_5_4` (reversing if `∑ |E_orig| < 6`)!
          let B0 : Fin 4 → Finset V := fun i => (cycleNbrs (G i) a).filter fun w => w ∉ ([a, u, v, x, d] : List V)
          let E0 : Fin 4 → Finset V := fun i => (cycleNbrs (G i) d).filter fun w => w ∉ ([a, u, v, x, d] : List V)
          have hB0_ge6 : 6 ≤ (Finset.univ.biUnion B0).card := by
            have htot8 : (Finset.univ.biUnion fun i : Fin 4 => cycleNbrs (G i) a).card = 8 := by
              rw [Finset.card_biUnion (fun p _ q _ hpq => Finset.disjoint_left.mpr fun w h1 h2 =>
                hG_disj p q hpq s(a, w) (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2))]
              trans ∑ _i : Fin 4, (2 : ℕ)
              · refine Finset.sum_congr rfl fun i _ => card_cycleNbrs (hG_val i).1 (hG_val i).2 (ha_G i)
              · simp
            have hdiff : (Finset.univ.biUnion fun i : Fin 4 => cycleNbrs (G i) a) \ ({v, d} : Finset V) ⊆
                Finset.univ.biUnion B0 := fun w hw => by
              obtain ⟨hwu, hw2⟩ := Finset.mem_sdiff.mp hw
              rcases Finset.mem_biUnion.mp hwu with ⟨i, _, hwi⟩
              refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hwi, fun hwW => ?_⟩⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hwW
              rcases hwW with rfl | rfl | rfl | rfl | rfl
              · exact not_mem_cycleNbrs_self_of_cycle (hG_val i).1 (hG_val i).2 (ha_G i) hwi
              · exact p9_patch_no_path_edge_in_mem hp5 (by fin_cases i <;> simp [G]) (by simp [steps]) (mem_cycleNbrs_iff.mp hwi)
              · exact hw2 (by simp)
              · exact hno_ax_G i (mem_cycleNbrs_iff.mp hwi)
              · exact hw2 (by simp)
            have hc := Finset.card_le_card hdiff
            have hs := Finset.le_card_sdiff ({v, d} : Finset V) (Finset.univ.biUnion fun i : Fin 4 => cycleNbrs (G i) a)
            have h2le : ({v, d} : Finset V).card ≤ 2 := Finset.card_le_two
            omega
          have hE0_ge5 : 5 ≤ (Finset.univ.biUnion E0).card := by
            have htot8 : (Finset.univ.biUnion fun i : Fin 4 => cycleNbrs (G i) d).card = 8 := by
              rw [Finset.card_biUnion (fun p _ q _ hpq => Finset.disjoint_left.mpr fun w h1 h2 =>
                hG_disj p q hpq s(d, w) (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2))]
              trans ∑ _i : Fin 4, (2 : ℕ)
              · refine Finset.sum_congr rfl fun i _ => card_cycleNbrs (hG_val i).1 (hG_val i).2 (hd_G i)
              · simp
            have hdiff : (Finset.univ.biUnion fun i : Fin 4 => cycleNbrs (G i) d) \ ({a, u, v} : Finset V) ⊆
                Finset.univ.biUnion E0 := fun w hw => by
              obtain ⟨hwu, hw3⟩ := Finset.mem_sdiff.mp hw
              rcases Finset.mem_biUnion.mp hwu with ⟨i, _, hwi⟩
              refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hwi, fun hwW => ?_⟩⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hwW
              rcases hwW with rfl | rfl | rfl | rfl | rfl
              · exact hw3 (by simp)
              · exact hw3 (by simp)
              · exact hw3 (by simp)
              · exact p9_patch_no_path_edge_in_mem hp5 (S := G i) (by fin_cases i <;> simp [G]) (e := s(w, d)) (by simp [steps]) (by rw [Sym2.eq_swap]; exact mem_cycleNbrs_iff.mp hwi)
              · exact not_mem_cycleNbrs_self_of_cycle (hG_val i).1 (hG_val i).2 (hd_G i) hwi
            have hc := Finset.card_le_card hdiff
            have hs := Finset.le_card_sdiff ({a, u, v} : Finset V) (Finset.univ.biUnion fun i : Fin 4 => cycleNbrs (G i) d)
            have h3le : ({a, u, v} : Finset V).card ≤ 3 := by
              calc ({a, u, v} : Finset V).card ≤ ({u, v} : Finset V).card + 1 := Finset.card_insert_le _ _
                _ ≤ 2 + 1 := by linarith [Finset.card_le_two (a := u) (b := v)]
                _ = 3 := rfl
            omega
          have hall_u_G : ∀ i j : Fin 4, ∀ w, s(u, w) ∈ cycleSteps (G i) → w ∉ ([u, v, x] : List V) → w ∈ G j := fun i j w hw hwo =>
            habs_u (G i) (hG_mem i) (G j) (hG_mem j) w hw hwo
          have hall_x_G : ∀ i j : Fin 4, ∀ w, s(x, w) ∈ cycleSteps (G i) → w ∉ ([u, v, x] : List V) → w ∈ G j := fun i j w hw hwo =>
            habs_x (G i) (hG_mem i) (G j) (hG_mem j) w hw hwo
          -- Reverse `[a, u, v, x, d]` to `[d, x, v, u, a]` so the right end `a` has `>= 6` outside choices (`B0`) and the left end `d` has `>= 5` (`E0`)!
          have hp5_r : Patch [d, x, v, u, a] [G 0, G 1, G 2, G 3] := patch_reverse hp5
          have hB0_eq : (Finset.univ.biUnion fun i : Fin 4 => (cycleNbrs (G i) a).filter fun w => w ∉ ([d, x, v, u, a] : List V)) =
              Finset.univ.biUnion B0 := by
            ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B0, Finset.mem_filter,
              List.mem_cons, List.mem_nil_iff, or_false]; constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h1, by tauto⟩
          have hE0_eq : (Finset.univ.biUnion fun i : Fin 4 => (cycleNbrs (G i) d).filter fun w => w ∉ ([d, x, v, u, a] : List V)) =
              Finset.univ.biUnion E0 := by
            ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E0, Finset.mem_filter,
              List.mem_cons, List.mem_nil_iff, or_false]; constructor <;> rintro ⟨i, h1, h2⟩ <;> exact ⟨i, h1, by tauto⟩
          rw [← bag_reverse]
          exact hfinish_5_4 hp5_r (fun i => ⟨hd_G i, hx_G i, hu_G i, ha_G i⟩) hG_len13
            (fun i j w hw hwo => hall_x_G i j w hw (fun h => hwo (by simp at h ⊢; tauto)))
            (fun i j w hw hwo => hall_u_G i j w hw (fun h => hwo (by simp at h ⊢; tauto)))
            (by rw [hE0_eq]; exact hE0_ge5) (by rw [hB0_eq]; exact hB0_ge6)
        | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
  · -- Some cycle `S ∈ C` misses `u`: first-contact cut reduces to `path3_five_cycles` or `five_edge`!
    push Not at hu_all
    obtain ⟨S, hS_in, hu_notS⟩ := hu_all
    obtain ⟨C1, hperm1, hC1len⟩ := extract_cycle hS_in
    have hC1_5 : C1.length = 5 := by omega
    have hpatch' : Patch [u, v, x] (S :: C1) := patch_perm hpatch hperm1
    have hS := hpatch'.2.2.1.1 S List.mem_cons_self
    have hcom1 : Common x C1 := fun c hc => hcom c (hperm1.mem_iff.mpr (List.mem_cons_of_mem S hc))
    rw [bag_perm hperm1]
    by_cases hvS : v ∈ S
    · have hno_vx : s(v, x) ∉ cycleSteps S := p9_patch_no_path_edge_in_head hpatch' (by simp [steps])
      obtain ⟨y, _, hyS, _, _, hyv, _, hynbr⟩ := cycle_two_nbrs hS.1 hS.2 hvS
      have hvy : s(v, y) ∈ cycleSteps S := (hynbr y).mpr (Or.inl rfl)
      have hyW : y ∉ ([u, v, x] : List V) := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨fun h => hu_notS (h ▸ hyS), hyv, fun h => hno_vx (h ▸ hvy)⟩
      refine p9_omission_from_missing_head hpatch' hu_notS hyW hvy fun hp3 => ?_
      exact path3_five_cycles hp3 hcom1 hC1_5
    · obtain ⟨y, _, hyS, _, _, hyx, _, hynbr⟩ := cycle_two_nbrs hS.1 hS.2 (hcom S hS_in)
      have hxy : s(x, y) ∈ cycleSteps S := (hynbr y).mpr (Or.inl rfl)
      have hyW : y ∉ ([u, v, x] : List V) := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨fun h => hu_notS (h ▸ hyS), fun h => hvS (h ▸ hyS), hyx⟩
      obtain ⟨o, holen, hond, hom, ⟨hone, hohd, _⟩, hobag⟩ := open_cycle_at_edge hS.1 hS.2 hxy
      have hu_noto : u ∉ o := fun h => hu_notS ((hom u).mp h)
      have hv_noto : v ∉ o := fun h => hvS ((hom v).mp h)
      have hsteps_uvo : steps (u :: v :: o) = s(u, v) :: s(v, x) :: steps o := by
        cases o with
        | nil => exact (hone rfl).elim
        | cons a t => have hax : a = x := by simpa using hohd
                      subst hax; rfl
      have hbag_eq : ↑(steps (u :: v :: o)) + bag [y, x] C1 = bag [u, v, x] (S :: C1) := by
        simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, hsteps_uvo,
          steps_cons_cons, ← Multiset.cons_coe, hobag, Sym2.eq_swap (a := y) (b := x)]
        simp only [Multiset.cons_add, Multiset.add_cons]; ac_rfl
      have hp2 : Patch [y, x] C1 := by
        refine ⟨by simp, by simp [hyx], p9_cyclePatch_tail hpatch'.2.2.1, ?_⟩
        have hnd := hpatch'.2.2.2; change (bag [u, v, x] (S :: C1)).Nodup at hnd
        rw [← hbag_eq] at hnd; exact (Multiset.nodup_add.mp hnd).2.1
      rw [← hbag_eq]
      exact pathCover_cons (by simp only [List.length_cons]; omega)
        (List.nodup_cons.mpr ⟨by simp [huv, hu_noto], List.nodup_cons.mpr ⟨hv_noto, hond⟩⟩)
        (five_edge hp2 hcom1 hC1_5)

/-- **Edge and Seven Cycles (`MANUSCRIPT.md` Part III):**
    An edge `[u, x]` and 7 edge-disjoint cycles through `x` decompose into at most `8` paths. -/
theorem edge_seven_cycles [Fintype V] {u x : V} {C : List (List V)}
    (hpatch : Patch [u, x] C) (hcom : Common x C) (hlen : C.length = 7) :
    PathCover (bag [u, x] C) 8 := by
  by_cases hu_all : ∀ S ∈ C, u ∈ S
  · cases C with
    | nil => simp at hlen
    | cons S1 C1 =>
      have hC1len : C1.length = 6 := by simp at hlen; omega
      have hS1 := hpatch.2.2.1.1 S1 List.mem_cons_self
      have hno_ux : s(u, x) ∉ cycleSteps S1 := p9_patch_no_path_edge_in_head hpatch (by simp [steps])
      obtain ⟨v, _, _, _, _, hvu, _, hvnbr⟩ := cycle_two_nbrs hS1.1 hS1.2 (hu_all S1 List.mem_cons_self)
      have huv : s(u, v) ∈ cycleSteps S1 := (hvnbr v).mpr (Or.inl rfl)
      have hv_not : v ∉ ([u, x] : List V) := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
        exact ⟨hvu, fun h => hno_ux (h ▸ huv)⟩
      refine p9_peel_from_head hpatch hv_not huv fun hp3 => ?_
      exact path3_six_cycles hp3 (fun c hc => hcom c (List.mem_cons_of_mem S1 hc)) hC1len
  · push Not at hu_all
    obtain ⟨S1, hS1_in, hu_notS1⟩ := hu_all
    obtain ⟨C1, hperm1, hC1len⟩ := extract_cycle hS1_in
    have hC1_6 : C1.length = 6 := by omega
    have hpatch' : Patch [u, x] (S1 :: C1) := patch_perm hpatch hperm1
    have hS1 := hpatch'.2.2.1.1 S1 List.mem_cons_self
    obtain ⟨y, _, hyS1, _, _, hyx, _, hynbr⟩ := cycle_two_nbrs hS1.1 hS1.2 (hcom S1 hS1_in)
    have hxy : s(x, y) ∈ cycleSteps S1 := (hynbr y).mpr (Or.inl rfl)
    have hy_not : y ∉ ([u, x] : List V) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
      exact ⟨fun h => hu_notS1 (h ▸ hyS1), hyx⟩
    rw [bag_perm hperm1]
    refine p9_omission_from_missing_head hpatch' hu_notS1 hy_not hxy fun hp2 => ?_
    exact edge_six_cycles hp2 (fun c hc => hcom c (hperm1.mem_iff.mpr (List.mem_cons_of_mem S1 hc))) hC1_6

end FourCyclesAndSixCycles

/-! ## Section 3: Nine-Color Equal-Set Rainbow Theorem, Packet of Nine, 9-Batching, and Star Lift -/

section PacketNine

variable {V : Type*} [Fintype V]

/-! ### Local Right-End Posa Rotation Toolkit for `m = 9` Spanning Cycles -/

omit [Fintype V] in
private lemma p9_steps_cons_ne {p : List V} (hp : p ≠ []) (x : V) :
    steps (x :: p) = s(x, p.head hp) :: steps p := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons a t => rfl

private lemma p9_forall₂_append {α β : Type*} {R : α → β → Prop} {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact List.Forall₂.cons hr ih

private lemma p9_forall₂_reverse {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) : List.Forall₂ R a.reverse b.reverse := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hr _ ih => simpa using p9_forall₂_append ih (List.Forall₂.cons hr List.Forall₂.nil)

private lemma p9_forall₂_split_append_cons {α β : Type*} {R : α → β → Prop} {a1 a2 : List α} {x : α} {b : List β}
    (h : List.Forall₂ R (a1 ++ x :: a2) b) :
    ∃ (b1 : List β) (y : β) (b2 : List β),
      b = b1 ++ y :: b2 ∧ b1.length = a1.length ∧
      List.Forall₂ R a1 b1 ∧ R x y ∧ List.Forall₂ R a2 b2 := by
  induction a1 generalizing b with
  | nil =>
    cases h with
    | cons hxy hrest => exact ⟨[], _, _, rfl, rfl, List.Forall₂.nil, hxy, hrest⟩
  | cons a t ih =>
    cases h with
    | cons h1 hrest =>
      obtain ⟨b1, y, b2, rfl, hlen, hf1, hxy, hf2⟩ := ih hrest
      exact ⟨_ :: b1, y, b2, rfl, by simp [hlen], List.Forall₂.cons h1 hf1, hxy, hf2⟩

private lemma p9_append_cons_eq_of_nodup {α : Type*} {A1 B1 A2 B2 : List α} {x : α}
    (hnd : (A1 ++ x :: B1).Nodup) (heq : A1 ++ x :: B1 = A2 ++ x :: B2) :
    A1 = A2 ∧ B1 = B2 := by
  induction A1 generalizing A2 with
  | nil =>
    cases A2 with
    | nil => exact ⟨rfl, (List.cons.inj heq).2⟩
    | cons a t =>
      simp only [List.nil_append, List.cons_append] at heq
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      have hx_not := (List.nodup_cons.mp hnd).1
      exact (hx_not (htail ▸ by simp)).elim
  | cons a t ih =>
    cases A2 with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      obtain ⟨rfl, _⟩ := List.cons.inj heq
      have hx_not := (List.nodup_cons.mp hnd).1
      exact (hx_not (by simp)).elim
    | cons a' t' =>
      simp only [List.cons_append] at heq
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      obtain ⟨hteq, hBeq⟩ := ih (List.nodup_cons.mp hnd).2 htail
      exact ⟨congrArg (a :: ·) hteq, hBeq⟩

private lemma p9_split_at_two_nonlast {α : Type*} {p : List α} (_hnd : p.Nodup) (hp : p ≠ [])
    {u1 u2 : α} (hu1 : u1 ∈ p) (hu2 : u2 ∈ p) (hu12 : u1 ≠ u2)
    (hu1_nl : u1 ≠ p.getLast hp) (hu2_nl : u2 ≠ p.getLast hp) :
    ∃ (a b y2 : α) (P1 P2 P3 : List α),
      ((a = u1 ∧ b = u2) ∨ (a = u2 ∧ b = u1)) ∧
      p = P1 ++ a :: (P2 ++ b :: y2 :: P3) := by
  obtain ⟨L1, R1, hpeq1⟩ := List.append_of_mem hu1
  have hu2_split : u2 ∈ L1 ∨ u2 ∈ R1 := by
    have hm : u2 ∈ L1 ++ u1 :: R1 := hpeq1 ▸ hu2
    rcases List.mem_append.mp hm with h | h
    · exact Or.inl h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact (hu12 rfl).elim
      · exact Or.inr h'
  rcases hu2_split with hu2L | hu2R
  · obtain ⟨A, B, hL1eq⟩ := List.append_of_mem hu2L
    have hR1ne : R1 ≠ [] := by
      intro h0; subst h0; apply hu1_nl
      have h1 : p.getLast hp = (L1 ++ [u1]).getLast (by simp) := by congr 1
      rw [h1, List.getLast_append_singleton]
    cases hR1 : R1 with
    | nil => exact (hR1ne hR1).elim
    | cons y2 P3 =>
      refine ⟨u2, u1, y2, A, B, P3, Or.inr ⟨rfl, rfl⟩, ?_⟩
      rw [hpeq1, hL1eq, hR1]; simp [List.append_assoc]
  · obtain ⟨B, C', hR1eq⟩ := List.append_of_mem hu2R
    have hC'ne : C' ≠ [] := by
      intro h0; subst h0; apply hu2_nl
      have hpeq2 : p = (L1 ++ u1 :: B) ++ [u2] := by rw [hpeq1, hR1eq]; simp [List.append_assoc]
      have h1 : p.getLast hp = ((L1 ++ u1 :: B) ++ [u2]).getLast (by simp) := by congr 1
      rw [h1, List.getLast_append_singleton]
    cases hC' : C' with
    | nil => exact (hC'ne hC').elim
    | cons y2 P3 =>
      refine ⟨u1, u2, y2, L1, B, P3, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rw [hpeq1, hR1eq, hC']

omit [Fintype V] in
private lemma p9_span_edge_disjoint {S : Finset V} {m : ℕ} {C : Fin m → List V}
    (hC : SpanningCycles S C) {i j : Fin m} (hij : i ≠ j) {e : Sym2 V}
    (hei : e ∈ cycleSteps (C i)) : e ∉ cycleSteps (C j) := by
  have hcp : CyclePatch (List.ofFn C) :=
    ⟨fun c hc => by obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc; exact ⟨(hC.1 k).1, (hC.1 k).2.1⟩, hC.2⟩
  have := p9_cycles_edge_disjoint hcp (i := i.1) (j := j.1)
    (by simp) (by simp) (fun h => hij (Fin.ext h)) (by simpa using hei)
  simpa using this

omit [Fintype V] in
private lemma p9_span_card_ge {S : Finset V} {m : ℕ} (hm1 : 1 ≤ m) {C : Fin m → List V}
    (hC : SpanningCycles S C) : 2 * m + 1 ≤ S.card := by
  have hSne : S.Nonempty := by
    let c0 := C ⟨0, by omega⟩
    have hc0 : 3 ≤ c0.length := (hC.1 ⟨0, by omega⟩).1
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (by omega : 0 < c0.length)
    exact ⟨v, ((hC.1 ⟨0, by omega⟩).2.2 v).mp hv⟩
  obtain ⟨v0, hv0S⟩ := hSne
  have hsub : (Finset.univ.biUnion fun i : Fin m => cycleNbrs (C i) v0) ⊆ S.erase v0 := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨i, _, hwi⟩
    have hv0i : v0 ∈ C i := ((hC.1 i).2.2 v0).mpr hv0S
    have hne : w ≠ v0 := fun h => not_mem_cycleNbrs_self_of_cycle (hC.1 i).1 (hC.1 i).2.1 hv0i (h ▸ hwi)
    have hwS : w ∈ S := ((hC.1 i).2.2 w).mp (mem_of_mem_cycleSteps (mem_cycleNbrs_iff.mp hwi)).2
    exact Finset.mem_erase.mpr ⟨hne, hwS⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) (fun i => cycleNbrs (C i) v0) :=
    fun i _ j _ hij => Finset.disjoint_left.mpr fun w h1 h2 =>
      p9_span_edge_disjoint hC hij (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem hv0S] at hc
  have hsum : ∑ i : Fin m, (cycleNbrs (C i) v0).card = 2 * m := by
    trans ∑ _i : Fin m, (2 : ℕ)
    · refine Finset.sum_congr rfl fun i _ => card_cycleNbrs (hC.1 i).1 (hC.1 i).2.1 (((hC.1 i).2.2 v0).mpr hv0S)
    · simp; omega
  rw [hsum] at hc; omega

omit [Fintype V] in
private lemma p9_cycle_no_triangle {S : Finset V} {m : ℕ} {C : Fin m → List V}
    (hC : SpanningCycles S C) (hS3 : 3 < S.card) (k : Fin m)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : s(x, y) ∈ cycleSteps (C k)) (h2 : s(x, z) ∈ cycleSteps (C k))
    (h3 : s(y, z) ∈ cycleSteps (C k)) : False := by
  have hcl : ∀ u ∈ C k, u ∈ ([x, y, z] : List V) → ∀ w, s(u, w) ∈ cycleSteps (C k) →
      w ∈ ([x, y, z] : List V) := by
    intro u huC hu3 w huw
    have htwo : ∀ (a : V) {p q : V}, a ∈ C k → p ≠ q →
        s(a, p) ∈ cycleSteps (C k) → s(a, q) ∈ cycleSteps (C k) →
        s(a, w) ∈ cycleSteps (C k) → w = p ∨ w = q := fun a p q haC hpq hap haq haw => by
      obtain ⟨z1, z2, _, _, hz12, _, _, hznbr⟩ := cycle_two_nbrs (hC.1 k).1 (hC.1 k).2.1 haC
      have hp' := (hznbr p).mp hap; have hq' := (hznbr q).mp haq; have hw' := (hznbr w).mp haw
      rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl <;> tauto
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu3 ⊢
    rcases hu3 with rfl | rfl | rfl
    · rcases htwo u huC hyz h1 h2 huw with rfl | rfl <;> tauto
    · rcases htwo u huC hxz (by rwa [Sym2.eq_swap]) h3 huw with rfl | rfl <;> tauto
    · rcases htwo u huC hxy (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) huw with rfl | rfl <;> tauto
  have hall := cycle_closed_subset (hC.1 k).1 (hC.1 k).2.1 (· ∈ ([x, y, z] : List V))
    ⟨x, (mem_of_mem_cycleSteps h1).1, by simp⟩ hcl
  have hsub : S ⊆ ([x, y, z] : List V).toFinset := fun w hw =>
    List.mem_toFinset.mpr (hall w (((hC.1 k).2.2 w).mpr hw))
  have hc := Finset.card_le_card hsub
  have hle := List.toFinset_card_le [x, y, z]; simp only [List.length_cons, List.length_nil] at hle; omega

omit [Fintype V] in
private lemma p9_posa_rotate {m : ℕ} {C : Fin m → List V}
    {P1 P2 : List V} {a b : V} {L1 L2 : List (Fin m)} {I M : Fin m}
    (hR : Rainbow C (P1 ++ a :: b :: P2) (L1 ++ I :: L2))
    (hL1 : L1.length = P1.length) (hM : M ∉ L1 ++ I :: L2)
    (hpne : P1 ++ a :: b :: P2 ≠ [])
    (hedge : s((P1 ++ a :: b :: P2).getLast hpne, a) ∈ cycleSteps (C M)) :
    let q := P1 ++ a :: (b :: P2).reverse
    let L' := L1 ++ M :: L2.reverse
    Rainbow C q L' ∧ q.Perm (P1 ++ a :: b :: P2) ∧
    (∃ hq : q ≠ [], q.head hq = (P1 ++ a :: b :: P2).head hpne ∧ q.getLast hq = b) ∧
    I ∉ L' := by
  have hst_orig : steps (P1 ++ a :: b :: P2) = steps (P1 ++ [a]) ++ s(a, b) :: steps (b :: P2) := by
    have h1 := p9_steps_append_of_end (p := P1 ++ [a]) (q := a :: b :: P2) (v := a) (by simp) (by simp)
      (by simp) rfl
    rw [show P1 ++ a :: b :: P2 = (P1 ++ [a]) ++ (a :: b :: P2).tail by simp [List.append_assoc], h1, steps_cons_cons]
  obtain ⟨L1', I', L2', hLeq, hL1'len, hF1, hI'_e, hF2⟩ :=
    p9_forall₂_split_append_cons (hst_orig ▸ hR.2.2)
  have hL1'_eq_P1 : L1'.length = P1.length := by
    rw [hL1'len, steps_length, List.length_append, List.length_singleton]; omega
  obtain ⟨rfl, htail⟩ := List.append_inj hLeq (hL1.trans hL1'_eq_P1.symm)
  obtain ⟨rfl, rfl⟩ := List.cons.inj htail
  let z := (P1 ++ a :: b :: P2).getLast hpne
  have hz_eq : (b :: P2).getLast (List.cons_ne_nil b P2) = z := by
    simp only [z]
    rw [List.getLast_append_of_ne_nil hpne (List.cons_ne_nil a (b :: P2)),
      List.getLast_cons (List.cons_ne_nil b P2)]
  have hrev_hd : (b :: P2).reverse.head (by simp) = z := by
    rw [List.head_reverse]; exact hz_eq
  have hst_new : steps (P1 ++ a :: (b :: P2).reverse) =
      steps (P1 ++ [a]) ++ s(a, z) :: (steps (b :: P2)).reverse := by
    have h1 := p9_steps_append_of_end (p := P1 ++ [a]) (q := a :: (b :: P2).reverse) (v := a) (by simp) (by simp)
      (by simp) rfl
    rw [show P1 ++ a :: (b :: P2).reverse = (P1 ++ [a]) ++ (a :: (b :: P2).reverse).tail by simp [List.append_assoc],
      h1, p9_steps_cons_ne (by simp), hrev_hd, steps_reverse]
  have hq_perm : (P1 ++ a :: (b :: P2).reverse).Perm (P1 ++ a :: b :: P2) :=
    List.Perm.append_left P1 (List.Perm.cons a (List.reverse_perm _))
  have hL'_nd : (L1 ++ M :: L2.reverse).Nodup := by
    have hnd := hR.2.1
    rw [List.nodup_append] at hnd ⊢
    obtain ⟨h1, hI2, hdisj⟩ := hnd
    obtain ⟨hI_not2, h2⟩ := List.nodup_cons.mp hI2
    have hM1 : M ∉ L1 := fun h => hM (List.mem_append_left _ h)
    have hM2 : M ∉ L2 := fun h => hM (List.mem_append_right _ (List.mem_cons_of_mem I h))
    refine ⟨h1, List.nodup_cons.mpr ⟨by simpa using hM2, List.nodup_reverse.mpr h2⟩, fun x hx1 y hy2 hxy => ?_⟩
    subst hxy
    rcases List.mem_cons.mp hy2 with rfl | hyr
    · exact hM1 hx1
    · exact hdisj x hx1 x (List.mem_cons_of_mem I (List.mem_reverse.mp hyr)) rfl
  have hF_new : List.Forall₂ (fun e i => e ∈ cycleSteps (C i))
      (steps (P1 ++ a :: (b :: P2).reverse)) (L1 ++ M :: L2.reverse) := by
    rw [hst_new]
    exact p9_forall₂_append hF1 (List.Forall₂.cons (by rw [Sym2.eq_swap]; exact hedge) (p9_forall₂_reverse hF2))
  have hq_ne : P1 ++ a :: (b :: P2).reverse ≠ [] := by simp
  have hq_hd : (P1 ++ a :: (b :: P2).reverse).head hq_ne = (P1 ++ a :: b :: P2).head hpne := by
    cases P1 with
    | nil => rfl
    | cons _ _ => rfl
  have hq_lst : (P1 ++ a :: (b :: P2).reverse).getLast hq_ne = b := by
    rw [List.getLast_append_of_ne_nil hq_ne (List.cons_ne_nil a _),
      List.getLast_cons (by simp), List.getLast_reverse]; rfl
  have hI_not : I ∉ L1 ++ M :: L2.reverse := by
    have hnd := hR.2.1
    rw [List.nodup_append] at hnd
    obtain ⟨_, hI2, hdisj⟩ := hnd
    obtain ⟨hI_not2, _⟩ := List.nodup_cons.mp hI2
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hdisj I h1 I List.mem_cons_self rfl
    · rcases List.mem_cons.mp h2 with rfl | hr
      · exact hM (by simp)
      · exact hI_not2 (List.mem_reverse.mp hr)
  exact ⟨⟨hq_perm.nodup_iff.mpr hR.1, hL'_nd, hF_new⟩, hq_perm, ⟨hq_ne, hq_hd, hq_lst⟩, hI_not⟩

/-- Inductive closure of right-end Posa rotations starting from a length-8 rainbow path `(p0, L0)`. -/
private inductive Reachable9 (C : Fin 9 → List V) (p0 : List V) (L0 : List (Fin 9)) :
    List V → List (Fin 9) → Prop where
  | base : Reachable9 C p0 L0 p0 L0
  | rot {P1 P2 : List V} {a b : V} {L1 L2 : List (Fin 9)} {I M : Fin 9}
      (hprev : Reachable9 C p0 L0 (P1 ++ a :: b :: P2) (L1 ++ I :: L2))
      (hL1 : L1.length = P1.length) (hM : M ∉ L1 ++ I :: L2)
      (hpne : P1 ++ a :: b :: P2 ≠ [])
      (hedge : s((P1 ++ a :: b :: P2).getLast hpne, a) ∈ cycleSteps (C M)) :
      Reachable9 C p0 L0 (P1 ++ a :: (b :: P2).reverse) (L1 ++ M :: L2.reverse)

omit [Fintype V] in
private lemma reachable9_props {C : Fin 9 → List V} {p0 : List V} {L0 : List (Fin 9)}
    (hR0 : Rainbow C p0 L0) (hp0_ne : p0 ≠ []) :
    ∀ {q L}, Reachable9 C p0 L0 q L →
      Rainbow C q L ∧ q.toFinset = p0.toFinset ∧ L.length = L0.length ∧
      ∃ hq : q ≠ [], q.head hq = p0.head hp0_ne := by
  intro q L hreach
  induction hreach with
  | base => exact ⟨hR0, rfl, rfl, hp0_ne, rfl⟩
  | rot hprev hL1 hM hpne hedge ih =>
    obtain ⟨hRq, hfin, hlen, hne, hhd⟩ := ih
    obtain ⟨hR', hperm', ⟨hq', hhd', _⟩, _⟩ := p9_posa_rotate hRq hL1 hM hpne hedge
    refine ⟨hR', ?_, by simp [← hlen], hq', hhd'.trans hhd⟩
    rw [← hfin]; ext w; simp only [List.mem_toFinset]; exact hperm'.mem_iff

set_option maxHeartbeats 1200000 in
/-- **Nine-Color Equal-Set Rainbow Theorem (`MANUSCRIPT.md` Part III):**
    Nine edge-disjoint spanning cycles on a finite vertex set `S` contain a rainbow path of length `9`. -/
theorem rainbow_m9 {S : Finset V} {C : Fin 9 → List V} (hC : SpanningCycles S C) :
    ∃ (p : List V) (labels : List (Fin 9)), Rainbow C p labels ∧ labels.length = 9 := by
  by_contra hno9
  push Not at hno9
  have hS19 : 19 ≤ S.card := p9_span_card_ge (by omega) hC
  -- Step 1: Restrict to the first 8 cycles and apply `rainbow_m8` to get a rainbow path `(p0, L0)` of length 8!
  let C8 : Fin 8 → List V := fun i => C i.castSucc
  have hC8 : SpanningCycles S C8 := by
    refine ⟨fun i => hC.1 i.castSucc, ?_⟩
    have hperm9 : (List.ofFn C).Perm (C ⟨8, by omega⟩ :: List.ofFn C8) := by
      have h1 : (List.finRange 9).Perm (⟨8, by omega⟩ :: (List.finRange 8).map Fin.castSucc) := by
        have hnd2 : (⟨8, by omega⟩ :: (List.finRange 8).map Fin.castSucc : List (Fin 9)).Nodup := by
          rw [List.nodup_cons]
          refine ⟨fun h => by rcases List.mem_map.mp h with ⟨i, _, hi⟩; have h1 : i.1 = 8 := congrArg Fin.val hi; have h2 : i.1 < 8 := i.2; omega,
            List.Nodup.map (fun _ _ h => Fin.castSucc_inj.mp h) (List.nodup_finRange 8)⟩
        rw [List.perm_iff_count]; intro x
        have hm2 : x ∈ (⟨8, by omega⟩ :: (List.finRange 8).map Fin.castSucc : List (Fin 9)) := by
          by_cases h8 : x.1 = 8
          · exact List.mem_cons.mpr (Or.inl (Fin.ext h8))
          · exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨⟨x.1, by have := x.2; omega⟩, List.mem_finRange _, Fin.ext rfl⟩))
        rw [le_antisymm (List.nodup_iff_count_le_one.mp (List.nodup_finRange 9) x) (List.count_pos_iff.mpr (List.mem_finRange x)),
            le_antisymm (List.nodup_iff_count_le_one.mp hnd2 x) (List.count_pos_iff.mpr hm2)]
      have hof9 : List.ofFn C = (List.finRange 9).map C := List.ofFn_eq_map
      have hof8 : List.ofFn C8 = ((List.finRange 8).map Fin.castSucc).map C := by
        rw [List.ofFn_eq_map, List.map_map]; rfl
      rw [hof9, hof8]; exact h1.map C
    have hnd9 := hC.2
    rw [cyclesBag_perm hperm9] at hnd9
    simp only [cyclesBag, List.flatMap_cons, ← Multiset.coe_add] at hnd9
    exact (Multiset.nodup_add.mp hnd9).2.1
  obtain ⟨p0, L8, hR8, hL8len⟩ := rainbow_m8 (by omega) (by omega) hC8
  let L0 : List (Fin 9) := L8.map Fin.castSucc
  have hR0 : Rainbow C p0 L0 :=
    ⟨hR8.1, List.Nodup.map (fun _ _ h => Fin.castSucc_inj.mp h) hR8.2.1,
     by rw [List.forall₂_map_right_iff]; exact hR8.2.2⟩
  have hL0len : L0.length = 8 := by simp [L0, hL8len]
  have hp0_len : p0.length = 9 := by
    have hst := hR0.2.2.length_eq; rw [steps_length, hL0len] at hst; omega
  have hp0_ne : p0 ≠ [] := by intro h0; rw [h0] at hp0_len; simp at hp0_len
  -- Global helper: given ANY length-8 rainbow path `(q0, K0)` on `U := q0.toFinset` (`v0 := q0.head`),
  -- prove its right-end reachable missed-colour set `F(q0, K0)` has cardinality EXACTLY `4`,
  -- AND therefore its union of `v0`-neighbours equals `U.erase v0`, AND there is a rainbow 9-cycle on `U`!
  have hfree4_of_len8 : ∀ (q0 : List V) (K0 : List (Fin 9)),
      Rainbow C q0 K0 → K0.length = 8 →
      ∃ hq0 : q0 ≠ [],
        let v0 := q0.head hq0
        let U := q0.toFinset
        let F : Finset (Fin 9) := Finset.univ.filter fun c => ∃ q L, Reachable9 C q0 K0 q L ∧ c ∉ L
        F.card = 4 ∧
        (F.biUnion fun c => cycleNbrs (C c) v0) = U.erase v0 ∧
        (∀ c, c ∈ F → ∀ w, s(v0, w) ∈ cycleSteps (C c) → w ∈ U) ∧
        (∃ (qcyc : List V) (Lcyc : List (Fin 9)) (M : Fin 9),
          Rainbow C qcyc Lcyc ∧ qcyc.toFinset = U ∧ Lcyc.length = 8 ∧ M ∉ Lcyc ∧
          ∃ hqc : qcyc ≠ [], qcyc.head hqc = v0 ∧ s(qcyc.getLast hqc, v0) ∈ cycleSteps (C M)) := by
    intro q0 K0 hRq0 hK0len
    have hq0_len : q0.length = 9 := by
      have hst := hRq0.2.2.length_eq; rw [steps_length, hK0len] at hst; omega
    have hq0_ne : q0 ≠ [] := by intro h0; rw [h0] at hq0_len; simp at hq0_len
    let v0 := q0.head hq0_ne
    let U := q0.toFinset
    let F : Finset (Fin 9) := Finset.univ.filter fun c => ∃ q L, Reachable9 C q0 K0 q L ∧ c ∉ L
    have hU_card : U.card = 9 := by rw [List.toFinset_card_of_nodup hRq0.1, hq0_len]
    have hv0_U : v0 ∈ U := List.mem_toFinset.mpr (List.head_mem hq0_ne)
    have hU_sub_S : U ⊆ S := fun w hw => by
      have hwm : w ∈ q0 := List.mem_toFinset.mp hw
      have hex_e : ∃ e ∈ steps q0, w ∈ e := by
        have haux : ∀ (l : List V), 2 ≤ l.length → w ∈ l → ∃ e ∈ steps l, w ∈ e := fun l => by
          induction l with
          | nil => intro h; simp at h
          | cons u s ihs =>
            intro hl hw'
            cases s with
            | nil => simp at hl
            | cons v s' =>
              rcases List.mem_cons.mp hw' with rfl | hrest
              · exact ⟨s(w, v), by simp [steps], by simp⟩
              · cases s' with
                | nil => exact ⟨s(u, v), by simp [steps], by simp [List.mem_singleton.mp hrest]⟩
                | cons _ _ => obtain ⟨e, he, hwe⟩ := ihs (by simp) hrest; exact ⟨e, List.mem_cons_of_mem _ he, hwe⟩
        exact haux q0 (by omega) hwm
      obtain ⟨e, he, hwe⟩ := hex_e
      have hex_c : ∃ i : Fin 9, e ∈ cycleSteps (C i) := by
        have haux : ∀ {a : List (Sym2 V)} {b : List (Fin 9)}, List.Forall₂ (fun e i => e ∈ cycleSteps (C i)) a b →
            e ∈ a → ∃ i, e ∈ cycleSteps (C i) := by
          intro a b hF; induction hF with
          | nil => intro h; cases h
          | cons h1 _ ih => intro h; rcases List.mem_cons.mp h with rfl | h'; exact ⟨_, h1⟩; exact ih h'
        exact haux hRq0.2.2 he
      obtain ⟨i, hi⟩ := hex_c
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact ((hC.1 i).2.2 _).mp (mem_of_mem_cycleSteps hi).1
      · exact ((hC.1 i).2.2 _).mp (mem_of_mem_cycleSteps hi).2
    -- Closure at both ends: any missed colour of any reachable `(q, L)` has all neighbours of `v0` and `q.getLast` inside `U`!
    have hHeadCl : ∀ {q L}, Reachable9 C q0 K0 q L → ∀ {c}, c ∉ L → ∀ w, s(v0, w) ∈ cycleSteps (C c) → w ∈ U := by
      intro q L hreach c hc w hw
      obtain ⟨hRq, hqU, hqL, hqne, hqhd⟩ := reachable9_props hRq0 hq0_ne hreach
      by_contra hwU
      have hqU' : q.toFinset = U := hqU
      have hwq : w ∉ q := fun h => hwU (hqU' ▸ List.mem_toFinset.mpr h)
      have hR9 : Rainbow C (w :: q) (c :: L) :=
        ⟨List.nodup_cons.mpr ⟨hwq, hRq.1⟩, List.nodup_cons.mpr ⟨hc, hRq.2.1⟩, by
          rw [p9_steps_cons_ne hqne w, hqhd]
          exact List.Forall₂.cons (by rw [Sym2.eq_swap]; exact hw) hRq.2.2⟩
      exact hno9 (w :: q) (c :: L) hR9 (by simp [hqL, hK0len])
    have hLastCl : ∀ {q L}, Reachable9 C q0 K0 q L → ∀ {hq : q ≠ []} {c}, c ∉ L →
        ∀ w, s(q.getLast hq, w) ∈ cycleSteps (C c) → w ∈ U := by
      intro q L hreach hq c hc w hw
      obtain ⟨hRq, hqU, hqL, _, _⟩ := reachable9_props hRq0 hq0_ne hreach
      by_contra hwU
      have hqU' : q.toFinset = U := hqU
      have hwq : w ∉ q := fun h => hwU (hqU' ▸ List.mem_toFinset.mpr h)
      have hst : steps (q ++ [w]) = steps q ++ [s(q.getLast hq, w)] := by
        have haux : ∀ (l : List V) (hl : l ≠ []), steps (l ++ [w]) = steps l ++ [s(l.getLast hl, w)] := fun l hl => by
          induction l with
          | nil => exact (hl rfl).elim
          | cons u s ihs => cases s with
            | nil => simp [steps]
            | cons v s' => simp only [List.cons_append, steps_cons_cons, List.getLast_cons (List.cons_ne_nil v s')]; exact congrArg _ (ihs _)
        exact haux q hq
      have hR9 : Rainbow C (q ++ [w]) (L ++ [c]) :=
        ⟨List.nodup_append.mpr ⟨hRq.1, List.nodup_singleton w, fun x hx y hy hxy => hwq (List.mem_singleton.mp hy ▸ hxy ▸ hx)⟩,
         List.nodup_append.mpr ⟨hRq.2.1, List.nodup_singleton c, fun x hx y hy hxy => hc (List.mem_singleton.mp hy ▸ hxy ▸ hx)⟩,
         by rw [hst]; exact p9_forall₂_append hRq.2.2 (List.Forall₂.cons hw List.Forall₂.nil)⟩
      exact hno9 (q ++ [w]) (L ++ [c]) hR9 (by simp [hqL, hK0len])
    -- Upper bound `F.card <= 4` since `F.biUnion (cycleNbrs · v0) ⊆ U.erase v0` (size 8)!
    have hF_sub : (F.biUnion fun c => cycleNbrs (C c) v0) ⊆ U.erase v0 := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨c, hcF, hwc⟩
      obtain ⟨q, L, hreach, hcL⟩ := (Finset.mem_filter.mp hcF).2
      have hne : w ≠ v0 := fun h =>
        not_mem_cycleNbrs_self_of_cycle (hC.1 c).1 (hC.1 c).2.1 (((hC.1 c).2.2 v0).mpr (hU_sub_S hv0_U)) (h ▸ hwc)
      exact Finset.mem_erase.mpr ⟨hne, hHeadCl hreach hcL w (mem_cycleNbrs_iff.mp hwc)⟩
    have hF_biCard : (F.biUnion fun c => cycleNbrs (C c) v0).card = 2 * F.card := by
      rw [Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr fun w h1 h2 =>
        p9_span_edge_disjoint hC hij (mem_cycleNbrs_iff.mp h1) (mem_cycleNbrs_iff.mp h2))]
      trans ∑ _c ∈ F, (2 : ℕ)
      · refine Finset.sum_congr rfl fun c _ => card_cycleNbrs (hC.1 c).1 (hC.1 c).2.1 (((hC.1 c).2.2 v0).mpr (hU_sub_S hv0_U))
      · simp; omega
    have hF_le4 : F.card ≤ 4 := by
      have hc := Finset.card_le_card hF_sub
      rw [hF_biCard, Finset.card_erase_of_mem hv0_U, hU_card] at hc; omega
    -- Unique missed colour `M0` of `K0`:
    have hex_M0 : ∃ M0 : Fin 9, M0 ∉ K0 := by
      have hpos : 0 < (Finset.univ \ K0.toFinset).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          List.toFinset_card_of_nodup hRq0.2.1, hK0len]; omega
      obtain ⟨M0, hM0⟩ := Finset.card_pos.mp hpos
      exact ⟨M0, fun h => (Finset.mem_sdiff.mp hM0).2 (List.mem_toFinset.mpr h)⟩
    obtain ⟨M0, hM0⟩ := hex_M0
    -- Helper: for any reachable `(q, L)` with missed colour `M` and `z = q.getLast`, rotating at `a` frees `I ∈ F`!
    have hrot_free : ∀ {P1 P2 : List V} {a b : V} {L1 L2 : List (Fin 9)} {I M : Fin 9},
        Reachable9 C q0 K0 (P1 ++ a :: b :: P2) (L1 ++ I :: L2) →
        L1.length = P1.length → M ∉ L1 ++ I :: L2 →
        ∀ (hq : P1 ++ a :: b :: P2 ≠ []),
        s((P1 ++ a :: b :: P2).getLast hq, a) ∈ cycleSteps (C M) → I ∈ F := by
      intro P1 P2 a b L1 L2 I M hreach hL1 hM hq hedge
      have hRq := (reachable9_props hRq0 hq0_ne hreach).1
      have hrot := p9_posa_rotate hRq hL1 hM hq hedge
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ I, _, _, Reachable9.rot hreach hL1 hM hq hedge, hrot.2.2.2⟩
    -- Find the two `M0`-targets `a, b` of `z0 = q0.getLast` along `q0` -> frees `I0, J0 ∈ F`, so `3 <= F.card`!
    let z0 := q0.getLast hq0_ne
    have hz0S : z0 ∈ S := hU_sub_S (List.mem_toFinset.mpr (List.getLast_mem hq0_ne))
    obtain ⟨u1, u2, hu12, hM0nbr⟩ := Finset.card_eq_two.mp (card_cycleNbrs (hC.1 M0).1 (hC.1 M0).2.1 (((hC.1 M0).2.2 z0).mpr hz0S))
    have hu1e : s(z0, u1) ∈ cycleSteps (C M0) := mem_cycleNbrs_iff.mp (hM0nbr ▸ Finset.mem_insert_self u1 {u2})
    have hu2e : s(z0, u2) ∈ cycleSteps (C M0) := mem_cycleNbrs_iff.mp (hM0nbr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u2))
    have hu1q : u1 ∈ q0 := List.mem_toFinset.mp (hLastCl Reachable9.base hM0 u1 hu1e)
    have hu2q : u2 ∈ q0 := List.mem_toFinset.mp (hLastCl Reachable9.base hM0 u2 hu2e)
    have hu1nl : u1 ≠ z0 := fun h => not_mem_cycleNbrs_self_of_cycle (hC.1 M0).1 (hC.1 M0).2.1 (((hC.1 M0).2.2 z0).mpr hz0S) (mem_cycleNbrs_iff.mpr (by rw [h] at hu1e; exact hu1e))
    have hu2nl : u2 ≠ z0 := fun h => not_mem_cycleNbrs_self_of_cycle (hC.1 M0).1 (hC.1 M0).2.1 (((hC.1 M0).2.2 z0).mpr hz0S) (mem_cycleNbrs_iff.mpr (by rw [h] at hu2e; exact hu2e))
    obtain ⟨a, b, y2, P1, P2, P3, hab_eq, hq0_eq⟩ := p9_split_at_two_nonlast hRq0.1 hq0_ne hu1q hu2q hu12 hu1nl hu2nl
    have ha_e : s(z0, a) ∈ cycleSteps (C M0) := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hb_e : s(z0, b) ∈ cycleSteps (C M0) := by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    -- Extract `I0, J0` along `q0`!
    have hsteps_a : steps q0 = steps (P1 ++ [a]) ++ s(a, (P2 ++ b :: y2 :: P3).head (by simp)) :: steps (P2 ++ b :: y2 :: P3) := by
      have h1 := p9_steps_append_of_end (p := P1 ++ [a]) (q := a :: (P2 ++ b :: y2 :: P3)) (v := a) (by simp) (by simp)
        (by simp) rfl
      rw [hq0_eq, show P1 ++ a :: (P2 ++ b :: y2 :: P3) = (P1 ++ [a]) ++ (a :: (P2 ++ b :: y2 :: P3)).tail by simp [List.append_assoc],
        h1, p9_steps_cons_ne (by simp)]
    have hsteps_b : steps q0 = steps ((P1 ++ a :: P2) ++ [b]) ++ s(b, y2) :: steps (y2 :: P3) := by
      have hq0_b : q0 = (P1 ++ a :: P2) ++ b :: y2 :: P3 := by rw [hq0_eq]; simp [List.append_assoc]
      have h1 := p9_steps_append_of_end (p := (P1 ++ a :: P2) ++ [b]) (q := b :: y2 :: P3) (v := b) (by simp) (by simp)
        (by simp) rfl
      rw [hq0_b, show (P1 ++ a :: P2) ++ b :: y2 :: P3 = ((P1 ++ a :: P2) ++ [b]) ++ (b :: y2 :: P3).tail by simp [List.append_assoc],
        h1, steps_cons_cons]
    obtain ⟨L1_a, I0, L2_a, hK0_a, hL1a, _, _, _⟩ := p9_forall₂_split_append_cons (hsteps_a ▸ hRq0.2.2)
    obtain ⟨L1_b, J0, L2_b, hK0_b, hL1b, _, hby2_J0, _⟩ := p9_forall₂_split_append_cons (hsteps_b ▸ hRq0.2.2)
    have hL1a' : L1_a.length = P1.length := by rw [hL1a, steps_length, List.length_append, List.length_singleton]; omega
    have hL1b' : L1_b.length = (P1 ++ a :: P2).length := by rw [hL1b, steps_length, List.length_append, List.length_singleton]; omega
    have hI0_K0 : I0 ∈ K0 := by rw [hK0_a]; simp
    have hJ0_K0 : J0 ∈ K0 := by rw [hK0_b]; simp
    have hMI0 : M0 ≠ I0 := fun h => hM0 (h ▸ hI0_K0)
    have hMJ0 : M0 ≠ J0 := fun h => hM0 (h ▸ hJ0_K0)
    have hIJ0 : I0 ≠ J0 := by
      intro hEq; subst hEq
      obtain ⟨h1, _⟩ := p9_append_cons_eq_of_nodup (hK0_a ▸ hRq0.2.1) (hK0_a.symm.trans hK0_b)
      have := congrArg List.length h1; rw [hL1a', hL1b', List.length_append, List.length_cons] at this; omega
    have hM0_F : M0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ M0, q0, K0, Reachable9.base, hM0⟩
    have hI0_F : I0 ∈ F := by
      cases htail : P2 ++ b :: y2 :: P3 with
      | nil => simp at htail
      | cons an Ra =>
        have hq' : q0 = P1 ++ a :: an :: Ra := by rw [hq0_eq, htail]
        have hne' : P1 ++ a :: an :: Ra ≠ [] := by simp
        have ha' : s((P1 ++ a :: an :: Ra).getLast hne', a) ∈ cycleSteps (C M0) := by
          have : (P1 ++ a :: an :: Ra).getLast hne' = z0 := by simp only [z0]; congr 1; exact hq'.symm
          rw [this]; exact ha_e
        exact hrot_free (hq' ▸ hK0_a ▸ Reachable9.base) hL1a' (hK0_a ▸ hM0) hne' ha'
    have hJ0_F : J0 ∈ F := by
      have hq' : q0 = (P1 ++ a :: P2) ++ b :: y2 :: P3 := by rw [hq0_eq]; simp [List.append_assoc]
      have hne' : (P1 ++ a :: P2) ++ b :: y2 :: P3 ≠ [] := by simp
      have hb' : s(((P1 ++ a :: P2) ++ b :: y2 :: P3).getLast hne', b) ∈ cycleSteps (C M0) := by
        have : ((P1 ++ a :: P2) ++ b :: y2 :: P3).getLast hne' = z0 := by simp only [z0]; congr 1; exact hq'.symm
        rw [this]; exact hb_e
      exact hrot_free (hq' ▸ hK0_b ▸ Reachable9.base) hL1b' (hK0_b ▸ hM0) hne' hb'
    have hF_ge3 : 3 ≤ F.card := by
      have hsub : ({M0, I0, J0} : Finset (Fin 9)) ⊆ F := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> assumption
      have hc3 : ({M0, I0, J0} : Finset (Fin 9)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hMI0, hMJ0]), Finset.card_pair hIJ0]
      exact hc3 ▸ Finset.card_le_card hsub
    -- Rule out `F.card = 3` (`F = {M0, I0, J0}`) via the exact 3-step right-end Posa rotation contradiction!
    have hF_eq4 : F.card = 4 := by
      by_contra hne4
      have hF3 : F.card = 3 := by omega
      have hF_eq3 : F = {M0, I0, J0} := by
        have hsub : ({M0, I0, J0} : Finset (Fin 9)) ⊆ F := by
          intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> assumption
        have hc3 : ({M0, I0, J0} : Finset (Fin 9)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hMI0, hMJ0]), Finset.card_pair hIJ0]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      -- Helper: on any reachable `(q, L)` missing `M` with `F = {M, c1, c2}` (`c1, c2` at vertices `x1, x2`),
      -- the two `M`-neighbours of `q.getLast` MUST be `x1` and `x2`!
      have hforced_targets : ∀ {q : List V} {L : List (Fin 9)} {M c1 c2 : Fin 9} {x1 x2 : V},
          Reachable9 C q0 K0 q L → ∀ (hq : q ≠ []), M ∉ L → c1 ≠ c2 →
          (∀ k ∈ F, k = M ∨ k = c1 ∨ k = c2) →
          (∃ A1 B1 L1 R1 y1, q = A1 ++ x1 :: y1 :: B1 ∧ L = L1 ++ c1 :: R1 ∧ L1.length = A1.length) →
          (∃ A2 B2 L2 R2 y2', q = A2 ++ x2 :: y2' :: B2 ∧ L = L2 ++ c2 :: R2 ∧ L2.length = A2.length) →
          s(q.getLast hq, x1) ∈ cycleSteps (C M) ∧ s(q.getLast hq, x2) ∈ cycleSteps (C M) := by
        intro q L M c1 c2 x1 x2 hreach hq hM hc12 hFsub ⟨A1, B1, L1, R1, y1, hq1, hL1, hlen1⟩
          ⟨A2, B2, L2, R2, y2', hq2, hL2, hlen2⟩
        obtain ⟨hRq, hqU, _, _, _⟩ := reachable9_props hRq0 hq0_ne hreach
        let z := q.getLast hq
        have hqU' : q.toFinset = U := hqU
        have hzS : z ∈ S := hU_sub_S (hqU' ▸ List.mem_toFinset.mpr (List.getLast_mem hq))
        obtain ⟨w1, w2, hw12, hMnbr⟩ := Finset.card_eq_two.mp (card_cycleNbrs (hC.1 M).1 (hC.1 M).2.1 (((hC.1 M).2.2 z).mpr hzS))
        have htarget_is : ∀ w, s(z, w) ∈ cycleSteps (C M) → w = x1 ∨ w = x2 := by
          intro w hw
          have hwq : w ∈ q := List.mem_toFinset.mp (hqU'.symm ▸ hLastCl hreach hM w hw)
          have hwnl : w ≠ z := fun h => not_mem_cycleNbrs_self_of_cycle (hC.1 M).1 (hC.1 M).2.1 (((hC.1 M).2.2 z).mpr hzS) (mem_cycleNbrs_iff.mpr (by rw [h] at hw; exact hw))
          obtain ⟨Aw, Rw, hqw⟩ := List.append_of_mem hwq
          have hRwne : Rw ≠ [] := by
            intro h0; subst h0; apply hwnl
            have h1 : z = (Aw ++ [w]).getLast (by simp) := by simp only [z]; congr 1
            rw [h1, List.getLast_append_singleton]
          cases hRw : Rw with
          | nil => exact (hRwne hRw).elim
          | cons yw Bw =>
            have hqw' : q = Aw ++ w :: yw :: Bw := by rw [hqw, hRw]
            have hstw : steps q = steps (Aw ++ [w]) ++ s(w, yw) :: steps (yw :: Bw) := by
              have h1 := p9_steps_append_of_end (p := Aw ++ [w]) (q := w :: yw :: Bw) (v := w) (by simp) (by simp)
                (by simp) rfl
              rw [hqw', show Aw ++ w :: yw :: Bw = (Aw ++ [w]) ++ (w :: yw :: Bw).tail by simp [List.append_assoc], h1, steps_cons_cons]
            obtain ⟨Lw1, cw, Lw2, hLw, hLw1, _, _, _⟩ := p9_forall₂_split_append_cons (hstw ▸ hRq.2.2)
            have hLw1' : Lw1.length = Aw.length := by rw [hLw1, steps_length, List.length_append, List.length_singleton]; omega
            have hcw_F : cw ∈ F := hrot_free (hqw' ▸ hLw ▸ hreach) hLw1' (hLw ▸ hM) (by simp) (by
              have : (Aw ++ w :: yw :: Bw).getLast (by simp) = z := by simp only [z]; congr 1; exact hqw'.symm
              rw [this]; exact hw)
            have hcw_neM : cw ≠ M := fun h => hM (hLw ▸ h ▸ by simp)
            rcases hFsub cw hcw_F with rfl | rfl | rfl
            · exact (hcw_neM rfl).elim
            · left
              obtain ⟨hAeq, _⟩ := p9_append_cons_eq_of_nodup (hLw ▸ hRq.2.1) (hLw.symm.trans hL1)
              have hlen_eq : Aw.length = A1.length := by have := congrArg List.length hAeq; omega
              have hsp := List.append_inj (hqw'.symm.trans hq1) hlen_eq
              exact (List.cons.inj hsp.2).1
            · right
              obtain ⟨hAeq, _⟩ := p9_append_cons_eq_of_nodup (hLw ▸ hRq.2.1) (hLw.symm.trans hL2)
              have hlen_eq : Aw.length = A2.length := by have := congrArg List.length hAeq; omega
              have hsp := List.append_inj (hqw'.symm.trans hq2) hlen_eq
              exact (List.cons.inj hsp.2).1
        have hw1e : s(z, w1) ∈ cycleSteps (C M) := mem_cycleNbrs_iff.mp (hMnbr ▸ Finset.mem_insert_self w1 {w2})
        have hw2e : s(z, w2) ∈ cycleSteps (C M) := mem_cycleNbrs_iff.mp (hMnbr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))
        rcases htarget_is w1 hw1e with rfl | rfl <;> rcases htarget_is w2 hw2e with rfl | rfl
        · exact (hw12 rfl).elim
        · exact ⟨hw1e, hw2e⟩
        · exact ⟨hw2e, hw1e⟩
        · exact (hw12 rfl).elim
      have hFsub3 : ∀ k ∈ F, k = M0 ∨ k = I0 ∨ k = J0 := fun k hk => by
        rw [hF_eq3] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; tauto
      cases hP2 : P2 with
      | nil =>
        -- Adjacent targets `q0 = P1 ++ a :: b :: y2 :: P3` -> rotate at `a` using `M0` -> `s(b, y2) ∈ C I0` and `C J0`, contradiction!
        have hq0_adj : q0 = P1 ++ a :: b :: y2 :: P3 := by rw [hq0_eq, hP2]; simp
        have hst_adj : steps q0 = steps (P1 ++ [a]) ++ s(a, b) :: s(b, y2) :: steps (y2 :: P3) := by
          have h1 := p9_steps_append_of_end (p := P1 ++ [a]) (q := a :: b :: y2 :: P3) (v := a) (by simp) (by simp)
            (by simp) rfl
          rw [hq0_adj, show P1 ++ a :: b :: y2 :: P3 = (P1 ++ [a]) ++ (a :: b :: y2 :: P3).tail by simp [List.append_assoc],
            h1, steps_cons_cons, steps_cons_cons]
        obtain ⟨L1, I', rest, hK0_1, hL1len, _, _, hFrest⟩ := p9_forall₂_split_append_cons (hst_adj ▸ hRq0.2.2)
        obtain ⟨J', L3, hrest_eq, hF3⟩ : ∃ J' L3, rest = J' :: L3 ∧ List.Forall₂ (fun e i => e ∈ cycleSteps (C i)) (steps (y2 :: P3)) L3 := by
          cases hFrest with | cons _ h3 => exact ⟨_, _, rfl, h3⟩
        rw [hrest_eq] at hK0_1
        have hL1' : L1.length = P1.length := by rw [hL1len, steps_length, List.length_append, List.length_singleton]; omega
        have hL3' : L3.length = P3.length := by have := hF3.length_eq; rw [steps_length, List.length_cons] at this; omega
        have hI'eq : I' = I0 := (List.cons.inj (List.append_inj (hK0_1.symm.trans hK0_a) (hL1'.trans hL1a'.symm)).2).1
        have hJ'eq : J' = J0 := by
          have hK0_b' : K0 = (L1 ++ [I']) ++ J' :: L3 := by rw [hK0_1]; simp [List.append_assoc]
          have hlen_b : (L1 ++ [I']).length = L1_b.length := by rw [hL1b', hP2]; simp [hL1']
          exact (List.cons.inj (List.append_inj (hK0_b'.symm.trans hK0_b) hlen_b).2).1
        rw [hI'eq, hJ'eq] at hK0_1
        have hq_ne' : P1 ++ a :: b :: y2 :: P3 ≠ [] := by simp
        have ha_e' : s((P1 ++ a :: b :: y2 :: P3).getLast hq_ne', a) ∈ cycleSteps (C M0) := by
          have : (P1 ++ a :: b :: y2 :: P3).getLast hq_ne' = z0 := by simp only [z0]; congr 1; exact hq0_adj.symm
          rw [this]; exact ha_e
        have hreach1 : Reachable9 C q0 K0 (P1 ++ a :: (b :: y2 :: P3).reverse) (L1 ++ M0 :: (J0 :: L3).reverse) :=
          Reachable9.rot (hq0_adj ▸ hK0_1 ▸ Reachable9.base) hL1' (hK0_1 ▸ hM0) hq_ne' ha_e'
        have hrot1 := p9_posa_rotate (hq0_adj ▸ hK0_1 ▸ hRq0) hL1' (hK0_1 ▸ hM0) hq_ne' ha_e'
        have hrev_q1 : (b :: y2 :: P3).reverse = P3.reverse ++ y2 :: [b] := by simp [List.reverse_cons, List.append_assoc]
        have hq1_y2 : P1 ++ a :: (b :: y2 :: P3).reverse = (P1 ++ a :: P3.reverse) ++ y2 :: b :: [] := by
          rw [hrev_q1]; simp [List.append_assoc]
        have hL1_y2 : L1 ++ M0 :: (J0 :: L3).reverse = (L1 ++ M0 :: L3.reverse) ++ J0 :: [] := by
          simp [List.reverse_cons, List.append_assoc]
        have hne_rev : (b :: y2 :: P3).reverse ≠ [] := by simp
        cases hrv : (b :: y2 :: P3).reverse with
        | nil => exact (hne_rev hrv).elim
        | cons u' ur' =>
          have hq1_a : P1 ++ a :: (b :: y2 :: P3).reverse = P1 ++ a :: u' :: ur' := by rw [hrv]
          have htar := hforced_targets hreach1 hrot1.2.2.1.choose hrot1.2.2.2 hMJ0
            (fun k hk => by rcases hFsub3 k hk with rfl | rfl | rfl <;> tauto)
            ⟨P1, ur', L1, (J0 :: L3).reverse, u', hq1_a, rfl, hL1'⟩
            ⟨P1 ++ a :: P3.reverse, [], L1 ++ M0 :: L3.reverse, [], b, hq1_y2, hL1_y2, by simp [hL1', hL3']⟩
          have hby2_I0 : s(b, y2) ∈ cycleSteps (C I0) := by
            rw [← hrot1.2.2.1.choose_spec.2]; exact htar.2
          exact p9_span_edge_disjoint hC hIJ0 hby2_I0 hby2_J0
      | cons y1 P2' =>
        -- Separated targets `q0 = P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)` -> 3-row Posa rotation -> monochromatic triangle `{a, b, y2}` in `C J0`!
        have hq0_sep : q0 = P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3) := by rw [hq0_eq, hP2]; simp
        have hst_sep : steps q0 = steps (P1 ++ [a]) ++ s(a, y1) :: (steps ((y1 :: P2') ++ [b]) ++ s(b, y2) :: steps (y2 :: P3)) := by
          have h1 := p9_steps_append_of_end (p := P1 ++ [a]) (q := a :: y1 :: (P2' ++ b :: y2 :: P3)) (v := a) (by simp) (by simp)
            (by simp) rfl
          have h2 := p9_steps_append_of_end (p := (y1 :: P2') ++ [b]) (q := b :: y2 :: P3) (v := b) (by simp) (by simp)
            (by simp) rfl
          rw [hq0_sep, show P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3) = (P1 ++ [a]) ++ (a :: y1 :: (P2' ++ b :: y2 :: P3)).tail by simp [List.append_assoc],
            h1, steps_cons_cons, show y1 :: (P2' ++ b :: y2 :: P3) = ((y1 :: P2') ++ [b]) ++ (b :: y2 :: P3).tail by simp [List.append_assoc],
            h2, steps_cons_cons]
        obtain ⟨L1, I', Lrest, hK0_1, hL1len, _, _, hFrest⟩ := p9_forall₂_split_append_cons (hst_sep ▸ hRq0.2.2)
        obtain ⟨L2, J', L3, hLrest, hL2len, _, _, hF3⟩ := p9_forall₂_split_append_cons hFrest
        have hK0_sep : K0 = L1 ++ I' :: (L2 ++ J' :: L3) := by rw [hK0_1, hLrest]
        have hL1' : L1.length = P1.length := by rw [hL1len, steps_length, List.length_append, List.length_singleton]; omega
        have hL2' : L2.length = P2'.length + 1 := by rw [hL2len, steps_length, List.length_append, List.length_cons, List.length_singleton]; omega
        have hL3' : L3.length = P3.length := by have := hF3.length_eq; rw [steps_length, List.length_cons] at this; omega
        have hI'eq : I' = I0 := (List.cons.inj (List.append_inj (hK0_sep.symm.trans hK0_a) (hL1'.trans hL1a'.symm)).2).1
        have hJ'eq : J' = J0 := by
          have hK0_b' : K0 = (L1 ++ I' :: L2) ++ J' :: L3 := by rw [hK0_sep]; simp [List.append_assoc]
          have hlen_b : (L1 ++ I' :: L2).length = L1_b.length := by rw [hL1b', hP2]; simp [hL1', hL2']
          exact (List.cons.inj (List.append_inj (hK0_b'.symm.trans hK0_b) hlen_b).2).1
        rw [hI'eq, hJ'eq] at hK0_sep
        -- Row 1: rotate `q0` at `b` using `M0` -> `s(y2, a) ∈ C J0`!
        have hq0_r1 : q0 = (P1 ++ a :: y1 :: P2') ++ b :: y2 :: P3 := by rw [hq0_sep]; simp [List.append_assoc]
        have hK0_r1 : K0 = (L1 ++ I0 :: L2) ++ J0 :: L3 := by rw [hK0_sep]; simp [List.append_assoc]
        have hlen_r1 : (L1 ++ I0 :: L2).length = (P1 ++ a :: y1 :: P2').length := by simp [hL1', hL2']
        have hne_r1 : (P1 ++ a :: y1 :: P2') ++ b :: y2 :: P3 ≠ [] := by simp
        have hb_r1 : s(((P1 ++ a :: y1 :: P2') ++ b :: y2 :: P3).getLast hne_r1, b) ∈ cycleSteps (C M0) := by
          have : ((P1 ++ a :: y1 :: P2') ++ b :: y2 :: P3).getLast hne_r1 = z0 := by simp only [z0]; congr 1; exact hq0_r1.symm
          rw [this]; exact hb_e
        have hbase1 : Reachable9 C q0 K0 ((P1 ++ a :: y1 :: P2') ++ b :: y2 :: P3) ((L1 ++ I0 :: L2) ++ J0 :: L3) := by
          rw [← hq0_r1, ← hK0_r1]; exact Reachable9.base
        have hreach1 := Reachable9.rot hbase1 hlen_r1 (hK0_r1 ▸ hM0) hne_r1 hb_r1
        have hrot1 := p9_posa_rotate (hq0_r1 ▸ hK0_r1 ▸ hRq0) hlen_r1 (hK0_r1 ▸ hM0) hne_r1 hb_r1
        have hy2a_J0 : s(y2, a) ∈ cycleSteps (C J0) := by
          have hne_rv : (y2 :: P3).reverse ≠ [] := by simp
          cases hrv : (y2 :: P3).reverse with
          | nil => exact (hne_rv hrv).elim
          | cons u1' ur1' =>
            have hq1_a : (P1 ++ a :: y1 :: P2') ++ b :: (y2 :: P3).reverse = P1 ++ a :: y1 :: (P2' ++ b :: (y2 :: P3).reverse) := by simp [List.append_assoc]
            have hK1_a : (L1 ++ I0 :: L2) ++ M0 :: L3.reverse = L1 ++ I0 :: (L2 ++ M0 :: L3.reverse) := by simp [List.append_assoc]
            have hq1_b : (P1 ++ a :: y1 :: P2') ++ b :: (y2 :: P3).reverse = (P1 ++ a :: y1 :: P2') ++ b :: u1' :: ur1' := by rw [hrv]
            have htar := hforced_targets hreach1 hrot1.2.2.1.choose hrot1.2.2.2 hMI0.symm
              (fun k hk => by rcases hFsub3 k hk with rfl | rfl | rfl <;> tauto)
              ⟨P1, P2' ++ b :: (y2 :: P3).reverse, L1, L2 ++ M0 :: L3.reverse, y1, hq1_a, hK1_a, hL1'⟩
              ⟨P1 ++ a :: y1 :: P2', ur1', L1 ++ I0 :: L2, L3.reverse, u1', hq1_b, rfl, hlen_r1⟩
            rw [← hrot1.2.2.1.choose_spec.2]; exact htar.1
        -- Row 2: rotate `q0` at `a` using `M0` -> `s(y1, y2) ∈ C I0`!
        have hne_r2 : P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3) ≠ [] := by simp
        have ha_r2 : s((P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)).getLast hne_r2, a) ∈ cycleSteps (C M0) := by
          have : (P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)).getLast hne_r2 = z0 := by simp only [z0]; congr 1; exact hq0_sep.symm
          rw [this]; exact ha_e
        have hbase2 : Reachable9 C q0 K0 (P1 ++ a :: y1 :: (P2' ++ b :: y2 :: P3)) (L1 ++ I0 :: (L2 ++ J0 :: L3)) := by
          rw [← hq0_sep, ← hK0_sep]; exact Reachable9.base
        have hreach2 := Reachable9.rot hbase2 hL1' (hK0_sep ▸ hM0) hne_r2 ha_r2
        have hrot2 := p9_posa_rotate (hq0_sep ▸ hK0_sep ▸ hRq0) hL1' (hK0_sep ▸ hM0) hne_r2 ha_r2
        have hrev_q2 : (y1 :: (P2' ++ b :: y2 :: P3)).reverse = P3.reverse ++ y2 :: b :: (P2'.reverse ++ [y1]) := by
          simp [List.reverse_cons, List.reverse_append, List.append_assoc]
        have hq2_y2 : P1 ++ a :: (y1 :: (P2' ++ b :: y2 :: P3)).reverse = (P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1]) := by
          rw [hrev_q2]; simp [List.append_assoc]
        have hK2_y2 : L1 ++ M0 :: (L2 ++ J0 :: L3).reverse = (L1 ++ M0 :: L3.reverse) ++ J0 :: L2.reverse := by
          simp [List.reverse_cons, List.reverse_append, List.append_assoc]
        have hlen_y2 : (L1 ++ M0 :: L3.reverse).length = (P1 ++ a :: P3.reverse).length := by simp [hL1', hL3']
        have hy1y2_I0 : s(y1, y2) ∈ cycleSteps (C I0) := by
          have hne_rv : (y1 :: (P2' ++ b :: y2 :: P3)).reverse ≠ [] := by simp
          cases hrv : (y1 :: (P2' ++ b :: y2 :: P3)).reverse with
          | nil => exact (hne_rv hrv).elim
          | cons u2' ur2' =>
            have hq2_a : P1 ++ a :: (y1 :: (P2' ++ b :: y2 :: P3)).reverse = P1 ++ a :: u2' :: ur2' := by rw [hrv]
            have htar := hforced_targets hreach2 hrot2.2.2.1.choose hrot2.2.2.2 hMJ0
              (fun k hk => by rcases hFsub3 k hk with rfl | rfl | rfl <;> tauto)
              ⟨P1, ur2', L1, (L2 ++ J0 :: L3).reverse, u2', hq2_a, rfl, hL1'⟩
              ⟨P1 ++ a :: P3.reverse, P2'.reverse ++ [y1], L1 ++ M0 :: L3.reverse, L2.reverse, b, hq2_y2, hK2_y2, hlen_y2⟩
            rw [← hrot2.2.2.1.choose_spec.2]; exact htar.2
        -- Row 3: rotate `q2` at `y2` using `I0` -> `s(b, a) ∈ C J0`!
        have hne_r3 : (P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1]) ≠ [] := by simp
        have hy1y2_r3 : s(((P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1])).getLast hne_r3, y2) ∈ cycleSteps (C I0) := by
          have hsp : (P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1]) =
              ((P1 ++ a :: P3.reverse) ++ y2 :: b :: P2'.reverse) ++ [y1] := by simp [List.append_assoc]
          have h1 : ((P1 ++ a :: P3.reverse) ++ y2 :: b :: (P2'.reverse ++ [y1])).getLast hne_r3 =
              (((P1 ++ a :: P3.reverse) ++ y2 :: b :: P2'.reverse) ++ [y1]).getLast (by simp) := by congr 1
          rw [h1, List.getLast_append_singleton]; exact hy1y2_I0
        have hreach3 := Reachable9.rot (hq2_y2 ▸ hK2_y2 ▸ hreach2) hlen_y2 (hK2_y2 ▸ hrot2.2.2.2) hne_r3 hy1y2_r3
        have hrot3 := p9_posa_rotate (hq2_y2 ▸ hK2_y2 ▸ hrot2.1) hlen_y2 (hK2_y2 ▸ hrot2.2.2.2) hne_r3 hy1y2_r3
        have hba_J0 : s(b, a) ∈ cycleSteps (C J0) := by
          have hrev3 : (b :: (P2'.reverse ++ [y1])).reverse = y1 :: (P2' ++ [b]) := by
            simp [List.reverse_cons, List.reverse_append]
          have hq3_y2 : (P1 ++ a :: P3.reverse) ++ y2 :: (b :: (P2'.reverse ++ [y1])).reverse =
              (P1 ++ a :: P3.reverse) ++ y2 :: y1 :: (P2' ++ [b]) := by rw [hrev3]
          have hne_t3 : P3.reverse ++ y2 :: y1 :: (P2' ++ [b]) ≠ [] := by simp
          cases ht3 : P3.reverse ++ y2 :: y1 :: (P2' ++ [b]) with
          | nil => exact (hne_t3 ht3).elim
          | cons u3' ur3' =>
            have hq3_a : (P1 ++ a :: P3.reverse) ++ y2 :: (b :: (P2'.reverse ++ [y1])).reverse = P1 ++ a :: u3' :: ur3' := by
              rw [hrev3, ← ht3]; simp [List.append_assoc]
            have hK3_a : (L1 ++ M0 :: L3.reverse) ++ I0 :: L2.reverse.reverse = L1 ++ M0 :: (L3.reverse ++ I0 :: L2.reverse.reverse) := by
              simp [List.append_assoc]
            have htar := hforced_targets hreach3 hrot3.2.2.1.choose hrot3.2.2.2 hMI0
              (fun k hk => by rcases hFsub3 k hk with rfl | rfl | rfl <;> tauto)
              ⟨P1, ur3', L1, L3.reverse ++ I0 :: L2.reverse.reverse, u3', hq3_a, hK3_a, hL1'⟩
              ⟨P1 ++ a :: P3.reverse, P2' ++ [b], L1 ++ M0 :: L3.reverse, L2.reverse.reverse, y1, hq3_y2, rfl, hlen_y2⟩
            rw [← hrot3.2.2.1.choose_spec.2]; exact htar.1
        have hnd_a := (List.nodup_append.mp (hq0_sep ▸ hRq0.1)).2.1
        obtain ⟨ha_not, hnd_y1⟩ := List.nodup_cons.mp hnd_a
        have hnd_b : (b :: y2 :: P3).Nodup := (List.nodup_append.mp (show ((y1 :: P2') ++ b :: y2 :: P3).Nodup from hnd_y1)).2.1
        have hab_ne : a ≠ b := fun h => ha_not (h ▸ by simp)
        have hay2_ne : a ≠ y2 := fun h => ha_not (h ▸ by simp)
        have hby2_ne : b ≠ y2 := fun h => (List.nodup_cons.mp hnd_b).1 (h ▸ List.mem_cons_self)
        exact p9_cycle_no_triangle hC (by omega) J0 hab_ne hay2_ne hby2_ne
          (by rw [Sym2.eq_swap]; exact hba_J0) (by rw [Sym2.eq_swap]; exact hy2a_J0) hby2_J0
    -- Now `F.card = 4`! Therefore `F.biUnion (cycleNbrs · v0) = U.erase v0`!
    have hF_biEq : (F.biUnion fun c => cycleNbrs (C c) v0) = U.erase v0 :=
      Finset.eq_of_subset_of_card_le hF_sub (by rw [hF_biCard, hF_eq4, Finset.card_erase_of_mem hv0_U, hU_card])
    -- The first edge colour `c_first` of `K0` belongs to `F`, so some reachable `(q, L)` misses `c_first`!
    -- Induct on `Reachable9` to extract the first rotation with `P1 = []` (targeting `v0`) -> rainbow 9-cycle on `U`!
    have hfirst_change : ∃ (qcyc : List V) (Lcyc : List (Fin 9)) (M : Fin 9),
        Rainbow C qcyc Lcyc ∧ qcyc.toFinset = U ∧ Lcyc.length = 8 ∧ M ∉ Lcyc ∧
        ∃ hqc : qcyc ≠ [], qcyc.head hqc = v0 ∧ s(qcyc.getLast hqc, v0) ∈ cycleSteps (C M) := by
      cases hq0c : q0 with
      | nil => exact (hq0_ne hq0c).elim
      | cons u0 t0 =>
        cases t0 with
        | nil => rw [hq0c] at hq0_len; simp at hq0_len
        | cons u1 r0 =>
          cases hK0c : K0 with
          | nil => rw [hK0c] at hK0len; simp at hK0len
          | cons cfirst Krest =>
            have hu0_eq : u0 = v0 := by simp [v0, hq0c]
            have hcf_edge : s(v0, u1) ∈ cycleSteps (C cfirst) := by
              have hF := hq0c ▸ hK0c ▸ hRq0.2.2
              rw [steps_cons_cons] at hF
              cases hF with | cons h1 _ => simpa [hu0_eq] using h1
            have hu1_er : u1 ∈ U.erase v0 := Finset.mem_erase.mpr ⟨fun h => by
              have hnd := hq0c ▸ hRq0.1; exact (List.nodup_cons.mp hnd).1 (by simp [hu0_eq, h]),
              List.mem_toFinset.mpr (by rw [hq0c]; simp)⟩
            have hcf_in_F : cfirst ∈ F := by
              have hu1_bi : u1 ∈ F.biUnion fun c => cycleNbrs (C c) v0 := hF_biEq.symm ▸ hu1_er
              rcases Finset.mem_biUnion.mp hu1_bi with ⟨c, hcF, hwc⟩
              have hceq : c = cfirst := by
                by_contra hne; exact p9_span_edge_disjoint hC hne (mem_cycleNbrs_iff.mp hwc) hcf_edge
              exact hceq ▸ hcF
            obtain ⟨qend, Lend, hreach_end, hcf_not_end⟩ := (Finset.mem_filter.mp hcf_in_F).2
            -- Induction on `Reachable9`: if `L.head? ≠ some cfirst`, extract a rotation step with `P1 = []`!
            have hind : ∀ {q L}, Reachable9 C q0 K0 q L → L.head? ≠ some cfirst →
                ∃ (qcyc : List V) (Lcyc : List (Fin 9)) (M : Fin 9),
                  Rainbow C qcyc Lcyc ∧ qcyc.toFinset = U ∧ Lcyc.length = 8 ∧ M ∉ Lcyc ∧
                  ∃ hqc : qcyc ≠ [], qcyc.head hqc = v0 ∧ s(qcyc.getLast hqc, v0) ∈ cycleSteps (C M) := by
              intro q L hreach
              induction hreach with
              | base => intro hne; exact (hne (by rw [hK0c]; rfl)).elim
              | @rot P1r P2r ar br L1r L2r Ir Mr hprev hL1 hM hpne hedge ih =>
                intro hne_new
                cases P1r with
                | nil =>
                  obtain ⟨hRp, hfin, hlen, hpne', hphd⟩ := reachable9_props hRq0 hq0_ne hprev
                  have ha_eq_v0 : ar = v0 := by simpa using hphd
                  exact ⟨_, _, Mr, hRp, hfin, hlen.trans hK0len, hM, hpne', hphd, by simpa [ha_eq_v0] using hedge⟩
                | cons _ _ =>
                  have hL1_ne : L1r ≠ [] := by intro h0; rw [h0] at hL1; simp at hL1
                  have hhd_same : (L1r ++ Ir :: L2r).head? = (L1r ++ Mr :: L2r.reverse).head? := by
                    cases L1r with
                    | nil => exact (hL1_ne rfl).elim
                    | cons _ _ => simp
                  exact ih (by rwa [hhd_same])
            have hLend_hd : Lend.head? ≠ some cfirst := fun h => hcf_not_end (List.mem_of_head? h)
            exact hind hreach_end hLend_hd
    exact ⟨hq0_ne, hF_eq4, hF_biEq, fun c hc w hw => hHeadCl (Finset.mem_filter.mp hc).2.choose_spec.choose_spec.1
      (Finset.mem_filter.mp hc).2.choose_spec.choose_spec.2 w hw, hfirst_change⟩
  -- Step 2: Apply `hfree4_of_len8` to `(p0, L0)` to obtain the rainbow 9-cycle `(qcyc, Lcyc, M_cl)` on `U := p0.toFinset`!
  obtain ⟨hp0_ne', _, _, _, ⟨qcyc, Lcyc, Mcl, hRcyc, hqcycU, hLcyclen, hMcl, hqc_ne, hqc_hd, hqc_close⟩⟩ :=
    hfree4_of_len8 p0 L0 hR0 hL0len
  let U := p0.toFinset
  have hU_card : U.card = 9 := by rw [List.toFinset_card_of_nodup hR0.1, hp0_len]
  -- Step 3: For EVERY `w ∈ U`, rotating the rainbow 9-cycle `(qcyc, Lcyc ++ [Mcl])` to start at `w` gives a
  -- length-8 rainbow path on `U` starting at `w`, so by `hfree4_of_len8`, EVERY vertex `w ∈ U` has a 4-set
  -- `Fw : Finset (Fin 9)` whose `w`-neighbours are EXACTLY `U.erase w`!
  have hevery_w : ∀ w ∈ U, ∃ Fw : Finset (Fin 9),
      (Fw.biUnion fun c => cycleNbrs (C c) w) = U.erase w ∧
      (∀ c ∈ Fw, ∀ u, s(w, u) ∈ cycleSteps (C c) → u ∈ U) := by
    intro w hwU
    have hwq : w ∈ qcyc := List.mem_toFinset.mp (hqcycU.symm ▸ hwU)
    obtain ⟨A, B, hqeq⟩ := List.append_of_mem hwq
    by_cases hA : A = []
    · subst hA
      have hhd_w : qcyc.head hqc_ne = w := by simp [hqeq]
      obtain ⟨hqc', _, hbi, hcl, _⟩ := hfree4_of_len8 qcyc Lcyc hRcyc hLcyclen
      have hhd_eq : qcyc.head hqc' = w := hhd_w
      exact ⟨_, by simpa [hhd_eq, hqcycU] using hbi, fun c hc u hu => by
        dsimp only [U]; rw [← hqcycU]; exact hcl c hc u (by rw [hhd_eq]; exact hu)⟩
    · -- Rotate `qcyc = A ++ w :: B` to `qrot := (w :: B) ++ A`!
      have hst_sp : steps qcyc = steps (A ++ [w]) ++ steps (w :: B) := by
        have h1 := p9_steps_append_of_end (p := A ++ [w]) (q := w :: B) (v := w) (by simp) (by simp)
          (by simp) rfl
        rw [hqeq, show A ++ w :: B = (A ++ [w]) ++ (w :: B).tail by simp [List.append_assoc], h1]
      have hst_A : steps (A ++ [w]) = steps A ++ [s(A.getLast hA, w)] := by
        have haux : ∀ (l : List V) (hl : l ≠ []), steps (l ++ [w]) = steps l ++ [s(l.getLast hl, w)] := fun l hl => by
          induction l with
          | nil => exact (hl rfl).elim
          | cons u s ihs => cases s with
            | nil => simp [steps]
            | cons v s' => simp only [List.cons_append, steps_cons_cons, List.getLast_cons (List.cons_ne_nil v s')]; exact congrArg _ (ihs _)
        exact haux A hA
      rw [hst_A, List.append_assoc, List.singleton_append] at hst_sp
      obtain ⟨LA, c_drop, LB, hLeq, hLAlen, hFA, _, hFB⟩ := p9_forall₂_split_append_cons (hst_sp ▸ hRcyc.2.2)
      let qrot : List V := (w :: B) ++ A
      let Lrot : List (Fin 9) := LB ++ Mcl :: LA
      have hqrot_perm : qrot.Perm qcyc := by rw [hqeq]; exact List.perm_append_comm
      have hqrot_U : qrot.toFinset = U := by
        dsimp only [U]; rw [← hqcycU]; ext x; simp [List.mem_toFinset, hqrot_perm.mem_iff]
      have hqrot_st : steps qrot = steps (w :: B) ++ s((w :: B).getLast (by simp), A.head hA) :: steps A := by
        have h1 := p9_steps_append_of_end (p := w :: B) (q := (w :: B).getLast (by simp) :: A) (v := (w :: B).getLast (by simp))
          (by simp) (by simp) rfl rfl
        rw [show qrot = (w :: B) ++ ((w :: B).getLast (by simp) :: A).tail from rfl, h1, p9_steps_cons_ne hA]
      have hlast_wB : (w :: B).getLast (by simp) = qcyc.getLast hqc_ne := by
        have h1 : qcyc.getLast hqc_ne = (A ++ w :: B).getLast (by simp) := by congr 1
        rw [h1, List.getLast_append_of_ne_nil (by simp) (List.cons_ne_nil w B)]
      have hhd_A : A.head hA = qcyc.head hqc_ne := by
        have h1 : qcyc.head hqc_ne = (A ++ w :: B).head (by simp) := by congr 1
        rw [h1, List.head_append_of_ne_nil hA]
      have hRrot : Rainbow C qrot Lrot := by
        refine ⟨hqrot_perm.nodup_iff.mpr hRcyc.1, ?_, ?_⟩
        · have hnd := hLeq ▸ hRcyc.2.1
          rw [List.nodup_append] at hnd
          obtain ⟨hndA, hndcB, hdisj⟩ := hnd
          obtain ⟨_, hndB⟩ := List.nodup_cons.mp hndcB
          have hMA : Mcl ∉ LA := fun h => hMcl (hLeq ▸ List.mem_append_left _ h)
          have hMB : Mcl ∉ LB := fun h => hMcl (hLeq ▸ List.mem_append_right _ (List.mem_cons_of_mem c_drop h))
          rw [List.nodup_append]
          refine ⟨hndB, List.nodup_cons.mpr ⟨hMA, hndA⟩, fun x hxB y hyMA hxy => ?_⟩
          subst hxy
          rcases List.mem_cons.mp hyMA with rfl | hxA
          · exact hMB hxB
          · exact hdisj x hxA x (List.mem_cons_of_mem c_drop hxB) rfl
        · rw [hqrot_st, hlast_wB, hhd_A, hqc_hd]
          exact p9_forall₂_append hFB (List.Forall₂.cons hqc_close hFA)
      have hLrot_len : Lrot.length = 8 := by
        have := congrArg List.length hLeq; rw [hLcyclen] at this; simp [Lrot] at this ⊢; omega
      obtain ⟨hqr_ne, _, hbi, hcl, _⟩ := hfree4_of_len8 qrot Lrot hRrot hLrot_len
      have hqr_hd : qrot.head hqr_ne = w := rfl
      exact ⟨_, by simpa [hqr_hd, hqrot_U] using hbi, fun c hc u hu => by
        rw [← hqrot_U]; exact hcl c hc u (by rw [hqr_hd]; exact hu)⟩
  -- Step 4: Pick ANY colour `c0` with an edge inside `U` (the first edge of `p0`!).
  -- By `hevery_w`, `P u := u ∈ U ∧ ∃ v ∈ U, s(u, v) ∈ cycleSteps (C c0)` is CLOSED along `C c0`!
  -- By `cycle_closed_subset`, `S = (C c0).toFinset ⊆ U`, so `19 <= S.card <= U.card = 9`, CONTRADICTION!
  cases hp0c : p0 with
  | nil => exact (hp0_ne hp0c).elim
  | cons a0 t0 =>
    cases t0 with
    | nil => rw [hp0c] at hp0_len; simp at hp0_len
    | cons a1 r0 =>
      cases hL0c : L0 with
      | nil => rw [hL0c] at hL0len; simp at hL0len
      | cons c0 Lrest =>
        have ha0a1_c0 : s(a0, a1) ∈ cycleSteps (C c0) := by
          have hF := hp0c ▸ hL0c ▸ hR0.2.2
          rw [steps_cons_cons] at hF; cases hF with | cons h1 _ => exact h1
        have ha0U : a0 ∈ U := List.mem_toFinset.mpr (by rw [hp0c]; simp)
        have ha1U : a1 ∈ U := List.mem_toFinset.mpr (by rw [hp0c]; simp)
        have hclosed : ∀ u ∈ C c0, (u ∈ U ∧ ∃ v ∈ U, s(u, v) ∈ cycleSteps (C c0)) →
            ∀ w, s(u, w) ∈ cycleSteps (C c0) → (w ∈ U ∧ ∃ v ∈ U, s(w, v) ∈ cycleSteps (C c0)) := by
          intro u _ ⟨huU, v, hvU, huv⟩ w huw
          obtain ⟨Fu, hFubi, hFucl⟩ := hevery_w u huU
          have hvu : v ≠ u := fun h => not_mem_cycleNbrs_self_of_cycle (hC.1 c0).1 (hC.1 c0).2.1
            (mem_of_mem_cycleSteps huv).1 (mem_cycleNbrs_iff.mpr (by rw [h] at huv; exact huv))
          have hv_bi : v ∈ Fu.biUnion fun c => cycleNbrs (C c) u := hFubi.symm ▸ Finset.mem_erase.mpr ⟨hvu, hvU⟩
          rcases Finset.mem_biUnion.mp hv_bi with ⟨c, hcFu, hvc⟩
          have hceq : c = c0 := by
            by_contra hne; exact p9_span_edge_disjoint hC hne (mem_cycleNbrs_iff.mp hvc) huv
          have hc0Fu : c0 ∈ Fu := hceq ▸ hcFu
          have hwU : w ∈ U := hFucl c0 hc0Fu w huw
          exact ⟨hwU, u, huU, by rwa [Sym2.eq_swap]⟩
        have hall := cycle_closed_subset (hC.1 c0).1 (hC.1 c0).2.1
          (fun u => u ∈ U ∧ ∃ v ∈ U, s(u, v) ∈ cycleSteps (C c0))
          ⟨a0, (mem_of_mem_cycleSteps ha0a1_c0).1, ha0U, a1, ha1U, ha0a1_c0⟩ hclosed
        have hSsubU : S ⊆ U := fun u huS => (hall u (((hC.1 c0).2.2 u).mpr huS)).1
        have hc := Finset.card_le_card hSsubU
        omega

omit [Fintype V] in
private lemma p9_open_forall₂ {m : ℕ} {C : Fin m → List V}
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
  | @cons e i es' ls' he _ ih =>
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    obtain ⟨o, holen, hond, _, _, hobag⟩ := open_cycle_at_edge (hC_valid i).1 (hC_valid i).2 he
    obtain ⟨O', hO'len, hO'val, hO'bag⟩ := ih
    refine ⟨o :: O', by simp [hO'len], ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨by have := (hC_valid i).1; omega, hond⟩
      · exact hO'val q hq'
    · simp only [List.flatMap_cons, List.map_cons, ← Multiset.coe_add, ← Multiset.cons_coe]
      rw [hobag, ← hO'bag, Multiset.add_cons, Multiset.cons_add]; ac_rfl

/-- **Equal-Set Packet for `m = 9`:** Nine edge-disjoint simple cycles on the same vertex set
    decompose into at most `10` simple paths. -/
theorem equal_packet_m9 {C : List (List V)}
    (hcp : CyclePatch C) (hlen : C.length = 9)
    (heq : ∀ c1 ∈ C, ∀ c2 ∈ C, ∀ x, x ∈ c1 ↔ x ∈ c2) :
    PathCover (cyclesBag C) 10 := by
  let f : Fin 9 → List V := fun i => C[i.1]'(by omega)
  have hofFn : List.ofFn f = C := by
    refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
    simp only [List.getElem_ofFn, f]
  let c0 : List V := f 0
  have hc0_mem : c0 ∈ C := List.getElem_mem (by omega)
  let S : Finset V := c0.toFinset
  have hSpan : SpanningCycles S f := by
    refine ⟨fun i => ?_, hofFn.symm ▸ hcp.2⟩
    have hi_mem : f i ∈ C := List.getElem_mem (by omega)
    obtain ⟨h1, h2⟩ := hcp.1 (f i) hi_mem
    exact ⟨h1, h2, fun x => by simpa only [S, List.mem_toFinset] using heq (f i) hi_mem c0 hc0_mem x⟩
  obtain ⟨p, labels, hR, hllen⟩ := rainbow_m9 hSpan
  have hp2 : 2 ≤ p.length := by have := hR.2.2.length_eq; rw [steps_length, hllen] at this; omega
  obtain ⟨O, hOlen, hOval, hObag⟩ := p9_open_forall₂ (fun i => ⟨(hSpan.1 i).1, (hSpan.1 i).2.1⟩) hR.2.2
  have hperm_idx : labels.Perm (List.finRange 9) := by
    have hfin : labels.toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [List.toFinset_card_of_nodup hR.2.1, hllen]; simp
    rw [List.perm_iff_count]; intro i
    have hm : i ∈ labels := List.mem_toFinset.mp (hfin ▸ Finset.mem_univ i)
    rw [le_antisymm (List.nodup_iff_count_le_one.mp hR.2.1 i) (List.count_pos_iff.mpr hm),
        le_antisymm (List.nodup_iff_count_le_one.mp (List.nodup_finRange 9) i) (List.count_pos_iff.mpr (List.mem_finRange i))]
  have hperm_C : (labels.map f).Perm C := by
    rw [← hofFn, List.ofFn_eq_map]; exact hperm_idx.map f
  have hbag_eq : (↑((labels.map f).flatMap cycleSteps) : Multiset (Sym2 V)) = cyclesBag C :=
    Multiset.coe_eq_coe.mpr (p9_list_perm_flatMap hperm_C cycleSteps)
  refine ⟨p :: O, by simp [hOlen, hllen], ?_, ?_⟩
  · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'; exact ⟨hp2, hR.1⟩; exact hOval q hq'
  · simp only [List.flatMap_cons, ← Multiset.coe_add]; rw [add_comm, hObag, hbag_eq]

/-- **Packet of Nine (`MANUSCRIPT.md` Part III):** Between `1` and `9` edge-disjoint simple cycles
    sharing a vertex `x` decompose into at most `C.length + 1` simple paths. -/
theorem packet9 {C : List (List V)} {x : V}
    (hcp : CyclePatch C) (hcom : Common x C) (h1 : 1 ≤ C.length) (h9 : C.length ≤ 9) :
    PathCover (cyclesBag C) (C.length + 1) := by
  by_cases h7 : C.length ≤ 7
  · exact packet7 hcp hcom h1 h7
  · -- `C.length = 8` or `C.length = 9`!
    by_cases heq : ∀ c1 ∈ C, ∀ c2 ∈ C, ∀ w : V, w ∈ c1 ↔ w ∈ c2
    · by_cases h8 : C.length ≤ 8
      · exact equal_packet_list hcp h1 h8 heq
      · have hlen9 : C.length = 9 := by omega
        simpa [hlen9] using equal_packet_m9 hcp hlen9 heq
    · -- Unequal vertex sets: exact same intersection-boundary split as `packet7` -> `[z, v]` + `6` or `7` cycles!
      have hex_out : ∃ S ∈ C, ∃ w ∈ S, ¬ (∀ R ∈ C, w ∈ R) := by
        push Not at heq
        obtain ⟨c1, hc1, c2, hc2, w, hne⟩ := heq
        rcases hne with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
        · exact ⟨c1, hc1, w, hw1, fun hall => hw2 (hall c2 hc2)⟩
        · exact ⟨c2, hc2, w, hw2, fun hall => hw1 (hall c1 hc1)⟩
      obtain ⟨S, hS_in, w0, hw0S, hw0_out⟩ := hex_out
      have hS := hcp.1 S hS_in
      have hex_exit : ∃ v ∈ S, (∀ R ∈ C, v ∈ R) ∧ ∃ u : V, s(v, u) ∈ cycleSteps S ∧ ¬ (∀ R ∈ C, u ∈ R) := by
        by_contra hclosed; push Not at hclosed
        exact hw0_out (cycle_closed_subset hS.1 hS.2 (fun y => ∀ R ∈ C, y ∈ R) ⟨x, hcom S hS_in, hcom⟩ hclosed w0 hw0S)
      obtain ⟨v, _, hv_all, u, hSvu, hu_not_all⟩ := hex_exit
      push Not at hu_not_all
      obtain ⟨T, hT_in, hu_notT⟩ := hu_not_all
      have hTS : T ≠ S := fun h => hu_notT (h ▸ (mem_of_mem_cycleSteps hSvu).2)
      obtain ⟨C', hperm, hC'len⟩ := p9_extract_two hS_in hT_in hTS.symm
      have hT := hcp.1 T hT_in
      obtain ⟨z, _, _, _, _, hzv, _, hznbr⟩ := cycle_two_nbrs hT.1 hT.2 (hv_all T hT_in)
      have hTvz : s(v, z) ∈ cycleSteps T := (hznbr z).mpr (Or.inl rfl)
      obtain ⟨oS, hoSlen, hoSnd, _, _, hoSbag⟩ := open_cycle_at_edge hS.1 hS.2 hSvu
      obtain ⟨oT, hoTlen, hoTnd, hoTm, ⟨hoTne, hoThd, _⟩, hoTbag⟩ := open_cycle_at_edge hT.1 hT.2 hTvz
      have hu_notoT : u ∉ oT := fun h => hu_notT ((hoTm u).mp h)
      have hsteps_uoT : steps (u :: oT) = s(u, v) :: steps oT := by
        cases oT with
        | nil => exact (hoTne rfl).elim
        | cons a t => have hav : a = v := by simpa using hoThd
                      subst hav; rfl
      have hbag_eq : ↑(steps oS) + (↑(steps (u :: oT)) + bag [z, v] C') = cyclesBag C := by
        rw [cyclesBag_perm hperm]
        simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add, hsteps_uoT,
          steps_cons_cons, steps_singleton, ← Multiset.cons_coe, Multiset.coe_nil,
          hoSbag, hoTbag, Sym2.eq_swap (a := u) (b := v), Sym2.eq_swap (a := z) (b := v)]
        simp only [Multiset.cons_add, Multiset.add_cons, Multiset.zero_add]
      have hpatch' : Patch [z, v] C' := by
        refine ⟨by simp, by simp [hzv], p9_cyclePatch_tail (p9_cyclePatch_tail (cyclePatch_perm hcp hperm)), ?_⟩
        have hnd := hcp.2; rw [← hbag_eq] at hnd
        exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnd).2.1).2.1
      have hcom' : Common v C' := fun c hc =>
        hv_all c (hperm.mem_iff.mpr (List.mem_cons_of_mem S (List.mem_cons_of_mem T hc)))
      have hrem : PathCover (bag [z, v] C') (C'.length + 1) := by
        by_cases h8 : C.length = 8
        · have hC'6 : C'.length = 6 := by omega
          simpa [hC'6] using edge_six_cycles hpatch' hcom' hC'6
        · have hC'7 : C'.length = 7 := by omega
          simpa [hC'7] using edge_seven_cycles hpatch' hcom' hC'7
      have hcov_all : PathCover (cyclesBag C) (C'.length + 1 + 1 + 1) := by
        rw [← hbag_eq]
        exact pathCover_cons (by omega) hoSnd
          (pathCover_cons (by simp only [List.length_cons]; omega)
            (List.nodup_cons.mpr ⟨hu_notoT, hoTnd⟩) hrem)
      exact pathCover_mono hcov_all (by omega)

/-- **9-Batching:** any `s` edge-disjoint cycles sharing a vertex `x` decompose into at most
    `s + (s + 8) / 9` simple paths (zero paths when `s = 0`). -/
theorem batch9 {C : List (List V)} {x : V}
    (hcp : CyclePatch C) (hcom : Common x C) :
    PathCover (cyclesBag C) (C.length + (C.length + 8) / 9) := by
  suffices h : ∀ n : ℕ, ∀ C : List (List V), C.length = n →
      CyclePatch C → Common x C → PathCover (cyclesBag C) (n + (n + 8) / 9) from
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
    · by_cases h9 : n ≤ 9
      · exact pathCover_mono (packet9 hcp hcom (by omega) (by omega)) (by omega)
      · let C1 := C.take 9
        let C2 := C.drop 9
        have hsplit : C1 ++ C2 = C := List.take_append_drop 9 C
        have hlen1 : C1.length = 9 := by simp [C1, hlen]; omega
        have hlen2 : C2.length = n - 9 := by simp [C2, hlen]
        have hbag_split : cyclesBag C = cyclesBag C1 + cyclesBag C2 := by
          conv_lhs => rw [← hsplit]
          simp only [cyclesBag, List.flatMap_append, ← Multiset.coe_add]
        have hnd_split : (cyclesBag C1).Nodup ∧ (cyclesBag C2).Nodup := by
          have hnd := hcp.2; rw [hbag_split] at hnd
          exact ⟨(Multiset.nodup_add.mp hnd).1, (Multiset.nodup_add.mp hnd).2.1⟩
        have hcp1 : CyclePatch C1 := ⟨fun c hc => hcp.1 c (hsplit ▸ List.mem_append_left C2 hc), hnd_split.1⟩
        have hcp2 : CyclePatch C2 := ⟨fun c hc => hcp.1 c (hsplit ▸ List.mem_append_right C1 hc), hnd_split.2⟩
        have hcom1 : Common x C1 := fun c hc => hcom c (hsplit ▸ List.mem_append_left C2 hc)
        have hcom2 : Common x C2 := fun c hc => hcom c (hsplit ▸ List.mem_append_right C1 hc)
        have hcov1 : PathCover (cyclesBag C1) 10 := by simpa [hlen1] using packet9 hcp1 hcom1 (by omega) (by omega)
        have hcov2 := ih (n - 9) (by omega) C2 hlen2 hcp2 hcom2
        rw [hbag_split]
        exact pathCover_mono (pathCover_add hcov1 hcov2) (by omega)

/-- **Star + 9-Batching Lift (`MANUSCRIPT.md` Part III):** deleting a star `xZ` (where all leaves of `Z`
    are positive even in `G` and all remaining neighbours of `x` are odd in `G`) lifts back with at most
    `(Z.card / 2 + 8) / 9` extra paths! -/
theorem star_batch9_lift {G : SimpleGraph V} {x : V} {Z : Finset V}
    (hZ : Z ⊆ nbr G x)
    (hZeven : ∀ z ∈ Z, 0 < (nbr G z).card ∧ (nbr G z).card % 2 = 0)
    (hXodd : ∀ y ∈ nbr G x, y ∉ Z → (nbr G y).card % 2 = 1) :
    Lift (deleteStar G x Z) G ((Z.card / 2 + 8) / 9) := by
  intro P hP
  let H := deleteStar G x Z
  have hxZ : x ∉ Z := fun hx => ((mem_nbr G).mp (hZ hx)).ne rfl
  have hfresh : FreshStar H x Z := ⟨hxZ, fun z hz h => h.2 ⟨z, hz, rfl⟩⟩
  have hends : ∀ v ∈ nbr H x ∪ Z, 0 < ends P v := by
    intro v hv
    apply odd_imp_ends_pos ((pathDecomposition_iff_mixed_nil H P).mp hP)
    rcases mem_union.mp hv with hv_nbr | hvZ
    · have hGv : G.Adj x v := ((mem_nbr H).mp hv_nbr).1
      have hv_notZ : v ∉ Z := fun h => ((mem_nbr H).mp hv_nbr).2 ⟨v, h, rfl⟩
      change (nbr (deleteStar G x Z) v).card % 2 = 1
      rw [card_nbr_deleteStar hZ v, if_neg hGv.ne.symm, if_neg hv_notZ]
      exact hXodd v ((mem_nbr G).mpr hGv) hv_notZ
    · have hvx : v ≠ x := fun h => hxZ (h ▸ hvZ)
      change (nbr (deleteStar G x Z) v).card % 2 = 1
      rw [card_nbr_deleteStar hZ v, if_neg hvx, if_pos hvZ]
      have := hZeven v hvZ; omega
  obtain ⟨R, C, hm, hcom, hlen_sum, hC_le, _⟩ := star hP hfresh hends
  rw [addStar_deleteStar_eq hZ] at hm
  have hcov : PathCover (cyclesBag C) (C.length + (C.length + 8) / 9) :=
    batch9 (cyclePatch_of_mixed hm) hcom
  obtain ⟨P', hP', hP'len⟩ := pathDecomposition_of_mixed_cover hm hcov
  refine ⟨P', hP', ?_⟩
  have hCle' : C.length ≤ Z.card / 2 := by omega
  have hdiv : (C.length + 8) / 9 ≤ (Z.card / 2 + 8) / 9 := Nat.div_le_div_right (by omega)
  omega

/-- Unified wrapper: `[u, x]` + `<= 7` cycles through `x` -> `<= C.length + 1` paths. -/
theorem edge_le7_cycles {u x : V} {C : List (List V)}
    (hpatch : Patch [u, x] C) (hcom : Common x C) (hle : C.length ≤ 7) :
    PathCover (bag [u, x] C) (C.length + 1) := by
  by_cases h0 : C.length = 0
  · cases C with
    | nil => exact ⟨[[u, x]], by simp, by simp [hpatch.2.1], by simp [bag, cyclesBag]⟩
    | cons _ _ => simp at h0
  · by_cases h4 : C.length ≤ 4
    · exact short hpatch (by simp) hcom (by omega) (by simp) (by simp; omega)
    · by_cases h5 : C.length = 5
      · simpa [h5] using five_edge hpatch hcom h5
      · by_cases h6 : C.length = 6
        · simpa [h6] using edge_six_cycles hpatch hcom h6
        · have h7 : C.length = 7 := by omega
          simpa [h7] using edge_seven_cycles hpatch hcom h7

/-- Unified wrapper: `[u, v, x]` + `<= 6` cycles through `x` -> `<= C.length + 1` paths. -/
theorem path3_le6_cycles {u v x : V} {C : List (List V)}
    (hpatch : Patch [u, v, x] C) (hcom : Common x C) (hle : C.length ≤ 6) :
    PathCover (bag [u, v, x] C) (C.length + 1) := by
  by_cases h0 : C.length = 0
  · cases C with
    | nil => exact ⟨[[u, v, x]], by simp, by simp [hpatch.2.1], by simp [bag, cyclesBag]⟩
    | cons _ _ => simp at h0
  · by_cases h3 : C.length ≤ 3
    · exact short hpatch (by simp) hcom (by omega) (by simp) (by simp; omega)
    · by_cases h4 : C.length = 4
      · simpa [h4] using path3_four_cycles hpatch hcom h4
      · by_cases h5 : C.length = 5
        · simpa [h5] using path3_five_cycles hpatch hcom h5
        · have h6 : C.length = 6 := by omega
          simpa [h6] using path3_six_cycles hpatch hcom h6

/-- Unified wrapper: `[a, b, c, d]` + `<= 4` cycles through internal `b` or `c` -> `<= C.length + 1` paths. -/
theorem path4_le4_cycles {a b c d : V} {C : List (List V)}
    (hpatch : Patch [a, b, c, d] C) (hcom : Common b C ∨ Common c C) (hle : C.length ≤ 4) :
    PathCover (bag [a, b, c, d] C) (C.length + 1) := by
  by_cases h0 : C.length = 0
  · cases C with
    | nil => exact ⟨[[a, b, c, d]], by simp, by simp [hpatch.2.1], by simp [bag, cyclesBag]⟩
    | cons _ _ => simp at h0
  · by_cases h2 : C.length ≤ 2
    · rcases hcom with hb | hc
      · exact short hpatch (by simp) hb (by omega) (by simp) (by simp; omega)
      · exact short hpatch (by simp) hc (by omega) (by simp) (by simp; omega)
    · by_cases h3 : C.length = 3
      · match C with
        | [C0, C1, C2] =>
          let Cf : Fin 3 → List V := fun k => match k with | ⟨0, _⟩ => C0 | ⟨1, _⟩ => C1 | ⟨2, _⟩ => C2
          have hCfeq : [Cf 0, Cf 1, Cf 2] = [C0, C1, C2] := rfl
          rcases hcom with hb | hc
          · rw [← bag_reverse, ← hCfeq]
            exact path4_three_cycles (by simpa [hCfeq] using patch_reverse hpatch)
              (fun k => hb (Cf k) (by rw [← hCfeq]; fin_cases k <;> simp))
          · rw [← hCfeq]
            exact path4_three_cycles (hCfeq ▸ hpatch)
              (fun k => hc (Cf k) (by rw [← hCfeq]; fin_cases k <;> simp))
        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at h3
      · have h4 : C.length = 4 := by omega
        match C with
        | [C0, C1, C2, C3] =>
          let Cf : Fin 4 → List V := fun k => match k with | ⟨0, _⟩ => C0 | ⟨1, _⟩ => C1 | ⟨2, _⟩ => C2 | ⟨3, _⟩ => C3
          have hCfeq : [Cf 0, Cf 1, Cf 2, Cf 3] = [C0, C1, C2, C3] := rfl
          rw [← hCfeq]
          exact path4_four_cycles (hCfeq ▸ hpatch) (hcom.elim
            (fun hb => Or.inl fun k => hb (Cf k) (by rw [← hCfeq]; fin_cases k <;> simp))
            (fun hc => Or.inr fun k => hc (Cf k) (by rw [← hCfeq]; fin_cases k <;> simp)))
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h4

end PacketNine

end
end Gallai
