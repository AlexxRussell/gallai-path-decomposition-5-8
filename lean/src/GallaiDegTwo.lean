import GallaiBridge

/-!
# GallaiDegTwo: Touch Lemma and Degree-Two Even-Neighbour Reductions

Proves `touch` (covering a simple path plus vertex-disjoint cycles meeting it once each)
and `degree_two` (open and closed reductions when at least two degree-2 vertices have
both neighbours even).
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Cycle Support and Degree-Two Even-Neighbour Definitions -/

def IsCycleSupport {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  0 < edgeCount G ∧ ∀ x ∈ active G, (nbr G x).card = 2

def evenActive {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter fun x => 0 < (nbr G x).card ∧ (nbr G x).card % 2 = 0

def evenNbr {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : Finset V :=
  (nbr G x).filter fun y => y ∈ evenActive G

def degTwoEvenSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter fun x => (nbr G x).card = 2 ∧ (evenNbr G x).card = 2

private lemma mem_evenActive {V : Type*} [Fintype V] {G : SimpleGraph V} {x : V} :
    x ∈ evenActive G ↔ 0 < (nbr G x).card ∧ (nbr G x).card % 2 = 0 := by
  simp [evenActive]

private lemma nbr_even_of_mem_degTwoEvenSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x y : V} (hx : x ∈ degTwoEvenSet G) (hy : G.Adj x y) :
    y ∈ evenActive G := by
  have hx' : (nbr G x).card = 2 ∧ (evenNbr G x).card = 2 := (mem_filter.mp hx).2
  have hsub : evenNbr G x ⊆ nbr G x := filter_subset _ _
  have heq : evenNbr G x = nbr G x :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hy_mem : y ∈ evenNbr G x := heq ▸ (mem_nbr G).mpr hy
  exact (mem_filter.mp hy_mem).2

private lemma card_nbr_of_mem_degTwoEvenSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x : V} (hx : x ∈ degTwoEvenSet G) : (nbr G x).card = 2 :=
  (mem_filter.mp hx).2.1

private lemma mem_active_of_mem_degTwoEvenSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x : V} (hx : x ∈ degTwoEvenSet G) : x ∈ active G := by
  simp only [active, mem_filter, mem_univ, true_and]
  have h := card_nbr_of_mem_degTwoEvenSet hx
  omega

private lemma edgeSet_mono {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {e : Sym2 V} (he : e ∈ H.edgeSet) : e ∈ G.edgeSet := by
  rcases sym2_exists_eq e with ⟨u, v, rfl⟩
  exact hle he

private lemma head_eq_of_eq {α : Type*} {l1 l2 : List α} (h : l1 = l2)
    (h1 : l1 ≠ []) (h2 : l2 ≠ []) : l1.head h1 = l2.head h2 := by
  subst h; rfl

private lemma getLast_eq_of_eq {α : Type*} {l1 l2 : List α} (h : l1 = l2)
    (h1 : l1 ≠ []) (h2 : l2 ≠ []) : l1.getLast h1 = l2.getLast h2 := by
  subst h; rfl

/-! ## Section 2: The `touch` Covering Lemma -/

private lemma touch_aux {V : Type*} {p : List V} (hp_len : 2 ≤ p.length) (hp_nd : p.Nodup) :
    ∀ (C : List (List V)),
      (∀ c ∈ C, 3 ≤ c.length ∧ c.Nodup) →
      (∀ (i j : Fin C.length), i ≠ j → ∀ v, v ∈ C.get i → v ∉ C.get j) →
      (∀ c ∈ C, ∃! v, v ∈ c ∧ v ∈ p) →
      ∃ P : List (List V),
        P.length = C.length + 1 ∧
        (∀ q ∈ P, 2 ≤ q.length ∧ q.Nodup) ∧
        (↑(P.flatMap steps) : Multiset (Sym2 V)) = bag p C ∧
        (∀ v : V, (∃ q ∈ P, v ∈ q) ↔ v ∈ p ∨ ∃ c ∈ C, v ∈ c) := by
  intro C
  induction C with
  | nil =>
    intro _ _ _
    refine ⟨[p], by simp, ?_, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨hp_len, hp_nd⟩
    · simp [bag, cyclesBag]
    · intro v
      simp
  | cons c C' ih =>
    intro hC hdisj huniq
    have hc : 3 ≤ c.length ∧ c.Nodup := hC c List.mem_cons_self
    have hC' : ∀ c' ∈ C', 3 ≤ c'.length ∧ c'.Nodup :=
      fun c' hc' => hC c' (List.mem_cons_of_mem c hc')
    have hdisj' : ∀ (i j : Fin C'.length), i ≠ j → ∀ v, v ∈ C'.get i → v ∉ C'.get j := by
      intro i j hij v hvi hvj
      exact hdisj i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) v hvi hvj
    have huniq' : ∀ c' ∈ C', ∃! v, v ∈ c' ∧ v ∈ p :=
      fun c' hc' => huniq c' (List.mem_cons_of_mem c hc')
    have hc_disj : ∀ c' ∈ C', ∀ v, v ∈ c → v ∉ c' := by
      intro c' hc' v hvc hvc'
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc'
      exact hdisj ⟨0, Nat.succ_pos _⟩ j.succ (Fin.succ_ne_zero j).symm v hvc hvc'
    obtain ⟨P', hP'len, hP'valid, hP'bag, hP'verts⟩ := ih hC' hdisj' huniq'
    obtain ⟨w, ⟨hwc, hwp⟩, hw_uniq⟩ := huniq c List.mem_cons_self
    have hc_other_not_P' : ∀ u ∈ c, u ≠ w → ∀ q ∈ P', u ∉ q := by
      intro u huc huw q hq huq
      have hmem := (hP'verts u).mp ⟨q, hq, huq⟩
      rcases hmem with hup | ⟨c', hc', huc'⟩
      · exact huw (hw_uniq u ⟨huc, hup⟩)
      · exact hc_disj c' hc' u huc huc'
    obtain ⟨q, hqP', hwq⟩ := (hP'verts w).mpr (Or.inl hwp)
    obtain ⟨P1, P2, hP'eq⟩ := List.append_of_mem hqP'
    have hq_valid := hP'valid q hqP'
    obtain ⟨L, R, hqeq, hwL, hwR, hLnd, hRnd, _⟩ := split_at_mem hq_valid.2 hwq
    obtain ⟨c', y, z, M, hc'eq, _, hc'nd, hc'mem, hc'bag⟩ :=
      cycle_rotate_to_head hc.1 hc.2 hwc
    let X : List V := y :: M ++ [z]
    have hc'_wX : c' = w :: X := by simpa [X] using hc'eq
    have hc'ne : c' ≠ [] := by rw [hc'_wX]; exact List.cons_ne_nil _ _
    have hc'hd : c'.head hc'ne = w := by simp [hc'_wX]
    have hc'lst : c'.getLast hc'ne = z := by simp [hc'eq]
    have hzw : z ≠ w := by
      have hnd1 := (List.nodup_cons.mp (hc'_wX ▸ hc'nd)).1
      intro hEq
      apply hnd1
      rw [← hEq]
      simp [X]
    have hzc : z ∈ c := (hc'mem z).mp (by simp [hc'eq])
    let q1 : List V := L ++ c'
    let q2 : List V := z :: w :: R
    let P : List (List V) := P1 ++ q1 :: q2 :: P2
    have hq1_len : 2 ≤ q1.length := by
      simp only [q1, hc'eq, List.length_append, List.length_cons]
      omega
    have hq2_len : 2 ≤ q2.length := by
      simp only [q2, List.length_cons]
      omega
    have hq1_nd : q1.Nodup := by
      rw [List.nodup_append]
      refine ⟨hLnd, hc'nd, fun a haL b hbc' hab => ?_⟩
      subst hab
      have hac : a ∈ c := (hc'mem a).mp hbc'
      by_cases haw : a = w
      · exact hwL (haw ▸ haL)
      · exact hc_other_not_P' a hac haw q hqP' (by rw [hqeq]; exact List.mem_append_left _ haL)
    have hq2_nd : q2.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hwR, hRnd⟩⟩
      intro hz_wR
      rcases List.mem_cons.mp hz_wR with hEq | hzR
      · exact hzw hEq
      · exact hc_other_not_P' z hzc hzw q hqP'
          (by rw [hqeq]; exact List.mem_append_right _ (List.mem_cons_of_mem w hzR))
    have hsteps_pair :
        (↑(steps q1) : Multiset (Sym2 V)) + ↑(steps q2) =
          ↑(steps q) + ↑(cycleSteps c) := by
      have hsq : steps q = steps (L ++ [w]) ++ steps (w :: R) := by
        rw [hqeq, steps_append_cons]
      have hsq1 : steps q1 = steps (L ++ [w]) ++ steps c' := by
        change steps (L ++ c') = steps (L ++ [w]) ++ steps c'
        rw [hc'_wX, steps_append_cons]
      have hsq2 : steps q2 = s(z, w) :: steps (w :: R) := rfl
      have hsc : (↑(cycleSteps c) : Multiset (Sym2 V)) = ↑(steps c') + ↑[s(z, w)] := by
        rw [← hc'bag, cycleSteps_eq_snoc hc'ne, hc'hd, hc'lst]
        simp [← Multiset.coe_add]
      rw [hsq, hsq1, hsq2, hsc]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil,
        Multiset.add_cons, Multiset.add_zero]
      ac_rfl
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · simp only [P, List.length_append, List.length_cons]
      rw [hP'eq, List.length_append, List.length_cons] at hP'len
      omega
    · intro r hr
      simp only [P, List.mem_append, List.mem_cons] at hr
      rcases hr with hr1 | rfl | rfl | hr2
      · exact hP'valid r (by rw [hP'eq]; exact List.mem_append_left _ hr1)
      · exact ⟨hq1_len, hq1_nd⟩
      · exact ⟨hq2_len, hq2_nd⟩
      · exact hP'valid r (by rw [hP'eq]; exact List.mem_append_right _ (List.mem_cons_of_mem q hr2))
    · have hflatP : (↑(P.flatMap steps) : Multiset (Sym2 V)) =
          ↑(P1.flatMap steps) + (↑(steps q1) + ↑(steps q2)) + ↑(P2.flatMap steps) := by
        simp only [P, List.flatMap_append, List.flatMap_cons, ← Multiset.coe_add]
        ac_rfl
      have hflatP' : (↑(P'.flatMap steps) : Multiset (Sym2 V)) =
          ↑(P1.flatMap steps) + ↑(steps q) + ↑(P2.flatMap steps) := by
        rw [hP'eq]
        simp only [List.flatMap_append, List.flatMap_cons, ← Multiset.coe_add]
        ac_rfl
      rw [hflatP, hsteps_pair]
      have hrearr :
          (↑(P1.flatMap steps) : Multiset (Sym2 V)) + (↑(steps q) + ↑(cycleSteps c)) +
              ↑(P2.flatMap steps) =
            (↑(P1.flatMap steps) + ↑(steps q) + ↑(P2.flatMap steps)) + ↑(cycleSteps c) := by
        ac_rfl
      rw [hrearr, ← hflatP', hP'bag]
      simp only [bag, cyclesBag, List.flatMap_cons, ← Multiset.coe_add]
      ac_rfl
    · intro v
      have hpair_mem : v ∈ q1 ∨ v ∈ q2 ↔ v ∈ q ∨ v ∈ c := by
        simp only [q1, q2, hqeq, List.mem_append, List.mem_cons, hc'mem]
        constructor
        · rintro ((hL | hc_v) | (rfl | rfl | hR))
          · exact Or.inl (Or.inl hL)
          · exact Or.inr hc_v
          · exact Or.inr hzc
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr hR))
        · rintro ((hL | rfl | hR) | hc_v)
          · exact Or.inl (Or.inl hL)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr hR))
          · exact Or.inl (Or.inr hc_v)
      have hP_iff : (∃ r ∈ P, v ∈ r) ↔ (∃ r ∈ P', v ∈ r) ∨ v ∈ c := by
        have h1 : (∃ r ∈ P, v ∈ r) ↔
            (∃ r ∈ P1, v ∈ r) ∨ (v ∈ q1 ∨ v ∈ q2) ∨ (∃ r ∈ P2, v ∈ r) := by
          simp only [P, List.mem_append, List.mem_cons]
          constructor
          · rintro ⟨r, hr1 | rfl | rfl | hr2, hvr⟩
            · exact Or.inl ⟨r, hr1, hvr⟩
            · exact Or.inr (Or.inl (Or.inl hvr))
            · exact Or.inr (Or.inl (Or.inr hvr))
            · exact Or.inr (Or.inr ⟨r, hr2, hvr⟩)
          · rintro (⟨r, hr1, hvr⟩ | (h1 | h2) | ⟨r, hr2, hvr⟩)
            · exact ⟨r, Or.inl hr1, hvr⟩
            · exact ⟨q1, Or.inr (Or.inl rfl), h1⟩
            · exact ⟨q2, Or.inr (Or.inr (Or.inl rfl)), h2⟩
            · exact ⟨r, Or.inr (Or.inr (Or.inr hr2)), hvr⟩
        have h2 : (∃ r ∈ P', v ∈ r) ↔
            (∃ r ∈ P1, v ∈ r) ∨ v ∈ q ∨ (∃ r ∈ P2, v ∈ r) := by
          rw [hP'eq]
          simp only [List.mem_append, List.mem_cons]
          constructor
          · rintro ⟨r, hr1 | rfl | hr2, hvr⟩
            · exact Or.inl ⟨r, hr1, hvr⟩
            · exact Or.inr (Or.inl hvr)
            · exact Or.inr (Or.inr ⟨r, hr2, hvr⟩)
          · rintro (⟨r, hr1, hvr⟩ | hq_v | ⟨r, hr2, hvr⟩)
            · exact ⟨r, Or.inl hr1, hvr⟩
            · exact ⟨q, Or.inr (Or.inl rfl), hq_v⟩
            · exact ⟨r, Or.inr (Or.inr hr2), hvr⟩
        rw [h1, h2, hpair_mem]
        constructor
        · rintro (h | (hqv | hcv) | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl hqv))
          · exact Or.inr hcv
          · exact Or.inl (Or.inr (Or.inr h))
        · rintro ((h | hqv | h) | hcv)
          · exact Or.inl h
          · exact Or.inr (Or.inl (Or.inl hqv))
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl (Or.inr hcv))
      rw [hP_iff, hP'verts v]
      simp only [List.mem_cons]
      constructor
      · rintro ((hp_v | ⟨c', hc', hvc'⟩) | hvc)
        · exact Or.inl hp_v
        · exact Or.inr ⟨c', Or.inr hc', hvc'⟩
        · exact Or.inr ⟨c, Or.inl rfl, hvc⟩
      · rintro (hp_v | ⟨c', rfl | hc', hvc'⟩)
        · exact Or.inl (Or.inl hp_v)
        · exact Or.inr hvc'
        · exact Or.inl (Or.inr ⟨c', hc', hvc'⟩)

theorem touch {V : Type*} {G : SimpleGraph V} {p : List V} {C : List (List V)}
    (hp : SimplePath G p) (hC : ∀ c ∈ C, SimpleCycle G c)
    (hdisj : ∀ (i j : Fin C.length), i ≠ j → ∀ v, v ∈ C.get i → v ∉ C.get j)
    (huniq : ∀ c ∈ C, ∃! v, v ∈ c ∧ v ∈ p) :
    PathCover (bag p C) (C.length + 1) := by
  obtain ⟨P, hPlen, hPvalid, hPbag, _⟩ :=
    touch_aux hp.1 hp.2.1 C (fun c hc => ⟨(hC c hc).1, (hC c hc).2.1⟩) hdisj huniq
  exact ⟨P, le_of_eq hPlen, hPvalid, hPbag⟩

/-! ## Section 3: Degree-Deletion, Triangle Component & Path Helpers -/

private lemma card_nbr_deleteEdges_list {V : Type*} [Fintype V] {G : SimpleGraph V}
    {es : List (Sym2 V)} (hnd : es.Nodup) (hsub : ∀ e ∈ es, e ∈ G.edgeSet) (v : V) :
    (nbr (deleteEdges G {e | e ∈ es}) v).card + es.countP (fun e => decide (v ∈ e)) =
      (nbr G v).card := by
  set H := deleteEdges G {e | e ∈ es}
  have hsub_nbr : nbr H v ⊆ nbr G v := fun w hw =>
    (mem_nbr G).mpr ((mem_nbr H).mp hw).1
  have hcard_sdiff : (nbr G v \ nbr H v).card + (nbr H v).card = (nbr G v).card :=
    Finset.card_sdiff_add_card_eq_card hsub_nbr
  have hcount_eq : (nbr G v \ nbr H v).card = es.countP (fun e => decide (v ∈ e)) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hwG, hwH⟩ := mem_sdiff.mp hw
      have hadj : G.Adj v w := (mem_nbr G).mp hwG
      have hmem : s(v, w) ∈ es := by
        by_contra hnot
        exact hwH ((mem_nbr H).mpr ⟨hadj, hnot⟩)
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨hmem, Sym2.mem_mk_left v w⟩
    · intro w1 _ w2 _ hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
      obtain ⟨hees, hve⟩ := he
      rcases sym2_exists_eq e with ⟨a, b, rfl⟩
      have hadj : G.Adj a b := hsub s(a, b) hees
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · refine ⟨b, mem_sdiff.mpr ⟨(mem_nbr G).mpr hadj, fun h => ((mem_nbr H).mp h).2 hees⟩, rfl⟩
      · refine ⟨a, mem_sdiff.mpr ⟨(mem_nbr G).mpr hadj.symm, fun h => ?_⟩, Sym2.eq_swap⟩
        have hnot := ((mem_nbr H).mp h).2
        rw [Sym2.eq_swap] at hnot
        exact hnot hees
  omega

private lemma triangleComponent_disjoint {V : Type*} {G : SimpleGraph V} {S1 S2 : Finset V}
    (h1 : TriangleComponent G S1) (h2 : TriangleComponent G S2) (hne : S1 ≠ S2) :
    Disjoint S1 S2 := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  apply hne
  ext y
  by_cases hyx : y = x
  · subst hyx; exact ⟨fun _ => hx2, fun _ => hx1⟩
  · exact ⟨fun hy1 => ((h2.2 x hx2 y).mp ((h1.2 x hx1 y).mpr ⟨hy1, hyx⟩)).1,
           fun hy2 => ((h1.2 x hx1 y).mp ((h2.2 x hx2 y).mpr ⟨hy2, hyx⟩)).1⟩

private lemma triangleComponent_deg_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : TriangleComponent G S) {v : V} (hv : v ∈ S) :
    (nbr G v).card = 2 := by
  have heq : nbr G v = S.erase v := by
    ext y; simp only [mem_nbr, mem_erase]; rw [hS.2 v hv y]; exact and_comm
  rw [heq, card_erase_of_mem hv, hS.1]

private lemma triangle_toList_simpleCycle {V : Type*} {G : SimpleGraph V}
    {S : Finset V} (hS : TriangleComponent G S) :
    SimpleCycle G S.toList ∧
      (∀ e : Sym2 V, e ∈ cycleSteps S.toList ↔ e ∈ G.edgeSet ∧ ∃ u ∈ S, u ∈ e) := by
  have hlen : S.toList.length = 3 := by rw [Finset.length_toList, hS.1]
  have hnd : S.toList.Nodup := S.nodup_toList
  have hmem_S : ∀ w, w ∈ S.toList ↔ w ∈ S := fun w => Finset.mem_toList
  cases hc : S.toList with
  | nil => rw [hc] at hlen; simp at hlen
  | cons a t =>
    cases t with
    | nil => rw [hc] at hlen; simp at hlen
    | cons b r =>
      cases r with
      | nil => rw [hc] at hlen; simp at hlen
      | cons d s =>
        cases s with
        | cons _ _ => rw [hc] at hlen; simp at hlen
        | nil =>
          rw [hc] at hnd
          obtain ⟨ha_not, hnd1⟩ := List.nodup_cons.mp hnd
          obtain ⟨hb_not, _⟩ := List.nodup_cons.mp hnd1
          have hab : a ≠ b := fun h => ha_not (by simp [h])
          have had : a ≠ d := fun h => ha_not (by simp [h])
          have hbd : b ≠ d := fun h => hb_not (by simp [h])
          have hS_iff : ∀ w, w ∈ S ↔ w = a ∨ w = b ∨ w = d := fun w => by
            rw [← hmem_S w, hc]; simp
          have haS : a ∈ S := (hS_iff a).mpr (Or.inl rfl)
          have hbS : b ∈ S := (hS_iff b).mpr (Or.inr (Or.inl rfl))
          have hdS : d ∈ S := (hS_iff d).mpr (Or.inr (Or.inr rfl))
          have hG_ab : G.Adj a b := (hS.2 a haS b).mpr ⟨hbS, hab.symm⟩
          have hG_bd : G.Adj b d := (hS.2 b hbS d).mpr ⟨hdS, hbd.symm⟩
          have hG_da : G.Adj d a := (hS.2 d hdS a).mpr ⟨haS, had⟩
          have hcs : cycleSteps [a, b, d] = [s(a, b), s(b, d), s(d, a)] := rfl
          have hchar : ∀ e : Sym2 V, e ∈ cycleSteps [a, b, d] ↔
              e ∈ G.edgeSet ∧ ∃ u ∈ S, u ∈ e := by
            intro e
            rcases sym2_exists_eq e with ⟨u, v, rfl⟩
            rw [hcs]
            simp only [List.mem_cons, List.mem_nil_iff, or_false, mem_edgeSet, Sym2.mem_iff]
            constructor
            · intro h
              rcases h with h1 | h1 | h1
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · subst u; subst v; exact ⟨hG_ab, a, haS, Or.inl rfl⟩
                · subst u; subst v; exact ⟨hG_ab.symm, a, haS, Or.inr rfl⟩
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · subst u; subst v; exact ⟨hG_bd, b, hbS, Or.inl rfl⟩
                · subst u; subst v; exact ⟨hG_bd.symm, b, hbS, Or.inr rfl⟩
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · subst u; subst v; exact ⟨hG_da, d, hdS, Or.inl rfl⟩
                · subst u; subst v; exact ⟨hG_da.symm, d, hdS, Or.inr rfl⟩
            · rintro ⟨hadj, w, hwS, hwu | hwv⟩
              · subst w
                have hvS := ((hS.2 u hwS v).mp hadj).1
                have huv : u ≠ v := hadj.ne
                rcases (hS_iff u).mp hwS with hu | hu | hu <;>
                rcases (hS_iff v).mp hvS with hv | hv | hv
                · exact (huv (hu.trans hv.symm)).elim
                · rw [hu, hv]; exact Or.inl rfl
                · rw [hu, hv]; exact Or.inr (Or.inr Sym2.eq_swap)
                · rw [hu, hv]; exact Or.inl Sym2.eq_swap
                · exact (huv (hu.trans hv.symm)).elim
                · rw [hu, hv]; exact Or.inr (Or.inl rfl)
                · rw [hu, hv]; exact Or.inr (Or.inr rfl)
                · rw [hu, hv]; exact Or.inr (Or.inl Sym2.eq_swap)
                · exact (huv (hu.trans hv.symm)).elim
              · subst w
                have huS := ((hS.2 v hwS u).mp hadj.symm).1
                have huv : u ≠ v := hadj.ne
                rcases (hS_iff u).mp huS with hu | hu | hu <;>
                rcases (hS_iff v).mp hwS with hv | hv | hv
                · exact (huv (hu.trans hv.symm)).elim
                · rw [hu, hv]; exact Or.inl rfl
                · rw [hu, hv]; exact Or.inr (Or.inr Sym2.eq_swap)
                · rw [hu, hv]; exact Or.inl Sym2.eq_swap
                · exact (huv (hu.trans hv.symm)).elim
                · rw [hu, hv]; exact Or.inr (Or.inl rfl)
                · rw [hu, hv]; exact Or.inr (Or.inr rfl)
                · rw [hu, hv]; exact Or.inr (Or.inl Sym2.eq_swap)
                · exact (huv (hu.trans hv.symm)).elim
          refine ⟨⟨by simp, hnd, fun e he => ((hchar e).mp he).1⟩, hchar⟩

private lemma nodup_flatMap_of_pairwise_disjoint {α β : Type*} (L : List α) (f : α → List β)
    (hnd : ∀ a ∈ L, (f a).Nodup)
    (hdisj : ∀ (i j : Fin L.length), i ≠ j → ∀ b, b ∈ f (L.get i) → b ∉ f (L.get j)) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hnd a List.mem_cons_self,
      ih (fun x hx => hnd x (List.mem_cons_of_mem a hx))
        (fun i j hij b hb1 hb2 =>
          hdisj i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) b hb1 hb2),
      fun b1 hb1 b2 hb2 hEq => ?_⟩
    subst hEq
    obtain ⟨x, hx, hbx⟩ := List.mem_flatMap.mp hb2
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
    exact hdisj ⟨0, Nat.succ_pos _⟩ j.succ (Fin.succ_ne_zero j).symm b1 hb1 hbx

private lemma mem_active_of_mem_simplePath {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : List V} (hp : SimplePath G p) {v : V} (hv : v ∈ p) : v ∈ active G := by
  obtain ⟨L, R, rfl, _, _, _, _, _⟩ := split_at_mem hp.2.1 hv
  cases R with
  | nil =>
    cases L with
    | nil =>
      have hlen := hp.1
      simp at hlen
    | cons a t =>
      have hne : a :: t ≠ [] := List.cons_ne_nil a t
      have hst : steps ((a :: t) ++ [v]) = steps (a :: t) ++ [s((a :: t).getLast hne, v)] :=
        steps_snoc hne v
      have hadj : G.Adj ((a :: t).getLast hne) v :=
        hp.2.2 s((a :: t).getLast hne, v) (by rw [hst]; exact List.mem_append_right _ List.mem_cons_self)
      exact (mem_active_iff G).mpr ⟨(a :: t).getLast hne, hadj.symm⟩
  | cons b r =>
    have hst : steps (L ++ v :: b :: r) = steps (L ++ [v]) ++ s(v, b) :: steps (b :: r) := by
      rw [steps_append_cons, steps_cons_cons]
    have hadj : G.Adj v b :=
      hp.2.2 s(v, b) (by rw [hst]; exact List.mem_append_right _ List.mem_cons_self)
    exact (mem_active_iff G).mpr ⟨b, hadj⟩

private lemma simplePath_orient_to_end {V : Type*} {G : SimpleGraph V}
    {p : List V} (hp : SimplePath G p) {u : V} (hu : u ∈ pathEnds p) :
    ∃ p' : List V, SimplePath G p' ∧ p'.length = p.length ∧
      (∃ hne : p' ≠ [], p'.getLast hne = u) ∧
      (∀ w, w ∈ p' ↔ w ∈ p) ∧
      (↑(steps p') : Multiset (Sym2 V)) = ↑(steps p) := by
  cases p with
  | nil => simp [SimplePath] at hp
  | cons a t =>
    cases t with
    | nil => simp [SimplePath] at hp
    | cons b r =>
      have htne : b :: r ≠ [] := List.cons_ne_nil b r
      rw [pathEnds_cons_cons, List.mem_cons, List.mem_singleton] at hu
      rcases hu with rfl | hu_last
      · let p' := (u :: b :: r).reverse
        have hp'ne : p' ≠ [] := by simp [p']
        have hbag : (↑(steps p') : Multiset (Sym2 V)) = ↑(steps (u :: b :: r)) :=
          steps_reverse_multiset _
        refine ⟨p', ⟨by simp [p'], List.nodup_reverse.mpr hp.2.1, fun e he => ?_⟩,
          by simp [p'], ⟨hp'ne, by simp [p']⟩, fun w => List.mem_reverse, hbag⟩
        apply hp.2.2
        have hiff := iff_of_eq (congrArg (e ∈ ·) hbag)
        simpa only [Multiset.mem_coe] using hiff.mp he
      · refine ⟨a :: b :: r, hp, rfl, ⟨List.cons_ne_nil _ _, ?_⟩, fun _ => Iff.rfl, rfl⟩
        rw [List.getLast_cons htne]
        exact hu_last.symm

private lemma dropLast_snoc {α : Type*} (l : List α) (x : α) :
    (l ++ [x]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.cons_append,
      List.dropLast_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil t (List.cons_ne_nil x []))]
    exact congrArg (a :: ·) ih

/-! ## Section 4: Shortest Simple Path & Chordlessness -/

private def IsXYPath {V : Type*} (G : SimpleGraph V) (x y : V) (p : List V) : Prop :=
  p.Nodup ∧ (∃ hne : p ≠ [], p.head hne = x ∧ p.getLast hne = y) ∧
    ∀ e ∈ steps p, e ∈ G.edgeSet

private lemma walk_to_list {V : Type*} {G : SimpleGraph V} {x y : V} (w : G.Walk x y) :
    ∃ l : List V, (∃ hne : l ≠ [], l.head hne = x ∧ l.getLast hne = y) ∧
      ∀ e ∈ steps l, e ∈ G.edgeSet := by
  induction w with
  | @nil u =>
    exact ⟨[u], ⟨List.cons_ne_nil u [], rfl, rfl⟩, fun _ h => by simp at h⟩
  | @cons u v z hadj w' ih =>
    obtain ⟨l, ⟨hne, hhd, hlst⟩, hst⟩ := ih
    refine ⟨u :: l, ⟨List.cons_ne_nil u l, rfl, by rw [List.getLast_cons hne]; exact hlst⟩, ?_⟩
    cases l with
    | nil => exact (hne rfl).elim
    | cons a t =>
      simp only [List.head_cons] at hhd
      subst hhd
      intro e he
      rw [steps_cons_cons, List.mem_cons] at he
      rcases he with rfl | htail
      · exact hadj
      · exact hst e htail

private lemma erase_loops_aux {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) (l : List V), l.length ≤ n →
      ∀ (x y : V), (∃ hne : l ≠ [], l.head hne = x ∧ l.getLast hne = y) →
        (∀ e ∈ steps l, e ∈ G.edgeSet) →
        ∃ p : List V, IsXYPath G x y p ∧ ∀ w ∈ p, w ∈ l := by
  intro n
  induction n with
  | zero =>
    intro l hlen x y ⟨hne, _, _⟩ _
    cases l with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro l hlen x y ⟨hne, hhd, hlst⟩ hst
    cases l with
    | nil => exact (hne rfl).elim
    | cons a t =>
      simp only [List.head_cons] at hhd
      subst hhd
      by_cases hat : a ∈ t
      · obtain ⟨B, C, rfl⟩ := List.append_of_mem hat
        have hlen' : (a :: C).length ≤ m := by
          simp only [List.length_cons, List.length_append] at hlen ⊢
          omega
        have hlast' : (a :: C).getLast (List.cons_ne_nil a C) = y := by
          have h1 : (a :: (B ++ a :: C)).getLast (List.cons_ne_nil _ _) = y := hlst
          have h2 : B ++ a :: C ≠ [] :=
            List.append_ne_nil_of_right_ne_nil B (List.cons_ne_nil a C)
          rw [List.getLast_cons h2, List.getLast_append_of_ne_nil _ (List.cons_ne_nil a C)] at h1
          exact h1
        have hst' : ∀ e ∈ steps (a :: C), e ∈ G.edgeSet := by
          intro e he
          apply hst
          have hfull : a :: (B ++ a :: C) = (a :: B) ++ a :: C := rfl
          rw [hfull, steps_append_cons]
          exact List.mem_append_right _ he
        obtain ⟨p, hp, hsub⟩ := ih (a :: C) hlen' a y ⟨List.cons_ne_nil a C, rfl, hlast'⟩ hst'
        refine ⟨p, hp, fun w hw => ?_⟩
        have hw' := hsub w hw
        rcases List.mem_cons.mp hw' with rfl | hwC
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_append_right B (List.mem_cons_of_mem a hwC))
      · cases t with
        | nil =>
          exact ⟨[a], ⟨List.nodup_singleton a, ⟨List.cons_ne_nil a [], rfl, hlst⟩, hst⟩,
            fun _ hw => hw⟩
        | cons b r =>
          have hne_t : b :: r ≠ [] := List.cons_ne_nil b r
          have hlast_t : (b :: r).getLast hne_t = y := by
            simpa [List.getLast_cons hne_t] using hlst
          have hst_t : ∀ e ∈ steps (b :: r), e ∈ G.edgeSet := fun e he =>
            hst e (by rw [steps_cons_cons]; exact List.mem_cons_of_mem _ he)
          have hlen_t : (b :: r).length ≤ m := by
            simp only [List.length_cons] at hlen ⊢; omega
          obtain ⟨q, ⟨hq_nd, ⟨hq_ne, hq_hd, hq_lst⟩, hq_st⟩, hq_sub⟩ :=
            ih (b :: r) hlen_t b y ⟨hne_t, rfl, hlast_t⟩ hst_t
          have ha_not_q : a ∉ q := fun haq => hat (hq_sub a haq)
          have hab : G.Adj a b := hst s(a, b) (by rw [steps_cons_cons]; exact List.mem_cons_self)
          refine ⟨a :: q, ⟨List.nodup_cons.mpr ⟨ha_not_q, hq_nd⟩,
            ⟨List.cons_ne_nil a q, rfl, by rw [List.getLast_cons hq_ne]; exact hq_lst⟩, ?_⟩,
            fun w hw => ?_⟩
          · cases q with
            | nil => exact (hq_ne rfl).elim
            | cons b0 q' =>
              simp only [List.head_cons] at hq_hd
              subst hq_hd
              intro e he
              rw [steps_cons_cons, List.mem_cons] at he
              rcases he with rfl | htail
              · exact hab
              · exact hq_st e htail
          · rcases List.mem_cons.mp hw with rfl | hwq
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (hq_sub w hwq)

private lemma exists_shortest_xyPath {V : Type*} {G : SimpleGraph V} {x y : V}
    (hreach : G.Reachable x y) :
    ∃ P : List V, IsXYPath G x y P ∧ ∀ p' : List V, IsXYPath G x y p' → P.length ≤ p'.length := by
  obtain ⟨w⟩ := hreach
  obtain ⟨l, hends, hst⟩ := walk_to_list w
  obtain ⟨p0, hp0, _⟩ := erase_loops_aux l.length l le_rfl x y hends hst
  have hex : ∃ n : ℕ, ∃ p : List V, IsXYPath G x y p ∧ p.length = n := ⟨p0.length, p0, hp0, rfl⟩
  let n0 := Nat.find hex
  have hn0 := Nat.find_spec hex
  obtain ⟨P, hP, hPlen⟩ := hn0
  refine ⟨P, hP, fun p' hp' => ?_⟩
  rw [hPlen]
  exact Nat.find_min' hex ⟨p', hp', rfl⟩

private lemma split_two_mem_nodup {α : Type*} {p : List α} (hnd : p.Nodup)
    {u v : α} (hu : u ∈ p) (hv : v ∈ p) (huv : u ≠ v) :
    (∃ A B C : List α, p = A ++ u :: B ++ v :: C) ∨
      (∃ A B C : List α, p = A ++ v :: B ++ u :: C) := by
  obtain ⟨A, T, rfl, _, _, _, _, _⟩ := split_at_mem hnd hu
  rw [List.mem_append, List.mem_cons] at hv
  rcases hv with hvA | hvu | hvT
  · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hvA
    exact Or.inr ⟨A1, A2, T, by simp [List.append_assoc]⟩
  · exact (huv hvu.symm).elim
  · obtain ⟨B, C, rfl⟩ := List.append_of_mem hvT
    exact Or.inl ⟨A, B, C, by simp [List.append_assoc]⟩

private lemma shortest_xyPath_chordless {V : Type*} {G : SimpleGraph V} {x y : V}
    {P : List V} (hP : IsXYPath G x y P)
    (hmin : ∀ p' : List V, IsXYPath G x y p' → P.length ≤ p'.length)
    {u v : V} (hu : u ∈ P) (hv : v ∈ P) (hadj : G.Adj u v) :
    s(u, v) ∈ steps P := by
  have haux : ∀ a b : V, G.Adj a b →
      ∀ A B C : List V, P = A ++ a :: B ++ b :: C → s(a, b) ∈ steps P := by
    intro a b hab A B C hPeq
    cases B with
    | nil =>
      have hsteps : steps P = steps (A ++ [a]) ++ s(a, b) :: steps (b :: C) := by
        rw [hPeq]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [steps_append_cons, steps_cons_cons]
      rw [hsteps]
      exact List.mem_append_right _ List.mem_cons_self
    | cons m B' =>
      exfalso
      let P' := A ++ a :: b :: C
      have hsublist : P'.Sublist P := by
        rw [hPeq]
        simp only [P', List.append_assoc, List.cons_append]
        refine List.Sublist.append_left ?_ A
        exact List.Sublist.cons_cons a (List.Sublist.cons m (List.sublist_append_right B' (b :: C)))
      have hP'nd : P'.Nodup := hP.1.sublist hsublist
      have hP'ne : P' ≠ [] := by
        simp [P']
      obtain ⟨hPne, hPhd, hPlst⟩ := hP.2.1
      have hPfull_ne : A ++ a :: (m :: B') ++ b :: C ≠ [] := by
        rw [← hPeq]; exact hPne
      have hP'hd : P'.head hP'ne = x := by
        have hhd_eq : (A ++ a :: (m :: B') ++ b :: C).head hPfull_ne = x :=
          (head_eq_of_eq hPeq hPne hPfull_ne).symm.trans hPhd
        cases A with
        | nil =>
          simpa [P'] using hhd_eq
        | cons a0 A' =>
          simpa [P'] using hhd_eq
      have hP'lst : P'.getLast hP'ne = y := by
        have hlst_eq : (A ++ a :: (m :: B') ++ b :: C).getLast hPfull_ne = y :=
          (getLast_eq_of_eq hPeq hPne hPfull_ne).symm.trans hPlst
        have hbc : b :: C ≠ [] := List.cons_ne_nil b C
        have hr1 : (A ++ a :: (m :: B') ++ b :: C).getLast hPfull_ne = (b :: C).getLast hbc := by
          have heq1 : A ++ a :: (m :: B') ++ b :: C = (A ++ a :: m :: B') ++ (b :: C) := rfl
          exact (getLast_eq_of_eq heq1 hPfull_ne (List.append_ne_nil_of_right_ne_nil _ hbc)).trans
            (List.getLast_append_of_ne_nil _ hbc)
        have hr2 : P'.getLast hP'ne = (b :: C).getLast hbc := by
          simp only [P']
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil a (b :: C))]
          rw [List.getLast_cons hbc]
        rw [hr2, ← hr1]
        exact hlst_eq
      have hP'st : ∀ e ∈ steps P', e ∈ G.edgeSet := by
        intro e he
        have hst' : steps P' = steps (A ++ [a]) ++ s(a, b) :: steps (b :: C) := by
          simp only [P']
          rw [steps_append_cons, steps_cons_cons]
        rw [hst', List.mem_append, List.mem_cons] at he
        rcases he with hleft | rfl | hright
        · apply hP.2.2
          have hPsplit : P = A ++ a :: (m :: B' ++ b :: C) := by
            rw [hPeq]; simp [List.append_assoc]
          rw [hPsplit, steps_append_cons]
          exact List.mem_append_left _ hleft
        · exact hab
        · apply hP.2.2
          have hPsplit : P = (A ++ a :: m :: B') ++ b :: C := hPeq
          rw [hPsplit, steps_append_cons]
          exact List.mem_append_right _ hright
      have hle := hmin P' ⟨hP'nd, ⟨hP'ne, hP'hd, hP'lst⟩, hP'st⟩
      rw [hPeq] at hle
      simp only [P', List.length_append, List.length_cons] at hle
      omega
  rcases split_two_mem_nodup hP.1 hu hv hadj.ne with ⟨A, B, C, hPeq⟩ | ⟨A, B, C, hPeq⟩
  · exact haux u v hadj A B C hPeq
  · rw [Sym2.eq_swap]
    exact haux v u hadj.symm A B C hPeq

/-! ## Section 5: Open Case and Closed Case Reductions -/

private lemma open_reduction {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ht0 : K3ComponentCount G = 0) {x y a b : V}
    (hxy : x ≠ y) (hdx : (nbr G x).card = 2) (hdy : (nbr G y).card = 2)
    {P : List V} (hP : IsXYPath G x y P)
    (hchord : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → s(u, v) ∈ steps P)
    (ha_adj : G.Adj x a) (hb_adj : G.Adj y b)
    (haP : a ∉ P) (hbP : b ∉ P) (hab : a ≠ b)
    (ha_even : a ∈ evenActive G) (hb_even : b ∈ evenActive G) :
    Reduction G := by
  obtain ⟨hP_nd, ⟨hP_ne, hP_hd, hP_lst⟩, hP_st⟩ := hP
  have hxP : x ∈ P := hP_hd ▸ List.head_mem hP_ne
  have hyP : y ∈ P := hP_lst ▸ List.getLast_mem hP_ne
  have hP_len2 : 2 ≤ P.length := by
    cases P with
    | nil => exact (hP_ne rfl).elim
    | cons u t =>
      cases t with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hP_hd hP_lst
        exact (hxy (hP_hd.symm.trans hP_lst)).elim
      | cons _ _ => simp
  let Q : List V := a :: (P ++ [b])
  have hQ_len : 2 ≤ Q.length := by simp only [Q, List.length_cons, List.length_append]; omega
  have hQ_nd : Q.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton]
      rintro (h | h)
      · exact haP h
      · exact hab h
    · rw [List.nodup_append]
      refine ⟨hP_nd, List.nodup_singleton b, fun u hu v hv hEq => ?_⟩
      rw [List.mem_singleton.mp hv] at hEq
      subst hEq
      exact hbP hu
  have hsteps_Q : steps Q = s(a, x) :: (steps P ++ [s(y, b)]) := by
    have hsnoc : steps (P ++ [b]) = steps P ++ [s(y, b)] := by
      rw [steps_snoc hP_ne b, hP_lst]
    cases P with
    | nil => exact (hP_ne rfl).elim
    | cons u t =>
      simp only [List.head_cons] at hP_hd
      subst u
      simp only [Q, List.cons_append, steps_cons_cons]
      exact congrArg (s(a, x) :: ·) hsnoc
  have hQ_sp : SimplePath G Q := by
    refine ⟨hQ_len, hQ_nd, fun e he => ?_⟩
    rw [hsteps_Q, List.mem_cons, List.mem_append, List.mem_singleton] at he
    rcases he with rfl | h1 | rfl
    · exact ha_adj.symm
    · exact hP_st e h1
    · exact hb_adj
  have hpe_Q : pathEnds Q = [a, b] := by
    cases P with
    | nil => exact (hP_ne rfl).elim
    | cons u t =>
      simp only [Q, List.cons_append]
      rw [pathEnds_cons_cons a u (t ++ [b])]
      have hlast : (u :: (t ++ [b])).getLast (List.cons_ne_nil _ _) = b := by
        have hne : t ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil t (List.cons_ne_nil b [])
        rw [List.getLast_cons hne, List.getLast_append_of_ne_nil _ (List.cons_ne_nil b [])]
        rfl
      rw [hlast]
  have hpi_Q : pathInside Q = P := by
    simp only [Q, pathInside, List.drop_succ_cons, List.drop_zero]
    exact dropLast_snoc P b
  -- Step 1: Delete `steps Q` to form `H0`.
  let H0 : SimpleGraph V := deleteEdges G {e | e ∈ steps Q}
  have hH0_le : H0 ≤ G := deleteEdges_le G _
  have hdeg_H0 : ∀ v : V, (nbr H0 v).card + ([a, b].count v + 2 * P.count v) = (nbr G v).card := by
    intro v
    have h1 := card_nbr_deleteEdges_list (steps_nodup_of_nodup hQ_nd) hQ_sp.2.2 v
    rw [path_inc_count hQ_len hQ_nd v, hpe_Q, hpi_Q] at h1
    exact h1
  have ha_deg0 : (nbr H0 a).card + 1 = (nbr G a).card := by
    have h := hdeg_H0 a
    have hcP : P.count a = 0 := List.count_eq_zero.mpr haP
    have hcab : [a, b].count a = 1 := by simp [hab]
    omega
  have hb_deg0 : (nbr H0 b).card + 1 = (nbr G b).card := by
    have h := hdeg_H0 b
    have hcP : P.count b = 0 := List.count_eq_zero.mpr hbP
    have hcab : [a, b].count b = 1 := by simp [hab]
    omega
  have ha_odd0 : (nbr H0 a).card % 2 = 1 := by
    have hev := mem_evenActive.mp ha_even
    omega
  have hb_odd0 : (nbr H0 b).card % 2 = 1 := by
    have hev := mem_evenActive.mp hb_even
    omega
  have hP_deg0 : ∀ v ∈ P, (nbr H0 v).card + 2 = (nbr G v).card := by
    intro v hv
    have h := hdeg_H0 v
    have hva : v ≠ a := fun hEq => haP (hEq ▸ hv)
    have hvb : v ≠ b := fun hEq => hbP (hEq ▸ hv)
    have hcab : [a, b].count v = 0 := by simp [hva.symm, hvb.symm]
    have hcP : P.count v = 1 := List.count_eq_one_of_mem hP_nd hv
    omega
  have hout_deg0 : ∀ v, v ∉ Q → (nbr H0 v).card = (nbr G v).card := by
    intro v hvQ
    have hva : v ≠ a := fun hEq => hvQ (hEq ▸ List.mem_cons_self)
    have hvb : v ≠ b := fun hEq => hvQ (by simp [Q, hEq])
    have hvP : v ∉ P := fun h => hvQ (by simp [Q, h])
    have h := hdeg_H0 v
    have hcab : [a, b].count v = 0 := by simp [hva.symm, hvb.symm]
    have hcP : P.count v = 0 := List.count_eq_zero.mpr hvP
    omega
  have hx_deg0 : (nbr H0 x).card = 0 := by have := hP_deg0 x hxP; omega
  have hy_deg0 : (nbr H0 y).card = 0 := by have := hP_deg0 y hyP; omega
  have hodd_H0 : OddVertexCount H0 = OddVertexCount G + 2 := by
    let OG := Finset.univ.filter fun v => (nbr G v).card % 2 = 1
    let OH0 := Finset.univ.filter fun v => (nbr H0 v).card % 2 = 1
    have ha_notG : a ∉ OG := by
      simp only [OG, mem_filter, mem_univ, true_and]
      have := (mem_evenActive.mp ha_even).2; omega
    have hb_notG : b ∉ OG := by
      simp only [OG, mem_filter, mem_univ, true_and]
      have := (mem_evenActive.mp hb_even).2; omega
    have heq : OH0 = insert a (insert b OG) := by
      ext v
      simp only [OH0, OG, mem_insert, mem_filter, mem_univ, true_and]
      by_cases hva : v = a
      · subst hva; simp [ha_odd0]
      · by_cases hvb : v = b
        · subst hvb; simp [hb_odd0]
        · simp only [hva, hvb, false_or]
          by_cases hvP : v ∈ P
          · have h2 := hP_deg0 v hvP; omega
          · have hvQ : v ∉ Q := by simp [Q, hva, hvb, hvP]
            rw [hout_deg0 v hvQ]
    change OH0.card = OG.card + 2
    rw [heq, card_insert_of_notMem, card_insert_of_notMem hb_notG]
    simp [hab, ha_notG]
  -- Step 2: Analyze all triangle components of `H0`.
  let Ts : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter (TriangleComponent H0)
  have hTs_tri : ∀ S ∈ Ts, TriangleComponent H0 S := fun S hS => (mem_filter.mp hS).2
  have hTs_uniq : ∀ S ∈ Ts, ∃! v, v ∈ S ∧ v ∈ Q := by
    intro S hS
    have hT := hTs_tri S hS
    have ha_notS : a ∉ S := fun haS => by
      have h2 := triangleComponent_deg_two hT haS; omega
    have hb_notS : b ∉ S := fun hbS => by
      have h2 := triangleComponent_deg_two hT hbS; omega
    obtain ⟨v0, hv0S, _, hv0lt⟩ := newTriangle_hits ht0 hH0_le hT
    have hv0Q : v0 ∈ Q := by
      by_contra hnot
      have heq := hout_deg0 v0 hnot
      omega
    refine ⟨v0, ⟨hv0S, hv0Q⟩, fun v ⟨hvS, hvQ⟩ => ?_⟩
    by_contra hne
    have hv_ne_a : v ≠ a := fun hEq => ha_notS (hEq ▸ hvS)
    have hv_ne_b : v ≠ b := fun hEq => hb_notS (hEq ▸ hvS)
    have hv0_ne_a : v0 ≠ a := fun hEq => ha_notS (hEq ▸ hv0S)
    have hv0_ne_b : v0 ≠ b := fun hEq => hb_notS (hEq ▸ hv0S)
    have hvP : v ∈ P := by
      simp only [Q, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hvQ
      rcases hvQ with h1 | h1 | h1
      · exact (hv_ne_a h1).elim
      · exact h1
      · exact (hv_ne_b h1).elim
    have hv0P : v0 ∈ P := by
      simp only [Q, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv0Q
      rcases hv0Q with h1 | h1 | h1
      · exact (hv0_ne_a h1).elim
      · exact h1
      · exact (hv0_ne_b h1).elim
    have hH0_adj : H0.Adj v v0 := (hT.2 v hvS v0).mpr ⟨hv0S, Ne.symm hne⟩
    have hstP : s(v, v0) ∈ steps P := hchord v hvP v0 hv0P hH0_adj.1
    have hstQ : s(v, v0) ∈ steps Q := by
      rw [hsteps_Q]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hstP)
    exact hH0_adj.2 hstQ
  -- Step 3: Build cycle list `C` from `Ts` and apply `touch`.
  let C : List (List V) := Ts.toList.map Finset.toList
  have hC_len : C.length = Ts.card := by simp [C]
  have hC_H0 : ∀ c ∈ C, SimpleCycle H0 c := by
    intro c hc
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hc
    exact (triangle_toList_simpleCycle (hTs_tri S (Finset.mem_toList.mp hS))).1
  have hC_G : ∀ c ∈ C, SimpleCycle G c := fun c hc =>
    let h := hC_H0 c hc
    ⟨h.1, h.2.1, fun e he => edgeSet_mono hH0_le (h.2.2 e he)⟩
  have hC_disj : ∀ (i j : Fin C.length), i ≠ j → ∀ v, v ∈ C.get i → v ∉ C.get j := by
    intro i j hij v hvi hvj
    let i' : Fin Ts.toList.length := ⟨i.val, by simpa [C] using i.isLt⟩
    let j' : Fin Ts.toList.length := ⟨j.val, by simpa [C] using j.isLt⟩
    have hij' : i' ≠ j' := fun h => hij (Fin.ext (congrArg (fun k : Fin Ts.toList.length => k.val) h))
    have hSi_mem : Ts.toList.get i' ∈ Ts := Finset.mem_toList.mp (List.get_mem _ i')
    have hSj_mem : Ts.toList.get j' ∈ Ts := Finset.mem_toList.mp (List.get_mem _ j')
    have hSne : Ts.toList.get i' ≠ Ts.toList.get j' := by
      intro hEq
      exact hij' ((List.nodup_iff_injective_get.mp Ts.nodup_toList) hEq)
    have hviS : v ∈ Ts.toList.get i' := Finset.mem_toList.mp (by simpa [C, i'] using hvi)
    have hvjS : v ∈ Ts.toList.get j' := Finset.mem_toList.mp (by simpa [C, j'] using hvj)
    exact Finset.disjoint_left.mp
      (triangleComponent_disjoint (hTs_tri _ hSi_mem) (hTs_tri _ hSj_mem) hSne) hviS hvjS
  have hC_uniq : ∀ c ∈ C, ∃! v, v ∈ c ∧ v ∈ Q := by
    intro c hc
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hc
    obtain ⟨v0, ⟨hv0S, hv0Q⟩, huniq⟩ := hTs_uniq S (Finset.mem_toList.mp hS)
    exact ⟨v0, ⟨Finset.mem_toList.mpr hv0S, hv0Q⟩,
      fun v ⟨hv, hvQ⟩ => huniq v ⟨Finset.mem_toList.mp hv, hvQ⟩⟩
  have htouch : PathCover (bag Q C) (C.length + 1) := touch hQ_sp hC_G hC_disj hC_uniq
  -- Step 4: Delete all edges of `C` from `H0` to form `H`.
  let H : SimpleGraph V := deleteEdges H0 {e | e ∈ C.flatMap cycleSteps}
  have hH_le_H0 : H ≤ H0 := deleteEdges_le H0 _
  have hH_le_G : H ≤ G := le_trans hH_le_H0 hH0_le
  let U : Finset V := Ts.biUnion id
  have hC_edges_iff : ∀ e : Sym2 V, e ∈ C.flatMap cycleSteps ↔ e ∈ H0.edgeSet ∧ ∃ u ∈ U, u ∈ e := by
    intro e
    simp only [C, List.mem_flatMap, List.mem_map, U, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨c, ⟨S, hS, rfl⟩, hec⟩
      have hS' : S ∈ Ts := Finset.mem_toList.mp hS
      obtain ⟨heH0, u, huS, hue⟩ := (triangle_toList_simpleCycle (hTs_tri S hS')).2 e |>.mp hec
      exact ⟨heH0, u, ⟨S, hS', huS⟩, hue⟩
    · rintro ⟨heH0, u, ⟨S, hS, huS⟩, hue⟩
      refine ⟨S.toList, ⟨S, Finset.mem_toList.mpr hS, rfl⟩, ?_⟩
      exact ((triangle_toList_simpleCycle (hTs_tri S hS)).2 e).mpr ⟨heH0, u, huS, hue⟩
  have hnbr_H_inU : ∀ v ∈ U, nbr H v = ∅ := by
    intro v hvU
    ext w
    simp only [mem_nbr, notMem_empty, iff_false]
    intro hHvw
    apply hHvw.2
    exact (hC_edges_iff s(v, w)).mpr ⟨hHvw.1, v, hvU, Sym2.mem_mk_left v w⟩
  have hnbr_H_notU : ∀ v, v ∉ U → nbr H v = nbr H0 v := by
    intro v hvU
    ext w
    simp only [mem_nbr]
    constructor
    · exact fun h => h.1
    · intro hH0vw
      refine ⟨hH0vw, fun hmem => ?_⟩
      obtain ⟨_, u, huU, hue⟩ := (hC_edges_iff s(v, w)).mp hmem
      rcases Sym2.mem_iff.mp hue with huv | huw
      · exact hvU (huv ▸ huU)
      · rw [huw] at huU
        obtain ⟨S, hS, hwS⟩ := Finset.mem_biUnion.mp huU
        dsimp only [id_eq] at hwS
        have hvS := ((hTs_tri S hS).2 w hwS v).mp hH0vw.symm
        exact hvU (Finset.mem_biUnion.mpr ⟨S, hS, hvS.1⟩)
  -- Step 5: Compute all metrics of `H`.
  have hedge_lt : edgeCount H < edgeCount G := by
    refine edgeCount_lt_of_le_of_exists hH_le_G ha_adj ?_
    intro hHxa
    have hH0xa : H0.Adj x a := hH_le_H0 hHxa
    apply hH0xa.2
    rw [hsteps_Q, Sym2.eq_swap]
    exact List.mem_cons_self
  have hU_card : U.card = 3 * Ts.card := by
    have hpw : Set.PairwiseDisjoint (Ts : Set (Finset V)) id := by
      intro S1 hS1 S2 hS2 hne
      exact triangleComponent_disjoint (hTs_tri S1 hS1) (hTs_tri S2 hS2) hne
    rw [Finset.card_biUnion hpw]
    dsimp only [id_eq]
    have h3 : ∑ S ∈ Ts, S.card = ∑ _S ∈ Ts, 3 :=
      Finset.sum_congr rfl fun S hS => (hTs_tri S hS).1
    rw [h3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hn_bound : NonIsolatedCount H + 2 + 3 * Ts.card ≤ NonIsolatedCount G := by
    have hxy_sub : ({x, y} : Finset V) ⊆ active G := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · simp only [active, mem_filter, mem_univ, true_and]; omega
      · simp only [active, mem_filter, mem_univ, true_and]; omega
    have hU_sub : U ⊆ active G := by
      intro v hv
      obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.mp hv
      dsimp only [id_eq] at hvS
      have hdeg2 := triangleComponent_deg_two (hTs_tri S hS) hvS
      have hle_c : (nbr H0 v).card ≤ (nbr G v).card :=
        Finset.card_le_card fun w hw => (mem_nbr G).mpr (hH0_le ((mem_nbr H0).mp hw))
      simp only [active, mem_filter, mem_univ, true_and]; omega
    have hact_sub : active H ⊆ active G := fun v hv => by
      obtain ⟨w, hw⟩ := (mem_active_iff H).mp hv
      exact (mem_active_iff G).mpr ⟨w, hH_le_G hw⟩
    have hdisj_xy_U : Disjoint ({x, y} : Finset V) U := by
      rw [Finset.disjoint_left]
      intro v hvxy hvU
      obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.mp hvU
      dsimp only [id_eq] at hvS
      have h2 := triangleComponent_deg_two (hTs_tri S hS) hvS
      simp only [mem_insert, mem_singleton] at hvxy
      rcases hvxy with rfl | rfl <;> omega
    have hdisj_H_xyU : Disjoint (active H) ({x, y} ∪ U) := by
      rw [Finset.disjoint_left]
      intro v hvH hv2
      have hpos : 0 < (nbr H v).card := (mem_filter.mp hvH).2
      rcases mem_union.mp hv2 with hvxy | hvU
      · have hle_c : (nbr H v).card ≤ (nbr H0 v).card :=
          Finset.card_le_card fun w hw => (mem_nbr H0).mpr (hH_le_H0 ((mem_nbr H).mp hw))
        simp only [mem_insert, mem_singleton] at hvxy
        rcases hvxy with rfl | rfl <;> omega
      · rw [hnbr_H_inU v hvU] at hpos; simp at hpos
    have hunion_sub : active H ∪ ({x, y} ∪ U) ⊆ active G :=
      Finset.union_subset hact_sub (Finset.union_subset hxy_sub hU_sub)
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_H_xyU, Finset.card_union_of_disjoint hdisj_xy_U,
      Finset.card_pair hxy, hU_card] at hle
    change (active H).card + 2 + 3 * Ts.card ≤ (active G).card
    omega
  have hodd_H : OddVertexCount H = OddVertexCount G + 2 := by
    rw [← hodd_H0]
    simp only [OddVertexCount]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    by_cases hvU : v ∈ U
    · rw [hnbr_H_inU v hvU]
      obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.mp hvU
      dsimp only [id_eq] at hvS
      rw [triangleComponent_deg_two (hTs_tri S hS) hvS]
      simp
    · rw [hnbr_H_notU v hvU]
  have hk3_H : K3ComponentCount H = 0 := by
    simp only [K3ComponentCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    have hT : TriangleComponent H S := (mem_filter.mp hS).2
    have hS_notU : ∀ v ∈ S, v ∉ U := by
      intro v hvS hvU
      have h2 := triangleComponent_deg_two hT hvS
      rw [hnbr_H_inU v hvU] at h2
      simp at h2
    have hTH0 : TriangleComponent H0 S := by
      refine ⟨hT.1, fun v hvS w => ?_⟩
      rw [← mem_nbr H0, ← hnbr_H_notU v (hS_notU v hvS), mem_nbr H]
      exact hT.2 v hvS w
    have hSinTs : S ∈ Ts := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hTH0⟩
    obtain ⟨v0, hv0S⟩ := Finset.card_pos.mp (by rw [hT.1]; omega : 0 < S.card)
    exact hS_notU v0 hv0S (Finset.mem_biUnion.mpr ⟨S, hSinTs, hv0S⟩)
  have hscore : score H + 200 * ((Ts.card + 1 : ℕ) : ℤ) ≤ score G := by
    simp only [score, hk3_H, ht0, hodd_H]
    omega
  -- Step 6: Prove `Lift H G (Ts.card + 1)` via `touch`.
  have hlift : Lift H G (Ts.card + 1) := by
    obtain ⟨P1, hP1len, hP1valid, hP1bag⟩ := htouch
    rw [hC_len] at hP1len
    have hC_flat_nd : (C.flatMap cycleSteps).Nodup := by
      refine nodup_flatMap_of_pairwise_disjoint C cycleSteps
        (fun c hc => cycleSteps_nodup_of_nodup (hC_H0 c hc).1 (hC_H0 c hc).2.1)
        (fun i j hij e hei hej => ?_)
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      exact hC_disj i j hij u (mem_of_mem_cycleSteps hei).1 (mem_of_mem_cycleSteps hej).1
    have hdisj_QC : ∀ e ∈ steps Q, e ∉ C.flatMap cycleSteps := by
      intro e heQ heC
      have heH0 : e ∈ H0.edgeSet := ((hC_edges_iff e).mp heC).1
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      exact heH0.2 heQ
    intro P0 hP0
    have hacc_raw : Accounts G (P0.flatMap steps ++ (steps Q ++ C.flatMap cycleSteps)) := by
      refine ⟨?_, fun e => ?_⟩
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨hP0.2.1, ⟨steps_nodup_of_nodup hQ_nd, hC_flat_nd,
          fun e1 he1 e2 he2 hEq => hdisj_QC e1 he1 (hEq ▸ he2)⟩,
          fun e1 he1 e2 he2 hEq => ?_⟩
        subst hEq
        have heH : e1 ∈ H.edgeSet := (hP0.2.2 e1).mp he1
        rcases sym2_exists_eq e1 with ⟨u, v, rfl⟩
        rcases List.mem_append.mp he2 with hQmem | hCmem
        · exact heH.1.2 hQmem
        · exact heH.2 hCmem
      · rw [List.mem_append, List.mem_append, hP0.2.2 e]
        rcases sym2_exists_eq e with ⟨u, v, rfl⟩
        change (H.Adj u v ∨ s(u, v) ∈ steps Q ∨ s(u, v) ∈ C.flatMap cycleSteps) ↔ G.Adj u v
        constructor
        · rintro (hHuv | hQmem | hCmem)
          · exact hH_le_G hHuv
          · exact hQ_sp.2.2 _ hQmem
          · exact hH0_le (((hC_edges_iff _).mp hCmem).1)
        · intro hGuv
          by_cases hQmem : s(u, v) ∈ steps Q
          · exact Or.inr (Or.inl hQmem)
          · by_cases hCmem : s(u, v) ∈ C.flatMap cycleSteps
            · exact Or.inr (Or.inr hCmem)
            · exact Or.inl ⟨⟨hGuv, hQmem⟩, hCmem⟩
    have hbag_eq : (↑((P0 ++ P1).flatMap steps) : Multiset (Sym2 V)) =
        ↑(P0.flatMap steps ++ (steps Q ++ C.flatMap cycleSteps)) := by
      rw [List.flatMap_append, ← Multiset.coe_add, hP1bag]
      simp only [bag, cyclesBag, ← Multiset.coe_add]
    have hacc : Accounts G ((P0 ++ P1).flatMap steps) :=
      accounts_of_multiset_eq hacc_raw hbag_eq
    refine ⟨P0 ++ P1, ⟨fun p hp => ?_, hacc⟩, by simp; omega⟩
    rcases List.mem_append.mp hp with hp0 | hp1
    · have hsp0 := hP0.1 p hp0
      exact ⟨hsp0.1, hsp0.2.1, fun e he => edgeSet_mono hH_le_G (hsp0.2.2 e he)⟩
    · have hv1 := hP1valid p hp1
      exact ⟨hv1.1, hv1.2, fun e he => (hacc.2 e).mp (List.mem_flatMap.mpr ⟨p, hp, he⟩)⟩
  exact ⟨H, Ts.card + 1, hedge_lt, hscore, hlift⟩

private lemma closed_reduction {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ht0 : K3ComponentCount G = 0)
    {C : List V} (hC : SimpleCycle G C) (hClen : C.length ≤ 4)
    {x y u : V} (hxC : x ∈ C) (hyC : y ∈ C) (huC : u ∈ C)
    (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y)
    (hdx : (nbr G x).card = 2) (hdy : (nbr G y).card = 2)
    (hdu4 : 4 ≤ (nbr G u).card) (hdu_even : (nbr G u).card % 2 = 0)
    (hux_edge : s(u, x) ∈ cycleSteps C) :
    Reduction G := by
  -- Step 1: Pick `z ∈ nbr G u` outside `C`.
  have hCset_card : (C.toFinset.erase u).card < (nbr G u).card := by
    have hu_in : u ∈ C.toFinset := List.mem_toFinset.mpr huC
    rw [card_erase_of_mem hu_in, List.toFinset_card_of_nodup hC.2.1]
    omega
  obtain ⟨z, hz_nbr, hz_not_erase⟩ := Finset.exists_mem_notMem_of_card_lt_card hCset_card
  have huz_adj : G.Adj u z := (mem_nbr G).mp hz_nbr
  have hzu : z ≠ u := huz_adj.ne.symm
  have hz_notC : z ∉ C := by
    intro hzC
    apply hz_not_erase
    exact mem_erase.mpr ⟨hzu, List.mem_toFinset.mpr hzC⟩
  have huz_not_cycle : s(u, z) ∉ cycleSteps C := fun hmem =>
    hz_notC (mem_of_mem_cycleSteps hmem).2
  -- Step 2: Delete `cycleSteps C` and `s(u, z)` to form `H`.
  let es : List (Sym2 V) := s(u, z) :: cycleSteps C
  have hes_nd : es.Nodup := List.nodup_cons.mpr ⟨huz_not_cycle, cycleSteps_nodup_of_nodup hC.1 hC.2.1⟩
  have hes_sub : ∀ e ∈ es, e ∈ G.edgeSet := by
    intro e he
    rcases List.mem_cons.mp he with rfl | hc
    · exact huz_adj
    · exact hC.2.2 e hc
  let H : SimpleGraph V := deleteEdges G {e | e ∈ es}
  have hH_le : H ≤ G := deleteEdges_le G _
  have hdeg_H : ∀ v : V,
      (nbr H v).card + ((if v ∈ s(u, z) then 1 else 0) + 2 * C.count v) = (nbr G v).card := by
    intro v
    have h1 : (nbr H v).card + es.countP (fun e => decide (v ∈ e)) = (nbr G v).card :=
      card_nbr_deleteEdges_list hes_nd hes_sub v
    simp only [es, List.countP_cons, cycle_inc_count hC.1 hC.2.1 v] at h1
    by_cases hv : v ∈ s(u, z)
    · simp only [hv, decide_true, ↓reduceIte] at h1 ⊢; omega
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; omega
  have hdu_H : (nbr H u).card + 3 = (nbr G u).card := by
    have h := hdeg_H u
    have hc : C.count u = 1 := List.count_eq_one_of_mem hC.2.1 huC
    have hm : u ∈ s(u, z) := Sym2.mem_mk_left u z
    simp only [hm, ↓reduceIte, hc] at h
    omega
  have hdz_H : (nbr H z).card + 1 = (nbr G z).card := by
    have h := hdeg_H z
    have hc : C.count z = 0 := List.count_eq_zero.mpr hz_notC
    have hm : z ∈ s(u, z) := Sym2.mem_mk_right u z
    simp only [hm, ↓reduceIte, hc] at h
    omega
  have hd_other_inC : ∀ v ∈ C, v ≠ u → (nbr H v).card + 2 = (nbr G v).card := by
    intro v hvC hvu
    have h := hdeg_H v
    have hc : C.count v = 1 := List.count_eq_one_of_mem hC.2.1 hvC
    have hvz : v ≠ z := fun hEq => hz_notC (hEq ▸ hvC)
    have hm : v ∉ s(u, z) := by rw [Sym2.mem_iff]; push Not; exact ⟨hvu, hvz⟩
    simp only [hm, ↓reduceIte, hc] at h
    omega
  have hd_outside : ∀ v, v ∉ C → v ≠ z → (nbr H v).card = (nbr G v).card := by
    intro v hvC hvz
    have h := hdeg_H v
    have hc : C.count v = 0 := List.count_eq_zero.mpr hvC
    have hvu : v ≠ u := fun hEq => hvC (hEq ▸ huC)
    have hm : v ∉ s(u, z) := by rw [Sym2.mem_iff]; push Not; exact ⟨hvu, hvz⟩
    simp only [hm, ↓reduceIte, hc] at h
    omega
  have hdx_H : (nbr H x).card = 0 := by have := hd_other_inC x hxC hux.symm; omega
  have hdy_H : (nbr H y).card = 0 := by have := hd_other_inC y hyC huy.symm; omega
  have hdu_odd : (nbr H u).card % 2 = 1 := by omega
  -- Step 3: Metrics of `H`.
  have hedge_lt : edgeCount H < edgeCount G := by
    refine edgeCount_lt_of_le_of_exists hH_le huz_adj ?_
    intro hHuz
    exact hHuz.2 List.mem_cons_self
  have hn_bound : NonIsolatedCount H + 2 ≤ NonIsolatedCount G := by
    have hxy_sub : ({x, y} : Finset V) ⊆ active G := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> (simp only [active, mem_filter, mem_univ, true_and]; omega)
    have hact_sub : active H ⊆ active G := fun v hv => by
      obtain ⟨w, hw⟩ := (mem_active_iff H).mp hv
      exact (mem_active_iff G).mpr ⟨w, hH_le hw⟩
    have hdisj : Disjoint (active H) {x, y} := by
      rw [Finset.disjoint_left]
      intro v hvH hvxy
      have hpos : 0 < (nbr H v).card := (mem_filter.mp hvH).2
      simp only [mem_insert, mem_singleton] at hvxy
      rcases hvxy with rfl | rfl <;> omega
    have hle := Finset.card_le_card (Finset.union_subset hact_sub hxy_sub)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hxy] at hle
    exact hle
  have hodd_bound : OddVertexCount G ≤ OddVertexCount H := by
    let OG := Finset.univ.filter fun v => (nbr G v).card % 2 = 1
    let OH := Finset.univ.filter fun v => (nbr H v).card % 2 = 1
    have hu_notG : u ∉ OG := by
      simp only [OG, mem_filter, mem_univ, true_and]; omega
    have hu_inH : u ∈ OH := by
      simp only [OH, mem_filter, mem_univ, true_and]; exact hdu_odd
    have hsub_erase : OG.erase z ⊆ OH.erase u := by
      intro v hv
      obtain ⟨hvz, hvG⟩ := mem_erase.mp hv
      have hvu : v ≠ u := fun hEq => hu_notG (hEq ▸ hvG)
      refine mem_erase.mpr ⟨hvu, ?_⟩
      simp only [OG, OH, mem_filter, mem_univ, true_and] at hvG ⊢
      by_cases hvC : v ∈ C
      · have h2 := hd_other_inC v hvC hvu; omega
      · rw [hd_outside v hvC hvz]; exact hvG
    have h1 := Finset.card_le_card hsub_erase
    have h2 : (OH.erase u).card + 1 = OH.card := Finset.card_erase_add_one hu_inH
    have h3 : OG.card ≤ (OG.erase z).card + 1 := by
      by_cases hzG : z ∈ OG
      · have := Finset.card_erase_add_one hzG; omega
      · rw [Finset.erase_eq_of_notMem hzG]; omega
    change OG.card ≤ OH.card
    omega
  have hk3_bound : K3ComponentCount H ≤ 2 := by
    let T : Finset V := insert z (((C.toFinset.erase x).erase y).erase u)
    have hT_card : T.card ≤ 2 := by
      have hx1 : x ∈ C.toFinset := List.mem_toFinset.mpr hxC
      have hy1 : y ∈ C.toFinset.erase x := mem_erase.mpr ⟨hxy.symm, List.mem_toFinset.mpr hyC⟩
      have hu1 : u ∈ (C.toFinset.erase x).erase y :=
        mem_erase.mpr ⟨huy, mem_erase.mpr ⟨hux, List.mem_toFinset.mpr huC⟩⟩
      have hc1 : (((C.toFinset.erase x).erase y).erase u).card = C.length - 3 := by
        rw [card_erase_of_mem hu1, card_erase_of_mem hy1, card_erase_of_mem hx1,
          List.toFinset_card_of_nodup hC.2.1]
        omega
      have hc2 : T.card ≤ (((C.toFinset.erase x).erase y).erase u).card + 1 :=
        Finset.card_insert_le _ _
      omega
    have hhit : ∀ S : Finset V, TriangleComponent H S → ∃ v ∈ S, v ∈ T := by
      intro S hS
      obtain ⟨v, hvS, hvdeg2, hvlt⟩ := newTriangle_hits ht0 hH_le hS
      refine ⟨v, hvS, ?_⟩
      by_cases hvz : v = z
      · rw [hvz]; exact mem_insert_self z _
      · have hvC : v ∈ C := by
          by_contra hnot
          have heq := hd_outside v hnot hvz
          omega
        have hvx : v ≠ x := fun hEq => by subst hEq; omega
        have hvy : v ≠ y := fun hEq => by subst hEq; omega
        have hvu : v ≠ u := fun hEq => by subst hEq; omega
        exact mem_insert_of_mem (mem_erase.mpr ⟨hvu, mem_erase.mpr ⟨hvy,
          mem_erase.mpr ⟨hvx, List.mem_toFinset.mpr hvC⟩⟩⟩)
    exact le_trans (k3ComponentCount_le_card_hitting H T hhit) hT_card
  have hscore : score H + 200 * (1 : ℕ) ≤ score G := by
    simp only [score, ht0]
    omega
  -- Step 4: Prove `Lift H G 1`.
  have hlift : Lift H G 1 := by
    intro P0 hP0
    have hm : Mixed H P0 [] := (pathDecomposition_iff_mixed_nil H P0).mp hP0
    have hends_pos : 0 < ends P0 u := odd_imp_ends_pos hm hdu_odd
    have hu_flat : u ∈ P0.flatMap pathEnds := List.count_pos_iff.mp hends_pos
    obtain ⟨r, hrP0, hur⟩ := List.mem_flatMap.mp hu_flat
    obtain ⟨P1, P2, hP0eq⟩ := List.append_of_mem hrP0
    obtain ⟨r', hr'_sp, _, ⟨hr'_ne, hr'_lst⟩, _, hr'_bag⟩ :=
      simplePath_orient_to_end (hP0.1 r hrP0) hur
    have hx_not_r' : x ∉ r' := by
      intro hxr'
      have hxact := mem_active_of_mem_simplePath hr'_sp hxr'
      have hpos : 0 < (nbr H x).card := (mem_filter.mp hxact).2
      omega
    -- Open `C` at `s(x, u) ∈ cycleSteps C`.
    have hxu_edge : s(x, u) ∈ cycleSteps C := by rwa [Sym2.eq_swap]
    obtain ⟨o, holen, hond, homem, ⟨hone, _, holst⟩, hobag⟩ :=
      open_cycle_at_edge hC.1 hC.2.1 hxu_edge
    have hz_not_o : z ∉ o := fun hzo => hz_notC ((homem z).mp hzo)
    let r_ext : List V := r' ++ [x]
    let q_new : List V := o ++ [z]
    let R : List (List V) := P1 ++ r_ext :: q_new :: P2
    have hr_ext_nd : r_ext.Nodup := by
      rw [List.nodup_append]
      refine ⟨hr'_sp.2.1, List.nodup_singleton x, fun a ha b hb hEq => ?_⟩
      rw [List.mem_singleton.mp hb] at hEq
      subst hEq
      exact hx_not_r' ha
    have hq_new_nd : q_new.Nodup := by
      rw [List.nodup_append]
      refine ⟨hond, List.nodup_singleton z, fun a ha b hb hEq => ?_⟩
      rw [List.mem_singleton.mp hb] at hEq
      subst hEq
      exact hz_not_o ha
    have hsteps_rext : steps r_ext = steps r' ++ [s(u, x)] := by
      simp only [r_ext]
      rw [steps_snoc hr'_ne x, hr'_lst]
    have hsteps_qnew : steps q_new = steps o ++ [s(u, z)] := by
      simp only [q_new]
      rw [steps_snoc hone z, holst]
    have hacc_raw : Accounts G (P0.flatMap steps ++ es) := by
      refine ⟨?_, fun e => ?_⟩
      · rw [List.nodup_append]
        refine ⟨hP0.2.1, hes_nd, fun e1 he1 e2 he2 hEq => ?_⟩
        subst hEq
        have heH : e1 ∈ H.edgeSet := (hP0.2.2 e1).mp he1
        rcases sym2_exists_eq e1 with ⟨a, b, rfl⟩
        exact heH.2 he2
      · rw [List.mem_append, hP0.2.2 e]
        rcases sym2_exists_eq e with ⟨a, b, rfl⟩
        change (H.Adj a b ∨ s(a, b) ∈ es) ↔ G.Adj a b
        constructor
        · rintro (hHab | hmem)
          · exact hH_le hHab
          · exact hes_sub _ hmem
        · intro hGab
          by_cases hmem : s(a, b) ∈ es
          · exact Or.inr hmem
          · exact Or.inl ⟨hGab, hmem⟩
    have hbag_R : (↑(R.flatMap steps) : Multiset (Sym2 V)) = ↑(P0.flatMap steps ++ es) := by
      have hflatR : (↑(R.flatMap steps) : Multiset (Sym2 V)) =
          ↑(P1.flatMap steps) + ↑(steps r_ext) + ↑(steps q_new) + ↑(P2.flatMap steps) := by
        simp only [R, List.flatMap_append, List.flatMap_cons, ← Multiset.coe_add]
        ac_rfl
      have hflatP0 : (↑(P0.flatMap steps) : Multiset (Sym2 V)) =
          ↑(P1.flatMap steps) + ↑(steps r) + ↑(P2.flatMap steps) := by
        rw [hP0eq]
        simp only [List.flatMap_append, List.flatMap_cons, ← Multiset.coe_add]
        ac_rfl
      rw [hflatR, hsteps_rext, hsteps_qnew]
      simp only [es, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil]
      rw [hflatP0, hr'_bag, hobag, Sym2.eq_swap (a := x) (b := u)]
      simp only [Multiset.add_cons, Multiset.cons_add, Multiset.add_zero]
      ac_rfl
    have hacc_R : Accounts G (R.flatMap steps) := accounts_of_multiset_eq hacc_raw hbag_R
    have hR_len : R.length ≤ P0.length + 1 := by
      rw [hP0eq]
      simp only [R, List.length_append, List.length_cons]
      omega
    refine ⟨R, ⟨fun p hp => ?_, hacc_R⟩, hR_len⟩
    have hp_edges : ∀ e ∈ steps p, e ∈ G.edgeSet := fun e he =>
      (hacc_R.2 e).mp (List.mem_flatMap.mpr ⟨p, hp, he⟩)
    simp only [R, List.mem_append, List.mem_cons] at hp
    rcases hp with hp1 | rfl | rfl | hp2
    · have hsp := hP0.1 p (by rw [hP0eq]; exact List.mem_append_left _ hp1)
      exact ⟨hsp.1, hsp.2.1, hp_edges⟩
    · exact ⟨by simp only [r_ext, List.length_append, List.length_singleton]; have := hr'_sp.1; omega,
        hr_ext_nd, hp_edges⟩
    · exact ⟨by simp only [q_new, List.length_append, List.length_singleton]; have := hC.1; omega,
        hq_new_nd, hp_edges⟩
    · have hsp := hP0.1 p (by rw [hP0eq]; exact List.mem_append_right _ (List.mem_cons_of_mem r hp2))
      exact ⟨hsp.1, hsp.2.1, hp_edges⟩
  exact ⟨H, 1, hedge_lt, hscore, hlift⟩

/-! ## Section 6: Main Degree-Two Reduction Theorem -/

private lemma exists_other_nbr_of_deg_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v w : V} (hdeg : (nbr G v).card = 2) (hw : G.Adj v w) :
    ∃ a : V, G.Adj v a ∧ a ≠ w := by
  have hw_mem : w ∈ nbr G v := (mem_nbr G).mpr hw
  have hpos : 0 < ((nbr G v).erase w).card := by
    rw [card_erase_of_mem hw_mem, hdeg]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  exact ⟨a, (mem_nbr G).mp (mem_of_mem_erase ha), (mem_erase.mp ha).1⟩

private lemma walk_stays_in_closed {V : Type*} {G : SimpleGraph V}
    {S : Finset V} (hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S)
    {u v : V} (w : G.Walk u v) (hu : u ∈ S) : v ∈ S := by
  induction w with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)

theorem degree_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : ActiveConnected G) (ht0 : K3ComponentCount G = 0)
    (hncyc : ¬ IsCycleSupport G) {x y : V}
    (hx : x ∈ degTwoEvenSet G) (hy : y ∈ degTwoEvenSet G) (hxy : x ≠ y) :
    Reduction G := by
  have hdx : (nbr G x).card = 2 := card_nbr_of_mem_degTwoEvenSet hx
  have hdy : (nbr G y).card = 2 := card_nbr_of_mem_degTwoEvenSet hy
  have hx_act : x ∈ active G := mem_active_of_mem_degTwoEvenSet hx
  have hy_act : y ∈ active G := mem_active_of_mem_degTwoEvenSet hy
  obtain ⟨P, hP, hPmin⟩ := exists_shortest_xyPath (hconn x hx_act y hy_act)
  have hchord : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → s(u, v) ∈ steps P :=
    fun _ hu _ hv hadj => shortest_xyPath_chordless hP hPmin hu hv hadj
  obtain ⟨hP_nd, ⟨hP_ne, hP_hd, hP_lst⟩, hP_st⟩ := hP
  have hxP : x ∈ P := hP_hd ▸ List.head_mem hP_ne
  have hyP : y ∈ P := hP_lst ▸ List.getLast_mem hP_ne
  -- Identify the neighbour `x1` of `x` along `P` and the other neighbour `a` of `x`.
  have hx_other : ∃ a : V, G.Adj x a ∧ a ∉ P ∧ a ∈ evenActive G := by
    cases hPeq : P with
    | nil => exact (hP_ne hPeq).elim
    | cons u t =>
      cases t with
      | nil =>
        have hhd1 : u = x :=
          (head_eq_of_eq hPeq hP_ne (List.cons_ne_nil u [])).symm.trans hP_hd
        have hlst1 : u = y :=
          (getLast_eq_of_eq hPeq hP_ne (List.cons_ne_nil u [])).symm.trans hP_lst
        exact (hxy (hhd1.symm.trans hlst1)).elim
      | cons x1 r =>
        have hu_eq : u = x :=
          (head_eq_of_eq hPeq hP_ne (List.cons_ne_nil u (x1 :: r))).symm.trans hP_hd
        subst u
        rw [hPeq] at hP_nd hP_st
        have hx_x1 : G.Adj x x1 := hP_st s(x, x1) (by rw [steps_cons_cons]; exact List.mem_cons_self)
        obtain ⟨a, hxa, ha_ne_x1⟩ := exists_other_nbr_of_deg_two hdx hx_x1
        have ha_notP : a ∉ x :: x1 :: r := by
          intro haP
          have hst : s(x, a) ∈ steps (x :: x1 :: r) := by
            rw [← hPeq]; exact hchord x hxP a (by rwa [hPeq]) hxa
          rw [steps_cons_cons, List.mem_cons] at hst
          rcases hst with hEq | htail
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨_, h⟩ | ⟨_, h2⟩
            · exact ha_ne_x1 h
            · exact hxa.ne h2.symm
          · exact (List.nodup_cons.mp hP_nd).1 (mem_of_mem_steps htail).1
        exact ⟨a, hxa, ha_notP, nbr_even_of_mem_degTwoEvenSet hx hxa⟩
  -- Identify the neighbour `y1` of `y` along `P` and the other neighbour `b` of `y`.
  have hy_other : ∃ b : V, G.Adj y b ∧ b ∉ P ∧ b ∈ evenActive G := by
    let Pr := P.reverse
    have hPr_ne : Pr ≠ [] := List.reverse_ne_nil_iff.mpr hP_ne
    have hPr_nd : Pr.Nodup := List.nodup_reverse.mpr hP_nd
    cases hPreq : Pr with
    | nil => exact (hPr_ne hPreq).elim
    | cons v t =>
      cases t with
      | nil =>
        have hlen1 : P.length = 1 := by
          have := congrArg List.length hPreq
          simpa [Pr] using this
        cases P with
        | nil => simp at hlen1
        | cons u s =>
          cases s with
          | nil =>
            simp only [List.head_cons, List.getLast_singleton] at hP_hd hP_lst
            exact (hxy (hP_hd.symm.trans hP_lst)).elim
          | cons _ _ => simp at hlen1
      | cons y1 r =>
        have hv_eq : v = y := by
          have h1 : Pr.head hPr_ne = P.getLast hP_ne := List.head_reverse hPr_ne
          rw [hP_lst] at h1
          exact (head_eq_of_eq hPreq hPr_ne (List.cons_ne_nil v (y1 :: r))).symm.trans h1
        subst v
        have hst_Pr : ∀ e ∈ steps Pr, e ∈ G.edgeSet := fun e he => by
          apply hP_st
          have hrev := steps_reverse_multiset P
          have hiff := iff_of_eq (congrArg (e ∈ ·) hrev)
          simpa only [Multiset.mem_coe, Pr] using hiff.mp he
        have hy_y1 : G.Adj y y1 :=
          hst_Pr s(y, y1) (by rw [hPreq, steps_cons_cons]; exact List.mem_cons_self)
        obtain ⟨b, hyb, hb_ne_y1⟩ := exists_other_nbr_of_deg_two hdy hy_y1
        have hb_notP : b ∉ P := by
          intro hbP
          have hstP : s(y, b) ∈ steps P := hchord y hyP b hbP hyb
          have hstPr : s(y, b) ∈ steps (y :: y1 :: r) := by
            rw [← hPreq]
            have hrev := steps_reverse_multiset P
            have hiff := iff_of_eq (congrArg (s(y, b) ∈ ·) hrev)
            simpa only [Multiset.mem_coe, Pr] using hiff.mpr hstP
          rw [steps_cons_cons, List.mem_cons] at hstPr
          rcases hstPr with hEq | htail
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨_, h⟩ | ⟨_, h2⟩
            · exact hb_ne_y1 h
            · exact hyb.ne h2.symm
          · rw [hPreq] at hPr_nd
            exact (List.nodup_cons.mp hPr_nd).1 (mem_of_mem_steps htail).1
        exact ⟨b, hyb, hb_notP, nbr_even_of_mem_degTwoEvenSet hy hyb⟩
  obtain ⟨a, hxa, ha_notP, ha_even⟩ := hx_other
  obtain ⟨b, hyb, hb_notP, hb_even⟩ := hy_other
  by_cases hab : a ≠ b
  · -- Open case: `a ≠ b`.
    exact open_reduction ht0 hxy hdx hdy ⟨hP_nd, ⟨hP_ne, hP_hd, hP_lst⟩, hP_st⟩
      hchord hxa hyb ha_notP hb_notP hab ha_even hb_even
  · -- Closed case: `a = b`.
    push Not at hab
    subst b
    -- The path `[x, a, y]` shows `P.length ≤ 3`.
    have h3_path : IsXYPath G x y [x, a, y] := by
      refine ⟨?_, ⟨List.cons_ne_nil _ _, rfl, rfl⟩, ?_⟩
      · simp [hxa.ne, hxy, hyb.ne.symm]
      · intro e he
        simp only [steps_cons_cons, steps_singleton, List.mem_cons, List.mem_nil_iff,
          or_false] at he
        rcases he with rfl | rfl
        · exact hxa
        · exact hyb.symm
    have hPlen_le3 : P.length ≤ 3 := hPmin [x, a, y] h3_path
    -- Analyze `P` by its length (`2` or `3`).
    cases P with
    | nil => exact (hP_ne rfl).elim
    | cons u0 t0 =>
      simp only [List.head_cons] at hP_hd
      subst u0
      cases t0 with
      | nil =>
        simp only [List.getLast_singleton] at hP_lst
        exact (hxy hP_lst).elim
      | cons m t1 =>
        cases t1 with
        | nil =>
          -- `P = [x, y]`, `C = [a, x, y]` (triangle).
          simp only [List.getLast_cons (List.cons_ne_nil m []), List.getLast_singleton] at hP_lst
          subst m
          have hxy_adj : G.Adj x y := hP_st s(x, y) (by simp [steps_cons_cons])
          let C : List V := [a, x, y]
          have hC_nd : C.Nodup := List.nodup_cons.mpr ⟨ha_notP, hP_nd⟩
          have hC_sc : SimpleCycle G C := by
            refine ⟨by simp [C], hC_nd, fun e he => ?_⟩
            change e ∈ [s(a, x), s(x, y), s(y, a)] at he
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
            rcases he with rfl | rfl | rfl
            · exact hxa.symm
            · exact hxy_adj
            · exact hyb
          have hda_even : 0 < (nbr G a).card ∧ (nbr G a).card % 2 = 0 := mem_evenActive.mp ha_even
          have hda4 : 4 ≤ (nbr G a).card := by
            by_contra hlt
            have hda2 : (nbr G a).card = 2 := by omega
            have hnbr_a : nbr G a = {x, y} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_pair hxy, hda2])).symm
              intro w hw
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact (mem_nbr G).mpr hxa.symm
              · exact (mem_nbr G).mpr hyb.symm
            have hnbr_x : nbr G x = {a, y} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_pair hyb.ne.symm, hdx])).symm
              intro w hw
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact (mem_nbr G).mpr hxa
              · exact (mem_nbr G).mpr hxy_adj
            have hnbr_y : nbr G y = {a, x} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_pair hxa.ne.symm, hdy])).symm
              intro w hw
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact (mem_nbr G).mpr hyb
              · exact (mem_nbr G).mpr hxy_adj.symm
            have htri : TriangleComponent G ({a, x, y} : Finset V) := by
              refine ⟨?_, fun w hw z => ?_⟩
              · rw [card_insert_of_notMem, card_pair hxy]
                simp [hxa.ne.symm, hyb.ne.symm]
              · simp only [mem_insert, mem_singleton] at hw
                rcases hw with rfl | rfl | rfl
                · rw [← mem_nbr G, hnbr_a]
                  simp only [mem_insert, mem_singleton]
                  constructor
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inr (Or.inl rfl), hxa.ne⟩
                    · exact ⟨Or.inr (Or.inr rfl), hyb.ne⟩
                  · rintro ⟨rfl | rfl | rfl, hne⟩
                    · exact (hne rfl).elim
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                · rw [← mem_nbr G, hnbr_x]
                  simp only [mem_insert, mem_singleton]
                  constructor
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inl rfl, hxa.ne.symm⟩
                    · exact ⟨Or.inr (Or.inr rfl), hxy.symm⟩
                  · rintro ⟨rfl | rfl | rfl, hne⟩
                    · exact Or.inl rfl
                    · exact (hne rfl).elim
                    · exact Or.inr rfl
                · rw [← mem_nbr G, hnbr_y]
                  simp only [mem_insert, mem_singleton]
                  constructor
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inl rfl, hyb.ne.symm⟩
                    · exact ⟨Or.inr (Or.inl rfl), hxy⟩
                  · rintro ⟨rfl | rfl | rfl, hne⟩
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                    · exact (hne rfl).elim
            have hpos : 0 < K3ComponentCount G :=
              Finset.card_pos.mpr ⟨{a, x, y}, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), htri⟩⟩
            omega
          exact closed_reduction ht0 hC_sc (by simp [C])
            (by simp [C]) (by simp [C]) (by simp [C])
            hxy hxa.ne.symm hyb.ne.symm hdx hdy hda4 hda_even.2
            (by change s(a, x) ∈ [s(a, x), s(x, y), s(y, a)]; simp)
        | cons u2 t2 =>
          cases t2 with
          | cons _ _ =>
            simp only [List.length_cons] at hPlen_le3
            omega
          | nil =>
            -- `P = [x, m, y]`, `C = [a, x, m, y]` (4-cycle).
            have hu2 : u2 = y := by
              simpa [List.getLast_cons (List.cons_ne_nil u2 [])] using hP_lst
            subst u2
            have hxm : G.Adj x m := hP_st s(x, m) (by simp [steps_cons_cons])
            have hmy : G.Adj m y := hP_st s(m, y) (by simp [steps_cons_cons])
            have hm_even : m ∈ evenActive G := nbr_even_of_mem_degTwoEvenSet hx hxm
            have hda_even : 0 < (nbr G a).card ∧ (nbr G a).card % 2 = 0 := mem_evenActive.mp ha_even
            have hdm_even : 0 < (nbr G m).card ∧ (nbr G m).card % 2 = 0 := mem_evenActive.mp hm_even
            let C : List V := [a, x, m, y]
            have hC_nd : C.Nodup := List.nodup_cons.mpr ⟨ha_notP, hP_nd⟩
            have hC_sc : SimpleCycle G C := by
              refine ⟨by simp [C], hC_nd, fun e he => ?_⟩
              change e ∈ [s(a, x), s(x, m), s(m, y), s(y, a)] at he
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
              rcases he with rfl | rfl | rfl | rfl
              · exact hxa.symm
              · exact hxm
              · exact hmy
              · exact hyb
            have hma : a ≠ m := fun hEq => ha_notP (by simp [hEq])
            -- At least one of `a, m` has degree `≥ 4`, else `G` is a pure 4-cycle!
            have h4_or : 4 ≤ (nbr G a).card ∨ 4 ≤ (nbr G m).card := by
              by_contra hboth
              push Not at hboth
              have hda2 : (nbr G a).card = 2 := by omega
              have hdm2 : (nbr G m).card = 2 := by omega
              have hnbr_a : nbr G a = {x, y} := by
                refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_pair hxy, hda2])).symm
                intro w hw; simp only [mem_insert, mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact (mem_nbr G).mpr hxa.symm
                · exact (mem_nbr G).mpr hyb.symm
              have hnbr_m : nbr G m = {x, y} := by
                refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_pair hxy, hdm2])).symm
                intro w hw; simp only [mem_insert, mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact (mem_nbr G).mpr hxm.symm
                · exact (mem_nbr G).mpr hmy
              have hnbr_x : nbr G x = {a, m} := by
                refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_pair hma, hdx])).symm
                intro w hw; simp only [mem_insert, mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact (mem_nbr G).mpr hxa
                · exact (mem_nbr G).mpr hxm
              have hnbr_y : nbr G y = {a, m} := by
                refine (Finset.eq_of_subset_of_card_le ?_ (by rw [card_pair hma, hdy])).symm
                intro w hw; simp only [mem_insert, mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact (mem_nbr G).mpr hyb
                · exact (mem_nbr G).mpr hmy.symm
              let S4 : Finset V := {a, x, m, y}
              have hS4_closed : ∀ u ∈ S4, ∀ w, G.Adj u w → w ∈ S4 := by
                intro u hu w hadj
                have hw_nbr : w ∈ nbr G u := (mem_nbr G).mpr hadj
                simp only [S4, mem_insert, mem_singleton] at hu ⊢
                rcases hu with rfl | rfl | rfl | rfl
                · rw [hnbr_a] at hw_nbr; simp only [mem_insert, mem_singleton] at hw_nbr; tauto
                · rw [hnbr_x] at hw_nbr; simp only [mem_insert, mem_singleton] at hw_nbr; tauto
                · rw [hnbr_m] at hw_nbr; simp only [mem_insert, mem_singleton] at hw_nbr; tauto
                · rw [hnbr_y] at hw_nbr; simp only [mem_insert, mem_singleton] at hw_nbr; tauto
              apply hncyc
              refine ⟨?_, fun w hw => ?_⟩
              · exact Finset.card_pos.mpr ⟨s(a, x), mem_filter.mpr ⟨mem_univ _, hxa.symm⟩⟩
              · obtain ⟨W⟩ := hconn x hx_act w hw
                have hwS4 : w ∈ S4 := walk_stays_in_closed hS4_closed W (by simp [S4])
                simp only [S4, mem_insert, mem_singleton] at hwS4
                rcases hwS4 with rfl | rfl | rfl | rfl
                · exact hda2
                · exact hdx
                · exact hdm2
                · exact hdy
            rcases h4_or with hda4 | hdm4
            · exact closed_reduction ht0 hC_sc (by simp [C])
                (by simp [C]) (by simp [C]) (by simp [C])
                hxy hxa.ne.symm hyb.ne.symm hdx hdy hda4 hda_even.2
                (by change s(a, x) ∈ [s(a, x), s(x, m), s(m, y), s(y, a)]; simp)
            · exact closed_reduction ht0 hC_sc (by simp [C])
                (by simp [C]) (by simp [C]) (by simp [C])
                hxy hxm.ne.symm hmy.ne hdx hdy hdm4 hdm_even.2
                (by change s(m, x) ∈ [s(a, x), s(x, m), s(m, y), s(y, a)]; simp [Sym2.eq_swap])

end
end Gallai
