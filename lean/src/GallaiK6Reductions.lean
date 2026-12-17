import GallaiBridge
import GallaiRotations
import GallaiShort
import GallaiPacket7
import GallaiDK
import GallaiBotlerSambinelli
import GallaiK6Hx3

/-!
# GallaiK6Reductions: Weight-Independent Local Restorations and Structural Dichotomies

Self-contained, weight-independent local path-decomposition restorations and pure `J = G[E]`
structural dichotomies (reusable across `15n/23`, `9n/14`, and `5n/8`):
1. Cycle-free simultaneous tracing (`traced_simultaneous_nocycle`) and the Stronger Five-Spoke
   Rule `(F)` (`restore_five_crossing`), subsuming `R3` (Quintuple), 1-leaf auxiliary drops,
   and `h = 4` two-leaf restorations.
2. Double-star restoration (`restore_pair_cycles`, `restore_R9`) for `q_x <= 1, q_y <= 3` or
   `q_x, q_y <= 2`, and `Split-4` restoration (`restore_split4`) for adjacent 6-vertices
   sharing 4 common even neighbors.
3. Degree-4 local restorations (`restore_deg4_c23_core`, `restore_three_centre_path`,
   `restore_deg4_twin`).
4. Pure graph-theoretic structural dichotomies (`six_degree_or_K7`, `five_degree_or_K6`,
   `four_degree_impossible`) showing that in the absence of these local reductions, every
   component of `J = G[E]` with maximum degree at least 4 is `K_6` or `K_7`.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Path-Part Star, Cycle-Free Simultaneous Tracing, and Stronger Five-Spoke Rule (F) -/

section FiveSpoke

variable {V : Type*} [Fintype V]

/-- Apply `star` to the path-only subgraph of `Mixed G1 R1 C1` and recombine with untouched `C1`,
    tracking exact `StarEnds` on the path part! -/
lemma star_on_pathPart
    {G1 : SimpleGraph V} {R1 C1 : List (List V)} (hm1 : Mixed G1 R1 C1)
    {x : V} {X : Finset V} (hfresh : FreshStar G1 x X)
    (hends : ∀ v ∈ nbr G1 x ∪ X, 0 < ends R1 v) :
    ∃ R2 C2 : List (List V),
      Mixed (addStar G1 x X) R2 (C2 ++ C1) ∧
      Common x C2 ∧
      R2.length + C2.length = R1.length ∧
      2 * C2.length ≤ X.card ∧
      StarEnds R1 R2 x X C2.length := by
  let F1 := graphOfSym2 (· ∈ R1.flatMap steps)
  have hnd_app := List.nodup_append.mp hm1.2.2.1
  have hdisj : ∀ e, e ∈ R1.flatMap steps → e ∉ C1.flatMap cycleSteps :=
    fun e heR heC => hnd_app.2.2 e heR e heC rfl
  have hF1_edges : ∀ e, e ∈ F1.edgeSet ↔ e ∈ R1.flatMap steps := by
    intro e
    rw [mem_edgeSet_graphOfSym2]
    refine ⟨fun h => h.2, fun heR => ⟨?_, heR⟩⟩
    have hG1 : e ∈ G1.edgeSet := (hm1.2.2.2 e).mp (List.mem_append_left _ heR)
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    rw [Sym2.mk_isDiag_iff]; exact hG1.ne
  have hF1_le : F1 ≤ G1 := fun u v hF =>
    (hm1.2.2.2 s(u, v)).mp (List.mem_append_left _ ((hF1_edges s(u, v)).mp hF))
  have hF1_pd : PathDecomposition F1 R1 :=
    ⟨fun p hp => ⟨(hm1.1 p hp).1, (hm1.1 p hp).2.1, fun e he =>
      (hF1_edges e).mpr (List.mem_flatMap.mpr ⟨p, hp, he⟩)⟩, ⟨hnd_app.1, fun e => (hF1_edges e).symm⟩⟩
  have hfresh_F1 : FreshStar F1 x X := ⟨hfresh.1, fun z hz h => hfresh.2 z hz (hF1_le h)⟩
  have hends_F1 : ∀ v ∈ nbr F1 x ∪ X, 0 < ends R1 v := fun v hv => by
    apply hends v
    rcases mem_union.mp hv with hvF | hvX
    · exact mem_union_left _ ((mem_nbr G1).mpr (hF1_le ((mem_nbr F1).mp hvF)))
    · exact mem_union_right _ hvX
  obtain ⟨R2, C2, hm2, hcom2, hlen2, hC2_le, hse2⟩ := star hF1_pd hfresh_F1 hends_F1
  have hadd_le : addStar F1 x X ≤ addStar G1 x X := fun u v h => by
    rcases h with hF | hX
    · exact Or.inl (hF1_le hF)
    · exact Or.inr hX
  have hG1_le : G1 ≤ addStar G1 x X := fun _ _ h => Or.inl h
  refine ⟨R2, C2, ⟨fun p hp => ?_, fun c hc => ?_, ?_, ?_⟩, hcom2, hlen2, hC2_le, hse2⟩
  · have hsp := hm2.1 p hp
    exact ⟨hsp.1, hsp.2.1, fun e he => by
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩; exact hadd_le (hsp.2.2 _ he)⟩
  · rcases List.mem_append.mp hc with h2 | h1
    · have hsc := hm2.2.1 c h2
      exact ⟨hsc.1, hsc.2.1, fun e he => by
        rcases sym2_exists_eq e with ⟨u, v, rfl⟩; exact hadd_le (hsc.2.2 _ he)⟩
    · have hsc := hm1.2.1 c h1
      exact ⟨hsc.1, hsc.2.1, fun e he => by
        rcases sym2_exists_eq e with ⟨u, v, rfl⟩; exact hG1_le (hsc.2.2 _ he)⟩
  · rw [List.flatMap_append, ← List.append_assoc, List.nodup_append]
    refine ⟨hm2.2.2.1, hnd_app.2.1, fun e1 he1 e2 he2 hEq => ?_⟩
    subst hEq
    have h1 : e1 ∈ (addStar F1 x X).edgeSet := (hm2.2.2.2 e1).mp he1
    have h2 : e1 ∈ G1.edgeSet := (hm1.2.2.2 e1).mp (List.mem_append_right _ he2)
    rcases sym2_exists_eq e1 with ⟨u, v, rfl⟩
    rcases h1 with hF | ⟨_, z, hz, hEq'⟩
    · exact hdisj s(u, v) ((hF1_edges s(u, v)).mp hF) he2
    · rw [Sym2.eq_iff] at hEq'
      rcases hEq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hfresh.2 _ hz h2
      · exact hfresh.2 _ hz h2.symm
  · intro e
    rw [List.flatMap_append, ← List.append_assoc, List.mem_append, hm2.2.2.2 e]
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    constructor
    · rintro (hnew | hC1)
      · exact hadd_le hnew
      · exact hG1_le ((hm1.2.2.2 s(u, v)).mp (List.mem_append_right _ hC1))
    · rintro (hG1 | hX)
      · have hmem := (hm1.2.2.2 s(u, v)).mpr hG1
        rcases List.mem_append.mp hmem with hR1 | hC1
        · exact Or.inl (Or.inl ((hF1_edges s(u, v)).mpr hR1))
        · exact Or.inr hC1
      · exact Or.inl (Or.inr hX)

omit [Fintype V] in
/-- Cycle-free variant of `simultaneous_edit`: when every path `i` has at most one marked
    occurrence with `predBefore x (orient P o) = none`, no cycle is created (`C = []`). -/
private lemma simultaneous_edit_nocycle {P : List (List V)} (hP2 : ∀ p ∈ P, 2 ≤ p.length)
    (hndP : ∀ p ∈ P, p.Nodup) (x : V) (M : Finset (EndOcc P))
    (hM_ne : ∀ o ∈ M, occVertex hP2 o ≠ x)
    (hno_two : ∀ i : Fin P.length,
      ((({(i, false), (i, true)} : Finset (EndOcc P)) ∩ M).filter
        fun o => predBefore x (orient P o) = none).card ≤ 1) :
    let occAdd := fun o : EndOcc P => ({s(x, occVertex hP2 o)} : Multiset (Sym2 V))
    let occRem := fun o : EndOcc P =>
      match predBefore x (orient P o) with | some y => ({s(x, y)} : Multiset (Sym2 V)) | none => 0
    let occLost := fun o : EndOcc P => ({occVertex hP2 o} : Multiset V)
    let occGain := fun o : EndOcc P =>
      match predBefore x (orient P o) with | some y => ({y} : Multiset V) | none => ({x} : Multiset V)
    ∃ R : List (List V),
      (∀ q ∈ R, 2 ≤ q.length ∧ q.Nodup) ∧
      R.length = P.length ∧
      (↑(R.flatMap steps) : Multiset (Sym2 V)) + ∑ o ∈ M, occRem o =
        ↑(P.flatMap steps) + ∑ o ∈ M, occAdd o ∧
      (↑(R.flatMap pathEnds) : Multiset V) + ∑ o ∈ M, occLost o =
        ↑(P.flatMap pathEnds) + ∑ o ∈ M, occGain o := by
  intro occAdd occRem occLost occGain
  let fR : Fin P.length → List (List V) := fun i =>
    (editLocal (P.get i) x (decide ((i, false) ∈ M)) (decide ((i, true) ∈ M))).1
  let fC : Fin P.length → List (List V) := fun i =>
    (editLocal (P.get i) x (decide ((i, false) ∈ M)) (decide ((i, true) ∈ M))).2
  let R := (List.finRange P.length).flatMap fR
  have hspec := fun i : Fin P.length => editLocal_spec hP2 hndP x M hM_ne i
  have hfC_nil : ∀ i : Fin P.length, fC i = [] := fun i => by
    have h1 : 2 * (fC i).length ≤ ((({(i, false), (i, true)} : Finset (EndOcc P)) ∩ M).filter
        fun o => predBefore x (orient P o) = none).card := (hspec i).2.2.2.1
    have h2 := hno_two i
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hP_steps : (↑(P.flatMap steps) : Multiset (Sym2 V)) =
      ∑ i : Fin P.length, (↑(steps (P.get i)) : Multiset (Sym2 V)) := by
    have hP_eq : P = (List.finRange P.length).map P.get :=
      List.ext_getElem (by simp) fun k h1 h2 => by simp
    conv_lhs => rw [hP_eq]
    rw [List.flatMap_map, flatMap_coe_multiset, sum_finRange_eq]
  have hP_ends : (↑(P.flatMap pathEnds) : Multiset V) =
      ∑ i : Fin P.length, (↑(pathEnds (P.get i)) : Multiset V) := by
    have hP_eq : P = (List.finRange P.length).map P.get :=
      List.ext_getElem (by simp) fun k h1 h2 => by simp
    conv_lhs => rw [hP_eq]
    rw [List.flatMap_map, flatMap_coe_multiset, sum_finRange_eq]
  have hR_steps : (↑(R.flatMap steps) : Multiset (Sym2 V)) =
      ∑ i : Fin P.length, (↑((fR i).flatMap steps) : Multiset (Sym2 V)) := by
    rw [show R = (List.finRange P.length).flatMap fR from rfl, List.flatMap_assoc,
      flatMap_coe_multiset, sum_finRange_eq]
  have hR_ends : (↑(R.flatMap pathEnds) : Multiset V) =
      ∑ i : Fin P.length, (↑((fR i).flatMap pathEnds) : Multiset V) := by
    rw [show R = (List.finRange P.length).flatMap fR from rfl, List.flatMap_assoc,
      flatMap_coe_multiset, sum_finRange_eq]
  have hR_len : R.length = ∑ i : Fin P.length, (fR i).length := by
    rw [show R = (List.finRange P.length).flatMap fR from rfl, List.length_flatMap, sum_finRange_eq]
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, hqi⟩ := List.mem_flatMap.mp hq
    exact (hspec i).1 q hqi
  · rw [hR_len]
    have h1 : ∀ i : Fin P.length, (fR i).length = 1 := fun i => by
      have hs : (fR i).length + (fC i).length = 1 := (hspec i).2.2.1
      have h0 : (fC i).length = 0 := by rw [hfC_nil i]; rfl
      omega
    simp [h1]
  · rw [hR_steps, hP_steps, ← sum_fin_bool_partition M occRem, ← sum_fin_bool_partition M occAdd,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (↑((fR i).flatMap steps) : Multiset (Sym2 V)) + ↑((fC i).flatMap cycleSteps) +
        ∑ o ∈ ({(i, false), (i, true)} : Finset (EndOcc P)) ∩ M, occRem o =
        ↑(steps (P.get i)) + ∑ o ∈ ({(i, false), (i, true)} : Finset (EndOcc P)) ∩ M, occAdd o :=
      (hspec i).2.2.2.2.1
    rw [hfC_nil i] at h1
    simpa only [List.flatMap_nil, Multiset.coe_nil, add_zero] using h1
  · rw [hR_ends, hP_ends, ← sum_fin_bool_partition M occLost, ← sum_fin_bool_partition M occGain,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (↑((fR i).flatMap pathEnds) : Multiset V) +
        ∑ o ∈ ({(i, false), (i, true)} : Finset (EndOcc P)) ∩ M, occLost o +
        Multiset.replicate (2 * (fC i).length) x =
        ↑(pathEnds (P.get i)) + ∑ o ∈ ({(i, false), (i, true)} : Finset (EndOcc P)) ∩ M, occGain o :=
      (hspec i).2.2.2.2.2
    rw [hfC_nil i] at h1
    simpa only [List.length_nil, mul_zero, Multiset.replicate_zero, add_zero] using h1

/-- **Traced Simultaneous Cycle-Free Star:**
    For a fresh star `xZ` with `Miss F P x = ∅` and all leaves supplying ends, tracing all
    leaves of `Z` partitions `Z` into classes of size at most 2 by terminal path index;
    executing any subset `I ⊆ Z` with pairwise distinct terminal path indices restores `xI`
    with ZERO cycles, preserving path count and `StarEnds P R x I 0`. -/
lemma traced_simultaneous_nocycle {F : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition F P) {x : V} {Z : Finset V} (hZne : Z.Nonempty)
    (hfresh : FreshStar F x Z) (hends : ∀ v ∈ nbr F x ∪ Z, 0 < ends P v) :
    ∃ f : V → Fin P.length,
      (∀ i : Fin P.length, (Z.filter fun z => f z = i).card ≤ 2) ∧
      ∀ I : Finset V, I ⊆ Z → Set.InjOn f (I : Set V) →
        ∃ R : List (List V),
          PathDecomposition (addStar F x I) R ∧
          R.length = P.length ∧
          StarEnds P R x I 0 := by
  have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hP.1 p hp).1
  have hndP : ∀ p ∈ P, p.Nodup := fun p hp => (hP.1 p hp).2.1
  let stepOcc : EndOcc P → Option (EndOcc P) := fun o =>
    match predBefore x (orient P o) with
    | none => none
    | some y => if h : 0 < ends P y then some (canonOcc hP2 y h) else none
  let N := Fintype.card (EndOcc P)
  let tr : EndOcc P → List (EndOcc P) := fun s => traceAux stepOcc N s
  let lastOf : EndOcc P → EndOcc P := fun s => (tr s).getLast (traceAux_ne_nil stepOcc N s)
  have hstep_inj : ∀ o1 o2 o', stepOcc o1 = some o' → stepOcc o2 = some o' → o1 = o2 := by
    intro o1 o2 o' h1 h2
    dsimp only [stepOcc] at h1 h2
    cases hp1 : predBefore x (orient P o1) with
    | none => rw [hp1] at h1; cases h1
    | some y1 =>
      rw [hp1] at h1; dsimp only at h1; split_ifs at h1 with hy1
      cases hp2 : predBefore x (orient P o2) with
      | none => rw [hp2] at h2; cases h2
      | some y2 =>
        rw [hp2] at h2; dsimp only at h2; split_ifs at h2 with hy2
        have hy_eq : y1 = y2 := by
          calc y1 = occVertex hP2 (canonOcc hP2 y1 hy1) := (occVertex_canonOcc hP2 y1 hy1).symm
            _ = occVertex hP2 o' := by rw [Option.some.inj h1]
            _ = occVertex hP2 (canonOcc hP2 y2 hy2) := by rw [← Option.some.inj h2]
            _ = y2 := occVertex_canonOcc hP2 y2 hy2
        subst hy_eq
        exact predBefore_orient_inj hndP hP.2.1 x hp1 hp2
  have hpred_adj : ∀ o y, predBefore x (orient P o) = some y → F.Adj x y := by
    intro o y hpy
    have hst : s(y, x) ∈ steps (P.get o.1) := (mem_steps_orient_iff o _).mp (predBefore_mem_steps hpy)
    exact ((hP.1 _ (List.get_mem P o.1)).2.2 _ hst).symm
  let hstartOf : ∀ z ∈ Z, EndOcc P := fun z hz => canonOcc hP2 z (hends z (mem_union_right _ hz))
  have hstart_v : ∀ z (hz : z ∈ Z), occVertex hP2 (hstartOf z hz) = z := fun z hz =>
    occVertex_canonOcc hP2 z (hends z (mem_union_right _ hz))
  have hno_start : ∀ z (hz : z ∈ Z), ∀ a, stepOcc a ≠ some (hstartOf z hz) := by
    intro z hz a hEq
    dsimp only [stepOcc] at hEq
    cases hpa : predBefore x (orient P a) with
    | none => rw [hpa] at hEq; cases hEq
    | some y =>
      rw [hpa] at hEq; dsimp only at hEq; split_ifs at hEq with hy
      have hcs : canonOcc hP2 y hy = hstartOf z hz := Option.some.inj hEq
      have hyz : y = z := by
        calc y = occVertex hP2 (canonOcc hP2 y hy) := (occVertex_canonOcc hP2 y hy).symm
          _ = occVertex hP2 (hstartOf z hz) := by rw [hcs]
          _ = z := hstart_v z hz
      exact hfresh.2 z hz (hyz ▸ hpred_adj a y hpa)
  have htr_term : ∀ z (hz : z ∈ Z), stepOcc (lastOf (hstartOf z hz)) = none := fun z hz =>
    traceAux_last_none stepOcc N _ (by
      have hN : iterStep stepOcc (hstartOf z hz) N = none :=
        iterStep_terminates hstep_inj (hno_start z hz)
      change (iterStep stepOcc (hstartOf z hz) N).bind stepOcc = none
      rw [hN]; rfl)
  have hlast_none : ∀ z (hz : z ∈ Z), predBefore x (orient P (lastOf (hstartOf z hz))) = none := by
    intro z hz
    have hterm := htr_term z hz
    dsimp only [stepOcc] at hterm
    cases hp : predBefore x (orient P (lastOf (hstartOf z hz))) with
    | none => rfl
    | some y =>
      rw [hp] at hterm; dsimp only at hterm
      have hy : 0 < ends P y := hends y (mem_union_left _ ((mem_nbr F).mpr (hpred_adj _ y hp)))
      rw [dif_pos hy] at hterm; cases hterm
  -- Define `f : V → Fin P.length` (arbitrary outside `Z`).
  let lastZ : V → Option (EndOcc P) := fun z =>
    if hz : z ∈ Z then some (lastOf (hstartOf z hz)) else none
  have hlast_inj : ∀ z1 (hz1 : z1 ∈ Z) z2 (hz2 : z2 ∈ Z),
      lastOf (hstartOf z1 hz1) = lastOf (hstartOf z2 hz2) → z1 = z2 := by
    intro z1 hz1 z2 hz2 hEq
    by_contra hne
    have hsne : hstartOf z1 hz1 ≠ hstartOf z2 hz2 := fun hs =>
      hne (by rw [← hstart_v z1 hz1, ← hstart_v z2 hz2, hs])
    have h1m : lastOf (hstartOf z1 hz1) ∈ tr (hstartOf z1 hz1) := List.getLast_mem _
    have h2m : lastOf (hstartOf z1 hz1) ∈ tr (hstartOf z2 hz2) := hEq ▸ List.getLast_mem _
    obtain ⟨i, _, hi⟩ := (mem_traceAux_iff stepOcc N _ _).mp h1m
    obtain ⟨j, _, hj⟩ := (mem_traceAux_iff stepOcc N _ _).mp h2m
    exact iterStep_disj hstep_inj hsne (hno_start z1 hz1) (hno_start z2 hz2) hi hj
  obtain ⟨z0, hz0⟩ := hZne
  let i0 : Fin P.length := (lastOf (hstartOf z0 hz0)).1
  let f : V → Fin P.length := fun z =>
    if hz : z ∈ Z then (lastOf (hstartOf z hz)).1 else i0
  refine ⟨f, ?_, ?_⟩
  · intro i
    let g : {z : V // z ∈ Z.filter fun z => f z = i} → Bool := fun z =>
      (lastOf (hstartOf z.1 (mem_filter.mp z.2).1)).2
    have hginj : Function.Injective g := by
      intro z1 z2 hEq
      have hz1 := (mem_filter.mp z1.2).1
      have hz2 := (mem_filter.mp z2.2).1
      have hf1 : (lastOf (hstartOf z1.1 hz1)).1 = i := by
        have := (mem_filter.mp z1.2).2; simp only [f, dif_pos hz1] at this; exact this
      have hf2 : (lastOf (hstartOf z2.1 hz2)).1 = i := by
        have := (mem_filter.mp z2.2).2; simp only [f, dif_pos hz2] at this; exact this
      have hpair : lastOf (hstartOf z1.1 hz1) = lastOf (hstartOf z2.1 hz2) :=
        Prod.ext (hf1.trans hf2.symm) hEq
      exact Subtype.ext (hlast_inj z1.1 hz1 z2.1 hz2 hpair)
    have hcard := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_coe, Fintype.card_bool] at hcard
    exact hcard
  · intro I hI hInj
    exact (by
      let pick : {z : V // z ∈ I} → EndOcc P := fun z => hstartOf z.1 (hI z.2)
      have hpick_v : ∀ z : {z : V // z ∈ I}, occVertex hP2 (pick z) = z.1 := fun z =>
        hstart_v z.1 (hI z.2)
      have hpick_inj : Function.Injective pick := fun z1 z2 hEq =>
        Subtype.ext (by rw [← hpick_v z1, ← hpick_v z2, hEq])
      let S : Finset (EndOcc P) := I.attach.image pick
      have hScard : S.card = I.card := by
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach]
      have hS_tr_nodup : ∀ s ∈ S, (tr s).Nodup := fun s hs => by
        obtain ⟨z, _, rfl⟩ := mem_image.mp hs
        exact traceAux_nodup hstep_inj (hno_start z.1 (hI z.2)) N
      have hS_tr_disj : Set.PairwiseDisjoint (S : Set (EndOcc P)) (fun s => (tr s).toFinset) := by
        intro s1 hs1 s2 hs2 hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro o ho1 ho2
        rw [List.mem_toFinset, mem_traceAux_iff] at ho1 ho2
        obtain ⟨i, _, hi⟩ := ho1; obtain ⟨j, _, hj⟩ := ho2
        obtain ⟨z1, _, rfl⟩ := mem_image.mp hs1
        obtain ⟨z2, _, rfl⟩ := mem_image.mp hs2
        exact iterStep_disj hstep_inj hne (hno_start z1.1 (hI z1.2)) (hno_start z2.1 (hI z2.2)) hi hj
      let M : Finset (EndOcc P) := S.biUnion fun s => (tr s).toFinset
      have hM_ne : ∀ o ∈ M, occVertex hP2 o ≠ x := by
        intro o ho
        obtain ⟨s, hs, hos⟩ := Finset.mem_biUnion.mp ho
        obtain ⟨z, _, rfl⟩ := mem_image.mp hs
        rw [List.mem_toFinset, mem_traceAux_iff] at hos
        obtain ⟨m, _, hm⟩ := hos
        cases m with
        | zero =>
          have hso : pick z = o := Option.some.inj hm
          rw [← hso, hpick_v z]; exact fun h => hfresh.1 (h ▸ hI z.2)
        | succ m' =>
          obtain ⟨a, _, ha⟩ := iterStep_succ_eq_some hm
          dsimp only [stepOcc] at ha
          cases hpa : predBefore x (orient P a) with
          | none => rw [hpa] at ha; cases ha
          | some y =>
            rw [hpa] at ha; dsimp only at ha; split_ifs at ha with hy
            rw [← Option.some.inj ha, occVertex_canonOcc]
            exact (hpred_adj a y hpa).ne.symm
      have hno_two : ∀ i : Fin P.length,
          ((({(i, false), (i, true)} : Finset (EndOcc P)) ∩ M).filter
            fun o => predBefore x (orient P o) = none).card ≤ 1 := by
        intro i
        refine Finset.card_le_one.mpr fun o1 ho1 o2 ho2 => ?_
        obtain ⟨ho1_in, hp1⟩ := mem_filter.mp ho1
        obtain ⟨ho2_in, hp2⟩ := mem_filter.mp ho2
        obtain ⟨ho1_i, ho1M⟩ := mem_inter.mp ho1_in
        obtain ⟨ho2_i, ho2M⟩ := mem_inter.mp ho2_in
        obtain ⟨s1, hs1, ho1s⟩ := Finset.mem_biUnion.mp ho1M
        obtain ⟨s2, hs2, ho2s⟩ := Finset.mem_biUnion.mp ho2M
        have ho1_last : o1 = lastOf s1 := by
          by_contra hne
          exact chain_mem_step_ne_none (tr s1) (traceAux_ne_nil stepOcc N s1)
            (traceAux_chain stepOcc N s1) o1 (List.mem_toFinset.mp ho1s) hne (by simp [stepOcc, hp1])
        have ho2_last : o2 = lastOf s2 := by
          by_contra hne
          exact chain_mem_step_ne_none (tr s2) (traceAux_ne_nil stepOcc N s2)
            (traceAux_chain stepOcc N s2) o2 (List.mem_toFinset.mp ho2s) hne (by simp [stepOcc, hp2])
        obtain ⟨z1, _, rfl⟩ := mem_image.mp hs1
        obtain ⟨z2, _, rfl⟩ := mem_image.mp hs2
        have h1i : o1.1 = i := by
          simp only [mem_insert, mem_singleton] at ho1_i
          rcases ho1_i with rfl | rfl <;> rfl
        have h2i : o2.1 = i := by
          simp only [mem_insert, mem_singleton] at ho2_i
          rcases ho2_i with rfl | rfl <;> rfl
        have hf_eq : f z1.1 = f z2.1 := by
          simp only [f, dif_pos (hI z1.2), dif_pos (hI z2.2)]
          have h1' : (lastOf (pick z1)).1 = i := ho1_last ▸ h1i
          have h2' : (lastOf (pick z2)).1 = i := ho2_last ▸ h2i
          exact h1'.trans h2'.symm
        have hz_eq : z1.1 = z2.1 := hInj z1.2 z2.2 hf_eq
        have hsub_eq : z1 = z2 := Subtype.ext hz_eq
        rw [ho1_last, ho2_last, hsub_eq]
      obtain ⟨R, hRvalid, hRlen, hedge_M, hend_M⟩ := simultaneous_edit_nocycle hP2 hndP x M hM_ne hno_two
      let occAdd := fun o : EndOcc P => ({s(x, occVertex hP2 o)} : Multiset (Sym2 V))
      let occRem := fun o : EndOcc P =>
        match predBefore x (orient P o) with | some y => ({s(x, y)} : Multiset (Sym2 V)) | none => 0
      let occLost := fun o : EndOcc P => ({occVertex hP2 o} : Multiset V)
      let occGain := fun o : EndOcc P =>
        match predBefore x (orient P o) with | some y => ({y} : Multiset V) | none => ({x} : Multiset V)
      have hstep_edge : ∀ u v, stepOcc u = some v → occRem u = occAdd v := by
        intro u v huv; dsimp only [stepOcc] at huv
        cases hpu : predBefore x (orient P u) with
        | none => rw [hpu] at huv; cases huv
        | some y =>
          rw [hpu] at huv; dsimp only at huv; split_ifs at huv with hy
          simp only [occRem, occAdd, hpu, ← Option.some.inj huv, occVertex_canonOcc]
      have hstep_end : ∀ u v, stepOcc u = some v → occGain u = occLost v := by
        intro u v huv; dsimp only [stepOcc] at huv
        cases hpu : predBefore x (orient P u) with
        | none => rw [hpu] at huv; cases huv
        | some y =>
          rw [hpu] at huv; dsimp only at huv; split_ifs at huv with hy
          simp only [occGain, occLost, hpu, ← Option.some.inj huv, occVertex_canonOcc]
      have htele_edge : ∑ o ∈ M, occAdd o + ∑ s ∈ S, occRem (lastOf s) =
          ∑ s ∈ S, ({s(x, occVertex hP2 s)} : Multiset (Sym2 V)) + ∑ o ∈ M, occRem o := by
        simp only [M, Finset.sum_biUnion hS_tr_disj, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [← list_map_sum_eq_toFinset_sum (hS_tr_nodup s hs) occAdd,
          ← list_map_sum_eq_toFinset_sum (hS_tr_nodup s hs) occRem]
        have ht := chain_telescope hstep_edge (tr s) (traceAux_ne_nil stepOcc N s) (traceAux_chain stepOcc N s)
        rw [traceAux_head] at ht; exact ht
      have htele_end : ∑ o ∈ M, occLost o + ∑ s ∈ S, occGain (lastOf s) =
          ∑ s ∈ S, ({occVertex hP2 s} : Multiset V) + ∑ o ∈ M, occGain o := by
        simp only [M, Finset.sum_biUnion hS_tr_disj, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [← list_map_sum_eq_toFinset_sum (hS_tr_nodup s hs) occLost,
          ← list_map_sum_eq_toFinset_sum (hS_tr_nodup s hs) occGain]
        have ht := chain_telescope hstep_end (tr s) (traceAux_ne_nil stepOcc N s) (traceAux_chain stepOcc N s)
        rw [traceAux_head] at ht; exact ht
      have hrem0 : ∑ s ∈ S, occRem (lastOf s) = 0 :=
        Finset.sum_eq_zero fun s hs => by
          obtain ⟨z, _, rfl⟩ := mem_image.mp hs
          dsimp only [occRem, pick]; rw [hlast_none z.1 (hI z.2)]
      have hgain_x : ∑ s ∈ S, occGain (lastOf s) = Multiset.replicate I.card x := by
        calc ∑ s ∈ S, occGain (lastOf s)
            = ∑ _s ∈ S, ({x} : Multiset V) := Finset.sum_congr rfl fun s hs => by
                obtain ⟨z, _, rfl⟩ := mem_image.mp hs
                dsimp only [occGain, pick]; rw [hlast_none z.1 (hI z.2)]
          _ = S.card • ({x} : Multiset V) := Finset.sum_const _
          _ = Multiset.replicate I.card x := by
                rw [hScard]; induction I.card with
                | zero => simp
                | succ k ih => rw [add_nsmul, one_nsmul, ih, Multiset.replicate_succ, add_comm, Multiset.singleton_add]
      have hS_edges : ∑ s ∈ S, ({s(x, occVertex hP2 s)} : Multiset (Sym2 V)) =
          I.val.map fun z => s(x, z) := by
        rw [Finset.sum_image (fun a _ b _ h => hpick_inj h)]
        have h1 : ∑ z ∈ I.attach, ({s(x, occVertex hP2 (pick z))} : Multiset (Sym2 V)) =
            ∑ z ∈ I, ({s(x, z)} : Multiset (Sym2 V)) := by
          calc ∑ z ∈ I.attach, ({s(x, occVertex hP2 (pick z))} : Multiset (Sym2 V))
              = ∑ z ∈ I.attach, ({s(x, z.1)} : Multiset (Sym2 V)) :=
                Finset.sum_congr rfl fun z _ => by rw [hpick_v z]
            _ = ∑ z ∈ I, ({s(x, z)} : Multiset (Sym2 V)) :=
                Finset.sum_attach I (fun z => ({s(x, z)} : Multiset (Sym2 V)))
        rw [h1]
        have hgen : ∀ J : Finset V, ∑ z ∈ J, ({s(x, z)} : Multiset (Sym2 V)) = J.val.map fun z => s(x, z) := fun J => by
          induction J using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.singleton_add]
        exact hgen I
      have hS_verts : ∑ s ∈ S, ({occVertex hP2 s} : Multiset V) = I.val := by
        rw [Finset.sum_image (fun a _ b _ h => hpick_inj h)]
        have h1 : ∑ z ∈ I.attach, ({occVertex hP2 (pick z)} : Multiset V) =
            ∑ z ∈ I, ({z} : Multiset V) := by
          calc ∑ z ∈ I.attach, ({occVertex hP2 (pick z)} : Multiset V)
              = ∑ z ∈ I.attach, ({z.1} : Multiset V) :=
                Finset.sum_congr rfl fun z _ => by rw [hpick_v z]
            _ = ∑ z ∈ I, ({z} : Multiset V) :=
                Finset.sum_attach I (fun z => ({z} : Multiset V))
        rw [h1]
        have hgen : ∀ J : Finset V, ∑ z ∈ J, ({z} : Multiset V) = J.val := fun J => by
          induction J using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, ih, Finset.insert_val_of_notMem ha, Multiset.singleton_add]
        exact hgen I
      have hedge_final : (↑(R.flatMap steps) : Multiset (Sym2 V)) =
          ↑(P.flatMap steps) + I.val.map fun z => s(x, z) := by
        rw [← hS_edges]
        apply add_right_cancel (b := ∑ o ∈ M, occRem o)
        calc (↑(R.flatMap steps) : Multiset (Sym2 V)) + ∑ o ∈ M, occRem o
            = ↑(P.flatMap steps) + ∑ o ∈ M, occAdd o := hedge_M
          _ = ↑(P.flatMap steps) + (∑ o ∈ M, occAdd o + ∑ s ∈ S, occRem (lastOf s)) := by rw [hrem0, add_zero]
          _ = (↑(P.flatMap steps) + ∑ s ∈ S, ({s(x, occVertex hP2 s)} : Multiset (Sym2 V))) +
                ∑ o ∈ M, occRem o := by rw [htele_edge]; ac_rfl
      have hend_final : (↑(R.flatMap pathEnds) : Multiset V) + I.val =
          ↑(P.flatMap pathEnds) + Multiset.replicate I.card x := by
        rw [← hS_verts, ← hgain_x]
        apply add_right_cancel (b := ∑ o ∈ M, occGain o)
        calc (↑(R.flatMap pathEnds) + ∑ s ∈ S, ({occVertex hP2 s} : Multiset V)) + ∑ o ∈ M, occGain o
            = ↑(R.flatMap pathEnds) + (∑ s ∈ S, ({occVertex hP2 s} : Multiset V) + ∑ o ∈ M, occGain o) := by ac_rfl
          _ = ↑(R.flatMap pathEnds) + (∑ o ∈ M, occLost o + ∑ s ∈ S, occGain (lastOf s)) := by rw [← htele_end]
          _ = (↑(R.flatMap pathEnds) + ∑ o ∈ M, occLost o) + ∑ s ∈ S, occGain (lastOf s) := by ac_rfl
          _ = (↑(P.flatMap pathEnds) + ∑ s ∈ S, occGain (lastOf s)) + ∑ o ∈ M, occGain o := by
                rw [hend_M]; ac_rfl
      have hstar_nd : (I.val.map fun z => s(x, z)).Nodup := by
        refine Multiset.Nodup.map (fun z1 z2 hEq => ?_) I.nodup
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩; exact h; exact h2.trans h1
      have hstar_disj : ∀ e ∈ I.val.map (fun z => s(x, z)), e ∉ P.flatMap steps := by
        intro e he; obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp he
        rw [hP.2.2, mem_edgeSet]; exact hfresh.2 z (hI hz)
      have hR_nd : (R.flatMap steps).Nodup := by
        apply Multiset.coe_nodup.mp
        rw [hedge_final, Multiset.nodup_add]
        exact ⟨Multiset.coe_nodup.mpr hP.2.1, hstar_nd,
          Multiset.disjoint_left.mpr fun {e} he1 he2 => hstar_disj e he2 (Multiset.mem_coe.mp he1)⟩
      have hacc : Accounts (addStar F x I) (R.flatMap steps) := by
        refine ⟨hR_nd, fun e => ?_⟩
        have hmem := iff_of_eq (congrArg (e ∈ ·) hedge_final)
        rw [← Multiset.mem_coe, hmem, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_map, hP.2.2]
        rcases sym2_exists_eq e with ⟨u, v, rfl⟩
        simp only [mem_edgeSet, addStar, addEdges, Finset.mem_val]
        constructor
        · rintro (hF | ⟨z, hz, hEq⟩)
          · exact Or.inl hF
          · have hxz : x ≠ z := fun h => hfresh.1 (h ▸ hI hz)
            have huv : u ≠ v := by
              rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxz; exact hxz.symm
            exact Or.inr ⟨huv, z, hz, hEq.symm⟩
        · rintro (hF | ⟨_, z, hz, hEq⟩); exact Or.inl hF; exact Or.inr ⟨z, hz, hEq.symm⟩
      refine ⟨R, ⟨fun q hq => ⟨(hRvalid q hq).1, (hRvalid q hq).2, fun e he =>
          (hacc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩, hacc⟩, hRlen, fun v => ?_⟩
      have hc := congrArg (Multiset.count v) hend_final
      have hI_cnt : Multiset.count v I.val = if v ∈ I then 1 else 0 := by
        by_cases hv : v ∈ I
        · rw [if_pos hv]; exact Multiset.count_eq_one_of_mem I.nodup hv
        · rw [if_neg hv]; exact Multiset.count_eq_zero_of_notMem hv
      simp only [Multiset.count_add, Multiset.coe_count, Multiset.count_replicate, hI_cnt] at hc
      change ends R v + (if v ∈ I then 1 else 0) + (if v = x then 2 * 0 else 0) =
        ends P v + (if v = x then I.card else 0)
      simp only [mul_zero, ite_self, add_zero, ends, eq_comm (a := x) (b := v)] at hc ⊢
      exact hc)

omit [Fintype V] in
/-- Pure combinatorial partition of a 5-element set under a map with fibers of size at most 2. -/
private lemma five_partition_classes {α : Type*} {Z : Finset V} (hZ5 : Z.card = 5)
    (f : V → α) (hf2 : ∀ y : α, (Z.filter fun z => f z = y).card ≤ 2) :
    Set.InjOn f (Z : Set V) ∨
    (∃ u1 u2, u1 ∈ Z ∧ u2 ∈ Z ∧ u1 ≠ u2 ∧
      Set.InjOn f ((Z.erase u1 : Finset V) : Set V) ∧
      Set.InjOn f ((Z.erase u2 : Finset V) : Set V)) ∨
    (∃ u1 u2 v1 v2, u1 ∈ Z ∧ u2 ∈ Z ∧ v1 ∈ Z ∧ v2 ∈ Z ∧
      u1 ≠ u2 ∧ u1 ≠ v1 ∧ u1 ≠ v2 ∧ u2 ≠ v1 ∧ u2 ≠ v2 ∧ v1 ≠ v2 ∧
      ∀ a ∈ ({u1, u2} : Finset V), ∀ b ∈ ({v1, v2} : Finset V),
        Set.InjOn f (((Z.erase a).erase b : Finset V) : Set V)) := by
  by_cases hInj : Set.InjOn f (Z : Set V)
  · exact Or.inl hInj
  · right
    simp only [Set.InjOn, Finset.mem_coe, not_forall] at hInj
    obtain ⟨u1, hu1, u2, hu2, hfu12, hu12⟩ := hInj
    have hno_third_u : ∀ w ∈ Z, f w = f u1 → w = u1 ∨ w = u2 := by
      intro w hw hfw
      by_contra hnot
      push Not at hnot
      have hsub : ({u1, u2, w} : Finset V) ⊆ Z.filter fun z => f z = f u1 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hu1, rfl⟩
        · exact mem_filter.mpr ⟨hu2, hfu12.symm⟩
        · exact mem_filter.mpr ⟨hw, hfw⟩
      have hcard3 : ({u1, u2, w} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hu12, hnot.1.symm]), card_pair hnot.2.symm]
      have := (card_le_card hsub).trans (hf2 (f u1)); omega
    by_cases hInj1 : Set.InjOn f ((Z.erase u1 : Finset V) : Set V)
    · left
      refine ⟨u1, u2, hu1, hu2, hu12, hInj1, ?_⟩
      intro x hx y hy hxy
      obtain ⟨hxu2, hxZ⟩ := mem_erase.mp hx
      obtain ⟨hyu2, hyZ⟩ := mem_erase.mp hy
      by_cases hxu1 : x = u1
      · subst hxu1
        rcases hno_third_u y hyZ hxy.symm with rfl | rfl; rfl; exact (hyu2 rfl).elim
      · by_cases hyu1 : y = u1
        · subst hyu1
          rcases hno_third_u x hxZ hxy with rfl | rfl; exact (hxu1 rfl).elim; exact (hxu2 rfl).elim
        · exact hInj1 (mem_erase.mpr ⟨hxu1, hxZ⟩) (mem_erase.mpr ⟨hyu1, hyZ⟩) hxy
    · right
      simp only [Set.InjOn, Finset.mem_coe, not_forall] at hInj1
      obtain ⟨v1, hv1_er, v2, hv2_er, hfv12, hv12⟩ := hInj1
      obtain ⟨hv1u1, hv1Z⟩ := mem_erase.mp hv1_er
      obtain ⟨hv2u1, hv2Z⟩ := mem_erase.mp hv2_er
      have hv1u2 : v1 ≠ u2 := fun h => by
        subst h
        rcases hno_third_u v2 hv2Z (hfv12.symm.trans hfu12.symm) with rfl | rfl
        · exact hv2u1 rfl
        · exact hv12 rfl
      have hv2u2 : v2 ≠ u2 := fun h => by
        subst h
        rcases hno_third_u v1 hv1Z (hfv12.trans hfu12.symm) with rfl | rfl
        · exact hv1u1 rfl
        · exact hv12 rfl
      have hfu_ne_fv : f u1 ≠ f v1 := fun h => by
        rcases hno_third_u v1 hv1Z h.symm with rfl | rfl; exact hv1u1 rfl; exact hv1u2 rfl
      have hno_third_v : ∀ w ∈ Z, f w = f v1 → w = v1 ∨ w = v2 := by
        intro w hw hfw
        by_contra hnot; push Not at hnot
        have hsub : ({v1, v2, w} : Finset V) ⊆ Z.filter fun z => f z = f v1 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hv1Z, rfl⟩
          · exact mem_filter.mpr ⟨hv2Z, hfv12.symm⟩
          · exact mem_filter.mpr ⟨hw, hfw⟩
        have hcard3 : ({v1, v2, w} : Finset V).card = 3 := by
          rw [card_insert_of_notMem (by simp [hv12, hnot.1.symm]), card_pair hnot.2.symm]
        have := (card_le_card hsub).trans (hf2 (f v1)); omega
      refine ⟨u1, u2, v1, v2, hu1, hu2, hv1Z, hv2Z, hu12, hv1u1.symm, hv2u1.symm,
        hv1u2.symm, hv2u2.symm, hv12, fun a ha b hb => ?_⟩
      intro x hx y hy hxy
      obtain ⟨hxb, hx_er⟩ := mem_erase.mp hx
      obtain ⟨hxa, hxZ⟩ := mem_erase.mp hx_er
      obtain ⟨hyb, hy_er⟩ := mem_erase.mp hy
      obtain ⟨hya, hyZ⟩ := mem_erase.mp hy_er
      by_contra hne
      have hnot_u : f x ≠ f u1 := fun h => by
        have hx_pair := hno_third_u x hxZ h
        have hy_pair := hno_third_u y hyZ (hxy.symm.trans h)
        rcases mem_insert.mp ha with rfl | ha'
        · rcases hx_pair with rfl | rfl
          · exact hxa rfl
          · rcases hy_pair with rfl | rfl; exact hya rfl; exact hne rfl
        · rw [mem_singleton.mp ha'] at hxa hya
          rcases hx_pair with rfl | rfl
          · rcases hy_pair with rfl | rfl; exact hne rfl; exact hya rfl
          · exact hxa rfl
      have hnot_v : f x ≠ f v1 := fun h => by
        have hx_pair := hno_third_v x hxZ h
        have hy_pair := hno_third_v y hyZ (hxy.symm.trans h)
        rcases mem_insert.mp hb with rfl | hb'
        · rcases hx_pair with rfl | rfl
          · exact hxb rfl
          · rcases hy_pair with rfl | rfl; exact hyb rfl; exact hne rfl
        · rw [mem_singleton.mp hb'] at hxb hyb
          rcases hx_pair with rfl | rfl
          · rcases hy_pair with rfl | rfl; exact hne rfl; exact hyb rfl
          · exact hxb rfl
      have h4_sub : ({u1, u2, v1, v2} : Finset V) ⊆ Z := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have h4_card : ({u1, u2, v1, v2} : Finset V).card = 4 := by
        rw [card_insert_of_notMem (by simp [hu12, hv1u1.symm, hv2u1.symm]),
          card_insert_of_notMem (by simp [hv1u2.symm, hv2u2.symm]), card_pair hv12]
      have hx_not4 : x ∉ ({u1, u2, v1, v2} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hnot_u (h ▸ rfl), fun h => hnot_u (h ▸ hfu12.symm),
          fun h => hnot_v (h ▸ rfl), fun h => hnot_v (h ▸ hfv12.symm)⟩
      have hy_not4 : y ∉ ({u1, u2, v1, v2} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hnot_u (hxy.trans (h ▸ rfl)), fun h => hnot_u (hxy.trans (h ▸ hfu12.symm)),
          fun h => hnot_v (hxy.trans (h ▸ rfl)), fun h => hnot_v (hxy.trans (h ▸ hfv12.symm))⟩
      have hsub6 : insert x (insert y ({u1, u2, v1, v2} : Finset V)) ⊆ Z := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz1
        · exact hxZ
        · rcases mem_insert.mp hz1 with rfl | h4; exact hyZ; exact h4_sub h4
      have hcard6 : (insert x (insert y ({u1, u2, v1, v2} : Finset V))).card = 6 := by
        rw [card_insert_of_notMem (by simp [hne, hx_not4]), card_insert_of_notMem hy_not4, h4_card]
      have := card_le_card hsub6; omega

/-- **Stronger Five-Spoke Rule `(F)` (`BOUND_9_14_PARTIAL.md` §"A stronger five-spoke rule"):**
    Restores a 5-spoke fresh star `xZ` at ZERO path cost whenever at most one leaf has
    `(B v).card > 4` and every pair of disjoint pairs in `Z` admits a crossing pair `(a, b)`
    satisfying `(B a).card ≤ 3 + 1_{F.Adj a b}` and `(B b).card ≤ 2 + 1_{F.Adj a b}`. -/
theorem restore_five_crossing {F : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition F P) {x : V} {Z : Finset V}
    (hfresh : FreshStar F x Z) (hZ5 : Z.card = 5)
    (hx_pos : 0 < ends P x) (hends : ∀ v ∈ nbr F x ∪ Z, 0 < ends P v)
    {B : V → Finset V}
    (hB_cover : ∀ v ∈ Z, ∀ w : V, F.Adj v w → (ends P w = 0 ∨ w ∈ Z) → w ∈ B v)
    (hcross : ∀ u1 u2 v1 v2 : V,
      u1 ∈ Z → u2 ∈ Z → v1 ∈ Z → v2 ∈ Z →
      u1 ≠ u2 → u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 → v1 ≠ v2 →
      ∃ a b : V,
        ((a ∈ ({u1, u2} : Finset V) ∧ b ∈ ({v1, v2} : Finset V)) ∨
         (a ∈ ({v1, v2} : Finset V) ∧ b ∈ ({u1, u2} : Finset V))) ∧
        (B a).card ≤ 3 + (if F.Adj a b then 1 else 0) ∧
        (B b).card ≤ 2 + (if F.Adj a b then 1 else 0)) :
    ∃ R : List (List V), PathDecomposition (addStar F x Z) R ∧ R.length = P.length := by
  obtain ⟨f, hf2, hrun⟩ := traced_simultaneous_nocycle hP (Finset.card_pos.mp (by omega)) hfresh hends
  have hadd_ins : ∀ (I : Finset V) (a : V), a ≠ x →
      addEdges (addStar F x I) {s(a, x)} = addStar F x (insert a I) := by
    intro I a hax
    ext u v; simp only [addEdges, addStar, Set.mem_singleton_iff, mem_insert, Sym2.eq_swap (a := a) (b := x)]
    constructor
    · rintro ((hF | ⟨hne, z, hzI, hEq⟩) | ⟨hne, hEq⟩)
      · exact Or.inl hF
      · exact Or.inr ⟨hne, z, Or.inr hzI, hEq⟩
      · exact Or.inr ⟨hne, a, Or.inl rfl, hEq⟩
    · rintro (hF | ⟨hne, z, rfl | hzI, hEq⟩)
      · exact Or.inl (Or.inl hF)
      · exact Or.inr ⟨hne, hEq⟩
      · exact Or.inl (Or.inr ⟨hne, z, hzI, hEq⟩)
  rcases five_partition_classes hZ5 f (fun i => by convert hf2 i) with hAll | ⟨u1, u2, hu1, hu2, hu12, hInj1, hInj2⟩ |
      ⟨u1, u2, v1, v2, hu1, hu2, hv1, hv2, hu12, huv11, huv12, huv21, huv22, hv12, hInjPair⟩
  · -- Case 0: all 5 starts land on distinct paths!
    obtain ⟨R, hR, hRlen, _⟩ := hrun Z Subset.rfl hAll
    exact ⟨R, hR, hRlen⟩
  · -- Case 1: 1 pair `{u1, u2}`, choose `a ∈ {u1, u2}` with `(B a).card ≤ 4` (forced by `hcross`)!
    have hex_a : ∃ a ∈ ({u1, u2} : Finset V), (B a).card ≤ 4 ∧
        Set.InjOn f ((Z.erase a : Finset V) : Set V) := by
      by_cases h1 : (B u1).card ≤ 4
      · exact ⟨u1, mem_insert_self u1 {u2}, h1, hInj1⟩
      · have h2 : (B u2).card ≤ 4 := by
          by_contra h2'
          have hrem3 : ((Z.erase u1).erase u2).card = 3 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2⟩), card_erase_of_mem hu1, hZ5]
          obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((Z.erase u1).erase u2).card)
          have hv1u2 : v1 ≠ u2 := (mem_erase.mp hv1).1
          have hv1u1 : v1 ≠ u1 := (mem_erase.mp (mem_of_mem_erase hv1)).1
          have hv1Z : v1 ∈ Z := mem_of_mem_erase (mem_of_mem_erase hv1)
          have hv2u2 : v2 ≠ u2 := (mem_erase.mp hv2).1
          have hv2u1 : v2 ≠ u1 := (mem_erase.mp (mem_of_mem_erase hv2)).1
          have hv2Z : v2 ∈ Z := mem_of_mem_erase (mem_of_mem_erase hv2)
          obtain ⟨a, b, hside, hBa, hBb⟩ := hcross u1 u2 v1 v2 hu1 hu2 hv1Z hv2Z
            hu12 hv1u1.symm hv2u1.symm hv1u2.symm hv2u2.symm hv12
          rcases hside with ⟨ha, _⟩ | ⟨_, hb⟩
          · rcases mem_insert.mp ha with rfl | ha'; split_ifs at hBa <;> omega
            rw [mem_singleton.mp ha'] at hBa; split_ifs at hBa <;> omega
          · rcases mem_insert.mp hb with rfl | hb'; split_ifs at hBb <;> omega
            rw [mem_singleton.mp hb'] at hBb; split_ifs at hBb <;> omega
        exact ⟨u2, mem_insert_of_mem (mem_singleton_self u2), h2, hInj2⟩
    obtain ⟨a, ha_pair, hBa, hInjA⟩ := hex_a
    have haZ : a ∈ Z := by
      rcases mem_insert.mp ha_pair with rfl | h; exact hu1; rw [mem_singleton.mp h]; exact hu2
    have hax : a ≠ x := fun h => hfresh.1 (h ▸ haZ)
    let I := Z.erase a
    obtain ⟨R1, hR1, hR1len, hse1⟩ := hrun I (erase_subset a Z) hInjA
    have hIcard : I.card = 4 := by rw [card_erase_of_mem haZ, hZ5]
    have hR1x : 5 ≤ ends R1 x := by
      have h1 := hse1 x
      have hxI : x ∉ I := fun h => hfresh.1 (erase_subset a Z h)
      simp only [hxI, ite_false, add_zero, ite_true, mul_zero] at h1; omega
    have hmiss_sub : Miss (addStar F x I) R1 a ⊆ B a := by
      intro w hw
      obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
      have haw : (addStar F x I).Adj a w := (mem_nbr _).mp hnbr
      have hawF : F.Adj a w := by
        rcases haw with hF | ⟨_, z, hzI, hEq⟩; exact hF
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩
        · exact (hax h1).elim
        · exact ((mem_erase.mp hzI).1 rfl).elim
      by_cases hwI : w ∈ I
      · exact hB_cover a haZ w hawF (Or.inr (erase_subset a Z hwI))
      · have hwx : w ≠ x := fun h => hfresh.2 a haZ (h ▸ hawF.symm)
        have h1 := hse1 w; simp only [hwI, hwx, ite_false, add_zero, mul_zero] at h1
        exact hB_cover a haZ w hawF (Or.inl (by omega))
    have hmiss_le : (Miss (addStar F x I) R1 a).card ≤ 4 := (card_le_card hmiss_sub).trans hBa
    have hnadj_ax : ¬ (addStar F x I).Adj a x := by
      rintro (hF | ⟨_, z, hzI, hEq⟩)
      · exact hfresh.2 a haZ hF.symm
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hax h1; exact (mem_erase.mp hzI).1 rfl
    obtain ⟨R2, hR2, hR2len, _⟩ := add_edge_towards hR1 hax hnadj_ax (by omega)
    rw [hadd_ins I a hax, Finset.insert_erase haZ] at hR2
    exact ⟨R2, hR2, by omega⟩
  · -- Case 2: 2 pairs `{u1, u2}` and `{v1, v2}`, apply crossing hypothesis `(F)`!
    obtain ⟨a, b, hab_side, hBa, hBb⟩ :=
      hcross u1 u2 v1 v2 hu1 hu2 hv1 hv2 hu12 huv11 huv12 huv21 huv22 hv12
    have haZ : a ∈ Z := by
      rcases hab_side with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        (rcases mem_insert.mp ha with rfl | h; assumption; rw [mem_singleton.mp h]; assumption)
    have hbZ : b ∈ Z := by
      rcases hab_side with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
        (rcases mem_insert.mp hb with rfl | h; assumption; rw [mem_singleton.mp h]; assumption)
    have hab : a ≠ b := by
      rcases hab_side with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (simp only [mem_insert, mem_singleton] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact huv11 | exact huv12 | exact huv21 | exact huv22 | exact huv11.symm | exact huv12.symm | exact huv21.symm | exact huv22.symm)
    have hax : a ≠ x := fun h => hfresh.1 (h ▸ haZ)
    have hbx : b ≠ x := fun h => hfresh.1 (h ▸ hbZ)
    let I := (Z.erase a).erase b
    have hIsub : I ⊆ Z := (erase_subset b _).trans (erase_subset a Z)
    have hInjI : Set.InjOn f (I : Set V) := by
      rcases hab_side with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hInjPair a ha b hb
      · have hcomm : I = (Z.erase b).erase a := Finset.erase_right_comm
        rw [hcomm]; exact hInjPair b hb a ha
    obtain ⟨R1, hR1, hR1len, hse1⟩ := hrun I hIsub hInjI
    have hb_er_a : b ∈ Z.erase a := mem_erase.mpr ⟨hab.symm, hbZ⟩
    have hIcard : I.card = 3 := by rw [card_erase_of_mem hb_er_a, card_erase_of_mem haZ, hZ5]
    have haI : a ∉ I := fun h => (mem_erase.mp (erase_subset b _ h)).1 rfl
    have hbI : b ∉ I := notMem_erase b _
    have hxI : x ∉ I := fun h => hfresh.1 (hIsub h)
    have hR1x : 4 ≤ ends R1 x := by
      have h1 := hse1 x; simp only [hxI, ite_false, add_zero, ite_true, mul_zero] at h1; omega
    have hR1b : 0 < ends R1 b := by
      have h1 := hse1 b; simp only [hbI, hbx, ite_false, add_zero, mul_zero] at h1
      have := hends b (mem_union_right _ hbZ); omega
    have hmiss_a_sub : Miss (addStar F x I) R1 a ⊆ (B a).erase b := by
      intro w hw
      obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
      have hwb : w ≠ b := fun h => by subst h; omega
      have haw : (addStar F x I).Adj a w := (mem_nbr _).mp hnbr
      have hawF : F.Adj a w := by
        rcases haw with hF | ⟨_, z, hzI, hEq⟩; exact hF
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact (hax h1).elim; exact (haI hzI).elim
      refine mem_erase.mpr ⟨hwb, ?_⟩
      by_cases hwI : w ∈ I
      · exact hB_cover a haZ w hawF (Or.inr (hIsub hwI))
      · have hwx : w ≠ x := fun h => hfresh.2 a haZ (h ▸ hawF.symm)
        have h1 := hse1 w; simp only [hwI, hwx, ite_false, add_zero, mul_zero] at h1
        exact hB_cover a haZ w hawF (Or.inl (by omega))
    have hmiss_a_le : (Miss (addStar F x I) R1 a).card ≤ 3 := by
      have hle := card_le_card hmiss_a_sub
      by_cases hadj : F.Adj a b
      · have hbB : b ∈ B a := hB_cover a haZ b hadj (Or.inr hbZ)
        rw [card_erase_of_mem hbB] at hle; rw [if_pos hadj] at hBa; omega
      · rw [if_neg hadj] at hBa
        have := hle.trans (card_erase_le); omega
    have hnadj_ax : ¬ (addStar F x I).Adj a x := by
      rintro (hF | ⟨_, z, hzI, hEq⟩); exact hfresh.2 a haZ hF.symm
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hax h1; exact haI hzI
    obtain ⟨R2, hR2, hR2len, htr2⟩ := add_edge_towards hR1 hax hnadj_ax (by omega)
    rw [hadd_ins I a hax] at hR2
    let I2 := insert a I
    have hR2x : 3 ≤ ends R2 x := by have := htr2 x; simp [hax.symm] at this; omega
    have hR2a : 1 ≤ ends R2 a := by have := htr2 a; simp [hax] at this; omega
    have hmiss_b_sub : Miss (addStar F x I2) R2 b ⊆ (B b).erase a := by
      intro w hw
      obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
      have hwa : w ≠ a := fun h => by subst h; omega
      have hbw : (addStar F x I2).Adj b w := (mem_nbr _).mp hnbr
      have hbwF : F.Adj b w := by
        rcases hbw with hF | ⟨_, z, hzI2, hEq⟩; exact hF
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩
        · exact (hbx h1).elim
        · rcases mem_insert.mp hzI2 with rfl | hzI; exact (hab rfl).elim; exact (hbI hzI).elim
      refine mem_erase.mpr ⟨hwa, ?_⟩
      by_cases hwI : w ∈ I
      · exact hB_cover b hbZ w hbwF (Or.inr (hIsub hwI))
      · have hwx : w ≠ x := fun h => hfresh.2 b hbZ (h ▸ hbwF.symm)
        have h1 := htr2 w; simp only [hwx, hwa, ite_false, add_zero] at h1
        have h2 := hse1 w; simp only [hwI, hwx, ite_false, add_zero, mul_zero] at h2
        exact hB_cover b hbZ w hbwF (Or.inl (by omega))
    have hmiss_b_le : (Miss (addStar F x I2) R2 b).card ≤ 2 := by
      have hle := card_le_card hmiss_b_sub
      by_cases hadj : F.Adj a b
      · have haB : a ∈ B b := hB_cover b hbZ a hadj.symm (Or.inr haZ)
        rw [card_erase_of_mem haB] at hle; rw [if_pos hadj] at hBb; omega
      · rw [if_neg hadj] at hBb
        have := hle.trans (card_erase_le); omega
    have hnadj_bx : ¬ (addStar F x I2).Adj b x := by
      rintro (hF | ⟨_, z, hzI2, hEq⟩); exact hfresh.2 b hbZ hF.symm
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hbx h1
      rcases mem_insert.mp hzI2 with rfl | hzI; exact hab rfl; exact hbI hzI
    obtain ⟨R3, hR3, hR3len, _⟩ := add_edge_towards hR2 hbx hnadj_bx (by change (Miss (addStar F x I2) R2 b).card < ends R2 x; omega)
    rw [hadd_ins I2 b hbx] at hR3
    have hZ_eq : insert b I2 = Z := by
      dsimp only [I2, I]
      rw [Finset.insert_comm, Finset.insert_erase hb_er_a, Finset.insert_erase haZ]
    rw [hZ_eq] at hR3
    exact ⟨R3, hR3, by omega⟩

/-! ### Pure Combinatorial Criteria for Crossing Test `(F)` -/

omit [Fintype V] in
/-- Quintuple (`R3`) criterion: if `Z.card = 5`, at least 3 leaves in `Z` have `B.card ≤ 2`
    and at most 1 has `B.card ≥ 4`, the crossing condition `(F)` holds unconditionally. -/
lemma crossing_of_quintuple {F : SimpleGraph V} {Z : Finset V} {B : V → Finset V}
    (hZ5 : Z.card = 5)
    (hle2 : 3 ≤ (Z.filter fun v => (B v).card ≤ 2).card)
    (hge4 : (Z.filter fun v => 4 ≤ (B v).card).card ≤ 1) :
    ∀ u1 u2 v1 v2 : V,
      u1 ∈ Z → u2 ∈ Z → v1 ∈ Z → v2 ∈ Z →
      u1 ≠ u2 → u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 → v1 ≠ v2 →
      ∃ a b : V,
        ((a ∈ ({u1, u2} : Finset V) ∧ b ∈ ({v1, v2} : Finset V)) ∨
         (a ∈ ({v1, v2} : Finset V) ∧ b ∈ ({u1, u2} : Finset V))) ∧
        (B a).card ≤ 3 + (if F.Adj a b then 1 else 0) ∧
        (B b).card ≤ 2 + (if F.Adj a b then 1 else 0) := by
  intro u1 u2 v1 v2 hu1 hu2 hv1 hv2 hu12 huv11 huv12 huv21 huv22 hv12
  by_cases h1 : (B u1).card ≤ 2 ∨ (B u2).card ≤ 2
  · have hok_v : (B v1).card ≤ 3 ∨ (B v2).card ≤ 3 := by
      by_contra hnot; push Not at hnot
      have hsub : ({v1, v2} : Finset V) ⊆ Z.filter fun v => 4 ≤ (B v).card := by
        intro z hz; rcases mem_insert.mp hz with rfl | h
        · exact mem_filter.mpr ⟨hv1, by omega⟩
        · rw [mem_singleton.mp h]; exact mem_filter.mpr ⟨hv2, by omega⟩
      have := (card_le_card hsub).trans hge4; rw [card_pair hv12] at this; omega
    rcases h1 with hb | hb <;> rcases hok_v with ha | ha
    · exact ⟨v1, u1, Or.inr ⟨by simp, by simp⟩, by omega, by omega⟩
    · exact ⟨v2, u1, Or.inr ⟨by simp, by simp⟩, by omega, by omega⟩
    · exact ⟨v1, u2, Or.inr ⟨by simp, by simp⟩, by omega, by omega⟩
    · exact ⟨v2, u2, Or.inr ⟨by simp, by simp⟩, by omega, by omega⟩
  · by_cases h2 : (B v1).card ≤ 2 ∨ (B v2).card ≤ 2
    · have hok_u : (B u1).card ≤ 3 ∨ (B u2).card ≤ 3 := by
        by_contra hnot; push Not at hnot
        have hsub : ({u1, u2} : Finset V) ⊆ Z.filter fun v => 4 ≤ (B v).card := by
          intro z hz; rcases mem_insert.mp hz with rfl | h
          · exact mem_filter.mpr ⟨hu1, by omega⟩
          · rw [mem_singleton.mp h]; exact mem_filter.mpr ⟨hu2, by omega⟩
        have := (card_le_card hsub).trans hge4; rw [card_pair hu12] at this; omega
      rcases h2 with hb | hb <;> rcases hok_u with ha | ha
      · exact ⟨u1, v1, Or.inl ⟨by simp, by simp⟩, by omega, by omega⟩
      · exact ⟨u2, v1, Or.inl ⟨by simp, by simp⟩, by omega, by omega⟩
      · exact ⟨u1, v2, Or.inl ⟨by simp, by simp⟩, by omega, by omega⟩
      · exact ⟨u2, v2, Or.inl ⟨by simp, by simp⟩, by omega, by omega⟩
    · exfalso
      push Not at h1 h2
      have hdisj : Disjoint ({u1, u2, v1, v2} : Finset V) (Z.filter fun v => (B v).card ≤ 2) := by
        rw [Finset.disjoint_left]; intro z hz4 hzF
        have hle := (mem_filter.mp hzF).2
        simp only [mem_insert, mem_singleton] at hz4
        rcases hz4 with rfl | rfl | rfl | rfl <;> omega
      have hsub : ({u1, u2, v1, v2} : Finset V) ∪ (Z.filter fun v => (B v).card ≤ 2) ⊆ Z :=
        Finset.union_subset (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
          (filter_subset _ _)
      have hcard4 : ({u1, u2, v1, v2} : Finset V).card = 4 := by
        rw [card_insert_of_notMem (by simp [hu12, huv11, huv12]),
          card_insert_of_notMem (by simp [huv21, huv22]), card_pair hv12]
      have hle := card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hcard4, hZ5] at hle; omega

omit [Fintype V] in
/-- Two-reduced-leaves criterion: if all leaves in `Z` have `B.card ≤ 4` and two distinct leaves
    `z1, z2 ∈ Z` have `B.card ≤ 3` and each sees at least 3 other vertices of `Z` in `F`,
    then the crossing condition `(F)` holds! -/
lemma crossing_of_two_fours_deg3 {F : SimpleGraph V} {Z : Finset V} {B : V → Finset V}
    (hZ5 : Z.card = 5)
    (hall4 : ∀ v ∈ Z, (B v).card ≤ 4)
    {z1 z2 : V} (hz1 : z1 ∈ Z) (hz2 : z2 ∈ Z) (hz12 : z1 ≠ z2)
    (hB1 : (B z1).card ≤ 3) (hB2 : (B z2).card ≤ 3)
    (hd1 : 3 ≤ (Z.filter fun w => F.Adj z1 w).card)
    (hd2 : 3 ≤ (Z.filter fun w => F.Adj z2 w).card) :
    ∀ u1 u2 v1 v2 : V,
      u1 ∈ Z → u2 ∈ Z → v1 ∈ Z → v2 ∈ Z →
      u1 ≠ u2 → u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 → v1 ≠ v2 →
      ∃ a b : V,
        ((a ∈ ({u1, u2} : Finset V) ∧ b ∈ ({v1, v2} : Finset V)) ∨
         (a ∈ ({v1, v2} : Finset V) ∧ b ∈ ({u1, u2} : Finset V))) ∧
        (B a).card ≤ 3 + (if F.Adj a b then 1 else 0) ∧
        (B b).card ≤ 2 + (if F.Adj a b then 1 else 0) := by
  intro u1 u2 v1 v2 hu1 hu2 hv1 hv2 hu12 huv11 huv12 huv21 huv22 hv12
  have hcard4 : ({u1, u2, v1, v2} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [hu12, huv11, huv12]),
      card_insert_of_notMem (by simp [huv21, huv22]), card_pair hv12]
  have hsub4 : ({u1, u2, v1, v2} : Finset V) ⊆ Z := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hwin_of_mem : ∀ z ∈ Z, (B z).card ≤ 3 → 3 ≤ (Z.filter fun w => F.Adj z w).card →
      ∀ (P1 P2 : Finset V), P1 ⊆ Z → P2 ⊆ Z → P1.card = 2 → P2.card = 2 →
      Disjoint P1 P2 → z ∈ P1 →
      ∃ a b : V, a ∈ P2 ∧ b ∈ P1 ∧
        (B a).card ≤ 3 + (if F.Adj a b then 1 else 0) ∧
        (B b).card ≤ 2 + (if F.Adj a b then 1 else 0) := by
    intro z hz hBz hdz P1 P2 hP1Z hP2Z hP1c hP2c hdisj hzP1
    have hex_adj : ∃ a ∈ P2, F.Adj z a := by
      by_contra hno; push Not at hno
      have hdisj2 : Disjoint P2 (Z.filter fun w => F.Adj z w) := by
        rw [Finset.disjoint_left]; intro w hwP hwF; exact hno w hwP (mem_filter.mp hwF).2
      have hsub : insert z (P2 ∪ (Z.filter fun w => F.Adj z w)) ⊆ Z := by
        intro w hw; rcases mem_insert.mp hw with rfl | hwU
        · exact hz
        · rcases mem_union.mp hwU with h1 | h2; exact hP2Z h1; exact (mem_filter.mp h2).1
      have hz_notU : z ∉ P2 ∪ (Z.filter fun w => F.Adj z w) := by
        simp only [mem_union, mem_filter, not_or]
        exact ⟨fun h => Finset.disjoint_left.mp hdisj hzP1 h, fun h => h.2.ne rfl⟩
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hz_notU, Finset.card_union_of_disjoint hdisj2, hP2c, hZ5] at hle
      omega
    obtain ⟨a, haP2, hza⟩ := hex_adj
    refine ⟨a, z, haP2, hzP1, ?_, ?_⟩
    · rw [if_pos hza.symm]; have := hall4 a (hP2Z haP2); omega
    · rw [if_pos hza.symm]; omega
  have hone_in : z1 ∈ ({u1, u2, v1, v2} : Finset V) ∨ z2 ∈ ({u1, u2, v1, v2} : Finset V) := by
    by_contra hnot; push Not at hnot
    have hsub6 : insert z1 (insert z2 ({u1, u2, v1, v2} : Finset V)) ⊆ Z := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw1
      · exact hz1
      · rcases mem_insert.mp hw1 with rfl | h; exact hz2; exact hsub4 h
    have hle := card_le_card hsub6
    rw [card_insert_of_notMem (by simp [hz12, hnot.1]), card_insert_of_notMem hnot.2, hcard4, hZ5] at hle
    omega
  have hP12_disj : Disjoint ({u1, u2} : Finset V) ({v1, v2} : Finset V) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact huv11 h
    · exact huv12 h
    · exact huv21 h
    · exact huv22 h
  have hP1Z : ({u1, u2} : Finset V) ⊆ Z := fun w hw => by rcases mem_insert.mp hw with rfl | h; exact hu1; rw [mem_singleton.mp h]; exact hu2
  have hP2Z : ({v1, v2} : Finset V) ⊆ Z := fun w hw => by rcases mem_insert.mp hw with rfl | h; exact hv1; rw [mem_singleton.mp h]; exact hv2
  rcases hone_in with h1 | h2
  · simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl | rfl
    · obtain ⟨a, b, ha, hb, h1, h2⟩ := hwin_of_mem z1 hz1 hB1 hd1 {z1, u2} {v1, v2} hP1Z hP2Z (card_pair hu12) (card_pair hv12) hP12_disj (by simp)
      exact ⟨a, b, Or.inr ⟨ha, hb⟩, h1, h2⟩
    · obtain ⟨a, b, ha, hb, h1, h2⟩ := hwin_of_mem z1 hz1 hB1 hd1 {u1, z1} {v1, v2} hP1Z hP2Z (card_pair hu12) (card_pair hv12) hP12_disj (by simp)
      exact ⟨a, b, Or.inr ⟨ha, hb⟩, h1, h2⟩
    · obtain ⟨a, b, ha, hb, h1, h2⟩ := hwin_of_mem z1 hz1 hB1 hd1 {z1, v2} {u1, u2} hP2Z hP1Z (card_pair hv12) (card_pair hu12) hP12_disj.symm (by simp)
      exact ⟨a, b, Or.inl ⟨ha, hb⟩, h1, h2⟩
    · obtain ⟨a, b, ha, hb, h1, h2⟩ := hwin_of_mem z1 hz1 hB1 hd1 {v1, z1} {u1, u2} hP2Z hP1Z (card_pair hv12) (card_pair hu12) hP12_disj.symm (by simp)
      exact ⟨a, b, Or.inl ⟨ha, hb⟩, h1, h2⟩
  · simp only [mem_insert, mem_singleton] at h2
    rcases h2 with rfl | rfl | rfl | rfl
    · obtain ⟨a, b, ha, hb, h1, h2⟩ := hwin_of_mem z2 hz2 hB2 hd2 {z2, u2} {v1, v2} hP1Z hP2Z (card_pair hu12) (card_pair hv12) hP12_disj (by simp)
      exact ⟨a, b, Or.inr ⟨ha, hb⟩, h1, h2⟩
    · obtain ⟨a, b, ha, hb, h1, h2⟩ := hwin_of_mem z2 hz2 hB2 hd2 {u1, z2} {v1, v2} hP1Z hP2Z (card_pair hu12) (card_pair hv12) hP12_disj (by simp)
      exact ⟨a, b, Or.inr ⟨ha, hb⟩, h1, h2⟩
    · obtain ⟨a, b, ha, hb, h1, h2⟩ := hwin_of_mem z2 hz2 hB2 hd2 {z2, v2} {u1, u2} hP2Z hP1Z (card_pair hv12) (card_pair hu12) hP12_disj.symm (by simp)
      exact ⟨a, b, Or.inl ⟨ha, hb⟩, h1, h2⟩
    · obtain ⟨a, b, ha, hb, h1, h2⟩ := hwin_of_mem z2 hz2 hB2 hd2 {v1, z2} {u1, u2} hP2Z hP1Z (card_pair hv12) (card_pair hu12) hP12_disj.symm (by simp)
      exact ⟨a, b, Or.inl ⟨ha, hb⟩, h1, h2⟩

omit [Fintype V] in
/-- Failure characterization of `(F)` (`BOUND_9_14_PARTIAL.md` §"A stronger five-spoke rule"):
    If `Z.card = 5`, every `v ∈ Z` has `(B v).card ≤ 4`, every vertex with `(B v).card = 4`
    sees at least 3 other vertices of `Z` in `F`, AND there exist 4 distinct vertices
    `u1, u2, v1, v2 ∈ Z` with NO crossing pair satisfying `(F)`, then letting `U` be the
    unique 5th vertex of `Z`, `P4 = {u1, u2, v1, v2}`, and `F4 = P4.filter (fun w => (B w).card = 4)`:
    1. Every crossing edge joins two vertices with `B.card = 4`.
    2. `F4.card ≠ 1`.
    3. If `F4.card = 0`, every `w ∈ P4` has `(B w).card = 3`.
    4. If `F4.card = 2`, then one `B = 4` lies in `{u1, u2}` and one in `{v1, v2}`, both
       remaining paired vertices have `(B ·).card = 3`, and both `B = 4` vertices see `U`.
    5. If `F4.card = 3`, then for the unique `w0 ∈ P4` with `(B w0).card ≤ 3`, both opposite
       vertices miss `w0` and see `U`, each other, and the mate of `w0`. -/
lemma crossing_failure_structure {F : SimpleGraph V} {Z : Finset V} {B : V → Finset V}
    (hZ5 : Z.card = 5)
    (hall4 : ∀ v ∈ Z, (B v).card ≤ 4)
    (h4_deg3 : ∀ v ∈ Z, (B v).card = 4 → 3 ≤ (Z.filter fun w => F.Adj v w).card)
    {u1 u2 v1 v2 : V} (hu1 : u1 ∈ Z) (hu2 : u2 ∈ Z) (hv1 : v1 ∈ Z) (hv2 : v2 ∈ Z)
    (hu12 : u1 ≠ u2) (huv11 : u1 ≠ v1) (huv12 : u1 ≠ v2)
    (huv21 : u2 ≠ v1) (huv22 : u2 ≠ v2) (hv12 : v1 ≠ v2)
    (hfail : ∀ a b : V,
      ((a ∈ ({u1, u2} : Finset V) ∧ b ∈ ({v1, v2} : Finset V)) ∨
       (a ∈ ({v1, v2} : Finset V) ∧ b ∈ ({u1, u2} : Finset V))) →
      ¬ ((B a).card ≤ 3 + (if F.Adj a b then 1 else 0) ∧
         (B b).card ≤ 2 + (if F.Adj a b then 1 else 0))) :
    let P4 : Finset V := {u1, u2, v1, v2}
    let F4 : Finset V := P4.filter fun w => (B w).card = 4
    ∃ U ∈ Z,
      Z = {U, u1, u2, v1, v2} ∧ U ≠ u1 ∧ U ≠ u2 ∧ U ≠ v1 ∧ U ≠ v2 ∧
      (∀ a ∈ ({u1, u2} : Finset V), ∀ b ∈ ({v1, v2} : Finset V),
        F.Adj a b → (B a).card = 4 ∧ (B b).card = 4) ∧
      F4.card ≠ 1 ∧
      (F4.card = 0 → ∀ w ∈ P4, (B w).card = 3) ∧
      (F4.card = 2 →
        (∃ a ∈ ({u1, u2} : Finset V), (B a).card = 4) ∧
        (∃ b ∈ ({v1, v2} : Finset V), (B b).card = 4) ∧
        (∀ w ∈ P4, (B w).card ≤ 3 → (B w).card = 3) ∧
        (∀ w ∈ P4, (B w).card = 4 → F.Adj w U)) ∧
      (F4.card = 3 →
        ∀ a ∈ P4, (B a).card ≤ 3 →
        ∀ b ∈ P4,
          ((a ∈ ({u1, u2} : Finset V) ∧ b ∈ ({v1, v2} : Finset V)) ∨
           (a ∈ ({v1, v2} : Finset V) ∧ b ∈ ({u1, u2} : Finset V))) →
          ¬ F.Adj a b ∧ F.Adj b U ∧ ∀ c ∈ Z, c ≠ b → c ≠ a → F.Adj b c) := by
  intro P4 F4
  have hsub4 : P4 ⊆ Z := by
    intro w hw; simp only [P4, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : P4.card = 4 := by
    dsimp only [P4]
    rw [card_insert_of_notMem (by simp [hu12, huv11, huv12]),
      card_insert_of_notMem (by simp [huv21, huv22]), card_pair hv12]
  have hsdiff1 : (Z \ P4).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub4, hZ5, hcard4]
  obtain ⟨U, hU_eq⟩ := Finset.card_eq_one.mp hsdiff1
  obtain ⟨hUZ, hUnot4⟩ := mem_sdiff.mp (hU_eq ▸ mem_singleton_self U)
  simp only [P4, mem_insert, mem_singleton, not_or] at hUnot4
  have hZeq : Z = {U, u1, u2, v1, v2} := by
    ext w; simp only [mem_insert, mem_singleton]
    constructor
    · intro hwZ
      by_cases hw4 : w ∈ P4
      · simp only [P4, mem_insert, mem_singleton] at hw4; exact Or.inr hw4
      · exact Or.inl (mem_singleton.mp (hU_eq ▸ mem_sdiff.mpr ⟨hwZ, hw4⟩))
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
  have hcross_adj : ∀ a ∈ ({u1, u2} : Finset V), ∀ b ∈ ({v1, v2} : Finset V),
      F.Adj a b → (B a).card = 4 ∧ (B b).card = 4 := by
    intro a ha b hb hab
    have hBa := hall4 a (hsub4 (by simp only [P4, mem_insert, mem_singleton] at ha ⊢; tauto))
    have hBb := hall4 b (hsub4 (by simp only [P4, mem_insert, mem_singleton] at hb ⊢; tauto))
    have h1 := hfail a b (Or.inl ⟨ha, hb⟩); rw [if_pos hab] at h1
    have h2 := hfail b a (Or.inr ⟨hb, ha⟩); rw [if_pos hab.symm] at h2
    omega
  have hcross_le3 : ∀ a ∈ ({u1, u2} : Finset V), ∀ b ∈ ({v1, v2} : Finset V),
      (B a).card ≤ 3 → (B b).card ≤ 3 → (B a).card = 3 ∧ (B b).card = 3 := by
    intro a ha b hb hBa hBb
    have hno : ¬ F.Adj a b := fun hab => by have := hcross_adj a ha b hb hab; omega
    have h1 := hfail a b (Or.inl ⟨ha, hb⟩); rw [if_neg hno] at h1
    have h2 := hfail b a (Or.inr ⟨hb, ha⟩); rw [if_neg (fun h => hno h.symm)] at h2
    omega
  -- Helper: any `z ∈ Z` with `(B z).card = 4` that misses some `w ∈ Z` (`w ≠ z`) MUST see every other vertex of `Z`!
  have hmiss_forces_all : ∀ z ∈ Z, (B z).card = 4 → ∀ w ∈ Z, w ≠ z → ¬ F.Adj z w →
      ∀ c ∈ Z, c ≠ z → c ≠ w → F.Adj z c := by
    intro z hz hBz w hw hwz hnzw c hc hcz hcw
    have hsub : Z.filter (fun t => F.Adj z t) ⊆ (Z.erase z).erase w := by
      intro t ht
      obtain ⟨htZ, hzt⟩ := mem_filter.mp ht
      exact mem_erase.mpr ⟨fun h => hnzw (h ▸ hzt), mem_erase.mpr ⟨hzt.ne.symm, htZ⟩⟩
    have hcard_er : ((Z.erase z).erase w).card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hwz, hw⟩), card_erase_of_mem hz, hZ5]
    have heq : Z.filter (fun t => F.Adj z t) = (Z.erase z).erase w :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_er]; exact h4_deg3 z hz hBz)
    exact (mem_filter.mp (heq.symm ▸ mem_erase.mpr ⟨hcw, mem_erase.mpr ⟨hcz, hc⟩⟩)).2
  -- Helper: any `z ∈ P4` with `(B z).card = 4` must see at least one opposite vertex (so some opposite vertex has `B = 4`!).
  have h4_needs_opp : ∀ z ∈ ({u1, u2} : Finset V), (B z).card = 4 →
      ∃ b ∈ ({v1, v2} : Finset V), (B b).card = 4 := by
    intro z hz hBz
    have hzZ : z ∈ Z := by rcases mem_insert.mp hz with rfl | h; exact hu1; rw [mem_singleton.mp h]; exact hu2
    by_contra hno; push Not at hno
    have hno_v1 : ¬ F.Adj z v1 := fun h => hno v1 (by simp) (hcross_adj z hz v1 (by simp) h).2
    have hno_v2 : ¬ F.Adj z v2 := fun h => hno v2 (by simp) (hcross_adj z hz v2 (by simp) h).2
    have hz_ne_v1 : v1 ≠ z := by rcases mem_insert.mp hz with rfl | h; exact huv11.symm; rw [mem_singleton.mp h]; exact huv21.symm
    have hz_ne_v2 : v2 ≠ z := by rcases mem_insert.mp hz with rfl | h; exact huv12.symm; rw [mem_singleton.mp h]; exact huv22.symm
    exact hno_v2 (hmiss_forces_all z hzZ hBz v1 hv1 hz_ne_v1 hno_v1 v2 hv2 hz_ne_v2 hv12.symm)
  have h4_needs_opp' : ∀ z ∈ ({v1, v2} : Finset V), (B z).card = 4 →
      ∃ a ∈ ({u1, u2} : Finset V), (B a).card = 4 := by
    intro z hz hBz
    have hzZ : z ∈ Z := by rcases mem_insert.mp hz with rfl | h; exact hv1; rw [mem_singleton.mp h]; exact hv2
    by_contra hno; push Not at hno
    have hno_u1 : ¬ F.Adj z u1 := fun h => hno u1 (by simp) (hcross_adj u1 (by simp) z hz h.symm).1
    have hno_u2 : ¬ F.Adj z u2 := fun h => hno u2 (by simp) (hcross_adj u2 (by simp) z hz h.symm).1
    have hz_ne_u1 : u1 ≠ z := by rcases mem_insert.mp hz with rfl | h; exact huv11; rw [mem_singleton.mp h]; exact huv12
    have hz_ne_u2 : u2 ≠ z := by rcases mem_insert.mp hz with rfl | h; exact huv21; rw [mem_singleton.mp h]; exact huv22
    exact hno_u2 (hmiss_forces_all z hzZ hBz u1 hu1 hz_ne_u1 hno_u1 u2 hu2 hz_ne_u2 hu12.symm)
  refine ⟨U, hUZ, hZeq, hUnot4.1, hUnot4.2.1, hUnot4.2.2.1, hUnot4.2.2.2, hcross_adj, ?_, ?_, ?_, ?_⟩
  · -- `F4.card ≠ 1`
    intro h1
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp h1
    obtain ⟨hzP4, hBz⟩ := mem_filter.mp (hz_eq ▸ mem_singleton_self z)
    simp only [P4, mem_insert, mem_singleton] at hzP4
    rcases hzP4 with rfl | rfl | rfl | rfl
    · obtain ⟨b, hb, hBb⟩ := h4_needs_opp z (by simp) hBz
      have hbz : b = z := mem_singleton.mp (hz_eq ▸ mem_filter.mpr ⟨by simp only [P4, mem_insert, mem_singleton] at hb ⊢; tauto, hBb⟩)
      rcases mem_insert.mp hb with rfl | h; exact huv11 hbz.symm; rw [mem_singleton.mp h] at hbz; exact huv12 hbz.symm
    · obtain ⟨b, hb, hBb⟩ := h4_needs_opp z (by simp) hBz
      have hbz : b = z := mem_singleton.mp (hz_eq ▸ mem_filter.mpr ⟨by simp only [P4, mem_insert, mem_singleton] at hb ⊢; tauto, hBb⟩)
      rcases mem_insert.mp hb with rfl | h; exact huv21 hbz.symm; rw [mem_singleton.mp h] at hbz; exact huv22 hbz.symm
    · obtain ⟨a, ha, hBa⟩ := h4_needs_opp' z (by simp) hBz
      have haz : a = z := mem_singleton.mp (hz_eq ▸ mem_filter.mpr ⟨by simp only [P4, mem_insert, mem_singleton] at ha ⊢; tauto, hBa⟩)
      rcases mem_insert.mp ha with rfl | h; exact huv11 haz; rw [mem_singleton.mp h] at haz; exact huv21 haz
    · obtain ⟨a, ha, hBa⟩ := h4_needs_opp' z (by simp) hBz
      have haz : a = z := mem_singleton.mp (hz_eq ▸ mem_filter.mpr ⟨by simp only [P4, mem_insert, mem_singleton] at ha ⊢; tauto, hBa⟩)
      rcases mem_insert.mp ha with rfl | h; exact huv12 haz; rw [mem_singleton.mp h] at haz; exact huv22 haz
  · -- `F4.card = 0`
    intro h0 w hw
    have hall3 : ∀ t ∈ P4, (B t).card ≤ 3 := fun t ht => by
      have h1 := hall4 t (hsub4 ht)
      by_contra h4; have hEq : (B t).card = 4 := by omega
      have hpos : 0 < F4.card := Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hEq⟩⟩; omega
    simp only [P4, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact (hcross_le3 w (by simp) v1 (by simp) (hall3 w (by simp [P4])) (hall3 v1 (by simp [P4]))).1
    · exact (hcross_le3 w (by simp) v1 (by simp) (hall3 w (by simp [P4])) (hall3 v1 (by simp [P4]))).1
    · exact (hcross_le3 u1 (by simp) w (by simp) (hall3 u1 (by simp [P4])) (hall3 w (by simp [P4]))).2
    · exact (hcross_le3 u1 (by simp) w (by simp) (hall3 u1 (by simp [P4])) (hall3 w (by simp [P4]))).2
  · -- `F4.card = 2`
    intro h2
    obtain ⟨z1, hz1_f⟩ := Finset.card_pos.mp (by omega : 0 < F4.card)
    obtain ⟨hz1P4, hBz1⟩ := mem_filter.mp hz1_f
    have hsplit : (∃ a ∈ ({u1, u2} : Finset V), (B a).card = 4) ∧
        (∃ b ∈ ({v1, v2} : Finset V), (B b).card = 4) := by
      simp only [P4, mem_insert, mem_singleton] at hz1P4
      rcases hz1P4 with rfl | rfl | rfl | rfl
      · exact ⟨⟨z1, by simp, hBz1⟩, h4_needs_opp z1 (by simp) hBz1⟩
      · exact ⟨⟨z1, by simp, hBz1⟩, h4_needs_opp z1 (by simp) hBz1⟩
      · exact ⟨h4_needs_opp' z1 (by simp) hBz1, ⟨z1, by simp, hBz1⟩⟩
      · exact ⟨h4_needs_opp' z1 (by simp) hBz1, ⟨z1, by simp, hBz1⟩⟩
    obtain ⟨⟨a0, ha0, hBa0⟩, ⟨b0, hb0, hBb0⟩⟩ := hsplit
    have ha0_P4 : a0 ∈ P4 := by simp only [P4, mem_insert, mem_singleton] at ha0 ⊢; tauto
    have hb0_P4 : b0 ∈ P4 := by simp only [P4, mem_insert, mem_singleton] at hb0 ⊢; tauto
    have hab0 : a0 ≠ b0 := by
      simp only [mem_insert, mem_singleton] at ha0 hb0
      rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl <;> assumption
    have hF4_eq : F4 = {a0, b0} :=
      (Finset.eq_of_subset_of_card_le (by
        intro t ht; rcases mem_insert.mp ht with rfl | h
        · exact mem_filter.mpr ⟨ha0_P4, hBa0⟩
        · rw [mem_singleton.mp h]; exact mem_filter.mpr ⟨hb0_P4, hBb0⟩) (by rw [card_pair hab0, h2])).symm
    obtain ⟨a1, ha1_er⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha0, card_pair hu12]; omega : 0 < (({u1, u2} : Finset V).erase a0).card)
    obtain ⟨b1, hb1_er⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hb0, card_pair hv12]; omega : 0 < (({v1, v2} : Finset V).erase b0).card)
    obtain ⟨ha1_ne, ha1_u⟩ := mem_erase.mp ha1_er
    obtain ⟨hb1_ne, hb1_v⟩ := mem_erase.mp hb1_er
    have ha1_P4 : a1 ∈ P4 := by simp only [P4, mem_insert, mem_singleton] at ha1_u ⊢; tauto
    have hb1_P4 : b1 ∈ P4 := by simp only [P4, mem_insert, mem_singleton] at hb1_v ⊢; tauto
    have ha1_ne_b0 : a1 ≠ b0 := by
      simp only [mem_insert, mem_singleton] at ha1_u hb0
      rcases ha1_u with rfl | rfl <;> rcases hb0 with rfl | rfl <;> assumption
    have hb1_ne_a0 : b1 ≠ a0 := by
      simp only [mem_insert, mem_singleton] at hb1_v ha0
      rcases hb1_v with rfl | rfl <;> rcases ha0 with rfl | rfl <;>
        first | exact huv11.symm | exact huv12.symm | exact huv21.symm | exact huv22.symm
    have hBa1_le3 : (B a1).card ≤ 3 := by
      have h1 := hall4 a1 (hsub4 ha1_P4)
      by_contra h4; have hEq : (B a1).card = 4 := by omega
      have hmem : a1 ∈ ({a0, b0} : Finset V) := hF4_eq ▸ mem_filter.mpr ⟨ha1_P4, hEq⟩
      rcases mem_insert.mp hmem with h | h; exact ha1_ne h; exact ha1_ne_b0 (mem_singleton.mp h)
    have hBb1_le3 : (B b1).card ≤ 3 := by
      have h1 := hall4 b1 (hsub4 hb1_P4)
      by_contra h4; have hEq : (B b1).card = 4 := by omega
      have hmem : b1 ∈ ({a0, b0} : Finset V) := hF4_eq ▸ mem_filter.mpr ⟨hb1_P4, hEq⟩
      rcases mem_insert.mp hmem with h | h; exact hb1_ne_a0 h; exact hb1_ne (mem_singleton.mp h)
    have h33 := hcross_le3 a1 ha1_u b1 hb1_v hBa1_le3 hBb1_le3
    refine ⟨⟨a0, ha0, hBa0⟩, ⟨b0, hb0, hBb0⟩, fun w hw hBw => ?_, fun w hw hBw => ?_⟩
    · have hw_not : w ∉ F4 := fun hm => by have := (mem_filter.mp hm).2; omega
      rw [hF4_eq] at hw_not
      by_cases hwu : w ∈ ({u1, u2} : Finset V)
      · have hwa1 : w = a1 := by
          have hw_er : w ∈ ({u1, u2} : Finset V).erase a0 := mem_erase.mpr ⟨fun h => hw_not (by simp [h]), hwu⟩
          have hc1 : (({u1, u2} : Finset V).erase a0).card = 1 := by rw [card_erase_of_mem ha0, card_pair hu12]
          exact Finset.card_le_one.mp (le_of_eq hc1) w hw_er a1 ha1_er
        rw [hwa1]; exact h33.1
      · have hwv : w ∈ ({v1, v2} : Finset V) := by
          rcases mem_insert.mp hw with rfl | h1
          · exact (hwu (mem_insert_self _ _)).elim
          · rcases mem_insert.mp h1 with rfl | h2
            · exact (hwu (mem_insert_of_mem (mem_singleton_self _))).elim
            · exact h2
        have hwb1 : w = b1 := by
          have hw_er : w ∈ ({v1, v2} : Finset V).erase b0 := mem_erase.mpr ⟨fun h => hw_not (by simp [h]), hwv⟩
          have hc1 : (({v1, v2} : Finset V).erase b0).card = 1 := by rw [card_erase_of_mem hb0, card_pair hv12]
          exact Finset.card_le_one.mp (le_of_eq hc1) w hw_er b1 hb1_er
        rw [hwb1]; exact h33.2
    · have hw_in : w ∈ ({a0, b0} : Finset V) := hF4_eq ▸ mem_filter.mpr ⟨hw, hBw⟩
      have hUw : U ≠ w := fun h => by
        rw [← h] at hw; simp only [P4, mem_insert, mem_singleton] at hw
        rcases hw with h' | h' | h' | h'
        · exact hUnot4.1 h'
        · exact hUnot4.2.1 h'
        · exact hUnot4.2.2.1 h'
        · exact hUnot4.2.2.2 h'
      rcases mem_insert.mp hw_in with rfl | h
      · have hno : ¬ F.Adj w b1 := fun hadj => by have := hcross_adj w ha0 b1 hb1_v hadj; omega
        have hUb1 : U ≠ b1 := fun h' => by
          rw [← h'] at hb1_P4; simp only [P4, mem_insert, mem_singleton] at hb1_P4
          rcases hb1_P4 with h'' | h'' | h'' | h''
          · exact hUnot4.1 h''
          · exact hUnot4.2.1 h''
          · exact hUnot4.2.2.1 h''
          · exact hUnot4.2.2.2 h''
        exact hmiss_forces_all w (hsub4 ha0_P4) hBa0 b1 (hsub4 hb1_P4) hb1_ne_a0 hno U hUZ hUw hUb1
      · rw [mem_singleton.mp h]
        have hno : ¬ F.Adj b0 a1 := fun hadj => by have := hcross_adj a1 ha1_u b0 hb0 hadj.symm; omega
        have hUa1 : U ≠ a1 := fun h' => by
          rw [← h'] at ha1_P4; simp only [P4, mem_insert, mem_singleton] at ha1_P4
          rcases ha1_P4 with h'' | h'' | h'' | h''
          · exact hUnot4.1 h''
          · exact hUnot4.2.1 h''
          · exact hUnot4.2.2.1 h''
          · exact hUnot4.2.2.2 h''
        have hUb0 : U ≠ b0 := fun h' => by
          rw [← h'] at hb0_P4; simp only [P4, mem_insert, mem_singleton] at hb0_P4
          rcases hb0_P4 with h'' | h'' | h'' | h''
          · exact hUnot4.1 h''
          · exact hUnot4.2.1 h''
          · exact hUnot4.2.2.1 h''
          · exact hUnot4.2.2.2 h''
        exact hmiss_forces_all b0 (hsub4 hb0_P4) hBb0 a1 (hsub4 ha1_P4) ha1_ne_b0 hno U hUZ hUb0 hUa1
  · -- `F4.card = 3`
    intro h3 a ha hBa b hb hside
    have ha_notF4 : a ∉ F4 := fun hm => by have := (mem_filter.mp hm).2; omega
    have hF4_eq : F4 = P4.erase a :=
      Finset.eq_of_subset_of_card_le (fun t ht => mem_erase.mpr ⟨fun h => ha_notF4 (h ▸ ht), (mem_filter.mp ht).1⟩)
        (by rw [card_erase_of_mem ha, hcard4, h3])
    have hab : a ≠ b := by
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (simp only [mem_insert, mem_singleton] at h1 h2; rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
          first | exact huv11 | exact huv12 | exact huv21 | exact huv22 | exact huv11.symm | exact huv12.symm | exact huv21.symm | exact huv22.symm)
    have hb_F4 : b ∈ F4 := hF4_eq.symm ▸ mem_erase.mpr ⟨hab.symm, hb⟩
    have hBb : (B b).card = 4 := (mem_filter.mp hb_F4).2
    have hno_ab : ¬ F.Adj a b := fun hadj => by
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hcross_adj a h1 b h2 hadj; omega
      · have := hcross_adj b h2 a h1 hadj.symm; omega
    have hUb : U ≠ b := fun h' => by
      rw [← h'] at hb; simp only [P4, mem_insert, mem_singleton] at hb
      rcases hb with h'' | h'' | h'' | h''
      · exact hUnot4.1 h''
      · exact hUnot4.2.1 h''
      · exact hUnot4.2.2.1 h''
      · exact hUnot4.2.2.2 h''
    have hUa : U ≠ a := fun h' => by
      rw [← h'] at ha; simp only [P4, mem_insert, mem_singleton] at ha
      rcases ha with h'' | h'' | h'' | h''
      · exact hUnot4.1 h''
      · exact hUnot4.2.1 h''
      · exact hUnot4.2.2.1 h''
      · exact hUnot4.2.2.2 h''
    have hall_c := hmiss_forces_all b (hsub4 hb) hBb a (hsub4 ha) hab (fun h => hno_ab h.symm)
    exact ⟨hno_ab, hall_c U hUZ hUb hUa, hall_c⟩

end FiveSpoke



/-! ## Section 2: Double-Star Restorations (R9a/R9b) and Split-4 -/

section DoubleStarAndSplit4

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma open_cycle_extend_head {c r : List V} {x u : V}
    (hc3 : 3 ≤ c.length) (hcnd : c.Nodup)
    (hpnd : (x :: r).Nodup)
    (hu_cyc : s(x, u) ∈ cycleSteps c)
    (hu_not : u ∉ x :: r) :
    ∃ o : List V,
      2 ≤ o.length ∧ o.Nodup ∧
      2 ≤ (u :: x :: r).length ∧ (u :: x :: r).Nodup ∧
      (↑(steps o) : Multiset (Sym2 V)) + ↑(steps (u :: x :: r)) =
        ↑(steps (x :: r)) + ↑(cycleSteps c) := by
  obtain ⟨o, holen, hond, _, _, hobag⟩ := open_cycle_at_edge hc3 hcnd hu_cyc
  refine ⟨o, by omega, hond, by simp, List.nodup_cons.mpr ⟨hu_not, hpnd⟩, ?_⟩
  rw [steps_cons_cons, ← Multiset.cons_coe, hobag, Sym2.eq_swap (a := u) (b := x)]
  simp only [← Multiset.singleton_add]
  ac_rfl

omit [Fintype V] in
/-- Open `0, 1`, or `2` edge-disjoint cycles through `x` onto the edge `[x, y]`,
    yielding `C1.length` extra paths and a working simple path `p1` containing `y`
    of length `≤ 2 + C1.length`. -/
lemma open_x_cycles_on_edge {x y : V} {C1 : List (List V)}
    (hxy : x ≠ y)
    (hcp : CyclePatch C1) (hcom : Common x C1) (hle : C1.length ≤ 2)
    (hxy_not : s(x, y) ∉ C1.flatMap cycleSteps) :
    ∃ (p1 : List V) (extra : List (List V)),
      2 ≤ p1.length ∧ p1.Nodup ∧ y ∈ p1 ∧ p1.length ≤ 2 + C1.length ∧
      extra.length = C1.length ∧
      (∀ q ∈ extra, 2 ≤ q.length ∧ q.Nodup) ∧
      (↑(extra.flatMap steps) : Multiset (Sym2 V)) + ↑(steps p1) =
        {s(x, y)} + cyclesBag C1 := by
  cases C1 with
  | nil =>
    refine ⟨[x, y], [], by simp, by simp [hxy], by simp, by simp, rfl,
      fun _ h => by simp at h, ?_⟩
    simp [cyclesBag, steps_cons_cons, steps_singleton]
  | cons S rest =>
    have hS_valid := hcp.1 S List.mem_cons_self
    have hxS : x ∈ S := hcom S List.mem_cons_self
    have hxy_notS : s(x, y) ∉ cycleSteps S := fun h =>
      hxy_not (List.mem_flatMap.mpr ⟨S, List.mem_cons_self, h⟩)
    have hcardS : (cycleNbrs S x).card = 2 := card_cycleNbrs hS_valid.1 hS_valid.2 hxS
    obtain ⟨z, hz_nbr⟩ := Finset.card_pos.mp (by omega : 0 < (cycleNbrs S x).card)
    have hxz_S : s(x, z) ∈ cycleSteps S := mem_cycleNbrs_iff.mp hz_nbr
    have hzx : z ≠ x := fun h => not_mem_cycleNbrs_self_of_cycle hS_valid.1 hS_valid.2 hxS (h ▸ hz_nbr)
    have hzy : z ≠ y := fun h => hxy_notS (h ▸ hxz_S)
    have hz_not_xy : z ∉ ([x, y] : List V) := by simp [hzx, hzy]
    obtain ⟨o1, ho1l, ho1nd, _, hzxy_nd, hbag1⟩ :=
      open_cycle_extend_head hS_valid.1 hS_valid.2 (by simp [hxy]) hxz_S hz_not_xy
    cases rest with
    | nil =>
      refine ⟨[z, x, y], [o1], by simp, hzxy_nd, by simp, by simp, rfl,
        fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨ho1l, ho1nd⟩, ?_⟩
      simpa [cyclesBag, steps_cons_cons, steps_singleton] using hbag1
    | cons T tail =>
      cases tail with
      | cons _ _ => simp at hle
      | nil =>
        have hT_valid := hcp.1 T (by simp)
        have hxT : x ∈ T := hcom T (by simp)
        have hxy_notT : s(x, y) ∉ cycleSteps T := fun h =>
          hxy_not (List.mem_flatMap.mpr ⟨T, by simp, h⟩)
        have hST_disj : ∀ e, e ∈ cycleSteps S → e ∉ cycleSteps T := by
          intro e heS heT
          have hnd := hcp.2
          simp only [cyclesBag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            ← Multiset.coe_add] at hnd
          exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnd).2.2 (Multiset.mem_coe.mpr heS) (Multiset.mem_coe.mpr heT)
        by_cases hzT : z ∈ T
        · -- `z ∈ T`: `cycleNbrs T z` has size 2, misses `z` and `x` (`s(z,x) ∈ cycleSteps S`),
          -- so at least one `u ∈ cycleNbrs T z` avoids `{z, x, y}`!
          have hsub_y : cycleNbrs T z ∩ ({z, x, y} : Finset V) ⊆ {y} := fun u hu => by
            obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
            simp only [mem_insert, mem_singleton] at hu2 ⊢
            rcases hu2 with huz | hux | huy
            · rw [huz] at hu1; exact (not_mem_cycleNbrs_self_of_cycle hT_valid.1 hT_valid.2 hzT hu1).elim
            · rw [hux] at hu1; exact (hST_disj s(x, z) hxz_S (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hu1)).elim
            · exact huy
          have hpos : 0 < (cycleNbrs T z \ ({z, x, y} : Finset V)).card := by
            have := Finset.card_sdiff_add_card_inter (cycleNbrs T z) ({z, x, y} : Finset V)
            have := card_cycleNbrs hT_valid.1 hT_valid.2 hzT
            have := (card_le_card hsub_y).trans (by simp : ({y} : Finset V).card ≤ 1)
            omega
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          obtain ⟨hu_nbr, hu_out⟩ := mem_sdiff.mp hu
          have hu_not : u ∉ ([z, x, y] : List V) := by simpa using hu_out
          obtain ⟨o2, ho2l, ho2nd, _, huzxy_nd, hbag2⟩ :=
            open_cycle_extend_head hT_valid.1 hT_valid.2 hzxy_nd (mem_cycleNbrs_iff.mp hu_nbr) hu_not
          refine ⟨[u, z, x, y], [o1, o2], by simp, huzxy_nd, by simp, by simp, rfl, ?_, ?_⟩
          · intro q hq
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
            rcases hq with rfl | rfl; exact ⟨ho1l, ho1nd⟩; exact ⟨ho2l, ho2nd⟩
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add,
              cyclesBag]
            calc (↑(steps o1) : Multiset (Sym2 V)) + ↑(steps o2) + ↑(steps [u, z, x, y])
                = ↑(steps o1) + (↑(steps o2) + ↑(steps [u, z, x, y])) := by ac_rfl
              _ = ↑(steps o1) + (↑(steps [z, x, y]) + ↑(cycleSteps T)) := by rw [hbag2]
              _ = (↑(steps o1) + ↑(steps [z, x, y])) + ↑(cycleSteps T) := by ac_rfl
              _ = (↑(steps [x, y]) + ↑(cycleSteps S)) + ↑(cycleSteps T) := by rw [hbag1]
              _ = {s(x, y)} + (↑(cycleSteps S) + ↑(cycleSteps T)) := by
                    simp only [steps_cons_cons, steps_singleton, ← Multiset.cons_coe,
                      ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
                    ac_rfl
        · -- `z ∉ T`: pick `w ∈ cycleNbrs T x` (`w ∉ {x, y, z}`), output `z :: O_T(x, w)` and `[w, x, y]`!
          have hcardT : (cycleNbrs T x).card = 2 := card_cycleNbrs hT_valid.1 hT_valid.2 hxT
          obtain ⟨w, hw_nbr⟩ := Finset.card_pos.mp (by omega : 0 < (cycleNbrs T x).card)
          have hxw_T : s(x, w) ∈ cycleSteps T := mem_cycleNbrs_iff.mp hw_nbr
          have hwx : w ≠ x := fun h =>
            not_mem_cycleNbrs_self_of_cycle hT_valid.1 hT_valid.2 hxT (h ▸ hw_nbr)
          have hwy : w ≠ y := fun h => hxy_notT (h ▸ hxw_T)
          obtain ⟨o2, ho2len, ho2nd, ho2m, ⟨ho2ne, ho2hd, _⟩, ho2bag⟩ :=
            open_cycle_at_edge hT_valid.1 hT_valid.2 hxw_T
          have hz_noto2 : z ∉ o2 := fun h => hzT ((ho2m z).mp h)
          have hst_zo2 : steps (z :: o2) = s(z, x) :: steps o2 := by
            cases o2 with
            | nil => exact (ho2ne rfl).elim
            | cons a t =>
              have ha : a = x := by simpa using ho2hd
              rw [ha]; rfl
          have hwxy_nd : ([w, x, y] : List V).Nodup :=
            List.nodup_cons.mpr ⟨by simp [hwx, hwy], by simp [hxy]⟩
          refine ⟨[w, x, y], [o1, z :: o2], by simp, hwxy_nd, by simp, by simp, rfl, ?_, ?_⟩
          · intro q hq
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
            rcases hq with rfl | rfl
            · exact ⟨ho1l, ho1nd⟩
            · exact ⟨by simp; omega, List.nodup_cons.mpr ⟨hz_noto2, ho2nd⟩⟩
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add,
              cyclesBag, hst_zo2]
            have hbag1' : (↑(steps o1) : Multiset (Sym2 V)) + {s(z, x)} + {s(x, y)} =
                ↑(cycleSteps S) + {s(x, y)} := by
              simp only [steps_cons_cons, steps_singleton, ← Multiset.cons_coe, ← Multiset.singleton_add,
                Multiset.coe_nil, add_zero] at hbag1
              calc (↑(steps o1) : Multiset (Sym2 V)) + {s(z, x)} + {s(x, y)}
                  = (↑(steps o1) : Multiset (Sym2 V)) + ({s(z, x)} + {s(x, y)}) := by ac_rfl
                _ = {s(x, y)} + ↑(cycleSteps S) := hbag1
                _ = ↑(cycleSteps S) + {s(x, y)} := by ac_rfl
            have hbag1'' : (↑(steps o1) : Multiset (Sym2 V)) + {s(z, x)} = ↑(cycleSteps S) :=
              add_right_cancel (b := ({s(x, y)} : Multiset (Sym2 V))) hbag1'
            simp only [steps_cons_cons, steps_singleton, ← Multiset.cons_coe, ho2bag,
              Sym2.eq_swap (a := w) (b := x), ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
            calc (↑(steps o1) : Multiset (Sym2 V)) + ({s(z, x)} + ↑(steps o2)) + ({s(x, w)} + {s(x, y)})
                = (↑(steps o1) + {s(z, x)}) + ({s(x, w)} + ↑(steps o2)) + {s(x, y)} := by ac_rfl
              _ = ↑(cycleSteps S) + ({s(x, w)} + ↑(steps o2)) + {s(x, y)} := by rw [hbag1'']
              _ = {s(x, y)} + (↑(cycleSteps S) + ({s(x, w)} + ↑(steps o2))) := by ac_rfl

omit [Fintype V] in
/-- Restore a missing edge `s(x, y)` together with two cycle families `C1` (through `x`) and `C2`
    (through `y`) when `(C1.length ≤ 1 ∧ C2.length ≤ 3) ∨ (C1.length ≤ 2 ∧ C2.length ≤ 2)`. -/
lemma restore_pair_cycles {H : SimpleGraph V} {R C1 C2 : List (List V)}
    (hm : Mixed H R (C1 ++ C2))
    {x y : V} (hxy : x ≠ y) (hnadj : ¬ H.Adj x y)
    (hcom1 : Common x C1) (hcom2 : Common y C2)
    (hbound : (C1.length ≤ 1 ∧ C2.length ≤ 3) ∨ (C1.length ≤ 2 ∧ C2.length ≤ 2)) :
    ∃ P' : List (List V),
      PathDecomposition (addEdges H {s(x, y)}) P' ∧
      P'.length ≤ R.length + C1.length + C2.length + 1 := by
  have hnd_all := List.nodup_append.mp hm.2.2.1
  have hnd_C : (C1.flatMap cycleSteps ++ C2.flatMap cycleSteps).Nodup := by
    simpa [List.flatMap_append] using hnd_all.2.1
  have hnd_C12 := List.nodup_append.mp hnd_C
  have hcp1 : CyclePatch C1 :=
    ⟨fun c hc => ⟨(hm.2.1 c (List.mem_append_left _ hc)).1, (hm.2.1 c (List.mem_append_left _ hc)).2.1⟩,
     Multiset.coe_nodup.mpr hnd_C12.1⟩
  have hcp2 : CyclePatch C2 :=
    ⟨fun c hc => ⟨(hm.2.1 c (List.mem_append_right _ hc)).1, (hm.2.1 c (List.mem_append_right _ hc)).2.1⟩,
     Multiset.coe_nodup.mpr hnd_C12.2.1⟩
  have hxy_notH : s(x, y) ∉ R.flatMap steps ++ (C1 ++ C2).flatMap cycleSteps := by
    rw [hm.2.2.2]; exact hnadj
  have hxy_notC1 : s(x, y) ∉ C1.flatMap cycleSteps := fun h =>
    hxy_notH (List.mem_append_right _ (by rw [List.flatMap_append]; exact List.mem_append_left _ h))
  obtain ⟨p1, extra, hp1l, hp1nd, hyp1, hp1_le, hex_len, hex_valid, hbag1⟩ :=
    open_x_cycles_on_edge hxy hcp1 hcom1 (by omega) hxy_notC1
  have hnd_full : (({s(x, y)} : Multiset (Sym2 V)) + ↑(R.flatMap steps) + cyclesBag C1 + cyclesBag C2).Nodup := by
    have h1 : (s(x, y) :: (R.flatMap steps ++ (C1 ++ C2).flatMap cycleSteps)).Nodup :=
      List.nodup_cons.mpr ⟨hxy_notH, hm.2.2.1⟩
    have h2 : (↑(s(x, y) :: (R.flatMap steps ++ (C1 ++ C2).flatMap cycleSteps)) : Multiset (Sym2 V)).Nodup :=
      Multiset.coe_nodup.mpr h1
    simpa [cyclesBag, List.flatMap_append, ← Multiset.coe_add, ← Multiset.cons_coe,
      ← Multiset.singleton_add, add_assoc] using h2
  have hbag_all_eq :
      (↑(extra.flatMap steps) : Multiset (Sym2 V)) + ↑(R.flatMap steps) + bag p1 C2 =
        {s(x, y)} + ↑(R.flatMap steps) + cyclesBag C1 + cyclesBag C2 := by
    rw [bag]
    calc ↑(extra.flatMap steps) + ↑(R.flatMap steps) + (↑(steps p1) + cyclesBag C2)
        = (↑(extra.flatMap steps) + ↑(steps p1)) + ↑(R.flatMap steps) + cyclesBag C2 := by ac_rfl
      _ = ({s(x, y)} + cyclesBag C1) + ↑(R.flatMap steps) + cyclesBag C2 := by rw [hbag1]
      _ = {s(x, y)} + ↑(R.flatMap steps) + cyclesBag C1 + cyclesBag C2 := by ac_rfl
  have hcov_p1C2 : PathCover (bag p1 C2) (C2.length + 1) := by
    by_cases hC2_0 : C2.length = 0
    · have hC2_nil : C2 = [] := List.eq_nil_of_length_eq_zero hC2_0
      subst hC2_nil
      refine ⟨[p1], by simp, fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hp1l, hp1nd⟩, ?_⟩
      simp [bag, cyclesBag]
    · have hp1_ne : p1 ≠ [] := fun h => by simp [h] at hp1l
      have hbag_nd : (bag p1 C2).Nodup := by
        rw [← hbag_all_eq] at hnd_full
        exact (Multiset.nodup_add.mp hnd_full).2.1
      have hpatch : Patch p1 C2 := ⟨hp1_ne, hp1nd, hcp2, hbag_nd⟩
      exact short hpatch hyp1 hcom2 (by omega) (by omega) (by omega)
  obtain ⟨Q, hQlen, hQvalid, hQbag⟩ := hcov_p1C2
  let P' := Q ++ extra ++ R
  have hP'_bag : (↑(P'.flatMap steps) : Multiset (Sym2 V)) =
      {s(x, y)} + ↑(R.flatMap steps ++ (C1 ++ C2).flatMap cycleSteps) := by
    simp only [P', List.flatMap_append, ← Multiset.coe_add, hQbag]
    calc bag p1 C2 + ↑(extra.flatMap steps) + ↑(R.flatMap steps)
        = ↑(extra.flatMap steps) + ↑(R.flatMap steps) + bag p1 C2 := by ac_rfl
      _ = {s(x, y)} + ↑(R.flatMap steps) + cyclesBag C1 + cyclesBag C2 := hbag_all_eq
      _ = {s(x, y)} + (↑(R.flatMap steps) + (↑(C1.flatMap cycleSteps) + ↑(C2.flatMap cycleSteps))) := by
            simp only [cyclesBag]; ac_rfl
  have hP'_nd : (P'.flatMap steps).Nodup := by
    apply Multiset.coe_nodup.mp
    rw [hP'_bag]
    have h1 : (s(x, y) :: (R.flatMap steps ++ (C1 ++ C2).flatMap cycleSteps)).Nodup :=
      List.nodup_cons.mpr ⟨hxy_notH, hm.2.2.1⟩
    simpa [← Multiset.cons_coe, ← Multiset.singleton_add] using Multiset.coe_nodup.mpr h1
  have hP'_acc : Accounts (addEdges H {s(x, y)}) (P'.flatMap steps) := by
    refine ⟨hP'_nd, fun e => ?_⟩
    have hmem := iff_of_eq (congrArg (e ∈ ·) hP'_bag)
    simp only [Multiset.mem_coe, Multiset.mem_add, Multiset.mem_singleton, hm.2.2.2] at hmem
    rw [hmem]
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    simp only [mem_edgeSet, addEdges, Set.mem_singleton_iff]
    constructor
    · rintro (hEq | hH)
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨hxy, rfl⟩
        · exact Or.inr ⟨hxy.symm, Sym2.eq_swap⟩
      · exact Or.inl hH
    · rintro (hH | ⟨_, hEq⟩)
      · exact Or.inr hH
      · exact Or.inl hEq
  refine ⟨P', ⟨fun q hq => ?_, hP'_acc⟩, by simp only [P', List.length_append, hex_len]; omega⟩
  have hq_valid : 2 ≤ q.length ∧ q.Nodup := by
    rcases List.mem_append.mp hq with hQE | hR
    · rcases List.mem_append.mp hQE with hQ | hE
      · exact hQvalid q hQ
      · exact hex_valid q hE
    · exact ⟨(hm.1 q hR).1, (hm.1 q hR).2.1⟩
  exact ⟨hq_valid.1, hq_valid.2, fun e he => (hP'_acc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩

/-- **Double-Star Restoration (`R9a / R9b`):**
    For adjacent vertices `x, y` with disjoint sets `X ⊆ nbr G x \ {y}` and `Y ⊆ nbr G y \ {x}`
    such that `∀ z ∈ Y, ¬ G.Adj x z`, if deleting `xy, xX, yY` makes every vertex of
    `nbr H y ∪ Y ∪ nbr H x ∪ X` odd in `H` and the cycle capacities satisfy R9a or R9b,
    then `Lift H G 1`. -/
lemma restore_R9 {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    {X Y : Finset V}
    (hxX : x ∉ X) (hyX : y ∉ X) (hxY : x ∉ Y) (hyY : y ∉ Y) (hdisjXY : Disjoint X Y)
    (hX_sub : X ⊆ nbr G x) (hY_sub : Y ⊆ nbr G y)
    (hno_xY : ∀ z ∈ Y, ¬ G.Adj x z)
    (hsize : (X.card / 2 ≤ 1 ∧ Y.card / 2 ≤ 3) ∨
             (X.card / 2 ≤ 2 ∧ Y.card / 2 ≤ 2) ∨
             (Y.card / 2 ≤ 1 ∧ X.card / 2 ≤ 3))
    (hodd : let H := deleteEdges (deleteStar (deleteStar G y Y) x X) {s(x, y)}
      ∀ v ∈ nbr H y ∪ Y ∪ nbr H x ∪ X, (nbr H v).card % 2 = 1) :
    Lift (deleteEdges (deleteStar (deleteStar G y Y) x X) {s(x, y)}) G 1 := by
  let H := deleteEdges (deleteStar (deleteStar G y Y) x X) {s(x, y)}
  intro P0 hP0
  have hends0 : ∀ v ∈ nbr H y ∪ Y ∪ nbr H x ∪ X, 0 < ends P0 v := fun v hv =>
    deg_odd_imp_ends_pos hP0 (hodd v hv)
  -- Step 1: `star` at `y` with `Y`.
  have hfreshY : FreshStar H y Y := by
    refine ⟨hyY, fun z hz hH => ?_⟩
    exact hH.1.1.2 ⟨z, hz, rfl⟩
  obtain ⟨R1, C1, hm1, hcom1, hlen1, hC1_le, hse1⟩ :=
    star hP0 hfreshY (fun v hv => hends0 v (mem_union_left _ (mem_union_left _ hv)))
  -- Step 2: `star_on_pathPart` at `x` with `X`.
  let G1 := addStar H y Y
  have hG1_nadj_xy : ¬ G1.Adj x y := by
    rintro (hH | ⟨_, z, hzY, hEq⟩)
    · exact hH.2 rfl
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy.ne h1
      · exact hxY (h1 ▸ hzY)
  have hfreshX : FreshStar G1 x X := by
    refine ⟨hxX, fun z hz hG1 => ?_⟩
    rcases hG1 with hH | ⟨_, u, huY, hEq⟩
    · exact hH.1.2 ⟨z, hz, rfl⟩
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy.ne h1
      · exact hxY (h1 ▸ huY)
  have hends1 : ∀ v ∈ nbr G1 x ∪ X, 0 < ends R1 v := fun v hv => by
    have hvy : v ≠ y := by
      rcases mem_union.mp hv with hv1 | hvX
      · exact fun h => hG1_nadj_xy (h ▸ (mem_nbr G1).mp hv1)
      · exact fun h => hyX (h ▸ hvX)
    have hv_notY : v ∉ Y := by
      rcases mem_union.mp hv with hv1 | hvX
      · rcases (mem_nbr G1).mp hv1 with hH | ⟨_, u, huY, hEq⟩
        · exact fun hvY => hno_xY v hvY hH.1.1.1
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hxy.ne h1).elim
          · exact (hxY (h1 ▸ huY)).elim
      · exact Finset.disjoint_left.mp hdisjXY hvX
    have hv_mem0 : v ∈ nbr H y ∪ Y ∪ nbr H x ∪ X := by
      rcases mem_union.mp hv with hv1 | hvX
      · apply mem_union_left; apply mem_union_right
        rw [mem_nbr]
        rcases (mem_nbr G1).mp hv1 with hH | ⟨_, u, huY, hEq⟩
        · exact hH
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hxy.ne h1).elim
          · exact (hxY (h1 ▸ huY)).elim
      · exact mem_union_right _ hvX
    have hpos0 := hends0 v hv_mem0
    have hbal := hse1 v
    simp only [hv_notY, hvy, ite_false, add_zero] at hbal
    omega
  obtain ⟨R2, C2, hm2, hcom2, hlen2, hC2_le, _⟩ := star_on_pathPart hm1 hfreshX hends1
  -- `addEdges (addStar G1 x X) {s(x, y)} = G`!
  let G2 := addStar G1 x X
  have hG2_nadj_xy : ¬ G2.Adj x y := by
    rintro (h1 | ⟨_, z, hzX, hEq⟩)
    · exact hG1_nadj_xy h1
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩
      · exact hyX hzX
      · exact hxy.ne h2.symm
  have hadd_eq : addEdges G2 {s(x, y)} = G := by
    ext u v
    simp only [G2, G1, H, addEdges, addStar, deleteEdges, deleteStar, Set.mem_singleton_iff]
    constructor
    · rintro ((((⟨⟨⟨hG, _⟩, _⟩, _⟩ | ⟨_, z, hzY, hEq⟩) | ⟨_, z, hzX, hEq⟩)) | ⟨_, hEq⟩)
      · exact hG
      · have hGyz : G.Adj y z := (mem_nbr G).mp (hY_sub hzY)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGyz; exact hGyz.symm
      · have hGxz : G.Adj x z := (mem_nbr G).mp (hX_sub hzX)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGxz; exact hGxz.symm
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
    · intro hG
      by_cases h1 : s(u, v) = s(x, y)
      · exact Or.inr ⟨hG.ne, h1⟩
      · by_cases h2 : ∃ z ∈ X, s(u, v) = s(x, z)
        · obtain ⟨z, hz, hEq⟩ := h2; exact Or.inl (Or.inr ⟨hG.ne, z, hz, hEq⟩)
        · by_cases h3 : ∃ z ∈ Y, s(u, v) = s(y, z)
          · obtain ⟨z, hz, hEq⟩ := h3; exact Or.inl (Or.inl (Or.inr ⟨hG.ne, z, hz, hEq⟩))
          · exact Or.inl (Or.inl (Or.inl ⟨⟨⟨hG, h3⟩, h2⟩, h1⟩))
  -- Step 3: Dispatch to `restore_pair_cycles` on `(x, y)` or `(y, x)`!
  rcases hsize with ⟨hX1, hY3⟩ | ⟨hX2, hY2⟩ | ⟨hY1, hX3⟩
  · obtain ⟨P', hP', hP'len⟩ :=
      restore_pair_cycles hm2 hxy.ne hG2_nadj_xy hcom2 hcom1 (Or.inl ⟨by omega, by omega⟩)
    rw [hadd_eq] at hP'
    exact ⟨P', hP', by omega⟩
  · obtain ⟨P', hP', hP'len⟩ :=
      restore_pair_cycles hm2 hxy.ne hG2_nadj_xy hcom2 hcom1 (Or.inr ⟨by omega, by omega⟩)
    rw [hadd_eq] at hP'
    exact ⟨P', hP', by omega⟩
  · -- Swap `C2 ++ C1` to `C1 ++ C2` and run on `(y, x)`!
    have hm2_swap : Mixed G2 R2 (C1 ++ C2) := by
      refine ⟨hm2.1, fun c hc => hm2.2.1 c (by rw [List.mem_append] at hc ⊢; exact hc.symm), ?_, ?_⟩
      · have hnd := List.nodup_append.mp hm2.2.2.1
        have hndC := List.nodup_append.mp (by simpa [List.flatMap_append] using hnd.2.1)
        rw [List.flatMap_append, List.nodup_append]
        refine ⟨hnd.1, List.nodup_append.mpr ⟨hndC.2.1, hndC.1, fun a ha b hb => Ne.symm (hndC.2.2 b hb a ha)⟩,
          fun a ha b hb => hnd.2.2 a ha b (by rw [List.flatMap_append, List.mem_append]; rw [List.mem_append] at hb; exact hb.symm)⟩
      · intro e
        rw [← hm2.2.2.2 e]
        simp only [List.mem_append, List.flatMap_append]
        tauto
    have hG2_nadj_yx : ¬ G2.Adj y x := fun h => hG2_nadj_xy h.symm
    have hadd_yx : addEdges G2 {s(y, x)} = G := by
      rw [show ({s(y, x)} : Set (Sym2 V)) = {s(x, y)} by simp [Sym2.eq_swap]]
      exact hadd_eq
    obtain ⟨P', hP', hP'len⟩ :=
      restore_pair_cycles hm2_swap hxy.ne.symm hG2_nadj_yx hcom1 hcom2 (Or.inl ⟨by omega, by omega⟩)
    rw [hadd_yx] at hP'
    exact ⟨P', hP', by omega⟩

/-- **Split-4 Restoration (`BOUND_9_14_PARTIAL.md` §"A split of four common neighbours"):**
    For adjacent vertices `x, y` with a common neighbor `w` assigned to `Y` (`|Y| = 2`),
    and `X` (`|X| = 4`) disjoint from `Y ∪ {x, y}` with no other `x`-edge into `Y`,
    deleting `xy, xX, yY` has `Lift H G 1` whenever every vertex of
    `nbr H y ∪ Y ∪ (nbr H x \ {w}) ∪ X` is odd in `H`. -/
lemma restore_split4 {G : SimpleGraph V} {x y w : V}
    (hxy : G.Adj x y) (hxw : G.Adj x w) (hyw : G.Adj y w)
    {X Y : Finset V} (hX4 : X.card = 4) (hY2 : Y.card = 2)
    (hwY : w ∈ Y) (hxX : x ∉ X) (hyX : y ∉ X) (hxY : x ∉ Y) (hyY : y ∉ Y)
    (hdisjXY : Disjoint X Y) (hX_sub : X ⊆ nbr G x) (hY_sub : Y ⊆ nbr G y)
    (hno_xY_other : ∀ z ∈ Y, z ≠ w → ¬ G.Adj x z)
    (hodd : let H := deleteEdges (deleteStar (deleteStar G y Y) x X) {s(x, y)}
      ∀ v ∈ nbr H y ∪ Y ∪ (nbr H x \ {w}) ∪ X, (nbr H v).card % 2 = 1) :
    Lift (deleteEdges (deleteStar (deleteStar G y Y) x X) {s(x, y)}) G 1 := by
  let H := deleteEdges (deleteStar (deleteStar G y Y) x X) {s(x, y)}
  intro P0 hP0
  have hends0 : ∀ v ∈ nbr H y ∪ Y ∪ (nbr H x \ {w}) ∪ X, 0 < ends P0 v := fun v hv =>
    deg_odd_imp_ends_pos hP0 (hodd v hv)
  -- Step 1: `star` at `y` with `Y` (`|Y| = 2`, so `C1.length ≤ 1`).
  have hfreshY : FreshStar H y Y := ⟨hyY, fun z hz hH => hH.1.1.2 ⟨z, hz, rfl⟩⟩
  obtain ⟨R1, C1, hm1, hcom1, hlen1, hC1_le, hse1⟩ :=
    star hP0 hfreshY (fun v hv => hends0 v (mem_union_left _ (mem_union_left _ hv)))
  -- Extract path-only subgraph `F1` of `(R1, C1)`.
  let G1 := addStar H y Y
  let F1 := graphOfSym2 (· ∈ R1.flatMap steps)
  have hnd1_app := List.nodup_append.mp hm1.2.2.1
  have hdisj1 : ∀ e, e ∈ R1.flatMap steps → e ∉ C1.flatMap cycleSteps :=
    fun e heR heC => hnd1_app.2.2 e heR e heC rfl
  have hF1_edges : ∀ e, e ∈ F1.edgeSet ↔ e ∈ R1.flatMap steps := by
    intro e; rw [mem_edgeSet_graphOfSym2]
    refine ⟨fun h => h.2, fun heR => ⟨?_, heR⟩⟩
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    have hG1 : G1.Adj u v := (hm1.2.2.2 s(u, v)).mp (List.mem_append_left _ heR)
    rw [Sym2.mk_isDiag_iff]; exact hG1.ne
  have hF1_le : F1 ≤ G1 := fun u v hF =>
    (hm1.2.2.2 s(u, v)).mp (List.mem_append_left _ ((hF1_edges s(u, v)).mp hF))
  have hF1_pd : PathDecomposition F1 R1 :=
    ⟨fun p hp => ⟨(hm1.1 p hp).1, (hm1.1 p hp).2.1, fun e he =>
      (hF1_edges e).mpr (List.mem_flatMap.mpr ⟨p, hp, he⟩)⟩, ⟨hnd1_app.1, fun e => (hF1_edges e).symm⟩⟩
  have hR1_2 : ∀ p ∈ R1, 2 ≤ p.length := fun p hp => (hF1_pd.1 p hp).1
  have hG1_nadj_xy : ¬ G1.Adj x y := by
    rintro (hH | ⟨_, z, hzY, hEq⟩)
    · exact hH.2 rfl
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy.ne h1
      · exact hxY (h1 ▸ hzY)
  have hG1_nadj_X : ∀ z ∈ X, ¬ G1.Adj x z := by
    intro z hz hG1
    rcases hG1 with hH | ⟨_, u, huY, hEq⟩
    · exact hH.1.2 ⟨z, hz, rfl⟩
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy.ne h1
      · exact hxY (h1 ▸ huY)
  -- `Miss F1 R1 x ⊆ {w}`!
  have hMiss_sub : Miss F1 R1 x ⊆ {w} := by
    intro u hu
    obtain ⟨hu_nbr, hu0⟩ := mem_filter.mp hu
    have hu_G1 : G1.Adj x u := hF1_le ((mem_nbr F1).mp hu_nbr)
    have hu_H : H.Adj x u := by
      rcases hu_G1 with hH | ⟨_, z, hzY, hEq⟩
      · exact hH
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hxy.ne h1).elim
        · exact (hxY (h1 ▸ hzY)).elim
    by_contra huw
    rw [mem_singleton] at huw
    have hu_notY : u ∉ Y := fun huY => hno_xY_other u huY huw hu_H.1.1.1
    have huy : u ≠ y := fun h => hG1_nadj_xy (h ▸ hu_G1)
    have hpos0 := hends0 u (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨(mem_nbr H).mpr hu_H, by simp [huw]⟩)))
    have hbal := hse1 u
    simp only [hu_notY, huy, ite_false, add_zero] at hbal
    omega
  -- Every `z ∈ X` has `0 < ends R1 z`!
  have hX_ends : ∀ z ∈ X, 0 < ends R1 z := fun z hz => by
    have hz_notY : z ∉ Y := Finset.disjoint_left.mp hdisjXY hz
    have hzy : z ≠ y := fun h => hyX (h ▸ hz)
    have hpos0 := hends0 z (mem_union_right _ hz)
    have hbal := hse1 z
    simp only [hz_notY, hzy, ite_false, add_zero] at hbal
    omega
  -- Step 2: Run `traced_simultaneous_rotate` on `F1, R1` from canonical starts of `X`!
  let mkStart : ∀ z ∈ X, EndOcc R1 := fun z hz => canonOcc hR1_2 z (hX_ends z hz)
  let S : Finset (EndOcc R1) := X.attach.image fun z => mkStart z.1 z.2
  have hmk_inj : Set.InjOn (fun z : {z // z ∈ X} => mkStart z.1 z.2) (X.attach : Set {z // z ∈ X}) := by
    intro a _ b _ hEq
    dsimp only at hEq
    apply Subtype.ext
    calc a.1 = occVertex hR1_2 (mkStart a.1 a.2) := (occVertex_canonOcc hR1_2 a.1 (hX_ends a.1 a.2)).symm
      _ = occVertex hR1_2 (mkStart b.1 b.2) := by rw [hEq]
      _ = b.1 := occVertex_canonOcc hR1_2 b.1 (hX_ends b.1 b.2)
  have hS_card : S.card = 4 := by
    rw [Finset.card_image_of_injOn hmk_inj, Finset.card_attach, hX4]
  have hS_spec : ∀ s ∈ S, occVertex hR1_2 s ≠ x ∧ ¬ F1.Adj x (occVertex hR1_2 s) := by
    intro s hs
    obtain ⟨⟨z, hz⟩, _, rfl⟩ := mem_image.mp hs
    rw [occVertex_canonOcc]
    exact ⟨fun h => hxX (h ▸ hz), fun hF => hG1_nadj_X z hz (hF1_le hF)⟩
  obtain ⟨hblk_miss, hblk_inj, R2, C2, hR2valid, hC2valid, hlen2, hC2_le, hedge2, _⟩ :=
    traced_simultaneous_rotate hF1_pd x S hS_spec
  have hadd_sum : ∑ s ∈ S, ({s(x, occVertex hR1_2 s)} : Multiset (Sym2 V)) =
      ∑ z ∈ X, ({s(x, z)} : Multiset (Sym2 V)) := by
    rw [Finset.sum_image hmk_inj]
    have : ∑ z ∈ X.attach, ({s(x, occVertex hR1_2 (mkStart z.1 z.2))} : Multiset (Sym2 V)) =
        ∑ z ∈ X.attach, ({s(x, z.1)} : Multiset (Sym2 V)) :=
      Finset.sum_congr rfl fun z _ => by rw [occVertex_canonOcc]
    rw [this, Finset.sum_attach X (fun z => ({s(x, z)} : Multiset (Sym2 V)))]
  rw [hadd_sum] at hedge2
  let stepOcc : EndOcc R1 → Option (EndOcc R1) := fun o =>
    match predBefore x (orient R1 o) with
    | none => none
    | some u => if h : 0 < ends R1 u then some (canonOcc (fun p hp => (hF1_pd.1 p hp).1) u h) else none
  let lastOf : EndOcc R1 → EndOcc R1 := fun s =>
    (traceAux stepOcc (Fintype.card (EndOcc R1)) s).getLast
      (traceAux_ne_nil stepOcc (Fintype.card (EndOcc R1)) s)
  change (↑(R2.flatMap steps) : Multiset (Sym2 V)) + ↑(C2.flatMap cycleSteps) +
      ∑ s ∈ S, (match predBefore x (orient R1 (lastOf s)) with | some u => ({s(x, u)} : Multiset (Sym2 V)) | none => 0) =
      ↑(R1.flatMap steps) + ∑ z ∈ X, ({s(x, z)} : Multiset (Sym2 V)) at hedge2
  have hG2_eq : addEdges (addStar G1 x X) {s(x, y)} = G := by
    ext u v
    simp only [G1, H, addEdges, addStar, deleteEdges, deleteStar, Set.mem_singleton_iff]
    constructor
    · rintro ((((⟨⟨⟨hG, _⟩, _⟩, _⟩ | ⟨_, z, hzY, hEq⟩) | ⟨_, z, hzX, hEq⟩)) | ⟨_, hEq⟩)
      · exact hG
      · have hGyz : G.Adj y z := (mem_nbr G).mp (hY_sub hzY)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGyz; exact hGyz.symm
      · have hGxz : G.Adj x z := (mem_nbr G).mp (hX_sub hzX)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGxz; exact hGxz.symm
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
    · intro hG
      by_cases h1 : s(u, v) = s(x, y)
      · exact Or.inr ⟨hG.ne, h1⟩
      · by_cases h2 : ∃ z ∈ X, s(u, v) = s(x, z)
        · obtain ⟨z, hz, hEq⟩ := h2; exact Or.inl (Or.inr ⟨hG.ne, z, hz, hEq⟩)
        · by_cases h3 : ∃ z ∈ Y, s(u, v) = s(y, z)
          · obtain ⟨z, hz, hEq⟩ := h3; exact Or.inl (Or.inl (Or.inr ⟨hG.ne, z, hz, hEq⟩))
          · exact Or.inl (Or.inl (Or.inl ⟨⟨⟨hG, h3⟩, h2⟩, h1⟩))
  have hG1X_nadj_xy : ¬ (addStar G1 x X).Adj x y := by
    rintro (h1 | ⟨_, z, hzX, hEq⟩)
    · exact hG1_nadj_xy h1
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩
      · exact hyX hzX
      · exact hxy.ne h2.symm
  have hsumX_map : ∑ z ∈ X, ({s(x, z)} : Multiset (Sym2 V)) = X.val.map fun z => s(x, z) := by
    have hgen : ∀ J : Finset V, ∑ z ∈ J, ({s(x, z)} : Multiset (Sym2 V)) = J.val.map fun z => s(x, z) := fun J => by
      induction J using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.singleton_add]
    exact hgen X
  have hsumX_nd : (∑ z ∈ X, ({s(x, z)} : Multiset (Sym2 V))).Nodup := by
    rw [hsumX_map]
    refine Multiset.Nodup.map (fun a b hEq => ?_) X.nodup
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩; exact h; exact h2.trans h1
  have hsumX_mem : ∀ e, e ∈ (∑ z ∈ X, ({s(x, z)} : Multiset (Sym2 V))) ↔ ∃ z ∈ X, e = s(x, z) := by
    intro e; rw [hsumX_map, Multiset.mem_map]
    exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩⟩
  have hsumX_disj_G1 : ∀ e, e ∈ (∑ z ∈ X, ({s(x, z)} : Multiset (Sym2 V))) → e ∉ G1.edgeSet := by
    intro e he hG1
    obtain ⟨z, hz, rfl⟩ := (hsumX_mem e).mp he
    exact hG1_nadj_X z hz hG1
  -- Case split on whether any trace in `S` was blocked at `w`!
  by_cases hblk : ∃ s0 ∈ S, predBefore x (orient R1 (lastOf s0)) = some w
  · -- **Case B: Unique block at `w`!**
    obtain ⟨s0, hs0, hblk0⟩ := hblk
    have hrem_eq : (∑ s ∈ S, match predBefore x (orient R1 (lastOf s)) with
        | some u => ({s(x, u)} : Multiset (Sym2 V)) | none => 0) = {s(x, w)} := by
      rw [← Finset.add_sum_erase _ _ hs0, hblk0]
      have hzero : ∀ s ∈ S.erase s0,
          (match predBefore x (orient R1 (lastOf s)) with
            | some u => ({s(x, u)} : Multiset (Sym2 V)) | none => 0) = 0 := by
        intro s hs
        obtain ⟨hs_ne, hsS⟩ := mem_erase.mp hs
        cases hp : predBefore x (orient R1 (lastOf s)) with
        | none => rfl
        | some u =>
          have huw : u = w := mem_singleton.mp (hMiss_sub (hblk_miss s hsS u hp))
          subst huw
          exact (hs_ne (hblk_inj s hsS s0 hs0 u hp hblk0)).elim
      rw [Finset.sum_eq_zero hzero, add_zero]
    rw [hrem_eq] at hedge2
    -- `s(x, w) ∈ R1.flatMap steps`, hence `s(x, w) ∉ C1.flatMap cycleSteps`!
    have hxw_R1 : s(x, w) ∈ R1.flatMap steps := by
      have hst : s(w, x) ∈ steps (R1.get (lastOf s0).1) :=
        (mem_steps_orient_iff (lastOf s0) _).mp (predBefore_mem_steps hblk0)
      rw [Sym2.eq_swap]
      exact List.mem_flatMap.mpr ⟨R1.get (lastOf s0).1, List.get_mem R1 _, hst⟩
    -- Full multiset of `G` edges = `R2 + C2 + C1 + {s(x, w), s(x, y)}`!
    have hfull_bag : (↑(R2.flatMap steps) : Multiset (Sym2 V)) + cyclesBag C2 + cyclesBag C1 +
        ({s(x, w)} + {s(x, y)}) =
        ↑(R1.flatMap steps ++ C1.flatMap cycleSteps) + ∑ z ∈ X, ({s(x, z)} : Multiset (Sym2 V)) + {s(x, y)} := by
      simp only [cyclesBag, ← Multiset.coe_add]
      calc (↑(R2.flatMap steps) : Multiset (Sym2 V)) + ↑(C2.flatMap cycleSteps) + ↑(C1.flatMap cycleSteps) + ({s(x, w)} + {s(x, y)})
          = ((↑(R2.flatMap steps) : Multiset (Sym2 V)) + ↑(C2.flatMap cycleSteps) + {s(x, w)}) + ↑(C1.flatMap cycleSteps) + {s(x, y)} := by ac_rfl
        _ = ((↑(R1.flatMap steps) : Multiset (Sym2 V)) + ∑ z ∈ X, {s(x, z)}) + ↑(C1.flatMap cycleSteps) + {s(x, y)} := by rw [hedge2]
        _ = ((↑(R1.flatMap steps) : Multiset (Sym2 V)) + ↑(C1.flatMap cycleSteps)) + ∑ z ∈ X, {s(x, z)} + {s(x, y)} := by ac_rfl
    have hrhs_nd : (↑(R1.flatMap steps ++ C1.flatMap cycleSteps) +
        ∑ z ∈ X, ({s(x, z)} : Multiset (Sym2 V)) + ({s(x, y)} : Multiset (Sym2 V))).Nodup := by
      have h12 : (↑(R1.flatMap steps ++ C1.flatMap cycleSteps) +
          ∑ z ∈ X, ({s(x, z)} : Multiset (Sym2 V))).Nodup :=
        Multiset.nodup_add.mpr ⟨Multiset.coe_nodup.mpr hm1.2.2.1, hsumX_nd,
          Multiset.disjoint_left.mpr fun {e} he1 he2 =>
            hsumX_disj_G1 e he2 ((hm1.2.2.2 e).mp (Multiset.mem_coe.mp he1))⟩
      refine Multiset.nodup_add.mpr ⟨h12, Multiset.nodup_singleton _,
        Multiset.disjoint_left.mpr fun {e} he1 he2 => ?_⟩
      rw [Multiset.mem_singleton.mp he2] at he1
      rcases Multiset.mem_add.mp he1 with hG1e | hXe
      · exact hG1_nadj_xy ((hm1.2.2.2 s(x, y)).mp (Multiset.mem_coe.mp hG1e))
      · obtain ⟨z, hzX, hEq⟩ := (hsumX_mem s(x, y)).mp hXe
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩
        · exact hyX hzX
        · exact hxy.ne h2.symm
    have hlhs_nd : ((↑(R2.flatMap steps) : Multiset (Sym2 V)) + cyclesBag C2 + cyclesBag C1 +
        ({s(x, w)} + {s(x, y)})).Nodup := hfull_bag.symm ▸ hrhs_nd
    have hwx_ne : w ≠ x := hxw.ne.symm
    have hwy_ne : w ≠ y := hyw.ne.symm
    have hwxy_nd : ([w, x, y] : List V).Nodup := by simp [hwx_ne, hwy_ne, hxy.ne]
    -- Open `C1` (at most 1 cycle through `y`) onto `[w, x, y]`!
    have hopen1 : ∃ (p1 : List V) (ex1 : List (List V)),
        2 ≤ p1.length ∧ p1.Nodup ∧ x ∈ p1 ∧ p1.length ≤ 4 ∧
        ex1.length = C1.length ∧ (∀ q ∈ ex1, 2 ≤ q.length ∧ q.Nodup) ∧
        (↑(ex1.flatMap steps) : Multiset (Sym2 V)) + ↑(steps p1) =
          cyclesBag C1 + ({s(x, w)} + {s(x, y)}) := by
      cases C1 with
      | nil =>
        refine ⟨[w, x, y], [], by simp, hwxy_nd, by simp, by simp, rfl, fun _ h => by simp at h, ?_⟩
        simp [cyclesBag, steps_cons_cons, steps_singleton, Sym2.eq_swap (a := w) (b := x),
          ← Multiset.cons_coe, ← Multiset.singleton_add]
      | cons c1 tail =>
        cases tail with
        | cons _ _ => simp at hC1_le; omega
        | nil =>
          have hc1_valid := hm1.2.1 c1 List.mem_cons_self
          have hyc1 : y ∈ c1 := hcom1 c1 List.mem_cons_self
          have hxy_not_c1 : s(x, y) ∉ cycleSteps c1 := fun h =>
            hG1_nadj_xy ((hm1.2.2.2 s(x, y)).mp (List.mem_append_right _ (by simp [h])))
          have hsub_w : cycleNbrs c1 y ∩ ({w, x, y} : Finset V) ⊆ {w} := fun u hu => by
            obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
            simp only [mem_insert, mem_singleton] at hu2 ⊢
            rcases hu2 with rfl | rfl | rfl
            · rfl
            · exact (hxy_not_c1 (Sym2.eq_swap ▸ mem_cycleNbrs_iff.mp hu1)).elim
            · exact (not_mem_cycleNbrs_self_of_cycle hc1_valid.1 hc1_valid.2.1 hyc1 hu1).elim
          have hpos : 0 < (cycleNbrs c1 y \ ({w, x, y} : Finset V)).card := by
            have := Finset.card_sdiff_add_card_inter (cycleNbrs c1 y) ({w, x, y} : Finset V)
            have := card_cycleNbrs hc1_valid.1 hc1_valid.2.1 hyc1
            have := (card_le_card hsub_w).trans (by simp : ({w} : Finset V).card ≤ 1)
            omega
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          obtain ⟨hu_nbr, hu_out⟩ := mem_sdiff.mp hu
          have hu_not : u ∉ ([y, x, w] : List V) := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
            simp only [mem_insert, mem_singleton, not_or] at hu_out
            exact ⟨hu_out.2.2, hu_out.2.1, hu_out.1⟩
          obtain ⟨o1, ho1l, ho1nd, _, huyxw_nd, hbag1⟩ :=
            open_cycle_extend_head hc1_valid.1 hc1_valid.2.1
              (by simp [hxy.ne.symm, hwy_ne.symm, hwx_ne.symm]) (mem_cycleNbrs_iff.mp hu_nbr) hu_not
          refine ⟨[u, y, x, w], [o1], by simp, huyxw_nd, by simp, by simp, rfl,
            fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨ho1l, ho1nd⟩, ?_⟩
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, cyclesBag]
          rw [hbag1]
          simp only [steps_cons_cons, steps_singleton, ← Multiset.cons_coe, ← Multiset.singleton_add,
            Multiset.coe_nil, add_zero, Sym2.eq_swap (a := y) (b := x)]
          ac_rfl
    obtain ⟨p1, ex1, hp1l, hp1nd, hxp1, hp1_le4, hex1_len, hex1_valid, hbag1⟩ := hopen1
    -- Cover `bag p1 C2` using `GallaiShort.short` (since `p1.length ≤ 4` and `C2.length ≤ 2`)!
    have hbag_split : (↑(R2.flatMap steps) : Multiset (Sym2 V)) + ↑(ex1.flatMap steps) + bag p1 C2 =
        ↑(R1.flatMap steps ++ C1.flatMap cycleSteps) + ∑ z ∈ X, ({s(x, z)} : Multiset (Sym2 V)) + {s(x, y)} := by
      rw [bag, ← hfull_bag]
      calc ↑(R2.flatMap steps) + ↑(ex1.flatMap steps) + (↑(steps p1) + cyclesBag C2)
          = ↑(R2.flatMap steps) + cyclesBag C2 + (↑(ex1.flatMap steps) + ↑(steps p1)) := by ac_rfl
        _ = ↑(R2.flatMap steps) + cyclesBag C2 + (cyclesBag C1 + ({s(x, w)} + {s(x, y)})) := by rw [hbag1]
        _ = ↑(R2.flatMap steps) + cyclesBag C2 + cyclesBag C1 + ({s(x, w)} + {s(x, y)}) := by ac_rfl
    have hcov2 : PathCover (bag p1 C2) (C2.length + 1) := by
      by_cases hC2_0 : C2.length = 0
      · have hnil : C2 = [] := List.eq_nil_of_length_eq_zero hC2_0
        subst hnil
        refine ⟨[p1], by simp, fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hp1l, hp1nd⟩, ?_⟩
        simp [bag, cyclesBag]
      · have hC2_nd : (cyclesBag C2).Nodup := by
          have h1 := (Multiset.nodup_add.mp (Multiset.nodup_add.mp (Multiset.nodup_add.mp hlhs_nd).1).1).2.1
          exact h1
        have hbag2_nd : (bag p1 C2).Nodup := by
          rw [← hbag_split] at hrhs_nd
          exact (Multiset.nodup_add.mp hrhs_nd).2.1
        have hpatch2 : Patch p1 C2 :=
          ⟨fun h => by simp [h] at hp1l, hp1nd,
           ⟨fun c hc => ⟨(hC2valid c hc).1, (hC2valid c hc).2.1⟩, hC2_nd⟩, hbag2_nd⟩
        exact short hpatch2 hxp1 (fun c hc => (hC2valid c hc).2.2) (by omega) hp1_le4 (by omega)
    obtain ⟨Q, hQlen, hQvalid, hQbag⟩ := hcov2
    let P' := Q ++ ex1 ++ R2
    have hP'_bag : (↑(P'.flatMap steps) : Multiset (Sym2 V)) =
        ↑(R1.flatMap steps ++ C1.flatMap cycleSteps) + ∑ z ∈ X, ({s(x, z)} : Multiset (Sym2 V)) + {s(x, y)} := by
      rw [← hbag_split]
      simp only [P', List.flatMap_append, ← Multiset.coe_add, hQbag]
      ac_rfl
    have hP'_nd : (P'.flatMap steps).Nodup := Multiset.coe_nodup.mp (hP'_bag ▸ hrhs_nd)
    have hP'_acc : Accounts G (P'.flatMap steps) := by
      refine ⟨hP'_nd, fun e => ?_⟩
      rw [← hG2_eq]
      have hmem := iff_of_eq (congrArg (e ∈ ·) hP'_bag)
      simp only [Multiset.mem_coe, Multiset.mem_add, Multiset.mem_singleton, hm1.2.2.2, hsumX_mem] at hmem
      rw [hmem]
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      simp only [mem_edgeSet, addEdges, addStar, Set.mem_singleton_iff]
      constructor
      · rintro ((hG1 | ⟨z, hz, hEq⟩) | hEq)
        · exact Or.inl (Or.inl hG1)
        · have hGxz : G.Adj x z := (mem_nbr G).mp (hX_sub hz)
          exact Or.inl (Or.inr ⟨by rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGxz.ne; exact hGxz.ne.symm, z, hz, hEq⟩)
        · exact Or.inr ⟨by rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy.ne; exact hxy.ne.symm, hEq⟩
      · rintro ((hG1 | ⟨_, z, hz, hEq⟩) | ⟨_, hEq⟩)
        · exact Or.inl (Or.inl hG1)
        · exact Or.inl (Or.inr ⟨z, hz, hEq⟩)
        · exact Or.inr hEq
    refine ⟨P', ⟨fun q hq => ?_, hP'_acc⟩, by simp only [P', List.length_append, hex1_len]; omega⟩
    have hqv : 2 ≤ q.length ∧ q.Nodup := by
      rcases List.mem_append.mp hq with hQE | hR2
      · rcases List.mem_append.mp hQE with hQ | hE
        · exact hQvalid q hQ
        · exact hex1_valid q hE
      · exact hR2valid q hR2
    exact ⟨hqv.1, hqv.2, fun e he => (hP'_acc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩
  · -- **Case A: Zero blocked traces!**
    push Not at hblk
    have hrem_zero : (∑ s ∈ S, match predBefore x (orient R1 (lastOf s)) with
        | some u => ({s(x, u)} : Multiset (Sym2 V)) | none => 0) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      cases hp : predBefore x (orient R1 (lastOf s)) with
      | none => rfl
      | some u =>
        have huw : u = w := mem_singleton.mp (hMiss_sub (hblk_miss s hs u hp))
        exact (hblk s hs (huw ▸ hp)).elim
    rw [hrem_zero, add_zero] at hedge2
    have hbag_G1X : (↑(R2.flatMap steps ++ (C1 ++ C2).flatMap cycleSteps) : Multiset (Sym2 V)) =
        ↑(R1.flatMap steps ++ C1.flatMap cycleSteps) + ∑ z ∈ X, ({s(x, z)} : Multiset (Sym2 V)) := by
      simp only [List.flatMap_append, ← Multiset.coe_add]
      calc (↑(R2.flatMap steps) : Multiset (Sym2 V)) + (↑(C1.flatMap cycleSteps) + ↑(C2.flatMap cycleSteps))
          = ((↑(R2.flatMap steps) : Multiset (Sym2 V)) + ↑(C2.flatMap cycleSteps)) + ↑(C1.flatMap cycleSteps) := by ac_rfl
        _ = ((↑(R1.flatMap steps) : Multiset (Sym2 V)) + ∑ z ∈ X, {s(x, z)}) + ↑(C1.flatMap cycleSteps) := by rw [hedge2]
        _ = ((↑(R1.flatMap steps) : Multiset (Sym2 V)) + ↑(C1.flatMap cycleSteps)) + ∑ z ∈ X, {s(x, z)} := by ac_rfl
    have hnd_G1X : (R2.flatMap steps ++ (C1 ++ C2).flatMap cycleSteps).Nodup := by
      apply Multiset.coe_nodup.mp
      rw [hbag_G1X]
      exact Multiset.nodup_add.mpr ⟨Multiset.coe_nodup.mpr hm1.2.2.1, hsumX_nd,
        Multiset.disjoint_left.mpr fun {e} he1 he2 =>
          hsumX_disj_G1 e he2 ((hm1.2.2.2 e).mp (Multiset.mem_coe.mp he1))⟩
    have hacc_G1X : ∀ e, e ∈ R2.flatMap steps ++ (C1 ++ C2).flatMap cycleSteps ↔
        e ∈ (addStar G1 x X).edgeSet := by
      intro e
      have hmem := iff_of_eq (congrArg (e ∈ ·) hbag_G1X)
      simp only [Multiset.mem_coe, Multiset.mem_add, hm1.2.2.2, hsumX_mem] at hmem
      rw [hmem]
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      simp only [mem_edgeSet, addStar, addEdges]
      constructor
      · rintro (h1 | ⟨z, hz, hEq⟩)
        · exact Or.inl h1
        · have hGxz : G.Adj x z := (mem_nbr G).mp (hX_sub hz)
          exact Or.inr ⟨by rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hGxz.ne; exact hGxz.ne.symm, z, hz, hEq⟩
      · rintro (h1 | ⟨_, z, hz, hEq⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨z, hz, hEq⟩
    have hm2 : Mixed (addStar G1 x X) R2 (C1 ++ C2) := by
      refine ⟨fun q hq => ⟨(hR2valid q hq).1, (hR2valid q hq).2, fun e he =>
          (hacc_G1X e).mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, he⟩))⟩,
        fun c hc => ?_, hnd_G1X, hacc_G1X⟩
      rcases List.mem_append.mp hc with h1 | h2
      · exact ⟨(hm1.2.1 c h1).1, (hm1.2.1 c h1).2.1, fun e he =>
          (hacc_G1X e).mp (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, he⟩))⟩
      · exact ⟨(hC2valid c h2).1, (hC2valid c h2).2.1, fun e he =>
          (hacc_G1X e).mp (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, he⟩))⟩
    have hadd_yx : addEdges (addStar G1 x X) {s(y, x)} = G := by
      rw [show ({s(y, x)} : Set (Sym2 V)) = {s(x, y)} by simp [Sym2.eq_swap]]; exact hG2_eq
    obtain ⟨P', hP', hP'len⟩ := restore_pair_cycles hm2 hxy.ne.symm
      (fun h => hG1X_nadj_xy h.symm) hcom1 (fun c hc => (hC2valid c hc).2.2)
      (Or.inl ⟨by omega, by omega⟩)
    rw [hadd_yx] at hP'
    exact ⟨P', hP', by omega⟩

end DoubleStarAndSplit4

/-! ## Section 3: Auxiliary-Edge, Degree-4, Three-Centre Path, and Twin Restorations -/

section Deg4AndAuxRestorations

variable {V : Type*} [Fintype V]

/-- **`h = 4` Two-Leaf Core Restoration:**
    In an ambient graph `G` (typically after attaching 1 or 2 auxiliary leaves),
    deleting a 5-spoke star `xZ` and a vertex-disjoint edge `bw` (`¬ G.Adj x w`) has `Lift H G 0`
    whenever `H` makes `{x, b, w} ∪ Z ∪ nbr H x ∪ nbr H b` odd and the crossing condition `(F)`
    holds on `Z` with `b` excluded from the passing-neighbor bound `B`. -/
lemma restore_five_with_edge_core {G : SimpleGraph V} {x b w : V} {Z : Finset V}
    (hZ5 : Z.card = 5) (hxZ : x ∉ Z) (hZsub : Z ⊆ nbr G x)
    (hbw : G.Adj b w) (hbx : b ≠ x) (hwx : w ≠ x) (hbZ : b ∉ Z) (hwZ : w ∉ Z)
    (hno_xw : ¬ G.Adj x w)
    (hodd : let H := deleteEdges (deleteStar G x Z) {s(b, w)}
      (nbr H x).card % 2 = 1 ∧ (nbr H b).card % 2 = 1 ∧ (nbr H w).card % 2 = 1 ∧
      (∀ u ∈ nbr H b, (nbr H u).card % 2 = 1) ∧
      (∀ u ∈ nbr H x, (nbr H u).card % 2 = 1) ∧
      (∀ z ∈ Z, (nbr H z).card % 2 = 1))
    {B : V → Finset V}
    (hB_cover : ∀ z ∈ Z, ∀ u, (deleteStar G x Z).Adj z u → u ≠ b →
      ((nbr (deleteStar G x Z) u).card % 2 = 0 ∨ u ∈ Z) → u ∈ B z)
    (hcross : ∀ u1 u2 v1 v2 : V,
      u1 ∈ Z → u2 ∈ Z → v1 ∈ Z → v2 ∈ Z →
      u1 ≠ u2 → u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 → v1 ≠ v2 →
      ∃ a c : V,
        ((a ∈ ({u1, u2} : Finset V) ∧ c ∈ ({v1, v2} : Finset V)) ∨
         (a ∈ ({v1, v2} : Finset V) ∧ c ∈ ({u1, u2} : Finset V))) ∧
        (B a).card ≤ 3 + (if (deleteStar G x Z).Adj a c then 1 else 0) ∧
        (B c).card ≤ 2 + (if (deleteStar G x Z).Adj a c then 1 else 0)) :
    Lift (deleteEdges (deleteStar G x Z) {s(b, w)}) G 0 := by
  let F := deleteStar G x Z
  let H := deleteEdges F {s(b, w)}
  intro P0 hP0
  have hF_bw : F.Adj b w := by
    refine ⟨hbw, ?_⟩
    rintro ⟨z, _, hEq⟩
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hbx rfl; exact hwx rfl
  have hH_nadj_bw : ¬ H.Adj b w := fun h => h.2 rfl
  have hmiss_b0 : (Miss H P0 b).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu; obtain ⟨hnbr, h0⟩ := mem_filter.mp hu
    have := deg_odd_imp_ends_pos hP0 (hodd.2.2.2.1 u hnbr); omega
  have hw_pos0 : 0 < ends P0 w := deg_odd_imp_ends_pos hP0 hodd.2.2.1
  obtain ⟨P1, hP1, hP1len, htr1⟩ := add_edge_towards hP0 hbw.ne hH_nadj_bw (by change (Miss H P0 b).card < ends P0 w; omega)
  have hF_eq : addEdges H {s(b, w)} = F := addEdges_deleteEdge_eq hF_bw
  rw [hF_eq] at hP1
  have hb_ge2 : 2 ≤ ends P1 b := by
    have h0 := deg_odd_imp_ends_pos hP0 hodd.2.1
    have h1 := htr1 b; simp [hbw.ne] at h1; omega
  have hx_ge1 : 1 ≤ ends P1 x := by
    have h0 := deg_odd_imp_ends_pos hP0 hodd.1
    have h1 := htr1 x; simp [hwx.symm] at h1; omega
  have hfreshF : FreshStar F x Z := ⟨hxZ, fun z hz hF => hF.2 ⟨z, hz, rfl⟩⟩
  have hends1 : ∀ v ∈ nbr F x ∪ Z, 0 < ends P1 v := fun v hv => by
    have hvw : v ≠ w := by
      rcases mem_union.mp hv with hvF | hvZ
      · exact fun h => hno_xw (h ▸ ((mem_nbr F).mp hvF).1)
      · exact fun h => hwZ (h ▸ hvZ)
    have hpos0 : 0 < ends P0 v := by
      rcases mem_union.mp hv with hvF | hvZ
      · have hvH : H.Adj x v := ⟨(mem_nbr F).mp hvF, fun hEq => by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hbx h1.symm; exact hwx h1.symm⟩
        exact deg_odd_imp_ends_pos hP0 (hodd.2.2.2.2.1 v ((mem_nbr H).mpr hvH))
      · exact deg_odd_imp_ends_pos hP0 (hodd.2.2.2.2.2 v hvZ)
    have h1 := htr1 v; simp [hvw] at h1; omega
  have hB1 : ∀ z ∈ Z, ∀ u, F.Adj z u → (ends P1 u = 0 ∨ u ∈ Z) → u ∈ B z := by
    intro z hz u hzu hu
    have hub : u ≠ b := by
      rcases hu with h0 | huZ
      · exact fun h => by subst h; omega
      · exact fun h => hbZ (h ▸ huZ)
    refine hB_cover z hz u hzu hub ?_
    rcases hu with h0 | huZ
    · left
      have hm := mixed_degree_eq ((pathDecomposition_iff_mixed_nil F P1).mp hP1) u
      change (nbr F u).card % 2 = 0
      rw [h0] at hm; omega
    · exact Or.inr huZ
  obtain ⟨R, hR, hRlen⟩ := restore_five_crossing hP1 hfreshF hZ5 hx_ge1 hends1 hB1 hcross
  rw [addStar_deleteStar_eq hZsub] at hR
  exact ⟨R, hR, by omega⟩

/-- **Degree-4 `c ∈ {2, 3}` Core Restoration (`BOUND_9_14_PARTIAL.md` §"Two nonadjacent centres"):**
    In an ambient graph `G` (with `1` or `2` auxiliary leaves already attached),
    deleting `xZ` (`|Z| = 3`) and `zg` (`¬ G.Adj x g`) has `Lift H G 0` whenever
    `{x, z, g} ∪ Z ∪ nbr H x ∪ nbr H z` are odd in `H` and every leaf `a ∈ Z` eligible to go last
    (excluding optional `z0`) has at most `2` neighbors other than `{x, z}` that are even in `F` or in `Z`. -/
lemma restore_deg4_c23_core {G : SimpleGraph V} {x z g : V} {Z : Finset V}
    (hZ3 : Z.card = 3) (hxZ : x ∉ Z) (hZsub : Z ⊆ nbr G x)
    (hzg : G.Adj z g) (hzx : z ≠ x) (hgx : g ≠ x) (hzZ : z ∉ Z) (hgZ : g ∉ Z)
    (hno_xg : ¬ G.Adj x g)
    (hodd : let H := deleteEdges (deleteStar G x Z) {s(z, g)}
      (nbr H x).card % 2 = 1 ∧ (nbr H z).card % 2 = 1 ∧ (nbr H g).card % 2 = 1 ∧
      (∀ u ∈ nbr H z, (nbr H u).card % 2 = 1) ∧
      (∀ u ∈ nbr H x, (nbr H u).card % 2 = 1) ∧
      (∀ u ∈ Z, (nbr H u).card % 2 = 1))
    (z0 : Option V) (hz0_mem : ∀ u, z0 = some u → u ∈ Z)
    (hlast : ∀ a ∈ Z, (∀ u, z0 = some u → a ≠ u) →
      ((nbr G a).filter fun w => w ≠ x ∧ w ≠ z ∧
        ((nbr (deleteStar G x Z) w).card % 2 = 0 ∨ w ∈ Z)).card ≤ 2) :
    Lift (deleteEdges (deleteStar G x Z) {s(z, g)}) G 0 := by
  let F := deleteStar G x Z
  let H := deleteEdges F {s(z, g)}
  intro P0 hP0
  have hF_zg : F.Adj z g := by
    refine ⟨hzg, ?_⟩
    rintro ⟨u, _, hEq⟩
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hzx rfl; exact hgx rfl
  have hH_nadj_zg : ¬ H.Adj z g := fun h => h.2 rfl
  have hmiss_z0 : (Miss H P0 z).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu; obtain ⟨hnbr, h0⟩ := mem_filter.mp hu
    have := deg_odd_imp_ends_pos hP0 (hodd.2.2.2.1 u hnbr); omega
  have hg_pos0 : 0 < ends P0 g := deg_odd_imp_ends_pos hP0 hodd.2.2.1
  obtain ⟨P1, hP1, hP1len, htr1⟩ := add_edge_towards hP0 hzg.ne hH_nadj_zg (by change (Miss H P0 z).card < ends P0 g; omega)
  rw [addEdges_deleteEdge_eq hF_zg] at hP1
  have hz_ge2 : 2 ≤ ends P1 z := by
    have h0 := deg_odd_imp_ends_pos hP0 hodd.2.1
    have h1 := htr1 z; simp [hzg.ne] at h1; omega
  have hx_ge1 : 1 ≤ ends P1 x := by
    have h0 := deg_odd_imp_ends_pos hP0 hodd.1
    have h1 := htr1 x; simp [hgx.symm] at h1; omega
  have hfreshF : FreshStar F x Z := ⟨hxZ, fun u hu hF => hF.2 ⟨u, hu, rfl⟩⟩
  have hends1 : ∀ v ∈ Z ∪ nbr F x, 0 < ends P1 v := fun v hv => by
    have hvg : v ≠ g := by
      rcases mem_union.mp hv with hvZ | hvF
      · exact fun h => hgZ (h ▸ hvZ)
      · exact fun h => hno_xg (h ▸ ((mem_nbr F).mp hvF).1)
    have hpos0 : 0 < ends P0 v := by
      rcases mem_union.mp hv with hvZ | hvF
      · exact deg_odd_imp_ends_pos hP0 (hodd.2.2.2.2.2 v hvZ)
      · have hvH : H.Adj x v := ⟨(mem_nbr F).mp hvF, fun hEq => by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hzx h1.symm; exact hgx h1.symm⟩
        exact deg_odd_imp_ends_pos hP0 (hodd.2.2.2.2.1 v ((mem_nbr H).mpr hvH))
    have h1 := htr1 v; simp [hvg] at h1; omega
  obtain ⟨I, R1, hIsub, hIcard, hIz0, hR1, hR1len, hR1ends⟩ :=
    half_star hP1 hfreshF hends1 2 (by omega) z0 hz0_mem
  have hsdiff1 : (Z \ I).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub, hZ3, hIcard]
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hsdiff1
  obtain ⟨haZ, haI⟩ := mem_sdiff.mp (ha_eq ▸ mem_singleton_self a)
  have hax : a ≠ x := fun h => hxZ (h ▸ haZ)
  have haz_not0 : ∀ u, z0 = some u → a ≠ u := fun u hu h => haI (h ▸ hIz0 (by omega) u hu)
  have hR1x : 3 ≤ ends R1 x := by
    have h1 := hR1ends x; have hxI : x ∉ I := fun h => hxZ (hIsub h)
    simp only [hxI, ite_false, add_zero, ite_true] at h1; omega
  have hR1z : 2 ≤ ends R1 z := by
    have h1 := hR1ends z; have hzI : z ∉ I := fun h => hzZ (hIsub h)
    simp only [hzI, hzx, ite_false, add_zero] at h1; omega
  let F1 := addStar F x I
  have hnadj_ax : ¬ F1.Adj a x := by
    rintro (hF | ⟨_, u, huI, hEq⟩)
    · exact hfreshF.2 a haZ hF.symm
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hax h1; exact haI huI
  have hmiss_sub : Miss F1 R1 a ⊆ (nbr G a).filter fun w =>
      w ≠ x ∧ w ≠ z ∧ ((nbr F w).card % 2 = 0 ∨ w ∈ Z) := by
    intro w hw
    obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
    have haw1 : F1.Adj a w := (mem_nbr F1).mp hnbr
    have hwx : w ≠ x := fun h => hnadj_ax (h ▸ haw1)
    have hawF : F.Adj a w := by
      rcases haw1 with hF | ⟨_, u, huI, hEq⟩; exact hF
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩
      · exact (hax h1).elim
      · exact (haI huI).elim
    have hwz : w ≠ z := fun h => by subst h; omega
    refine mem_filter.mpr ⟨(mem_nbr G).mpr hawF.1, hwx, hwz, ?_⟩
    by_cases hwI : w ∈ I
    · exact Or.inr (hIsub hwI)
    · left
      have h1 := hR1ends w; simp only [hwI, hwx, ite_false, add_zero] at h1
      have hm := mixed_degree_eq ((pathDecomposition_iff_mixed_nil F P1).mp hP1) w
      omega
  have hmiss_le : (Miss F1 R1 a).card ≤ 2 :=
    (card_le_card hmiss_sub).trans (hlast a haZ haz_not0)
  obtain ⟨R2, hR2, hR2len, _⟩ := add_edge_towards hR1 hax hnadj_ax (by change (Miss F1 R1 a).card < ends R1 x; omega)
  have hZ_eq : insert a I = Z := by
    ext u; simp only [mem_insert]; constructor
    · rintro (rfl | hu); exact haZ; exact hIsub hu
    · intro hu; by_cases huI : u ∈ I; exact Or.inr huI
      exact Or.inl (mem_singleton.mp (ha_eq ▸ mem_sdiff.mpr ⟨hu, huI⟩))
  have hG_eq : addEdges F1 {s(a, x)} = G := by
    ext u v; simp only [F1, F, addEdges, addStar, deleteStar, deleteEdges, Set.mem_singleton_iff]
    constructor
    · rintro ((⟨hG, _⟩ | ⟨_, t, htI, hEq⟩) | ⟨_, hEq⟩)
      · exact hG
      · have := (mem_nbr G).mp (hZsub (hIsub htI))
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this; exact this.symm
      · have := (mem_nbr G).mp (hZsub haZ)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this.symm; exact this
    · intro hG
      by_cases h1 : s(u, v) = s(a, x)
      · exact Or.inr ⟨hG.ne, h1⟩
      · by_cases h2 : ∃ t ∈ I, s(u, v) = s(x, t)
        · obtain ⟨t, ht, hEq⟩ := h2; exact Or.inl (Or.inr ⟨hG.ne, t, ht, hEq⟩)
        · left; left; refine ⟨hG, ?_⟩
          rintro ⟨t, htZ, hEq⟩; rw [← hZ_eq] at htZ
          rcases mem_insert.mp htZ with rfl | htI
          · exact h1 (hEq.trans Sym2.eq_swap)
          · exact h2 ⟨t, htI, hEq⟩
  rw [hG_eq] at hR2
  exact ⟨R2, hR2, by omega⟩

/-- **Three-Centre Path Restoration (`BOUND_9_14_PARTIAL.md` §"A path on three centres"):**
    For an induced path `x - y - z` (`¬ G.Adj x z`) and pairwise disjoint leaf sets `X, Y, Z`
    of sizes `≤ 3` outside `{x, y, z}` with no cross-edges `(x, Z), (z, X), (y, X), (y, Z)`,
    deleting `xy, yz, xX, yY, zZ` has `Lift H G 1` whenever every vertex of
    `nbr H x ∪ nbr H y ∪ nbr H z ∪ X ∪ Y ∪ Z` is odd in `H`. -/
lemma restore_three_centre_path {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) (hno_xz : ¬ G.Adj x z)
    {X Y Z : Finset V} (hX3 : X.card ≤ 3) (hY3 : Y.card ≤ 3) (hZ3 : Z.card ≤ 3)
    (hXsub : X ⊆ nbr G x) (hYsub : Y ⊆ nbr G y) (hZsub : Z ⊆ nbr G z)
    (hX_out : x ∉ X ∧ y ∉ X ∧ z ∉ X)
    (hY_out : x ∉ Y ∧ y ∉ Y ∧ z ∉ Y)
    (hZ_out : x ∉ Z ∧ y ∉ Z ∧ z ∉ Z)
    (hdisjXY : Disjoint X Y) (hdisjXZ : Disjoint X Z) (hdisjYZ : Disjoint Y Z)
    (hno_xZ : ∀ u ∈ Z, ¬ G.Adj x u) (hno_zX : ∀ u ∈ X, ¬ G.Adj z u)
    (hno_yX : ∀ u ∈ X, ¬ G.Adj y u) (hno_yZ : ∀ u ∈ Z, ¬ G.Adj y u)
    (hodd : let H := deleteEdges (deleteStar (deleteStar (deleteStar G x X) z Z) y Y) {s(x, y), s(y, z)}
      ∀ v ∈ nbr H x ∪ nbr H y ∪ nbr H z ∪ X ∪ Y ∪ Z, (nbr H v).card % 2 = 1) :
    Lift (deleteEdges (deleteStar (deleteStar (deleteStar G x X) z Z) y Y) {s(x, y), s(y, z)}) G 1 := by
  let H := deleteEdges (deleteStar (deleteStar (deleteStar G x X) z Z) y Y) {s(x, y), s(y, z)}
  intro P0 hP0
  have hends0 : ∀ v ∈ nbr H x ∪ nbr H y ∪ nbr H z ∪ X ∪ Y ∪ Z, 0 < ends P0 v := fun v hv =>
    deg_odd_imp_ends_pos hP0 (hodd v hv)
  have hH_le_G : H ≤ G := fun _ _ h => h.1.1.1.1
  -- Step 1: `star` on `xX` -> `(R1, Cx)`, `Cx.length ≤ 1`.
  have hfreshX : FreshStar H x X := ⟨hX_out.1, fun u hu hH => hH.1.1.1.2 ⟨u, hu, rfl⟩⟩
  obtain ⟨R1, Cx, hm1, hcomX, hlen1, hCx_le, hse1⟩ :=
    star hP0 hfreshX (fun v hv => hends0 v (by
      rcases mem_union.mp hv with h1 | h2
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h1))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h2))))
  let G1 := addStar H x X
  have hG1_le_G : G1 ≤ G := fun u v h => by
    rcases h with hH | ⟨_, t, ht, hEq⟩; exact hH_le_G hH
    have := (mem_nbr G).mp (hXsub ht)
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this; exact this.symm
  -- Step 2: `star_on_pathPart` on `zZ` -> `(R2, Cz ++ Cx)`, `Cz.length ≤ 1`.
  have hfreshZ : FreshStar G1 z Z := by
    refine ⟨hZ_out.2.2, fun u hu hG1 => ?_⟩
    rcases hG1 with hH | ⟨_, t, ht, hEq⟩
    · exact hH.1.1.2 ⟨u, hu, rfl⟩
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxz h1.symm
      · exact hZ_out.1 (h2 ▸ hu)
  have hends1 : ∀ v ∈ nbr G1 z ∪ Z, 0 < ends R1 v := fun v hv => by
    have hvx : v ≠ x := by
      rcases mem_union.mp hv with hv1 | hvZ
      · exact fun h => hno_xz (h ▸ (hG1_le_G ((mem_nbr G1).mp hv1)).symm)
      · exact fun h => hZ_out.1 (h ▸ hvZ)
    have hvX : v ∉ X := by
      rcases mem_union.mp hv with hv1 | hvZ
      · exact fun h => hno_zX v h (hG1_le_G ((mem_nbr G1).mp hv1))
      · exact Finset.disjoint_right.mp hdisjXZ hvZ
    have hpos0 : 0 < ends P0 v := by
      apply hends0 v
      rcases mem_union.mp hv with hv1 | hvZ
      · rcases (mem_nbr G1).mp hv1 with hH | ⟨_, t, _, hEq⟩
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ ((mem_nbr H).mpr hH))))
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hxz h1.symm).elim
          · exact (hvx h2).elim
      · exact mem_union_right _ hvZ
    have hbal := hse1 v; simp only [hvX, hvx, ite_false, add_zero] at hbal; omega
  obtain ⟨R2, Cz, hm2, hcomZ, hlen2, hCz_le, hse2⟩ := star_on_pathPart hm1 hfreshZ hends1
  let G2 := addStar G1 z Z
  have hG2_le_G : G2 ≤ G := fun u v h => by
    rcases h with h1 | ⟨_, t, ht, hEq⟩; exact hG1_le_G h1
    have := (mem_nbr G).mp (hZsub ht)
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this; exact this.symm
  -- Step 3: `star_on_pathPart` on `yY` -> `(R3, Cy ++ (Cz ++ Cx))`, `Cy.length ≤ 1`.
  have hG2_nadj_xy : ¬ G2.Adj x y := by
    rintro ((hH | ⟨_, t, ht, hEq⟩) | ⟨_, t, ht, hEq⟩)
    · exact hH.2 (Set.mem_insert _ _)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hX_out.2.1 (h2 ▸ ht)
      · exact hxy.ne h2.symm
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxz h1
      · exact hyz.ne h2
  have hG2_nadj_yz : ¬ G2.Adj y z := by
    rintro ((hH | ⟨_, t, ht, hEq⟩) | ⟨_, t, ht, hEq⟩)
    · exact hH.2 (Set.mem_insert_of_mem _ rfl)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxy.ne h1.symm
      · exact hxz h2.symm
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hyz.ne h1
      · exact hZ_out.2.1 (h1 ▸ ht)
  have hfreshY : FreshStar G2 y Y := by
    refine ⟨hY_out.2.1, fun u hu hG2 => ?_⟩
    rcases hG2 with (hH | ⟨_, t, ht, hEq⟩) | ⟨_, t, ht, hEq⟩
    · exact hH.1.2 ⟨u, hu, rfl⟩
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxy.ne h1.symm
      · exact hY_out.1 (h2 ▸ hu)
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hyz.ne h1
      · exact hY_out.2.2 (h2 ▸ hu)
  have hends2 : ∀ v ∈ nbr G2 y ∪ Y, 0 < ends R2 v := fun v hv => by
    have hvx : v ≠ x := by
      rcases mem_union.mp hv with hv2 | hvY
      · exact fun h => hG2_nadj_xy (h ▸ ((mem_nbr G2).mp hv2).symm)
      · exact fun h => hY_out.1 (h ▸ hvY)
    have hvz : v ≠ z := by
      rcases mem_union.mp hv with hv2 | hvY
      · exact fun h => hG2_nadj_yz (h ▸ (mem_nbr G2).mp hv2)
      · exact fun h => hY_out.2.2 (h ▸ hvY)
    have hvX : v ∉ X := by
      rcases mem_union.mp hv with hv2 | hvY
      · exact fun h => hno_yX v h (hG2_le_G ((mem_nbr G2).mp hv2))
      · exact Finset.disjoint_right.mp hdisjXY hvY
    have hvZ : v ∉ Z := by
      rcases mem_union.mp hv with hv2 | hvY
      · exact fun h => hno_yZ v h (hG2_le_G ((mem_nbr G2).mp hv2))
      · exact Finset.disjoint_left.mp hdisjYZ hvY
    have hpos0 : 0 < ends P0 v := by
      apply hends0 v
      rcases mem_union.mp hv with hv2 | hvY
      · rcases (mem_nbr G2).mp hv2 with (hH | ⟨_, _, _, hEq⟩) | ⟨_, _, _, hEq⟩
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ ((mem_nbr H).mpr hH)))))
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hxy.ne h1.symm).elim
          · exact (hvx h2).elim
        · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hyz.ne h1).elim
          · exact (hvz h2).elim
      · exact mem_union_left _ (mem_union_right _ hvY)
    have hb1 := hse1 v; simp only [hvX, hvx, ite_false, add_zero] at hb1
    have hb2 := hse2 v; simp only [hvZ, hvz, ite_false, add_zero] at hb2
    omega
  obtain ⟨R3, Cy, hm3, hcomY, hlen3, hCy_le, _⟩ := star_on_pathPart hm2 hfreshY hends2
  let G3 := addStar G2 y Y
  have hG3_nadj_xy : ¬ G3.Adj x y := by
    rintro (h2 | ⟨_, t, ht, hEq⟩); exact hG2_nadj_xy h2
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxy.ne h1
    · exact hY_out.1 (h1 ▸ ht)
  have hG3_nadj_yz : ¬ G3.Adj y z := by
    rintro (h2 | ⟨_, t, ht, hEq⟩); exact hG2_nadj_yz h2
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hY_out.2.2 (h2 ▸ ht)
    · exact hyz.ne h2.symm
  have hG3_le_G : G3 ≤ G := fun u v h => by
    rcases h with h2 | ⟨_, t, ht, hEq⟩; exact hG2_le_G h2
    have := (mem_nbr G).mp (hYsub ht)
    rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this; exact this.symm
  have hadd_G3_eq : addEdges G3 {s(x, y), s(y, z)} = G := by
    ext u v
    simp only [G3, G2, G1, H, addEdges, addStar, deleteEdges, deleteStar,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (((((⟨⟨⟨⟨hG, _⟩, _⟩, _⟩, _⟩ | ⟨_, t, ht, hEq⟩) | ⟨_, t, ht, hEq⟩) | ⟨_, t, ht, hEq⟩)) | ⟨_, hEq | hEq⟩)
      · exact hG
      · have := (mem_nbr G).mp (hXsub ht); rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this; exact this.symm
      · have := (mem_nbr G).mp (hZsub ht); rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this; exact this.symm
      · have := (mem_nbr G).mp (hYsub ht); rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this; exact this.symm
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
      · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyz; exact hyz.symm
    · intro hG
      by_cases h1 : s(u, v) = s(x, y) ∨ s(u, v) = s(y, z)
      · exact Or.inr ⟨hG.ne, h1⟩
      · by_cases h2 : ∃ t ∈ Y, s(u, v) = s(y, t)
        · obtain ⟨t, ht, hEq⟩ := h2; exact Or.inl (Or.inr ⟨hG.ne, t, ht, hEq⟩)
        · by_cases h3 : ∃ t ∈ Z, s(u, v) = s(z, t)
          · obtain ⟨t, ht, hEq⟩ := h3; exact Or.inl (Or.inl (Or.inr ⟨hG.ne, t, ht, hEq⟩))
          · by_cases h4 : ∃ t ∈ X, s(u, v) = s(x, t)
            · obtain ⟨t, ht, hEq⟩ := h4; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hG.ne, t, ht, hEq⟩)))
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨⟨hG, h4⟩, h3⟩, h2⟩, h1⟩)))
  -- Step 4: Open `Cx` (≤ 1 cycle) onto `[x, y, z]`, then `Cz` (≤ 1 cycle) at the `z` end!
  have hxyz_nd : ([x, y, z] : List V).Nodup := by simp [hxy.ne, hxz, hyz.ne]
  have hcyc_in_G : ∀ c ∈ Cy ++ (Cz ++ Cx), ∀ e ∈ cycleSteps c, e ∈ G.edgeSet := fun c hc e he => by
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩; exact hG3_le_G ((hm3.2.1 c hc).2.2 _ he)
  have hopen_x : ∃ (px : List V) (exX : List (List V)),
      px.Nodup ∧ y ∈ px ∧ px.length = 3 + Cx.length ∧
      (px = [x, y, z] ∨ ∃ a, px = [a, x, y, z]) ∧
      exX.length = Cx.length ∧ (∀ q ∈ exX, 2 ≤ q.length ∧ q.Nodup) ∧
      (↑(exX.flatMap steps) : Multiset (Sym2 V)) + ↑(steps px) =
        {s(x, y)} + {s(y, z)} + cyclesBag Cx := by
    cases Cx with
    | nil =>
      refine ⟨[x, y, z], [], hxyz_nd, by simp, rfl, Or.inl rfl, rfl, fun _ h => by simp at h, ?_⟩
      simp [cyclesBag, steps_cons_cons, steps_singleton, ← Multiset.cons_coe, ← Multiset.singleton_add]
    | cons cx tail =>
      cases tail with
      | cons _ _ => simp at hCx_le; omega
      | nil =>
        have hcx_in : cx ∈ Cy ++ (Cz ++ [cx]) := by simp
        have hcx_v := hm3.2.1 cx hcx_in
        have hx_cx : x ∈ cx := hcomX cx List.mem_cons_self
        have hcard2 := card_cycleNbrs hcx_v.1 hcx_v.2.1 hx_cx
        obtain ⟨a, ha_nbr⟩ := Finset.card_pos.mp (by omega : 0 < (cycleNbrs cx x).card)
        have hxa_cx : s(x, a) ∈ cycleSteps cx := mem_cycleNbrs_iff.mp ha_nbr
        have hax : a ≠ x := fun h => not_mem_cycleNbrs_self_of_cycle hcx_v.1 hcx_v.2.1 hx_cx (h ▸ ha_nbr)
        have hay : a ≠ y := fun h => hG3_nadj_xy (h ▸ (hcx_v.2.2 _ hxa_cx))
        have haz : a ≠ z := fun h => hno_xz (h ▸ hcyc_in_G cx hcx_in _ hxa_cx)
        obtain ⟨ox, hoxl, hoxnd, _, haxyz_nd, hbagx⟩ :=
          open_cycle_extend_head hcx_v.1 hcx_v.2.1 hxyz_nd hxa_cx (by simp [hax, hay, haz])
        refine ⟨[a, x, y, z], [ox], haxyz_nd, by simp, rfl, Or.inr ⟨a, rfl⟩, rfl,
          fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hoxl, hoxnd⟩, ?_⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, cyclesBag]
        rw [hbagx]
        simp only [steps_cons_cons, steps_singleton, ← Multiset.cons_coe, ← Multiset.singleton_add,
          Multiset.coe_nil, add_zero]
  obtain ⟨px, exX, hpx_nd, hy_px, hpx_len, hpx_form, hexX_len, hexX_valid, hbagX⟩ := hopen_x
  have hopen_z : ∃ (pz : List V) (exZ : List (List V)),
      2 ≤ pz.length ∧ pz.Nodup ∧ y ∈ pz ∧ pz.length = 3 + Cx.length + Cz.length ∧
      (pz.length ≤ 4 ∨ ∃ a e, pz = [a, x, y, z, e]) ∧
      exZ.length = Cz.length ∧ (∀ q ∈ exZ, 2 ≤ q.length ∧ q.Nodup) ∧
      (↑(exZ.flatMap steps) : Multiset (Sym2 V)) + ↑(steps pz) =
        ↑(steps px) + cyclesBag Cz := by
    cases Cz with
    | nil =>
      refine ⟨px, [], by omega, hpx_nd, hy_px, by simp [hpx_len],
        Or.inl (by omega), rfl, fun _ h => by simp at h, by simp [cyclesBag]⟩
    | cons cz tail =>
      cases tail with
      | cons _ _ => simp at hCz_le; omega
      | nil =>
        have hcz_in : cz ∈ Cy ++ ([cz] ++ Cx) := by simp
        have hcz_v := hm3.2.1 cz hcz_in
        have hz_cz : z ∈ cz := hcomZ cz List.mem_cons_self
        have hcard2 := card_cycleNbrs hcz_v.1 hcz_v.2.1 hz_cz
        have he_ex : ∃ e ∈ cycleNbrs cz z, e ∉ px := by
          rcases hpx_form with hpx3 | ⟨a, hpx4⟩
          · obtain ⟨e, he_nbr⟩ := Finset.card_pos.mp (by omega : 0 < (cycleNbrs cz z).card)
            have hze : s(z, e) ∈ cycleSteps cz := mem_cycleNbrs_iff.mp he_nbr
            refine ⟨e, he_nbr, ?_⟩
            rw [hpx3]; simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
            exact ⟨fun h => hno_xz (h ▸ (hcyc_in_G cz hcz_in _ hze).symm),
              fun h => hG3_nadj_yz (h ▸ (hcz_v.2.2 _ hze).symm),
              fun h => not_mem_cycleNbrs_self_of_cycle hcz_v.1 hcz_v.2.1 hz_cz (h ▸ he_nbr)⟩
          · have hsub_a : cycleNbrs cz z ∩ ({a, x, y, z} : Finset V) ⊆ {a} := fun e he => by
              obtain ⟨h1, h2⟩ := mem_inter.mp he
              have hze := mem_cycleNbrs_iff.mp h1
              simp only [mem_insert, mem_singleton] at h2 ⊢
              rcases h2 with rfl | rfl | rfl | rfl
              · rfl
              · exact (hno_xz (hcyc_in_G cz hcz_in _ hze).symm).elim
              · exact (hG3_nadj_yz (hcz_v.2.2 _ hze).symm).elim
              · exact (not_mem_cycleNbrs_self_of_cycle hcz_v.1 hcz_v.2.1 hz_cz h1).elim
            have hpos : 0 < (cycleNbrs cz z \ ({a, x, y, z} : Finset V)).card := by
              have := Finset.card_sdiff_add_card_inter (cycleNbrs cz z) ({a, x, y, z} : Finset V)
              have := (card_le_card hsub_a).trans (by simp : ({a} : Finset V).card ≤ 1); omega
            obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
            obtain ⟨he1, he2⟩ := mem_sdiff.mp he
            exact ⟨e, he1, by rw [hpx4]; simpa using he2⟩
        obtain ⟨e, he_nbr, he_notpx⟩ := he_ex
        have hze : s(z, e) ∈ cycleSteps cz := mem_cycleNbrs_iff.mp he_nbr
        obtain ⟨o, hol, hond, _, _, hobag⟩ := open_cycle_at_edge hcz_v.1 hcz_v.2.1 hze
        let pz := px ++ [e]
        have hpz_nd : pz.Nodup := by
          refine List.nodup_append.mpr ⟨hpx_nd, List.nodup_singleton e, fun u hu v hv hEq => ?_⟩
          rw [List.mem_singleton.mp hv] at hEq; exact he_notpx (hEq ▸ hu)
        have hpz_steps : (↑(steps pz) : Multiset (Sym2 V)) = ↑(steps px) + {s(z, e)} := by
          rcases hpx_form with h3 | ⟨a, h4⟩
          · rw [show pz = px ++ [e] from rfl, h3]
            simp only [List.cons_append, List.nil_append, steps_cons_cons, steps_singleton,
              ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
            ac_rfl
          · rw [show pz = px ++ [e] from rfl, h4]
            simp only [List.cons_append, List.nil_append, steps_cons_cons, steps_singleton,
              ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
            ac_rfl
        refine ⟨pz, [o], by simp [pz]; omega, hpz_nd, List.mem_append_left _ hy_px,
          by simp [pz, hpx_len], ?_, rfl,
          fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨by have := hcz_v.1; omega, hond⟩, ?_⟩
        · rcases hpx_form with h3 | ⟨a, h4⟩
          · left; simp [pz, h3]
          · right; exact ⟨a, e, by simp [pz, h4]⟩
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, cyclesBag]
          rw [hpz_steps, hobag, ← Multiset.singleton_add]
          ac_rfl
  obtain ⟨pz, exZ, hpzl, hpz_nd, hy_pz, _, hpz_form, hexZ_len, hexZ_valid, hbagZ⟩ := hopen_z
  -- Step 5: Cover `bag pz Cy` via `GallaiShort.short` (len ≤ 4) or `strong_single5_mid_absent` (len = 5)!
  have hxy_notG3 : s(x, y) ∉ R3.flatMap steps ++ (Cy ++ (Cz ++ Cx)).flatMap cycleSteps := by
    rw [hm3.2.2.2]; exact hG3_nadj_xy
  have hyz_notG3 : s(y, z) ∉ R3.flatMap steps ++ (Cy ++ (Cz ++ Cx)).flatMap cycleSteps := by
    rw [hm3.2.2.2]; exact hG3_nadj_yz
  have hxy_ne_yz : s(x, y) ≠ s(y, z) := by
    intro hEq; rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxy.ne h1; exact hxz h1
  have hrhs_nd : (({s(x, y)} : Multiset (Sym2 V)) + {s(y, z)} +
      ↑(R3.flatMap steps ++ (Cy ++ (Cz ++ Cx)).flatMap cycleSteps)).Nodup := by
    have h1 : (s(x, y) :: s(y, z) :: (R3.flatMap steps ++ (Cy ++ (Cz ++ Cx)).flatMap cycleSteps)).Nodup :=
      List.nodup_cons.mpr ⟨fun h => by rcases List.mem_cons.mp h with hEq | hmem; exact hxy_ne_yz hEq; exact hxy_notG3 hmem,
        List.nodup_cons.mpr ⟨hyz_notG3, hm3.2.2.1⟩⟩
    simpa [← Multiset.cons_coe, ← Multiset.singleton_add, add_assoc] using Multiset.coe_nodup.mpr h1
  have hbag_all : (↑(R3.flatMap steps) : Multiset (Sym2 V)) + ↑(exX.flatMap steps) +
      ↑(exZ.flatMap steps) + bag pz Cy =
      {s(x, y)} + {s(y, z)} + ↑(R3.flatMap steps ++ (Cy ++ (Cz ++ Cx)).flatMap cycleSteps) := by
    rw [bag]
    simp only [List.flatMap_append, ← Multiset.coe_add, cyclesBag]
    calc (↑(R3.flatMap steps) : Multiset (Sym2 V)) + ↑(exX.flatMap steps) + ↑(exZ.flatMap steps) + (↑(steps pz) + ↑(Cy.flatMap cycleSteps))
        = (↑(R3.flatMap steps) : Multiset (Sym2 V)) + ↑(exX.flatMap steps) + (↑(exZ.flatMap steps) + ↑(steps pz)) + ↑(Cy.flatMap cycleSteps) := by ac_rfl
      _ = (↑(R3.flatMap steps) : Multiset (Sym2 V)) + ↑(exX.flatMap steps) + (↑(steps px) + ↑(Cz.flatMap cycleSteps)) + ↑(Cy.flatMap cycleSteps) := by rw [hbagZ]; rfl
      _ = (↑(R3.flatMap steps) : Multiset (Sym2 V)) + (↑(exX.flatMap steps) + ↑(steps px)) + ↑(Cz.flatMap cycleSteps) + ↑(Cy.flatMap cycleSteps) := by ac_rfl
      _ = (↑(R3.flatMap steps) : Multiset (Sym2 V)) + ({s(x, y)} + {s(y, z)} + ↑(Cx.flatMap cycleSteps)) + ↑(Cz.flatMap cycleSteps) + ↑(Cy.flatMap cycleSteps) := by rw [hbagX]; rfl
      _ = {s(x, y)} + {s(y, z)} + ((↑(R3.flatMap steps) : Multiset (Sym2 V)) + (↑(Cy.flatMap cycleSteps) + (↑(Cz.flatMap cycleSteps) + ↑(Cx.flatMap cycleSteps)))) := by ac_rfl
  have hcovY : PathCover (bag pz Cy) (Cy.length + 1) := by
    cases Cy with
    | nil =>
      refine ⟨[pz], by simp, fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hpzl, hpz_nd⟩, ?_⟩
      simp [bag, cyclesBag]
    | cons cy tail =>
      cases tail with
      | cons _ _ => simp at hCy_le; omega
      | nil =>
        have hcy_in : cy ∈ [cy] ++ (Cz ++ Cx) := by simp
        have hcy_v := hm3.2.1 cy hcy_in
        have hbag_nd : (bag pz [cy]).Nodup := by
          rw [← hbag_all] at hrhs_nd; exact (Multiset.nodup_add.mp hrhs_nd).2.1
        have hcy_nd : (cyclesBag [cy]).Nodup := by
          rw [bag] at hbag_nd; exact (Multiset.nodup_add.mp hbag_nd).2.1
        have hpatchY : Patch pz [cy] :=
          ⟨fun h => by simp [h] at hpzl, hpz_nd,
           ⟨fun c hc => by rw [List.mem_singleton.mp hc]; exact ⟨hcy_v.1, hcy_v.2.1⟩, hcy_nd⟩, hbag_nd⟩
        rcases hpz_form with hle4 | ⟨a, e, hpz5⟩
        · exact short hpatchY hy_pz hcomY (by simp) hle4 (by simp; omega)
        · subst hpz5
          have hno_xz_cy : s(x, z) ∉ cycleSteps cy := fun h => hno_xz (hcyc_in_G cy hcy_in _ h)
          exact strong_single5_mid_absent hpatchY (hcomY cy List.mem_cons_self) hno_xz_cy
  obtain ⟨Q, hQlen, hQvalid, hQbag⟩ := hcovY
  let P' := Q ++ exZ ++ exX ++ R3
  have hP'_bag : (↑(P'.flatMap steps) : Multiset (Sym2 V)) =
      {s(x, y)} + {s(y, z)} + ↑(R3.flatMap steps ++ (Cy ++ (Cz ++ Cx)).flatMap cycleSteps) := by
    rw [← hbag_all]
    simp only [P', List.flatMap_append, ← Multiset.coe_add, hQbag]
    ac_rfl
  have hP'_nd : (P'.flatMap steps).Nodup := Multiset.coe_nodup.mp (hP'_bag ▸ hrhs_nd)
  have hP'_acc : Accounts G (P'.flatMap steps) := by
    refine ⟨hP'_nd, fun e => ?_⟩
    rw [← hadd_G3_eq]
    have hmem := iff_of_eq (congrArg (e ∈ ·) hP'_bag)
    simp only [Multiset.mem_coe, Multiset.mem_add, Multiset.mem_singleton, hm3.2.2.2] at hmem
    rw [hmem]
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    simp only [mem_edgeSet, addEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((hEq | hEq) | h3)
      · exact Or.inr ⟨by rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy.ne; exact hxy.ne.symm, Or.inl hEq⟩
      · exact Or.inr ⟨by rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyz.ne; exact hyz.ne.symm, Or.inr hEq⟩
      · exact Or.inl h3
    · rintro (h3 | ⟨_, hEq | hEq⟩)
      · exact Or.inr h3
      · exact Or.inl (Or.inl hEq)
      · exact Or.inl (Or.inr hEq)
  refine ⟨P', ⟨fun q hq => ?_, hP'_acc⟩, by simp only [P', List.length_append, hexZ_len, hexX_len]; omega⟩
  have hqv : 2 ≤ q.length ∧ q.Nodup := by
    rcases List.mem_append.mp hq with hQZX | hR
    · rcases List.mem_append.mp hQZX with hQZ | hX
      · rcases List.mem_append.mp hQZ with hQ | hZ
        · exact hQvalid q hQ
        · exact hexZ_valid q hZ
      · exact hexX_valid q hX
    · exact ⟨(hm3.1 q hR).1, (hm3.1 q hR).2.1⟩
  exact ⟨hqv.1, hqv.2, fun e he => (hP'_acc.2 e).mp (List.mem_flatMap.mpr ⟨q, hq, he⟩)⟩

/-- **Degree-4 Twin-Neighborhood Restoration (`BOUND_9_14_PARTIAL.md` §"The remaining twin neighbourhoods"):**
    For adjacent `x, y` with disjoint 3-sets `X ⊆ nbr G x \ {y}`, `Y ⊆ nbr G y \ {x}`
    (`no (x, Y)` or `(y, X)` edges), deleting `xX, yY` (retaining `xy`) has `Lift H G 0`
    whenever `{x, y} ∪ nbr H x ∪ nbr H y ∪ X ∪ Y` are odd in `H` and every last-leaf pair
    `(a, b) ∈ X × Y` has at most 2 other potentially passing neighbors! -/
lemma restore_deg4_twin {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    {X Y : Finset V} (hX3 : X.card = 3) (hY3 : Y.card = 3)
    (hxX : x ∉ X) (hyX : y ∉ X) (hxY : x ∉ Y) (hyY : y ∉ Y) (hdisjXY : Disjoint X Y)
    (hXsub : X ⊆ nbr G x) (hYsub : Y ⊆ nbr G y)
    (hno_xY : ∀ u ∈ Y, ¬ G.Adj x u) (hno_yX : ∀ u ∈ X, ¬ G.Adj y u)
    (hodd : let H := deleteStar (deleteStar G y Y) x X
      (nbr H x).card % 2 = 1 ∧ (nbr H y).card % 2 = 1 ∧
      ∀ v ∈ nbr H x ∪ nbr H y ∪ X ∪ Y, (nbr H v).card % 2 = 1)
    (hdegX : let H := deleteStar (deleteStar G y Y) x X
      ∀ a ∈ X, ∀ b ∈ Y,
        ((nbr G a).filter fun w => w ≠ x ∧ w ≠ b ∧ ((nbr H w).card % 2 = 0 ∨ w ∈ X ∨ w ∈ Y)).card ≤ 2)
    (hdegY : let H := deleteStar (deleteStar G y Y) x X
      ∀ b ∈ Y, ∀ a ∈ X,
        ((nbr G b).filter fun w => w ≠ y ∧ w ≠ a ∧ ((nbr H w).card % 2 = 0 ∨ w ∈ X ∨ w ∈ Y)).card ≤ 2) :
    Lift (deleteStar (deleteStar G y Y) x X) G 0 := by
  let H := deleteStar (deleteStar G y Y) x X
  intro P0 hP0
  have hends0 : ∀ v ∈ nbr H x ∪ nbr H y ∪ X ∪ Y, 0 < ends P0 v := fun v hv =>
    deg_odd_imp_ends_pos hP0 (hodd.2.2 v hv)
  have hx0 : 0 < ends P0 x := deg_odd_imp_ends_pos hP0 hodd.1
  have hy0 : 0 < ends P0 y := deg_odd_imp_ends_pos hP0 hodd.2.1
  -- Step 1: `half_star` 2 spokes `Ix ⊆ X` towards `x`.
  have hfreshX : FreshStar H x X := ⟨hxX, fun u hu hH => hH.2 ⟨u, hu, rfl⟩⟩
  obtain ⟨Ix, R1, hIx_sub, hIx_c, _, hR1, hR1len, hR1ends⟩ :=
    half_star hP0 hfreshX (fun v hv => hends0 v (by
      rcases mem_union.mp hv with h1 | h2
      · exact mem_union_left _ (mem_union_right _ h1)
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h2)))) 2 (by omega) none (fun _ h => by cases h)
  let H1 := addStar H x Ix
  -- Step 2: `half_star` 2 spokes `Iy ⊆ Y` towards `y`.
  have hfreshY : FreshStar H1 y Y := by
    refine ⟨hyY, fun u hu h1 => ?_⟩
    rcases h1 with hH | ⟨_, t, _, hEq⟩
    · exact hH.1.2 ⟨u, hu, rfl⟩
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxy.ne h1.symm
      · exact hxY (h2 ▸ hu)
  have hends1 : ∀ v ∈ Y ∪ nbr H1 y, 0 < ends R1 v := fun v hv => by
    by_cases hvx' : v = x
    · subst hvx'; have := hR1ends v; have hnot : v ∉ Ix := fun h => hxX (hIx_sub h)
      simp only [hnot, ite_false, add_zero, ite_true] at this; omega
    · have hvIx : v ∉ Ix := by
        rcases mem_union.mp hv with hvY | hvn
        · exact fun h => Finset.disjoint_left.mp hdisjXY (hIx_sub h) hvY
        · intro h
          have hvG : G.Adj y v := by
            rcases (mem_nbr H1).mp hvn with hH | ⟨_, t, _, hEq⟩; exact hH.1.1
            rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (hxy.ne h1.symm).elim
            · exact (hvx' h2).elim
          exact hno_yX v (hIx_sub h) hvG
      have hpos0 : 0 < ends P0 v := by
        rcases mem_union.mp hv with hvY | hvn
        · exact hends0 v (mem_union_right _ hvY)
        · rcases (mem_nbr H1).mp hvn with hH | ⟨_, _, _, hEq⟩
          · exact hends0 v (mem_union_left _ (mem_union_left _ (mem_union_right _ ((mem_nbr H).mpr hH))))
          · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (hxy.ne h1.symm).elim
            · exact (hvx' h2).elim
      have h1 := hR1ends v; simp only [hvIx, hvx', ite_false, add_zero] at h1; omega
  obtain ⟨Iy, R2, hIy_sub, hIy_c, _, hR2, hR2len, hR2ends⟩ :=
    half_star hR1 hfreshY hends1 2 (by omega) none (fun _ h => by cases h)
  let H2 := addStar H1 y Iy
  -- Extract last leaves `a ∈ X \ Ix` and `b ∈ Y \ Iy`.
  have hXa1 : (X \ Ix).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIx_sub, hX3, hIx_c]
  have hYb1 : (Y \ Iy).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIy_sub, hY3, hIy_c]
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hXa1
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hYb1
  obtain ⟨haX, haIx⟩ := mem_sdiff.mp (ha_eq ▸ mem_singleton_self a)
  obtain ⟨hbY, hbIy⟩ := mem_sdiff.mp (hb_eq ▸ mem_singleton_self b)
  have hax : a ≠ x := fun h => hxX (h ▸ haX)
  have hay : a ≠ y := fun h => hyX (h ▸ haX)
  have hbx : b ≠ x := fun h => hxY (h ▸ hbY)
  have hby : b ≠ y := fun h => hyY (h ▸ hbY)
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisjXY haX (h ▸ hbY)
  have hR2x : 3 ≤ ends R2 x := by
    have h1 := hR1ends x; have h2 := hR2ends x
    have hxIx : x ∉ Ix := fun h => hxX (hIx_sub h)
    have hxIy : x ∉ Iy := fun h => hxY (hIy_sub h)
    simp only [hxIx, ite_false, add_zero, ite_true] at h1
    simp only [hxIy, hxy.ne, ite_false, add_zero] at h2; omega
  have hR2y : 3 ≤ ends R2 y := by
    have h1 := hR1ends y; have h2 := hR2ends y
    have hyIx : y ∉ Ix := fun h => hyX (hIx_sub h)
    have hyIy : y ∉ Iy := fun h => hyY (hIy_sub h)
    simp only [hyIx, hxy.ne.symm, ite_false, add_zero] at h1
    simp only [hyIy, ite_false, add_zero, ite_true] at h2; omega
  have hR2a : 1 ≤ ends R2 a := by
    have h0 := hends0 a (mem_union_left _ (mem_union_right _ haX))
    have h1 := hR1ends a; have h2 := hR2ends a
    have haIy : a ∉ Iy := fun h => Finset.disjoint_left.mp hdisjXY haX (hIy_sub h)
    simp only [haIx, hax, ite_false, add_zero] at h1
    simp only [haIy, hay, ite_false, add_zero] at h2; omega
  have hR2b : 1 ≤ ends R2 b := by
    have h0 := hends0 b (mem_union_right _ hbY)
    have h1 := hR1ends b; have h2 := hR2ends b
    have hbIx : b ∉ Ix := fun h => Finset.disjoint_right.mp hdisjXY hbY (hIx_sub h)
    simp only [hbIx, hbx, ite_false, add_zero] at h1
    simp only [hbIy, hby, ite_false, add_zero] at h2; omega
  -- Step 3: Add `s(a, x)` towards `a`!
  have hnadj_ax : ¬ H2.Adj a x := by
    rintro ((hH | ⟨_, t, ht, hEq⟩) | ⟨_, t, ht, hEq⟩)
    · exact hH.2 ⟨a, haX, Sym2.eq_swap⟩
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hax h1; exact haIx ht
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hay h1; exact hxy.ne h2
  have hH2_le_G : H2 ≤ G := fun u v h => by
    rcases h with (hH | ⟨_, t, ht, hEq⟩) | ⟨_, t, ht, hEq⟩
    · exact hH.1.1
    · have := (mem_nbr G).mp (hXsub (hIx_sub ht))
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this; exact this.symm
    · have := (mem_nbr G).mp (hYsub (hIy_sub ht))
      rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this; exact this.symm
  have hmiss_a : (Miss H2 R2 a).card ≤ 2 := by
    refine (card_le_card (t := (nbr G a).filter fun w =>
      w ≠ x ∧ w ≠ b ∧ ((nbr H w).card % 2 = 0 ∨ w ∈ X ∨ w ∈ Y)) ?_).trans (hdegX a haX b hbY)
    intro w hw
    obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
    have haw2 : H2.Adj a w := (mem_nbr H2).mp hnbr
    have hwx : w ≠ x := fun h => hnadj_ax (h ▸ haw2)
    have hwb : w ≠ b := fun h => by subst h; omega
    have hwy : w ≠ y := fun h => hno_yX a haX (h ▸ (hH2_le_G haw2).symm)
    refine mem_filter.mpr ⟨(mem_nbr G).mpr (hH2_le_G haw2), hwx, hwb, ?_⟩
    by_cases hwIx : w ∈ Ix
    · exact Or.inr (Or.inl (hIx_sub hwIx))
    · by_cases hwIy : w ∈ Iy
      · exact Or.inr (Or.inr (hIy_sub hwIy))
      · left
        have h1 := hR1ends w; simp only [hwIx, hwx, ite_false, add_zero] at h1
        have h2 := hR2ends w; simp only [hwIy, hwy, ite_false, add_zero] at h2
        have hm := mixed_degree_eq ((pathDecomposition_iff_mixed_nil H P0).mp hP0) w
        omega
  obtain ⟨R3, hR3, hR3len, htr3⟩ := add_edge_towards hR2 hax hnadj_ax (by change (Miss H2 R2 a).card < ends R2 x; omega)
  let H3 := addEdges H2 {s(a, x)}
  have hR3a : 2 ≤ ends R3 a := by have := htr3 a; simp [hax] at this; omega
  have hR3y : 3 ≤ ends R3 y := by have := htr3 y; simp [hay.symm, hxy.ne.symm] at this; omega
  -- Step 4: Add `s(b, y)` towards `b`!
  have hnadj_by : ¬ H3.Adj b y := by
    rintro (((hH | ⟨_, t, ht, hEq⟩) | ⟨_, t, ht, hEq⟩) | ⟨_, hEq⟩)
    · exact hH.1.2 ⟨b, hbY, Sym2.eq_swap⟩
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hbx h1; exact hxy.ne h2.symm
    · rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨rfl, _⟩; exact hby h1; exact hbIy ht
    · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1.symm; exact hay h2.symm
  have hH3_le_G : H3 ≤ G := fun u v h => by
    rcases h with h2 | ⟨_, hEq⟩; exact hH2_le_G h2
    have := (mem_nbr G).mp (hXsub haX)
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this.symm; exact this
  have hmiss_b : (Miss H3 R3 b).card ≤ 2 := by
    refine (card_le_card (t := (nbr G b).filter fun w =>
      w ≠ y ∧ w ≠ a ∧ ((nbr H w).card % 2 = 0 ∨ w ∈ X ∨ w ∈ Y)) ?_).trans (hdegY b hbY a haX)
    intro w hw
    obtain ⟨hnbr, h0⟩ := mem_filter.mp hw
    have hbw3 : H3.Adj b w := (mem_nbr H3).mp hnbr
    have hwy : w ≠ y := fun h => hnadj_by (h ▸ hbw3)
    have hwa : w ≠ a := fun h => by subst h; omega
    have hwx : w ≠ x := fun h => hno_xY b hbY (h ▸ (hH3_le_G hbw3).symm)
    refine mem_filter.mpr ⟨(mem_nbr G).mpr (hH3_le_G hbw3), hwy, hwa, ?_⟩
    by_cases hwIx : w ∈ Ix
    · exact Or.inr (Or.inl (hIx_sub hwIx))
    · by_cases hwIy : w ∈ Iy
      · exact Or.inr (Or.inr (hIy_sub hwIy))
      · left
        have h3 := htr3 w; simp only [hwx, hwa, ite_false, add_zero] at h3
        have h2 := hR2ends w; simp only [hwIy, hwy, ite_false, add_zero] at h2
        have h1 := hR1ends w; simp only [hwIx, hwx, ite_false, add_zero] at h1
        have hm := mixed_degree_eq ((pathDecomposition_iff_mixed_nil H P0).mp hP0) w
        omega
  obtain ⟨R4, hR4, hR4len, _⟩ := add_edge_towards hR3 hby hnadj_by (by change (Miss H3 R3 b).card < ends R3 y; omega)
  have hX_eq : insert a Ix = X := by
    ext u; simp only [mem_insert]; constructor
    · rintro (rfl | hu); exact haX; exact hIx_sub hu
    · intro hu; by_cases h : u ∈ Ix; exact Or.inr h
      exact Or.inl (mem_singleton.mp (ha_eq ▸ mem_sdiff.mpr ⟨hu, h⟩))
  have hY_eq : insert b Iy = Y := by
    ext u; simp only [mem_insert]; constructor
    · rintro (rfl | hu); exact hbY; exact hIy_sub hu
    · intro hu; by_cases h : u ∈ Iy; exact Or.inr h
      exact Or.inl (mem_singleton.mp (hb_eq ▸ mem_sdiff.mpr ⟨hu, h⟩))
  have hG_eq : addEdges H3 {s(b, y)} = G := by
    ext u v
    simp only [H3, H2, H1, H, addEdges, addStar, deleteStar, deleteEdges, Set.mem_singleton_iff]
    constructor
    · rintro ((((⟨⟨hG, _⟩, _⟩ | ⟨_, t, ht, hEq⟩) | ⟨_, t, ht, hEq⟩) | ⟨_, hEq⟩) | ⟨_, hEq⟩)
      · exact hG
      · have := (mem_nbr G).mp (hXsub (hIx_sub ht))
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this; exact this.symm
      · have := (mem_nbr G).mp (hYsub (hIy_sub ht))
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this; exact this.symm
      · have := (mem_nbr G).mp (hXsub haX)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this.symm; exact this
      · have := (mem_nbr G).mp (hYsub hbY)
        rw [Sym2.eq_iff] at hEq; rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact this.symm; exact this
    · intro hG
      by_cases h1 : s(u, v) = s(b, y)
      · exact Or.inr ⟨hG.ne, h1⟩
      · by_cases h2 : s(u, v) = s(a, x)
        · exact Or.inl (Or.inr ⟨hG.ne, h2⟩)
        · by_cases h3 : ∃ t ∈ Iy, s(u, v) = s(y, t)
          · obtain ⟨t, ht, hEq⟩ := h3; exact Or.inl (Or.inl (Or.inr ⟨hG.ne, t, ht, hEq⟩))
          · by_cases h4 : ∃ t ∈ Ix, s(u, v) = s(x, t)
            · obtain ⟨t, ht, hEq⟩ := h4; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hG.ne, t, ht, hEq⟩)))
            · left; left; left; left; refine ⟨⟨hG, ?_⟩, ?_⟩
              · rintro ⟨t, htY, hEq⟩
                rw [← hY_eq] at htY; rcases mem_insert.mp htY with rfl | htIy
                · exact h1 (hEq.trans Sym2.eq_swap)
                · exact h3 ⟨t, htIy, hEq⟩
              · rintro ⟨t, htX, hEq⟩
                rw [← hX_eq] at htX; rcases mem_insert.mp htX with rfl | htIx
                · exact h2 (hEq.trans Sym2.eq_swap)
                · exact h4 ⟨t, htIx, hEq⟩
  rw [hG_eq] at hR4
  exact ⟨R4, hR4, by omega⟩

end Deg4AndAuxRestorations

/-! ## Section 4: Pure `J = G[E]` Structural Dichotomies (`six_degree_or_K7`, `five_degree_or_K6`, `four_degree_impossible`) -/

section StructuralDichotomies

variable {V : Type*} [Fintype V]

/-- `S` is an isolated `K_m` component of `J = G[E]`: all `m` vertices are positive even,
    pairwise adjacent, and have no even neighbors outside `S`. -/
def IsEvenCliqueComp (G : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  S.card = m ∧ ∀ x ∈ S, x ∈ evenActive G ∧ insert x (evenNbr G x) = S ∧
    ∀ y ∈ S, x ≠ y → G.Adj x y

/-- R9 double-star pair: adjacent positive even vertices `x, y` with `D(p, q - c) ≥ 8`. -/
def R9Pair (G : SimpleGraph V) (x y : V) : Prop :=
  x ∈ evenActive G ∧ y ∈ evenActive G ∧ G.Adj x y ∧
  let p := (evenNbr G x).card
  let q := (evenNbr G y).card
  let c := (evenNbr G x ∩ evenNbr G y).card
  8 ≤ p + (q - c) - 2 + p % 2 + (q - c) % 2

/-- Crossing-pair test `(F)` for a 5-leaf set `Z` and passing-neighbor bound `B`. -/
def CrossingTest (G : SimpleGraph V) (Z : Finset V) (B : V → Finset V) : Prop :=
  ∀ u1 u2 v1 v2 : V,
    u1 ∈ Z → u2 ∈ Z → v1 ∈ Z → v2 ∈ Z →
    u1 ≠ u2 → u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 → v1 ≠ v2 →
    ∃ a b : V,
      ((a ∈ ({u1, u2} : Finset V) ∧ b ∈ ({v1, v2} : Finset V)) ∨
       (a ∈ ({v1, v2} : Finset V) ∧ b ∈ ({u1, u2} : Finset V))) ∧
      (B a).card ≤ 3 + (if G.Adj a b then 1 else 0) ∧
      (B b).card ≤ 2 + (if G.Adj a b then 1 else 0)

/-- `h = 4` two-leaf reduction configuration (`BOUND_9_14_PARTIAL.md` L602-606). -/
def H4TwoLeafConfig (G : SimpleGraph V) : Prop :=
  ∃ (x b w : V) (L : Finset V),
    x ∈ evenActive G ∧ (evenNbr G x).card = 5 ∧
    b ∈ evenActive G ∧ w ∈ evenActive G ∧ G.Adj b w ∧
    b ∉ insert x (evenNbr G x) ∧ w ∉ insert x (evenNbr G x) ∧
    1 ≤ L.card ∧ L.card ≤ 2 ∧
    (∀ f ∈ L, f ∈ evenActive G ∧ f ∉ insert x (evenNbr G x) ∧ f ≠ b ∧ f ≠ w) ∧
    (∀ u ∈ evenNbr G b, u ∈ evenNbr G x ∨ u = w ∨ u ∈ L) ∧
    CrossingTest G (evenNbr G x) (fun z => (((evenNbr G z).erase x).erase b) \ L)

/-- `R10` residual-Triple configuration at a `k = 4` even vertex. -/
def R10Config (G : SimpleGraph V) : Prop :=
  ∃ x ∈ evenActive G, (evenNbr G x).card = 4 ∧
    ∃ f ∈ evenNbr G x,
      2 ≤ (((evenNbr G x).erase f).filter fun z => ((evenNbr G z).erase f).card ≤ 3).card

/-- Nonadjacent `k = 4` centres with `2` or `3` common even neighbors. -/
def Deg4C23Config (G : SimpleGraph V) : Prop :=
  ∃ x z : V,
    x ∈ evenActive G ∧ z ∈ evenActive G ∧ x ≠ z ∧ ¬ G.Adj x z ∧
    (evenNbr G x).card = 4 ∧ (evenNbr G z).card = 4 ∧
    ((evenNbr G x ∩ evenNbr G z).card = 2 ∨ (evenNbr G x ∩ evenNbr G z).card = 3)

/-- Induced 3-centre path `x - y - z` of `k = 4` vertices with `A_x ∩ A_z = {y}` and small side overlaps. -/
def Deg4ThreeCentreConfig (G : SimpleGraph V) : Prop :=
  ∃ x y z : V,
    x ∈ evenActive G ∧ y ∈ evenActive G ∧ z ∈ evenActive G ∧
    (evenNbr G x).card = 4 ∧ (evenNbr G y).card = 4 ∧ (evenNbr G z).card = 4 ∧
    G.Adj x y ∧ G.Adj y z ∧ x ≠ z ∧ ¬ G.Adj x z ∧
    evenNbr G x ∩ evenNbr G z = {y} ∧
    (evenNbr G x ∩ evenNbr G y).card ≤ 1 ∧
    (evenNbr G z ∩ evenNbr G y).card ≤ 1

/-- Adjacent `k = 4` twin-neighborhood configuration (`BOUND_9_14_PARTIAL.md` L655-657). -/
def Deg4TwinConfig (G : SimpleGraph V) : Prop :=
  ∃ x y : V,
    x ∈ evenActive G ∧ y ∈ evenActive G ∧ G.Adj x y ∧
    (evenNbr G x).card = 4 ∧ (evenNbr G y).card = 4 ∧
    Disjoint ((evenNbr G x).erase y) ((evenNbr G y).erase x) ∧
    (∀ a ∈ (evenNbr G x).erase y, (evenNbr G a).card = 4 → (evenNbr G y).erase x ⊆ evenNbr G a) ∧
    (∀ b ∈ (evenNbr G y).erase x, (evenNbr G b).card = 4 → (evenNbr G x).erase y ⊆ evenNbr G b)

private lemma evenNbr_not_mem_self {G : SimpleGraph V} (v : V) : v ∉ evenNbr G v :=
  fun h => (mem_evenNbr_iff_bs.mp h).1.ne rfl

private lemma evenNbr_symm {G : SimpleGraph V} {u v : V}
    (hu : u ∈ evenActive G) (hv : v ∈ evenNbr G u) : u ∈ evenNbr G v :=
  mem_evenNbr_iff_bs.mpr ⟨(mem_evenNbr_iff_bs.mp hv).1.symm, hu⟩

private lemma card_filter_adj_eq_inter {G : SimpleGraph V} {Z : Finset V}
    (hZ : ∀ w ∈ Z, w ∈ evenActive G) (v : V) :
    (Z.filter fun w => G.Adj v w) = Z ∩ evenNbr G v := by
  ext w; simp only [mem_filter, mem_inter, mem_evenNbr_iff_bs]
  exact ⟨fun ⟨hwZ, hadj⟩ => ⟨hwZ, hadj, hZ w hwZ⟩, fun ⟨hwZ, hadj, _⟩ => ⟨hwZ, hadj⟩⟩

private lemma inter_card_ge_of_noR9 {G : SimpleGraph V}
    (hnoR9 : ∀ u v, ¬ R9Pair G u v) {x y : V}
    (hx : x ∈ evenActive G) (hy : y ∈ evenActive G) (hxy : G.Adj x y) :
    ((evenNbr G x).card = 6 → (evenNbr G y).card = 6 → 4 ≤ (evenNbr G x ∩ evenNbr G y).card) ∧
    ((evenNbr G x).card = 6 → (evenNbr G y).card = 5 → 4 ≤ (evenNbr G x ∩ evenNbr G y).card) ∧
    ((evenNbr G x).card = 6 → (evenNbr G y).card = 4 → 2 ≤ (evenNbr G x ∩ evenNbr G y).card) ∧
    ((evenNbr G x).card = 5 → (evenNbr G y).card = 5 → 3 ≤ (evenNbr G x ∩ evenNbr G y).card) ∧
    ((evenNbr G x).card = 5 → (evenNbr G y).card = 4 → 2 ≤ (evenNbr G x ∩ evenNbr G y).card) ∧
    ((evenNbr G x).card = 5 → (evenNbr G y).card = 3 → 1 ≤ (evenNbr G x ∩ evenNbr G y).card) := by
  have h1 := hnoR9 x y; have h2 := hnoR9 y x
  simp only [R9Pair, hx, hy, hxy, hxy.symm, true_and, not_le] at h1 h2
  rw [Finset.inter_comm] at h2
  refine ⟨fun h6x h6y => by rw [h6x, h6y] at h1; omega,
          fun h6x h5y => by rw [h6x, h5y] at h2; omega,
          fun h6x h4y => by rw [h6x, h4y] at h2; omega,
          fun h5x h5y => by rw [h5x, h5y] at h1; omega,
          fun h5x h4y => by rw [h5x, h4y] at h1; omega,
          fun h5x h3y => by rw [h5x, h3y] at h1; omega⟩

/-- **Six-Degree Structural Dichotomy (`BOUND_9_14_PARTIAL.md` §"Six even neighbours"):**
    If `Δ(J) ≤ 6` and none of `R9`, `Split-4`, or `1-leaf (F)` at a `k = 6` vertex applies,
    then every `k = 6` vertex `x` belongs to an isolated `K_7` component of `J`. -/
theorem six_degree_or_K7 {G : SimpleGraph V}
    (hmax6 : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 6)
    (hnoR9 : ∀ u v, ¬ R9Pair G u v)
    (hnoSplit4 : ∀ u v, u ∈ evenActive G → v ∈ evenActive G → G.Adj u v →
      (evenNbr G u).card = 6 → (evenNbr G v).card = 6 → (evenNbr G u ∩ evenNbr G v).card ≠ 4)
    (hno1Leaf6 : ∀ u ∈ evenActive G, (evenNbr G u).card = 6 → ∀ f ∈ evenNbr G u,
      ¬ CrossingTest G ((evenNbr G u).erase f) (fun z => ((evenNbr G z).erase u).erase f))
    {x : V} (hx : x ∈ evenActive G) (hx6 : (evenNbr G x).card = 6) :
    IsEvenCliqueComp G (insert x (evenNbr G x)) 7 := by
  let S := insert x (evenNbr G x)
  have hS7 : S.card = 7 := by rw [card_insert_of_notMem (evenNbr_not_mem_self x), hx6]
  have hS_ev : ∀ v ∈ S, v ∈ evenActive G := fun v hv => by
    rcases mem_insert.mp hv with rfl | hvA; exact hx; exact (mem_evenNbr_iff_bs.mp hvA).2
  -- Key property: any adjacent `6` to `x` has identical closed even neighborhood `S`!
  have h6_closed : ∀ y ∈ evenNbr G x, (evenNbr G y).card = 6 → insert y (evenNbr G y) = S := by
    intro y hy h6y
    obtain ⟨hxy, hyE⟩ := mem_evenNbr_iff_bs.mp hy
    have hge4 := (inter_card_ge_of_noR9 hnoR9 hx hyE hxy).1 hx6 h6y
    have hne4 := hnoSplit4 x y hx hyE hxy hx6 h6y
    have hle5 : (evenNbr G x ∩ evenNbr G y).card ≤ 5 := by
      have hsub : evenNbr G x ∩ evenNbr G y ⊆ (evenNbr G x).erase y := fun w hw =>
        mem_erase.mpr ⟨fun h => evenNbr_not_mem_self y (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hy, hx6])
    have heq5 : (evenNbr G x ∩ evenNbr G y).card = 5 := by omega
    have hsub_y : evenNbr G x ∩ evenNbr G y ⊆ (evenNbr G y).erase x := fun w hw =>
      mem_erase.mpr ⟨fun h => evenNbr_not_mem_self x (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩
    have hx_in_y : x ∈ evenNbr G y := evenNbr_symm hx hy
    have heq_y : evenNbr G x ∩ evenNbr G y = (evenNbr G y).erase x :=
      Finset.eq_of_subset_of_card_le hsub_y (by rw [card_erase_of_mem hx_in_y, h6y, heq5])
    have hsub_x : evenNbr G x ∩ evenNbr G y ⊆ (evenNbr G x).erase y := fun w hw =>
      mem_erase.mpr ⟨fun h => evenNbr_not_mem_self y (h ▸ (mem_inter.mp hw).2), (mem_inter.mp hw).1⟩
    have heq_x : evenNbr G x ∩ evenNbr G y = (evenNbr G x).erase y :=
      Finset.eq_of_subset_of_card_le hsub_x (by rw [card_erase_of_mem hy, hx6, heq5])
    ext w; simp only [S, mem_insert]
    by_cases hwx : w = x
    · subst hwx; simp [hx_in_y]
    · by_cases hwy : w = y
      · subst hwy; simp [hy]
      · simp only [hwx, hwy, false_or]
        have h1 : w ∈ evenNbr G y ↔ w ∈ (evenNbr G y).erase x := (mem_erase.trans (and_iff_right hwx)).symm
        have h2 : w ∈ evenNbr G x ↔ w ∈ (evenNbr G x).erase y := (mem_erase.trans (and_iff_right hwy)).symm
        rw [h1, h2, ← heq_y, ← heq_x]
  -- Case 1: Some `f ∈ evenNbr G x` has `k_f = 6`.
  by_cases hex6 : ∃ f ∈ evenNbr G x, (evenNbr G f).card = 6
  · obtain ⟨f, hfA, hf6⟩ := hex6
    let Z := (evenNbr G x).erase f
    let B : V → Finset V := fun z => ((evenNbr G z).erase x).erase f
    have hZ5 : Z.card = 5 := by rw [card_erase_of_mem hfA, hx6]
    have hZ_ev : ∀ z ∈ Z, z ∈ evenActive G := fun z hz => (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hz)).2
    have hS_f : insert f (evenNbr G f) = S := h6_closed f hfA hf6
    have hf_sees_Z : ∀ z ∈ Z, G.Adj f z := fun z hz => by
      have hzS : z ∈ insert f (evenNbr G f) := hS_f.symm ▸ mem_insert_of_mem (mem_of_mem_erase hz)
      rcases mem_insert.mp hzS with h | h
      · exact ((mem_erase.mp hz).1 h).elim
      · exact (mem_evenNbr_iff_bs.mp h).1
    have hB_eq : ∀ z ∈ Z, (B z).card = (evenNbr G z).card - 2 := fun z hz => by
      have hzx : x ∈ evenNbr G z := evenNbr_symm hx (mem_of_mem_erase hz)
      have hzf : f ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨(hf_sees_Z z hz).symm, (mem_evenNbr_iff_bs.mp hfA).2⟩
      have hfx : f ≠ x := (mem_evenNbr_iff_bs.mp hfA).1.ne.symm
      rw [card_erase_of_mem (mem_erase.mpr ⟨hfx, hzf⟩), card_erase_of_mem hzx]; omega
    have hall4 : ∀ z ∈ Z, (B z).card ≤ 4 := fun z hz => by
      have := hmax6 z (hZ_ev z hz); rw [hB_eq z hz]; omega
    have hfail : ¬ CrossingTest G Z B := hno1Leaf6 x hx hx6 f hfA
    -- Every original `5` in `Z` has `B = 3` and sees ≥ 3 other vertices of `Z`!
    have h5_deg3 : ∀ z ∈ Z, (evenNbr G z).card = 5 → 3 ≤ (Z.filter fun w => G.Adj z w).card := by
      intro z hz hz5
      have hge4 := (inter_card_ge_of_noR9 hnoR9 hx (hZ_ev z hz) (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hz)).1).2.1 hx6 hz5
      rw [card_filter_adj_eq_inter hZ_ev]
      have hsub : (evenNbr G x ∩ evenNbr G z).erase f ⊆ Z ∩ evenNbr G z := fun w hw => by
        obtain ⟨hwf, hwxz⟩ := mem_erase.mp hw
        exact mem_inter.mpr ⟨mem_erase.mpr ⟨hwf, (mem_inter.mp hwxz).1⟩, (mem_inter.mp hwxz).2⟩
      have h1 := card_le_card hsub
      have h2 : (evenNbr G x ∩ evenNbr G z).card - 1 ≤ ((evenNbr G x ∩ evenNbr G z).erase f).card := by
        by_cases hm : f ∈ evenNbr G x ∩ evenNbr G z
        · rw [card_erase_of_mem hm]
        · rw [erase_eq_of_notMem hm]; omega
      omega
    -- Hence AT MOST ONE vertex of `Z` has `k = 5`!
    let Z5 := Z.filter fun z => (evenNbr G z).card = 5
    have hZ5_le1 : Z5.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp hgt
      obtain ⟨hz1Z, hz1_5⟩ := mem_filter.mp hz1
      obtain ⟨hz2Z, hz2_5⟩ := mem_filter.mp hz2
      exact hfail (crossing_of_two_fours_deg3 hZ5 hall4 hz1Z hz2Z hz12
        (by rw [hB_eq z1 hz1Z, hz1_5]) (by rw [hB_eq z2 hz2Z, hz2_5])
        (h5_deg3 z1 hz1Z hz1_5) (h5_deg3 z2 hz2Z hz2_5))
    -- Let `Z6` be the `k = 6` vertices in `Z`. Every `z ∈ Z6` sees ALL 4 other vertices of `Z`!
    let Z6 := Z.filter fun z => (evenNbr G z).card = 6
    have h6_sees_all : ∀ z ∈ Z6, ∀ w ∈ Z, z ≠ w → G.Adj z w := by
      intro z hz w hw hzw
      obtain ⟨hzZ, hz6⟩ := mem_filter.mp hz
      have hSz := h6_closed z (mem_of_mem_erase hzZ) hz6
      have hw_in : w ∈ insert z (evenNbr G z) := hSz.symm ▸ mem_insert_of_mem (mem_of_mem_erase hw)
      rcases mem_insert.mp hw_in with h | h; exact (hzw h.symm).elim; exact (mem_evenNbr_iff_bs.mp h).1
    by_cases hZ6_ge3 : 3 ≤ Z6.card
    · -- At least 5 sixes in `S` (including `x, f`): every vertex of `Z \ Z6` sees all 5 sixes, so has `k ≥ 5`!
      have hall_ge5 : ∀ w ∈ Z, 5 ≤ (evenNbr G w).card := by
        intro w hw
        by_cases hw6 : w ∈ Z6
        · have := (mem_filter.mp hw6).2; omega
        · have hsub : insert x (insert f Z6) ⊆ evenNbr G w := by
            intro u hu; simp only [mem_insert] at hu
            rcases hu with rfl | rfl | hu6
            · exact evenNbr_symm hx (mem_of_mem_erase hw)
            · exact mem_evenNbr_iff_bs.mpr ⟨(hf_sees_Z w hw).symm, (mem_evenNbr_iff_bs.mp hfA).2⟩
            · exact mem_evenNbr_iff_bs.mpr ⟨(h6_sees_all u hu6 w hw (fun h => hw6 (h ▸ hu6))).symm,
                hZ_ev u (mem_filter.mp hu6).1⟩
          have hx_not : x ∉ insert f Z6 := by
            simp only [mem_insert, not_or]
            exact ⟨(mem_evenNbr_iff_bs.mp hfA).1.ne, fun h => evenNbr_not_mem_self x (mem_of_mem_erase (mem_filter.mp h).1)⟩
          have hf_not : f ∉ Z6 := fun h => notMem_erase f _ (mem_filter.mp h).1
          have hle := card_le_card hsub
          rw [card_insert_of_notMem hx_not, card_insert_of_notMem hf_not] at hle; omega
      have hZ_diff : (Z \ Z6) ⊆ Z5 := fun w hw => by
        obtain ⟨hwZ, hw6⟩ := mem_sdiff.mp hw
        have h1 := hall_ge5 w hwZ; have h2 := hmax6 w (hZ_ev w hwZ)
        have hne6 : (evenNbr G w).card ≠ 6 := fun h => hw6 (mem_filter.mpr ⟨hwZ, h⟩)
        exact mem_filter.mpr ⟨hwZ, by omega⟩
      have hdiff_c : (Z \ Z6).card = 5 - Z6.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (filter_subset _ _), hZ5]
      have hdiff_le1 : (Z \ Z6).card ≤ 1 := (card_le_card hZ_diff).trans hZ5_le1
      have hZ6_ne4 : Z6.card ≠ 4 := by
        intro h4
        have hd1 : (Z \ Z6).card = 1 := by omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hd1
        obtain ⟨hwZ, hw_not6⟩ := mem_sdiff.mp (hw_eq ▸ mem_singleton_self w)
        have hsub : insert x (insert f Z6) ⊆ evenNbr G w := by
          intro u hu; simp only [mem_insert] at hu
          rcases hu with rfl | rfl | hu6
          · exact evenNbr_symm hx (mem_of_mem_erase hwZ)
          · exact mem_evenNbr_iff_bs.mpr ⟨(hf_sees_Z w hwZ).symm, (mem_evenNbr_iff_bs.mp hfA).2⟩
          · exact mem_evenNbr_iff_bs.mpr ⟨(h6_sees_all u hu6 w hwZ (fun h => hw_not6 (h ▸ hu6))).symm,
              hZ_ev u (mem_filter.mp hu6).1⟩
        have hx_not : x ∉ insert f Z6 := by
          simp only [mem_insert, not_or]
          exact ⟨(mem_evenNbr_iff_bs.mp hfA).1.ne, fun h => evenNbr_not_mem_self x (mem_of_mem_erase (mem_filter.mp h).1)⟩
        have hf_not : f ∉ Z6 := fun h => notMem_erase f _ (mem_filter.mp h).1
        have hle := card_le_card hsub
        rw [card_insert_of_notMem hx_not, card_insert_of_notMem hf_not, h4] at hle
        have h6w := hmax6 w (hZ_ev w hwZ)
        exact hw_not6 (mem_filter.mpr ⟨hwZ, by omega⟩)
      have hZ6_5 : Z6.card = 5 := by have : Z6.card ≤ Z.card := card_le_card (filter_subset _ _); omega
      have hZ6_eq : Z6 = Z := Finset.eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      -- Every vertex in `S` has `k = 6` -> `IsEvenCliqueComp G S 7`!
      refine ⟨hS7, fun y hy => ?_⟩
      have hSy : insert y (evenNbr G y) = S := by
        rcases mem_insert.mp hy with rfl | hyA
        · rfl
        · by_cases hyf : y = f
          · rw [hyf]; exact hS_f
          · have hyZ6 : y ∈ Z6 := hZ6_eq.symm ▸ mem_erase.mpr ⟨hyf, hyA⟩
            exact h6_closed y hyA (mem_filter.mp hyZ6).2
      refine ⟨hS_ev y hy, hSy, fun z hz hyz => ?_⟩
      have hz' : z ∈ insert y (evenNbr G y) := hSy.symm ▸ hz
      rcases mem_insert.mp hz' with h | h; exact (hyz h.symm).elim; exact (mem_evenNbr_iff_bs.mp h).1
    · -- `Z6.card ≤ 2` and `Z5.card ≤ 1` -> CrossingTest holds directly!
      exfalso; apply hfail
      intro u1 u2 v1 v2 hu1 hu2 hv1 hv2 hu12 huv11 huv12 huv21 huv22 hv12
      let P4 : Finset V := {u1, u2, v1, v2}
      have hcard4 : P4.card = 4 := by
        dsimp only [P4]
        rw [card_insert_of_notMem (by simp [hu12, huv11, huv12]),
          card_insert_of_notMem (by simp [huv21, huv22]), card_pair hv12]
      by_cases h4u : ∃ a ∈ ({u1, u2} : Finset V), (B a).card = 4
      · obtain ⟨a, ha, hBa⟩ := h4u
        have haZ : a ∈ Z := by rcases mem_insert.mp ha with rfl | h; exact hu1; rw [mem_singleton.mp h]; exact hu2
        have haZ6 : a ∈ Z6 := mem_filter.mpr ⟨haZ, by have := hB_eq a haZ; omega⟩
        by_cases h4v : (B v1).card = 4 ∧ (B v2).card = 4
        · -- `a, v1, v2` are 3 distinct elements of `Z6`, contradicting `Z6.card ≤ 2`!
          have hv1Z6 : v1 ∈ Z6 := mem_filter.mpr ⟨hv1, by have := hB_eq v1 hv1; omega⟩
          have hv2Z6 : v2 ∈ Z6 := mem_filter.mpr ⟨hv2, by have := hB_eq v2 hv2; omega⟩
          have hav1 : a ≠ v1 := by rcases mem_insert.mp ha with rfl | h; exact huv11; rw [mem_singleton.mp h]; exact huv21
          have hav2 : a ≠ v2 := by rcases mem_insert.mp ha with rfl | h; exact huv12; rw [mem_singleton.mp h]; exact huv22
          have hsub3 : ({a, v1, v2} : Finset V) ⊆ Z6 := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          have hle := card_le_card hsub3
          rw [card_insert_of_notMem (by simp [hav1, hav2]), card_pair hv12] at hle; omega
        · have hb_ex : ∃ b ∈ ({v1, v2} : Finset V), (B b).card ≤ 3 := by
            by_cases h1 : (B v1).card = 4
            · exact ⟨v2, by simp, by have := hall4 v2 hv2; omega⟩
            · exact ⟨v1, by simp, by have := hall4 v1 hv1; omega⟩
          obtain ⟨b, hb, hBb⟩ := hb_ex
          have hbZ : b ∈ Z := by rcases mem_insert.mp hb with rfl | h; exact hv1; rw [mem_singleton.mp h]; exact hv2
          have hab : a ≠ b := by
            simp only [mem_insert, mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
          have hadj : G.Adj a b := h6_sees_all a haZ6 b hbZ hab
          exact ⟨a, b, Or.inl ⟨ha, hb⟩, by rw [if_pos hadj]; omega, by rw [if_pos hadj]; omega⟩
      · by_cases h4v : ∃ a ∈ ({v1, v2} : Finset V), (B a).card = 4
        · obtain ⟨a, ha, hBa⟩ := h4v
          have haZ : a ∈ Z := by rcases mem_insert.mp ha with rfl | h; exact hv1; rw [mem_singleton.mp h]; exact hv2
          have haZ6 : a ∈ Z6 := mem_filter.mpr ⟨haZ, by have := hB_eq a haZ; omega⟩
          have hBu1 : (B u1).card ≤ 3 := by
            push Not at h4u; have := hall4 u1 hu1; have := h4u u1 (by simp); omega
          have hau1 : a ≠ u1 := by rcases mem_insert.mp ha with rfl | h; exact huv11.symm; rw [mem_singleton.mp h]; exact huv12.symm
          have hadj : G.Adj a u1 := h6_sees_all a haZ6 u1 hu1 hau1
          exact ⟨a, u1, Or.inr ⟨ha, by simp⟩, by rw [if_pos hadj]; omega, by rw [if_pos hadj]; omega⟩
        · -- No vertex of `P4` has `B = 4`, and at most 1 has `B = 3` (`Z5.card ≤ 1`), so some `b ∈ P4` has `B ≤ 2`!
          push Not at h4u h4v
          have hP4_le3 : ∀ w ∈ P4, (B w).card ≤ 3 := fun w hw => by
            simp only [P4, mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · have := hall4 w hu1; have := h4u w (by simp); omega
            · have := hall4 w hu2; have := h4u w (by simp); omega
            · have := hall4 w hv1; have := h4v w (by simp); omega
            · have := hall4 w hv2; have := h4v w (by simp); omega
          have hP4_sub : P4 ⊆ Z := fun w hw => by
            simp only [P4, mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl <;> assumption
          have hpos : 0 < (P4 \ Z5).card := by
            have := Finset.card_sdiff_add_card_inter P4 Z5
            have := (card_le_card (inter_subset_right (s₁ := P4) (s₂ := Z5))).trans hZ5_le1; omega
          obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
          obtain ⟨hbP4, hb_not5⟩ := mem_sdiff.mp hb
          have hBb2 : (B b).card ≤ 2 := by
            have h1 := hP4_le3 b hbP4
            have h2 := hB_eq b (hP4_sub hbP4)
            have hne5 : (evenNbr G b).card ≠ 5 := fun h => hb_not5 (mem_filter.mpr ⟨hP4_sub hbP4, h⟩)
            omega
          simp only [P4, mem_insert, mem_singleton] at hbP4
          rcases hbP4 with rfl | rfl | rfl | rfl
          · exact ⟨v1, b, Or.inr ⟨by simp, by simp⟩, by have := hP4_le3 v1 (by simp [P4]); split_ifs <;> omega, by split_ifs <;> omega⟩
          · exact ⟨v1, b, Or.inr ⟨by simp, by simp⟩, by have := hP4_le3 v1 (by simp [P4]); split_ifs <;> omega, by split_ifs <;> omega⟩
          · exact ⟨u1, b, Or.inl ⟨by simp, by simp⟩, by have := hP4_le3 u1 (by simp [P4]); split_ifs <;> omega, by split_ifs <;> omega⟩
          · exact ⟨u1, b, Or.inl ⟨by simp, by simp⟩, by have := hP4_le3 u1 (by simp [P4]); split_ifs <;> omega, by split_ifs <;> omega⟩
  · -- Case 2: Every vertex of `evenNbr G x` has `k ≤ 5`!
    exfalso
    push Not at hex6
    have hall_le5 : ∀ y ∈ evenNbr G x, (evenNbr G y).card ≤ 5 := fun y hy => by
      have := hmax6 y (mem_evenNbr_iff_bs.mp hy).2; have := hex6 y hy; omega
    by_cases hex5 : ∃ f ∈ evenNbr G x, (evenNbr G f).card = 5
    · obtain ⟨f, hfA, hf5⟩ := hex5
      let Z := (evenNbr G x).erase f
      let B : V → Finset V := fun z => ((evenNbr G z).erase x).erase f
      have hZ5 : Z.card = 5 := by rw [card_erase_of_mem hfA, hx6]
      have hZ_ev : ∀ z ∈ Z, z ∈ evenActive G := fun z hz => (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hz)).2
      have hB_le : ∀ z ∈ Z, (B z).card = (evenNbr G z).card - 1 - (if G.Adj z f then 1 else 0) := fun z hz => by
        have hzx : x ∈ evenNbr G z := evenNbr_symm hx (mem_of_mem_erase hz)
        have hfx : f ≠ x := (mem_evenNbr_iff_bs.mp hfA).1.ne.symm
        dsimp only [B]
        by_cases hzf : G.Adj z f
        · have hm : f ∈ (evenNbr G z).erase x := mem_erase.mpr ⟨hfx, mem_evenNbr_iff_bs.mpr ⟨hzf, (mem_evenNbr_iff_bs.mp hfA).2⟩⟩
          rw [if_pos hzf, card_erase_of_mem hm, card_erase_of_mem hzx]
        · have hm : f ∉ (evenNbr G z).erase x := fun h => hzf (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).1
          rw [if_neg hzf, erase_eq_of_notMem hm, card_erase_of_mem hzx]; omega
      have hall4 : ∀ z ∈ Z, (B z).card ≤ 4 := fun z hz => by
        have := hall_le5 z (mem_of_mem_erase hz); rw [hB_le z hz]; split_ifs <;> omega
      have hfail : ¬ CrossingTest G Z B := hno1Leaf6 x hx hx6 f hfA
      have hge4_f : 4 ≤ (Z.filter fun w => G.Adj f w).card := by
        have hge := (inter_card_ge_of_noR9 hnoR9 hx (mem_evenNbr_iff_bs.mp hfA).2 (mem_evenNbr_iff_bs.mp hfA).1).2.1 hx6 hf5
        rw [card_filter_adj_eq_inter hZ_ev]
        have heq : Z ∩ evenNbr G f = evenNbr G x ∩ evenNbr G f := by
          ext w; simp only [Z, mem_inter, mem_erase]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => evenNbr_not_mem_self f (h ▸ h2), h1⟩, h2⟩⟩
        rw [heq]; exact hge
      have h5_deg3 : ∀ z ∈ Z, (evenNbr G z).card = 5 → 3 ≤ (Z.filter fun w => G.Adj z w).card := by
        intro z hz hz5
        have hge4 := (inter_card_ge_of_noR9 hnoR9 hx (hZ_ev z hz) (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hz)).1).2.1 hx6 hz5
        rw [card_filter_adj_eq_inter hZ_ev]
        have hsub : (evenNbr G x ∩ evenNbr G z).erase f ⊆ Z ∩ evenNbr G z := fun w hw => by
          obtain ⟨hwf, hwxz⟩ := mem_erase.mp hw
          exact mem_inter.mpr ⟨mem_erase.mpr ⟨hwf, (mem_inter.mp hwxz).1⟩, (mem_inter.mp hwxz).2⟩
        have h1 := card_le_card hsub
        have h2 : (evenNbr G x ∩ evenNbr G z).card - 1 ≤ ((evenNbr G x ∩ evenNbr G z).erase f).card := by
          by_cases hm : f ∈ evenNbr G x ∩ evenNbr G z; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
        omega
      let F5 := Z.filter fun z => G.Adj f z ∧ (evenNbr G z).card = 5
      have hF5_le1 : F5.card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨hz1Z, hfz1, hz1_5⟩ := mem_filter.mp hz1
        obtain ⟨hz2Z, hfz2, hz2_5⟩ := mem_filter.mp hz2
        exact hfail (crossing_of_two_fours_deg3 hZ5 hall4 hz1Z hz2Z hz12
          (by rw [hB_le z1 hz1Z, if_pos hfz1.symm, hz1_5])
          (by rw [hB_le z2 hz2Z, if_pos hfz2.symm, hz2_5])
          (h5_deg3 z1 hz1Z hz1_5) (h5_deg3 z2 hz2Z hz2_5))
      let M := Z.filter fun z => ¬ G.Adj f z
      have hM_le1 : M.card ≤ 1 := by
        have hdisj : Disjoint (Z.filter fun w => G.Adj f w) M := by
          rw [Finset.disjoint_left]; intro w h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hunion : (Z.filter fun w => G.Adj f w) ∪ M = Z := by
          ext w; simp only [M, mem_union, mem_filter]; by_cases h : G.Adj f w <;> simp [h]
        have := Finset.card_union_of_disjoint hdisj; rw [hunion, hZ5] at this; omega
      -- Every `z ∈ Z` with `(B z).card ≥ 4` lies in `M` (`≤ 1`), and every `z ∈ Z \ (F5 ∪ M)` has `(B z).card ≤ 2` (`≥ 3`)!
      have hhi : (Z.filter fun z => 4 ≤ (B z).card).card ≤ 1 :=
        (card_le_card (t := M) fun z hz => by
          obtain ⟨hzZ, h4⟩ := mem_filter.mp hz
          refine mem_filter.mpr ⟨hzZ, fun hadj => ?_⟩
          have := hB_le z hzZ; rw [if_pos hadj.symm] at this
          have := hall_le5 z (mem_of_mem_erase hzZ); omega).trans hM_le1
      have hlo : 3 ≤ (Z.filter fun z => (B z).card ≤ 2).card := by
        have hsub : Z \ (F5 ∪ M) ⊆ Z.filter fun z => (B z).card ≤ 2 := fun z hz => by
          obtain ⟨hzZ, hnot⟩ := mem_sdiff.mp hz
          simp only [F5, M, mem_union, mem_filter, not_or, not_and] at hnot
          have hfz : G.Adj f z := by by_contra h; exact hnot.2 hzZ h
          have hne5 : (evenNbr G z).card ≠ 5 := fun h => hnot.1 hzZ hfz h
          have hle5 := hall_le5 z (mem_of_mem_erase hzZ)
          have hBeq := hB_le z hzZ; rw [if_pos hfz.symm] at hBeq
          exact mem_filter.mpr ⟨hzZ, by omega⟩
        have hsd : Z.card - (F5 ∪ M).card ≤ (Z \ (F5 ∪ M)).card := by
          have := Finset.card_sdiff_add_card_inter Z (F5 ∪ M)
          have := card_le_card (inter_subset_right (s₁ := Z) (s₂ := F5 ∪ M)); omega
        have hu : (F5 ∪ M).card ≤ F5.card + M.card := card_union_le F5 M
        have := card_le_card hsub; omega
      exact hfail (crossing_of_quintuple hZ5 hlo hhi)
    · -- All `y ∈ evenNbr G x` have `k ≤ 4`!
      push Not at hex5
      have hall_le4 : ∀ y ∈ evenNbr G x, (evenNbr G y).card ≤ 4 := fun y hy => by
        have := hall_le5 y hy; have := hex5 y hy; omega
      by_cases hex4 : ∃ f ∈ evenNbr G x, (evenNbr G f).card = 4
      · obtain ⟨f, hfA, hf4⟩ := hex4
        let Z := (evenNbr G x).erase f
        let B : V → Finset V := fun z => ((evenNbr G z).erase x).erase f
        have hZ5 : Z.card = 5 := by rw [card_erase_of_mem hfA, hx6]
        have hZ_ev : ∀ z ∈ Z, z ∈ evenActive G := fun z hz => (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hz)).2
        have hB_le : ∀ z ∈ Z, (B z).card = (evenNbr G z).card - 1 - (if G.Adj z f then 1 else 0) := fun z hz => by
          have hzx : x ∈ evenNbr G z := evenNbr_symm hx (mem_of_mem_erase hz)
          have hfx : f ≠ x := (mem_evenNbr_iff_bs.mp hfA).1.ne.symm
          dsimp only [B]
          by_cases hzf : G.Adj z f
          · rw [if_pos hzf, card_erase_of_mem (mem_erase.mpr ⟨hfx, mem_evenNbr_iff_bs.mpr ⟨hzf, (mem_evenNbr_iff_bs.mp hfA).2⟩⟩), card_erase_of_mem hzx]
          · rw [if_neg hzf, erase_eq_of_notMem (fun h => hzf (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).1), card_erase_of_mem hzx]; omega
        have hall3 : ∀ z ∈ Z, (B z).card ≤ 3 := fun z hz => by
          have := hall_le4 z (mem_of_mem_erase hz); rw [hB_le z hz]; split_ifs <;> omega
        have hge2_f : 2 ≤ (Z.filter fun w => G.Adj f w).card := by
          have hge := (inter_card_ge_of_noR9 hnoR9 hx (mem_evenNbr_iff_bs.mp hfA).2 (mem_evenNbr_iff_bs.mp hfA).1).2.2.1 hx6 hf4
          rw [card_filter_adj_eq_inter hZ_ev]
          have heq : Z ∩ evenNbr G f = evenNbr G x ∩ evenNbr G f := by
            ext w; simp only [Z, mem_inter, mem_erase]
            exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => evenNbr_not_mem_self f (h ▸ h2), h1⟩, h2⟩⟩
          rw [heq]; exact hge
        have hlo : 2 ≤ (Z.filter fun z => (B z).card ≤ 2).card :=
          hge2_f.trans (card_le_card fun z hz => by
            obtain ⟨hzZ, hfz⟩ := mem_filter.mp hz
            have := hB_le z hzZ; rw [if_pos hfz.symm] at this
            have := hall_le4 z (mem_of_mem_erase hzZ)
            exact mem_filter.mpr ⟨hzZ, by omega⟩)
        have hhi : (Z.filter fun z => 4 ≤ (B z).card).card ≤ 1 := by
          have : (Z.filter fun z => 4 ≤ (B z).card) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
            have := hall3 z (mem_filter.mp hz).1; have := (mem_filter.mp hz).2; omega
          rw [this, card_empty]; omega
        have hfail4 : ¬ CrossingTest G Z B := hno1Leaf6 x hx hx6 f hfA
        apply hfail4
        intro u1 u2 v1 v2 hu1 hu2 hv1 hv2 hu12 huv11 huv12 huv21 huv22 hv12
        let P4 : Finset V := {u1, u2, v1, v2}
        have hP4c : P4.card = 4 := by
          dsimp only [P4]; rw [card_insert_of_notMem (by simp [hu12, huv11, huv12]),
            card_insert_of_notMem (by simp [huv21, huv22]), card_pair hv12]
        have hP4sub : P4 ⊆ Z := fun w hw => by
          simp only [P4, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> assumption
        have hpos_b : 0 < (P4 ∩ (Z.filter fun z => (B z).card ≤ 2)).card := by
          have hu := card_union_add_card_inter P4 (Z.filter fun z => (B z).card ≤ 2)
          have hule : (P4 ∪ Z.filter fun z => (B z).card ≤ 2).card ≤ 5 :=
            hZ5 ▸ card_le_card (union_subset hP4sub (filter_subset _ _))
          omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos_b
        obtain ⟨hbP4, hb_f⟩ := mem_inter.mp hb
        have hBb2 : (B b).card ≤ 2 := (mem_filter.mp hb_f).2
        simp only [P4, mem_insert, mem_singleton] at hbP4
        rcases hbP4 with rfl | rfl | rfl | rfl
        · exact ⟨v1, b, Or.inr ⟨by simp, by simp⟩, by have := hall3 v1 hv1; split_ifs <;> omega, by split_ifs <;> omega⟩
        · exact ⟨v1, b, Or.inr ⟨by simp, by simp⟩, by have := hall3 v1 hv1; split_ifs <;> omega, by split_ifs <;> omega⟩
        · exact ⟨u1, b, Or.inl ⟨by simp, by simp⟩, by have := hall3 u1 hu1; split_ifs <;> omega, by split_ifs <;> omega⟩
        · exact ⟨u1, b, Or.inl ⟨by simp, by simp⟩, by have := hall3 u1 hu1; split_ifs <;> omega, by split_ifs <;> omega⟩
      · -- All `y ∈ evenNbr G x` have `k ≤ 3`! Pick any `f ∈ evenNbr G x`: all `B z ≤ 2`!
        push Not at hex4
        obtain ⟨f, hfA⟩ := Finset.card_pos.mp (by omega : 0 < (evenNbr G x).card)
        let Z := (evenNbr G x).erase f
        let B : V → Finset V := fun z => ((evenNbr G z).erase x).erase f
        have hZ5 : Z.card = 5 := by rw [card_erase_of_mem hfA, hx6]
        have hall2 : ∀ z ∈ Z, (B z).card ≤ 2 := fun z hz => by
          have hzx : x ∈ evenNbr G z := evenNbr_symm hx (mem_of_mem_erase hz)
          have hle3 : (evenNbr G z).card ≤ 3 := by
            have := hall_le4 z (mem_of_mem_erase hz); have := hex4 z (mem_of_mem_erase hz); omega
          calc (B z).card ≤ ((evenNbr G z).erase x).card := card_erase_le
            _ = (evenNbr G z).card - 1 := card_erase_of_mem hzx
            _ ≤ 2 := by omega
        have hhi : (Z.filter fun z => 4 ≤ (B z).card).card ≤ 1 := by
          have : (Z.filter fun z => 4 ≤ (B z).card) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
            have := hall2 z (mem_filter.mp hz).1; have := (mem_filter.mp hz).2; omega
          rw [this, card_empty]; omega
        have hlo : 3 ≤ (Z.filter fun z => (B z).card ≤ 2).card := by
          have : Z.filter (fun z => (B z).card ≤ 2) = Z := Finset.filter_true_of_mem hall2
          rw [this, hZ5]; omega
        have hfail3 : ¬ CrossingTest G Z B := hno1Leaf6 x hx hx6 f hfA
        exact hfail3 (crossing_of_quintuple hZ5 hlo hhi)

omit [Fintype V] in
private lemma mem_pair_of_four_not_left {a1 a2 b1 b2 t : V}
    (h4 : t ∈ ({a1, a2, b1, b2} : Finset V)) (hnot : t ∉ ({a1, a2} : Finset V)) :
    t ∈ ({b1, b2} : Finset V) := by
  simp only [mem_insert, mem_singleton, not_or] at h4 hnot ⊢
  rcases h4 with rfl | rfl | rfl | rfl
  · exact (hnot.1 rfl).elim
  · exact (hnot.2 rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Fintype V] in
private lemma mem_pair_of_four_not_right {a1 a2 b1 b2 t : V}
    (h4 : t ∈ ({a1, a2, b1, b2} : Finset V)) (hnot : t ∉ ({b1, b2} : Finset V)) :
    t ∈ ({a1, a2} : Finset V) := by
  simp only [mem_insert, mem_singleton, not_or] at h4 hnot ⊢
  rcases h4 with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (hnot.1 rfl).elim
  · exact (hnot.2 rfl).elim

/-- **Five-Degree Structural Dichotomy (`BOUND_9_14_PARTIAL.md` §"Five even neighbours"):**
    If `Δ(J) ≤ 6`, every `k = 6` vertex is in a `K_7` component of `J`, no vertex has `k = 1`,
    and none of `R9`, unaugmented `(F)`, 1-leaf outside `(F)`, or `H4TwoLeafConfig` applies,
    then every `k = 5` vertex `x` belongs to an isolated `K_6` component of `J`. -/
theorem five_degree_or_K6 {G : SimpleGraph V}
    (hmax6 : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 6)
    (hK7 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → IsEvenCliqueComp G (insert v (evenNbr G v)) 7)
    (hno1 : ∀ v ∈ evenActive G, (evenNbr G v).card ≠ 1)
    (hnoR9 : ∀ u v, ¬ R9Pair G u v)
    (hnoF : ∀ u ∈ evenActive G, (evenNbr G u).card = 5 →
      ¬ CrossingTest G (evenNbr G u) (fun z => (evenNbr G z).erase u))
    (hno1Leaf5 : ∀ u ∈ evenActive G, (evenNbr G u).card = 5 →
      ∀ f ∈ evenActive G, f ∉ insert u (evenNbr G u) →
      ¬ CrossingTest G (evenNbr G u) (fun z => ((evenNbr G z).erase u).erase f))
    (hnoH4 : ¬ H4TwoLeafConfig G)
    {x0 : V} (hx0 : x0 ∈ evenActive G) (hx05 : (evenNbr G x0).card = 5) :
    IsEvenCliqueComp G (insert x0 (evenNbr G x0)) 6 := by
  -- Helper 1: No `k = 5` vertex can be adjacent to a `k = 6` vertex!
  have hno_5_6 : ∀ u ∈ evenActive G, (evenNbr G u).card = 5 →
      ∀ v ∈ evenNbr G u, (evenNbr G v).card ≤ 5 := by
    intro u hu hu5 v hv
    have hvE := (mem_evenNbr_iff_bs.mp hv).2
    have h6 := hmax6 v hvE
    by_contra hgt; have hv6 : (evenNbr G v).card = 6 := by omega
    have hcomp := hK7 v hvE hv6
    have huS : u ∈ insert v (evenNbr G v) := mem_insert_of_mem (evenNbr_symm hu hv)
    have hEq := (hcomp.2 u huS).2.1
    have hcu : (evenNbr G u).card = 6 := by
      have := congrArg Finset.card hEq
      rw [card_insert_of_notMem (evenNbr_not_mem_self u), hcomp.1] at this; omega
    omega
  -- Helper 2: Overlap bounds at any `k = 5` vertex `x`!
  have h5_deg3 : ∀ x ∈ evenActive G, (evenNbr G x).card = 5 → ∀ z ∈ evenNbr G x,
      (evenNbr G z).card = 5 → 3 ≤ ((evenNbr G x).filter fun w => G.Adj z w).card := by
    intro x hx hx5 z hz hz5
    have hge := (inter_card_ge_of_noR9 hnoR9 hx (mem_evenNbr_iff_bs.mp hz).2 (mem_evenNbr_iff_bs.mp hz).1).2.2.2.1 hx5 hz5
    rw [card_filter_adj_eq_inter (fun w hw => (mem_evenNbr_iff_bs.mp hw).2)]; exact hge
  have h4_deg2 : ∀ x ∈ evenActive G, (evenNbr G x).card = 5 → ∀ z ∈ evenNbr G x,
      (evenNbr G z).card = 4 → 2 ≤ ((evenNbr G x).filter fun w => G.Adj z w).card := by
    intro x hx hx5 z hz hz4
    have hge := (inter_card_ge_of_noR9 hnoR9 hx (mem_evenNbr_iff_bs.mp hz).2 (mem_evenNbr_iff_bs.mp hz).1).2.2.2.2.1 hx5 hz4
    rw [card_filter_adj_eq_inter (fun w hw => (mem_evenNbr_iff_bs.mp hw).2)]; exact hge
  -- Helper 3: Under failure of `(F)` (unaugmented or after 1 outside leaf `f`) at a `k = 5` vertex `x`,
  -- in cases `F4.card = 0` or `F4.card = 2`, the unpaired vertex `U` MUST see all 4 paired vertices (hence `k_U = 5`)!
  have hU_sees_all : ∀ x ∈ evenActive G, (evenNbr G x).card = 5 →
      ∀ (B : V → Finset V),
        (∀ z ∈ evenNbr G x, (B z).card ≤ 4) →
        (∀ z ∈ evenNbr G x, (B z).card = 4 → (evenNbr G z).card = 5) →
        (∀ z ∈ evenNbr G x, (B z).card = 3 → 4 ≤ (evenNbr G z).card) →
        ∀ u1 u2 v1 v2 : V,
          u1 ∈ evenNbr G x → u2 ∈ evenNbr G x → v1 ∈ evenNbr G x → v2 ∈ evenNbr G x →
          u1 ≠ u2 → u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 → v1 ≠ v2 →
          (∀ a b : V,
            ((a ∈ ({u1, u2} : Finset V) ∧ b ∈ ({v1, v2} : Finset V)) ∨
             (a ∈ ({v1, v2} : Finset V) ∧ b ∈ ({u1, u2} : Finset V))) →
            ¬ ((B a).card ≤ 3 + (if G.Adj a b then 1 else 0) ∧
               (B b).card ≤ 2 + (if G.Adj a b then 1 else 0))) →
          let P4 : Finset V := {u1, u2, v1, v2}
          let F4 : Finset V := P4.filter fun w => (B w).card = 4
          ∃ U ∈ evenNbr G x,
            evenNbr G x = {U, u1, u2, v1, v2} ∧ U ≠ u1 ∧ U ≠ u2 ∧ U ≠ v1 ∧ U ≠ v2 ∧
            F4.card ≠ 1 ∧
            ((F4.card = 0 ∨ F4.card = 2) → (∀ w ∈ P4, G.Adj U w) ∧ (evenNbr G U).card = 5) ∧
            (F4.card = 3 →
              ∀ a ∈ P4, (B a).card ≤ 3 →
              ∀ b ∈ P4,
                ((a ∈ ({u1, u2} : Finset V) ∧ b ∈ ({v1, v2} : Finset V)) ∨
                 (a ∈ ({v1, v2} : Finset V) ∧ b ∈ ({u1, u2} : Finset V))) →
                ¬ G.Adj a b ∧ G.Adj b U ∧ ∀ c ∈ evenNbr G x, c ≠ b → c ≠ a → G.Adj b c) := by
    intro x hx hx5 B hall4 hB4_5 hB3_4 u1 u2 v1 v2 hu1 hu2 hv1 hv2 hu12 huv11 huv12 huv21 huv22 hv12 hfail P4 F4
    obtain ⟨U, hUZ, hZeq, hUu1, hUu2, hUv1, hUv2, hcross, hne1, hF0, hF2, hF3⟩ :=
      crossing_failure_structure hx5 hall4 (fun v hv hBv => h5_deg3 x hx hx5 v hv (hB4_5 v hv hBv))
        hu1 hu2 hv1 hv2 hu12 huv11 huv12 huv21 huv22 hv12 hfail
    refine ⟨U, hUZ, hZeq, hUu1, hUu2, hUv1, hUv2, hne1, ?_, hF3⟩
    intro h02
    have hU_adj : ∀ w ∈ P4, G.Adj U w := by
      intro w hwP4
      by_cases hBw4 : (B w).card = 4
      · rcases h02 with h0 | h2
        · have hpos : 0 < F4.card := Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨hwP4, hBw4⟩⟩; omega
        · exact ((hF2 h2).2.2.2 w hwP4 hBw4).symm
      · have hBw3 : (B w).card = 3 := by
          rcases h02 with h0 | h2
          · exact hF0 h0 w hwP4
          · exact (hF2 h2).2.2.1 w hwP4 (by have := hall4 w (by rw [hZeq]; simp only [P4, mem_insert, mem_singleton] at hwP4 ⊢; rcases hwP4 with rfl | rfl | rfl | rfl <;> simp); omega)
        have hwZ : w ∈ evenNbr G x := by
          rw [hZeq]; simp only [P4, mem_insert, mem_singleton] at hwP4 ⊢
          rcases hwP4 with rfl | rfl | rfl | rfl <;> simp
        have hkw4 : 4 ≤ (evenNbr G w).card := hB3_4 w hwZ hBw3
        have hdeg_ge2 : 2 ≤ ((evenNbr G x).filter fun t => G.Adj w t).card := by
          have hle5 := hno_5_6 x hx hx5 w hwZ
          by_cases h5 : (evenNbr G w).card = 5
          · exact (by have := h5_deg3 x hx hx5 w hwZ h5; omega)
          · exact h4_deg2 x hx hx5 w hwZ (by omega)
        -- `w` misses both opposite vertices (by `hcross`), so its `≥ 2` neighbors in `evenNbr G x` MUST be `{mate, U}`!
        by_contra hnoUw
        have hsub1 : (evenNbr G x).filter (fun t => G.Adj w t) ⊆
            if w ∈ ({u1, u2} : Finset V) then ({u1, u2} : Finset V).erase w else ({v1, v2} : Finset V).erase w := by
          intro t ht
          obtain ⟨htZ, hwt⟩ := mem_filter.mp ht
          have htw : t ≠ w := hwt.ne.symm
          have htU : t ≠ U := fun h => hnoUw (h ▸ hwt).symm
          have htP4 : t ∈ P4 := by
            rw [hZeq] at htZ; simp only [P4, mem_insert, mem_singleton] at htZ ⊢
            rcases htZ with rfl | rfl | rfl | rfl | rfl
            · exact (htU rfl).elim
            · simp
            · simp
            · simp
            · simp
          by_cases hwu : w ∈ ({u1, u2} : Finset V)
          · rw [if_pos hwu]; refine mem_erase.mpr ⟨htw, ?_⟩
            by_contra htu
            have htv : t ∈ ({v1, v2} : Finset V) := mem_pair_of_four_not_left htP4 htu
            have := hcross w hwu t htv hwt; omega
          · rw [if_neg hwu]; refine mem_erase.mpr ⟨htw, ?_⟩
            have hwv : w ∈ ({v1, v2} : Finset V) := mem_pair_of_four_not_left hwP4 hwu
            by_contra htv
            have htu : t ∈ ({u1, u2} : Finset V) := mem_pair_of_four_not_right htP4 htv
            have := hcross t htu w hwv hwt.symm; omega
        have hle1 : ((evenNbr G x).filter fun t => G.Adj w t).card ≤ 1 := by
          refine (card_le_card hsub1).trans ?_
          split_ifs with hwu
          · rw [card_erase_of_mem hwu, card_pair hu12]
          · have hwv : w ∈ ({v1, v2} : Finset V) := mem_pair_of_four_not_left hwP4 hwu
            rw [card_erase_of_mem hwv, card_pair hv12]
        omega
    refine ⟨hU_adj, ?_⟩
    have hsub5 : insert x P4 ⊆ evenNbr G U := by
      intro w hw; rcases mem_insert.mp hw with rfl | hwP4
      · exact evenNbr_symm hx hUZ
      · have hwZ : w ∈ evenNbr G x := by
          rw [hZeq]; simp only [P4, mem_insert, mem_singleton] at hwP4 ⊢
          rcases hwP4 with rfl | rfl | rfl | rfl <;> simp
        exact mem_evenNbr_iff_bs.mpr ⟨hU_adj w hwP4, (mem_evenNbr_iff_bs.mp hwZ).2⟩
    have hP4c : P4.card = 4 := by
      dsimp only [P4]; rw [card_insert_of_notMem (by simp [hu12, huv11, huv12]),
        card_insert_of_notMem (by simp [huv21, huv22]), card_pair hv12]
    have hx_notP4 : x ∉ P4 := fun h => evenNbr_not_mem_self x (by
      rw [hZeq]; simp only [P4, mem_insert, mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl | rfl <;> simp)
    have hge5 : 5 ≤ (evenNbr G U).card := by
      have := card_le_card hsub5; rw [card_insert_of_notMem hx_notP4, hP4c] at this; exact this
    have hle5 := hno_5_6 x hx hx5 U hUZ
    omega
  -- Helper 4: Every `k = 5` vertex `x` has ALL 5 even neighbors of degree 5 in `J` (`h = 5`)!
  have hall_nbr5 : ∀ x ∈ evenActive G, (evenNbr G x).card = 5 →
      ∀ y ∈ evenNbr G x, (evenNbr G y).card = 5 := by
    -- First show `h ≠ 0, 1, 2, 3`, then show `h ≠ 4` (for ALL `k = 5` vertices simultaneously!).
    have hne0123 : ∀ x ∈ evenActive G, (evenNbr G x).card = 5 →
        4 ≤ ((evenNbr G x).filter fun y => (evenNbr G y).card = 5).card := by
      intro x hx hx5
      let H5 := (evenNbr G x).filter fun y => (evenNbr G y).card = 5
      let B0 : V → Finset V := fun z => (evenNbr G z).erase x
      have hfail0 : ¬ CrossingTest G (evenNbr G x) B0 := hnoF x hx hx5
      simp only [CrossingTest, not_forall] at hfail0
      obtain ⟨u1, u2, v1, v2, hu1, hu2, hv1, hv2, hu12, huv11, huv12, huv21, huv22, hv12, hfail_p⟩ := hfail0
      have hB0_eq : ∀ z ∈ evenNbr G x, (B0 z).card = (evenNbr G z).card - 1 := fun z hz =>
        card_erase_of_mem (evenNbr_symm hx hz)
      obtain ⟨U, hUZ, hZeq, hUu1, hUu2, hUv1, hUv2, hne1, hU02, _⟩ :=
        hU_sees_all x hx hx5 B0
          (fun z hz => by have := hno_5_6 x hx hx5 z hz; rw [hB0_eq z hz]; omega)
          (fun z hz h4 => by have := hno_5_6 x hx hx5 z hz; rw [hB0_eq z hz] at h4; omega)
          (fun z hz h3 => by rw [hB0_eq z hz] at h3; omega)
          u1 u2 v1 v2 hu1 hu2 hv1 hv2 hu12 huv11 huv12 huv21 huv22 hv12
          (fun a b hs => by intro h; exact hfail_p ⟨a, b, hs, h.1, h.2⟩)
      let P4 : Finset V := {u1, u2, v1, v2}
      let F4 : Finset V := P4.filter fun w => (B0 w).card = 4
      change F4.card ≠ 1 at hne1
      have hF4_sub : F4 ⊆ H5 := fun w hw => by
        obtain ⟨hwP4, hBw4⟩ := mem_filter.mp hw
        have hwZ : w ∈ evenNbr G x := by
          rw [hZeq]; simp only [P4, mem_insert, mem_singleton] at hwP4 ⊢
          rcases hwP4 with rfl | rfl | rfl | rfl <;> simp
        exact mem_filter.mpr ⟨hwZ, by have := hno_5_6 x hx hx5 w hwZ; have := hB0_eq w hwZ; omega⟩
      have hU_notF4 : U ∉ F4 := fun h => by
        have hP := (mem_filter.mp h).1; simp only [P4, mem_insert, mem_singleton] at hP
        rcases hP with h' | h' | h' | h'
        · exact hUu1 h'
        · exact hUu2 h'
        · exact hUv1 h'
        · exact hUv2 h'
      -- Now exclude `H5.card = 0, 1, 2, 3`!
      by_contra hlt4; push Not at hlt4
      change H5.card < 4 at hlt4
      have hF4_le : F4.card ≤ H5.card := card_le_card hF4_sub
      -- First `F4.card = 0` or `2` gives `U ∈ H5`, so `H5.card = F4.card + 1 ∈ {1, 3}`!
      have hH5_cases : H5.card = 1 ∨ H5.card = 3 := by
        by_cases h0 : F4.card = 0
        · have hU5 := (hU02 (Or.inl h0)).2
          have hU_in : U ∈ H5 := mem_filter.mpr ⟨hUZ, hU5⟩
          have hF4_eq : F4 = ∅ := Finset.card_eq_zero.mp h0
          have hH5_eq : H5 = {U} := by
            ext w; simp only [mem_singleton]; constructor
            · intro hw; by_contra hwU
              obtain ⟨hwZ, hw5⟩ := mem_filter.mp hw
              have hwP4 : w ∈ P4 := by
                rw [hZeq] at hwZ; simp only [P4, mem_insert, mem_singleton] at hwZ ⊢
                rcases hwZ with rfl | rfl | rfl | rfl | rfl
                · exact (hwU rfl).elim
                · simp
                · simp
                · simp
                · simp
              have : w ∈ F4 := mem_filter.mpr ⟨hwP4, by rw [hB0_eq w hwZ, hw5]⟩
              rw [hF4_eq] at this; exact notMem_empty w this
            · rintro rfl; exact hU_in
          left; rw [hH5_eq, card_singleton]
        · by_cases h2 : F4.card = 2
          · have hU5 := (hU02 (Or.inr h2)).2
            have hU_in : U ∈ H5 := mem_filter.mpr ⟨hUZ, hU5⟩
            have hge3 : 3 ≤ H5.card := by
              have hsub : insert U F4 ⊆ H5 := insert_subset hU_in hF4_sub
              have := card_le_card hsub; rw [card_insert_of_notMem hU_notF4, h2] at this; exact this
            right; omega
          · -- Only `F4.card = 3` remains, and `F4.card ≤ H5.card < 4`, so `H5.card = 3`!
            right; omega
      rcases hH5_cases with hH5_1 | hH5_3
      · -- `H5.card = 1` (`F4.card = 0`): all 4 paired vertices have `k = 4`, each sees only `{x, U, mate}` inside `insert x A_x`,
        -- hence has an outside even neighbor `f`! Activating `f` eliminates `j = 0` (since `U` is the sole 5, yet reduced leaf must be unpaired)!
        have hF4_0 : F4.card = 0 := by
          by_contra hne0
          have h2 : F4.card = 2 ∨ F4.card = 3 := by omega
          omega
        have hU5 := (hU02 (Or.inl hF4_0)).2
        have hU_in : U ∈ H5 := mem_filter.mpr ⟨hUZ, hU5⟩
        have hH5_eq : H5 = {U} := (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hU_in) (by simp [hH5_1])).symm
        -- Pick `u1`: it has `k_{u1} = 4`, misses `v1` and `v2`, so `evenNbr G u1 ∩ insert x A_x ⊆ {x, U, u2}` (size ≤ 3)!
        have hu1_k4 : (evenNbr G u1).card = 4 := by
          have h1 := (crossing_failure_structure hx5 (fun z hz => by have := hno_5_6 x hx hx5 z hz; rw [hB0_eq z hz]; omega)
            (fun z hz h4 => h5_deg3 x hx hx5 z hz (by have := hno_5_6 x hx hx5 z hz; rw [hB0_eq z hz] at h4; omega))
            hu1 hu2 hv1 hv2 hu12 huv11 huv12 huv21 huv22 hv12
            (fun a b hs => by intro h; exact hfail_p ⟨a, b, hs, h.1, h.2⟩)).choose_spec
          have hBu1_le3 : (B0 u1).card ≤ 3 := by
            by_contra h4; have h4' : (B0 u1).card = 4 := by have := hno_5_6 x hx hx5 u1 hu1; rw [hB0_eq u1 hu1] at *; omega
            have : 0 < F4.card := Finset.card_pos.mpr ⟨u1, mem_filter.mpr ⟨by simp [P4], h4'⟩⟩; omega
          have hno_u1v1 : ¬ G.Adj u1 v1 := fun hadj => by
            have hBv1_le3 : (B0 v1).card ≤ 3 := by
              by_contra h4; have h4' : (B0 v1).card = 4 := by have := hno_5_6 x hx hx5 v1 hv1; rw [hB0_eq v1 hv1] at *; omega
              have : 0 < F4.card := Finset.card_pos.mpr ⟨v1, mem_filter.mpr ⟨by simp [P4], h4'⟩⟩; omega
            exact hfail_p ⟨u1, v1, Or.inl ⟨by simp, by simp⟩, by rw [if_pos hadj]; omega, by rw [if_pos hadj]; omega⟩
          have hBu1_ge3 : 3 ≤ (B0 u1).card := by
            by_contra hlt; have hBv1_le3 : (B0 v1).card ≤ 3 := by
              by_contra h4; have h4' : (B0 v1).card = 4 := by have := hno_5_6 x hx hx5 v1 hv1; rw [hB0_eq v1 hv1] at *; omega
              have : 0 < F4.card := Finset.card_pos.mpr ⟨v1, mem_filter.mpr ⟨by simp [P4], h4'⟩⟩; omega
            exact hfail_p ⟨v1, u1, Or.inr ⟨by simp, by simp⟩, by split_ifs <;> omega, by split_ifs <;> omega⟩
          rw [hB0_eq u1 hu1] at hBu1_le3 hBu1_ge3; omega
        have hno_u1v : ¬ G.Adj u1 v1 ∧ ¬ G.Adj u1 v2 := by
          constructor <;> intro hadj
          · have hBu1 : (B0 u1).card = 3 := by rw [hB0_eq u1 hu1, hu1_k4]
            have hBv : (B0 v1).card ≤ 4 := by have := hno_5_6 x hx hx5 v1 hv1; rw [hB0_eq v1 hv1]; omega
            exact hfail_p ⟨v1, u1, Or.inr ⟨by simp, by simp⟩, by rw [if_pos hadj.symm]; omega, by rw [if_pos hadj.symm]; omega⟩
          · have hBu1 : (B0 u1).card = 3 := by rw [hB0_eq u1 hu1, hu1_k4]
            have hBv : (B0 v2).card ≤ 4 := by have := hno_5_6 x hx hx5 v2 hv2; rw [hB0_eq v2 hv2]; omega
            exact hfail_p ⟨v2, u1, Or.inr ⟨by simp, by simp⟩, by rw [if_pos hadj.symm]; omega, by rw [if_pos hadj.symm]; omega⟩
        have hinter_sub : evenNbr G u1 ∩ insert x (evenNbr G x) ⊆ {x, U, u2} := fun w hw => by
          obtain ⟨hw1, hwS⟩ := mem_inter.mp hw
          rcases mem_insert.mp hwS with rfl | hwA
          · simp
          · rw [hZeq] at hwA; simp only [mem_insert, mem_singleton] at hwA ⊢
            rcases hwA with rfl | rfl | rfl | rfl | rfl
            · simp
            · exact (evenNbr_not_mem_self w hw1).elim
            · simp
            · exact (hno_u1v.1 (mem_evenNbr_iff_bs.mp hw1).1).elim
            · exact (hno_u1v.2 (mem_evenNbr_iff_bs.mp hw1).1).elim
        have hpos_out : 0 < (evenNbr G u1 \ insert x (evenNbr G x)).card := by
          have := Finset.card_sdiff_add_card_inter (evenNbr G u1) (insert x (evenNbr G x))
          have := (card_le_card hinter_sub).trans (by
            calc ({x, U, u2} : Finset V).card ≤ ({U, u2} : Finset V).card + 1 := card_insert_le _ _
              _ ≤ 3 := by have := card_insert_le U ({u2} : Finset V); simp at this; omega)
          omega
        obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos_out
        obtain ⟨hf_u1, hf_out⟩ := mem_sdiff.mp hf
        have hfE : f ∈ evenActive G := (mem_evenNbr_iff_bs.mp hf_u1).2
        let Bf : V → Finset V := fun z => ((evenNbr G z).erase x).erase f
        have hfail1 : ¬ CrossingTest G (evenNbr G x) Bf := hno1Leaf5 x hx hx5 f hfE hf_out
        simp only [CrossingTest, not_forall] at hfail1
        obtain ⟨a1, a2, b1, b2, ha1, ha2, hb1, hb2, ha12, hab11, hab12, hab21, hab22, hb12, hfail1_p⟩ := hfail1
        have hBf_eq : ∀ z ∈ evenNbr G x, (Bf z).card = (evenNbr G z).card - 1 - (if G.Adj z f then 1 else 0) := fun z hz => by
          have hzx : x ∈ evenNbr G z := evenNbr_symm hx hz
          have hfx : f ≠ x := fun h => hf_out (h.symm ▸ mem_insert_self x (evenNbr G x))
          dsimp only [Bf]
          by_cases hzf : G.Adj z f
          · rw [if_pos hzf, card_erase_of_mem (mem_erase.mpr ⟨hfx, mem_evenNbr_iff_bs.mpr ⟨hzf, hfE⟩⟩), card_erase_of_mem hzx]
          · rw [if_neg hzf, erase_eq_of_notMem (fun h => hzf (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).1), card_erase_of_mem hzx]; omega
        obtain ⟨U', hU'Z, hZeq', hU'a1, hU'a2, hU'b1, hU'b2, hne1', hU'02, _⟩ :=
          hU_sees_all x hx hx5 Bf
            (fun z hz => by have := hno_5_6 x hx hx5 z hz; rw [hBf_eq z hz]; split_ifs <;> omega)
            (fun z hz h4 => by have := hno_5_6 x hx hx5 z hz; rw [hBf_eq z hz] at h4; split_ifs at h4 <;> omega)
            (fun z hz h3 => by rw [hBf_eq z hz] at h3; split_ifs at h3 <;> omega)
            a1 a2 b1 b2 ha1 ha2 hb1 hb2 ha12 hab11 hab12 hab21 hab22 hb12
            (fun a b hs => by intro h; exact hfail1_p ⟨a, b, hs, h.1, h.2⟩)
        let P4' : Finset V := {a1, a2, b1, b2}
        let F4' : Finset V := P4'.filter fun w => (Bf w).card = 4
        change F4'.card ≠ 1 at hne1'
        have hF4'_sub : F4' ⊆ H5 := fun w hw => by
          obtain ⟨hwP, hBw4⟩ := mem_filter.mp hw
          have hwZ : w ∈ evenNbr G x := by
            rw [hZeq']; simp only [P4', mem_insert, mem_singleton] at hwP ⊢
            rcases hwP with rfl | rfl | rfl | rfl <;> simp
          exact mem_filter.mpr ⟨hwZ, by have := hno_5_6 x hx hx5 w hwZ; rw [hBf_eq w hwZ] at hBw4; split_ifs at hBw4 <;> omega⟩
        have hF4'_0 : F4'.card = 0 := by
          have := (card_le_card hF4'_sub).trans (le_of_eq hH5_1); omega
        -- `F4'.card = 0` forces `U' ∈ H5 = {U}`, so `U' = U`, hence `u1 ∈ P4'` has `(Bf u1).card = 3`, contradicting `(Bf u1).card = 2`!
        have hU'5 : (evenNbr G U').card = 5 := (hU'02 (Or.inl hF4'_0)).2
        have hU'_eq : U' = U := mem_singleton.mp (hH5_eq ▸ mem_filter.mpr ⟨hU'Z, hU'5⟩)
        have hu1_P4' : u1 ∈ P4' := by
          have hmem : u1 ∈ ({U', a1, a2, b1, b2} : Finset V) := hZeq' ▸ hu1
          rw [hU'_eq] at hmem; simp only [P4', mem_insert, mem_singleton] at hmem ⊢
          rcases hmem with h | h | h | h | h
          · exact (hUu1 h.symm).elim
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        have hBf_u1 : (Bf u1).card = 2 := by
          rw [hBf_eq u1 hu1, hu1_k4, if_pos (mem_evenNbr_iff_bs.mp hf_u1).1]
        have hF4'_all3 := (crossing_failure_structure hx5
          (fun z hz => by have := hno_5_6 x hx hx5 z hz; rw [hBf_eq z hz]; split_ifs <;> omega)
          (fun z hz h4 => h5_deg3 x hx hx5 z hz (by have := hno_5_6 x hx hx5 z hz; rw [hBf_eq z hz] at h4; split_ifs at h4 <;> omega))
          ha1 ha2 hb1 hb2 ha12 hab11 hab12 hab21 hab22 hb12
          (fun a b hs => by intro h; exact hfail1_p ⟨a, b, hs, h.1, h.2⟩)).choose_spec.2.2.2.2.2.2.2.2.1 hF4'_0 u1 hu1_P4'
        omega
      · -- `H5.card = 3`: either all 3 fives see every other leaf of `evenNbr G x` (crossing wins unaugmented!)
        -- or some five `y ∈ H5` has an outside even neighbor `f`; activating `f` gives a contradiction!
        by_cases hall_see : ∀ y ∈ H5, ∀ w ∈ evenNbr G x, y ≠ w → G.Adj y w
        · -- Every vertex in `H5` (`card = 3`) sees all 4 other vertices of `evenNbr G x`, and at least 2 of `P4` are in `H5` and at least 1 of `P4` is NOT in `H5`!
          have hP4_sub : P4 ⊆ evenNbr G x := fun w hw => by
            rw [hZeq]; simp only [P4, mem_insert, mem_singleton] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp
          have hcard4 : P4.card = 4 := by
            dsimp only [P4]; rw [card_insert_of_notMem (by simp [hu12, huv11, huv12]),
              card_insert_of_notMem (by simp [huv21, huv22]), card_pair hv12]
          -- At least one vertex `b ∈ P4` is NOT in `H5` (since `H5.card = 3 < 4 = P4.card`)!
          have hpos_b : 0 < (P4 \ H5).card := by
            have := Finset.card_sdiff_add_card_inter P4 H5
            have := (card_le_card (inter_subset_right (s₁ := P4) (s₂ := H5))).trans (le_of_eq hH5_3); omega
          obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos_b
          obtain ⟨hbP4, hb_notH5⟩ := mem_sdiff.mp hb
          have hbZ := hP4_sub hbP4
          have hBb_le3 : (B0 b).card ≤ 3 := by
            have := hno_5_6 x hx hx5 b hbZ; have := hB0_eq b hbZ
            have hne5 : (evenNbr G b).card ≠ 5 := fun h => hb_notH5 (mem_filter.mpr ⟨hbZ, h⟩)
            omega
          -- And at least 2 vertices of `P4` lie in `H5`! Can both be on `b`'s side?
          -- Look at the opposite pair of `b`! If EITHER opposite vertex `a` lies in `H5`, `hall_see` gives `G.Adj a b`, winning `(F)`!
          -- Otherwise BOTH opposite vertices are NOT in `H5`, meaning `(P4 \ H5).card ≥ 3`, so `P4 ∩ H5` has card ≤ 1, so `H5 \ P4` has card ≥ 2, impossible since `(evenNbr G x \ P4).card = 1`!
          have hopp_hit : ∃ a ∈ P4, a ∈ H5 ∧
              ((a ∈ ({u1, u2} : Finset V) ∧ b ∈ ({v1, v2} : Finset V)) ∨
               (a ∈ ({v1, v2} : Finset V) ∧ b ∈ ({u1, u2} : Finset V))) := by
            by_contra hno; push Not at hno
            have hsub : H5 ⊆ insert U (if b ∈ ({u1, u2} : Finset V) then ({u1, u2} : Finset V).erase b else ({v1, v2} : Finset V).erase b) := by
              intro w hw
              have hwZ := (mem_filter.mp hw).1
              by_cases hwU : w = U; exact mem_insert.mpr (Or.inl hwU)
              apply mem_insert_of_mem
              have hwP4 : w ∈ P4 := by
                rw [hZeq] at hwZ; simp only [P4, mem_insert, mem_singleton] at hwZ ⊢
                rcases hwZ with rfl | rfl | rfl | rfl | rfl; exact (hwU rfl).elim; simp; simp; simp; simp
              have hwb : w ≠ b := fun h => hb_notH5 (h ▸ hw)
              by_cases hbu : b ∈ ({u1, u2} : Finset V)
              · rw [if_pos hbu]; refine mem_erase.mpr ⟨hwb, ?_⟩
                by_contra hwu
                have hwv : w ∈ ({v1, v2} : Finset V) := mem_pair_of_four_not_left hwP4 hwu
                exact (hno w hwP4 hw).2 hwv hbu
              · rw [if_neg hbu]; refine mem_erase.mpr ⟨hwb, ?_⟩
                have hbv : b ∈ ({v1, v2} : Finset V) := mem_pair_of_four_not_left hbP4 hbu
                by_contra hwv
                have hwu : w ∈ ({u1, u2} : Finset V) := mem_pair_of_four_not_right hwP4 hwv
                exact (hno w hwP4 hw).1 hwu hbv
            have hle2 : H5.card ≤ 2 := by
              refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
              split_ifs with hbu
              · rw [card_erase_of_mem hbu, card_pair hu12]
              · have hbv : b ∈ ({v1, v2} : Finset V) := mem_pair_of_four_not_left hbP4 hbu
                rw [card_erase_of_mem hbv, card_pair hv12]
            omega
          obtain ⟨a, haP4, haH5, hside⟩ := hopp_hit
          have hab : a ≠ b := fun h => hb_notH5 (h ▸ haH5)
          have hadj : G.Adj a b := hall_see a haH5 b hbZ hab
          have hBa : (B0 a).card ≤ 4 := by have := hno_5_6 x hx hx5 a (hP4_sub haP4); rw [hB0_eq a (hP4_sub haP4)]; omega
          exact hfail_p ⟨a, b, hside, by rw [if_pos hadj]; omega, by rw [if_pos hadj]; omega⟩
        · -- Some `y ∈ H5` misses some `w0 ∈ evenNbr G x`, so `y` has an even neighbor `f ∉ insert x (evenNbr G x)`!
          push Not at hall_see
          obtain ⟨y, hyH5, w0, hw0Z, hyw0, hno_yw0⟩ := hall_see
          obtain ⟨hyZ, hy5⟩ := mem_filter.mp hyH5
          have hinter_sub : evenNbr G y ∩ insert x (evenNbr G x) ⊆ insert x ((evenNbr G x).erase y |>.erase w0) := fun t ht => by
            obtain ⟨ht_y, htS⟩ := mem_inter.mp ht
            rcases mem_insert.mp htS with rfl | htA
            · simp
            · apply mem_insert_of_mem
              exact mem_erase.mpr ⟨fun h => hno_yw0 (h ▸ (mem_evenNbr_iff_bs.mp ht_y).1),
                mem_erase.mpr ⟨fun h => evenNbr_not_mem_self y (h ▸ ht_y), htA⟩⟩
          have hpos_out : 0 < (evenNbr G y \ insert x (evenNbr G x)).card := by
            have := Finset.card_sdiff_add_card_inter (evenNbr G y) (insert x (evenNbr G x))
            have hle4 : (evenNbr G y ∩ insert x (evenNbr G x)).card ≤ 4 := by
              refine (card_le_card hinter_sub).trans ((card_insert_le _ _).trans ?_)
              rw [card_erase_of_mem (mem_erase.mpr ⟨hyw0.symm, hw0Z⟩), card_erase_of_mem hyZ, hx5]
            omega
          obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos_out
          obtain ⟨hf_y, hf_out⟩ := mem_sdiff.mp hf
          have hfE : f ∈ evenActive G := (mem_evenNbr_iff_bs.mp hf_y).2
          let Bf : V → Finset V := fun z => ((evenNbr G z).erase x).erase f
          have hfail1 : ¬ CrossingTest G (evenNbr G x) Bf := hno1Leaf5 x hx hx5 f hfE hf_out
          simp only [CrossingTest, not_forall] at hfail1
          obtain ⟨a1, a2, b1, b2, ha1, ha2, hb1, hb2, ha12, hab11, hab12, hab21, hab22, hb12, hfail1_p⟩ := hfail1
          have hBf_eq : ∀ z ∈ evenNbr G x, (Bf z).card = (evenNbr G z).card - 1 - (if G.Adj z f then 1 else 0) := fun z hz => by
            have hzx : x ∈ evenNbr G z := evenNbr_symm hx hz
            have hfx : f ≠ x := fun h => hf_out (h.symm ▸ mem_insert_self x (evenNbr G x))
            dsimp only [Bf]
            by_cases hzf : G.Adj z f
            · rw [if_pos hzf, card_erase_of_mem (mem_erase.mpr ⟨hfx, mem_evenNbr_iff_bs.mpr ⟨hzf, hfE⟩⟩), card_erase_of_mem hzx]
            · rw [if_neg hzf, erase_eq_of_notMem (fun h => hzf (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).1), card_erase_of_mem hzx]; omega
          obtain ⟨U', hU'Z, hZeq', hU'a1, hU'a2, hU'b1, hU'b2, hne1', hU'02, _⟩ :=
            hU_sees_all x hx hx5 Bf
              (fun z hz => by have := hno_5_6 x hx hx5 z hz; rw [hBf_eq z hz]; split_ifs <;> omega)
              (fun z hz h4 => by have := hno_5_6 x hx hx5 z hz; rw [hBf_eq z hz] at h4; split_ifs at h4 <;> omega)
              (fun z hz h3 => by rw [hBf_eq z hz] at h3; split_ifs at h3 <;> omega)
              a1 a2 b1 b2 ha1 ha2 hb1 hb2 ha12 hab11 hab12 hab21 hab22 hb12
              (fun a b hs => by intro h; exact hfail1_p ⟨a, b, hs, h.1, h.2⟩)
          let P4' : Finset V := {a1, a2, b1, b2}
          let F4' : Finset V := P4'.filter fun w => (Bf w).card = 4
          change F4'.card ≠ 1 at hne1'
          -- `y` has `(Bf y).card = 3` and sees ≥ 3 other vertices of `evenNbr G x`, so `y` CANNOT be paired (else crossing wins)!
          have hBy3 : (Bf y).card = 3 := by rw [hBf_eq y hyZ, hy5, if_pos (mem_evenNbr_iff_bs.mp hf_y).1]
          have hy_eq_U' : y = U' := by
            by_contra hyU'
            have hyP4' : y ∈ P4' := by
              rw [hZeq'] at hyZ; simp only [P4', mem_insert, mem_singleton] at hyZ ⊢
              rcases hyZ with h | h | h | h | h; exact (hyU' h).elim; simp [h]; simp [h]; simp [h]; simp [h]
            have hdeg3 := h5_deg3 x hx hx5 y hyZ hy5
            -- If `y ∈ P4'`, it must see at least one opposite vertex `a`, which wins `(F)`!
            have hex_opp : ∃ a ∈ P4', G.Adj y a ∧
                ((a ∈ ({a1, a2} : Finset V) ∧ y ∈ ({b1, b2} : Finset V)) ∨
                 (a ∈ ({b1, b2} : Finset V) ∧ y ∈ ({a1, a2} : Finset V))) := by
              by_contra hno; push Not at hno
              have hsub : (evenNbr G x).filter (fun w => G.Adj y w) ⊆
                  insert U' (if y ∈ ({a1, a2} : Finset V) then ({a1, a2} : Finset V).erase y else ({b1, b2} : Finset V).erase y) := by
                intro w hw; obtain ⟨hwZ, hyw⟩ := mem_filter.mp hw
                by_cases hwU' : w = U'; exact mem_insert.mpr (Or.inl hwU')
                apply mem_insert_of_mem
                have hwP4' : w ∈ P4' := by
                  rw [hZeq'] at hwZ; simp only [P4', mem_insert, mem_singleton] at hwZ ⊢
                  rcases hwZ with h | h | h | h | h; exact (hwU' h).elim; simp [h]; simp [h]; simp [h]; simp [h]
                by_cases hy_a : y ∈ ({a1, a2} : Finset V)
                · rw [if_pos hy_a]; refine mem_erase.mpr ⟨hyw.ne.symm, ?_⟩
                  by_contra hwa
                  have hwb : w ∈ ({b1, b2} : Finset V) := mem_pair_of_four_not_left hwP4' hwa
                  exact (hno w hwP4' hyw).2 hwb hy_a
                · rw [if_neg hy_a]; refine mem_erase.mpr ⟨hyw.ne.symm, ?_⟩
                  have hy_b : y ∈ ({b1, b2} : Finset V) := mem_pair_of_four_not_left hyP4' hy_a
                  by_contra hwb
                  have hwa : w ∈ ({a1, a2} : Finset V) := mem_pair_of_four_not_right hwP4' hwb
                  exact (hno w hwP4' hyw).1 hwa hy_b
              have hle2 : ((evenNbr G x).filter fun w => G.Adj y w).card ≤ 2 := by
                refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
                split_ifs with hy_a
                · rw [card_erase_of_mem hy_a, card_pair ha12]
                · have hy_b : y ∈ ({b1, b2} : Finset V) := mem_pair_of_four_not_left hyP4' hy_a
                  rw [card_erase_of_mem hy_b, card_pair hb12]
              omega
            obtain ⟨a, haP4', hya, hside⟩ := hex_opp
            have haZ : a ∈ evenNbr G x := by
              rw [hZeq']; simp only [P4', mem_insert, mem_singleton] at haP4' ⊢; rcases haP4' with rfl | rfl | rfl | rfl <;> simp
            have hBa4 : (Bf a).card ≤ 4 := by have := hno_5_6 x hx hx5 a haZ; rw [hBf_eq a haZ]; split_ifs <;> omega
            exact hfail1_p ⟨a, y, hside, by rw [if_pos hya.symm]; omega, by rw [if_pos hya.symm]; omega⟩
          -- Now `U' = y`, so `F4' ⊆ H5.erase y`, card `≤ 2`, hence `F4'.card ∈ {0, 2}`!
          have hF4'_sub : F4' ⊆ H5.erase y := fun w hw => by
            obtain ⟨hwP, hBw4⟩ := mem_filter.mp hw
            have hwZ : w ∈ evenNbr G x := by
              rw [hZeq']; simp only [P4', mem_insert, mem_singleton] at hwP ⊢; rcases hwP with rfl | rfl | rfl | rfl <;> simp
            have hwy : w ≠ y := fun h => by
              rw [hy_eq_U'] at h; subst h
              simp only [P4', mem_insert, mem_singleton] at hwP
              rcases hwP with h' | h' | h' | h'
              · exact hU'a1 h'
              · exact hU'a2 h'
              · exact hU'b1 h'
              · exact hU'b2 h'
            exact mem_erase.mpr ⟨hwy, mem_filter.mpr ⟨hwZ, by have := hno_5_6 x hx hx5 w hwZ; rw [hBf_eq w hwZ] at hBw4; split_ifs at hBw4 <;> omega⟩⟩
          have hF4'_le2 : F4'.card ≤ 2 := (card_le_card hF4'_sub).trans (by rw [card_erase_of_mem hyH5, hH5_3])
          have h02 : F4'.card = 0 ∨ F4'.card = 2 := by omega
          -- `hU'02` forces `U' = y` to see ALL 4 vertices of `P4'`, contradicting `¬ G.Adj y w0`!
          have hw0_P4' : w0 ∈ P4' := by
            rw [hZeq'] at hw0Z; simp only [P4', mem_insert, mem_singleton] at hw0Z ⊢
            rcases hw0Z with h | h | h | h | h
            · exact (hyw0 (hy_eq_U'.trans h.symm)).elim
            · simp [h]
            · simp [h]
            · simp [h]
            · simp [h]
          exact hno_yw0 (hy_eq_U' ▸ (hU'02 h02).1 w0 hw0_P4')
    -- Now prove the `h = 4` clique-of-5 structure lemma for ANY `k = 5` vertex with `H5.card = 4`!
    have h4_clique : ∀ x ∈ evenActive G, (evenNbr G x).card = 5 →
        ((evenNbr G x).filter fun y => (evenNbr G y).card = 5).card = 4 →
        ∃ f ∈ evenNbr G x,
          (evenNbr G f).card ≤ 3 ∧
          (∀ u ∈ insert x ((evenNbr G x).erase f),
            (evenNbr G u).card = 5 ∧
            ∀ v ∈ insert x ((evenNbr G x).erase f), u ≠ v → G.Adj u v) := by
      intro x hx hx5 hH4_c
      let H5 := (evenNbr G x).filter fun y => (evenNbr G y).card = 5
      have hsdiff1 : (evenNbr G x \ H5).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (filter_subset _ _), hx5, hH4_c]
      obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp hsdiff1
      obtain ⟨hfZ, hf_not5⟩ := mem_sdiff.mp (hf_eq ▸ mem_singleton_self f)
      have hH5_eq : H5 = (evenNbr G x).erase f := by
        ext w; constructor
        · intro hw; exact mem_erase.mpr ⟨fun h => hf_not5 (h ▸ hw), (mem_filter.mp hw).1⟩
        · intro hw; obtain ⟨hwf, hwZ⟩ := mem_erase.mp hw
          by_contra hnot; exact hwf (mem_singleton.mp (hf_eq ▸ mem_sdiff.mpr ⟨hwZ, hnot⟩))
      have hkf_le4 : (evenNbr G f).card ≤ 4 := by
        have := hno_5_6 x hx hx5 f hfZ; have : (evenNbr G f).card ≠ 5 := fun h => hf_not5 (mem_filter.mpr ⟨hfZ, h⟩); omega
      -- Some `y ∈ H5` misses `f` (since `f` sees `x` and `k_f ≤ 4`, so `f` sees at most 3 of the 4 vertices of `H5`)!
      have hex_miss : ∃ y ∈ H5, ¬ G.Adj y f := by
        by_contra hall; push Not at hall
        have hsub : insert x H5 ⊆ evenNbr G f := by
          intro w hw; rcases mem_insert.mp hw with rfl | hw5
          · exact evenNbr_symm hx hfZ
          · exact mem_evenNbr_iff_bs.mpr ⟨(hall w hw5).symm, (mem_evenNbr_iff_bs.mp (mem_filter.mp hw5).1).2⟩
        have hx_not5 : x ∉ H5 := fun h => evenNbr_not_mem_self x (mem_filter.mp h).1
        have := card_le_card hsub; rw [card_insert_of_notMem hx_not5, hH4_c] at this; omega
      obtain ⟨y, hyH5, hno_yf⟩ := hex_miss
      obtain ⟨hyZ, hy5⟩ := mem_filter.mp hyH5
      -- `y` sees the other 3 vertices of `H5` (`h5_deg3`) and misses `f`, so `y` has a unique even neighbor `w` outside `insert x A_x`!
      have hpos_out : 0 < (evenNbr G y \ insert x (evenNbr G x)).card := by
        have hsub : evenNbr G y ∩ insert x (evenNbr G x) ⊆ insert x (H5.erase y) := fun t ht => by
          obtain ⟨hty, htS⟩ := mem_inter.mp ht
          rcases mem_insert.mp htS with rfl | htA
          · simp
          · apply mem_insert_of_mem
            have htf : t ≠ f := fun h => hno_yf (h ▸ (mem_evenNbr_iff_bs.mp hty).1)
            exact mem_erase.mpr ⟨fun h => evenNbr_not_mem_self y (h ▸ hty), hH5_eq.symm ▸ mem_erase.mpr ⟨htf, htA⟩⟩
        have := Finset.card_sdiff_add_card_inter (evenNbr G y) (insert x (evenNbr G x))
        have hle4 : (evenNbr G y ∩ insert x (evenNbr G x)).card ≤ 4 :=
          (card_le_card hsub).trans ((card_insert_le _ _).trans (by rw [card_erase_of_mem hyH5, hH4_c]))
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos_out
      obtain ⟨hw_y, hw_out⟩ := mem_sdiff.mp hw
      have hwE : w ∈ evenActive G := (mem_evenNbr_iff_bs.mp hw_y).2
      -- Activate `w`: `y` drops to `B_w(y) = 3` and sees 3 of `A_x`, so `y` MUST be unpaired (`U' = y`)!
      let Bw : V → Finset V := fun z => ((evenNbr G z).erase x).erase w
      have hfail1 : ¬ CrossingTest G (evenNbr G x) Bw := hno1Leaf5 x hx hx5 w hwE hw_out
      simp only [CrossingTest, not_forall] at hfail1
      obtain ⟨a1, a2, b1, b2, ha1, ha2, hb1, hb2, ha12, hab11, hab12, hab21, hab22, hb12, hfail1_p⟩ := hfail1
      have hBw_eq : ∀ z ∈ evenNbr G x, (Bw z).card = (evenNbr G z).card - 1 - (if G.Adj z w then 1 else 0) := fun z hz => by
        have hzx : x ∈ evenNbr G z := evenNbr_symm hx hz
        have hwx : w ≠ x := fun h => hw_out (h.symm ▸ mem_insert_self x (evenNbr G x))
        dsimp only [Bw]
        by_cases hzw : G.Adj z w
        · rw [if_pos hzw, card_erase_of_mem (mem_erase.mpr ⟨hwx, mem_evenNbr_iff_bs.mpr ⟨hzw, hwE⟩⟩), card_erase_of_mem hzx]
        · rw [if_neg hzw, erase_eq_of_notMem (fun h => hzw (mem_evenNbr_iff_bs.mp (mem_of_mem_erase h)).1), card_erase_of_mem hzx]; omega
      obtain ⟨U', hU'Z, hZeq', hU'a1, hU'a2, hU'b1, hU'b2, hne1', hU'02, hU'3⟩ :=
        hU_sees_all x hx hx5 Bw
          (fun z hz => by have := hno_5_6 x hx hx5 z hz; rw [hBw_eq z hz]; split_ifs <;> omega)
          (fun z hz h4 => by have := hno_5_6 x hx hx5 z hz; rw [hBw_eq z hz] at h4; split_ifs at h4 <;> omega)
          (fun z hz h3 => by rw [hBw_eq z hz] at h3; split_ifs at h3 <;> omega)
          a1 a2 b1 b2 ha1 ha2 hb1 hb2 ha12 hab11 hab12 hab21 hab22 hb12
          (fun a b hs => by intro h; exact hfail1_p ⟨a, b, hs, h.1, h.2⟩)
      let P4' : Finset V := {a1, a2, b1, b2}
      let F4' : Finset V := P4'.filter fun t => (Bw t).card = 4
      change F4'.card ≠ 1 at hne1'
      -- `y` has `Bw = 3` and sees ≥ 3 other leaves of `evenNbr G x`, so `y = U'`!
      have hy_eq_U' : y = U' := by
        by_contra hyU'
        have hyP4' : y ∈ P4' := by
          rw [hZeq'] at hyZ; simp only [P4', mem_insert, mem_singleton] at hyZ ⊢
          rcases hyZ with h | h | h | h | h; exact (hyU' h).elim; simp [h]; simp [h]; simp [h]; simp [h]
        have hBy3 : (Bw y).card = 3 := by rw [hBw_eq y hyZ, hy5, if_pos (mem_evenNbr_iff_bs.mp hw_y).1]
        have hdeg3 := h5_deg3 x hx hx5 y hyZ hy5
        have hex_opp : ∃ a ∈ P4', G.Adj y a ∧
            ((a ∈ ({a1, a2} : Finset V) ∧ y ∈ ({b1, b2} : Finset V)) ∨
             (a ∈ ({b1, b2} : Finset V) ∧ y ∈ ({a1, a2} : Finset V))) := by
          by_contra hno; push Not at hno
          have hsub : (evenNbr G x).filter (fun t => G.Adj y t) ⊆
              insert U' (if y ∈ ({a1, a2} : Finset V) then ({a1, a2} : Finset V).erase y else ({b1, b2} : Finset V).erase y) := by
            intro t ht; obtain ⟨htZ, hyt⟩ := mem_filter.mp ht
            by_cases htU' : t = U'; exact mem_insert.mpr (Or.inl htU')
            apply mem_insert_of_mem
            have htP4' : t ∈ P4' := by
              rw [hZeq'] at htZ; simp only [P4', mem_insert, mem_singleton] at htZ ⊢
              rcases htZ with h | h | h | h | h; exact (htU' h).elim; simp [h]; simp [h]; simp [h]; simp [h]
            by_cases hy_a : y ∈ ({a1, a2} : Finset V)
            · rw [if_pos hy_a]; refine mem_erase.mpr ⟨hyt.ne.symm, ?_⟩
              by_contra hta
              have htb : t ∈ ({b1, b2} : Finset V) := mem_pair_of_four_not_left htP4' hta
              exact (hno t htP4' hyt).2 htb hy_a
            · rw [if_neg hy_a]; refine mem_erase.mpr ⟨hyt.ne.symm, ?_⟩
              have hy_b : y ∈ ({b1, b2} : Finset V) := mem_pair_of_four_not_left hyP4' hy_a
              by_contra htb
              have hta : t ∈ ({a1, a2} : Finset V) := mem_pair_of_four_not_right htP4' htb
              exact (hno t htP4' hyt).1 hta hy_b
          have hle2 : ((evenNbr G x).filter fun t => G.Adj y t).card ≤ 2 := by
            refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
            split_ifs with hy_a
            · rw [card_erase_of_mem hy_a, card_pair ha12]
            · have hy_b : y ∈ ({b1, b2} : Finset V) := mem_pair_of_four_not_left hyP4' hy_a
              rw [card_erase_of_mem hy_b, card_pair hb12]
          omega
        obtain ⟨a, haP4', hya, hside⟩ := hex_opp
        have haZ : a ∈ evenNbr G x := by
          rw [hZeq']; simp only [P4', mem_insert, mem_singleton] at haP4' ⊢; rcases haP4' with rfl | rfl | rfl | rfl <;> simp
        have hBa4 : (Bw a).card ≤ 4 := by have := hno_5_6 x hx hx5 a haZ; rw [hBw_eq a haZ]; split_ifs <;> omega
        exact hfail1_p ⟨a, y, hside, by rw [if_pos hya.symm]; omega, by rw [if_pos hya.symm]; omega⟩
      -- Since `y = U'` misses `f ∈ P4'`, `F4'.card` CANNOT be `0` or `2` -> MUST be `3`!
      have hf_P4' : f ∈ P4' := by
        rw [hZeq'] at hfZ; simp only [P4', mem_insert, mem_singleton] at hfZ ⊢
        rcases hfZ with h | h | h | h | h
        · exact (hf_not5 (h.symm ▸ hy_eq_U' ▸ hyH5)).elim
        · simp [h]
        · simp [h]
        · simp [h]
        · simp [h]
      have hBf_le3 : (Bw f).card ≤ 3 := by rw [hBw_eq f hfZ]; split_ifs <;> omega
      have hF4'_le3 : F4'.card ≤ 3 := by
        have hsub : F4' ⊆ P4'.erase f := fun t ht => mem_erase.mpr ⟨fun h => by
          have := (mem_filter.mp ht).2; rw [h] at this; omega, (mem_filter.mp ht).1⟩
        have hc4 : P4'.card = 4 := by
          dsimp only [P4']; rw [card_insert_of_notMem (by simp [ha12, hab11, hab12]),
            card_insert_of_notMem (by simp [hab21, hab22]), card_pair hb12]
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hf_P4', hc4])
      have hF4'_3 : F4'.card = 3 := by
        by_contra hne3
        have h02 : F4'.card = 0 ∨ F4'.card = 2 := by omega
        exact hno_yf (hy_eq_U' ▸ (hU'02 h02).1 f hf_P4')
      -- By `hU'3`, BOTH vertices opposite `f` miss `f` AND see every other vertex of `H5`!
      have h3 := hU'3 hF4'_3 f hf_P4' hBf_le3
      -- Hence `f` misses `y` AND both opposite vertices (3 of the 4 vertices of `H5`), so `f` sees AT MOST 1 vertex of `H5`, forcing `k_f ≤ 3` by R9!
      have hf_deg_le1 : ((evenNbr G x).filter fun t => G.Adj f t).card ≤ 1 := by
        have hsub : (evenNbr G x).filter (fun t => G.Adj f t) ⊆
            if f ∈ ({a1, a2} : Finset V) then ({a1, a2} : Finset V).erase f else ({b1, b2} : Finset V).erase f := by
          intro t ht; obtain ⟨htZ, hft⟩ := mem_filter.mp ht
          have htU' : t ≠ U' := fun h => hno_yf (hy_eq_U' ▸ h ▸ hft.symm)
          have htP4' : t ∈ P4' := by
            rw [hZeq'] at htZ; simp only [P4', mem_insert, mem_singleton] at htZ ⊢
            rcases htZ with h | h | h | h | h; exact (htU' h).elim; simp [h]; simp [h]; simp [h]; simp [h]
          by_cases hf_a : f ∈ ({a1, a2} : Finset V)
          · rw [if_pos hf_a]; refine mem_erase.mpr ⟨hft.ne.symm, ?_⟩
            by_contra hta
            have htb : t ∈ ({b1, b2} : Finset V) := mem_pair_of_four_not_left htP4' hta
            exact (h3 t htP4' (Or.inl ⟨hf_a, htb⟩)).1 hft
          · rw [if_neg hf_a]; refine mem_erase.mpr ⟨hft.ne.symm, ?_⟩
            have hf_b : f ∈ ({b1, b2} : Finset V) := mem_pair_of_four_not_left hf_P4' hf_a
            by_contra htb
            have hta : t ∈ ({a1, a2} : Finset V) := mem_pair_of_four_not_right htP4' htb
            exact (h3 t htP4' (Or.inr ⟨hf_b, hta⟩)).1 hft
        refine (card_le_card hsub).trans ?_
        split_ifs with hf_a
        · rw [card_erase_of_mem hf_a, card_pair ha12]
        · have hf_b : f ∈ ({b1, b2} : Finset V) := mem_pair_of_four_not_left hf_P4' hf_a
          rw [card_erase_of_mem hf_b, card_pair hb12]
      have hkf_le3 : (evenNbr G f).card ≤ 3 := by
        by_contra hgt; have hkf4 : (evenNbr G f).card = 4 := by omega
        have := h4_deg2 x hx hx5 f hfZ hkf4; omega
      -- And EVERY vertex in `H5` sees all other vertices of `H5`!
      -- Why? The two opposite vertices see all 3 other `H5` vertices (`h3`), AND `y` sees all 3 other `H5` vertices (`h5_deg3` + `¬ G.Adj y f`)!
      -- The 4th vertex (mate `m` of `f`) sees `y` and both opposite vertices = all 3 other `H5` vertices!
      have hy_sees_H5 : ∀ t ∈ H5, t ≠ y → G.Adj y t := by
        intro t ht hty
        have hsub : (evenNbr G x).filter (fun z => G.Adj y z) ⊆ H5.erase y := fun z hz => by
          obtain ⟨hzZ, hyz⟩ := mem_filter.mp hz
          have hzf : z ≠ f := fun h => hno_yf (h ▸ hyz)
          exact mem_erase.mpr ⟨hyz.ne.symm, hH5_eq.symm ▸ mem_erase.mpr ⟨hzf, hzZ⟩⟩
        have heq : (evenNbr G x).filter (fun z => G.Adj y z) = H5.erase y :=
          Finset.eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hyH5, hH4_c]; exact h5_deg3 x hx hx5 y hyZ hy5)
        exact (mem_filter.mp (heq.symm ▸ mem_erase.mpr ⟨hty, ht⟩)).2
      refine ⟨f, hfZ, hkf_le3, fun u hu => ?_⟩
      have huK_eq : insert x ((evenNbr G x).erase f) = insert x H5 := by rw [← hH5_eq]
      rw [huK_eq] at hu
      refine ⟨?_, fun v hv huv => ?_⟩
      · rcases mem_insert.mp hu with rfl | hu5; exact hx5; exact (mem_filter.mp hu5).2
      · rw [huK_eq] at hv
        rcases mem_insert.mp hu with rfl | hu5
        · rcases mem_insert.mp hv with rfl | hv5; exact (huv rfl).elim; exact (mem_evenNbr_iff_bs.mp (mem_filter.mp hv5).1).1
        · rcases mem_insert.mp hv with rfl | hv5
          · exact (mem_evenNbr_iff_bs.mp (mem_filter.mp hu5).1).1.symm
          · by_cases huy : u = y
            · subst huy; exact hy_sees_H5 v hv5 huv.symm
            · by_cases hvy : v = y
              · subst hvy; exact (hy_sees_H5 u hu5 huv).symm
              · -- Both `u, v ∈ H5.erase y ⊆ P4' \ {f}`: at least one of `u, v` is opposite to `f`!
                have huZ := (mem_filter.mp hu5).1
                have hvZ := (mem_filter.mp hv5).1
                have huf : u ≠ f := fun h => hf_not5 (h ▸ hu5)
                have hvf : v ≠ f := fun h => hf_not5 (h ▸ hv5)
                have huP : u ∈ P4' := by
                  rw [hZeq'] at huZ; simp only [P4', mem_insert, mem_singleton] at huZ ⊢
                  rcases huZ with h | h | h | h | h; exact (huy (h.trans hy_eq_U'.symm)).elim; simp [h]; simp [h]; simp [h]; simp [h]
                have hvP : v ∈ P4' := by
                  rw [hZeq'] at hvZ; simp only [P4', mem_insert, mem_singleton] at hvZ ⊢
                  rcases hvZ with h | h | h | h | h; exact (hvy (h.trans hy_eq_U'.symm)).elim; simp [h]; simp [h]; simp [h]; simp [h]
                by_cases hu_opp : (f ∈ ({a1, a2} : Finset V) ∧ u ∈ ({b1, b2} : Finset V)) ∨
                    (f ∈ ({b1, b2} : Finset V) ∧ u ∈ ({a1, a2} : Finset V))
                · exact (h3 u huP hu_opp).2.2 v hvZ huv.symm hvf
                · have hv_opp : (f ∈ ({a1, a2} : Finset V) ∧ v ∈ ({b1, b2} : Finset V)) ∨
                      (f ∈ ({b1, b2} : Finset V) ∧ v ∈ ({a1, a2} : Finset V)) := by
                    by_cases hfa : f ∈ ({a1, a2} : Finset V)
                    · left; refine ⟨hfa, ?_⟩
                      have hua : u ∈ ({a1, a2} : Finset V) := by
                        by_contra h; exact hu_opp (Or.inl ⟨hfa, mem_pair_of_four_not_left huP h⟩)
                      by_contra hvb
                      have hva : v ∈ ({a1, a2} : Finset V) := mem_pair_of_four_not_right hvP hvb
                      -- `f, u, v` are 3 distinct elements of `{a1, a2}`, impossible!
                      simp only [mem_insert, mem_singleton] at hfa hua hva
                      rcases hfa with rfl | rfl <;> rcases hua with rfl | rfl <;> rcases hva with rfl | rfl <;>
                        first | exact huf rfl | exact hvf rfl | exact huv rfl
                    · have hfb : f ∈ ({b1, b2} : Finset V) := mem_pair_of_four_not_left hf_P4' hfa
                      right; refine ⟨hfb, ?_⟩
                      have hub : u ∈ ({b1, b2} : Finset V) := by
                        by_contra h; exact hu_opp (Or.inr ⟨hfb, mem_pair_of_four_not_right huP h⟩)
                      by_contra hva
                      have hvb : v ∈ ({b1, b2} : Finset V) := mem_pair_of_four_not_left hvP hva
                      simp only [mem_insert, mem_singleton] at hfb hub hvb
                      rcases hfb with rfl | rfl <;> rcases hub with rfl | rfl <;> rcases hvb with rfl | rfl <;>
                        first | exact huf rfl | exact hvf rfl | exact huv rfl
                  exact ((h3 v hvP hv_opp).2.2 u huZ huv huf).symm
    -- Now exclude `h = 4` by constructing `H4TwoLeafConfig G` (contradicting `hnoH4`)!
    intro x hx hx5
    have hge4 := hne0123 x hx hx5
    by_cases h5 : ((evenNbr G x).filter fun y => (evenNbr G y).card = 5).card = 5
    · have heq : (evenNbr G x).filter (fun y => (evenNbr G y).card = 5) = evenNbr G x :=
        Finset.eq_of_subset_of_card_le (filter_subset _ _) (by rw [h5, hx5])
      intro y hy
      have hyf : y ∈ (evenNbr G x).filter (fun y => (evenNbr G y).card = 5) := heq.symm ▸ hy
      exact (mem_filter.mp hyf).2
    · exfalso
      have h4 : ((evenNbr G x).filter fun y => (evenNbr G y).card = 5).card = 4 := by
        have := card_le_card (filter_subset (fun y => (evenNbr G y).card = 5) (evenNbr G x)); omega
      obtain ⟨f, hfZ, hkf_le3, hK_spec⟩ := h4_clique x hx hx5 h4
      let K := insert x ((evenNbr G x).erase f)
      have hK5 : K.card = 5 := by
        rw [card_insert_of_notMem (fun h => evenNbr_not_mem_self x (mem_of_mem_erase h)),
          card_erase_of_mem hfZ, hx5]
      have hK_ev : ∀ u ∈ K, u ∈ evenActive G := fun u hu => by
        rcases mem_insert.mp hu with rfl | hu'
        · exact hx
        · exact (mem_evenNbr_iff_bs.mp (mem_of_mem_erase hu')).2
      -- For every `u ∈ K`, `evenNbr G u \ K` has cardinality 1 (its unique outside contact `c u`)!
      have hK_sub_nbr : ∀ u ∈ K, K.erase u ⊆ evenNbr G u := fun u hu w hw => by
        obtain ⟨hwu, hwK⟩ := mem_erase.mp hw
        exact mem_evenNbr_iff_bs.mpr ⟨(hK_spec u hu).2 w hwK hwu.symm, hK_ev w hwK⟩
      have hcontact_card1 : ∀ u ∈ K, (evenNbr G u \ K).card = 1 := fun u hu => by
        have hinter : evenNbr G u ∩ K = K.erase u :=
          Finset.eq_of_subset_of_card_le
            (fun w hw => mem_erase.mpr ⟨fun h => evenNbr_not_mem_self u (h ▸ (mem_inter.mp hw).1), (mem_inter.mp hw).2⟩)
            (card_le_card (Finset.subset_inter (hK_sub_nbr u hu) (erase_subset u K)))
        have := Finset.card_sdiff_add_card_inter (evenNbr G u) K
        rw [hinter, card_erase_of_mem hu, hK5, (hK_spec u hu).1] at this; omega
      -- Choose `contact u` for every `u ∈ K` (`contact x = f`)!
      have hex_c : ∀ u ∈ K, ∃ c, evenNbr G u \ K = {c} := fun u hu => Finset.card_eq_one.mp (hcontact_card1 u hu)
      let contact : V → V := fun u => if h : u ∈ K then (hex_c u h).choose else x
      have hcontact_eq : ∀ u (hu : u ∈ K), evenNbr G u \ K = {contact u} := fun u hu => by
        dsimp only [contact]; rw [dif_pos hu]; exact (hex_c u hu).choose_spec
      have hcontact_mem : ∀ u ∈ K, contact u ∈ evenNbr G u ∧ contact u ∉ K := fun u hu =>
        mem_sdiff.mp (hcontact_eq u hu ▸ mem_singleton_self (contact u))
      have hcontact_x : contact x = f := by
        have hf_notK : f ∉ K := by simp [K, (mem_evenNbr_iff_bs.mp hfZ).1.ne.symm]
        exact (mem_singleton.mp (hcontact_eq x (mem_insert_self x _) ▸ mem_sdiff.mpr ⟨hfZ, hf_notK⟩)).symm
      -- Every `contact u` (`u ∈ K`) has `k ≤ 4` (cannot be 5 by R9 with `u`, since `u`'s other 4 neighbors are in `K`!)
      -- Wait: if `c = contact u` had `k_c = 5`, then `|evenNbr G u ∩ evenNbr G c| ≥ 3`, so `c` sees ≥ 3 vertices of `K \ {u}`,
      -- so activating `c` at `u` (Wait: `u` sees `c`, so pick a `v ∈ K` that misses `c`! Or even simpler: for `u ∈ K \ {x}`,
      -- if `c = contact u` saw TWO vertices `u1, u2 ∈ K \ {x}`, then `c ∉ insert x A_x` unless `c = f`; if `c ≠ f`, activating `c` at `x`
      -- reduces two 5s in `A_x` seeing ≥ 3 other leaves -> `crossing_of_two_fours_deg3` contradicts `hno1Leaf5`!).
      have hcontact_unique : ∀ u1 ∈ K, ∀ u2 ∈ K, u1 ≠ u2 → contact u1 ≠ contact u2 := by
        intro u1 hu1 u2 hu2 h12 hceq
        let c := contact u1
        have hc_notK : c ∉ K := (hcontact_mem u1 hu1).2
        have hcE : c ∈ evenActive G := (mem_evenNbr_iff_bs.mp (hcontact_mem u1 hu1).1).2
        have hc_nbr1 : G.Adj u1 c := (mem_evenNbr_iff_bs.mp (hcontact_mem u1 hu1).1).1
        have hc_nbr2 : G.Adj u2 c := by
          have h2 := (hcontact_mem u2 hu2).1
          rw [← hceq] at h2
          exact (mem_evenNbr_iff_bs.mp h2).1
        have hex_z : ∃ z ∈ K, ¬ G.Adj z c := by
          by_cases hcf : c = f
          · -- `k_f ≤ 3`, so `f` misses at least 2 of the 5 vertices of `K`!
            by_contra hall; push Not at hall
            have hsub : K ⊆ evenNbr G f := fun t ht =>
              mem_evenNbr_iff_bs.mpr ⟨hcf ▸ (hall t ht).symm, hK_ev t ht⟩
            have := card_le_card hsub; rw [hK5] at this; omega
          · exact ⟨x, mem_insert_self x _, fun hxc => hcf (by
              have hmem : c ∈ evenNbr G x \ K := mem_sdiff.mpr ⟨mem_evenNbr_iff_bs.mpr ⟨hxc, hcE⟩, hc_notK⟩
              rw [hcontact_eq x (mem_insert_self x _), mem_singleton] at hmem
              exact hmem.trans hcontact_x)⟩
        obtain ⟨z, hzK, hno_zc⟩ := hex_z
        have hz5 := (hK_spec z hzK).1
        have hzE := hK_ev z hzK
        have hc_out_z : c ∉ insert z (evenNbr G z) := by
          simp only [mem_insert, not_or]; exact ⟨fun h => hc_notK (h ▸ hzK), fun h => hno_zc (mem_evenNbr_iff_bs.mp h).1⟩
        have hu1z : u1 ≠ z := fun h => hno_zc (h ▸ hc_nbr1)
        have hu2z : u2 ≠ z := fun h => hno_zc (h ▸ hc_nbr2)
        have hu1_Az : u1 ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨(hK_spec z hzK).2 u1 hu1 hu1z.symm, hK_ev u1 hu1⟩
        have hu2_Az : u2 ∈ evenNbr G z := mem_evenNbr_iff_bs.mpr ⟨(hK_spec z hzK).2 u2 hu2 hu2z.symm, hK_ev u2 hu2⟩
        let Bz : V → Finset V := fun t => ((evenNbr G t).erase z).erase c
        have hBz_le4 : ∀ t ∈ evenNbr G z, (Bz t).card ≤ 4 := fun t ht => by
          have := hno_5_6 z hzE hz5 t ht
          exact (card_erase_le).trans (by rw [card_erase_of_mem (evenNbr_symm hzE ht)]; omega)
        have hBz_3 : ∀ u ∈ ({u1, u2} : Finset V), (Bz u).card ≤ 3 := fun u hu => by
          have huK : u ∈ K := by rcases mem_insert.mp hu with rfl | h; exact hu1; rw [mem_singleton.mp h]; exact hu2
          have huc : G.Adj u c := by rcases mem_insert.mp hu with rfl | h; exact hc_nbr1; rw [mem_singleton.mp h]; exact hc_nbr2
          have huAz : u ∈ evenNbr G z := by rcases mem_insert.mp hu with rfl | h; exact hu1_Az; rw [mem_singleton.mp h]; exact hu2_Az
          have hcz : c ≠ z := fun h => hc_notK (h ▸ hzK)
          rw [card_erase_of_mem (mem_erase.mpr ⟨hcz, mem_evenNbr_iff_bs.mpr ⟨huc, hcE⟩⟩),
            card_erase_of_mem (evenNbr_symm hzE huAz), (hK_spec u huK).1]
        exact hno1Leaf5 z hzE hz5 c hcE hc_out_z
          (crossing_of_two_fours_deg3 hz5 hBz_le4 hu1_Az hu2_Az h12
            (hBz_3 u1 (by simp)) (hBz_3 u2 (by simp))
            (h5_deg3 z hzE hz5 u1 hu1_Az (hK_spec u1 hu1).1)
            (h5_deg3 z hzE hz5 u2 hu2_Az (hK_spec u2 hu2).1))
      -- Every `contact u` (`u ∈ K`) has `k ≤ 3` (cannot be 5 by `hcontact_unique` + R9, so `u` has `h = 4`, so `h4_clique` at `u` gives `k_{contact u} ≤ 3`!)
      have hcontact_le3 : ∀ u ∈ K, (evenNbr G (contact u)).card ≤ 3 := by
        intro u hu
        have hcE : contact u ∈ evenActive G := (mem_evenNbr_iff_bs.mp (hcontact_mem u hu).1).2
        have hne5 : (evenNbr G (contact u)).card ≠ 5 := by
          intro hc5
          have hge3 := h5_deg3 u (hK_ev u hu) (hK_spec u hu).1 (contact u) (hcontact_mem u hu).1 hc5
          -- Any `v ∈ evenNbr G u` adjacent to `contact u` lies in `K.erase u` (since `contact u` is the unique outside neighbor of `u`)!
          have hpos : 0 < ((evenNbr G u).filter fun v => G.Adj (contact u) v).card := by omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          obtain ⟨hv_u, hcv⟩ := mem_filter.mp hv
          have hvK : v ∈ K := by
            by_contra hv_notK
            have hvc : v = contact u := mem_singleton.mp (hcontact_eq u hu ▸ mem_sdiff.mpr ⟨hv_u, hv_notK⟩)
            exact hcv.ne hvc.symm
          have hvu : v ≠ u := (mem_evenNbr_iff_bs.mp hv_u).1.ne.symm
          have hcv_mem : contact u ∈ evenNbr G v \ K :=
            mem_sdiff.mpr ⟨mem_evenNbr_iff_bs.mpr ⟨hcv.symm, hcE⟩, (hcontact_mem u hu).2⟩
          rw [hcontact_eq v hvK, mem_singleton] at hcv_mem
          exact hcontact_unique u hu v hvK hvu.symm hcv_mem
        -- Now `(evenNbr G u).filter (k = 5)` has card `4` (it is `K.erase u`), so `h4_clique` at `u` gives `k_{contact u} ≤ 3`!
        have hu_h4 : ((evenNbr G u).filter fun t => (evenNbr G t).card = 5).card = 4 := by
          have heq : (evenNbr G u).filter (fun t => (evenNbr G t).card = 5) = K.erase u := by
            ext t; simp only [mem_filter, mem_erase]; constructor
            · rintro ⟨ht_u, ht5⟩
              have htu : t ≠ u := (mem_evenNbr_iff_bs.mp ht_u).1.ne.symm
              refine ⟨htu, ?_⟩
              by_contra ht_notK
              have htc : t = contact u := mem_singleton.mp (hcontact_eq u hu ▸ mem_sdiff.mpr ⟨ht_u, ht_notK⟩)
              exact hne5 (htc ▸ ht5)
            · rintro ⟨htu, htK⟩
              exact ⟨hK_sub_nbr u hu (mem_erase.mpr ⟨htu, htK⟩), (hK_spec t htK).1⟩
          rw [heq, card_erase_of_mem hu, hK5]
        obtain ⟨fu, hfu_u, hkfu, _⟩ := h4_clique u (hK_ev u hu) (hK_spec u hu).1 hu_h4
        -- `fu` has `k ≤ 3`, so `fu ∉ K`, hence `fu = contact u`!
        have hfu_notK : fu ∉ K := fun h => by have := (hK_spec fu h).1; omega
        have hfu_eq : fu = contact u := mem_singleton.mp (hcontact_eq u hu ▸ mem_sdiff.mpr ⟨hfu_u, hfu_notK⟩)
        exact hfu_eq ▸ hkfu
      -- Pick `yb ∈ K.erase x` (`4` choices) with `¬ G.Adj f (contact yb)` (`f` sees `x` and ≤ 2 others)!
      let K' := K.erase x
      have hK'4 : K'.card = 4 := by rw [card_erase_of_mem (mem_insert_self x _), hK5]
      have hK'_eq : K' = (evenNbr G x).erase f := by
        ext u; simp only [K', K, mem_erase, mem_insert]
        constructor
        · rintro ⟨hux, rfl | h⟩; exact (hux rfl).elim; exact h
        · intro h; exact ⟨fun h' => evenNbr_not_mem_self x (h' ▸ h.2), Or.inr h⟩
      have hex_yb : ∃ yb ∈ K', ¬ G.Adj f (contact yb) := by
        by_contra hall; push Not at hall
        have hsub : insert x (K'.image contact) ⊆ evenNbr G f := by
          intro t ht; rcases mem_insert.mp ht with rfl | htI
          · exact evenNbr_symm hx hfZ
          · obtain ⟨u, huK', rfl⟩ := mem_image.mp htI
            exact mem_evenNbr_iff_bs.mpr ⟨hall u huK', (mem_evenNbr_iff_bs.mp (hcontact_mem u (mem_of_mem_erase huK')).1).2⟩
        have hx_notI : x ∉ K'.image contact := fun h => by
          obtain ⟨u, huK', huEq⟩ := mem_image.mp h
          exact (hcontact_mem u (mem_of_mem_erase huK')).2 (huEq.symm ▸ mem_insert_self x _)
        have hinj : Set.InjOn contact (K' : Set V) := fun u1 hu1 u2 hu2 hEq => by
          by_contra h12; exact hcontact_unique u1 (mem_of_mem_erase hu1) u2 (mem_of_mem_erase hu2) h12 hEq
        have hle := card_le_card hsub
        rw [card_insert_of_notMem hx_notI, Finset.card_image_of_injOn hinj, hK'4] at hle; omega
      obtain ⟨yb, hybK', hno_fb⟩ := hex_yb
      have hybK : yb ∈ K := mem_of_mem_erase hybK'
      have hybx : yb ≠ x := (mem_erase.mp hybK').1
      let b := contact yb
      have hbE : b ∈ evenActive G := (mem_evenNbr_iff_bs.mp (hcontact_mem yb hybK).1).2
      have hb_notK : b ∉ K := (hcontact_mem yb hybK).2
      have hb_ne_f : b ≠ f := hcontact_x ▸ hcontact_unique yb hybK x (mem_insert_self x _) hybx
      have hb_out : b ∉ insert x (evenNbr G x) := by
        intro h; rcases mem_insert.mp h with hbx | hA
        · rw [hbx] at hb_notK; exact hb_notK (mem_insert_self _ _)
        · exact hb_notK (mem_insert_of_mem (mem_erase.mpr ⟨hb_ne_f, hA⟩))
      -- `b` has `k_b ∈ {2, 3}` (since `hno1` and `hcontact_le3`), and `yb` is `b`'s ONLY neighbor in `K`!
      have hb_only_yb : ∀ u ∈ K, G.Adj b u → u = yb := by
        intro u hu hbu; by_contra huyb
        have hb_in : b ∈ evenNbr G u \ K := mem_sdiff.mpr ⟨mem_evenNbr_iff_bs.mpr ⟨hbu.symm, hbE⟩, hb_notK⟩
        rw [hcontact_eq u hu, mem_singleton] at hb_in
        exact hcontact_unique yb hybK u hu (Ne.symm huyb) hb_in
      have hkb_ge2 : 2 ≤ (evenNbr G b).card := by
        have hpos : 0 < (evenNbr G b).card := Finset.card_pos.mpr ⟨yb, evenNbr_symm (hK_ev yb hybK) (hcontact_mem yb hybK).1⟩
        have hne1 := hno1 b hbE; omega
      have hkb_le3 : (evenNbr G b).card ≤ 3 := hcontact_le3 yb hybK
      have hyb_in_b : yb ∈ evenNbr G b := evenNbr_symm (hK_ev yb hybK) (hcontact_mem yb hybK).1
      obtain ⟨w, hw_er⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hyb_in_b]; omega : 0 < ((evenNbr G b).erase yb).card)
      obtain ⟨hwyb, hw_b⟩ := mem_erase.mp hw_er
      obtain ⟨hbw, hwE⟩ := mem_evenNbr_iff_bs.mp hw_b
      have hw_notK : w ∉ K := fun hwK => hwyb (hb_only_yb w hwK hbw)
      have hwf : w ≠ f := fun h => hno_fb (h ▸ hbw.symm)
      have hw_out : w ∉ insert x (evenNbr G x) := by
        intro h; rcases mem_insert.mp h with rfl | hA
        · exact hw_notK (mem_insert_self _ _)
        · exact hw_notK (mem_insert_of_mem (mem_erase.mpr ⟨hwf, hA⟩))
      -- Pick `ya ∈ K'.erase yb` (`3` choices) with `contact ya ≠ w`!
      have hex_ya : ∃ ya ∈ K'.erase yb, contact ya ≠ w := by
        by_contra hall; push Not at hall
        have hc3 : (K'.erase yb).card = 3 := by rw [card_erase_of_mem hybK', hK'4]
        obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K'.erase yb).card)
        exact hcontact_unique u1 (mem_of_mem_erase (mem_of_mem_erase hu1)) u2 (mem_of_mem_erase (mem_of_mem_erase hu2)) hu12
          ((hall u1 hu1).trans (hall u2 hu2).symm)
      obtain ⟨ya, hya_er, ha_ne_w⟩ := hex_ya
      obtain ⟨hyab, hyaK'⟩ := mem_erase.mp hya_er
      have hyaK : ya ∈ K := mem_of_mem_erase hyaK'
      have hyax : ya ≠ x := (mem_erase.mp hyaK').1
      let a := contact ya
      have haE : a ∈ evenActive G := (mem_evenNbr_iff_bs.mp (hcontact_mem ya hyaK).1).2
      have ha_notK : a ∉ K := (hcontact_mem ya hyaK).2
      have ha_ne_f : a ≠ f := hcontact_x ▸ hcontact_unique ya hyaK x (mem_insert_self x _) hyax
      have ha_ne_b : a ≠ b := hcontact_unique ya hyaK yb hybK hyab
      have ha_out : a ∉ insert x (evenNbr G x) := by
        intro h; rcases mem_insert.mp h with hax | hA
        · rw [hax] at ha_notK; exact ha_notK (mem_insert_self _ _)
        · exact ha_notK (mem_insert_of_mem (mem_erase.mpr ⟨ha_ne_f, hA⟩))
      -- Set `L := insert a (((evenNbr G b).erase yb).erase w)` (`1 ≤ L.card ≤ 2`)!
      let L := insert a (((evenNbr G b).erase yb).erase w)
      have hL_ge1 : 1 ≤ L.card := Finset.card_pos.mpr ⟨a, mem_insert_self a _⟩
      have hL_le2 : L.card ≤ 2 := by
        have h1 : (((evenNbr G b).erase yb).erase w).card ≤ 1 := by
          rw [card_erase_of_mem hw_er, card_erase_of_mem hyb_in_b]; omega
        exact (card_insert_le _ _).trans (by omega)
      have hL_spec : ∀ t ∈ L, t ∈ evenActive G ∧ t ∉ insert x (evenNbr G x) ∧ t ≠ b ∧ t ≠ w := by
        intro t ht; rcases mem_insert.mp ht with rfl | ht'
        · exact ⟨haE, ha_out, ha_ne_b, ha_ne_w⟩
        · have htw : t ≠ w := (mem_erase.mp ht').1
          have htyb : t ≠ yb := (mem_erase.mp (mem_of_mem_erase ht')).1
          have ht_b : t ∈ evenNbr G b := mem_of_mem_erase (mem_of_mem_erase ht')
          obtain ⟨hbt, htE⟩ := mem_evenNbr_iff_bs.mp ht_b
          have ht_notK : t ∉ K := fun htK => htyb (hb_only_yb t htK hbt)
          have htf : t ≠ f := fun h => hno_fb (h ▸ hbt.symm)
          refine ⟨htE, ?_, hbt.ne.symm, htw⟩
          intro h; rcases mem_insert.mp h with rfl | hA
          · exact ht_notK (mem_insert_self _ _)
          · exact ht_notK (mem_insert_of_mem (mem_erase.mpr ⟨htf, hA⟩))
      have hb_nbrs : ∀ u ∈ evenNbr G b, u ∈ evenNbr G x ∨ u = w ∨ u ∈ L := by
        intro u hu
        by_cases huyb : u = yb
        · left; rw [huyb]; exact mem_of_mem_erase (hK'_eq ▸ hybK')
        · by_cases huw : u = w
          · exact Or.inr (Or.inl huw)
          · exact Or.inr (Or.inr (mem_insert_of_mem (mem_erase.mpr ⟨huw, mem_erase.mpr ⟨huyb, hu⟩⟩)))
      -- CrossingTest holds via `crossing_of_two_fours_deg3` using `ya, yb ∈ evenNbr G x`!
      let B2 : V → Finset V := fun z => (((evenNbr G z).erase x).erase b) \ L
      have hB2_le4 : ∀ z ∈ evenNbr G x, (B2 z).card ≤ 4 := fun z hz => by
        have := hno_5_6 x hx hx5 z hz
        exact (card_le_card sdiff_subset).trans ((card_erase_le).trans (by rw [card_erase_of_mem (evenNbr_symm hx hz)]; omega))
      have hyb_Ax : yb ∈ evenNbr G x := mem_of_mem_erase (hK'_eq ▸ hybK')
      have hya_Ax : ya ∈ evenNbr G x := mem_of_mem_erase (hK'_eq ▸ hyaK')
      have hB2_yb : (B2 yb).card ≤ 3 := by
        have hbx : b ≠ x := fun h => hb_out (h.symm ▸ mem_insert_self x (evenNbr G x))
        have h1 : (((evenNbr G yb).erase x).erase b).card = 3 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hbx, (hcontact_mem yb hybK).1⟩),
            card_erase_of_mem (evenNbr_symm hx hyb_Ax), (hK_spec yb hybK).1]
        exact (card_le_card sdiff_subset).trans (le_of_eq h1)
      have hB2_ya : (B2 ya).card ≤ 3 := by
        have hax : a ≠ x := fun h => ha_out (h.symm ▸ mem_insert_self x (evenNbr G x))
        have ha_in : a ∈ ((evenNbr G ya).erase x).erase b :=
          mem_erase.mpr ⟨ha_ne_b, mem_erase.mpr ⟨hax, (hcontact_mem ya hyaK).1⟩⟩
        have hsub : B2 ya ⊆ (((evenNbr G ya).erase x).erase b).erase a := fun t ht =>
          mem_erase.mpr ⟨fun h => (mem_sdiff.mp ht).2 (h ▸ mem_insert_self a _), (mem_sdiff.mp ht).1⟩
        calc (B2 ya).card ≤ ((((evenNbr G ya).erase x).erase b).erase a).card := card_le_card hsub
          _ = (((evenNbr G ya).erase x).erase b).card - 1 := card_erase_of_mem ha_in
          _ ≤ ((evenNbr G ya).erase x).card - 1 := by have := card_erase_le (s := (evenNbr G ya).erase x) (a := b); omega
          _ = 3 := by rw [card_erase_of_mem (evenNbr_symm hx hya_Ax), (hK_spec ya hyaK).1]
      exact hnoH4 ⟨x, b, w, L, hx, hx5, hbE, hwE, hbw, hb_out, hw_out, hL_ge1, hL_le2, hL_spec, hb_nbrs,
        crossing_of_two_fours_deg3 hx5 hB2_le4 hya_Ax hyb_Ax hyab hB2_ya hB2_yb
          (h5_deg3 x hx hx5 ya hya_Ax (hK_spec ya hyaK).1)
          (h5_deg3 x hx hx5 yb hyb_Ax (hK_spec yb hybK).1)⟩
  -- **Final Step (`h = 5` everywhere):** Every `y ∈ evenNbr G x0` has `k_y = 5` AND sees all 4 other vertices of `evenNbr G x0`!
  have hall_adj_in : ∀ y ∈ evenNbr G x0, ∀ z ∈ evenNbr G x0, y ≠ z → G.Adj y z := by
    intro y hy z hz hyz
    by_contra hno_yz
    -- `y` misses `z` inside `evenNbr G x0`, so `y` has an even neighbor `w ∉ insert x0 (evenNbr G x0)`!
    have hy5 := hall_nbr5 x0 hx0 hx05 y hy
    have hyE := (mem_evenNbr_iff_bs.mp hy).2
    have hsub : evenNbr G y ∩ insert x0 (evenNbr G x0) ⊆ insert x0 (((evenNbr G x0).erase y).erase z) := fun t ht => by
      obtain ⟨hty, htS⟩ := mem_inter.mp ht
      rcases mem_insert.mp htS with rfl | htA
      · simp
      · apply mem_insert_of_mem
        exact mem_erase.mpr ⟨fun h => hno_yz (h ▸ (mem_evenNbr_iff_bs.mp hty).1),
          mem_erase.mpr ⟨fun h => evenNbr_not_mem_self y (h ▸ hty), htA⟩⟩
    have hpos_w : 0 < (evenNbr G y \ insert x0 (evenNbr G x0)).card := by
      have := Finset.card_sdiff_add_card_inter (evenNbr G y) (insert x0 (evenNbr G x0))
      have hle4 : (evenNbr G y ∩ insert x0 (evenNbr G x0)).card ≤ 4 :=
        (card_le_card hsub).trans ((card_insert_le _ _).trans (by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hyz.symm, hz⟩), card_erase_of_mem hy, hx05]))
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos_w
    obtain ⟨hw_y, hw_out⟩ := mem_sdiff.mp hw
    have hw5 : (evenNbr G w).card = 5 := hall_nbr5 y hyE hy5 w hw_y
    have hwE := (mem_evenNbr_iff_bs.mp hw_y).2
    have hge3 := (inter_card_ge_of_noR9 hnoR9 hyE hwE (mem_evenNbr_iff_bs.mp hw_y).1).2.2.2.1 hy5 hw5
    -- Every `u ∈ evenNbr G y ∩ evenNbr G w` lies in `evenNbr G x0 \ {y, z}`, AND `u` must miss some vertex of `evenNbr G x0`
    -- (otherwise `evenNbr G u = insert x0 ((evenNbr G x0).erase u)`, contradicting `w ∈ evenNbr G u \ insert x0 (evenNbr G x0)`!).
    -- Wait: `evenNbr G y ∩ evenNbr G w` has size ≥ 3! Could any `u ∈ evenNbr G y ∩ evenNbr G w` lie OUTSIDE `insert x0 (evenNbr G x0)`?
    -- NO! `y` has `k_y = 5`: `x0` + at least 3 of `evenNbr G x0` (`h5_deg3`!) + `w` = ALL 5 of `evenNbr G y`!
    -- So `evenNbr G y ⊆ insert w (insert x0 (evenNbr G x0))`, hence `evenNbr G y ∩ evenNbr G w ⊆ evenNbr G x0 \ {y, z}` (card ≤ 3)!
    -- Wait: if ALL 3 vertices `u ∈ evenNbr G x0 \ {y, z}` saw `w`, then EACH of them has `w ∉ insert x0 (evenNbr G x0)`, so each misses
    -- at least 1 other vertex of `evenNbr G x0`! Look at `y, z` (nonadjacent) plus `u1, u2, u3` (all 3 missing some vertex of `evenNbr G x0`):
    -- since EVERY `v ∈ evenNbr G x0` sees ≥ 3 other vertices of `evenNbr G x0`, each `v` misses AT MOST 1 other vertex of `evenNbr G x0`!
    -- So the non-edges inside `evenNbr G x0` form a MATCHING on 5 vertices (`≤ 2` edges, so AT MOST 4 vertices are in non-edges,
    -- meaning AT LEAST 1 vertex `v0 ∈ evenNbr G x0` sees ALL 4 other vertices of `evenNbr G x0` -> `v0` has ALL 5 even neighbors inside `insert x0 (evenNbr G x0)` -> `v0` CANNOT see `w`!)!
    -- Therefore `evenNbr G y ∩ evenNbr G w ⊆ evenNbr G x0 \ {y, z, v0}` has cardinality AT MOST `5 - 3 = 2 < 3`, CONTRADICTION!!
    have hy_in_S : (evenNbr G y).erase w ⊆ insert x0 (evenNbr G x0) := by
      have hge3_y := h5_deg3 x0 hx0 hx05 y hy hy5
      rw [card_filter_adj_eq_inter (fun t ht => (mem_evenNbr_iff_bs.mp ht).2)] at hge3_y
      have hsub4 : insert x0 (evenNbr G x0 ∩ evenNbr G y) ⊆ (evenNbr G y).erase w := by
        intro t ht; rcases mem_insert.mp ht with rfl | htI
        · exact mem_erase.mpr ⟨fun h => hw_out (h ▸ mem_insert_self t _), evenNbr_symm hx0 hy⟩
        · exact mem_erase.mpr ⟨fun h => hw_out (h ▸ mem_insert_of_mem (mem_inter.mp htI).1), (mem_inter.mp htI).2⟩
      have hx0_notI : x0 ∉ evenNbr G x0 ∩ evenNbr G y := fun h => evenNbr_not_mem_self x0 (mem_inter.mp h).1
      have heq : insert x0 (evenNbr G x0 ∩ evenNbr G y) = (evenNbr G y).erase w :=
        Finset.eq_of_subset_of_card_le hsub4
          (by rw [card_erase_of_mem hw_y, hy5, card_insert_of_notMem hx0_notI]; omega)
      rw [← heq]; exact insert_subset (mem_insert_self _ _) (inter_subset_left.trans (subset_insert _ _))
    -- Every vertex in `evenNbr G x0` has at most 1 non-neighbor in `evenNbr G x0`, so the number of vertices in `evenNbr G x0`
    -- that have a non-neighbor in `evenNbr G x0` is EVEN (each non-edge pairs 2 vertices)! Since `5` is odd, some `v0 ∈ evenNbr G x0`
    -- sees ALL 4 other vertices of `evenNbr G x0`!
    let M := (evenNbr G x0).filter fun v => ∃ u ∈ evenNbr G x0, u ≠ v ∧ ¬ G.Adj v u
    have hM_even : M.card % 2 = 0 := by
      -- Every `v ∈ M` has a UNIQUE non-neighbor `mate v ∈ M`, forming a fixed-point-free involution on `M`!
      have huniq : ∀ v ∈ evenNbr G x0, ((evenNbr G x0).filter fun u => u ≠ v ∧ ¬ G.Adj v u).card ≤ 1 := by
        intro v hv
        have hge3_v := h5_deg3 x0 hx0 hx05 v hv (hall_nbr5 x0 hx0 hx05 v hv)
        have hsum : ((evenNbr G x0).filter fun u => G.Adj v u).card +
            ((evenNbr G x0).filter fun u => u ≠ v ∧ ¬ G.Adj v u).card ≤ 4 := by
          have hdisj : Disjoint ((evenNbr G x0).filter fun u => G.Adj v u)
              ((evenNbr G x0).filter fun u => u ≠ v ∧ ¬ G.Adj v u) := by
            rw [Finset.disjoint_left]; intro u h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
          have hsub : ((evenNbr G x0).filter fun u => G.Adj v u) ∪
              ((evenNbr G x0).filter fun u => u ≠ v ∧ ¬ G.Adj v u) ⊆ (evenNbr G x0).erase v := by
            intro u hu; rcases mem_union.mp hu with h1 | h2
            · exact mem_erase.mpr ⟨(mem_filter.mp h1).2.ne.symm, (mem_filter.mp h1).1⟩
            · exact mem_erase.mpr ⟨(mem_filter.mp h2).2.1, (mem_filter.mp h2).1⟩
          rw [← Finset.card_union_of_disjoint hdisj]
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hv, hx05])
        omega
      -- Use `Finset.card_eq_sum_ones` or the handshaking lemma on the complement graph on `M`!
      let Gcomp : SimpleGraph V :=
        { Adj := fun a b => a ∈ evenNbr G x0 ∧ b ∈ evenNbr G x0 ∧ a ≠ b ∧ ¬ G.Adj a b
          symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3.symm, fun h => h4 h.symm⟩⟩
          loopless := ⟨fun _ ⟨_, _, h, _⟩ => h rfl⟩ }
      have hdegM : ∀ v : V, (nbr Gcomp v).card = if v ∈ M then 1 else 0 := by
        intro v
        by_cases hvM : v ∈ M
        · rw [if_pos hvM]
          obtain ⟨hvA, u, huA, huv, hno⟩ := mem_filter.mp hvM
          have hsub : nbr Gcomp v ⊆ (evenNbr G x0).filter fun t => t ≠ v ∧ ¬ G.Adj v t := fun t ht => by
            obtain ⟨_, htA, hvt, hno'⟩ := (mem_nbr Gcomp).mp ht
            exact mem_filter.mpr ⟨htA, hvt.symm, hno'⟩
          have hge1 : 1 ≤ (nbr Gcomp v).card := Finset.card_pos.mpr ⟨u, (mem_nbr Gcomp).mpr ⟨hvA, huA, huv.symm, hno⟩⟩
          have hle1 := (card_le_card hsub).trans (huniq v hvA)
          omega
        · rw [if_neg hvM, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu; obtain ⟨hvA, huA, hvu, hno⟩ := (mem_nbr Gcomp).mp hu
          exact hvM (mem_filter.mpr ⟨hvA, u, huA, hvu.symm, hno⟩)
      have hodd := even_oddVertexCount Gcomp
      have hM_eq : (Finset.univ.filter fun v => (nbr Gcomp v).card % 2 = 1) = M := by
        ext v; simp only [mem_filter, mem_univ, true_and, hdegM v]; split_ifs with h <;> simp [h]
      rw [OddVertexCount, hM_eq] at hodd
      obtain ⟨k, hk⟩ := hodd; omega
    have hM_lt5 : M.card < 5 := by
      have hM_le : M.card ≤ (evenNbr G x0).card := card_le_card (filter_subset _ _)
      omega
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (filter_subset _ _), hx05]
      change 0 < 5 - M.card; omega : 0 < (evenNbr G x0 \ M).card)
    obtain ⟨hv0A, hv0_notM⟩ := mem_sdiff.mp hv0
    have hv0_all : ∀ u ∈ evenNbr G x0, u ≠ v0 → G.Adj v0 u := fun u hu huv => by
      by_contra hno; exact hv0_notM (mem_filter.mpr ⟨hv0A, u, hu, huv, hno⟩)
    have hv0_eq : evenNbr G v0 = insert x0 ((evenNbr G x0).erase v0) := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu; rcases mem_insert.mp hu with rfl | hu'
        · exact evenNbr_symm hx0 hv0A
        · obtain ⟨huv, huA⟩ := mem_erase.mp hu'
          exact mem_evenNbr_iff_bs.mpr ⟨hv0_all u huA huv, (mem_evenNbr_iff_bs.mp huA).2⟩
      · rw [card_insert_of_notMem (fun h => evenNbr_not_mem_self x0 (mem_of_mem_erase h)),
          card_erase_of_mem hv0A, hx05, hall_nbr5 x0 hx0 hx05 v0 hv0A]
    have hv0_not_w : v0 ∉ evenNbr G w := fun h => by
      have hw_v0 : w ∈ evenNbr G v0 := evenNbr_symm hwE h
      rw [hv0_eq] at hw_v0
      rcases mem_insert.mp hw_v0 with rfl | h'
      · exact hw_out (mem_insert_self _ _)
      · exact hw_out (mem_insert_of_mem (mem_of_mem_erase h'))
    have hv0_ne_y : v0 ≠ y := fun h => hno_yz (h ▸ hv0_all z hz (h.symm ▸ hyz.symm))
    have hv0_ne_z : v0 ≠ z := fun h => hno_yz (h ▸ hv0_all y hy (h.symm ▸ hyz)).symm
    -- Now `evenNbr G y ∩ evenNbr G w ⊆ (((evenNbr G x0).erase y).erase z).erase v0` (card = 2 < 3)!
    have hsub2 : evenNbr G y ∩ evenNbr G w ⊆ (((evenNbr G x0).erase y).erase z).erase v0 := by
      intro t ht
      obtain ⟨ht_y, ht_w⟩ := mem_inter.mp ht
      have htw : t ≠ w := fun h => evenNbr_not_mem_self w (h ▸ ht_w)
      have htS := hy_in_S (mem_erase.mpr ⟨htw, ht_y⟩)
      have htA : t ∈ evenNbr G x0 := by
        rcases mem_insert.mp htS with rfl | hA
        · exact (hw_out (mem_insert_of_mem (evenNbr_symm hwE ht_w))).elim
        · exact hA
      exact mem_erase.mpr ⟨fun h => hv0_not_w (h ▸ ht_w),
        mem_erase.mpr ⟨fun h => hno_yz (h ▸ (mem_evenNbr_iff_bs.mp ht_y).1),
        mem_erase.mpr ⟨fun h => evenNbr_not_mem_self y (h ▸ ht_y), htA⟩⟩⟩
    have hle2 := card_le_card hsub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨hv0_ne_z, mem_erase.mpr ⟨hv0_ne_y, hv0A⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hyz.symm, hz⟩), card_erase_of_mem hy, hx05] at hle2
    omega
  -- Conclude `IsEvenCliqueComp G (insert x0 (evenNbr G x0)) 6`!
  let S := insert x0 (evenNbr G x0)
  have hS6 : S.card = 6 := by rw [card_insert_of_notMem (evenNbr_not_mem_self x0), hx05]
  refine ⟨hS6, fun y hy => ?_⟩
  have hyE : y ∈ evenActive G := by rcases mem_insert.mp hy with rfl | hyA; exact hx0; exact (mem_evenNbr_iff_bs.mp hyA).2
  have hy_all : ∀ z ∈ S, y ≠ z → G.Adj y z := fun z hz hyz => by
    rcases mem_insert.mp hy with rfl | hyA
    · rcases mem_insert.mp hz with rfl | hzA; exact (hyz rfl).elim; exact (mem_evenNbr_iff_bs.mp hzA).1
    · rcases mem_insert.mp hz with rfl | hzA
      · exact (mem_evenNbr_iff_bs.mp hyA).1.symm
      · exact hall_adj_in y hyA z hzA hyz
  have hSy : insert y (evenNbr G y) = S := by
    have hsub : S ⊆ insert y (evenNbr G y) := fun z hz => by
      by_cases hyz : y = z; rw [hyz]; exact mem_insert_self z _
      exact mem_insert_of_mem (mem_evenNbr_iff_bs.mpr ⟨hy_all z hz hyz, by
        rcases mem_insert.mp hz with rfl | hzA; exact hx0; exact (mem_evenNbr_iff_bs.mp hzA).2⟩)
    have hcy : (insert y (evenNbr G y)).card = 6 := by
      have hky : (evenNbr G y).card = 5 := by
        rcases mem_insert.mp hy with rfl | hyA; exact hx05; exact hall_nbr5 x0 hx0 hx05 y hyA
      rw [card_insert_of_notMem (evenNbr_not_mem_self y), hky]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcy, hS6])).symm
  exact ⟨hyE, hSy, hy_all⟩

/-- **Four-Degree Impossibility (`BOUND_9_14_PARTIAL.md` §"The degree-four case"):**
    If `Δ(J) ≤ 6`, every `k = 6` vertex is in a `K_7` component and every `k = 5` vertex is in
    a `K_6` component of `J`, and none of `R10`, `Deg4C23`, `Deg4ThreeCentre`, or `Deg4Twin`
    holds, then NO positive even vertex can have `k = 4`. -/
theorem four_degree_impossible {G : SimpleGraph V}
    (hmax6 : ∀ v ∈ evenActive G, (evenNbr G v).card ≤ 6)
    (hK7 : ∀ v ∈ evenActive G, (evenNbr G v).card = 6 → IsEvenCliqueComp G (insert v (evenNbr G v)) 7)
    (hK6 : ∀ v ∈ evenActive G, (evenNbr G v).card = 5 → IsEvenCliqueComp G (insert v (evenNbr G v)) 6)
    (hnoR10 : ¬ R10Config G)
    (hnoC23 : ¬ Deg4C23Config G)
    (hno3C : ¬ Deg4ThreeCentreConfig G)
    (hnoTwin : ¬ Deg4TwinConfig G)
    {x0 : V} (hx0 : x0 ∈ evenActive G) (hx04 : (evenNbr G x0).card = 4) : False := by
  -- Helper 1: Any even neighbor of a `k = 4` vertex has `k ≤ 4` (cannot be 5 or 6 by `hK6`, `hK7`)!
  have hnbr_le4 : ∀ u ∈ evenActive G, (evenNbr G u).card = 4 →
      ∀ v ∈ evenNbr G u, (evenNbr G v).card ≤ 4 := by
    intro u hu hu4 v hv
    have hvE := (mem_evenNbr_iff_bs.mp hv).2
    have h6 := hmax6 v hvE
    have hne6 : (evenNbr G v).card ≠ 6 := fun h => by
      have hEq := ((hK7 v hvE h).2 u (mem_insert_of_mem (evenNbr_symm hu hv))).2.1
      have := congrArg Finset.card hEq
      rw [card_insert_of_notMem (evenNbr_not_mem_self u), (hK7 v hvE h).1, hu4] at this; omega
    have hne5 : (evenNbr G v).card ≠ 5 := fun h => by
      have hEq := ((hK6 v hvE h).2 u (mem_insert_of_mem (evenNbr_symm hu hv))).2.1
      have := congrArg Finset.card hEq
      rw [card_insert_of_notMem (evenNbr_not_mem_self u), (hK6 v hvE h).1, hu4] at this; omega
    omega
  -- Consequence 1 of `¬ R10`: every high (`k = 4`) vertex `y` has at least 3 high neighbors!
  have hcons1 : ∀ y ∈ evenActive G, (evenNbr G y).card = 4 →
      3 ≤ ((evenNbr G y).filter fun z => (evenNbr G z).card = 4).card := by
    intro y hy hy4
    by_contra hlt3; push Not at hlt3
    let Lo := (evenNbr G y).filter fun z => (evenNbr G z).card ≤ 3
    have hLo_ge2 : 2 ≤ Lo.card := by
      have hdisj : Disjoint ((evenNbr G y).filter fun z => (evenNbr G z).card = 4) Lo := by
        rw [Finset.disjoint_left]; intro z h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hunion : ((evenNbr G y).filter fun z => (evenNbr G z).card = 4) ∪ Lo = evenNbr G y := by
        ext z; simp only [Lo, mem_union, mem_filter]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hz; by_cases h4 : (evenNbr G z).card = 4
          · exact Or.inl ⟨hz, h4⟩
          · exact Or.inr ⟨hz, by have := hnbr_le4 y hy hy4 z hz; omega⟩
      have := Finset.card_union_of_disjoint hdisj; rw [hunion, hy4] at this; omega
    -- Wait: pick `f ∈ evenNbr G y` such that `Lo.erase f` still has card ≥ 2?
    -- Wait: if `Lo.card = 2`, choose `f ∉ Lo` (exists since `4 - 2 = 2 > 0`)! If `Lo.card ≥ 3`, ANY `f ∈ evenNbr G y` leaves `≥ 2` in `Lo.erase f`!
    have hex_f : ∃ f ∈ evenNbr G y, 2 ≤ (Lo.erase f).card := by
      by_cases h3 : 3 ≤ Lo.card
      · obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < (evenNbr G y).card)
        exact ⟨f, hf, by by_cases hm : f ∈ Lo; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega⟩
      · have hpos : 0 < (evenNbr G y \ Lo).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (filter_subset _ _), hy4]
          change 0 < 4 - Lo.card; omega
        obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
        obtain ⟨hfA, hfLo⟩ := mem_sdiff.mp hf
        exact ⟨f, hfA, by rw [erase_eq_of_notMem hfLo]; omega⟩
    obtain ⟨f, hfA, h2⟩ := hex_f
    refine hnoR10 ⟨y, hy, hy4, f, hfA, h2.trans (card_le_card fun z hz => ?_)⟩
    obtain ⟨hzf, hzLo⟩ := mem_erase.mp hz
    obtain ⟨hzA, hkz3⟩ := mem_filter.mp hzLo
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hzf, hzA⟩, (card_erase_le).trans hkz3⟩
  -- Consequence 2 of `¬ R10`: for every high vertex `y` and every `f ∈ evenNbr G y`, `|(evenNbr G y) ∩ (evenNbr G f)| ≤ 1`!
  have hcons2 : ∀ y ∈ evenActive G, (evenNbr G y).card = 4 →
      ∀ f ∈ evenNbr G y, (evenNbr G y ∩ evenNbr G f).card ≤ 1 := by
    intro y hy hy4 f hfA
    by_contra hge2; push Not at hge2
    refine hnoR10 ⟨y, hy, hy4, f, hfA, (by omega : 2 ≤ (evenNbr G y ∩ evenNbr G f).card).trans (card_le_card fun z hz => ?_)⟩
    obtain ⟨hzA, hzf⟩ := mem_inter.mp hz
    have hzf_ne : z ≠ f := fun h => evenNbr_not_mem_self f (h ▸ hzf)
    have hf_in_z : f ∈ evenNbr G z := evenNbr_symm (mem_evenNbr_iff_bs.mp hfA).2 hzf
    have hkz4 := hnbr_le4 y hy hy4 z hzA
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hzf_ne, hzA⟩, by rw [card_erase_of_mem hf_in_z]; omega⟩
  -- Key consequence of `¬ Deg4C23 ∧ ¬ Deg4ThreeCentre`:
  -- Any two nonadjacent high neighbors `u, v` of a high vertex `y` have IDENTICAL `evenNbr`!
  have hnonadj_eq : ∀ y ∈ evenActive G, (evenNbr G y).card = 4 →
      ∀ u ∈ evenNbr G y, ∀ v ∈ evenNbr G y,
        (evenNbr G u).card = 4 → (evenNbr G v).card = 4 →
        u ≠ v → ¬ G.Adj u v → evenNbr G u = evenNbr G v := by
    intro y hy hy4 u hu v hv hu4 hv4 huv hno_uv
    have huE := (mem_evenNbr_iff_bs.mp hu).2
    have hvE := (mem_evenNbr_iff_bs.mp hv).2
    have hy_in : y ∈ evenNbr G u ∩ evenNbr G v := mem_inter.mpr ⟨evenNbr_symm hy hu, evenNbr_symm hy hv⟩
    have hc_ge1 : 1 ≤ (evenNbr G u ∩ evenNbr G v).card := Finset.card_pos.mpr ⟨y, hy_in⟩
    have hc_le4 : (evenNbr G u ∩ evenNbr G v).card ≤ 4 := (card_le_card inter_subset_left).trans (le_of_eq hu4)
    have hc_ne23 : (evenNbr G u ∩ evenNbr G v).card ≠ 2 ∧ (evenNbr G u ∩ evenNbr G v).card ≠ 3 :=
      ⟨fun h => hnoC23 ⟨u, v, huE, hvE, huv, hno_uv, hu4, hv4, Or.inl h⟩,
       fun h => hnoC23 ⟨u, v, huE, hvE, huv, hno_uv, hu4, hv4, Or.inr h⟩⟩
    have hc_ne1 : (evenNbr G u ∩ evenNbr G v).card ≠ 1 := by
      intro h1
      have heq1 : evenNbr G u ∩ evenNbr G v = {y} :=
        (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hy_in) (by simp [h1])).symm
      exact hno3C ⟨u, y, v, huE, hy, hvE, hu4, hy4, hv4,
        (mem_evenNbr_iff_bs.mp hu).1.symm, (mem_evenNbr_iff_bs.mp hv).1, huv, hno_uv, heq1,
        by rw [Finset.inter_comm]; exact hcons2 y hy hy4 u hu,
        by rw [Finset.inter_comm]; exact hcons2 y hy hy4 v hv⟩
    have hc4 : (evenNbr G u ∩ evenNbr G v).card = 4 := by omega
    have h1 : evenNbr G u ∩ evenNbr G v = evenNbr G u :=
      Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : evenNbr G u ∩ evenNbr G v = evenNbr G v :=
      Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
    exact h1.symm.trans h2
  -- Hence for EVERY high vertex `y`, ALL its high neighbors have identical `evenNbr` (and form an independent set)!
  have hhigh_eq : ∀ y ∈ evenActive G, (evenNbr G y).card = 4 →
      ∀ u ∈ evenNbr G y, ∀ v ∈ evenNbr G y,
        (evenNbr G u).card = 4 → (evenNbr G v).card = 4 → evenNbr G u = evenNbr G v := by
    intro y hy hy4 u hu v hv hu4 hv4
    by_cases huv : u = v; rw [huv]
    by_cases hadj : G.Adj u v
    · -- Pick a 3rd high neighbor `w ∈ H_y \ {u, v}` (exists since `3 ≤ H_y.card`)!
      let Hy := (evenNbr G y).filter fun t => (evenNbr G t).card = 4
      have hHy3 : 3 ≤ Hy.card := hcons1 y hy hy4
      have huHy : u ∈ Hy := mem_filter.mpr ⟨hu, hu4⟩
      have hvHy : v ∈ Hy := mem_filter.mpr ⟨hv, hv4⟩
      have hpos : 0 < ((Hy.erase u).erase v).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm huv, hvHy⟩), card_erase_of_mem huHy]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have hwv : w ≠ v := (mem_erase.mp hw).1
      have hwu : w ≠ u := (mem_erase.mp (mem_of_mem_erase hw)).1
      have hwHy : w ∈ Hy := mem_of_mem_erase (mem_of_mem_erase hw)
      obtain ⟨hwA, hw4⟩ := mem_filter.mp hwHy
      have hno_uw : ¬ G.Adj u w := by
        intro huw
        have hsub : ({v, w} : Finset V) ⊆ evenNbr G y ∩ evenNbr G u := by
          intro t ht; rcases mem_insert.mp ht with rfl | h
          · exact mem_inter.mpr ⟨hv, mem_evenNbr_iff_bs.mpr ⟨hadj, (mem_evenNbr_iff_bs.mp hv).2⟩⟩
          · rw [mem_singleton.mp h]; exact mem_inter.mpr ⟨hwA, mem_evenNbr_iff_bs.mpr ⟨huw, (mem_evenNbr_iff_bs.mp hwA).2⟩⟩
        have := (card_le_card hsub).trans (hcons2 y hy hy4 u hu); rw [card_pair hwv.symm] at this; omega
      have hno_vw : ¬ G.Adj v w := by
        intro hvw
        have hsub : ({u, w} : Finset V) ⊆ evenNbr G y ∩ evenNbr G v := by
          intro t ht; rcases mem_insert.mp ht with rfl | h
          · exact mem_inter.mpr ⟨hu, mem_evenNbr_iff_bs.mpr ⟨hadj.symm, (mem_evenNbr_iff_bs.mp hu).2⟩⟩
          · rw [mem_singleton.mp h]; exact mem_inter.mpr ⟨hwA, mem_evenNbr_iff_bs.mpr ⟨hvw, (mem_evenNbr_iff_bs.mp hwA).2⟩⟩
        have := (card_le_card hsub).trans (hcons2 y hy hy4 v hv); rw [card_pair hwu.symm] at this; omega
      exact (hnonadj_eq y hy hy4 u hu w hwA hu4 hw4 hwu.symm hno_uw).trans
        (hnonadj_eq y hy hy4 v hv w hwA hv4 hw4 hwv.symm hno_vw).symm
    · exact hnonadj_eq y hy hy4 u hu v hv hu4 hv4 huv hadj
  -- Finally pick a high neighbor `y0` of `x0` and establish `Deg4TwinConfig G`!
  obtain ⟨y0, hy0_f⟩ := Finset.card_pos.mp (by have := hcons1 x0 hx0 hx04; omega :
    0 < ((evenNbr G x0).filter fun t => (evenNbr G t).card = 4).card)
  obtain ⟨hy0A, hy04⟩ := mem_filter.mp hy0_f
  obtain ⟨hxy0, hy0E⟩ := mem_evenNbr_iff_bs.mp hy0A
  refine hnoTwin ⟨x0, y0, hx0, hy0E, hxy0, hx04, hy04, ?_, ?_, ?_⟩
  · -- `Disjoint ((evenNbr G x0).erase y0) ((evenNbr G y0).erase x0)`:
    rw [Finset.disjoint_left]; intro w hwx hwy
    have hwAx : w ∈ evenNbr G x0 := mem_of_mem_erase hwx
    have hwAy : w ∈ evenNbr G y0 := mem_of_mem_erase hwy
    let Hy0 := (evenNbr G y0).filter fun t => (evenNbr G t).card = 4
    have hHy0_3 : 3 ≤ Hy0.card := hcons1 y0 hy0E hy04
    have hsub : Hy0.erase w ⊆ evenNbr G y0 ∩ evenNbr G w := by
      intro u hu; obtain ⟨huw, huHy⟩ := mem_erase.mp hu
      obtain ⟨huAy, hu4⟩ := mem_filter.mp huHy
      have hEq := hhigh_eq y0 hy0E hy04 u huAy x0 (evenNbr_symm hx0 hy0A) hu4 hx04
      exact mem_inter.mpr ⟨huAy, evenNbr_symm (mem_evenNbr_iff_bs.mp huAy).2 (hEq.symm ▸ hwAx)⟩
    have hge2 : 2 ≤ (Hy0.erase w).card := by
      by_cases hm : w ∈ Hy0; rw [card_erase_of_mem hm]; omega; rw [erase_eq_of_notMem hm]; omega
    have hle1 := (card_le_card hsub).trans (hcons2 y0 hy0E hy04 w hwAy)
    omega
  · -- Every high `a ∈ (evenNbr G x0).erase y0` has `(evenNbr G y0).erase x0 ⊆ evenNbr G a`!
    intro a ha ha4
    have hEq := hhigh_eq x0 hx0 hx04 a (mem_of_mem_erase ha) y0 hy0A ha4 hy04
    exact (erase_subset x0 _).trans (le_of_eq hEq.symm)
  · -- Every high `b ∈ (evenNbr G y0).erase x0` has `(evenNbr G x0).erase y0 ⊆ evenNbr G b`!
    intro b hb hb4
    have hEq := hhigh_eq y0 hy0E hy04 b (mem_of_mem_erase hb) x0 (evenNbr_symm hx0 hy0A) hb4 hx04
    exact (erase_subset y0 _).trans (le_of_eq hEq.symm)

end StructuralDichotomies

end
end Gallai
