import GallaiBridge
import GallaiRotations
import GallaiDegTwo

/-!
# GallaiLovasz: Lovasz Mixed Partition (Lemma 2) and Independent Even Vertices (Lemma 3)

Proves:
1. `lovasz_mixed`: every finite simple graph `G` admits a mixed path/cycle decomposition `(P, C)`
   with `2 * (P.length + C.length) ≤ NonIsolatedCount G`.
2. `independent_even`: if the positive even-degree vertices of `G` form an independent set,
   then `G` admits a path decomposition `P` with `2 * P.length ≤ NonIsolatedCount G`.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Local Graph, Multiset, and Decomposition Helpers -/

private lemma mem_evenActive_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {x : V} :
    x ∈ evenActive G ↔ 0 < (nbr G x).card ∧ (nbr G x).card % 2 = 0 := by
  simp [evenActive]

private lemma mem_evenNbr_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} :
    y ∈ evenNbr G x ↔ G.Adj x y ∧ y ∈ evenActive G := by
  simp [evenNbr, mem_nbr]

private lemma edgeSet_mono_of_le {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    {e : Sym2 V} (he : e ∈ H.edgeSet) : e ∈ G.edgeSet := by
  rcases sym2_exists_eq e with ⟨u, v, rfl⟩
  exact hle he

private lemma multiset_eq_of_nodup {α : Type*} {s t : Multiset α}
    (hs : s.Nodup) (ht : t.Nodup) (hmem : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  ext a
  by_cases ha : a ∈ s
  · rw [Multiset.count_eq_one_of_mem hs ha, Multiset.count_eq_one_of_mem ht ((hmem a).mp ha)]
  · rw [Multiset.count_eq_zero_of_notMem ha, Multiset.count_eq_zero_of_notMem (mt (hmem a).mpr ha)]

/-- Extract the path-only subgraph `F` of a mixed decomposition `Mixed G P C`. -/
private lemma pathPart_spec {V : Type*} {G : SimpleGraph V} {P C : List (List V)}
    (hm : Mixed G P C) :
    let F := graphOfSym2 (· ∈ P.flatMap steps)
    PathDecomposition F P ∧ F ≤ G ∧
      (∀ e, e ∈ F.edgeSet ↔ e ∈ P.flatMap steps) ∧
      (∀ e, e ∈ P.flatMap steps → e ∉ C.flatMap cycleSteps) := by
  intro F
  have hnd_app := List.nodup_append.mp hm.2.2.1
  have hdisj : ∀ e, e ∈ P.flatMap steps → e ∉ C.flatMap cycleSteps :=
    fun e heP heC => hnd_app.2.2 e heP e heC rfl
  have hF_edges : ∀ e, e ∈ F.edgeSet ↔ e ∈ P.flatMap steps := by
    intro e
    rw [mem_edgeSet_graphOfSym2]
    constructor
    · exact fun h => h.2
    · intro heP
      refine ⟨?_, heP⟩
      have hG : e ∈ G.edgeSet := (hm.2.2.2 e).mp (List.mem_append_left _ heP)
      rcases sym2_exists_eq e with ⟨u, v, rfl⟩
      rw [Sym2.mk_isDiag_iff]
      exact hG.ne
  have hF_le : F ≤ G := by
    intro u v hF
    exact (hm.2.2.2 s(u, v)).mp (List.mem_append_left _ ((hF_edges s(u, v)).mp hF))
  have hacc : Accounts F (P.flatMap steps) :=
    ⟨hnd_app.1, fun e => (hF_edges e).symm⟩
  have hpd : PathDecomposition F P := by
    refine ⟨fun p hp => ?_, hacc⟩
    have hsp := hm.1 p hp
    exact ⟨hsp.1, hsp.2.1, fun e he => (hF_edges e).mpr (List.mem_flatMap.mpr ⟨p, hp, he⟩)⟩
  exact ⟨hpd, hF_le, hF_edges, hdisj⟩

/-- Recombine a `star` output on the path part of `Mixed H1 P1 C1` with the untouched cycles `C1`. -/
private lemma combine_star_mixed {V : Type*} [Fintype V]
    {H1 : SimpleGraph V} {P1 C1 R Cnew : List (List V)}
    (hm1 : Mixed H1 P1 C1) {x : V} {Z : Finset V}
    (hnot_H1 : ∀ z ∈ Z, ¬ H1.Adj x z)
    (hm_new : Mixed (addStar (graphOfSym2 (· ∈ P1.flatMap steps)) x Z) R Cnew) :
    Mixed (addStar H1 x Z) R (Cnew ++ C1) := by
  let F1 := graphOfSym2 (· ∈ P1.flatMap steps)
  obtain ⟨_, hF1_le, _, hdisj_PC⟩ := pathPart_spec hm1
  have hadd_le : addStar F1 x Z ≤ addStar H1 x Z := by
    intro u v h
    rcases h with hF | hZ
    · exact Or.inl (hF1_le hF)
    · exact Or.inr hZ
  have hH1_le : H1 ≤ addStar H1 x Z := fun _ _ h => Or.inl h
  have hnd_C1 : (C1.flatMap cycleSteps).Nodup := (List.nodup_append.mp hm1.2.2.1).2.1
  refine ⟨fun p hp => ?_, fun c hc => ?_, ?_, ?_⟩
  · have hsp := hm_new.1 p hp
    exact ⟨hsp.1, hsp.2.1, fun e he => edgeSet_mono_of_le hadd_le (hsp.2.2 e he)⟩
  · rcases List.mem_append.mp hc with h1 | h2
    · have hsc := hm_new.2.1 c h1
      exact ⟨hsc.1, hsc.2.1, fun e he => edgeSet_mono_of_le hadd_le (hsc.2.2 e he)⟩
    · have hsc := hm1.2.1 c h2
      exact ⟨hsc.1, hsc.2.1, fun e he => edgeSet_mono_of_le hH1_le (hsc.2.2 e he)⟩
  · rw [List.flatMap_append, ← List.append_assoc, List.nodup_append]
    refine ⟨hm_new.2.2.1, hnd_C1, fun e1 he1 e2 he2 hEq => ?_⟩
    subst hEq
    have h1 : e1 ∈ (addStar F1 x Z).edgeSet := (hm_new.2.2.2 e1).mp he1
    have h2 : e1 ∈ H1.edgeSet := (hm1.2.2.2 e1).mp (List.mem_append_right _ he2)
    rcases sym2_exists_eq e1 with ⟨u, v, rfl⟩
    rcases h1 with hF | ⟨_, z, hz, hxz⟩
    · exact hdisj_PC s(u, v) hF.2 he2
    · rw [Sym2.eq_iff] at hxz
      rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_H1 _ hz h2
      · exact hnot_H1 _ hz h2.symm
  · intro e
    rw [List.flatMap_append, ← List.append_assoc, List.mem_append, hm_new.2.2.2 e]
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    constructor
    · rintro (hnew | hC1)
      · exact hadd_le hnew
      · exact hH1_le ((hm1.2.2.2 s(u, v)).mp (List.mem_append_right _ hC1))
    · rintro (hH1 | ⟨hne, z, hz, hxz⟩)
      · have hmem := (hm1.2.2.2 s(u, v)).mpr hH1
        rcases List.mem_append.mp hmem with hP1 | hC1
        · exact Or.inl (Or.inl ⟨hH1.ne, hP1⟩)
        · exact Or.inr hC1
      · exact Or.inl (Or.inr ⟨hne, z, hz, hxz⟩)

private lemma addStar_deleteStar_eq {V : Type*} [Fintype V] {H : SimpleGraph V}
    {x : V} {Z : Finset V} (hZ : Z ⊆ nbr H x) :
    addStar (deleteStar H x Z) x Z = H := by
  ext u v
  simp only [addStar, deleteStar, addEdges, deleteEdges]
  constructor
  · rintro (⟨hH, _⟩ | ⟨_, z, hz, hEq⟩)
    · exact hH
    · have hxz : H.Adj x z := (mem_nbr H).mp (hZ hz)
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxz
      · exact hxz.symm
  · intro hH
    by_cases hex : ∃ z ∈ Z, s(u, v) = s(x, z)
    · exact Or.inr ⟨hH.ne, hex⟩
    · exact Or.inl ⟨hH, hex⟩

private lemma edgeCount_deleteStar_add {V : Type*} [Fintype V] {H : SimpleGraph V}
    {x : V} {Z : Finset V} (hZ : Z ⊆ nbr H x) :
    edgeCount (deleteStar H x Z) + Z.card = edgeCount H := by
  let E1 := (Finset.univ : Finset (Sym2 V)).filter fun e => e ∈ (deleteStar H x Z).edgeSet
  let E2 := Z.image fun z => s(x, z)
  have hinj : Function.Injective (fun z : V => s(x, z)) := by
    intro z1 z2 hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hE2_card : E2.card = Z.card := Finset.card_image_of_injective Z hinj
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨z, hz, rfl⟩ := mem_image.mp he2
    exact (mem_filter.mp he1).2.2 ⟨z, hz, rfl⟩
  have hunion : E1 ∪ E2 = (Finset.univ : Finset (Sym2 V)).filter fun e => e ∈ H.edgeSet := by
    ext e
    simp only [E1, E2, mem_union, mem_filter, mem_univ, true_and, mem_image]
    rcases sym2_exists_eq e with ⟨u, v, rfl⟩
    constructor
    · rintro (h1 | ⟨z, hz, hEq⟩)
      · exact h1.1
      · have hxz : H.Adj x z := (mem_nbr H).mp (hZ hz)
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxz
        · exact hxz.symm
    · intro hH
      by_cases hex : ∃ z ∈ Z, s(u, v) = s(x, z)
      · obtain ⟨z, hz, hEq⟩ := hex
        exact Or.inr ⟨z, hz, hEq.symm⟩
      · exact Or.inl ⟨hH, hex⟩
  change E1.card + Z.card = edgeCount H
  rw [← hE2_card, ← Finset.card_union_of_disjoint hdisj, hunion]
  rfl

/-! ## Section 2: Lemma 2 (`lovasz_mixed`) -/

private def MixedAt.{u} (r : ℕ) : Prop :=
  ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
    2 * edgeCount H - NonIsolatedCount H = r →
    ∃ P C : List (List W), Mixed H P C ∧ 2 * (P.length + C.length) ≤ NonIsolatedCount H

private lemma mixedAt_all.{u} (r : ℕ) : MixedAt.{u} r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro W _ H hr
    by_cases hr0 : r = 0
    · -- Base case: `2 * edgeCount H = NonIsolatedCount H`.
      have hle := active_le_two_edgeCount H
      have heq : 2 * edgeCount H = NonIsolatedCount H := by omega
      obtain ⟨P, hP, hPlen, _⟩ := trivial_pathDecomposition H
      refine ⟨P, [], (pathDecomposition_iff_mixed_nil H P).mp hP, ?_⟩
      simp only [List.length_nil, add_zero, hPlen]
      omega
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      by_cases hev : (evenActive H).Nonempty
      · -- Case A: some positive even-degree vertex `v` exists.
        obtain ⟨v, hv⟩ := hev
        obtain ⟨hv_pos, hv_even⟩ := mem_evenActive_iff.mp hv
        obtain ⟨x, hx_nbr⟩ := Finset.card_pos.mp hv_pos
        have hvx : H.Adj x v := ((mem_nbr H).mp hx_nbr).symm
        let Z : Finset W := evenNbr H x
        have hvZ : v ∈ Z := mem_evenNbr_iff.mpr ⟨hvx, hv⟩
        have hZ_pos : 1 ≤ Z.card := Finset.card_pos.mpr ⟨v, hvZ⟩
        have hZ_sub : Z ⊆ nbr H x := Finset.filter_subset _ _
        have hxZ : x ∉ Z := fun hx => ((mem_nbr H).mp (hZ_sub hx)).ne rfl
        let H1 := deleteStar H x Z
        have hH1_edges : edgeCount H1 + Z.card = edgeCount H := edgeCount_deleteStar_add hZ_sub
        have hact_sub : active H1 ⊆ active H := by
          intro u hu
          have hsub : nbr H1 u ⊆ nbr H u :=
            fun y hy => (mem_nbr H).mpr (deleteStar_le H x Z ((mem_nbr H1).mp hy))
          have hpos : 0 < (nbr H1 u).card := (mem_filter.mp hu).2
          have hle := Finset.card_le_card hsub
          exact mem_filter.mpr ⟨mem_univ u, by omega⟩
        have hH1_nle : NonIsolatedCount H1 ≤ NonIsolatedCount H := Finset.card_le_card hact_sub
        have hact_cov : active H ⊆ insert x (active H1) := by
          intro u hu
          by_cases hux : u = x
          · subst hux; exact mem_insert_self _ _
          · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ u, ?_⟩)
            rw [card_nbr_deleteStar hZ_sub u, if_neg hux]
            by_cases huZ : u ∈ Z
            · rw [if_pos huZ]
              have hu_ev := mem_evenActive_iff.mp (mem_evenNbr_iff.mp huZ).2
              omega
            · rw [if_neg huZ]
              exact (mem_filter.mp hu).2
        have hH1_nge : NonIsolatedCount H ≤ NonIsolatedCount H1 + 1 := by
          calc NonIsolatedCount H = (active H).card := rfl
            _ ≤ (insert x (active H1)).card := Finset.card_le_card hact_cov
            _ ≤ (active H1).card + 1 := Finset.card_insert_le _ _
        have hlt : 2 * edgeCount H1 - NonIsolatedCount H1 < r := by
          have h1 := active_le_two_edgeCount H
          have h2 := active_le_two_edgeCount H1
          omega
        obtain ⟨P1, C1, hm1, hbound1⟩ :=
          ih (2 * edgeCount H1 - NonIsolatedCount H1) hlt W H1 rfl
        let F1 := graphOfSym2 (· ∈ P1.flatMap steps)
        obtain ⟨hF1_pd, hF1_le, _, _⟩ := pathPart_spec hm1
        have hH1_nadj : ∀ z ∈ Z, ¬ H1.Adj x z := fun z hz h => h.2 ⟨z, hz, rfl⟩
        have hfresh : FreshStar F1 x Z :=
          ⟨hxZ, fun z hz hF => hH1_nadj z hz (hF1_le hF)⟩
        have hends : ∀ u ∈ nbr F1 x ∪ Z, 0 < ends P1 u := by
          intro u hu
          rcases mem_union.mp hu with huF | huZ
          · have hH1u : H1.Adj x u := hF1_le ((mem_nbr F1).mp huF)
            have hHu : H.Adj x u := hH1u.1
            have hu_notZ : u ∉ Z := fun h => hH1u.2 ⟨u, h, rfl⟩
            have hu_pos : 0 < (nbr H u).card := Finset.card_pos.mpr ⟨x, (mem_nbr H).mpr hHu.symm⟩
            have hu_oddH : (nbr H u).card % 2 = 1 := by
              by_contra hne
              have hev_u : u ∈ evenActive H := mem_evenActive_iff.mpr ⟨hu_pos, by omega⟩
              exact hu_notZ (mem_evenNbr_iff.mpr ⟨hHu, hev_u⟩)
            have hu_oddH1 : (nbr H1 u).card % 2 = 1 := by
              rw [card_nbr_deleteStar hZ_sub u, if_neg hHu.ne.symm, if_neg hu_notZ]
              exact hu_oddH
            exact odd_imp_ends_pos hm1 hu_oddH1
          · have hu_ev := mem_evenActive_iff.mp (mem_evenNbr_iff.mp huZ).2
            have hux : u ≠ x := fun h => hxZ (h ▸ huZ)
            have hu_oddH1 : (nbr H1 u).card % 2 = 1 := by
              rw [card_nbr_deleteStar hZ_sub u, if_neg hux, if_pos huZ]
              omega
            exact odd_imp_ends_pos hm1 hu_oddH1
        obtain ⟨R, Cnew, hm_new, _, hlen_new, _, _⟩ := star hF1_pd hfresh hends
        have hm_comb := combine_star_mixed hm1 hH1_nadj hm_new
        have hH_eq : addStar H1 x Z = H := addStar_deleteStar_eq hZ_sub
        rw [hH_eq] at hm_comb
        refine ⟨R, Cnew ++ C1, hm_comb, ?_⟩
        rw [List.length_append]
        omega
      · -- Case B: `evenActive H = ∅`, so every active vertex of `H` is odd.
        rw [Finset.not_nonempty_iff_eq_empty] at hev
        have hall_odd : ∀ v ∈ active H, (nbr H v).card % 2 = 1 := by
          intro v hv
          have hv_pos : 0 < (nbr H v).card := (mem_filter.mp hv).2
          by_contra hne
          have hv_ev : v ∈ evenActive H := mem_evenActive_iff.mpr ⟨hv_pos, by omega⟩
          rw [hev] at hv_ev
          exact notMem_empty v hv_ev
        have hodd_eq_n : OddVertexCount H = NonIsolatedCount H := by
          unfold OddVertexCount NonIsolatedCount active
          congr 1
          ext v
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro h; omega
          · intro h; exact hall_odd v (mem_filter.mpr ⟨mem_univ v, h⟩)
        have hn_even : Even (NonIsolatedCount H) := hodd_eq_n ▸ even_oddVertexCount H
        -- Find a vertex `x ∈ active H` with degree `≥ 3`.
        have hex_x : ∃ x ∈ active H, 3 ≤ (nbr H x).card := by
          by_contra hno
          push Not at hno
          have hsum_act : ∑ v ∈ active H, (nbr H v).card = 2 * edgeCount H := by
            rw [← sum_deg_eq_two_edgeCount H]
            refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
            simp only [active, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hv
            exact hv
          have hsum_one : ∑ v ∈ active H, (nbr H v).card = NonIsolatedCount H := by
            calc ∑ v ∈ active H, (nbr H v).card
                = ∑ _v ∈ active H, 1 := Finset.sum_congr rfl fun v hv => by
                    have hlt3 := hno v hv
                    have hodd := hall_odd v hv
                    omega
              _ = NonIsolatedCount H := by simp [NonIsolatedCount]
          omega
        obtain ⟨x, hx_act, hx_deg3⟩ := hex_x
        obtain ⟨z, hz_nbr⟩ := Finset.card_pos.mp (by omega : 0 < (nbr H x).card)
        have hxz_adj : H.Adj x z := (mem_nbr H).mp hz_nbr
        have hxz_ne : x ≠ z := hxz_adj.ne
        let G0 : SimpleGraph W := deleteEdges H {s(x, z)}
        let H1 : SimpleGraph (Option W) := attachLeaf G0 z
        -- Compute exact degrees in `H1`.
        have hdeg_none : (nbr H1 none).card = 1 := by
          have heq : nbr H1 none = {some z} := by
            ext u; cases u <;> simp [mem_nbr, H1, attachLeaf]
          rw [heq, card_singleton]
        have hdeg_x : (nbr H1 (some x)).card = (nbr H x).card - 1 := by
          have heq : nbr H1 (some x) = ((nbr H x).erase z).image some := by
            ext u
            cases u with
            | none =>
              simp [mem_nbr, H1, attachLeaf, hxz_ne]
            | some y =>
              simp only [mem_nbr, H1, attachLeaf, G0, deleteEdges, Set.mem_singleton_iff,
                mem_image, mem_erase, Option.some.injEq, exists_eq_right]
              constructor
              · rintro ⟨hxy, hne_e⟩
                exact ⟨fun hyz => hne_e (hyz ▸ rfl), hxy⟩
              · rintro ⟨hyz, hxy⟩
                refine ⟨hxy, fun hEq => ?_⟩
                rw [Sym2.eq_iff] at hEq
                rcases hEq with ⟨_, h1⟩ | ⟨h1, _⟩
                · exact hyz h1
                · exact hxz_ne h1
          rw [heq, Finset.card_image_of_injective _ (Option.some_injective W),
            Finset.card_erase_of_mem hz_nbr]
        have hdeg_other : ∀ v : W, v ≠ x → (nbr H1 (some v)).card = (nbr H v).card := by
          intro v hvx
          by_cases hvz : v = z
          · subst hvz
            have heq : nbr H1 (some v) = insert none (((nbr H v).erase x).image some) := by
              ext u
              cases u with
              | none =>
                simp [mem_nbr, H1, attachLeaf]
              | some y =>
                simp only [mem_nbr, H1, attachLeaf, G0, deleteEdges, Set.mem_singleton_iff,
                  mem_insert, reduceCtorEq, false_or, mem_image, mem_erase, Option.some.injEq,
                  exists_eq_right]
                constructor
                · rintro ⟨hvy, hne_e⟩
                  exact ⟨fun hyx => hne_e (hyx ▸ Sym2.eq_swap), hvy⟩
                · rintro ⟨hyx, hvy⟩
                  refine ⟨hvy, fun hEq => ?_⟩
                  rw [Sym2.eq_iff] at hEq
                  rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hvx h1
                  · exact hyx h2
            have hnot_none : (none : Option W) ∉ ((nbr H v).erase x).image some := by simp
            have hx_in_z : x ∈ nbr H v := (mem_nbr H).mpr hxz_adj.symm
            rw [heq, Finset.card_insert_of_notMem hnot_none,
              Finset.card_image_of_injective _ (Option.some_injective W),
              Finset.card_erase_of_mem hx_in_z]
            have hpos_z : 0 < (nbr H v).card := Finset.card_pos.mpr ⟨x, hx_in_z⟩
            omega
          · have heq : nbr H1 (some v) = (nbr H v).image some := by
              ext u
              cases u with
              | none =>
                simp [mem_nbr, H1, attachLeaf, hvz]
              | some y =>
                simp only [mem_nbr, H1, attachLeaf, G0, deleteEdges, Set.mem_singleton_iff,
                  mem_image, Option.some.injEq, exists_eq_right]
                constructor
                · exact fun h => h.1
                · intro hvy
                  refine ⟨hvy, fun hEq => ?_⟩
                  rw [Sym2.eq_iff] at hEq
                  rcases hEq with ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact hvx h1
                  · exact hvz h2
            rw [heq, Finset.card_image_of_injective _ (Option.some_injective W)]
        -- Compute `NonIsolatedCount H1 = NonIsolatedCount H + 1` and `edgeCount H1 = edgeCount H`.
        have hact_H1 : active H1 = insert none ((active H).image some) := by
          ext u
          cases u with
          | none =>
            simp only [active, mem_filter, mem_univ, true_and, mem_insert, true_or, iff_true]
            rw [hdeg_none]
            omega
          | some v =>
            simp only [active, mem_filter, mem_univ, true_and, mem_insert, reduceCtorEq, false_or,
              mem_image, Option.some.injEq, exists_eq_right]
            by_cases hvx : v = x
            · subst hvx
              rw [hdeg_x]
              omega
            · rw [hdeg_other v hvx]
        have hH1_n : NonIsolatedCount H1 = NonIsolatedCount H + 1 := by
          unfold NonIsolatedCount
          rw [hact_H1, Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (Option.some_injective W)]
        have hH1_edges : edgeCount H1 = edgeCount H := by
          have hsum1 := sum_deg_eq_two_edgeCount H1
          have hsum0 := sum_deg_eq_two_edgeCount H
          rw [Fintype.sum_option, hdeg_none] at hsum1
          have hs1 : ∑ v : W, (nbr H1 (some v)).card =
              (nbr H1 (some x)).card + ∑ v ∈ Finset.univ.erase x, (nbr H1 (some v)).card :=
            (Finset.add_sum_erase Finset.univ (fun v => (nbr H1 (some v)).card) (mem_univ x)).symm
          have hs0 : ∑ v : W, (nbr H v).card =
              (nbr H x).card + ∑ v ∈ Finset.univ.erase x, (nbr H v).card :=
            (Finset.add_sum_erase Finset.univ (fun v => (nbr H v).card) (mem_univ x)).symm
          have hrest : ∑ v ∈ Finset.univ.erase x, (nbr H1 (some v)).card =
              ∑ v ∈ Finset.univ.erase x, (nbr H v).card :=
            Finset.sum_congr rfl fun v hv => hdeg_other v (mem_erase.mp hv).1
          rw [hs1, hdeg_x, hrest] at hsum1
          rw [hs0] at hsum0
          omega
        have hlt : 2 * edgeCount H1 - NonIsolatedCount H1 < r := by
          rw [hH1_edges, hH1_n]
          omega
        -- Apply strong IH at `Option W` (same universe `u`!).
        obtain ⟨P1, C1, hm1, hbound1⟩ :=
          ih (2 * edgeCount H1 - NonIsolatedCount H1) hlt (Option W) H1 rfl
        -- Restore `s(some x, none)` into the path part of `H1` via `star`.
        let F1 := graphOfSym2 (· ∈ P1.flatMap steps)
        obtain ⟨hF1_pd, hF1_le, _, _⟩ := pathPart_spec hm1
        have hH1_nadj_none : ¬ H1.Adj (some x) none := by
          simp [H1, attachLeaf, hxz_ne]
        have hH1_nadj_Z : ∀ u ∈ ({none} : Finset (Option W)), ¬ H1.Adj (some x) u := by
          intro u hu
          rw [mem_singleton.mp hu]
          exact hH1_nadj_none
        have hfresh : FreshStar F1 (some x) {none} :=
          ⟨by simp, fun u hu hF => hH1_nadj_Z u hu (hF1_le hF)⟩
        obtain ⟨P2, Cnew, hm_new, _, hlen_new, hCnew_le, _⟩ := star hF1_pd hfresh (fun u hu => by
          rcases (@Finset.mem_union _ (Classical.decEq _) _ _ _).mp hu with huF | huZ
          · have hH1u : H1.Adj (some x) u := hF1_le ((mem_nbr F1).mp huF)
            cases u with
            | none => exact (hH1_nadj_none hH1u).elim
            | some y =>
              have hHy : H.Adj x y := hH1u.1
              have hyx : y ≠ x := hHy.ne.symm
              have hy_act : y ∈ active H := (mem_active_iff H).mpr ⟨x, hHy.symm⟩
              have hy_odd : (nbr H1 (some y)).card % 2 = 1 := by
                rw [hdeg_other y hyx]
                exact hall_odd y hy_act
              exact odd_imp_ends_pos hm1 hy_odd
          · rw [mem_singleton.mp huZ]
            exact odd_imp_ends_pos hm1 (by omega : (nbr H1 none).card % 2 = 1))
        have hCnew_nil : Cnew = [] :=
          List.eq_nil_of_length_eq_zero (by simp at hCnew_le; omega)
        subst hCnew_nil
        have hP2_len : P2.length = P1.length := by simpa using hlen_new
        let H2 : SimpleGraph (Option W) := addEdges H1 {s(some x, none)}
        have hH2_star : addStar H1 (some x) {none} = H2 := by
          ext u v
          simp [H2, addStar, addEdges]
        have hm2 : Mixed H2 P2 C1 := by
          have hm_comb := combine_star_mixed hm1 hH1_nadj_Z hm_new
          simpa only [List.nil_append, hH2_star] using hm_comb
        -- Every `v ∈ active H` has `some v` odd in `H2`, hence `1 ≤ ends P2 (some v)`.
        have hdeg_H2_some : ∀ v : W, (nbr H2 (some v)).card = (nbr H v).card := by
          intro v
          have hadd := card_nbr_addEdge (F := H1) (x := some x) (a := none)
            (by simp) hH1_nadj_none (some v)
          change (nbr H2 (some v)).card = _ at hadd
          by_cases hvx : v = x
          · subst hvx
            simp only [ite_true, true_or] at hadd
            rw [hadd, hdeg_x]
            omega
          · have hcond : ¬ (some v = some x ∨ some v = none) := by simp [hvx]
            rw [if_neg hcond, add_zero] at hadd
            rw [hadd, hdeg_other v hvx]
        have hends_some : ∀ v ∈ active H, 1 ≤ ends P2 (some v) := by
          intro v hv
          have hodd2 : (nbr H2 (some v)).card % 2 = 1 := by
            rw [hdeg_H2_some v]
            exact hall_odd v hv
          exact odd_imp_ends_pos hm2 hodd2
        -- Endpoint sum vs even budget forces `C1 = []` and `ends P2 none = 0`!
        have hsum_ends : ends P2 none + NonIsolatedCount H ≤ 2 * P2.length := by
          have htot := ends_sum_eq (fun p hp => (hm2.1 p hp).1)
          rw [Fintype.sum_option] at htot
          have hge : NonIsolatedCount H ≤ ∑ v : W, ends P2 (some v) := by
            calc NonIsolatedCount H = ∑ _v ∈ active H, 1 := by simp [NonIsolatedCount]
              _ ≤ ∑ v ∈ active H, ends P2 (some v) := Finset.sum_le_sum hends_some
              _ ≤ ∑ v : W, ends P2 (some v) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          omega
        have hbound2 : 2 * (P2.length + C1.length) ≤ NonIsolatedCount H := by
          obtain ⟨k, hk⟩ := hn_even
          rw [hH1_n, ← hP2_len] at hbound1
          omega
        have hC1_nil : C1 = [] :=
          List.eq_nil_of_length_eq_zero (by omega)
        subst hC1_nil
        have hend0 : ends P2 none = 0 := by omega
        have hP2_pd : PathDecomposition H2 P2 := (pathDecomposition_iff_mixed_nil H2 P2).mpr hm2
        -- Suppress the degree-2 subdivision vertex `none` to recover a decomposition of `H`.
        have hG0_not : ¬ G0.Adj x z := fun h => h.2 rfl
        have hH2_some : ∀ a b : W, H2.Adj (some a) (some b) ↔ G0.Adj a b := by
          intro a b
          simp only [H2, H1, addEdges, attachLeaf, Set.mem_singleton_iff, Sym2.eq_iff,
            reduceCtorEq, and_false, false_and, or_self, or_false]
        have hH2_none : ∀ a : W, H2.Adj none (some a) ↔ a = x ∨ a = z := by
          intro a
          simp only [H2, H1, addEdges, attachLeaf, ne_eq, reduceCtorEq, not_false_eq_true,
            Set.mem_singleton_iff, Sym2.eq_iff, Option.some.injEq, false_and, true_and, false_or]
          tauto
        obtain ⟨R, hR, hRlen⟩ :=
          suppress_subdivision G0 x z hxz_ne hG0_not H2 hH2_some hH2_none P2 hP2_pd hend0
        have hG0_add : addEdges G0 {s(x, z)} = H := by
          ext u v
          simp only [G0, addEdges, deleteEdges, Set.mem_singleton_iff]
          constructor
          · rintro (⟨hH, _⟩ | ⟨_, hEq⟩)
            · exact hH
            · rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hxz_adj
              · exact hxz_adj.symm
          · intro hH
            by_cases hEq : s(u, v) = s(x, z)
            · exact Or.inr ⟨hH.ne, hEq⟩
            · exact Or.inl ⟨hH, hEq⟩
        rw [hG0_add] at hR
        refine ⟨R, [], (pathDecomposition_iff_mixed_nil H R).mp hR, ?_⟩
        simp only [List.length_nil, add_zero, hRlen]
        omega

/-- **Lemma 2 (Lovasz Mixed Partition):**
    Every finite simple graph `G` admits a mixed path/cycle decomposition `(P, C)`
    with `2 * (P.length + C.length) ≤ NonIsolatedCount G`. -/
theorem lovasz_mixed {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ P C : List (List V), Mixed G P C ∧ 2 * (P.length + C.length) ≤ NonIsolatedCount G :=
  mixedAt_all (2 * edgeCount G - NonIsolatedCount G) V G rfl

/-! ## Section 3: Lemma 3 (`independent_even`) -/

/-- **Lemma 3 (Independent Even Vertices):**
    If the positive even-degree vertices of `G` form an independent set,
    then `G` admits a path decomposition `P` with `2 * P.length ≤ NonIsolatedCount G`. -/
theorem independent_even {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hind : ∀ x ∈ evenActive G, evenNbr G x = ∅) :
    ∃ P : List (List V), PathDecomposition G P ∧ 2 * P.length ≤ NonIsolatedCount G := by
  have helim : ∀ (k : ℕ) (P C : List (List V)),
      C.length = k →
      Mixed G P C →
      2 * (P.length + C.length) ≤ NonIsolatedCount G →
      ∃ P' : List (List V), PathDecomposition G P' ∧ 2 * P'.length ≤ NonIsolatedCount G := by
    intro k
    induction k with
    | zero =>
      intro P C hk hm hbound
      have hC0 : C = [] := List.eq_nil_of_length_eq_zero hk
      subst hC0
      exact ⟨P, (pathDecomposition_iff_mixed_nil G P).mpr hm, by simpa using hbound⟩
    | succ k ih =>
      intro P C hk hm hbound
      cases C with
      | nil => simp at hk
      | cons S C' =>
        have hk' : C'.length = k := by simpa using hk
        have hS : SimpleCycle G S := hm.2.1 S List.mem_cons_self
        have hSne : S ≠ [] := by
          intro h; rw [h] at hS; simp [SimpleCycle] at hS
        -- Choose `x ∈ S`: even if `S` contains an even vertex, otherwise any vertex of `S`.
        have hx_ex : ∃ x ∈ S, x ∈ evenActive G ∨ ∀ u ∈ S, u ∉ evenActive G := by
          by_cases hev : ∃ u ∈ S, u ∈ evenActive G
          · obtain ⟨x, hxS, hxev⟩ := hev
            exact ⟨x, hxS, Or.inl hxev⟩
          · exact ⟨S.head hSne, List.head_mem hSne, Or.inr fun u hu huev => hev ⟨u, hu, huev⟩⟩
        obtain ⟨x, hxS, hx_prop⟩ := hx_ex
        -- Pick a cycle neighbour `y` of `x` on `S`.
        obtain ⟨y, _, hyS, _, _, hyx, _, hnbrS⟩ := cycle_two_nbrs hS.1 hS.2.1 hxS
        have hxy_cyc : s(x, y) ∈ cycleSteps S := (hnbrS y).mpr (Or.inl rfl)
        have hxy_G : G.Adj x y := hS.2.2 s(x, y) hxy_cyc
        -- `y` is odd in `G`, hence has a path endpoint in `P`.
        have hy_odd : (nbr G y).card % 2 = 1 := by
          have hy_pos : 0 < (nbr G y).card := Finset.card_pos.mpr ⟨x, (mem_nbr G).mpr hxy_G.symm⟩
          by_contra hne
          have hy_ev : y ∈ evenActive G := mem_evenActive_iff.mpr ⟨hy_pos, by omega⟩
          rcases hx_prop with hxev | hall_no
          · have hy_mem : y ∈ evenNbr G x := mem_evenNbr_iff.mpr ⟨hxy_G, hy_ev⟩
            rw [hind x hxev] at hy_mem
            exact notMem_empty y hy_mem
          · exact hall_no y hyS hy_ev
        have hy_ends_pos : 0 < ends P y := odd_imp_ends_pos hm hy_odd
        -- Extract path part `F` of `Mixed G P (S :: C')`.
        let F := graphOfSym2 (· ∈ P.flatMap steps)
        obtain ⟨hF_pd, hF_le, hF_edges, hdisj_PC⟩ := pathPart_spec hm
        have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hF_pd.1 p hp).1
        have hxy_notP : s(x, y) ∉ P.flatMap steps := fun h =>
          hdisj_PC s(x, y) h (List.mem_flatMap.mpr ⟨S, List.mem_cons_self, hxy_cyc⟩)
        have hF_nadj : ¬ F.Adj x y := fun h => hxy_notP ((hF_edges s(x, y)).mp h)
        -- Open `S` at `s(x, y)` to obtain path `o` from `x` to `y`.
        obtain ⟨o, ho_len, ho_nd, ho_mem, ⟨hone, ho_head, _⟩, ho_bag⟩ :=
          open_cycle_at_edge hS.1 hS.2.1 hxy_cyc
        have ho_steps_G : ∀ e ∈ steps o, e ∈ G.edgeSet := by
          intro e he
          have hmem_S := iff_of_eq (congrArg (e ∈ ·) ho_bag)
          simp only [Multiset.mem_coe, Multiset.mem_cons] at hmem_S
          exact hS.2.2 e (hmem_S.mpr (Or.inr he))
        -- Run a single route from `y` centred at `x` on `(F, P)`.
        let s0 := canonOcc hP2 y hy_ends_pos
        have hs0 : occVertex hP2 s0 = y := occVertex_canonOcc hP2 y hy_ends_pos
        have hroute := single_route_or_blocked hF_pd s0 (hs0.symm ▸ hyx) (hs0.symm ▸ hF_nadj)
        dsimp only at hroute
        rw [hs0] at hroute
        rcases hroute with ⟨R, hR, hRlen, _⟩ | ⟨z, R, hz_miss, hR, hRlen⟩
        · -- Case 1 (Success): add `o` to `R`, removing cycle `S`.
          have hR_bag : (↑(R.flatMap steps) : Multiset (Sym2 V)) =
              s(x, y) ::ₘ ↑(P.flatMap steps) := by
            refine multiset_eq_of_nodup (Multiset.coe_nodup.mpr hR.2.1)
              (Multiset.nodup_cons.mpr ⟨by simpa using hxy_notP, Multiset.coe_nodup.mpr hF_pd.2.1⟩) ?_
            intro e
            rw [Multiset.mem_coe, Multiset.mem_cons, Multiset.mem_coe, hR.2.2 e, hF_pd.2.2 e]
            rcases sym2_exists_eq e with ⟨u, v, rfl⟩
            change (addEdges F {s(x, y)}).Adj u v ↔ s(u, v) = s(x, y) ∨ F.Adj u v
            simp only [addEdges, Set.mem_singleton_iff]
            constructor
            · rintro (hF | ⟨_, hEq⟩)
              · exact Or.inr hF
              · exact Or.inl hEq
            · rintro (hEq | hF)
              · exact Or.inr ⟨by
                  rw [Sym2.eq_iff] at hEq
                  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hyx.symm
                  · exact hyx, hEq⟩
              · exact Or.inl hF
          have hbag_eq : (↑((o :: R).flatMap steps ++ C'.flatMap cycleSteps) : Multiset (Sym2 V)) =
              ↑(P.flatMap steps ++ (S :: C').flatMap cycleSteps) := by
            simp only [List.flatMap_cons, ← Multiset.coe_add, hR_bag, ho_bag,
              Multiset.add_cons, Multiset.cons_add]
            ac_rfl
          have hadd_le : addEdges F {s(x, y)} ≤ G := by
            intro u v h
            rcases h with hF | ⟨_, hEq⟩
            · exact hF_le hF
            · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hxy_G
              · exact hxy_G.symm
          have hm_next : Mixed G (o :: R) C' := by
            refine ⟨fun p hp => ?_, fun c hc => hm.2.1 c (List.mem_cons_of_mem S hc),
              accounts_of_multiset_eq hm.2.2 hbag_eq⟩
            rcases List.mem_cons.mp hp with rfl | hpR
            · exact ⟨by have := hS.1; omega, ho_nd, ho_steps_G⟩
            · have hsp := hR.1 p hpR
              exact ⟨hsp.1, hsp.2.1, fun e he => edgeSet_mono_of_le hadd_le (hsp.2.2 e he)⟩
          exact ih (o :: R) C' hk' hm_next (by simp only [List.length_cons] at hbound ⊢; omega)
        · -- Case 2 (Blocked at `z`): prepend `z` to `o` and add `z :: o` to `R`.
          have hxz_F : F.Adj x z := (mem_nbr F).mp (mem_filter.mp hz_miss).1
          have hxz_G : G.Adj x z := hF_le hxz_F
          have hz_ends0 : ends P z = 0 := (mem_filter.mp hz_miss).2
          have hz_ev : z ∈ evenActive G := by
            have hz_pos : 0 < (nbr G z).card := Finset.card_pos.mpr ⟨x, (mem_nbr G).mpr hxz_G.symm⟩
            have hdeg := mixed_degree_eq hm z
            rw [hz_ends0] at hdeg
            exact mem_evenActive_iff.mpr ⟨hz_pos, by omega⟩
          have hz_notS : z ∉ S := by
            intro hzS
            rcases hx_prop with hxev | hall_no
            · have hz_mem : z ∈ evenNbr G x := mem_evenNbr_iff.mpr ⟨hxz_G, hz_ev⟩
              rw [hind x hxev] at hz_mem
              exact notMem_empty z hz_mem
            · exact hall_no z hzS hz_ev
          have hz_noto : z ∉ o := fun h => hz_notS ((ho_mem z).mp h)
          have hsteps_zo : steps (z :: o) = s(x, z) :: steps o := by
            cases ho_eq : o with
            | nil => exact (hone ho_eq).elim
            | cons a t =>
              have hax : a = x := by simpa [ho_eq] using ho_head
              subst hax
              rw [steps_cons_cons, Sym2.eq_swap]
          have hxz_inP : s(x, z) ∈ P.flatMap steps := (hF_edges s(x, z)).mp hxz_F
          have hne_edges : s(x, z) ≠ s(x, y) := fun hEq => hxy_notP (hEq ▸ hxz_inP)
          have hxz_notR : s(x, z) ∉ R.flatMap steps := by
            rw [hR.2.2, mem_edgeSet]
            rintro (⟨_, hnot⟩ | ⟨_, hEq⟩)
            · exact hnot rfl
            · exact hne_edges hEq
          have hR_bag : s(x, z) ::ₘ (↑(R.flatMap steps) : Multiset (Sym2 V)) =
              s(x, y) ::ₘ ↑(P.flatMap steps) := by
            refine multiset_eq_of_nodup
              (Multiset.nodup_cons.mpr ⟨by simpa using hxz_notR, Multiset.coe_nodup.mpr hR.2.1⟩)
              (Multiset.nodup_cons.mpr ⟨by simpa using hxy_notP, Multiset.coe_nodup.mpr hF_pd.2.1⟩) ?_
            intro e
            rw [Multiset.mem_cons, Multiset.mem_coe, Multiset.mem_cons, Multiset.mem_coe,
              hR.2.2 e, hF_pd.2.2 e]
            rcases sym2_exists_eq e with ⟨u, v, rfl⟩
            change s(u, v) = s(x, z) ∨ (addEdges (deleteEdges F {s(x, z)}) {s(x, y)}).Adj u v ↔
              s(u, v) = s(x, y) ∨ F.Adj u v
            simp only [addEdges, deleteEdges, Set.mem_singleton_iff]
            constructor
            · rintro (hEq | ⟨hF, _⟩ | ⟨_, hEq⟩)
              · exact Or.inr (by
                  rw [Sym2.eq_iff] at hEq
                  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hxz_F
                  · exact hxz_F.symm)
              · exact Or.inr hF
              · exact Or.inl hEq
            · rintro (hEq | hF)
              · exact Or.inr (Or.inr ⟨by
                  rw [Sym2.eq_iff] at hEq
                  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hyx.symm
                  · exact hyx, hEq⟩)
              · by_cases hEq : s(u, v) = s(x, z)
                · exact Or.inl hEq
                · exact Or.inr (Or.inl ⟨hF, hEq⟩)
          have hbag_eq : (↑(((z :: o) :: R).flatMap steps ++ C'.flatMap cycleSteps) : Multiset (Sym2 V)) =
              ↑(P.flatMap steps ++ (S :: C').flatMap cycleSteps) := by
            simp only [List.flatMap_cons, hsteps_zo, ← Multiset.coe_add, ← Multiset.cons_coe,
              ho_bag]
            calc (s(x, z) ::ₘ (↑(steps o) : Multiset (Sym2 V))) + ↑(R.flatMap steps) + ↑(C'.flatMap cycleSteps)
                = ↑(steps o) + (s(x, z) ::ₘ ↑(R.flatMap steps)) + ↑(C'.flatMap cycleSteps) := by
                    simp only [Multiset.cons_add, Multiset.add_cons]
              _ = ↑(steps o) + (s(x, y) ::ₘ ↑(P.flatMap steps)) + ↑(C'.flatMap cycleSteps) := by
                    rw [hR_bag]
              _ = ↑(P.flatMap steps) + ((s(x, y) ::ₘ ↑(steps o)) + ↑(C'.flatMap cycleSteps)) := by
                    simp only [Multiset.cons_add, Multiset.add_cons]; ac_rfl
          have hadd_le : addEdges (deleteEdges F {s(x, z)}) {s(x, y)} ≤ G := by
            intro u v h
            rcases h with ⟨hF, _⟩ | ⟨_, hEq⟩
            · exact hF_le hF
            · rw [Set.mem_singleton_iff, Sym2.eq_iff] at hEq
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hxy_G
              · exact hxy_G.symm
          have hm_next : Mixed G ((z :: o) :: R) C' := by
            refine ⟨fun p hp => ?_, fun c hc => hm.2.1 c (List.mem_cons_of_mem S hc),
              accounts_of_multiset_eq hm.2.2 hbag_eq⟩
            rcases List.mem_cons.mp hp with rfl | hpR
            · refine ⟨by have := hS.1; simp only [List.length_cons]; omega,
                List.nodup_cons.mpr ⟨hz_noto, ho_nd⟩, fun e he => ?_⟩
              rw [hsteps_zo, List.mem_cons] at he
              rcases he with rfl | heo
              · exact hxz_G
              · exact ho_steps_G e heo
            · have hsp := hR.1 p hpR
              exact ⟨hsp.1, hsp.2.1, fun e he => edgeSet_mono_of_le hadd_le (hsp.2.2 e he)⟩
          exact ih ((z :: o) :: R) C' hk' hm_next
            (by simp only [List.length_cons] at hbound ⊢; omega)
  obtain ⟨P0, C0, hm0, hbound0⟩ := lovasz_mixed G
  exact helim C0.length P0 C0 rfl hm0 hbound0

end
end Gallai
