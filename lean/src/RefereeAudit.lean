import AuditBound5_8
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Independent Referee Audit: Phase 7 Milestone L5 (`AuditBound5_8`)

Restates the headline unconditional `5n/8 = 0.625000n` Gallai path-decomposition theorems with
ZERO `Gallai.*` symbols in every exported theorem type (using exclusively stock Mathlib and,
where canonical, upstream `SimpleGraph.IsDecomposition`):

1. `referee_canonical_main_5_8_bound`: full potential theorem
   `16 * D.card + o(G) <= 10 * n_act(G) + 2 * t_{K3}(G)` for every finite simple graph `G`,
   with official `SimpleGraph.IsDecomposition G D`, `Walk.IsPath`, and `H.edgeSet.Nonempty`,
   restating `n_act`, `o`, and `t_{K3}` directly in stock Mathlib `Finset` terms.
2. `referee_canonical_connected_n_ge_4_5_8`: connected graphs on `n >= 4` vertices have an
   official positive path decomposition of size `D.card <= 5 * Fintype.card V / 8`.
3. `referee_canonical_connected_not_K3_5_8`: sharper all-order connected corollary proving
   `D.card <= 5 * Fintype.card V / 8` for EVERY connected finite simple graph not isomorphic
   to `K_3` (covering `K_1`, `K_2`, `P_3`, and all connected `n >= 4`).
4. `referee_strict_raw_fin_connected_n_ge_4_5_8`: completely definition-free `Fin n` theorem
   using ZERO `Gallai.*` and ZERO `FormalConjecturesForMathlib.*` symbols.
-/

namespace RefereeL5

noncomputable section
open scoped Classical
open SimpleGraph Finset

/-- Theorem 1 (Canonical Full Potential Bound, Zero `Gallai.*` Symbols):
    Every finite simple graph `G` has an official `SimpleGraph.IsDecomposition` into
    positive-length simple paths satisfying
    `16 * D.card + o(G) <= 10 * n_act(G) + 2 * t_{K3}(G)`. -/
theorem referee_canonical_main_5_8_bound {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ H = w.toSubgraph) ∧
      SimpleGraph.IsDecomposition G D ∧
      (∀ H ∈ D, H.edgeSet.Nonempty) ∧
      16 * D.card +
          (Finset.univ.filter fun x : V => (Finset.univ.filter fun y => G.Adj x y).card % 2 = 1).card ≤
        10 * (Finset.univ.filter fun x : V => 0 < (Finset.univ.filter fun y => G.Adj x y).card).card +
          2 * ((Finset.univ : Finset V).powerset.filter fun S =>
            S.card = 3 ∧ ∀ x ∈ S, ∀ y, G.Adj x y ↔ y ∈ S ∧ y ≠ x).card := by
  obtain ⟨D, hpaths, hdecomp, hnonemp, hbound⟩ := Gallai.main_5_8_bound G
  have hodd : Gallai.OddVertexCount G =
      (Finset.univ.filter fun x : V => (Finset.univ.filter fun y => G.Adj x y).card % 2 = 1).card := by
    unfold Gallai.OddVertexCount Gallai.nbr
    congr 1
  have hact : Gallai.NonIsolatedCount G =
      (Finset.univ.filter fun x : V => 0 < (Finset.univ.filter fun y => G.Adj x y).card).card := by
    unfold Gallai.NonIsolatedCount Gallai.active Gallai.nbr
    congr 1
  have ht3 : Gallai.K3ComponentCount G =
      ((Finset.univ : Finset V).powerset.filter fun S =>
        S.card = 3 ∧ ∀ x ∈ S, ∀ y, G.Adj x y ↔ y ∈ S ∧ y ≠ x).card := by
    unfold Gallai.K3ComponentCount
    congr 1; ext S; simp only [Finset.mem_filter, Gallai.TriangleComponent]
  refine ⟨D, hpaths, hdecomp, hnonemp, ?_⟩
  rw [← hodd, ← hact, ← ht3]
  exact hbound

/-- Theorem 2 (Canonical Connected `n >= 4` Floor Bound, Zero `Gallai.*` Symbols):
    Every connected finite simple graph `G` on `n >= 4` vertices decomposes into at most
    `5 * Fintype.card V / 8` edge-disjoint positive-length simple paths. -/
theorem referee_canonical_connected_n_ge_4_5_8 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hn : 4 ≤ Fintype.card V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ H = w.toSubgraph) ∧
      SimpleGraph.IsDecomposition G D ∧
      (∀ H ∈ D, H.edgeSet.Nonempty) ∧
      D.card ≤ 5 * Fintype.card V / 8 := by
  exact Gallai.connected_n_ge_4_5_8_bound G hG hn

private lemma walk_mem_closed {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S)
    {u v : V} (w : G.Walk u v) (hu : u ∈ S) : v ∈ S := by
  induction w with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)

/-- Theorem 3 (Canonical All-Order Connected `G ≠ K_3` Corollary, Zero `Gallai.*` Symbols):
    Every connected finite simple graph `G` that is not a complete graph on 3 vertices satisfies
    `D.card <= 5 * Fintype.card V / 8` (covering `K_1`, `K_2`, `P_3`, and all connected `n >= 4`). -/
theorem referee_canonical_connected_not_K3_5_8 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hnotK3 : ¬ (Fintype.card V = 3 ∧ ∀ u v : V, u ≠ v → G.Adj u v)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ H = w.toSubgraph) ∧
      SimpleGraph.IsDecomposition G D ∧
      (∀ H ∈ D, H.edgeSet.Nonempty) ∧
      D.card ≤ 5 * Fintype.card V / 8 := by
  obtain ⟨D, hpaths, hdecomp, hnonemp, hbound⟩ := referee_canonical_main_5_8_bound G
  have ht0 :
      ((Finset.univ : Finset V).powerset.filter fun S =>
        S.card = 3 ∧ ∀ x ∈ S, ∀ y, G.Adj x y ↔ y ∈ S ∧ y ≠ x).card = 0 := by
    by_contra hne
    obtain ⟨S, hSmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨hS3, hSadj⟩ := (Finset.mem_filter.mp hSmem).2
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hSuniv : S = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨w⟩ := hG x0 v
      exact walk_mem_closed (fun u hu z hadj => ((hSadj u hu z).mp hadj).1) w hx0
    apply hnotK3
    refine ⟨by rw [← Finset.card_univ, ← hSuniv, hS3], fun u v huv => ?_⟩
    have hu : u ∈ S := by rw [hSuniv]; exact Finset.mem_univ u
    have hv : v ∈ S := by rw [hSuniv]; exact Finset.mem_univ v
    exact (hSadj u hu v).mpr ⟨hv, huv.symm⟩
  have hact_le :
      (Finset.univ.filter fun x : V => 0 < (Finset.univ.filter fun y => G.Adj x y).card).card ≤
        Fintype.card V := Finset.card_le_univ _
  rw [ht0] at hbound
  exact ⟨D, hpaths, hdecomp, hnonemp, by omega⟩

/-- Theorem 4 (Completely Definition-Free Raw `Fin n` Bound, Zero `Gallai.*` & Zero
    `FormalConjecturesForMathlib.*` Symbols):
    Every connected finite simple graph on `Fin n` with `n >= 4` decomposes into at most
    `5 * n / 8` pairwise edge-disjoint nonempty simple path subgraphs. -/
theorem referee_strict_raw_fin_connected_n_ge_4_5_8 {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hn : 4 ≤ n) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ (u v : Fin n) (w : G.Walk u v), w.IsPath ∧ H = w.toSubgraph) ∧
      (D : Set G.Subgraph).PairwiseDisjoint (fun H => H.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = G.edgeSet ∧
      (∀ H ∈ D, H.edgeSet.Nonempty) ∧
      D.card ≤ 5 * n / 8 := by
  exact Gallai.raw_connected_n_ge_4_5_8_bound G hG hn

end

#print SimpleGraph.IsDecomposition

#print axioms referee_canonical_main_5_8_bound
#print axioms referee_canonical_connected_n_ge_4_5_8
#print axioms referee_canonical_connected_not_K3_5_8
#print axioms referee_strict_raw_fin_connected_n_ge_4_5_8

set_option pp.all true in
#check @referee_canonical_main_5_8_bound

set_option pp.all true in
#check @referee_canonical_connected_n_ge_4_5_8

set_option pp.all true in
#check @referee_canonical_connected_not_K3_5_8

set_option pp.all true in
#check @referee_strict_raw_fin_connected_n_ge_4_5_8

end RefereeL5
