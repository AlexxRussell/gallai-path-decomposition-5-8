import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition
import GallaiBound5_8

/-!
# AuditBound5_8: Zero-Shadowing Official Audit of the Unconditional `5n/8` Gallai Bound

Exports and audits:
1. `Gallai.bound_5_8_internal`: internal potential theorem
   `16 * P.length + OddVertexCount G ≤ 10 * NonIsolatedCount G + 2 * K3ComponentCount G`.
2. `Gallai.main_5_8_bound`: official `SimpleGraph.IsDecomposition` additive bound with
   positive-length simple paths (`H.edgeSet.Nonempty`).
3. `Gallai.main_5_8_floor`: floor form
   `D.card ≤ (10 * NonIsolatedCount G + 2 * K3ComponentCount G - OddVertexCount G) / 16`.
4. `Gallai.no_k3_5_8_bound`: `K3ComponentCount G = 0 → D.card ≤ 5 * NonIsolatedCount G / 8`.
5. `Gallai.connected_n_ge_4_5_8_bound`: connected graphs on `n ≥ 4` vertices decompose into
   at most `⌊5 * n / 8⌋` (`0.625000n`) edge-disjoint positive-length simple paths.
6. `Gallai.Labelled.main_5_8_bound` and `Gallai.Labelled.connected_n_ge_4_5_8_bound` on `Fin n`.
7. `Gallai.raw_connected_n_ge_4_5_8_bound`: completely definition-free statement on `Fin n`
   using exclusively stock Mathlib `SimpleGraph`, `Subgraph`, `Walk.IsPath`, `Walk.toSubgraph`,
   `Set.PairwiseDisjoint`, `Set.iUnion`, and `Set.Nonempty` (zero custom definitions in the type).
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-- Positive official path decomposition predicate: every subgraph is a path subgraph
    (definitionally equal to `Erdos583.IsPathSubgraph H`), forms a `SimpleGraph.IsDecomposition`,
    and has at least one edge. -/
def PositivePartition5_8 {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  (∀ H ∈ D, ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ H = w.toSubgraph) ∧
    SimpleGraph.IsDecomposition G D ∧
    (∀ H ∈ D, H.edgeSet.Nonempty)

/-- **Theorem 1 (Floor Form):**
    Every finite simple graph `G` admits a positive path decomposition `D` with
    `D.card ≤ (10 * NonIsolatedCount G + 2 * K3ComponentCount G - OddVertexCount G) / 16`. -/
theorem main_5_8_floor {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, PositivePartition5_8 G D ∧
      D.card ≤
        (10 * NonIsolatedCount G + 2 * K3ComponentCount G - OddVertexCount G) / 16 := by
  obtain ⟨D, hpaths, hdecomp, hnonemp, hbound⟩ := main_5_8_bound G
  exact ⟨D, ⟨hpaths, hdecomp, hnonemp⟩, by omega⟩

/-- **Corollary (K3-Component-Free Graphs):**
    Every finite simple graph `G` without triangle components admits a positive path decomposition
    of size at most `5 * NonIsolatedCount G / 8`. -/
theorem no_k3_5_8_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht0 : K3ComponentCount G = 0) :
    ∃ D : Finset G.Subgraph, PositivePartition5_8 G D ∧
      D.card ≤ 5 * NonIsolatedCount G / 8 := by
  obtain ⟨D, hpaths, hdecomp, hnonemp, hbound⟩ := main_5_8_bound G
  rw [ht0] at hbound
  exact ⟨D, ⟨hpaths, hdecomp, hnonemp⟩, by omega⟩

namespace Labelled

theorem main_5_8_bound {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ D : Finset G.Subgraph, PositivePartition5_8 G D ∧
      16 * D.card + OddVertexCount G ≤
        10 * NonIsolatedCount G + 2 * K3ComponentCount G := by
  obtain ⟨D, hpaths, hdecomp, hnonemp, hbound⟩ := Gallai.main_5_8_bound G
  exact ⟨D, ⟨hpaths, hdecomp, hnonemp⟩, hbound⟩

theorem connected_n_ge_4_5_8_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hn : 4 ≤ n) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ (u v : Fin n) (w : G.Walk u v), w.IsPath ∧ H = w.toSubgraph) ∧
      SimpleGraph.IsDecomposition G D ∧
      (∀ H ∈ D, H.edgeSet.Nonempty) ∧
      D.card ≤ 5 * n / 8 := by
  simpa [Fintype.card_fin] using
    Gallai.connected_n_ge_4_5_8_bound G hG (by simpa [Fintype.card_fin] using hn)

end Labelled

/-- **Zero-Custom-Definition Raw Theorem on `Fin n`:**
    Uses exclusively stock Mathlib `SimpleGraph`, `Subgraph`, `Walk.IsPath`, `Walk.toSubgraph`,
    `Set.PairwiseDisjoint`, `Set.iUnion`, and `Set.Nonempty` (zero `Gallai.*` or
    `FormalConjecturesForMathlib.*` symbols in the statement). -/
theorem raw_connected_n_ge_4_5_8_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hn : 4 ≤ n) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ (u v : Fin n) (w : G.Walk u v), w.IsPath ∧ H = w.toSubgraph) ∧
      (D : Set G.Subgraph).PairwiseDisjoint (fun H => H.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = G.edgeSet ∧
      (∀ H ∈ D, H.edgeSet.Nonempty) ∧
      D.card ≤ 5 * n / 8 := by
  obtain ⟨D, hpaths, ⟨hdisj, hunion⟩, hnonemp, hcard⟩ :=
    Labelled.connected_n_ge_4_5_8_bound G hG hn
  exact ⟨D, hpaths, hdisj, hunion, hnonemp, hcard⟩

end

#print SimpleGraph.IsDecomposition

#print axioms bound_5_8_internal
#print axioms main_5_8_bound
#print axioms main_5_8_floor
#print axioms no_k3_5_8_bound
#print axioms connected_n_ge_4_5_8_bound
#print axioms Labelled.main_5_8_bound
#print axioms Labelled.connected_n_ge_4_5_8_bound
#print axioms raw_connected_n_ge_4_5_8_bound

end Gallai
