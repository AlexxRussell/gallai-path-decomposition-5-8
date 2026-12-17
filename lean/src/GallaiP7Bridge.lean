import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition
import GallaiBridge
import GallaiRotations
import Mathlib.Data.Rat.Floor

/-!
# GallaiP7Bridge: Phase 7 Erdos #583 Bridge, Pool Rotation & Capped Decomposition Predicates

Exports:
1. `ceilHalf`, `floorHalf`, `nat_ceil_div_two`, `PositivePartition`, and `toErdos583`:
   lossless bridge from internal `PathDecomposition G P` to the verbatim
   `FormalConjectures/ErdosProblems/583.lean` signature (`IsPathSubgraph`, `IsDecomposition`,
   `D.card <= ceil(card V / 2)`), plus positive-length enforcement (`H.edgeSet.Nonempty`).
2. `pool_one` and `prefix_failure_le_miss`: direct corollaries of `GallaiRotations.one` and
   `GallaiRotations.traced_simultaneous_rotate` matching `C5_1AB` §B1/§B2 and `DELTA6`
   endpoint restoration.
3. Clean capped-decomposition and structural predicates: `Capped`, `CappedDecomp`,
   `cappedDecomp_iff`, `CappedOff`, `ValidRoot`, `HonorsRoot`, `TwoConnected`, `IsEulerian`,
   `C5_1a`, `C5_1b`.
-/

open SimpleGraph Finset

namespace Gallai

noncomputable section
open scoped Classical

/-! ## Section 1: Ceiling/Floor Arithmetic & Verbatim Erdos #583 Bridge -/

/-- Integer ceiling of `n / 2`. -/
def ceilHalf (n : ℕ) : ℕ := (n + 1) / 2

/-- Integer floor of `n / 2`. -/
def floorHalf (n : ℕ) : ℕ := n / 2

/-- Exact identity bridging `Nat.ceil ((n : ℚ) / 2)` in `Erdos583.erdos_583` to `ceilHalf n`. -/
lemma nat_ceil_div_two (n : ℕ) : ⌈(n : ℚ) / 2⌉₊ = ceilHalf n := by
  have h2 : (0 : ℚ) < 2 := zero_lt_two
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ h2]
    have hnat : n ≤ ceilHalf n * 2 := by unfold ceilHalf; omega
    have hq : (n : ℚ) ≤ ((ceilHalf n * 2 : ℕ) : ℚ) := Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hq
  · have hle : (n : ℚ) / 2 ≤ (⌈(n : ℚ) / 2⌉₊ : ℚ) := Nat.le_ceil _
    rw [div_le_iff₀ h2] at hle
    have hq : (n : ℚ) ≤ ((⌈(n : ℚ) / 2⌉₊ * 2 : ℕ) : ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hle
    have hnat : n ≤ ⌈(n : ℚ) / 2⌉₊ * 2 := Nat.cast_le.mp hq
    unfold ceilHalf
    omega

/-- Positive official path decomposition predicate (definitionally equal to
    `Erdos583.IsPathSubgraph` + `SimpleGraph.IsDecomposition`, plus `H.edgeSet.Nonempty`). -/
def PositivePartition {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  (∀ H ∈ D, ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ H = w.toSubgraph) ∧
    SimpleGraph.IsDecomposition G D ∧
    (∀ H ∈ D, H.edgeSet.Nonempty)

/-- Lossless bridge from an internal `PathDecomposition G P` of length `≤ ceilHalf (card V)`
    to the verbatim `Erdos583.erdos_583` target with positive-length simple paths. -/
theorem toErdos583 {V : Type*} [Fintype V] {G : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition G P) (hlen : P.length ≤ ceilHalf (Fintype.card V)) :
    ∃ D : Finset G.Subgraph,
      PositivePartition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨D, hpaths, hdecomp, hnonemp, hcard⟩ := toOfficial hP
  refine ⟨D, ⟨hpaths, hdecomp, hnonemp⟩, ?_⟩
  rw [hcard, nat_ceil_div_two]
  exact hlen

/-! ## Section 2: Pool Endpoint Rotation (`pool_one`) & Prefix Blocker Bound -/

section PoolRotation

variable {V : Type*} [Fintype V]

/-- **Pool Rotation Corollary (`C5_1AB` §B1 / `DELTA6` Endpoint Restoration):**
    Given a vertex pool `X` of non-neighbours of `a` (`a ∉ X`) with
    `(Miss F P a).card < ∑ x ∈ X, ends P x`, some edge `s(a, x)` (`x ∈ X`) can be added
    at zero path cost with exact endpoint transfer `TransferEnd P R x a`. -/
theorem pool_one {F : SimpleGraph V} {P : List (List V)} (hP : PathDecomposition F P)
    {a : V} {X : Finset V} (haX : a ∉ X) (hnadj : ∀ x ∈ X, ¬ F.Adj a x)
    (hsum : (Miss F P a).card < ∑ x ∈ X, ends P x) :
    ∃ x ∈ X, ∃ R : List (List V),
      PathDecomposition (addEdges F {s(a, x)}) R ∧
      R.length = P.length ∧
      TransferEnd P R x a := by
  have hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hP.1 p hp).1
  let L : Finset (EndOcc P) := Finset.univ.filter fun o => occVertex hP2 o ∈ X
  have hL_eq : L = X.biUnion fun x => Finset.univ.filter fun o : EndOcc P => occVertex hP2 o = x := by
    ext o
    simp [L]
  have hdisj : Set.PairwiseDisjoint (X : Set V)
      (fun x => Finset.univ.filter fun o : EndOcc P => occVertex hP2 o = x) := by
    intro x1 _ x2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro o ho1 ho2
    exact hne ((mem_filter.mp ho1).2.symm.trans (mem_filter.mp ho2).2)
  have hL_card : L.card = ∑ x ∈ X, ends P x := by
    rw [hL_eq, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun x _ => (ends_eq_card_occ hP2 x).symm
  have hL_valid : ∀ s ∈ L, occVertex hP2 s ≠ a ∧ ¬ F.Adj a (occVertex hP2 s) := by
    intro s hs
    have hxX : occVertex hP2 s ∈ X := (mem_filter.mp hs).2
    exact ⟨fun h => haX (h ▸ hxX), hnadj _ hxX⟩
  obtain ⟨s, hs, R, hR, hRlen, htr⟩ := one hP L hL_valid (hL_card ▸ hsum)
  exact ⟨occVertex hP2 s, (mem_filter.mp hs).2, R, hR, hRlen, htr⟩

/-- **Prefix Failure Bound (`C5_1AB` §B2):**
    For any `S : Finset (EndOcc P)` at non-neighbours `≠ a`, the set of start occurrences in `S`
    whose traced rotation route terminates blocked has cardinality at most `(Miss F P a).card`. -/
theorem prefix_failure_le_miss {F : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition F P) {a : V} (S : Finset (EndOcc P))
    (hS : ∀ s ∈ S, occVertex (fun p hp => (hP.1 p hp).1) s ≠ a ∧
      ¬ F.Adj a (occVertex (fun p hp => (hP.1 p hp).1) s)) :
    let hP2 : ∀ p ∈ P, 2 ≤ p.length := fun p hp => (hP.1 p hp).1
    let stepOcc : EndOcc P → Option (EndOcc P) := fun o =>
      match predBefore a (orient P o) with
      | none => none
      | some y => if h : 0 < ends P y then some (canonOcc hP2 y h) else none
    let lastOf : EndOcc P → EndOcc P := fun s =>
      (traceAux stepOcc (Fintype.card (EndOcc P)) s).getLast
        (traceAux_ne_nil stepOcc (Fintype.card (EndOcc P)) s)
    (S.filter fun s => (predBefore a (orient P (lastOf s))).isSome).card ≤ (Miss F P a).card := by
  intro hP2 stepOcc lastOf
  obtain ⟨hblk_miss, hblk_inj, _⟩ := traced_simultaneous_rotate hP a S hS
  let blocked : Finset (EndOcc P) := S.filter fun s => (predBefore a (orient P (lastOf s))).isSome
  let blk : EndOcc P → V := fun s =>
    match predBefore a (orient P (lastOf s)) with
    | some y => y
    | none => a
  refine Finset.card_le_card_of_injOn blk ?_ ?_
  · intro s hs
    obtain ⟨hsS, hsome⟩ := mem_filter.mp hs
    cases hp : predBefore a (orient P (lastOf s)) with
    | none => simp [hp] at hsome
    | some y =>
      simp only [blk, hp]
      exact hblk_miss s hsS y hp
  · intro s1 hs1 s2 hs2 hEq
    obtain ⟨hs1S, hsome1⟩ := mem_filter.mp hs1
    obtain ⟨hs2S, hsome2⟩ := mem_filter.mp hs2
    cases hp1 : predBefore a (orient P (lastOf s1)) with
    | none => simp [hp1] at hsome1
    | some y1 =>
      cases hp2 : predBefore a (orient P (lastOf s2)) with
      | none => simp [hp2] at hsome2
      | some y2 =>
        simp only [blk, hp1, hp2] at hEq
        subst hEq
        exact hblk_inj s1 hs1S s2 hs2S y1 hp1 hp2

end PoolRotation

/-! ## Section 3: Capped Decomposition & Structural Predicates (`C5_1a`, `C5_1b`) -/

section CappedPredicates

variable {V : Type*} [Fintype V]

/-- Compact endpoint-cap predicate: every vertex receives at most 2 path ends. -/
def Capped (P : List (List V)) : Prop :=
  ∀ v : V, ends P v ≤ 2

/-- Endpoint cap everywhere except at `x` (used for local triple exceptions). -/
def CappedOff (P : List (List V)) (x : V) : Prop :=
  ∀ v : V, v ≠ x → ends P v ≤ 2

/-- Explicit parity-respecting capped path decomposition: odd vertices get 1 end,
    even vertices get 0 or 2 ends (isolates automatically get 0). -/
def CappedDecomp (G : SimpleGraph V) (P : List (List V)) : Prop :=
  PathDecomposition G P ∧
    ∀ v : V,
      ((nbr G v).card % 2 = 1 → ends P v = 1) ∧
      ((nbr G v).card % 2 = 0 → ends P v = 0 ∨ ends P v = 2)

/-- Exact degree-endpoint identity for a pure `PathDecomposition G P`. -/
lemma pathDecomposition_degree_eq {G : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition G P) (v : V) :
    (nbr G v).card = ends P v + 2 * inside P v := by
  have hm := (pathDecomposition_iff_mixed_nil G P).mp hP
  simpa [visits] using mixed_degree_eq hm v

/-- Isolated vertices always have zero endpoints in any `PathDecomposition`. -/
lemma ends_eq_zero_of_deg_zero {G : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition G P) {v : V} (h0 : (nbr G v).card = 0) :
    ends P v = 0 := by
  have h := pathDecomposition_degree_eq hP v
  omega

/-- Every positive-degree vertex with zero endpoints has at least one internal path visit. -/
lemma inside_pos_of_ends_zero {G : SimpleGraph V} {P : List (List V)}
    (hP : PathDecomposition G P) {v : V} (hpos : 0 < (nbr G v).card) (h0 : ends P v = 0) :
    0 < inside P v := by
  have h := pathDecomposition_degree_eq hP v
  omega

/-- Equivalence between `CappedDecomp G P` and `PathDecomposition G P ∧ Capped P`. -/
lemma cappedDecomp_iff {G : SimpleGraph V} {P : List (List V)} :
    CappedDecomp G P ↔ PathDecomposition G P ∧ Capped P := by
  constructor
  · rintro ⟨hP, hcap⟩
    refine ⟨hP, fun v => ?_⟩
    by_cases hodd : (nbr G v).card % 2 = 1
    · have := (hcap v).1 hodd; omega
    · rcases (hcap v).2 (by omega) with h0 | h2 <;> omega
  · rintro ⟨hP, hle⟩
    refine ⟨hP, fun v => ?_⟩
    have hdeg := pathDecomposition_degree_eq hP v
    have hv := hle v
    constructor
    · intro hodd; omega
    · intro heven; omega

/-- A root prescription, if present, must have positive even degree. -/
def ValidRoot (G : SimpleGraph V) : Option V → Prop
  | none => True
  | some r => 0 < (nbr G r).card ∧ (nbr G r).card % 2 = 0

/-- A path decomposition honors an optional root by giving it 2 ends. -/
def HonorsRoot (r : Option V) (P : List (List V)) : Prop :=
  ∀ v, r = some v → ends P v = 2

/-- Standard 2-connectivity: at least 3 vertices, connected, and connected after deleting any vertex. -/
def TwoConnected (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Connected

/-- All vertices have even degree. -/
def IsEulerian (G : SimpleGraph V) : Prop :=
  ∀ v : V, (nbr G v).card % 2 = 0

/-- Every vertex of a connected graph of order at least 2 has positive degree. -/
lemma card_nbr_pos_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (v : V) : 0 < (nbr G v).card := by
  have hex : ∃ w : V, w ≠ v := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card V ≤ 1 := by
      calc Fintype.card V = (Finset.univ : Finset V).card := rfl
        _ ≤ ({v} : Finset V).card := Finset.card_le_card (fun u _ => by simp [hall u])
        _ = 1 := card_singleton v
    omega
  obtain ⟨w, hwv⟩ := hex
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact (hwv rfl).elim
  | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (mem_nbr G).mpr hadj⟩

/-- Every vertex of a connected Eulerian graph of order at least 2 has degree at least 2. -/
lemma eulerian_deg_ge_two_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (hE : IsEulerian G) (hn : 2 ≤ Fintype.card V) (v : V) : 2 ≤ (nbr G v).card := by
  have hpos := card_nbr_pos_of_connected hG hn v
  have hev := hE v
  omega

/-- Every connected Eulerian graph with at least one edge has at least 3 vertices. -/
lemma eulerian_card_ge_three_of_edge {G : SimpleGraph V} (hG : G.Connected)
    (hE : IsEulerian G) (he : 0 < edgeCount G) : 3 ≤ Fintype.card V := by
  obtain ⟨e, hemem⟩ := Finset.card_pos.mp he
  rcases sym2_exists_eq e with ⟨u, v, rfl⟩
  have huv : G.Adj u v := (mem_filter.mp hemem).2
  have hn2 : 2 ≤ Fintype.card V := by
    calc 2 = ({u, v} : Finset V).card := (card_pair huv.ne).symm
      _ ≤ Fintype.card V := card_le_univ _
  have hu2 : 2 ≤ (nbr G u).card := eulerian_deg_ge_two_of_connected hG hE hn2 u
  have hsub : insert u (nbr G u) ⊆ Finset.univ := subset_univ _
  have hu_not : u ∉ nbr G u := by simp [mem_nbr]
  calc 3 ≤ (nbr G u).card + 1 := by omega
    _ = (insert u (nbr G u)).card := (card_insert_of_notMem hu_not).symm
    _ ≤ Fintype.card V := card_le_card hsub

/-- **Invariant `C5-1a`:** capped decomposition of `G` into at most `ceilHalf (card V)` paths. -/
def C5_1a (G : SimpleGraph V) : Prop :=
  ∃ P : List (List V), CappedDecomp G P ∧ P.length ≤ ceilHalf (Fintype.card V)

/-- **Invariant `C5-1b`:** for every positive-degree vertex `r` of `G`, a capped decomposition
    into at most `ceilHalf (card V)` paths giving `r` exactly 2 ends. -/
def C5_1b (G : SimpleGraph V) : Prop :=
  ∀ r : V, 0 < (nbr G r).card →
    ∃ P : List (List V), CappedDecomp G P ∧ ends P r = 2 ∧ P.length ≤ ceilHalf (Fintype.card V)

end CappedPredicates

end
end Gallai
