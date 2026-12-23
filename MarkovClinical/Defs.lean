/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin

/-!
# MarkovClinical.Defs

Canonical definitions for Track DK10:
Certified degree-optimal Markov bases, exact Markov degrees, naive-swap fiber-disconnection
witnesses, and sharp positive-margin fiber-connectivity thresholds across four
clinical-trial and diploid genetic epistasis contingency-table models:

1. Stratified `2 × 3 × K` clinical trials (`∀ K : ℕ`) and `q = 3` diploid SNP epistasis (`3 × 3 × 2`).
2. `3 × 3 × 3` no-three-way interaction (`D₃(3) = 6`, closing the upper bound of `aiXiv:2612.07830`).
3. `n × n` structural-zero quasi-independence (`u (i, i) = 0`, `∀ n : ℕ`, sharp threshold at `n = 4`).
4. `3 × 3` clinical concordance / diagonal subtable-sum model (exact Markov degree `4`).
-/

@[expose] public section

namespace MarkovClinical

open scoped BigOperators

/-! ### Generic Fiber & Markov-Basis Core -/

/-- Positive-mass degree of an integer table move `z : α → ℤ`. -/
def moveDeg {α : Type*} [Fintype α] (z : α → ℤ) : ℕ :=
  ∑ e : α, (z e).toNat

/-- Single nonnegative move application `v = u + z` (automatically enforcing `v e ≥ 0`). -/
def applyMove {α : Type*} (u : α → ℕ) (z : α → ℤ) (v : α → ℕ) : Prop :=
  ∀ e : α, (v e : ℤ) = (u e : ℤ) + z e

/-- Reachability in the nonnegative fiber via signed moves `±z` (`z ∈ M`). -/
inductive Reachable {α : Type*} (M : Set (α → ℤ)) : (α → ℕ) → (α → ℕ) → Prop
  | refl (u : α → ℕ) : Reachable M u u
  | step {u w v : α → ℕ} {z : α → ℤ} (hz : z ∈ M)
      (hstep : applyMove u z w ∨ applyMove u (fun e => -z e) w)
      (hrest : Reachable M w v) : Reachable M u v

/-! ### Model 1: Stratified `2 × 3 × K` Clinical Trials & `3 × 3 × 2` Diploid SNP Epistasis -/

/-- Cell index for a `2 × 3 × K` contingency table (treatment × ordinal outcome × stratum). -/
abbrev Idx23K (K : ℕ) := Fin 2 × Fin 3 × Fin K

/-- Two `2 × 3 × K` tables lie in the same no-three-way interaction fiber. -/
def SameFiber23K {K : ℕ} (u v : Idx23K K → ℕ) : Prop :=
  (∀ (j : Fin 3) (k : Fin K), u (0, j, k) + u (1, j, k) = v (0, j, k) + v (1, j, k)) ∧
  (∀ (t : Fin 2) (j : Fin 3), ∑ k : Fin K, u (t, j, k) = ∑ k : Fin K, v (t, j, k)) ∧
  (∀ (t : Fin 2) (k : Fin K), ∑ j : Fin 3, u (t, j, k) = ∑ j : Fin 3, v (t, j, k))

/-- Integer kernel move preserving all three two-way marginals of a `2 × 3 × K` table. -/
def IsKernelMove23K {K : ℕ} (z : Idx23K K → ℤ) : Prop :=
  (∀ (j : Fin 3) (k : Fin K), z (0, j, k) + z (1, j, k) = 0) ∧
  (∀ (t : Fin 2) (j : Fin 3), ∑ k : Fin K, z (t, j, k) = 0) ∧
  (∀ (t : Fin 2) (k : Fin K), ∑ j : Fin 3, z (t, j, k) = 0)

/-- Markov basis for the `2 × 3 × K` no-three-way interaction model. -/
def IsMarkovBasis23K (K : ℕ) (M : Set (Idx23K K → ℤ)) : Prop :=
  (∀ z ∈ M, IsKernelMove23K z) ∧
  (∀ u v : Idx23K K → ℕ, SameFiber23K u v → Reachable M u v)

/-- Basic degree-4 (`2 × 2 × 2`) swap move on `2 × 3 × K`. -/
def basicMove23K {K : ℕ} (j₁ j₂ : Fin 3) (k₁ k₂ : Fin K) : Idx23K K → ℤ :=
  fun ⟨t, j, k⟩ =>
    let s : ℤ :=
      if j = j₁ ∧ k = k₁ then 1
      else if j = j₁ ∧ k = k₂ then -1
      else if j = j₂ ∧ k = k₁ then -1
      else if j = j₂ ∧ k = k₂ then 1
      else 0
    if t = 0 then s else -s

/-- Degree-6 (`2 × 3 × 3`) cycle move on `2 × 3 × K`. -/
def cycleMove23K {K : ℕ} (r₀ r₁ r₂ : Fin 3) (k₀ k₁ k₂ : Fin K) : Idx23K K → ℤ :=
  fun ⟨t, j, k⟩ =>
    let s : ℤ :=
      if j = r₀ ∧ k = k₀ then 1
      else if j = r₀ ∧ k = k₁ then -1
      else if j = r₁ ∧ k = k₁ then 1
      else if j = r₁ ∧ k = k₂ then -1
      else if j = r₂ ∧ k = k₂ then 1
      else if j = r₂ ∧ k = k₀ then -1
      else 0
    if t = 0 then s else -s

/-- Set of basic degree-4 moves on `2 × 3 × K`. -/
def Deg4Moves23K (K : ℕ) : Set (Idx23K K → ℤ) :=
  {z | ∃ j₁ j₂ k₁ k₂, j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ z = basicMove23K j₁ j₂ k₁ k₂}

/-- Set of degree-6 cycle moves on `2 × 3 × K`. -/
def Deg6Moves23K (K : ℕ) : Set (Idx23K K → ℤ) :=
  {z | ∃ r₀ r₁ r₂ k₀ k₁ k₂,
      r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧
      k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ ∧
      z = cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂}

/-- Degree-optimal Markov basis (degree ≤ 6) for `2 × 3 × K` no-three-way interaction. -/
def MinBasis23K (K : ℕ) : Set (Idx23K K → ℤ) :=
  Deg4Moves23K K ∪ Deg6Moves23K K

/-- Sufficient no-zero-transversal condition on the `(j, k)` two-way marginal of `2 × 3 × K` (strictly weaker than `PositiveJKMargin23K` for `K ≥ 1`). -/
def NoZeroTransversal23K {K : ℕ} (u : Idx23K K → ℕ) : Prop :=
  ∀ (r₀ r₁ r₂ : Fin 3) (k₀ k₁ k₂ : Fin K),
    r₀ ≠ r₁ → r₀ ≠ r₂ → r₁ ≠ r₂ →
    k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ →
    1 ≤ u (0, r₀, k₀) + u (1, r₀, k₀) ∨
    1 ≤ u (0, r₁, k₁) + u (1, r₁, k₁) ∨
    1 ≤ u (0, r₂, k₂) + u (1, r₂, k₂)

/-- Strictly positive `(j, k)` two-way marginals (`N₀ = 1`) for `2 × 3 × K`. -/
def PositiveJKMargin23K {K : ℕ} (u : Idx23K K → ℕ) : Prop :=
  ∀ (j : Fin 3) (k : Fin K), 1 ≤ u (0, j, k) + u (1, j, k)

/-! ### Model 2: `3 × 3 × 3` No-Three-Way Interaction (`D₃(3) = 6`) -/

/-- Cell index for a `3 × 3 × 3` three-way contingency table. -/
abbrev Idx333 := Fin 3 × Fin 3 × Fin 3

/-- Two `3 × 3 × 3` tables lie in the same no-three-way interaction fiber (all 27 line sums). -/
def SameFiber333 (u v : Idx333 → ℕ) : Prop :=
  (∀ i j : Fin 3, ∑ k : Fin 3, u (i, j, k) = ∑ k : Fin 3, v (i, j, k)) ∧
  (∀ i k : Fin 3, ∑ j : Fin 3, u (i, j, k) = ∑ j : Fin 3, v (i, j, k)) ∧
  (∀ j k : Fin 3, ∑ i : Fin 3, u (i, j, k) = ∑ i : Fin 3, v (i, j, k))

/-- Integer kernel move preserving all 27 two-way line sums of a `3 × 3 × 3` table. -/
def IsKernelMove333 (z : Idx333 → ℤ) : Prop :=
  (∀ i j : Fin 3, ∑ k : Fin 3, z (i, j, k) = 0) ∧
  (∀ i k : Fin 3, ∑ j : Fin 3, z (i, j, k) = 0) ∧
  (∀ j k : Fin 3, ∑ i : Fin 3, z (i, j, k) = 0)

/-- Markov basis for the `3 × 3 × 3` no-three-way interaction model. -/
def IsMarkovBasis333 (M : Set (Idx333 → ℤ)) : Prop :=
  (∀ z ∈ M, IsKernelMove333 z) ∧
  (∀ u v : Idx333 → ℕ, SameFiber333 u v → Reachable M u v)

/-- Basic degree-4 (`2 × 2 × 2`) swap move on `3 × 3 × 3`. -/
def basicMove333 (i₁ i₂ j₁ j₂ k₁ k₂ : Fin 3) : Idx333 → ℤ :=
  fun ⟨i, j, k⟩ =>
    let si : ℤ := if i = i₁ then 1 else if i = i₂ then -1 else 0
    let sj : ℤ := if j = j₁ then 1 else if j = j₂ then -1 else 0
    let sk : ℤ := if k = k₁ then 1 else if k = k₂ then -1 else 0
    si * sj * sk

/-- Degree-6 (`3 × 3 × 2`) cycle move embedded along axis 2 (slices `k₁, k₂`). -/
def cycleMove333Axis2 (r₀ r₁ r₂ c₀ c₁ c₂ k₁ k₂ : Fin 3) : Idx333 → ℤ :=
  fun ⟨i, j, k⟩ =>
    let s : ℤ :=
      if i = r₀ ∧ j = c₀ then 1
      else if i = r₀ ∧ j = c₁ then -1
      else if i = r₁ ∧ j = c₁ then 1
      else if i = r₁ ∧ j = c₂ then -1
      else if i = r₂ ∧ j = c₂ then 1
      else if i = r₂ ∧ j = c₀ then -1
      else 0
    if k = k₁ then s else if k = k₂ then -s else 0

/-- Degree-6 (`3 × 2 × 3`) cycle move embedded along axis 1 (slices `j₁, j₂`). -/
def cycleMove333Axis1 (r₀ r₁ r₂ c₀ c₁ c₂ j₁ j₂ : Fin 3) : Idx333 → ℤ :=
  fun ⟨i, j, k⟩ => cycleMove333Axis2 r₀ r₁ r₂ c₀ c₁ c₂ j₁ j₂ (i, k, j)

/-- Degree-6 (`2 × 3 × 3`) cycle move embedded along axis 0 (slices `i₁, i₂`). -/
def cycleMove333Axis0 (r₀ r₁ r₂ c₀ c₁ c₂ i₁ i₂ : Fin 3) : Idx333 → ℤ :=
  fun ⟨i, j, k⟩ => cycleMove333Axis2 r₀ r₁ r₂ c₀ c₁ c₂ i₁ i₂ (j, k, i)

/-- Set of basic degree-4 moves on `3 × 3 × 3`. -/
def Deg4Moves333 : Set (Idx333 → ℤ) :=
  {z | ∃ i₁ i₂ j₁ j₂ k₁ k₂,
      i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ k₁ ≠ k₂ ∧ z = basicMove333 i₁ i₂ j₁ j₂ k₁ k₂}

/-- Set of degree-6 cycle moves on `3 × 3 × 3`. -/
def Deg6Moves333 : Set (Idx333 → ℤ) :=
  {z | ∃ r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂,
      r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧
      c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧
      s₁ ≠ s₂ ∧
      (z = cycleMove333Axis2 r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂ ∨
       z = cycleMove333Axis1 r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂ ∨
       z = cycleMove333Axis0 r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂)}

/-- Degree-optimal Markov basis (degree ≤ 6) for `3 × 3 × 3` no-three-way interaction. -/
def MinBasis333 : Set (Idx333 → ℤ) :=
  Deg4Moves333 ∪ Deg6Moves333

/-- All 27 two-way line sums of `u : Idx333 → ℕ` are at least `M₀`. -/
def AllMarginsAtLeast333 (u : Idx333 → ℕ) (M₀ : ℕ) : Prop :=
  (∀ i j : Fin 3, M₀ ≤ ∑ k : Fin 3, u (i, j, k)) ∧
  (∀ i k : Fin 3, M₀ ≤ ∑ j : Fin 3, u (i, j, k)) ∧
  (∀ j k : Fin 3, M₀ ≤ ∑ i : Fin 3, u (i, j, k))

/-! ### Model 3: `n × n` Clinical Quasi-Independence (Diagonal Structural Zeros) -/

/-- Cell index for an `n × n` square contingency table. -/
abbrev IdxNN (n : ℕ) := Fin n × Fin n

/-- Structural diagonal-zero admissibility `u (i, i) = 0`. -/
def ValidQuasi {n : ℕ} (u : IdxNN n → ℕ) : Prop :=
  ∀ i : Fin n, u (i, i) = 0

/-- Same row-sum and column-sum fiber for `n × n` tables. -/
def SameFiberQuasi {n : ℕ} (u v : IdxNN n → ℕ) : Prop :=
  (∀ i : Fin n, ∑ j : Fin n, u (i, j) = ∑ j : Fin n, v (i, j)) ∧
  (∀ j : Fin n, ∑ i : Fin n, u (i, j) = ∑ i : Fin n, v (i, j))

/-- Kernel move preserving structural diagonal zeros, row sums, and column sums. -/
def IsKernelMoveQuasi {n : ℕ} (z : IdxNN n → ℤ) : Prop :=
  (∀ i : Fin n, z (i, i) = 0) ∧
  (∀ i : Fin n, ∑ j : Fin n, z (i, j) = 0) ∧
  (∀ j : Fin n, ∑ i : Fin n, z (i, j) = 0)

/-- Markov basis for `n × n` quasi-independence with diagonal structural zeros. -/
def IsMarkovBasisQuasi (n : ℕ) (M : Set (IdxNN n → ℤ)) : Prop :=
  (∀ z ∈ M, IsKernelMoveQuasi z) ∧
  (∀ u v : IdxNN n → ℕ, ValidQuasi u → ValidQuasi v → SameFiberQuasi u v → Reachable M u v)

/-- Off-diagonal degree-2 (`2 × 2`) swap move on `n × n`. -/
def basicMoveQuasi {n : ℕ} (i₁ i₂ j₁ j₂ : Fin n) : IdxNN n → ℤ :=
  fun ⟨i, j⟩ =>
    if i = i₁ ∧ j = j₁ then 1
    else if i = i₁ ∧ j = j₂ then -1
    else if i = i₂ ∧ j = j₁ then -1
    else if i = i₂ ∧ j = j₂ then 1
    else 0

/-- Off-diagonal degree-3 (`3 × 3`) cycle move on `n × n`. -/
def cycleMoveQuasi {n : ℕ} (r₀ r₁ r₂ c₀ c₁ c₂ : Fin n) : IdxNN n → ℤ :=
  fun ⟨i, j⟩ =>
    if i = r₀ ∧ j = c₀ then 1
    else if i = r₀ ∧ j = c₁ then -1
    else if i = r₁ ∧ j = c₁ then 1
    else if i = r₁ ∧ j = c₂ then -1
    else if i = r₂ ∧ j = c₂ then 1
    else if i = r₂ ∧ j = c₀ then -1
    else 0

/-- Set of valid off-diagonal degree-2 swaps on `n × n`. -/
def Deg2MovesQuasi (n : ℕ) : Set (IdxNN n → ℤ) :=
  {z | ∃ i₁ i₂ j₁ j₂,
      i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      i₁ ≠ j₁ ∧ i₁ ≠ j₂ ∧ i₂ ≠ j₁ ∧ i₂ ≠ j₂ ∧
      z = basicMoveQuasi i₁ i₂ j₁ j₂}

/-- Set of valid off-diagonal degree-3 cycles on `n × n`. -/
def Deg3MovesQuasi (n : ℕ) : Set (IdxNN n → ℤ) :=
  {z | ∃ r₀ r₁ r₂ c₀ c₁ c₂,
      r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧
      c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧
      r₀ ≠ c₀ ∧ r₀ ≠ c₁ ∧ r₁ ≠ c₁ ∧ r₁ ≠ c₂ ∧ r₂ ≠ c₂ ∧ r₂ ≠ c₀ ∧
      z = cycleMoveQuasi r₀ r₁ r₂ c₀ c₁ c₂}

/-- Degree-optimal Markov basis (degree ≤ 3) for `n × n` quasi-independence (for `n ≥ 4`, different-3-set degree-3 cycles factor into two swaps). -/
def MinBasisQuasi (n : ℕ) : Set (IdxNN n → ℤ) :=
  Deg2MovesQuasi n ∪ Deg3MovesQuasi n

/-! ### Model 4: `3 × 3` Clinical Concordance / Diagonal Subtable-Sum Model -/

/-- Cell index for a `3 × 3` ordinal agreement contingency table. -/
abbrev Idx33 := Fin 3 × Fin 3

/-- Same row-sum, column-sum, and diagonal concordance subtable-sum fiber. -/
def SameFiberDiag33 (u v : Idx33 → ℕ) : Prop :=
  (∀ i : Fin 3, ∑ j : Fin 3, u (i, j) = ∑ j : Fin 3, v (i, j)) ∧
  (∀ j : Fin 3, ∑ i : Fin 3, u (i, j) = ∑ i : Fin 3, v (i, j)) ∧
  (∑ i : Fin 3, u (i, i) = ∑ i : Fin 3, v (i, i))

/-- Kernel move preserving row sums, column sums, and diagonal subtable sum on `3 × 3`. -/
def IsKernelMoveDiag33 (z : Idx33 → ℤ) : Prop :=
  (∀ i : Fin 3, ∑ j : Fin 3, z (i, j) = 0) ∧
  (∀ j : Fin 3, ∑ i : Fin 3, z (i, j) = 0) ∧
  (∑ i : Fin 3, z (i, i) = 0)

/-- Markov basis for the `3 × 3` diagonal subtable-sum concordance model. -/
def IsMarkovBasisDiag33 (M : Set (Idx33 → ℤ)) : Prop :=
  (∀ z ∈ M, IsKernelMoveDiag33 z) ∧
  (∀ u v : Idx33 → ℕ, SameFiberDiag33 u v → Reachable M u v)

/-- Degree-3 kernel moves for `3 × 3` diagonal concordance. -/
def Deg3MovesDiag33 : Set (Idx33 → ℤ) :=
  {z | IsKernelMoveDiag33 z ∧ moveDeg z = 3}

/-- Degree-optimal Markov basis (degree ≤ 4 kernel ball, including zero) for `3 × 3` diagonal concordance. -/
def MinBasisDiag33 : Set (Idx33 → ℤ) :=
  {z | IsKernelMoveDiag33 z ∧ moveDeg z ≤ 4}

end MarkovClinical
