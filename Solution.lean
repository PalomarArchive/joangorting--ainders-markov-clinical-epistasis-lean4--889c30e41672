/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MarkovClinical.Defs
import MarkovClinical.Main

/-!
# Solution: Track DK10 — Certified Degree-Optimal Markov Bases & Fiber-Connectivity Thresholds

Exposes the exact `Challenge.lean` definitions (via `MarkovClinical.Defs`) and proves all 10
exported theorems across four clinical-trial and diploid genetic epistasis contingency-table models.
Zero `sorry`, zero `native_decide`, zero floating-point arithmetic, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`). Does not import `Challenge.lean`.
-/

@[expose] public section

namespace MarkovClinical

open scoped BigOperators

theorem stratified_2x3xK_minimal_basis_connected (K : ℕ) :
    IsMarkovBasis23K K (MinBasis23K K) ∧
    (∀ z ∈ MinBasis23K K, moveDeg z ≤ 6) :=
  stratified_2x3xK_minimal_basis_connected_proof K

theorem stratified_2x3xK_deg4_disconnected (K : ℕ) (hK : 3 ≤ K) :
    ∀ M : Set (Idx23K K → ℤ),
      (∀ z ∈ M, IsKernelMove23K z ∧ moveDeg z < 6) →
      ∃ u v : Idx23K K → ℕ, SameFiber23K u v ∧ ¬ Reachable M u v :=
  stratified_2x3xK_deg4_disconnected_proof K hK

theorem stratified_2x3xK_positive_margin_threshold (K : ℕ) :
    (∀ u v : Idx23K K → ℕ, SameFiber23K u v → NoZeroTransversal23K u →
      Reachable (Deg4Moves23K K) u v) ∧
    (∀ u v : Idx23K K → ℕ, SameFiber23K u v → PositiveJKMargin23K u →
      Reachable (Deg4Moves23K K) u v) :=
  stratified_2x3xK_positive_margin_threshold_proof K

theorem cube3_minimal_basis_connected :
    IsMarkovBasis333 MinBasis333 ∧
    (∀ z ∈ MinBasis333, moveDeg z ≤ 6) :=
  cube3_minimal_basis_connected_proof

theorem cube3_markov_degree_lower_six :
    ∀ M : Set (Idx333 → ℤ),
      (∀ z ∈ M, IsKernelMove333 z ∧ moveDeg z < 6) →
      ∃ u v : Idx333 → ℕ, SameFiber333 u v ∧ ¬ Reachable M u v :=
  cube3_markov_degree_lower_six_proof

theorem cube3_no_positive_margin_threshold :
    ∀ M₀ : ℕ, ∃ u v : Idx333 → ℕ,
      SameFiber333 u v ∧ u ≠ v ∧ AllMarginsAtLeast333 u M₀ ∧
      ¬ Reachable Deg4Moves333 u v ∧ Reachable MinBasis333 u v :=
  cube3_no_positive_margin_threshold_proof

theorem quasi_indep_minimal_basis_connected (n : ℕ) :
    IsMarkovBasisQuasi n (MinBasisQuasi n) ∧
    (∀ z ∈ MinBasisQuasi n, moveDeg z ≤ 3) ∧
    (3 ≤ n → ∀ M : Set (IdxNN n → ℤ),
      (∀ z ∈ M, IsKernelMoveQuasi z ∧ moveDeg z < 3) →
      ∃ u v : IdxNN n → ℕ, ValidQuasi u ∧ ValidQuasi v ∧ SameFiberQuasi u v ∧ ¬ Reachable M u v) :=
  quasi_indep_minimal_basis_connected_proof n

theorem quasi_indep_4x4_positive_margin_threshold :
    (∀ u v : IdxNN 4 → ℕ, ValidQuasi u → ValidQuasi v → SameFiberQuasi u v →
      (∀ i : Fin 4, 1 ≤ ∑ j : Fin 4, u (i, j)) →
      Reachable (Deg2MovesQuasi 4) u v) ∧
    (∃ u v : IdxNN 4 → ℕ, ValidQuasi u ∧ ValidQuasi v ∧ SameFiberQuasi u v ∧
      ¬ Reachable (Deg2MovesQuasi 4) u v) :=
  quasi_indep_4x4_positive_margin_threshold_proof

theorem diag_subtable_3x3_minimal_basis_connected :
    IsMarkovBasisDiag33 MinBasisDiag33 ∧
    (∀ z ∈ MinBasisDiag33, moveDeg z ≤ 4) ∧
    (∀ z : Idx33 → ℤ, IsKernelMoveDiag33 z → (∃ e, z e ≠ 0) → 3 ≤ moveDeg z) ∧
    (∀ M : Set (Idx33 → ℤ),
      (∀ z ∈ M, IsKernelMoveDiag33 z ∧ moveDeg z < 4) →
      ∃ u v : Idx33 → ℕ, SameFiberDiag33 u v ∧ ¬ Reachable M u v) :=
  diag_subtable_3x3_minimal_basis_connected_proof

theorem diag_subtable_3x3_no_positive_margin_threshold :
    ∀ M₀ : ℕ, ∃ u v : Idx33 → ℕ,
      SameFiberDiag33 u v ∧ u ≠ v ∧
      (∀ i : Fin 3, M₀ ≤ ∑ j : Fin 3, u (i, j)) ∧
      (∀ j : Fin 3, M₀ ≤ ∑ i : Fin 3, u (i, j)) ∧
      (M₀ ≤ ∑ i : Fin 3, u (i, i)) ∧
      ¬ Reachable Deg3MovesDiag33 u v ∧ Reachable MinBasisDiag33 u v :=
  diag_subtable_3x3_no_positive_margin_threshold_proof

end MarkovClinical
