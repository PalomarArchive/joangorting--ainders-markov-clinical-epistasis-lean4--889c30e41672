/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MarkovClinical.Core
import MarkovClinical.Cube3Cert
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# MarkovClinical.Model333

The `3 × 3 × 3` no-three-way interaction model: `MinBasis333` is a Markov basis of degree `≤ 6`,
no basis of degree `< 6` exists, and degree-4 moves fail for arbitrarily large line sums.

The upper bound is a soundness proof for the sign-pattern certificate `Cube3Cert.mainCert`: every
nonzero kernel table admits a basis move that is applicable to one endpoint and strictly
decreases the L1 distance.  (The Latin-cube leaf is handled by a single degree-6 move, whose six
negative cells are negative and three of whose positive cells are positive.)
-/

@[expose] public section

namespace MarkovClinical

open scoped BigOperators

/-! ### Sums over `Fin 3` -/

private theorem univ3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    (Finset.univ : Finset (Fin 3)) = {a, b, c} := by decide

private theorem sum3 {β : Type*} [AddCommMonoid β] {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Fin 3 → β) :
    ∑ i, f i = f a + (f b + f c) := by
  rw [univ3 a b c hab hac hbc, Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]

/-- Expansion of a sum over all 27 cells along adapted orderings of the three axes. -/
private theorem sum27 {β : Type*} [AddCommMonoid β] {a b c a' b' c' a'' b'' c'' : Fin 3}
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (h1' : a' ≠ b') (h2' : a' ≠ c') (h3' : b' ≠ c')
    (h1'' : a'' ≠ b'') (h2'' : a'' ≠ c'') (h3'' : b'' ≠ c'') (f : Idx333 → β) :
    ∑ e, f e =
      let L := fun i j => f (i, j, a'') + (f (i, j, b'') + f (i, j, c''))
      let P := fun i => L i a' + (L i b' + L i c')
      P a + (P b + P c) := by
  have hL : ∀ i j, ∑ k, f (i, j, k) = f (i, j, a'') + (f (i, j, b'') + f (i, j, c'')) :=
    fun i j => sum3 h1'' h2'' h3'' (fun k => f (i, j, k))
  have hP : ∀ i, ∑ y : Fin 3 × Fin 3, f (i, y) =
      ∑ k, f (i, a', k) + (∑ k, f (i, b', k) + ∑ k, f (i, c', k)) := fun i => by
    rw [Fintype.sum_prod_type]
    exact sum3 h1' h2' h3' (fun j => ∑ k, f (i, j, k))
  rw [Fintype.sum_prod_type, sum3 h1 h2 h3]
  simp only [hP, hL]

private theorem third : ∀ a b : Fin 3, a ≠ b → ∃ c, a ≠ c ∧ b ≠ c := by decide

private theorem cover : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∀ x, x = a ∨ x = b ∨ x = c := by decide

/-! ### Kernel and degree facts for the basis -/

private theorem basic_kernel {i₁ i₂ j₁ j₂ k₁ k₂ : Fin 3} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (hk : k₁ ≠ k₂) : IsKernelMove333 (basicMove333 i₁ i₂ j₁ j₂ k₁ k₂) := by
  obtain ⟨i₃, hi1, hi2⟩ := third _ _ hi
  obtain ⟨j₃, hj1, hj2⟩ := third _ _ hj
  obtain ⟨k₃, hk1, hk2⟩ := third _ _ hk
  refine ⟨fun i j => ?_, fun i k => ?_, fun j k => ?_⟩
  · rw [sum3 hk hk1 hk2]
    simp [basicMove333, hk.symm, hk1.symm, hk2.symm]
  · rw [sum3 hj hj1 hj2]
    simp [basicMove333, hj.symm, hj1.symm, hj2.symm]
    split_ifs <;> rfl
  · rw [sum3 hi hi1 hi2]
    simp [basicMove333, hi.symm, hi1.symm, hi2.symm]
    split_ifs <;> rfl

private theorem basic_deg {i₁ i₂ j₁ j₂ k₁ k₂ : Fin 3} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (hk : k₁ ≠ k₂) : moveDeg (basicMove333 i₁ i₂ j₁ j₂ k₁ k₂) ≤ 6 := by
  obtain ⟨i₃, hi1, hi2⟩ := third _ _ hi
  obtain ⟨j₃, hj1, hj2⟩ := third _ _ hj
  obtain ⟨k₃, hk1, hk2⟩ := third _ _ hk
  unfold moveDeg
  simp only [sum27 hi hi1 hi2 hj hj1 hj2 hk hk1 hk2]
  simp [basicMove333, hi.symm, hi1.symm, hi2.symm, hj.symm, hj1.symm, hj2.symm,
    hk.symm, hk1.symm, hk2.symm]

section Cycle

variable {r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂ : Fin 3}

private theorem cycle_kernel (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (g01 : c₀ ≠ c₁) (g02 : c₀ ≠ c₂) (g12 : c₁ ≠ c₂) (hs : s₁ ≠ s₂) :
    IsKernelMove333 (cycleMove333Axis2 r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂) := by
  obtain ⟨s₃, hs1, hs2⟩ := third _ _ hs
  refine ⟨fun i j => ?_, fun i k => ?_, fun j k => ?_⟩
  · rw [sum3 hs hs1 hs2]
    simp [cycleMove333Axis2, hs.symm, hs1.symm, hs2.symm]
  · rw [sum3 g01 g02 g12]
    rcases cover _ _ _ h01 h02 h12 i with rfl | rfl | rfl <;>
    rcases cover _ _ _ hs hs1 hs2 k with rfl | rfl | rfl <;>
    simp [cycleMove333Axis2, h01, h02, h12, g01, g02, g12,
      h01.symm, h02.symm, h12.symm, g01.symm, g02.symm, g12.symm, hs.symm, hs1.symm, hs2.symm]
  · rw [sum3 h01 h02 h12]
    rcases cover _ _ _ g01 g02 g12 j with rfl | rfl | rfl <;>
    rcases cover _ _ _ hs hs1 hs2 k with rfl | rfl | rfl <;>
    simp [cycleMove333Axis2, h01, h02, h12, g01, g02, g12,
      h01.symm, h02.symm, h12.symm, g01.symm, g02.symm, g12.symm, hs.symm, hs1.symm, hs2.symm]

private theorem cycle_deg (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (g01 : c₀ ≠ c₁) (g02 : c₀ ≠ c₂) (g12 : c₁ ≠ c₂) (hs : s₁ ≠ s₂) :
    moveDeg (cycleMove333Axis2 r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂) ≤ 6 := by
  obtain ⟨s₃, hs1, hs2⟩ := third _ _ hs
  unfold moveDeg
  simp only [sum27 h01 h02 h12 g01 g02 g12 hs hs1 hs2]
  simp [cycleMove333Axis2, h01, h02, h12, g01, g02, g12,
    h01.symm, h02.symm, h12.symm, g01.symm, g02.symm, g12.symm, hs.symm, hs1.symm, hs2.symm]

end Cycle

/-- Swap of the last two axes. -/
private def ax1 : Idx333 ≃ Idx333 where
  toFun e := (e.1, e.2.2, e.2.1)
  invFun e := (e.1, e.2.2, e.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cyclic rotation of the axes. -/
private def ax0 : Idx333 ≃ Idx333 where
  toFun e := (e.2.1, e.2.2, e.1)
  invFun e := (e.2.2, e.1, e.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem moveDeg_comp (σ : Idx333 ≃ Idx333) (z : Idx333 → ℤ) :
    moveDeg (fun e => z (σ e)) = moveDeg z :=
  Equiv.sum_comp σ (fun e => (z e).toNat)

private theorem minBasis_spec : ∀ z ∈ MinBasis333, IsKernelMove333 z ∧ moveDeg z ≤ 6 := by
  rintro z (⟨i₁, i₂, j₁, j₂, k₁, k₂, hi, hj, hk, rfl⟩ |
    ⟨r₀, r₁, r₂, c₀, c₁, c₂, s₁, s₂, h01, h02, h12, g01, g02, g12, hs, h⟩)
  · exact ⟨basic_kernel hi hj hk, basic_deg hi hj hk⟩
  · have hK := cycle_kernel h01 h02 h12 g01 g02 g12 hs
    have hD := cycle_deg h01 h02 h12 g01 g02 g12 hs
    obtain ⟨a, b, c⟩ := hK
    rcases h with rfl | rfl | rfl
    · exact ⟨⟨a, b, c⟩, hD⟩
    · exact ⟨⟨fun i j => b i j, fun i k => a i k, fun j k => c k j⟩,
        (moveDeg_comp ax1 (cycleMove333Axis2 r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂)).trans_le hD⟩
    · exact ⟨⟨fun i j => b j i, fun i k => c k i, fun j k => a j k⟩,
        (moveDeg_comp ax0 (cycleMove333Axis2 r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂)).trans_le hD⟩

/-! ### Strictly reducing moves -/

/-- `z` is applicable wherever `Z = v - u` permits it, and it strictly decreases the L1 norm. -/
private def Red (Z z : Idx333 → ℤ) : Prop :=
  (∀ e, z e = 0 ∨ z e = 1 ∨ (z e = -1 ∧ Z e < 0)) ∧
  ∑ e, Int.natAbs (Z e - z e) < ∑ e, Int.natAbs (Z e)

private theorem Red.comp (σ : Idx333 ≃ Idx333) {Z z : Idx333 → ℤ}
    (h : Red (fun e => Z (σ.symm e)) z) : Red Z (fun e => z (σ e)) := by
  refine ⟨fun e => ?_, ?_⟩
  · have := h.1 (σ e)
    simpa using this
  · have h2 := h.2
    rw [← Equiv.sum_comp σ, ← Equiv.sum_comp σ (fun e => Int.natAbs (Z (σ.symm e)))] at h2
    simpa using h2

private theorem abs_neg {x : ℤ} (h : x < 0) : (x + 1).natAbs + 1 = x.natAbs := by omega

private theorem abs_le (x : ℤ) : (x - 1).natAbs ≤ x.natAbs + 1 := by omega

private theorem abs_pos {x : ℤ} (h : 0 < x) : (x - 1).natAbs + 1 = x.natAbs := by omega

private theorem red_basic {Z : Idx333 → ℤ} {i₁ i₂ j₁ j₂ k₁ k₂ : Fin 3} (hi : i₁ ≠ i₂)
    (hj : j₁ ≠ j₂) (hk : k₁ ≠ k₂)
    (n1 : Z (i₁, j₁, k₂) < 0) (n2 : Z (i₁, j₂, k₁) < 0)
    (n3 : Z (i₂, j₁, k₁) < 0) (n4 : Z (i₂, j₂, k₂) < 0)
    (hp : 0 < Z (i₁, j₁, k₁) ∨ 0 < Z (i₁, j₂, k₂) ∨ 0 < Z (i₂, j₁, k₂) ∨ 0 < Z (i₂, j₂, k₁)) :
    Red Z (basicMove333 i₁ i₂ j₁ j₂ k₁ k₂) := by
  obtain ⟨i₃, hi1, hi2⟩ := third _ _ hi
  obtain ⟨j₃, hj1, hj2⟩ := third _ _ hj
  obtain ⟨k₃, hk1, hk2⟩ := third _ _ hk
  constructor
  · rintro ⟨i, j, k⟩
    rcases cover _ _ _ hi hi1 hi2 i with rfl | rfl | rfl <;>
    rcases cover _ _ _ hj hj1 hj2 j with rfl | rfl | rfl <;>
    rcases cover _ _ _ hk hk1 hk2 k with rfl | rfl | rfl <;>
    simp [basicMove333, hi.symm, hi1.symm, hi2.symm, hj.symm, hj1.symm, hj2.symm,
      hk.symm, hk1.symm, hk2.symm, n1, n2, n3, n4]
  · simp only [sum27 hi hi1 hi2 hj hj1 hj2 hk hk1 hk2]
    simp only [basicMove333, hi.symm, hi1.symm, hi2.symm, hj.symm, hj1.symm, hj2.symm,
      hk.symm, hk1.symm, hk2.symm, reduceIte, mul_one, mul_neg, neg_neg, mul_zero,
      sub_zero, sub_neg_eq_add]
    have a1 := abs_neg n1
    have a2 := abs_neg n2
    have a3 := abs_neg n3
    have a4 := abs_neg n4
    have b1 := abs_le (Z (i₁, j₁, k₁))
    have b2 := abs_le (Z (i₁, j₂, k₂))
    have b3 := abs_le (Z (i₂, j₁, k₂))
    have b4 := abs_le (Z (i₂, j₂, k₁))
    rcases hp with h | h | h | h <;> have h' := abs_pos h <;> clear h n1 n2 n3 n4 <;> lia

private theorem red_cycle {Z : Idx333 → ℤ} {r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂ : Fin 3}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (g01 : c₀ ≠ c₁) (g02 : c₀ ≠ c₂) (g12 : c₁ ≠ c₂) (hs : s₁ ≠ s₂)
    (n1 : Z (r₀, c₁, s₁) < 0) (n2 : Z (r₁, c₂, s₁) < 0) (n3 : Z (r₂, c₀, s₁) < 0)
    (n4 : Z (r₀, c₀, s₂) < 0) (n5 : Z (r₁, c₁, s₂) < 0) (n6 : Z (r₂, c₂, s₂) < 0)
    (hp : 0 < Z (r₀, c₀, s₁) ∨ 0 < Z (r₁, c₁, s₁) ∨ 0 < Z (r₂, c₂, s₁) ∨
      0 < Z (r₀, c₁, s₂) ∨ 0 < Z (r₁, c₂, s₂) ∨ 0 < Z (r₂, c₀, s₂)) :
    Red Z (cycleMove333Axis2 r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂) := by
  obtain ⟨s₃, hs1, hs2⟩ := third _ _ hs
  constructor
  · rintro ⟨i, j, k⟩
    rcases cover _ _ _ h01 h02 h12 i with rfl | rfl | rfl <;>
    rcases cover _ _ _ g01 g02 g12 j with rfl | rfl | rfl <;>
    rcases cover _ _ _ hs hs1 hs2 k with rfl | rfl | rfl <;>
    simp [cycleMove333Axis2, h01, h02, h12, g01, g02, g12,
      h01.symm, h02.symm, h12.symm, g01.symm, g02.symm, g12.symm, hs.symm, hs1.symm, hs2.symm,
      n1, n2, n3, n4, n5, n6]
  · simp only [sum27 h01 h02 h12 g01 g02 g12 hs hs1 hs2]
    simp only [cycleMove333Axis2, h01, h02, h12, g01, g02, g12,
      h01.symm, h02.symm, h12.symm, g01.symm, g02.symm, g12.symm, hs.symm, hs1.symm, hs2.symm,
      reduceIte, and_true, and_false, neg_neg, sub_zero, sub_neg_eq_add]
    have a1 := abs_neg n1
    have a2 := abs_neg n2
    have a3 := abs_neg n3
    have a4 := abs_neg n4
    have a5 := abs_neg n5
    have a6 := abs_neg n6
    have b1 := abs_le (Z (r₀, c₀, s₁))
    have b2 := abs_le (Z (r₁, c₁, s₁))
    have b3 := abs_le (Z (r₂, c₂, s₁))
    have b4 := abs_le (Z (r₀, c₁, s₂))
    have b5 := abs_le (Z (r₁, c₂, s₂))
    have b6 := abs_le (Z (r₂, c₀, s₂))
    rcases hp with h | h | h | h | h | h <;> have h' := abs_pos h <;>
      clear h n1 n2 n3 n4 n5 n6 <;> lia

/-- Some basis move strictly reduces `Z` or `-Z`. -/
private def Reducible (Z : Idx333 → ℤ) : Prop :=
  ∃ z ∈ MinBasis333, Red Z z ∨ Red (fun e => -Z e) z

private theorem Reducible.of_neg {Z : Idx333 → ℤ} (h : Reducible (fun e => -Z e)) :
    Reducible Z := by
  obtain ⟨z, hz, h | h⟩ := h
  · exact ⟨z, hz, Or.inr h⟩
  · exact ⟨z, hz, Or.inl (by simpa using h)⟩

/-- Cell `(r, c, s)` in the coordinates adapted to the axis `ax`. -/
private def axIdx (ax r c s : Fin 3) : Idx333 :=
  match ax with
  | 0 => (s, r, c)
  | 1 => (r, s, c)
  | 2 => (r, c, s)

private theorem reducible_basic {Z : Idx333 → ℤ} {i₁ i₂ j₁ j₂ k₁ k₂ : Fin 3} (hi : i₁ ≠ i₂)
    (hj : j₁ ≠ j₂) (hk : k₁ ≠ k₂)
    (n1 : Z (i₁, j₁, k₂) < 0) (n2 : Z (i₁, j₂, k₁) < 0)
    (n3 : Z (i₂, j₁, k₁) < 0) (n4 : Z (i₂, j₂, k₂) < 0)
    (hp : 0 < Z (i₁, j₁, k₁) ∨ 0 < Z (i₁, j₂, k₂) ∨ 0 < Z (i₂, j₁, k₂) ∨ 0 < Z (i₂, j₂, k₁)) :
    Reducible Z :=
  ⟨_, Or.inl ⟨i₁, i₂, j₁, j₂, k₁, k₂, hi, hj, hk, rfl⟩,
    Or.inl (red_basic hi hj hk n1 n2 n3 n4 hp)⟩

private theorem reducible_cycle {Z : Idx333 → ℤ} (ax : Fin 3) {r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂ : Fin 3}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (g01 : c₀ ≠ c₁) (g02 : c₀ ≠ c₂) (g12 : c₁ ≠ c₂) (hs : s₁ ≠ s₂)
    (n1 : Z (axIdx ax r₀ c₁ s₁) < 0) (n2 : Z (axIdx ax r₁ c₂ s₁) < 0)
    (n3 : Z (axIdx ax r₂ c₀ s₁) < 0) (n4 : Z (axIdx ax r₀ c₀ s₂) < 0)
    (n5 : Z (axIdx ax r₁ c₁ s₂) < 0) (n6 : Z (axIdx ax r₂ c₂ s₂) < 0)
    (hp : 0 < Z (axIdx ax r₀ c₀ s₁) ∨ 0 < Z (axIdx ax r₁ c₁ s₁) ∨ 0 < Z (axIdx ax r₂ c₂ s₁) ∨
      0 < Z (axIdx ax r₀ c₁ s₂) ∨ 0 < Z (axIdx ax r₁ c₂ s₂) ∨ 0 < Z (axIdx ax r₂ c₀ s₂)) :
    Reducible Z := by
  have key : ∀ z, (z = cycleMove333Axis2 r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂ ∨
       z = cycleMove333Axis1 r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂ ∨
       z = cycleMove333Axis0 r₀ r₁ r₂ c₀ c₁ c₂ s₁ s₂) → Red Z z → Reducible Z :=
    fun z hz hr => ⟨z, Or.inr ⟨r₀, r₁, r₂, c₀, c₁, c₂, s₁, s₂, h01, h02, h12, g01, g02, g12,
      hs, hz⟩, Or.inl hr⟩
  match ax with
  | 0 =>
    exact key _ (Or.inr (Or.inr rfl)) (Red.comp ax0
      (red_cycle h01 h02 h12 g01 g02 g12 hs n1 n2 n3 n4 n5 n6 hp))
  | 1 =>
    exact key _ (Or.inr (Or.inl rfl)) (Red.comp ax1
      (red_cycle h01 h02 h12 g01 g02 g12 hs n1 n2 n3 n4 n5 n6 hp))
  | 2 =>
    exact key _ (Or.inl rfl) (red_cycle h01 h02 h12 g01 g02 g12 hs n1 n2 n3 n4 n5 n6 hp)

/-! ### Soundness of the certificate checker -/

section Cert

open Cube3Cert

private def get1 : State → Bool → Option Sign
  | .node l r, b => match (if b then r else l) with
    | .leaf v => v
    | _ => none
  | _, _ => none

private def get2 : State → Bool → Bool → Option Sign
  | .node l r, b1, b0 => get1 (if b1 then r else l) b0
  | _, _, _ => none

private def get3 : State → Bool → Bool → Bool → Option Sign
  | .node l r, b2, b1, b0 => get2 (if b2 then r else l) b1 b0
  | _, _, _, _ => none

private def get4 : State → Bool → Bool → Bool → Bool → Option Sign
  | .node l r, b3, b2, b1, b0 => get3 (if b3 then r else l) b2 b1 b0
  | _, _, _, _, _ => none

private theorem get5_node (l r : State) (b4 b3 b2 b1 b0 : Bool) :
    State.get5 (.node l r) b4 b3 b2 b1 b0 = get4 (if b4 then r else l) b3 b2 b1 b0 := by
  simp only [State.get5]
  generalize (if b4 then r else l) = s
  rcases s with _ | ⟨l, r⟩
  · rfl
  simp only [get4]
  generalize (if b3 then r else l) = s
  rcases s with _ | ⟨l, r⟩
  · rfl
  simp only [get3]
  generalize (if b2 then r else l) = s
  rcases s with _ | ⟨l, r⟩
  · rfl
  simp only [get2]
  generalize (if b1 then r else l) = s
  rcases s with _ | ⟨l, r⟩ <;> rfl

private theorem set1_spec (s : State) (b0 c0 : Bool) (v : Option Sign) :
    get1 (s.set1 b0 v) c0 = get1 s c0 ∨ (b0 = c0 ∧ get1 (s.set1 b0 v) c0 = v) := by
  rcases s with _ | ⟨l, r⟩ <;> cases b0 <;> cases c0 <;> simp [State.set1, get1]

private theorem set2_spec (s : State) (b1 b0 c1 c0 : Bool) (v : Option Sign) :
    get2 (s.set2 b1 b0 v) c1 c0 = get2 s c1 c0 ∨
      ((b1 = c1 ∧ b0 = c0) ∧ get2 (s.set2 b1 b0 v) c1 c0 = v) := by
  rcases s with _ | ⟨l, r⟩ <;> cases b1 <;> cases c1 <;> simp [State.set2, get2, set1_spec]

private theorem set3_spec (s : State) (b2 b1 b0 c2 c1 c0 : Bool) (v : Option Sign) :
    get3 (s.set3 b2 b1 b0 v) c2 c1 c0 = get3 s c2 c1 c0 ∨
      ((b2 = c2 ∧ b1 = c1 ∧ b0 = c0) ∧ get3 (s.set3 b2 b1 b0 v) c2 c1 c0 = v) := by
  rcases s with _ | ⟨l, r⟩ <;> cases b2 <;> cases c2 <;> simp [State.set3, get3, set2_spec]

private theorem set4_spec (s : State) (b3 b2 b1 b0 c3 c2 c1 c0 : Bool) (v : Option Sign) :
    get4 (s.set4 b3 b2 b1 b0 v) c3 c2 c1 c0 = get4 s c3 c2 c1 c0 ∨
      ((b3 = c3 ∧ b2 = c2 ∧ b1 = c1 ∧ b0 = c0) ∧
        get4 (s.set4 b3 b2 b1 b0 v) c3 c2 c1 c0 = v) := by
  rcases s with _ | ⟨l, r⟩ <;> cases b3 <;> cases c3 <;> simp [State.set4, get4, set3_spec]

private theorem set5_spec (s : State) (b4 b3 b2 b1 b0 c4 c3 c2 c1 c0 : Bool)
    (v : Option Sign) :
    (s.set5 b4 b3 b2 b1 b0 v).get5 c4 c3 c2 c1 c0 = s.get5 c4 c3 c2 c1 c0 ∨
      ((b4 = c4 ∧ b3 = c3 ∧ b2 = c2 ∧ b1 = c1 ∧ b0 = c0) ∧
        (s.set5 b4 b3 b2 b1 b0 v).get5 c4 c3 c2 c1 c0 = v) := by
  rcases s with _ | ⟨l, r⟩
  · exact Or.inl rfl
  · cases b4 <;> cases c4 <;> simp [State.set5, get5_node, set4_spec]

private theorem bits_inj : ∀ p q : Fin 27, bitAt p 4 = bitAt q 4 ∧ bitAt p 3 = bitAt q 3 ∧
    bitAt p 2 = bitAt q 2 ∧ bitAt p 1 = bitAt q 1 ∧ bitAt p 0 = bitAt q 0 → p = q := by
  decide +kernel

/-- Every sign recorded in `st` agrees with `T`. -/
private def Matches (st : State) (T : Fin 27 → Sign) : Prop :=
  ∀ p v, st.get p = some v → T p = v

private theorem Matches.set {st : State} {T : Fin 27 → Sign} (h : Matches st T) {p : Fin 27}
    {s : Sign} (hs : T p = s) : Matches (st.set p s) T := by
  intro q v hq
  rcases set5_spec st (bitAt p 4) (bitAt p 3) (bitAt p 2) (bitAt p 1) (bitAt p 0)
    (bitAt q 4) (bitAt q 3) (bitAt q 2) (bitAt q 1) (bitAt q 0) (some s) with h1 | ⟨hb, h1⟩
  · exact h q v (h1.symm.trans hq)
  · have hpq := bits_inj p q hb
    have h2 : some s = some v := h1.symm.trans hq
    rw [← hpq, hs]
    exact Option.some.inj h2

private theorem matches_empty (T : Fin 27 → Sign) : Matches State.empty T := by
  have h : ∀ p : Fin 27, State.empty.get p = none := by decide +kernel
  intro p v hp
  rw [h p] at hp
  cases hp

/-- A line containing a positive cell also contains a negative one, and conversely. -/
private def LineOK (a b c : Sign) : Prop :=
  (a = .pos ∨ b = .pos ∨ c = .pos) ↔ (a = .neg ∨ b = .neg ∨ c = .neg)

private theorem line_contra {st : State} {T : Fin 27 → Sign} (hM : Matches st T)
    {p0 p1 p2 : Fin 27} (hL : LineOK (T p0) (T p1) (T p2))
    (h : (match st.get p0, st.get p1, st.get p2 with
      | some v0, some v1, some v2 =>
        let hp := (v0 == .pos) || (v1 == .pos) || (v2 == .pos)
        let hn := (v0 == .neg) || (v1 == .neg) || (v2 == .neg)
        hp != hn
      | _, _, _ => false) = true) : False := by
  have m0 := hM p0
  have m1 := hM p1
  have m2 := hM p2
  revert h m0 m1 m2
  rcases st.get p0 with _ | v0
  · simp
  rcases st.get p1 with _ | v1
  · simp
  rcases st.get p2 with _ | v2
  · simp
  intro h m0 m1 m2
  rw [m0 _ rfl, m1 _ rfl, m2 _ rfl] at hL
  revert hL h
  unfold LineOK
  cases v0 <;> cases v1 <;> cases v2 <;> decide

private theorem count4 {a b c d : Bool} (h : 3 ≤ countTrue4 a b c d) :
    a = true ∨ b = true ∨ c = true ∨ d = true := by
  revert h; revert a b c d; decide

private theorem count6 {a b c d e f : Bool} (h : 4 ≤ countTrue6 a b c d e f) :
    a = true ∨ b = true ∨ c = true ∨ d = true ∨ e = true ∨ f = true := by
  revert h; revert a b c d e f; decide

/-- Soundness of the checker, with the leaf conclusions abstracted into an arbitrary goal `C`. -/
private theorem checkTree_sound (T : Fin 27 → Sign) (C : Prop)
    (hL0 : ∀ a b, LineOK (T (cellIdx 0 a b)) (T (cellIdx 1 a b)) (T (cellIdx 2 a b)))
    (hL1 : ∀ a b, LineOK (T (cellIdx a 0 b)) (T (cellIdx a 1 b)) (T (cellIdx a 2 b)))
    (hL2 : ∀ a b, LineOK (T (cellIdx a b 0)) (T (cellIdx a b 1)) (T (cellIdx a b 2)))
    (h4 : ∀ s s' : Sign, (s = .neg ∧ s' = .pos ∨ s = .pos ∧ s' = .neg) →
      ∀ i0 i1 j0 j1 k0 k1 : Fin 3, i0 ≠ i1 → j0 ≠ j1 → k0 ≠ k1 →
      T (cellIdx i0 j0 k1) = s → T (cellIdx i0 j1 k0) = s →
      T (cellIdx i1 j0 k0) = s → T (cellIdx i1 j1 k1) = s →
      (T (cellIdx i0 j0 k0) = s' ∨ T (cellIdx i0 j1 k1) = s' ∨
        T (cellIdx i1 j0 k1) = s' ∨ T (cellIdx i1 j1 k0) = s') → C)
    (h6 : ∀ s s' : Sign, (s = .neg ∧ s' = .pos ∨ s = .pos ∧ s' = .neg) →
      ∀ ax r0 r1 r2 c0 c1 c2 s1 s2 : Fin 3, r0 ≠ r1 → r0 ≠ r2 → r1 ≠ r2 →
      c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 → s1 ≠ s2 →
      T (axCell ax r0 c1 s1) = s → T (axCell ax r1 c2 s1) = s → T (axCell ax r2 c0 s1) = s →
      T (axCell ax r0 c0 s2) = s → T (axCell ax r1 c1 s2) = s → T (axCell ax r2 c2 s2) = s →
      (T (axCell ax r0 c0 s1) = s' ∨ T (axCell ax r1 c1 s1) = s' ∨ T (axCell ax r2 c2 s1) = s' ∨
       T (axCell ax r0 c1 s2) = s' ∨ T (axCell ax r1 c2 s2) = s' ∨ T (axCell ax r2 c0 s2) = s') →
      C) :
    ∀ (t : CertTree) (st : State), Matches st T → checkTree st t = true → C := by
  intro t
  induction t with
  | line ax a b =>
    intro st hM h
    exfalso
    match ax with
    | 0 => exact line_contra hM (hL0 a b) h
    | 1 => exact line_contra hM (hL1 a b) h
    | 2 => exact line_contra hM (hL2 a b) h
  | deg4u i0 i1 j0 j1 k0 k1 =>
    intro st hM h
    simp only [checkTree, checkDeg4u, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hk⟩, n1⟩, n2⟩, n3⟩, n4⟩, hc⟩ := h
    have hp := count4 hc
    simp only [isNeg, isPos, beq_iff_eq] at n1 n2 n3 n4 hp
    exact h4 .neg .pos (Or.inl ⟨rfl, rfl⟩) i0 i1 j0 j1 k0 k1 hi hj hk
      (hM _ _ n1) (hM _ _ n2) (hM _ _ n3) (hM _ _ n4)
      (hp.imp (hM _ _) (Or.imp (hM _ _) (Or.imp (hM _ _) (hM _ _))))
  | deg4v i0 i1 j0 j1 k0 k1 =>
    intro st hM h
    simp only [checkTree, checkDeg4v, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hk⟩, n1⟩, n2⟩, n3⟩, n4⟩, hc⟩ := h
    have hp := count4 hc
    simp only [isNeg, isPos, beq_iff_eq] at n1 n2 n3 n4 hp
    exact h4 .pos .neg (Or.inr ⟨rfl, rfl⟩) i0 i1 j0 j1 k1 k0 hi hj hk.symm
      (hM _ _ n1) (hM _ _ n2) (hM _ _ n3) (hM _ _ n4)
      (hp.imp (hM _ _) (Or.imp (hM _ _) (Or.imp (hM _ _) (hM _ _))))
  | deg6u ax r0 r1 r2 c0 c1 c2 s1 s2 =>
    intro st hM h
    simp only [checkTree, checkDeg6u, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, hc⟩ := h
    have hp := count6 hc
    simp only [isNeg, isPos, beq_iff_eq] at n1 n2 n3 n4 n5 n6 hp
    exact h6 .neg .pos (Or.inl ⟨rfl, rfl⟩) ax r0 r1 r2 c0 c1 c2 s1 s2 a1 a2 a3 a4 a5 a6 a7
      (hM _ _ n1) (hM _ _ n2) (hM _ _ n3) (hM _ _ n4) (hM _ _ n5) (hM _ _ n6)
      (hp.imp (hM _ _) (Or.imp (hM _ _) (Or.imp (hM _ _) (Or.imp (hM _ _)
        (Or.imp (hM _ _) (hM _ _))))))
  | deg6v ax r0 r1 r2 c0 c1 c2 s1 s2 =>
    intro st hM h
    simp only [checkTree, checkDeg6v, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, hc⟩ := h
    have hp := count6 hc
    simp only [isNeg, isPos, beq_iff_eq] at n1 n2 n3 n4 n5 n6 hp
    have hp' := hp.imp (hM _ _) (Or.imp (hM _ _) (Or.imp (hM _ _) (Or.imp (hM _ _)
        (Or.imp (hM _ _) (hM _ _)))))
    exact h6 .pos .neg (Or.inr ⟨rfl, rfl⟩) ax r0 r1 r2 c0 c1 c2 s2 s1 a1 a2 a3 a4 a5 a6 a7.symm
      (hM _ _ n4) (hM _ _ n5) (hM _ _ n6) (hM _ _ n1) (hM _ _ n2) (hM _ _ n3)
      (by tauto)
  | latin =>
    intro st hM h
    simp only [checkTree, checkLatin, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
    obtain ⟨n000, p001, -, p010, -, n012, -, n021, -, p100, -, n102, -, -, -, n120, -, -, -, -, -,
      n210, -, -, -, -, n222⟩ := h
    exact h6 .neg .pos (Or.inl ⟨rfl, rfl⟩) 2 0 1 2 1 0 2 0 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hM _ _ n000) (hM _ _ n120) (hM _ _ n210) (hM _ _ n012) (hM _ _ n102) (hM _ _ n222)
      (Or.inl (hM _ _ p010))
  | br p tN tZ tP ihN ihZ ihP =>
    intro st hM h
    simp only [checkTree, Bool.and_eq_true] at h
    rcases hT : T p with _ | _ | _
    · exact ihN _ (hM.set hT) h.1.1
    · exact ihZ _ (hM.set hT) h.1.2
    · exact ihP _ (hM.set hT) h.2

/-! ### Every nonzero kernel table is reducible -/

private def sgn (x : ℤ) : Sign := if x < 0 then .neg else if 0 < x then .pos else .zero

private theorem sgn_neg {x : ℤ} : sgn x = .neg ↔ x < 0 := by
  unfold sgn; split_ifs <;> simp_all

private theorem sgn_pos {x : ℤ} : sgn x = .pos ↔ 0 < x := by
  unfold sgn; split_ifs <;> simp_all; omega

private theorem lineOK_of_sum {a b c : ℤ} (h : a + b + c = 0) :
    LineOK (sgn a) (sgn b) (sgn c) := by
  simp only [LineOK, sgn_neg, sgn_pos]; omega

/-- A permutation of `Fin 3` sending `0` to a negative entry and `1` to a positive one. -/
private theorem exists_perm (f : Fin 3 → ℤ) (hf : ∑ i, f i = 0) (a : Fin 3) (ha : f a < 0) :
    ∃ π : Fin 3 → Fin 3, Function.Injective π ∧ π 0 = a ∧ 0 < f (π 1) := by
  have h3 : ∀ a : Fin 3, ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide
  have hinj : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → Function.Injective ![a, b, c] := by
    decide
  obtain ⟨b, c, hab, hac, hbc⟩ := h3 a
  rw [sum3 hab hac hbc] at hf
  by_cases hb : 0 < f b
  · exact ⟨![a, b, c], hinj _ _ _ hab hac hbc, rfl, hb⟩
  · exact ⟨![a, c, b], hinj _ _ _ hac hab hbc.symm, rfl, by change 0 < f c; omega⟩

private theorem sum_inj {π : Fin 3 → Fin 3} (hπ : Function.Injective π) {f : Fin 3 → ℤ}
    (hf : ∑ i, f i = 0) : f (π 0) + f (π 1) + f (π 2) = 0 := by
  have h := sum3 (hπ.ne (show (0 : Fin 3) ≠ 1 by decide)) (hπ.ne (show (0 : Fin 3) ≠ 2 by decide))
    (hπ.ne (show (1 : Fin 3) ≠ 2 by decide)) f
  omega

private def decI (p : Fin 27) : Fin 3 := ⟨p.val / 9, by omega⟩
private def decJ (p : Fin 27) : Fin 3 := ⟨p.val / 3 % 3, by omega⟩
private def decK (p : Fin 27) : Fin 3 := ⟨p.val % 3, by omega⟩

private theorem dec_cell : ∀ i j k : Fin 3, decI (cellIdx i j k) = i ∧ decJ (cellIdx i j k) = j ∧
    decK (cellIdx i j k) = k := by decide

private theorem reducible_of_neg_cell {Z : Idx333 → ℤ} (hK : IsKernelMove333 Z)
    {i j k : Fin 3} (h0 : Z (i, j, k) < 0) : Reducible Z := by
  obtain ⟨K2, K1, K0⟩ := hK
  obtain ⟨f, hf, rfl, f1⟩ := exists_perm (fun x => Z (x, j, k)) (K0 j k) i h0
  obtain ⟨g, hg, rfl, g1⟩ := exists_perm (fun x => Z (f 0, x, k)) (K1 _ k) j h0
  obtain ⟨h, hh, rfl, h1⟩ := exists_perm (fun x => Z (f 0, g 0, x)) (K2 _ _) k h0
  let T : Fin 27 → Sign := fun p => sgn (Z (f (decI p), g (decJ p), h (decK p)))
  have hT : ∀ i j k, T (cellIdx i j k) = sgn (Z (f i, g j, h k)) := by
    intro i j k
    obtain ⟨a, b, c⟩ := dec_cell i j k
    simp only [T, a, b, c]
  have hM : Matches initState T :=
    ((((matches_empty T).set ((hT 0 0 0).trans (sgn_neg.2 h0))).set
      ((hT 0 0 1).trans (sgn_pos.2 h1))).set
      ((hT 0 1 0).trans (sgn_pos.2 g1))).set ((hT 1 0 0).trans (sgn_pos.2 f1))
  refine checkTree_sound T (Reducible Z) ?_ ?_ ?_ ?_ ?_ mainCert initState hM mainCert_ok
  · intro a b
    rw [hT, hT, hT]
    exact lineOK_of_sum (sum_inj hf (K0 (g a) (h b)))
  · intro a b
    rw [hT, hT, hT]
    exact lineOK_of_sum (sum_inj hg (K1 (f a) (h b)))
  · intro a b
    rw [hT, hT, hT]
    exact lineOK_of_sum (sum_inj hh (K2 (f a) (g b)))
  · intro s s' hs i0 i1 j0 j1 k0 k1 hi hj hk n1 n2 n3 n4 hp
    rw [hT] at n1 n2 n3 n4
    simp only [hT] at hp
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [sgn_neg, sgn_pos] at n1 n2 n3 n4 hp
      exact reducible_basic (hf.ne hi) (hg.ne hj) (hh.ne hk) n1 n2 n3 n4 hp
    · simp only [sgn_neg, sgn_pos] at n1 n2 n3 n4 hp
      apply Reducible.of_neg
      apply reducible_basic (hf.ne hi) (hg.ne hj) (hh.ne hk) <;> simpa
  · intro s s' hs ax r0 r1 r2 c0 c1 c2 s1 s2 a1 a2 a3 a4 a5 a6 a7 n1 n2 n3 n4 n5 n6 hp
    match ax with
    | 0 =>
      change T (cellIdx _ _ _) = _ at n1 n2 n3 n4 n5 n6
      change T (cellIdx _ _ _) = _ ∨ T (cellIdx _ _ _) = _ ∨ T (cellIdx _ _ _) = _ ∨
        T (cellIdx _ _ _) = _ ∨ T (cellIdx _ _ _) = _ ∨ T (cellIdx _ _ _) = _ at hp
      rw [hT] at n1 n2 n3 n4 n5 n6
      simp only [hT] at hp
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [sgn_neg, sgn_pos] at n1 n2 n3 n4 n5 n6 hp
        exact reducible_cycle 0 (hg.ne a1) (hg.ne a2) (hg.ne a3) (hh.ne a4) (hh.ne a5) (hh.ne a6)
          (hf.ne a7) n1 n2 n3 n4 n5 n6 hp
      · simp only [sgn_neg, sgn_pos] at n1 n2 n3 n4 n5 n6 hp
        apply Reducible.of_neg
        apply reducible_cycle 0 (hg.ne a1) (hg.ne a2) (hg.ne a3) (hh.ne a4) (hh.ne a5) (hh.ne a6)
          (hf.ne a7) <;> simpa [axIdx]
    | 1 =>
      change T (cellIdx _ _ _) = _ at n1 n2 n3 n4 n5 n6
      change T (cellIdx _ _ _) = _ ∨ T (cellIdx _ _ _) = _ ∨ T (cellIdx _ _ _) = _ ∨
        T (cellIdx _ _ _) = _ ∨ T (cellIdx _ _ _) = _ ∨ T (cellIdx _ _ _) = _ at hp
      rw [hT] at n1 n2 n3 n4 n5 n6
      simp only [hT] at hp
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [sgn_neg, sgn_pos] at n1 n2 n3 n4 n5 n6 hp
        exact reducible_cycle 1 (hf.ne a1) (hf.ne a2) (hf.ne a3) (hh.ne a4) (hh.ne a5) (hh.ne a6)
          (hg.ne a7) n1 n2 n3 n4 n5 n6 hp
      · simp only [sgn_neg, sgn_pos] at n1 n2 n3 n4 n5 n6 hp
        apply Reducible.of_neg
        apply reducible_cycle 1 (hf.ne a1) (hf.ne a2) (hf.ne a3) (hh.ne a4) (hh.ne a5) (hh.ne a6)
          (hg.ne a7) <;> simpa [axIdx]
    | 2 =>
      change T (cellIdx _ _ _) = _ at n1 n2 n3 n4 n5 n6
      change T (cellIdx _ _ _) = _ ∨ T (cellIdx _ _ _) = _ ∨ T (cellIdx _ _ _) = _ ∨
        T (cellIdx _ _ _) = _ ∨ T (cellIdx _ _ _) = _ ∨ T (cellIdx _ _ _) = _ at hp
      rw [hT] at n1 n2 n3 n4 n5 n6
      simp only [hT] at hp
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [sgn_neg, sgn_pos] at n1 n2 n3 n4 n5 n6 hp
        exact reducible_cycle 2 (hf.ne a1) (hf.ne a2) (hf.ne a3) (hg.ne a4) (hg.ne a5) (hg.ne a6)
          (hh.ne a7) n1 n2 n3 n4 n5 n6 hp
      · simp only [sgn_neg, sgn_pos] at n1 n2 n3 n4 n5 n6 hp
        apply Reducible.of_neg
        apply reducible_cycle 2 (hf.ne a1) (hf.ne a2) (hf.ne a3) (hg.ne a4) (hg.ne a5) (hg.ne a6)
          (hh.ne a7) <;> simpa [axIdx]

end Cert

private theorem IsKernelMove333.neg {z : Idx333 → ℤ} (h : IsKernelMove333 z) :
    IsKernelMove333 (fun e => -z e) := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;>
    simp only [Finset.sum_neg_distrib, a, b, c, neg_zero]

private theorem reducible_of_ne {Z : Idx333 → ℤ} (hK : IsKernelMove333 Z) {e : Idx333}
    (he : Z e ≠ 0) : Reducible Z := by
  obtain ⟨i, j, k⟩ := e
  rcases lt_or_gt_of_ne he with h | h
  · exact reducible_of_neg_cell hK h
  · exact Reducible.of_neg (reducible_of_neg_cell hK.neg (i := i) (j := j) (k := k) (by omega))

/-! ### Fibers -/

private theorem SameFiber333.symm {u v : Idx333 → ℕ} (h : SameFiber333 u v) : SameFiber333 v u :=
  ⟨fun i j => (h.1 i j).symm, fun i k => (h.2.1 i k).symm, fun j k => (h.2.2 j k).symm⟩

private theorem SameFiber333.trans {u v w : Idx333 → ℕ} (h : SameFiber333 u v)
    (h' : SameFiber333 v w) : SameFiber333 u w :=
  ⟨fun i j => (h.1 i j).trans (h'.1 i j), fun i k => (h.2.1 i k).trans (h'.2.1 i k),
    fun j k => (h.2.2 j k).trans (h'.2.2 j k)⟩

private theorem sameFiber_of_apply {u w : Idx333 → ℕ} {z : Idx333 → ℤ} (hz : IsKernelMove333 z)
    (h : applyMove u z w) : SameFiber333 u w := by
  obtain ⟨a, b, c⟩ := hz
  refine ⟨fun i j => ?_, fun i k => ?_, fun j k => ?_⟩
  · have := a i j
    simp only [Fin.sum_univ_three] at this ⊢
    have h0 := h (i, j, 0)
    have h1 := h (i, j, 1)
    have h2 := h (i, j, 2)
    omega
  · have := b i k
    simp only [Fin.sum_univ_three] at this ⊢
    have h0 := h (i, 0, k)
    have h1 := h (i, 1, k)
    have h2 := h (i, 2, k)
    omega
  · have := c j k
    simp only [Fin.sum_univ_three] at this ⊢
    have h0 := h (0, j, k)
    have h1 := h (1, j, k)
    have h2 := h (2, j, k)
    omega

private theorem sameFiber_of_step {u w : Idx333 → ℕ} {z : Idx333 → ℤ} (hz : IsKernelMove333 z)
    (h : applyMove u z w ∨ applyMove u (fun e => -z e) w) : SameFiber333 u w :=
  h.elim (sameFiber_of_apply hz) (sameFiber_of_apply hz.neg)

private theorem kernel_of_sameFiber {u v : Idx333 → ℕ} (h : SameFiber333 u v) :
    IsKernelMove333 (fun e => (v e : ℤ) - (u e : ℤ)) := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨fun i j => ?_, fun i k => ?_, fun j k => ?_⟩
  · have := a i j
    simp only [Fin.sum_univ_three] at this ⊢
    omega
  · have := b i k
    simp only [Fin.sum_univ_three] at this ⊢
    omega
  · have := c j k
    simp only [Fin.sum_univ_three] at this ⊢
    omega

private theorem l1Dist_comm (u v : Idx333 → ℕ) : l1Dist u v = l1Dist v u :=
  Finset.sum_congr rfl fun e _ => by omega

private theorem Red.step {u v : Idx333 → ℕ} {z : Idx333 → ℤ}
    (h : Red (fun e => (v e : ℤ) - (u e : ℤ)) z) :
    ∃ w, applyMove u z w ∧ l1Dist w v < l1Dist u v := by
  obtain ⟨w, hw⟩ := exists_applyMove u z (fun e => by have := h.1 e; dsimp only at this; omega)
  refine ⟨w, hw, lt_of_eq_of_lt (Finset.sum_congr rfl fun e _ => ?_) h.2⟩
  have := hw e
  dsimp only
  congr 1
  omega

/-- `MinBasis333` is a Markov basis for the `3 × 3 × 3` model, of degree at most six. -/
theorem cube3_minimal_basis_connected_proof :
    IsMarkovBasis333 MinBasis333 ∧
    (∀ z ∈ MinBasis333, moveDeg z ≤ 6) := by
  refine ⟨⟨fun z hz => (minBasis_spec z hz).1, ?_⟩, fun z hz => (minBasis_spec z hz).2⟩
  apply reachable_of_l1_step
  intro u v hF hne
  obtain ⟨e, he⟩ := Function.ne_iff.mp hne
  obtain ⟨z, hz, h | h⟩ := reducible_of_ne (kernel_of_sameFiber hF) (e := e) (by omega)
  · obtain ⟨w, hw, hlt⟩ := Red.step h
    exact ⟨w, v, (sameFiber_of_apply (minBasis_spec z hz).1 hw).symm.trans hF,
      Reachable.single_pos hz hw, Reachable.refl v, hlt⟩
  · have h' : Red (fun e => (u e : ℤ) - (v e : ℤ)) z := by simpa using h
    obtain ⟨w, hw, hlt⟩ := Red.step h'
    refine ⟨u, w, hF.trans (sameFiber_of_apply (minBasis_spec z hz).1 hw), Reachable.refl u,
      (Reachable.single_pos hz hw).symm, ?_⟩
    rwa [l1Dist_comm u w, l1Dist_comm u v]

/-! ### Lower bound -/

private def lowU : Idx333 → ℕ := fun e =>
  if e = (0, 0, 0) ∨ e = (1, 1, 0) ∨ e = (2, 2, 0) ∨ e = (0, 1, 1) ∨ e = (1, 2, 1) ∨ e = (2, 0, 1)
  then 1 else 0

private def lowV : Idx333 → ℕ := fun e =>
  if e = (0, 1, 0) ∨ e = (1, 2, 0) ∨ e = (2, 0, 0) ∨ e = (0, 0, 1) ∨ e = (1, 1, 1) ∨ e = (2, 2, 1)
  then 1 else 0

private theorem low_fiber (w : Idx333 → ℕ) (h : SameFiber333 lowU w) : w = lowU ∨ w = lowV := by
  obtain ⟨a, b, c⟩ := h
  simp only [Fin.sum_univ_three] at a b c
  have a' : ∀ i j, w (i, j, 0) + w (i, j, 1) + w (i, j, 2) = if j = i ∨ j = i + 1 then 1 else 0 :=
    fun i j => (a i j).symm.trans (by revert i j; decide)
  have b' : ∀ i k, w (i, 0, k) + w (i, 1, k) + w (i, 2, k) = if k = 2 then 0 else 1 :=
    fun i k => (b i k).symm.trans (by revert i k; decide)
  have c' : ∀ j k, w (0, j, k) + w (1, j, k) + w (2, j, k) = if k = 2 then 0 else 1 :=
    fun j k => (c j k).symm.trans (by revert j k; decide)
  clear a b c
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero] at a' b' c'
  simp at a' b' c'
  have h01 : w (0, 0, 0) = 1 ∨ w (0, 0, 0) = 0 := by omega
  rcases h01 with h | h
  · left
    funext ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [lowU] <;> omega
  · right
    funext ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [lowV] <;> omega

/-- No set of kernel moves of degree below six is a Markov basis. -/
theorem cube3_markov_degree_lower_six_proof :
    ∀ M : Set (Idx333 → ℤ),
      (∀ z ∈ M, IsKernelMove333 z ∧ moveDeg z < 6) →
      ∃ u v : Idx333 → ℕ, SameFiber333 u v ∧ ¬ Reachable M u v := by
  intro M hM
  have hdeg : moveDeg (fun e => (lowV e : ℤ) - (lowU e : ℤ)) = 6 := by decide +kernel
  refine ⟨lowU, lowV, by unfold SameFiber333; decide +kernel, ?_⟩
  refine not_reachable_of_size_two_fiber (P := SameFiber333 lowU) (K := IsKernelMove333)
    (fun h => absurd (congrFun h (0, 0, 0)) (by decide))
    (fun z hz w h => sameFiber_of_step hz h) (fun z hz => ?_) low_fiber ?_
  · simp only [Fintype.sum_prod_type, hz.1, Finset.sum_const_zero]
  · rw [hdeg]
    exact hM

/-! ### No positive-margin threshold -/

private def thrU (m : ℕ) : Idx333 → ℕ := fun e =>
  if (e.1.val + e.2.1.val + e.2.2.val) % 3 = 0 then 2 * m else 0

private def thrV (m : ℕ) : Idx333 → ℕ := fun e =>
  if (e.1.val + e.2.1.val + e.2.2.val) % 3 = 0 then 0 else m

private theorem thrU_line (m : ℕ) :
    (∀ i j : Fin 3, ∑ k : Fin 3, thrU m (i, j, k) = 2 * m) ∧
    (∀ i k : Fin 3, ∑ j : Fin 3, thrU m (i, j, k) = 2 * m) ∧
    (∀ j k : Fin 3, ∑ i : Fin 3, thrU m (i, j, k) = 2 * m) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [thrU, Fin.sum_univ_three]

private theorem thrV_line (m : ℕ) :
    (∀ i j : Fin 3, ∑ k : Fin 3, thrV m (i, j, k) = 2 * m) ∧
    (∀ i k : Fin 3, ∑ j : Fin 3, thrV m (i, j, k) = 2 * m) ∧
    (∀ j k : Fin 3, ∑ i : Fin 3, thrV m (i, j, k) = 2 * m) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [thrV, Fin.sum_univ_three] <;> omega

/-- No signed degree-4 move applies to `thrU m`. -/
private theorem thrU_stuck (m : ℕ) {i₁ i₂ j₁ j₂ k₁ k₂ : Fin 3} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (hk : k₁ ≠ k₂) (w : Idx333 → ℕ) :
    ¬ applyMove (thrU m) (basicMove333 i₁ i₂ j₁ j₂ k₁ k₂) w := by
  intro h
  have key : ∀ i j k : Fin 3, basicMove333 i₁ i₂ j₁ j₂ k₁ k₂ (i, j, k) = -1 →
      (i.val + j.val + k.val) % 3 = 0 := by
    intro i j k hz
    by_contra hne
    have h1 := h (i, j, k)
    rw [hz] at h1
    simp only [thrU, hne, reduceIte] at h1
    omega
  have n1 := key i₁ j₁ k₂ (by simp [basicMove333, hk.symm])
  have n2 := key i₁ j₂ k₁ (by simp [basicMove333, hj.symm])
  have n3 := key i₂ j₁ k₁ (by simp [basicMove333, hi.symm])
  have n4 := key i₂ j₂ k₂ (by simp [basicMove333, hi.symm, hj.symm, hk.symm])
  have := Fin.val_ne_of_ne hi
  omega

private theorem basic_neg {i₁ i₂ j₁ j₂ k₁ k₂ : Fin 3} (hi : i₁ ≠ i₂) :
    (fun e => -basicMove333 i₁ i₂ j₁ j₂ k₁ k₂ e) = basicMove333 i₂ i₁ j₁ j₂ k₁ k₂ := by
  funext ⟨i, j, k⟩
  by_cases h1 : i = i₁
  · subst h1
    simp [basicMove333, hi]
    split_ifs <;> rfl
  · by_cases h2 : i = i₂
    · subst h2
      simp [basicMove333, hi.symm]
      split_ifs <;> rfl
    · simp [basicMove333, h1, h2]

/-- Arbitrarily large line sums do not make the degree-4 moves connect the fiber. -/
theorem cube3_no_positive_margin_threshold_proof :
    ∀ M₀ : ℕ, ∃ u v : Idx333 → ℕ,
      SameFiber333 u v ∧ u ≠ v ∧ AllMarginsAtLeast333 u M₀ ∧
      ¬ Reachable Deg4Moves333 u v ∧ Reachable MinBasis333 u v := by
  intro M₀
  obtain ⟨a, b, c⟩ := thrU_line (M₀ + 1)
  obtain ⟨a', b', c'⟩ := thrV_line (M₀ + 1)
  have hF : SameFiber333 (thrU (M₀ + 1)) (thrV (M₀ + 1)) :=
    ⟨fun i j => (a i j).trans (a' i j).symm, fun i k => (b i k).trans (b' i k).symm,
      fun j k => (c j k).trans (c' j k).symm⟩
  have hne : thrU (M₀ + 1) ≠ thrV (M₀ + 1) := by
    intro h
    have := congrFun h (0, 0, 0)
    simp [thrU, thrV] at this
  refine ⟨_, _, hF, hne, ⟨fun i j => ?_, fun i k => ?_, fun j k => ?_⟩, ?_,
    cube3_minimal_basis_connected_proof.1.2 _ _ hF⟩
  · rw [a]; omega
  · rw [b]; omega
  · rw [c]; omega
  · apply not_reachable_of_isolated hne
    rintro z ⟨i₁, i₂, j₁, j₂, k₁, k₂, hi, hj, hk, rfl⟩ w (h | h)
    · exact absurd h (thrU_stuck _ hi hj hk w)
    · rw [basic_neg hi] at h
      exact absurd h (thrU_stuck _ hi.symm hj hk w)

end MarkovClinical
