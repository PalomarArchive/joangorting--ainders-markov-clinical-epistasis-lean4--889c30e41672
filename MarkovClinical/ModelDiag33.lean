/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MarkovClinical.Core
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Defs

/-!
# MarkovClinical.ModelDiag33

The `3 × 3` clinical concordance / diagonal subtable-sum model: connectivity of every fiber under
kernel moves of degree `≤ 4`, sharpness of the degree `4`, and the unbounded positive-margin
anti-threshold for degree-3 moves.

Kernel moves are parameterised by the three cells `a = z (0,0)`, `b = z (1,1)`, `c = z (0,1)`.
Connectivity follows from a 34-leaf case tree selecting one of the 20 nonzero signed kernel moves of
degree `≤ 4` that strictly shrinks the L1 distance.
-/

@[expose] public section

namespace MarkovClinical

open scoped BigOperators

namespace Diag33

/-- The kernel move with `z (0,0) = a`, `z (1,1) = b`, `z (0,1) = c`. -/
def mk (a b c : ℤ) : Idx33 → ℤ
  | (0, 0) => a
  | (0, 1) => c
  | (0, 2) => -a-c
  | (1, 0) => -2*a-2*b-c
  | (1, 1) => b
  | (1, 2) => 2*a+b+c
  | (2, 0) => a+2*b+c
  | (2, 1) => -b-c
  | (2, 2) => -a-b

theorem sum_idx33 {A : Type*} [AddCommMonoid A] (f : Idx33 → A) :
    ∑ e, f e = (f (0, 0) + f (0, 1) + f (0, 2)) + (f (1, 0) + f (1, 1) + f (1, 2)) +
      (f (2, 0) + f (2, 1) + f (2, 2)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]

theorem forall_idx33 {P : Idx33 → Prop} (h00 : P (0, 0)) (h01 : P (0, 1)) (h02 : P (0, 2))
    (h10 : P (1, 0)) (h11 : P (1, 1)) (h12 : P (1, 2)) (h20 : P (2, 0)) (h21 : P (2, 1))
    (h22 : P (2, 2)) : ∀ e, P e := by
  rintro ⟨i, j⟩
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 0, 2 => exact h02
  | 1, 0 => exact h10
  | 1, 1 => exact h11
  | 1, 2 => exact h12
  | 2, 0 => exact h20
  | 2, 1 => exact h21
  | 2, 2 => exact h22

/-- The seven kernel equations written out cell by cell. -/
theorem kernel_iff (z : Idx33 → ℤ) : IsKernelMoveDiag33 z ↔
    (z (0, 0) + z (0, 1) + z (0, 2) = 0 ∧ z (1, 0) + z (1, 1) + z (1, 2) = 0 ∧
      z (2, 0) + z (2, 1) + z (2, 2) = 0) ∧
    (z (0, 0) + z (1, 0) + z (2, 0) = 0 ∧ z (0, 1) + z (1, 1) + z (2, 1) = 0 ∧
      z (0, 2) + z (1, 2) + z (2, 2) = 0) ∧
    z (0, 0) + z (1, 1) + z (2, 2) = 0 := by
  unfold IsKernelMoveDiag33
  simp only [Fin.forall_fin_succ, Fin.sum_univ_three]
  simp

/-- The seven fiber equations written out cell by cell. -/
theorem fiber_iff (u v : Idx33 → ℕ) : SameFiberDiag33 u v ↔
    (u (0, 0) + u (0, 1) + u (0, 2) = v (0, 0) + v (0, 1) + v (0, 2) ∧
      u (1, 0) + u (1, 1) + u (1, 2) = v (1, 0) + v (1, 1) + v (1, 2) ∧
      u (2, 0) + u (2, 1) + u (2, 2) = v (2, 0) + v (2, 1) + v (2, 2)) ∧
    (u (0, 0) + u (1, 0) + u (2, 0) = v (0, 0) + v (1, 0) + v (2, 0) ∧
      u (0, 1) + u (1, 1) + u (2, 1) = v (0, 1) + v (1, 1) + v (2, 1) ∧
      u (0, 2) + u (1, 2) + u (2, 2) = v (0, 2) + v (1, 2) + v (2, 2)) ∧
    u (0, 0) + u (1, 1) + u (2, 2) = v (0, 0) + v (1, 1) + v (2, 2) := by
  unfold SameFiberDiag33
  simp only [Fin.forall_fin_succ, Fin.sum_univ_three]
  simp

theorem mk_kernel (a b c : ℤ) : IsKernelMoveDiag33 (mk a b c) := by
  rw [kernel_iff]
  simp only [mk]
  omega

theorem kernel_eq_mk {z : Idx33 → ℤ} (h : IsKernelMoveDiag33 z) :
    z = mk (z (0, 0)) (z (1, 1)) (z (0, 1)) := by
  rw [kernel_iff] at h
  funext e
  revert e
  apply forall_idx33 <;> simp only [mk] <;> omega

theorem kernel_sum {z : Idx33 → ℤ} (h : IsKernelMoveDiag33 z) : ∑ e, z e = 0 := by
  rw [kernel_iff] at h
  rw [sum_idx33]
  omega

theorem moveDeg_eq (z : Idx33 → ℤ) : moveDeg z =
    ((z (0, 0)).toNat + (z (0, 1)).toNat + (z (0, 2)).toNat) +
    ((z (1, 0)).toNat + (z (1, 1)).toNat + (z (1, 2)).toNat) +
    ((z (2, 0)).toNat + (z (2, 1)).toNat + (z (2, 2)).toNat) :=
  sum_idx33 _

/-- `mk p q r` is applicable to the source of any difference table `mk a b c`, and overlaps it in
some positive cell. -/
def UApp (a b c p q r : ℤ) : Prop :=
  ((p < 0 → a ≤ p) ∧ (r < 0 → c ≤ r) ∧ (-p-r < 0 → -a-c ≤ -p-r) ∧
    (-2*p-2*q-r < 0 → -2*a-2*b-c ≤ -2*p-2*q-r) ∧ (q < 0 → b ≤ q) ∧
    (2*p+q+r < 0 → 2*a+b+c ≤ 2*p+q+r) ∧ (p+2*q+r < 0 → a+2*b+c ≤ p+2*q+r) ∧
    (-q-r < 0 → -b-c ≤ -q-r) ∧ (-p-q < 0 → -a-b ≤ -p-q)) ∧
  ((0 < p ∧ 0 < a) ∨ (0 < r ∧ 0 < c) ∨ (0 < -p-r ∧ 0 < -a-c) ∨
    (0 < -2*p-2*q-r ∧ 0 < -2*a-2*b-c) ∨ (0 < q ∧ 0 < b) ∨ (0 < 2*p+q+r ∧ 0 < 2*a+b+c) ∨
    (0 < p+2*q+r ∧ 0 < a+2*b+c) ∨ (0 < -q-r ∧ 0 < -b-c) ∨ (0 < -p-q ∧ 0 < -a-b))

/-- Every nonzero difference table admits a reducing kernel move of degree `≤ 4`, applicable either
at the source or (reversed) at the target. -/
theorem exists_reducing (a b c : ℤ) (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    ∃ p q r : ℤ, moveDeg (mk p q r) ≤ 4 ∧
      (UApp a b c p q r ∨ UApp (-a) (-b) (-c) (-p) (-q) (-r)) := by
  by_cases h2 : -1 ≤ b
  · by_cases h4 : 0 ≤ 2*a+b+c
    · by_cases h6 : -1 ≤ c
      · by_cases h8 : 1 ≤ -2*a-2*b-c
        · by_cases h10 : 1 ≤ a
          · exact ⟨1, -1, -1, by decide, Or.inl (by unfold UApp; omega)⟩
          · exact ⟨0, -1, 1, by decide, Or.inr (by unfold UApp; omega)⟩
        · by_cases h10 : 0 ≤ a+2*b+c
          · by_cases h12 : 0 ≤ -a-c
            · by_cases h14 : 0 ≤ a
              · by_cases h16 : -1 ≤ -2*a-2*b-c
                · by_cases h18 : 1 ≤ a
                  · exact ⟨1, 0, -1, by decide, Or.inl (by unfold UApp; omega)⟩
                  · exact ⟨0, 1, -1, by decide, Or.inl (by unfold UApp; omega)⟩
                · exact ⟨0, 1, 0, by decide, Or.inr (by unfold UApp; omega)⟩
              · exact ⟨-1, 1, 1, by decide, Or.inl (by unfold UApp; omega)⟩
            · by_cases h14 : 0 ≤ -b-c
              · by_cases h16 : 1 ≤ c
                · exact ⟨1, -1, 1, by decide, Or.inl (by unfold UApp; omega)⟩
                · exact ⟨1, 0, 0, by decide, Or.inl (by unfold UApp; omega)⟩
              · by_cases h16 : 0 ≤ c
                · by_cases h18 : 1 ≤ a+2*b+c
                  · by_cases h20 : 0 ≤ a
                    · exact ⟨0, 0, 1, by decide, Or.inl (by unfold UApp; omega)⟩
                    · exact ⟨-1, 0, 2, by decide, Or.inl (by unfold UApp; omega)⟩
                  · exact ⟨0, -1, 2, by decide, Or.inl (by unfold UApp; omega)⟩
                · exact ⟨0, 0, 1, by decide, Or.inl (by unfold UApp; omega)⟩
          · exact ⟨1, -1, 0, by decide, Or.inl (by unfold UApp; omega)⟩
      · by_cases h8 : 1 ≤ 2*a+b+c
        · by_cases h10 : -1 ≤ -a-c
          · by_cases h12 : -1 ≤ -2*a-2*b-c
            · exact ⟨1, -1, 0, by decide, Or.inr (by unfold UApp; omega)⟩
            · exact ⟨1, 0, -1, by decide, Or.inl (by unfold UApp; omega)⟩
          · exact ⟨1, 0, -1, by decide, Or.inl (by unfold UApp; omega)⟩
        · by_cases h10 : 1 ≤ a
          · exact ⟨1, 0, -2, by decide, Or.inr (by unfold UApp; omega)⟩
          · exact ⟨0, 1, -1, by decide, Or.inl (by unfold UApp; omega)⟩
    · by_cases h6 : 0 ≤ a+2*b+c
      · by_cases h8 : 0 ≤ -b-c
        · by_cases h10 : 0 ≤ a
          · exact ⟨0, 1, -2, by decide, Or.inl (by unfold UApp; omega)⟩
          · exact ⟨-1, 1, -1, by decide, Or.inl (by unfold UApp; omega)⟩
        · by_cases h10 : 1 ≤ c
          · exact ⟨-1, 0, 1, by decide, Or.inl (by unfold UApp; omega)⟩
          · exact ⟨-1, 1, 0, by decide, Or.inl (by unfold UApp; omega)⟩
      · by_cases h8 : 0 ≤ c
        · by_cases h10 : -1 ≤ 2*a+b+c
          · by_cases h12 : 0 ≤ a
            · exact ⟨0, -1, 0, by decide, Or.inl (by unfold UApp; omega)⟩
            · exact ⟨-1, 0, 1, by decide, Or.inl (by unfold UApp; omega)⟩
          · exact ⟨-1, 0, 0, by decide, Or.inl (by unfold UApp; omega)⟩
        · exact ⟨0, 0, -1, by decide, Or.inl (by unfold UApp; omega)⟩
  · by_cases h4 : -1 ≤ c
    · by_cases h6 : 0 ≤ 2*a+b+c
      · by_cases h8 : -1 ≤ -2*a-2*b-c
        · by_cases h10 : 1 ≤ -b-c
          · exact ⟨1, -1, 0, by decide, Or.inl (by unfold UApp; omega)⟩
          · by_cases h12 : 1 ≤ -2*a-2*b-c
            · exact ⟨0, -1, 1, by decide, Or.inr (by unfold UApp; omega)⟩
            · exact ⟨0, -1, 2, by decide, Or.inr (by unfold UApp; omega)⟩
        · exact ⟨1, -1, 1, by decide, Or.inl (by unfold UApp; omega)⟩
      · by_cases h8 : 1 ≤ c
        · exact ⟨-1, 0, 1, by decide, Or.inr (by unfold UApp; omega)⟩
        · exact ⟨0, -1, 0, by decide, Or.inl (by unfold UApp; omega)⟩
    · by_cases h6 : -1 ≤ -2*a-2*b-c
      · exact ⟨1, -1, -1, by decide, Or.inl (by unfold UApp; omega)⟩
      · exact ⟨1, -1, 0, by decide, Or.inr (by unfold UApp; omega)⟩

theorem UApp.cells {a b c p q r : ℤ} (h : UApp a b c p q r) :
    (∀ e, mk p q r e < 0 → mk a b c e ≤ mk p q r e) ∧
      ∃ e, 0 < mk p q r e ∧ 0 < mk a b c e := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hp⟩ := h
  refine ⟨forall_idx33 h1 h2 h3 h4 h5 h6 h7 h8 h9, ?_⟩
  rcases hp with h | h | h | h | h | h | h | h | h
  exacts [⟨(0, 0), h⟩, ⟨(0, 1), h⟩, ⟨(0, 2), h⟩, ⟨(1, 0), h⟩, ⟨(1, 1), h⟩, ⟨(1, 2), h⟩,
    ⟨(2, 0), h⟩, ⟨(2, 1), h⟩, ⟨(2, 2), h⟩]

theorem mk_neg (a b c : ℤ) (e : Idx33) : mk (-a) (-b) (-c) e = -mk a b c e := by
  revert e
  apply forall_idx33 <;> simp only [mk] <;> omega

/-- Subtracting an applicable, positively overlapping zero-sum move strictly reduces the L1 norm. -/
theorem l1_reduce {z m : Idx33 → ℤ} (hsum : ∑ e, m e = 0) (h : ∀ e, m e < 0 → z e ≤ m e)
    (hp : ∃ e, 0 < m e ∧ 0 < z e) :
    ∑ e, Int.natAbs (z e - m e) < ∑ e, Int.natAbs (z e) := by
  have key : ∑ e, ((z e - m e).natAbs : ℤ) < ∑ e, (((z e).natAbs : ℤ) + m e) := by
    apply Finset.sum_lt_sum
    · intro e _
      have := h e
      omega
    · obtain ⟨e, he⟩ := hp
      exact ⟨e, Finset.mem_univ e, by omega⟩
  rw [Finset.sum_add_distrib, hsum, add_zero, ← sum_natCast, ← sum_natCast] at key
  exact_mod_cast key

theorem fiber_diff {u v : Idx33 → ℕ} (h : SameFiberDiag33 u v) :
    IsKernelMoveDiag33 (fun e => (v e : ℤ) - (u e : ℤ)) := by
  rw [fiber_iff] at h
  rw [kernel_iff]
  omega

theorem fiber_step {u w : Idx33 → ℕ} {z : Idx33 → ℤ} (hz : IsKernelMoveDiag33 z)
    (h : applyMove u z w ∨ applyMove u (fun e => -z e) w) : SameFiberDiag33 u w := by
  rw [kernel_iff] at hz
  rw [fiber_iff]
  unfold applyMove at h
  rcases h with h | h <;>
  · have h1 := h (0, 0)
    have h2 := h (0, 1)
    have h3 := h (0, 2)
    have h4 := h (1, 0)
    have h5 := h (1, 1)
    have h6 := h (1, 2)
    have h7 := h (2, 0)
    have h8 := h (2, 1)
    have h9 := h (2, 2)
    beta_reduce at h1 h2 h3 h4 h5 h6 h7 h8 h9
    omega

theorem fiber_symm {u v : Idx33 → ℕ} (h : SameFiberDiag33 u v) : SameFiberDiag33 v u :=
  ⟨fun i => (h.1 i).symm, fun j => (h.2.1 j).symm, h.2.2.symm⟩

theorem fiber_trans {u v w : Idx33 → ℕ} (h : SameFiberDiag33 u v) (h' : SameFiberDiag33 v w) :
    SameFiberDiag33 u w :=
  ⟨fun i => (h.1 i).trans (h'.1 i), fun j => (h.2.1 j).trans (h'.2.1 j), h.2.2.trans h'.2.2⟩

/-- Every fiber is connected by kernel moves of degree `≤ 4`. -/
theorem connected (u v : Idx33 → ℕ) (h : SameFiberDiag33 u v) : Reachable MinBasisDiag33 u v := by
  refine reachable_of_l1_step (F := SameFiberDiag33) ?_ u v h
  clear h u v
  intro u v hF huv
  have hmk := kernel_eq_mk (fiber_diff hF)
  generalize (v (0, 0) : ℤ) - (u (0, 0) : ℤ) = a at hmk
  generalize (v (1, 1) : ℤ) - (u (1, 1) : ℤ) = b at hmk
  generalize (v (0, 1) : ℤ) - (u (0, 1) : ℤ) = c at hmk
  have hc : ∀ e, (v e : ℤ) - (u e : ℤ) = mk a b c e := fun e => congrFun hmk e
  have hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    apply huv
    have h0 : ∀ e, mk 0 0 0 e = 0 := by apply forall_idx33 <;> rfl
    funext e
    have h1 := hc e
    rw [h0 e] at h1
    omega
  obtain ⟨p, q, r, hdeg, hU | hV⟩ := exists_reducing a b c hne
  · obtain ⟨h1, h2⟩ := hU.cells
    obtain ⟨w, hw⟩ := exists_applyMove u (mk p q r) (fun e => by
      have := h1 e
      have := hc e
      omega)
    refine ⟨w, v, fiber_trans (fiber_symm (fiber_step (mk_kernel p q r) (Or.inl hw))) hF,
      Reachable.single_pos ⟨mk_kernel p q r, hdeg⟩ hw, Reachable.refl v, ?_⟩
    have hr := l1_reduce (kernel_sum (mk_kernel p q r)) h1 h2
    have e1 : ∀ e, ((v e : ℤ) - (w e : ℤ)).natAbs = (mk a b c e - mk p q r e).natAbs := fun e => by
      have := hw e
      have := hc e
      omega
    have e2 : ∀ e, ((v e : ℤ) - (u e : ℤ)).natAbs = (mk a b c e).natAbs := fun e => by rw [hc e]
    unfold l1Dist
    rw [Finset.sum_congr rfl fun e _ => e1 e, Finset.sum_congr rfl fun e _ => e2 e]
    exact hr
  · obtain ⟨h1, h2⟩ := hV.cells
    simp only [mk_neg] at h1 h2
    obtain ⟨w, hw⟩ := exists_applyMove v (fun e => -mk p q r e) (fun e => by
      have := h1 e
      have := hc e
      omega)
    refine ⟨u, w, fiber_trans hF (fiber_step (mk_kernel p q r) (Or.inr hw)), Reachable.refl u,
      Reachable.single_pos ⟨mk_kernel p q r, hdeg⟩ (applyMove_neg_symm hw), ?_⟩
    have hs : ∑ e, -mk p q r e = 0 := by
      rw [Finset.sum_neg_distrib, kernel_sum (mk_kernel p q r), neg_zero]
    have hr := l1_reduce hs h1 h2
    have e1 : ∀ e, ((w e : ℤ) - (u e : ℤ)).natAbs = (-mk a b c e - -mk p q r e).natAbs :=
      fun e => by
        have := hw e
        have := hc e
        beta_reduce at *
        omega
    have e2 : ∀ e, ((v e : ℤ) - (u e : ℤ)).natAbs = (-mk a b c e).natAbs := fun e => by
      rw [hc e, Int.natAbs_neg]
    unfold l1Dist
    rw [Finset.sum_congr rfl fun e _ => e1 e, Finset.sum_congr rfl fun e _ => e2 e]
    exact hr

/-- No nonzero kernel move has degree `< 3`. -/
theorem three_le_moveDeg (z : Idx33 → ℤ) (hz : IsKernelMoveDiag33 z) (hne : ∃ e, z e ≠ 0) :
    3 ≤ moveDeg z := by
  rw [kernel_iff] at hz
  by_contra hlt
  rw [moveDeg_eq] at hlt
  obtain ⟨e, he⟩ := hne
  apply he
  revert e
  suffices ∀ e, z e = 0 from fun e _ => this e
  have pos : ∀ x : ℤ, x ≤ (x.toNat : ℤ) ∧ 0 ≤ (x.toNat : ℤ) := fun x => by omega
  have p1 := pos (z (0, 0))
  have p2 := pos (z (0, 1))
  have p3 := pos (z (0, 2))
  have p4 := pos (z (1, 0))
  have p5 := pos (z (1, 1))
  have p6 := pos (z (1, 2))
  have p7 := pos (z (2, 0))
  have p8 := pos (z (2, 1))
  have p9 := pos (z (2, 2))
  generalize (z (0, 0)).toNat = n1 at *
  generalize (z (0, 1)).toNat = n2 at *
  generalize (z (0, 2)).toNat = n3 at *
  generalize (z (1, 0)).toNat = n4 at *
  generalize (z (1, 1)).toNat = n5 at *
  generalize (z (1, 2)).toNat = n6 at *
  generalize (z (2, 0)).toNat = n7 at *
  generalize (z (2, 1)).toNat = n8 at *
  generalize (z (2, 2)).toNat = n9 at *
  have ha : z (0, 0) = 0 := by omega
  have hb : z (1, 1) = 0 := by omega
  have hc : z (0, 1) = 0 := by omega
  apply forall_idx33 <;> omega

/-- Source of the size-two fiber witnessing that degree `4` is necessary. -/
def u₀ : Idx33 → ℕ
  | (0, 2) => 2
  | (1, 1) => 1
  | (2, 1) => 1
  | _ => 0

/-- Target of the size-two fiber witnessing that degree `4` is necessary. -/
def v₀ : Idx33 → ℕ
  | (0, 1) => 2
  | (1, 2) => 1
  | (2, 2) => 1
  | _ => 0

theorem fiber_u₀ (w : Idx33 → ℕ) (h : SameFiberDiag33 u₀ w) : w = u₀ ∨ w = v₀ := by
  rw [fiber_iff] at h
  simp only [u₀] at h
  by_cases h1 : w (1, 1) = 1
  · left
    funext e
    revert e
    apply forall_idx33 <;> simp only [u₀] <;> omega
  · right
    funext e
    revert e
    apply forall_idx33 <;> simp only [v₀] <;> omega

theorem lower_bound (M : Set (Idx33 → ℤ)) (hM : ∀ z ∈ M, IsKernelMoveDiag33 z ∧ moveDeg z < 4) :
    ∃ u v : Idx33 → ℕ, SameFiberDiag33 u v ∧ ¬ Reachable M u v := by
  have hdeg : moveDeg (fun e => (v₀ e : ℤ) - (u₀ e : ℤ)) = 4 := by decide
  refine ⟨u₀, v₀, by rw [fiber_iff]; decide, ?_⟩
  refine not_reachable_of_size_two_fiber (P := SameFiberDiag33 u₀) (K := IsKernelMoveDiag33)
    (fun h => absurd (congrFun h (0, 1)) (by decide)) (fun z hz w hw => fiber_step hz hw)
    (fun z hz => kernel_sum hz) fiber_u₀ ?_
  rw [hdeg]
  exact hM

/-- Source table of the unbounded-margin witness (`m = M₀ + 1`). -/
def uM (M₀ : ℕ) : Idx33 → ℕ
  | (0, 0) => M₀ + 1
  | (0, 1) => M₀ + 1
  | (1, 2) => 2 * M₀ + 2
  | (2, 2) => M₀ + 1
  | _ => 0

/-- Target table of the unbounded-margin witness (`m = M₀ + 1`). -/
def vM (M₀ : ℕ) : Idx33 → ℕ
  | (0, 0) => M₀
  | (0, 1) => M₀
  | (0, 2) => 2
  | (1, 0) => 1
  | (1, 1) => 1
  | (1, 2) => 2 * M₀
  | (2, 2) => M₀ + 1
  | _ => 0

/-- No degree-3 kernel move is nonnegative on all five empty cells of `uM`. -/
theorem no_deg3 {z : Idx33 → ℤ} (hz : IsKernelMoveDiag33 z) (hd : moveDeg z = 3)
    (h1 : 0 ≤ z (0, 2)) (h2 : 0 ≤ z (1, 0)) (h3 : 0 ≤ z (1, 1)) (h4 : 0 ≤ z (2, 0))
    (h5 : 0 ≤ z (2, 1)) : False := by
  rw [kernel_iff] at hz
  rw [moveDeg_eq] at hd
  omega

theorem no_step {M₀ : ℕ} {z : Idx33 → ℤ} {w : Idx33 → ℕ} (hz : IsKernelMoveDiag33 z)
    (hd : moveDeg z = 3) (h : applyMove (uM M₀) z w) : False := by
  have h1 := h (0, 2)
  have h2 := h (1, 0)
  have h3 := h (1, 1)
  have h4 := h (2, 0)
  have h5 := h (2, 1)
  simp only [uM] at h1 h2 h3 h4 h5
  exact no_deg3 hz hd (by omega) (by omega) (by omega) (by omega) (by omega)

theorem kernel_neg {z : Idx33 → ℤ} (hz : IsKernelMoveDiag33 z) :
    IsKernelMoveDiag33 (fun e => -z e) := by
  rw [kernel_iff] at hz ⊢
  omega

end Diag33

open Diag33

/-- `MinBasisDiag33` is a Markov basis, and degree `4` is exact. -/
theorem diag_subtable_3x3_minimal_basis_connected_proof :
    IsMarkovBasisDiag33 MinBasisDiag33 ∧
    (∀ z ∈ MinBasisDiag33, moveDeg z ≤ 4) ∧
    (∀ z : Idx33 → ℤ, IsKernelMoveDiag33 z → (∃ e, z e ≠ 0) → 3 ≤ moveDeg z) ∧
    (∀ M : Set (Idx33 → ℤ),
      (∀ z ∈ M, IsKernelMoveDiag33 z ∧ moveDeg z < 4) →
      ∃ u v : Idx33 → ℕ, SameFiberDiag33 u v ∧ ¬ Reachable M u v) :=
  ⟨⟨fun _ hz => hz.1, connected⟩, fun _ hz => hz.2, three_le_moveDeg, lower_bound⟩

/-- No positive-margin threshold makes degree-3 moves connect the fibers. -/
theorem diag_subtable_3x3_no_positive_margin_threshold_proof :
    ∀ M₀ : ℕ, ∃ u v : Idx33 → ℕ,
      SameFiberDiag33 u v ∧ u ≠ v ∧
      (∀ i : Fin 3, M₀ ≤ ∑ j : Fin 3, u (i, j)) ∧
      (∀ j : Fin 3, M₀ ≤ ∑ i : Fin 3, u (i, j)) ∧
      (M₀ ≤ ∑ i : Fin 3, u (i, i)) ∧
      ¬ Reachable Deg3MovesDiag33 u v ∧ Reachable MinBasisDiag33 u v := by
  intro M₀
  have hF : SameFiberDiag33 (uM M₀) (vM M₀) := by
    rw [fiber_iff]
    simp only [uM, vM, and_true, true_and]
    omega
  have hne : uM M₀ ≠ vM M₀ := fun h => by
    have := congrFun h (0, 2)
    simp only [uM, vM] at this
    omega
  refine ⟨uM M₀, vM M₀, hF, hne, ?_, ?_, ?_, ?_, connected _ _ hF⟩
  · intro i
    rw [Fin.sum_univ_three]
    match i with
    | 0 => simp only [uM]; omega
    | 1 => simp only [uM]; omega
    | 2 => simp only [uM]; omega
  · intro j
    rw [Fin.sum_univ_three]
    match j with
    | 0 => simp only [uM]; omega
    | 1 => simp only [uM]; omega
    | 2 => simp only [uM]; omega
  · rw [Fin.sum_univ_three]
    simp only [uM]
    omega
  · refine not_reachable_of_isolated hne fun z hz w hw => ?_
    rcases hw with h | h
    · exact (no_step hz.1 hz.2 h).elim
    · exact (no_step (kernel_neg hz.1) ((moveDeg_neg_eq z (kernel_sum hz.1)).trans hz.2) h).elim

end MarkovClinical
