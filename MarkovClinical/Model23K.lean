/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MarkovClinical.Core
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation

/-!
# MarkovClinical.Model23K

Model 1: stratified `2 × 3 × K` tables.  Markov-basis connectivity in degree at most `6`,
fiber disconnection in degree `< 6` for `K ≥ 3`, and degree-4 connectivity under the
no-zero-transversal condition.
-/

@[expose] public section

namespace MarkovClinical

open scoped BigOperators

/-! ### Elementary facts -/

theorem fin2_cases23K : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide

theorem fin3_other23K : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d ≠ c → d = a ∨ d = b := by
  decide

/-- If two equal-sum families differ upwards somewhere, they differ downwards somewhere. -/
theorem exists_lt_of_sum_eq23K {ι : Type*} [Fintype ι] {f g : ι → ℕ}
    (h : ∑ i, f i = ∑ i, g i) {i : ι} (hi : f i < g i) : ∃ j, g j < f j := by
  by_contra hcon
  have hle : ∀ j, f j ≤ g j := fun j => Nat.le_of_not_lt fun hj => hcon ⟨j, hj⟩
  have := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩
  omega

/-! ### Fiber relation -/

theorem SameFiber23K.symm {K : ℕ} {u v : Idx23K K → ℕ} (h : SameFiber23K u v) :
    SameFiber23K v u :=
  ⟨fun j k => (h.1 j k).symm, fun t j => (h.2.1 t j).symm, fun t k => (h.2.2 t k).symm⟩

theorem SameFiber23K.trans {K : ℕ} {u v w : Idx23K K → ℕ} (h : SameFiber23K u v)
    (h' : SameFiber23K v w) : SameFiber23K u w :=
  ⟨fun j k => (h.1 j k).trans (h'.1 j k), fun t j => (h.2.1 t j).trans (h'.2.1 t j),
    fun t k => (h.2.2 t k).trans (h'.2.2 t k)⟩

theorem sameFiber23K_of_applyMove {K : ℕ} {u w : Idx23K K → ℕ} {z : Idx23K K → ℤ}
    (hz : IsKernelMove23K z) (h : applyMove u z w) : SameFiber23K u w := by
  refine ⟨fun j k => ?_, fun t j => ?_, fun t k => ?_⟩
  · have h0 := h (0, j, k)
    have h1 := h (1, j, k)
    have h2 := hz.1 j k
    omega
  · have h2 : ((∑ k : Fin K, w (t, j, k) : ℕ) : ℤ) = ((∑ k : Fin K, u (t, j, k) : ℕ) : ℤ) := by
      rw [sum_natCast, sum_natCast, Finset.sum_congr rfl fun k _ => h (t, j, k),
        Finset.sum_add_distrib, hz.2.1 t j, add_zero]
    omega
  · have h2 : ((∑ j : Fin 3, w (t, j, k) : ℕ) : ℤ) = ((∑ j : Fin 3, u (t, j, k) : ℕ) : ℤ) := by
      rw [sum_natCast, sum_natCast, Finset.sum_congr rfl fun j _ => h (t, j, k),
        Finset.sum_add_distrib, hz.2.2 t k, add_zero]
    omega

theorem sameFiber23K_of_step {K : ℕ} {u w : Idx23K K → ℕ} {z : Idx23K K → ℤ}
    (hz : IsKernelMove23K z) (h : applyMove u z w ∨ applyMove u (fun e => -z e) w) :
    SameFiber23K u w := by
  rcases h with h | h
  · exact sameFiber23K_of_applyMove hz h
  · exact (sameFiber23K_of_applyMove hz (applyMove_neg_symm h)).symm

/-! ### The moves, slice by slice -/

theorem basicMove23K_zero {K : ℕ} (j₁ j₂ j : Fin 3) (k₁ k₂ k : Fin K) :
    basicMove23K j₁ j₂ k₁ k₂ (0, j, k) =
      if j = j₁ ∧ k = k₁ then 1
      else if j = j₁ ∧ k = k₂ then -1
      else if j = j₂ ∧ k = k₁ then -1
      else if j = j₂ ∧ k = k₂ then 1
      else 0 := rfl

theorem basicMove23K_one {K : ℕ} (j₁ j₂ j : Fin 3) (k₁ k₂ k : Fin K) :
    basicMove23K j₁ j₂ k₁ k₂ (1, j, k) = -basicMove23K j₁ j₂ k₁ k₂ (0, j, k) := rfl

theorem cycleMove23K_zero {K : ℕ} (r₀ r₁ r₂ j : Fin 3) (k₀ k₁ k₂ k : Fin K) :
    cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂ (0, j, k) =
      if j = r₀ ∧ k = k₀ then 1
      else if j = r₀ ∧ k = k₁ then -1
      else if j = r₁ ∧ k = k₁ then 1
      else if j = r₁ ∧ k = k₂ then -1
      else if j = r₂ ∧ k = k₂ then 1
      else if j = r₂ ∧ k = k₀ then -1
      else 0 := rfl

theorem cycleMove23K_one {K : ℕ} (r₀ r₁ r₂ j : Fin 3) (k₀ k₁ k₂ k : Fin K) :
    cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂ (1, j, k) = -cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂ (0, j, k) := rfl

/-- Product form of a basic slice. -/
theorem basicMove23K_zero_eq_mul {K : ℕ} {j₁ j₂ : Fin 3} {k₁ k₂ : Fin K} (hj : j₁ ≠ j₂)
    (hk : k₁ ≠ k₂) (j : Fin 3) (k : Fin K) :
    basicMove23K j₁ j₂ k₁ k₂ (0, j, k) =
      ((if j = j₁ then 1 else 0) - (if j = j₂ then 1 else 0)) *
        ((if k = k₁ then 1 else 0) - (if k = k₂ then 1 else 0)) := by
  rw [basicMove23K_zero]
  by_cases h1 : j = j₁ <;> by_cases h2 : j = j₂ <;> by_cases h3 : k = k₁ <;>
    by_cases h4 : k = k₂ <;> simp_all

theorem basicMove23K_kernel {K : ℕ} {j₁ j₂ : Fin 3} {k₁ k₂ : Fin K} (hj : j₁ ≠ j₂)
    (hk : k₁ ≠ k₂) : IsKernelMove23K (basicMove23K j₁ j₂ k₁ k₂) := by
  have hrow : ∀ j : Fin 3, ∑ k : Fin K, basicMove23K j₁ j₂ k₁ k₂ (0, j, k) = 0 := by
    intro j
    simp only [basicMove23K_zero_eq_mul hj hk]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  have hcol : ∀ k : Fin K, ∑ j : Fin 3, basicMove23K j₁ j₂ k₁ k₂ (0, j, k) = 0 := by
    intro k
    simp only [basicMove23K_zero_eq_mul hj hk]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    simp
  refine ⟨fun j k => ?_, fun t j => ?_, fun t k => ?_⟩
  · rw [basicMove23K_one]; omega
  · rcases fin2_cases23K t with rfl | rfl
    · exact hrow j
    · simp only [basicMove23K_one]
      rw [Finset.sum_neg_distrib, hrow j, neg_zero]
  · rcases fin2_cases23K t with rfl | rfl
    · exact hcol k
    · simp only [basicMove23K_one]
      rw [Finset.sum_neg_distrib, hcol k, neg_zero]

/-- A degree-6 cycle is a sum of two degree-4 swaps through the off-support cell `(r₁, k₀)`. -/
theorem cycleMove23K_eq_add {K : ℕ} {r₀ r₁ r₂ : Fin 3} {k₀ k₁ k₂ : Fin K}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (g01 : k₀ ≠ k₁) (g02 : k₀ ≠ k₂) (g12 : k₁ ≠ k₂) (e : Idx23K K) :
    cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂ e =
      basicMove23K r₀ r₁ k₀ k₁ e + basicMove23K r₁ r₂ k₀ k₂ e := by
  have key : ∀ (j : Fin 3) (k : Fin K), cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂ (0, j, k) =
      basicMove23K r₀ r₁ k₀ k₁ (0, j, k) + basicMove23K r₁ r₂ k₀ k₂ (0, j, k) := by
    intro j k
    rw [cycleMove23K_zero, basicMove23K_zero, basicMove23K_zero]
    by_cases a0 : j = r₀
    · subst a0
      by_cases b0 : k = k₀
      · subst b0; simp [*]
      · by_cases b1 : k = k₁
        · subst b1; simp [*]
        · simp [*]
    · by_cases a1 : j = r₁
      · subst a1
        by_cases b0 : k = k₀
        · subst b0; simp [*]
        · by_cases b1 : k = k₁
          · subst b1; simp [*]
          · simp [*]
      · by_cases b0 : k = k₀
        · subst b0; simp [*]
        · simp [*]
  obtain ⟨t, j, k⟩ := e
  have := key j k
  rcases fin2_cases23K t with rfl | rfl
  · exact this
  · rw [cycleMove23K_one, basicMove23K_one, basicMove23K_one]; omega

theorem cycleMove23K_kernel {K : ℕ} {r₀ r₁ r₂ : Fin 3} {k₀ k₁ k₂ : Fin K}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (g01 : k₀ ≠ k₁) (g02 : k₀ ≠ k₂) (g12 : k₁ ≠ k₂) :
    IsKernelMove23K (cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂) := by
  have hb1 := basicMove23K_kernel h01 g01
  have hb2 := basicMove23K_kernel h12 g02
  have hadd := cycleMove23K_eq_add h01 h02 h12 g01 g02 g12
  refine ⟨fun j k => ?_, fun t j => ?_, fun t k => ?_⟩
  · rw [cycleMove23K_one]; omega
  · rw [Finset.sum_congr rfl fun k _ => hadd (t, j, k), Finset.sum_add_distrib,
      hb1.2.1 t j, hb2.2.1 t j, add_zero]
  · rw [Finset.sum_congr rfl fun j _ => hadd (t, j, k), Finset.sum_add_distrib,
      hb1.2.2 t k, hb2.2.2 t k, add_zero]

theorem cycleMove23K_rotate {K : ℕ} {r₀ r₁ r₂ : Fin 3} {k₀ k₁ k₂ : Fin K}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂) :
    cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂ = cycleMove23K r₁ r₂ r₀ k₁ k₂ k₀ := by
  have key : ∀ (j : Fin 3) (k : Fin K), cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂ (0, j, k) =
      cycleMove23K r₁ r₂ r₀ k₁ k₂ k₀ (0, j, k) := by
    intro j k
    rw [cycleMove23K_zero, cycleMove23K_zero]
    by_cases a0 : j = r₀
    · subst a0; simp [h01, h02]
    · by_cases a1 : j = r₁
      · subst a1; simp [h12, a0]
      · simp [a0, a1]
  funext ⟨t, j, k⟩
  rcases fin2_cases23K t with rfl | rfl
  · exact key j k
  · rw [cycleMove23K_one, cycleMove23K_one, key j k]

theorem minBasis23K_kernel {K : ℕ} : ∀ z ∈ MinBasis23K K, IsKernelMove23K z := by
  rintro z (⟨j₁, j₂, k₁, k₂, hj, hk, rfl⟩ |
    ⟨r₀, r₁, r₂, k₀, k₁, k₂, h01, h02, h12, g01, g02, g12, rfl⟩)
  · exact basicMove23K_kernel hj hk
  · exact cycleMove23K_kernel h01 h02 h12 g01 g02 g12

/-! ### Degree bound -/

theorem moveDeg_le_of_indicator23K {K : ℕ} {z : Idx23K K → ℤ} (n : ℕ) (c : Fin n → Idx23K K)
    (h : ∀ e, z e ≤ 0 ∨ (z e = 1 ∧ ∃ i, e = c i)) : moveDeg z ≤ n := by
  have hpt : ∀ e : Idx23K K, (z e).toNat ≤ ∑ i : Fin n, if e = c i then 1 else 0 := by
    intro e
    rcases h e with h0 | ⟨h1, i, hi⟩
    · have : (z e).toNat = 0 := by omega
      rw [this]; exact Nat.zero_le _
    · have h2 := Finset.single_le_sum (f := fun i : Fin n => if e = c i then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [ite_eq_left hi] at h2
      rw [h1]; exact h2
  calc moveDeg z ≤ ∑ e : Idx23K K, ∑ i : Fin n, (if e = c i then 1 else 0) :=
        Finset.sum_le_sum fun e _ => hpt e
    _ = ∑ i : Fin n, ∑ e : Idx23K K, (if e = c i then 1 else 0) := Finset.sum_comm
    _ = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_ite_eq' Finset.univ (c i) fun _ => 1, ite_eq_left (Finset.mem_univ _)]
    _ = n := by simp

theorem moveDeg_basicMove23K_le {K : ℕ} (j₁ j₂ : Fin 3) (k₁ k₂ : Fin K) :
    moveDeg (basicMove23K j₁ j₂ k₁ k₂) ≤ 4 := by
  refine moveDeg_le_of_indicator23K 4
    ![(0, j₁, k₁), (0, j₂, k₂), (1, j₁, k₂), (1, j₂, k₁)] ?_
  rintro ⟨t, j, k⟩
  rcases fin2_cases23K t with rfl | rfl
  · rw [basicMove23K_zero]
    split_ifs with a b c d
    · exact Or.inr ⟨rfl, 0, by rw [a.1, a.2]; rfl⟩
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr ⟨rfl, 1, by rw [d.1, d.2]; rfl⟩
    · exact Or.inl (by decide)
  · rw [basicMove23K_one, basicMove23K_zero]
    split_ifs with a b c d
    · exact Or.inl (by decide)
    · exact Or.inr ⟨rfl, 2, by rw [b.1, b.2]; rfl⟩
    · exact Or.inr ⟨rfl, 3, by rw [c.1, c.2]; rfl⟩
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

theorem moveDeg_cycleMove23K_le {K : ℕ} (r₀ r₁ r₂ : Fin 3) (k₀ k₁ k₂ : Fin K) :
    moveDeg (cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂) ≤ 6 := by
  refine moveDeg_le_of_indicator23K 6
    ![(0, r₀, k₀), (0, r₁, k₁), (0, r₂, k₂), (1, r₀, k₁), (1, r₁, k₂), (1, r₂, k₀)] ?_
  rintro ⟨t, j, k⟩
  rcases fin2_cases23K t with rfl | rfl
  · rw [cycleMove23K_zero]
    split_ifs with a b c d e f
    · exact Or.inr ⟨rfl, 0, by rw [a.1, a.2]; rfl⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨rfl, 1, by rw [c.1, c.2]; rfl⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨rfl, 2, by rw [e.1, e.2]; rfl⟩
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  · rw [cycleMove23K_one, cycleMove23K_zero]
    split_ifs with a b c d e f
    · exact Or.inl (by decide)
    · exact Or.inr ⟨rfl, 3, by rw [b.1, b.2]; rfl⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨rfl, 4, by rw [d.1, d.2]; rfl⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨rfl, 5, by rw [f.1, f.2]; rfl⟩
    · exact Or.inl (by decide)

/-! ### Theorem 1 -/

/-- A sign-compatible move of the basis brings `u` strictly closer to `v`. -/
theorem compatible_step23K {K : ℕ} {M : Set (Idx23K K → ℤ)} {u v : Idx23K K → ℕ}
    (hF : SameFiber23K u v) {z : Idx23K K → ℤ} (hzM : z ∈ M) (hz : IsKernelMove23K z)
    (hc : ∀ e, z e = 0 ∨ (z e = 1 ∧ u e < v e) ∨ (z e = -1 ∧ v e < u e))
    (e₀ : Idx23K K) (he₀ : z e₀ ≠ 0) :
    ∃ u1 v1 : Idx23K K → ℕ, SameFiber23K u1 v1 ∧ Reachable M u u1 ∧ Reachable M v1 v ∧
      l1Dist u1 v1 < l1Dist u v := by
  obtain ⟨w, hw⟩ := exists_applyMove u z (fun e => by have := hc e; omega)
  refine ⟨w, v, (sameFiber23K_of_applyMove hz hw).symm.trans hF, Reachable.single_pos hzM hw,
    Reachable.refl v, ?_⟩
  refine Finset.sum_lt_sum (fun e _ => ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · have h1 := hc e
    have h2 := hw e
    omega
  · have h1 := hc e₀
    have h2 := hw e₀
    omega

theorem basic_step23K {K : ℕ} {u v : Idx23K K → ℕ} (hF : SameFiber23K u v)
    {j₁ j₂ : Fin 3} {k₁ k₂ : Fin K} (hj : j₁ ≠ j₂) (hk : k₁ ≠ k₂)
    (h11 : u (0, j₁, k₁) < v (0, j₁, k₁)) (h12 : v (0, j₁, k₂) < u (0, j₁, k₂))
    (h21 : v (0, j₂, k₁) < u (0, j₂, k₁)) (h22 : u (0, j₂, k₂) < v (0, j₂, k₂)) :
    ∃ u1 v1 : Idx23K K → ℕ, SameFiber23K u1 v1 ∧ Reachable (MinBasis23K K) u u1 ∧
      Reachable (MinBasis23K K) v1 v ∧ l1Dist u1 v1 < l1Dist u v := by
  refine compatible_step23K hF (z := basicMove23K j₁ j₂ k₁ k₂)
    (Or.inl ⟨j₁, j₂, k₁, k₂, hj, hk, rfl⟩) (basicMove23K_kernel hj hk) ?_ (0, j₁, k₁)
    (by simp [basicMove23K_zero])
  rintro ⟨t, j, k⟩
  have hjk := hF.1 j k
  have key : basicMove23K j₁ j₂ k₁ k₂ (0, j, k) = 0 ∨
      (basicMove23K j₁ j₂ k₁ k₂ (0, j, k) = 1 ∧ u (0, j, k) < v (0, j, k)) ∨
      (basicMove23K j₁ j₂ k₁ k₂ (0, j, k) = -1 ∧ v (0, j, k) < u (0, j, k)) := by
    rw [basicMove23K_zero]
    split_ifs with a b c d
    · exact Or.inr (Or.inl ⟨rfl, by rw [a.1, a.2]; exact h11⟩)
    · exact Or.inr (Or.inr ⟨rfl, by rw [b.1, b.2]; exact h12⟩)
    · exact Or.inr (Or.inr ⟨rfl, by rw [c.1, c.2]; exact h21⟩)
    · exact Or.inr (Or.inl ⟨rfl, by rw [d.1, d.2]; exact h22⟩)
    · exact Or.inl rfl
  rcases fin2_cases23K t with rfl | rfl
  · exact key
  · rw [basicMove23K_one]; omega

theorem cycle_step23K {K : ℕ} {u v : Idx23K K → ℕ} (hF : SameFiber23K u v)
    {r₀ r₁ r₂ : Fin 3} {k₀ k₁ k₂ : Fin K}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (g01 : k₀ ≠ k₁) (g02 : k₀ ≠ k₂) (g12 : k₁ ≠ k₂)
    (p0 : u (0, r₀, k₀) < v (0, r₀, k₀)) (n0 : v (0, r₀, k₁) < u (0, r₀, k₁))
    (p1 : u (0, r₁, k₁) < v (0, r₁, k₁)) (n1 : v (0, r₁, k₂) < u (0, r₁, k₂))
    (p2 : u (0, r₂, k₂) < v (0, r₂, k₂)) (n2 : v (0, r₂, k₀) < u (0, r₂, k₀)) :
    ∃ u1 v1 : Idx23K K → ℕ, SameFiber23K u1 v1 ∧ Reachable (MinBasis23K K) u u1 ∧
      Reachable (MinBasis23K K) v1 v ∧ l1Dist u1 v1 < l1Dist u v := by
  refine compatible_step23K hF (z := cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂)
    (Or.inr ⟨r₀, r₁, r₂, k₀, k₁, k₂, h01, h02, h12, g01, g02, g12, rfl⟩)
    (cycleMove23K_kernel h01 h02 h12 g01 g02 g12) ?_ (0, r₀, k₀) (by simp [cycleMove23K_zero])
  rintro ⟨t, j, k⟩
  have hjk := hF.1 j k
  have key : cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂ (0, j, k) = 0 ∨
      (cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂ (0, j, k) = 1 ∧ u (0, j, k) < v (0, j, k)) ∨
      (cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂ (0, j, k) = -1 ∧ v (0, j, k) < u (0, j, k)) := by
    rw [cycleMove23K_zero]
    split_ifs with a b c d e f
    · exact Or.inr (Or.inl ⟨rfl, by rw [a.1, a.2]; exact p0⟩)
    · exact Or.inr (Or.inr ⟨rfl, by rw [b.1, b.2]; exact n0⟩)
    · exact Or.inr (Or.inl ⟨rfl, by rw [c.1, c.2]; exact p1⟩)
    · exact Or.inr (Or.inr ⟨rfl, by rw [d.1, d.2]; exact n1⟩)
    · exact Or.inr (Or.inl ⟨rfl, by rw [e.1, e.2]; exact p2⟩)
    · exact Or.inr (Or.inr ⟨rfl, by rw [f.1, f.2]; exact n2⟩)
    · exact Or.inl rfl
  rcases fin2_cases23K t with rfl | rfl
  · exact key
  · rw [cycleMove23K_one]; omega

theorem exists_pos_cell23K {K : ℕ} {u v : Idx23K K → ℕ} (hF : SameFiber23K u v) (hne : u ≠ v) :
    ∃ (j : Fin 3) (k : Fin K), u (0, j, k) < v (0, j, k) := by
  by_contra hcon
  have hle : ∀ j k, v (0, j, k) ≤ u (0, j, k) :=
    fun j k => Nat.le_of_not_lt fun h => hcon ⟨j, k, h⟩
  have heq : ∀ j k, u (0, j, k) = v (0, j, k) := by
    intro j k
    rcases Nat.lt_or_ge (v (0, j, k)) (u (0, j, k)) with h | h
    · obtain ⟨k', hk'⟩ := exists_lt_of_sum_eq23K (f := fun k => v (0, j, k))
        (g := fun k => u (0, j, k)) (hF.2.1 0 j).symm h
      exact absurd ⟨j, k', hk'⟩ hcon
    · exact Nat.le_antisymm h (hle j k)
  apply hne
  funext ⟨t, j, k⟩
  have h0 := heq j k
  have h1 := hF.1 j k
  rcases fin2_cases23K t with rfl | rfl <;> omega

theorem l1_step23K {K : ℕ} (u v : Idx23K K → ℕ) (hF : SameFiber23K u v) (hne : u ≠ v) :
    ∃ u1 v1 : Idx23K K → ℕ, SameFiber23K u1 v1 ∧ Reachable (MinBasis23K K) u u1 ∧
      Reachable (MinBasis23K K) v1 v ∧ l1Dist u1 v1 < l1Dist u v := by
  have rowN : ∀ (j : Fin 3) (k : Fin K), u (0, j, k) < v (0, j, k) →
      ∃ k', v (0, j, k') < u (0, j, k') := fun j _ h =>
    exists_lt_of_sum_eq23K (f := fun k => u (0, j, k)) (g := fun k => v (0, j, k)) (hF.2.1 0 j) h
  have colN : ∀ (j : Fin 3) (k : Fin K), u (0, j, k) < v (0, j, k) →
      ∃ j', v (0, j', k) < u (0, j', k) := fun _ k h =>
    exists_lt_of_sum_eq23K (f := fun j => u (0, j, k)) (g := fun j => v (0, j, k)) (hF.2.2 0 k) h
  have colP : ∀ (j : Fin 3) (k : Fin K), v (0, j, k) < u (0, j, k) →
      ∃ j', u (0, j', k) < v (0, j', k) := fun _ k h =>
    exists_lt_of_sum_eq23K (f := fun j => v (0, j, k)) (g := fun j => u (0, j, k))
      (hF.2.2 0 k).symm h
  -- cells of opposite sign are distinct
  have dj : ∀ {j j' : Fin 3} {k : Fin K}, u (0, j, k) < v (0, j, k) →
      v (0, j', k) < u (0, j', k) → j ≠ j' := by
    rintro j j' k h h' rfl; omega
  have dk : ∀ {j : Fin 3} {k k' : Fin K}, u (0, j, k) < v (0, j, k) →
      v (0, j, k') < u (0, j, k') → k ≠ k' := by
    rintro j k k' h h' rfl; omega
  obtain ⟨r1, k0, p10⟩ := exists_pos_cell23K hF hne
  obtain ⟨r2, n20⟩ := colN r1 k0 p10
  obtain ⟨k1, n11⟩ := rowN r1 k0 p10
  obtain ⟨r3, p31⟩ := colP r1 k1 n11
  have h12 := dj p10 n20
  have g01 := dk p10 n11
  have h31 := dj p31 n11
  by_cases h32 : r3 = r2
  · subst h32
    exact basic_step23K hF h12 g01 p10 n11 n20 p31
  · obtain ⟨k2, n32⟩ := rowN r3 k1 p31
    obtain ⟨r4, p42⟩ := colP r3 k2 n32
    have g12 := dk p31 n32
    have h43 := dj p42 n32
    rcases fin3_other23K r1 r2 r3 r4 h12 h31.symm (Ne.symm h32) h43 with rfl | rfl
    · exact basic_step23K hF h31 g12 p31 n32 n11 p42
    · have g20 := dk p42 n20
      exact cycle_step23K hF h31.symm h12 h32 g01 g20.symm g12 p10 n11 p31 n32 p42 n20

theorem stratified_2x3xK_minimal_basis_connected_proof (K : ℕ) :
    IsMarkovBasis23K K (MinBasis23K K) ∧
    (∀ z ∈ MinBasis23K K, moveDeg z ≤ 6) := by
  refine ⟨⟨minBasis23K_kernel, reachable_of_l1_step l1_step23K⟩, ?_⟩
  rintro z (⟨j₁, j₂, k₁, k₂, _, _, rfl⟩ | ⟨r₀, r₁, r₂, k₀, k₁, k₂, _, _, _, _, _, _, rfl⟩)
  · exact (moveDeg_basicMove23K_le j₁ j₂ k₁ k₂).trans (by decide)
  · exact moveDeg_cycleMove23K_le r₀ r₁ r₂ k₀ k₁ k₂

/-! ### Theorem 2 -/

/-- First table of the two-element fiber. -/
def hexU23K {K : ℕ} (a : Fin 3 → Fin K) : Idx23K K → ℕ :=
  fun ⟨t, j, k⟩ => if k = a (if t = 0 then j else j + 1) then 1 else 0

/-- Second table of the two-element fiber (slices swapped). -/
def hexV23K {K : ℕ} (a : Fin 3 → Fin K) : Idx23K K → ℕ :=
  fun ⟨t, j, k⟩ => if k = a (if t = 0 then j + 1 else j) then 1 else 0

theorem hexU23K_zero {K : ℕ} (a : Fin 3 → Fin K) (j : Fin 3) (k : Fin K) :
    hexU23K a (0, j, k) = if k = a j then 1 else 0 := rfl
theorem hexU23K_one {K : ℕ} (a : Fin 3 → Fin K) (j : Fin 3) (k : Fin K) :
    hexU23K a (1, j, k) = if k = a (j + 1) then 1 else 0 := rfl
theorem hexV23K_zero {K : ℕ} (a : Fin 3 → Fin K) (j : Fin 3) (k : Fin K) :
    hexV23K a (0, j, k) = if k = a (j + 1) then 1 else 0 := rfl
theorem hexV23K_one {K : ℕ} (a : Fin 3 → Fin K) (j : Fin 3) (k : Fin K) :
    hexV23K a (1, j, k) = if k = a j then 1 else 0 := rfl

theorem hex_sameFiber23K {K : ℕ} (a : Fin 3 → Fin K) :
    SameFiber23K (hexU23K a) (hexV23K a) := by
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (1 : Fin 3) + 1 = 2 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  refine ⟨fun j k => ?_, fun t j => ?_, fun t k => ?_⟩
  · rw [hexU23K_zero, hexU23K_one, hexV23K_zero, hexV23K_one, Nat.add_comm]
  · rcases fin2_cases23K t with rfl | rfl
    · simp [hexU23K_zero, hexV23K_zero]
    · simp [hexU23K_one, hexV23K_one]
  · rcases fin2_cases23K t with rfl | rfl
    · simp only [Fin.sum_univ_three, hexU23K_zero, hexV23K_zero, e1, e2, e3]; omega
    · simp only [Fin.sum_univ_three, hexU23K_one, hexV23K_one, e1, e2, e3]; omega

theorem add_one_ne23K : ∀ j : Fin 3, j ≠ j + 1 := by decide

theorem hex_moveDeg23K {K : ℕ} {a : Fin 3 → Fin K} (ha : ∀ i j, a i = a j → i = j) :
    moveDeg (fun e => (hexV23K a e : ℤ) - (hexU23K a e : ℤ)) = 6 := by
  have hpt : ∀ e : Idx23K K, ((hexV23K a e : ℤ) - (hexU23K a e : ℤ)).toNat = hexV23K a e := by
    rintro ⟨t, j, k⟩
    have hd : ¬ (k = a j ∧ k = a (j + 1)) := fun h =>
      add_one_ne23K j (ha _ _ (h.1.symm.trans h.2))
    rcases fin2_cases23K t with rfl | rfl
    · rw [hexU23K_zero, hexV23K_zero]; split_ifs <;> first | rfl | exact absurd ⟨‹_›, ‹_›⟩ hd
    · rw [hexU23K_one, hexV23K_one]; split_ifs <;> first | rfl | exact absurd ⟨‹_›, ‹_›⟩ hd
  unfold moveDeg
  rw [Finset.sum_congr rfl fun e _ => hpt e, Fintype.sum_prod_type]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, hexV23K_zero, hexV23K_one]

theorem hex_fiber23K {K : ℕ} {a : Fin 3 → Fin K} (ha : ∀ i j, a i = a j → i = j)
    (w : Idx23K K → ℕ) (hF : SameFiber23K (hexU23K a) w) :
    w = hexU23K a ∨ w = hexV23K a := by
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (1 : Fin 3) + 1 = 2 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have hoff : ∀ j k, k ≠ a j → k ≠ a (j + 1) → w (0, j, k) = 0 ∧ w (1, j, k) = 0 := by
    intro j k h1 h2
    have h := hF.1 j k
    rw [hexU23K_zero, hexU23K_one, ite_eq_right h1, ite_eq_right h2] at h
    omega
  have hna : ∀ j, a j ≠ a (j + 1) := fun j h => add_one_ne23K j (ha _ _ h)
  have hrow : ∀ j, w (0, j, a j) + w (0, j, a (j + 1)) = 1 := by
    intro j
    have h := hF.2.1 0 j
    have hl : ∑ k : Fin K, hexU23K a (0, j, k) = 1 := by simp [hexU23K_zero]
    rw [hl] at h
    have hs : ∑ k ∈ ({a j, a (j + 1)} : Finset (Fin K)), w (0, j, k) =
        ∑ k : Fin K, w (0, j, k) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact (hoff j k hk.1 hk.2).1
    rw [Finset.sum_pair (hna j)] at hs
    omega
  have hs1 : ∀ j, w (0, j, a j) + w (1, j, a j) = 1 := by
    intro j
    have h := hF.1 j (a j)
    rw [hexU23K_zero, hexU23K_one, ite_eq_left rfl, ite_eq_right (hna j)] at h
    omega
  have hs2 : ∀ j, w (0, j, a (j + 1)) + w (1, j, a (j + 1)) = 1 := by
    intro j
    have h := hF.1 j (a (j + 1))
    rw [hexU23K_zero, hexU23K_one, ite_eq_left rfl, ite_eq_right (hna j).symm] at h
    omega
  have n01 : a 0 ≠ a 1 := hna 0
  have n12 : a 1 ≠ a 2 := hna 1
  have n20 : a 2 ≠ a 0 := hna 2
  have c0 := hF.2.2 0 (a 0)
  have c1 := hF.2.2 0 (a 1)
  have c2 := hF.2.2 0 (a 2)
  have z1 := (hoff 1 (a 0) n01 n20.symm).1
  have z2 := (hoff 2 (a 1) n12 n01.symm).1
  have z0 := (hoff 0 (a 2) n20 n12.symm).1
  simp only [Fin.sum_univ_three, hexU23K_zero, ite_true, ite_eq_right n01, ite_eq_right n12, ite_eq_right n20,
    ite_eq_right n01.symm, ite_eq_right n12.symm, ite_eq_right n20.symm] at c0 c1 c2
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  rw [e1] at r0
  rw [e2] at r1
  rw [e3] at r2
  -- all diagonal cells agree
  have hall : ∀ j : Fin 3, w (0, j, a j) = w (0, 0, a 0) := by
    intro j
    have hj : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases hj j with rfl | rfl | rfl <;> omega
  have hcase : w (0, 0, a 0) = 1 ∨ w (0, 0, a 0) = 0 := by omega
  rcases hcase with hx | hx
  · left
    funext ⟨t, j, k⟩
    have q1 := hall j
    have q2 := hrow j
    have q3 := hs1 j
    have q4 := hs2 j
    by_cases b1 : k = a j
    · subst b1
      rcases fin2_cases23K t with rfl | rfl
      · rw [hexU23K_zero, ite_eq_left rfl]; omega
      · rw [hexU23K_one, ite_eq_right (hna j)]; omega
    · by_cases b2 : k = a (j + 1)
      · subst b2
        rcases fin2_cases23K t with rfl | rfl
        · rw [hexU23K_zero, ite_eq_right b1]; omega
        · rw [hexU23K_one, ite_eq_left rfl]; omega
      · have q := hoff j k b1 b2
        rcases fin2_cases23K t with rfl | rfl
        · rw [hexU23K_zero, ite_eq_right b1]; exact q.1
        · rw [hexU23K_one, ite_eq_right b2]; exact q.2
  · right
    funext ⟨t, j, k⟩
    have q1 := hall j
    have q2 := hrow j
    have q3 := hs1 j
    have q4 := hs2 j
    by_cases b1 : k = a j
    · subst b1
      rcases fin2_cases23K t with rfl | rfl
      · rw [hexV23K_zero, ite_eq_right (hna j)]; omega
      · rw [hexV23K_one, ite_eq_left rfl]; omega
    · by_cases b2 : k = a (j + 1)
      · subst b2
        rcases fin2_cases23K t with rfl | rfl
        · rw [hexV23K_zero, ite_eq_left rfl]; omega
        · rw [hexV23K_one, ite_eq_right b1]; omega
      · have q := hoff j k b1 b2
        rcases fin2_cases23K t with rfl | rfl
        · rw [hexV23K_zero, ite_eq_right b2]; exact q.1
        · rw [hexV23K_one, ite_eq_right b1]; exact q.2

theorem stratified_2x3xK_deg4_disconnected_proof (K : ℕ) (hK : 3 ≤ K) :
    ∀ M : Set (Idx23K K → ℤ),
      (∀ z ∈ M, IsKernelMove23K z ∧ moveDeg z < 6) →
      ∃ u v : Idx23K K → ℕ, SameFiber23K u v ∧ ¬ Reachable M u v := by
  intro M hM
  let a : Fin 3 → Fin K := Fin.castLE hK
  have ha : ∀ i j, a i = a j → i = j := fun i j h => Fin.castLE_injective hK h
  refine ⟨hexU23K a, hexV23K a, hex_sameFiber23K a, ?_⟩
  refine not_reachable_of_size_two_fiber (P := SameFiber23K (hexU23K a)) (K := IsKernelMove23K)
    ?_ (fun z hz w hw => sameFiber23K_of_step hz hw) ?_ (hex_fiber23K ha) ?_
  · intro h
    have h0 := congrFun h (0, 0, a 0)
    rw [hexU23K_zero, hexV23K_zero, ite_eq_left rfl,
      ite_eq_right fun h => add_one_ne23K 0 (ha _ _ h)] at h0
    exact absurd h0 (by decide)
  · intro z hz
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun j _ => hz.2.1 t j
  · rw [hex_moveDeg23K ha]
    exact hM

/-! ### Theorem 3 -/

/-- Factor a degree-6 step through the off-support cell `(r₁, k₀)`. -/
theorem cycle_factor_aux23K {K : ℕ} {u w : Idx23K K → ℕ}
    {r₀ r₁ r₂ : Fin 3} {k₀ k₁ k₂ : Fin K}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (g01 : k₀ ≠ k₁) (g02 : k₀ ≠ k₂) (g12 : k₁ ≠ k₂)
    (hstep : applyMove u (cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂) w)
    (hpos : 1 ≤ u (0, r₁, k₀) + u (1, r₁, k₀)) :
    Reachable (Deg4Moves23K K) u w := by
  have hadd := cycleMove23K_eq_add h01 h02 h12 g01 g02 g12
  have hm1 : basicMove23K r₀ r₁ k₀ k₁ ∈ Deg4Moves23K K := ⟨r₀, r₁, k₀, k₁, h01, g01, rfl⟩
  have hm2 : basicMove23K r₁ r₂ k₀ k₂ ∈ Deg4Moves23K K := ⟨r₁, r₂, k₀, k₂, h12, g02, rfl⟩
  -- values at the cells the cycle decreases
  have s1 := hstep (0, r₀, k₁)
  have s2 := hstep (0, r₁, k₂)
  have s3 := hstep (0, r₂, k₀)
  have s4 := hstep (1, r₀, k₀)
  have s5 := hstep (1, r₁, k₁)
  have s6 := hstep (1, r₂, k₂)
  simp only [cycleMove23K_one, cycleMove23K_zero, h01, h02, h12, g01, g02, g12, h01.symm,
    h02.symm, h12.symm, g01.symm, g02.symm, g12.symm, and_true, and_false,
    ite_true, ite_false] at s1 s2 s3 s4 s5 s6
  rcases Nat.lt_or_ge 0 (u (0, r₁, k₀)) with h | h
  · obtain ⟨m, hm⟩ := exists_applyMove u (basicMove23K r₀ r₁ k₀ k₁) (by
      rintro ⟨t, j, k⟩
      rcases fin2_cases23K t with rfl | rfl
      · rw [basicMove23K_zero]
        split_ifs with a b c d
        · omega
        · rw [b.1, b.2]; omega
        · rw [c.1, c.2]; omega
        · omega
        · omega
      · rw [basicMove23K_one, basicMove23K_zero]
        split_ifs with a b c d
        · rw [a.1, a.2]; omega
        · omega
        · omega
        · rw [d.1, d.2]; omega
        · omega)
    refine Reachable.step_pos hm1 hm (Reachable.single_pos hm2 fun e => ?_)
    have q1 := hstep e
    have q2 := hm e
    have q3 := hadd e
    omega
  · obtain ⟨m, hm⟩ := exists_applyMove u (basicMove23K r₁ r₂ k₀ k₂) (by
      rintro ⟨t, j, k⟩
      rcases fin2_cases23K t with rfl | rfl
      · rw [basicMove23K_zero]
        split_ifs with a b c d
        · omega
        · rw [b.1, b.2]; omega
        · rw [c.1, c.2]; omega
        · omega
        · omega
      · rw [basicMove23K_one, basicMove23K_zero]
        split_ifs with a b c d
        · rw [a.1, a.2]; omega
        · omega
        · omega
        · rw [d.1, d.2]; omega
        · omega)
    refine Reachable.step_pos hm2 hm (Reachable.single_pos hm1 fun e => ?_)
    have q1 := hstep e
    have q2 := hm e
    have q3 := hadd e
    omega

theorem cycle_factor23K {K : ℕ} {u w : Idx23K K → ℕ} (hT : NoZeroTransversal23K u)
    {r₀ r₁ r₂ : Fin 3} {k₀ k₁ k₂ : Fin K}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (g01 : k₀ ≠ k₁) (g02 : k₀ ≠ k₂) (g12 : k₁ ≠ k₂)
    (hstep : applyMove u (cycleMove23K r₀ r₁ r₂ k₀ k₁ k₂) w) :
    Reachable (Deg4Moves23K K) u w := by
  rcases hT r₂ r₀ r₁ k₁ k₂ k₀ h02.symm h12.symm h01 g12 g01.symm g02.symm with h | h | h
  · rw [cycleMove23K_rotate h01 h02 h12] at hstep
    exact cycle_factor_aux23K h12 h01.symm h02.symm g12 g01.symm g02.symm hstep h
  · rw [cycleMove23K_rotate h01 h02 h12, cycleMove23K_rotate h12 h01.symm h02.symm] at hstep
    exact cycle_factor_aux23K h02.symm h12.symm h01 g02.symm g12.symm g01 hstep h
  · exact cycle_factor_aux23K h01 h02 h12 g01 g02 g12 hstep h

theorem NoZeroTransversal23K.of_sameFiber {K : ℕ} {u w : Idx23K K → ℕ}
    (hT : NoZeroTransversal23K u) (hF : SameFiber23K u w) : NoZeroTransversal23K w := by
  intro r₀ r₁ r₂ k₀ k₁ k₂ h01 h02 h12 g01 g02 g12
  rw [← hF.1 r₀ k₀, ← hF.1 r₁ k₁, ← hF.1 r₂ k₂]
  exact hT r₀ r₁ r₂ k₀ k₁ k₂ h01 h02 h12 g01 g02 g12

theorem reachable_deg4_of_minBasis23K {K : ℕ} {u v : Idx23K K → ℕ}
    (h : Reachable (MinBasis23K K) u v) (hT : NoZeroTransversal23K u) :
    Reachable (Deg4Moves23K K) u v := by
  induction h with
  | refl _ => exact Reachable.refl _
  | step hz hstep _ ih =>
    have hTw := hT.of_sameFiber (sameFiber23K_of_step (minBasis23K_kernel _ hz) hstep)
    refine Reachable.trans ?_ (ih hTw)
    rcases hz with hz | ⟨r₀, r₁, r₂, k₀, k₁, k₂, h01, h02, h12, g01, g02, g12, rfl⟩
    · exact Reachable.step hz hstep (Reachable.refl _)
    · rcases hstep with hs | hs
      · exact cycle_factor23K hT h01 h02 h12 g01 g02 g12 hs
      · exact (cycle_factor23K hTw h01 h02 h12 g01 g02 g12 (applyMove_neg_symm hs)).symm

theorem stratified_2x3xK_positive_margin_threshold_proof (K : ℕ) :
    (∀ u v : Idx23K K → ℕ, SameFiber23K u v → NoZeroTransversal23K u →
      Reachable (Deg4Moves23K K) u v) ∧
    (∀ u v : Idx23K K → ℕ, SameFiber23K u v → PositiveJKMargin23K u →
      Reachable (Deg4Moves23K K) u v) := by
  have main : ∀ u v : Idx23K K → ℕ, SameFiber23K u v → NoZeroTransversal23K u →
      Reachable (Deg4Moves23K K) u v := fun u v hF hT =>
    reachable_deg4_of_minBasis23K
      ((stratified_2x3xK_minimal_basis_connected_proof K).1.2 u v hF) hT
  exact ⟨main, fun u v hF hP => main u v hF
    fun r₀ _ _ k₀ _ _ _ _ _ _ _ _ => Or.inl (hP r₀ k₀)⟩

end MarkovClinical
