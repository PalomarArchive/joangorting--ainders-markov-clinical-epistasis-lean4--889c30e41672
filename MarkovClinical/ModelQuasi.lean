/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MarkovClinical.Core

/-!
# MarkovClinical.ModelQuasi

Model 3: `n × n` quasi-independence with structural diagonal zeros.
Degree-optimal Markov-basis connectivity for every `n`, exact Markov degree `3` for `n ≥ 3`, and
the sharp positive-row-margin threshold for degree-2 connectivity at `n = 4`.
-/

@[expose] public section

namespace MarkovClinical

open scoped BigOperators

/-! ### Cell indicators -/

/-- Indicator table of the single cell `(a, b)`. -/
def quasiInd {n : ℕ} (a b : Fin n) : IdxNN n → ℕ :=
  fun e => if e = (a, b) then 1 else 0

theorem quasiInd_self {n : ℕ} (a b : Fin n) : quasiInd a b (a, b) = 1 := by
  simp [quasiInd]

theorem quasiInd_of_ne {n : ℕ} {a b : Fin n} {e : IdxNN n} (h : e ≠ (a, b)) :
    quasiInd a b e = 0 := by
  simp [quasiInd, h]

theorem quasiInd_eq_one {n : ℕ} {a b : Fin n} {e : IdxNN n} (h : quasiInd a b e = 1) :
    e = (a, b) := by
  by_contra hne
  rw [quasiInd_of_ne hne] at h
  omega

theorem quasiInd_le {n : ℕ} (a b : Fin n) (e : IdxNN n) : quasiInd a b e ≤ 1 := by
  unfold quasiInd; split_ifs <;> omega

theorem quasiInd_disj {n : ℕ} {a b c d : Fin n} (h : a ≠ c ∨ b ≠ d) (e : IdxNN n) :
    quasiInd a b e + quasiInd c d e ≤ 1 := by
  by_cases h1 : e = (a, b)
  · have h2 : e ≠ (c, d) := by
      rw [h1]; intro h3
      rw [Prod.mk.injEq] at h3
      rcases h with h | h
      · exact h h3.1
      · exact h h3.2
    rw [quasiInd_of_ne h2]
    exact quasiInd_le a b e
  · rw [quasiInd_of_ne h1]
    have := quasiInd_le c d e
    omega

theorem quasiInd_row {n : ℕ} (a b i : Fin n) :
    ∑ j : Fin n, quasiInd a b (i, j) = if i = a then 1 else 0 := by
  by_cases h : i = a <;> simp [quasiInd, h]

theorem quasiInd_col {n : ℕ} (a b j : Fin n) :
    ∑ i : Fin n, quasiInd a b (i, j) = if j = b then 1 else 0 := by
  by_cases h : j = b <;> simp [quasiInd, h]

theorem quasiInd_sum {n : ℕ} (a b : Fin n) : ∑ e : IdxNN n, quasiInd a b e = 1 := by
  simp [quasiInd]

theorem basicMoveQuasi_eq {n : ℕ} {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (e : IdxNN n) :
    basicMoveQuasi i₁ i₂ j₁ j₂ e =
      (quasiInd i₁ j₁ e : ℤ) - quasiInd i₁ j₂ e - quasiInd i₂ j₁ e + quasiInd i₂ j₂ e := by
  obtain ⟨i, j⟩ := e
  simp only [basicMoveQuasi, quasiInd, Prod.mk.injEq]
  by_cases h1 : i = i₁
  · subst h1
    by_cases h2 : j = j₁
    · subst h2; simp [hi, hj]
    · by_cases h3 : j = j₂ <;> simp [hi, hj.symm, h2, h3]
  · by_cases h2 : i = i₂
    · subst h2
      by_cases h3 : j = j₁
      · subst h3; simp [h1, hj]
      · by_cases h4 : j = j₂ <;> simp [h1, hj.symm, h3, h4]
    · simp [h1, h2]

theorem cycleMoveQuasi_eq {n : ℕ} {r₀ r₁ r₂ c₀ c₁ c₂ : Fin n}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (k01 : c₀ ≠ c₁) (k02 : c₀ ≠ c₂) (k12 : c₁ ≠ c₂) (e : IdxNN n) :
    cycleMoveQuasi r₀ r₁ r₂ c₀ c₁ c₂ e =
      (quasiInd r₀ c₀ e : ℤ) - quasiInd r₀ c₁ e + quasiInd r₁ c₁ e - quasiInd r₁ c₂ e
        + quasiInd r₂ c₂ e - quasiInd r₂ c₀ e := by
  obtain ⟨i, j⟩ := e
  simp only [cycleMoveQuasi, quasiInd, Prod.mk.injEq]
  by_cases h1 : i = r₀
  · subst h1
    by_cases h2 : j = c₀
    · subst h2; simp [h01, h02, k01]
    · by_cases h3 : j = c₁ <;> simp [h01, h02, k01.symm, h2, h3]
  · by_cases h2 : i = r₁
    · subst h2
      by_cases h3 : j = c₁
      · subst h3; simp [h1, h12, k12]
      · by_cases h4 : j = c₂ <;> simp [h1, h12, k12.symm, h3, h4]
    · by_cases h3 : i = r₂
      · subst h3
        by_cases h4 : j = c₂
        · subst h4; simp [h1, h2, k02.symm]
        · by_cases h5 : j = c₀ <;> simp [h1, h2, k02, h4, h5]
      · simp [h1, h2, h3]

/-! ### Kernel and degree facts -/

theorem basicMoveQuasi_kernel {n : ℕ} {z : IdxNN n → ℤ} (hz : z ∈ Deg2MovesQuasi n) :
    IsKernelMoveQuasi z ∧ moveDeg z ≤ 2 := by
  obtain ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22, rfl⟩ := hz
  have hd : ∀ {a b : Fin n}, a ≠ b → ∀ i : Fin n, quasiInd a b (i, i) = 0 := by
    intro a b hab i
    apply quasiInd_of_ne
    intro h
    rw [Prod.mk.injEq] at h
    exact hab (h.1.symm.trans h.2)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [basicMoveQuasi_eq hi hj, hd h11, hd h12, hd h21, hd h22]
    simp
  · intro i
    simp only [basicMoveQuasi_eq hi hj, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← sum_natCast, quasiInd_row]
    omega
  · intro j
    simp only [basicMoveQuasi_eq hi hj, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← sum_natCast, quasiInd_col]
    omega
  · calc moveDeg (basicMoveQuasi i₁ i₂ j₁ j₂)
        ≤ ∑ e : IdxNN n, (quasiInd i₁ j₁ e + quasiInd i₂ j₂ e) := by
          apply Finset.sum_le_sum
          intro e _
          rw [basicMoveQuasi_eq hi hj]
          omega
      _ = 2 := by rw [Finset.sum_add_distrib, quasiInd_sum, quasiInd_sum]

theorem cycleMoveQuasi_kernel {n : ℕ} {z : IdxNN n → ℤ} (hz : z ∈ Deg3MovesQuasi n) :
    IsKernelMoveQuasi z ∧ moveDeg z ≤ 3 := by
  obtain ⟨r₀, r₁, r₂, c₀, c₁, c₂, h01, h02, h12, k01, k02, k12,
    d1, d2, d3, d4, d5, d6, rfl⟩ := hz
  have hd : ∀ {a b : Fin n}, a ≠ b → ∀ i : Fin n, quasiInd a b (i, i) = 0 := by
    intro a b hab i
    apply quasiInd_of_ne
    intro h
    rw [Prod.mk.injEq] at h
    exact hab (h.1.symm.trans h.2)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [cycleMoveQuasi_eq h01 h02 h12 k01 k02 k12, hd d1, hd d2, hd d3, hd d4, hd d5, hd d6]
    simp
  · intro i
    simp only [cycleMoveQuasi_eq h01 h02 h12 k01 k02 k12, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← sum_natCast, quasiInd_row]
    omega
  · intro j
    simp only [cycleMoveQuasi_eq h01 h02 h12 k01 k02 k12, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← sum_natCast, quasiInd_col]
    omega
  · calc moveDeg (cycleMoveQuasi r₀ r₁ r₂ c₀ c₁ c₂)
        ≤ ∑ e : IdxNN n, (quasiInd r₀ c₀ e + quasiInd r₁ c₁ e + quasiInd r₂ c₂ e) := by
          apply Finset.sum_le_sum
          intro e _
          rw [cycleMoveQuasi_eq h01 h02 h12 k01 k02 k12]
          omega
      _ = 3 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, quasiInd_sum, quasiInd_sum,
            quasiInd_sum]

theorem minBasisQuasi_kernel {n : ℕ} {z : IdxNN n → ℤ} (hz : z ∈ MinBasisQuasi n) :
    IsKernelMoveQuasi z ∧ moveDeg z ≤ 3 := by
  rcases hz with hz | hz
  · have h := basicMoveQuasi_kernel hz
    exact ⟨h.1, by omega⟩
  · exact cycleMoveQuasi_kernel hz

theorem quasi_kernel_pres {n : ℕ} {z : IdxNN n → ℤ} (hz : IsKernelMoveQuasi z)
    {u w : IdxNN n → ℕ} (h : applyMove u z w ∨ applyMove u (fun e => -z e) w)
    (hu : ValidQuasi u) : ValidQuasi w ∧ SameFiberQuasi u w := by
  have key : ∀ {z : IdxNN n → ℤ}, IsKernelMoveQuasi z → applyMove u z w →
      ValidQuasi w ∧ SameFiberQuasi u w := by
    intro z hz h
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have h1 := h (i, i)
      rw [hz.1 i, hu i] at h1
      omega
    · intro i
      have h1 : ((∑ j : Fin n, w (i, j) : ℕ) : ℤ) = ((∑ j : Fin n, u (i, j) : ℕ) : ℤ) := by
        rw [sum_natCast, sum_natCast, Finset.sum_congr rfl (fun j _ => h (i, j)),
          Finset.sum_add_distrib, hz.2.1 i, add_zero]
      omega
    · intro j
      have h1 : ((∑ i : Fin n, w (i, j) : ℕ) : ℤ) = ((∑ i : Fin n, u (i, j) : ℕ) : ℤ) := by
        rw [sum_natCast, sum_natCast, Finset.sum_congr rfl (fun i _ => h (i, j)),
          Finset.sum_add_distrib, hz.2.2 j, add_zero]
      omega
  rcases h with h | h
  · exact key hz h
  · refine key ⟨?_, ?_, ?_⟩ h
    · intro i; simp [hz.1 i]
    · intro i; simp [hz.2.1 i]
    · intro j; simp [hz.2.2 j]

/-! ### Connectivity under the degree-optimal basis -/

theorem basicMoveQuasi_apply {n : ℕ} {u : IdxNN n → ℕ} {i₁ i₂ j₁ j₂ : Fin n}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) (h1 : 1 ≤ u (i₁, j₂)) (h2 : 1 ≤ u (i₂, j₁)) :
    ∃ w, applyMove u (basicMoveQuasi i₁ i₂ j₁ j₂) w := by
  apply exists_applyMove
  intro e
  rw [basicMoveQuasi_eq hi hj]
  have a1 := quasiInd_disj (Or.inl hi : i₁ ≠ i₂ ∨ j₂ ≠ j₁) e
  have a2 : quasiInd i₁ j₂ e = 1 → 1 ≤ u e := fun h => by rw [quasiInd_eq_one h]; exact h1
  have a3 : quasiInd i₂ j₁ e = 1 → 1 ≤ u e := fun h => by rw [quasiInd_eq_one h]; exact h2
  omega

theorem basicMoveQuasi_l1 {n : ℕ} {u v : IdxNN n → ℕ} {i₁ i₂ j₁ j₂ : Fin n}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (h1 : v (i₁, j₂) < u (i₁, j₂)) (h2 : v (i₂, j₁) < u (i₂, j₁))
    (h3 : u (i₁, j₁) < v (i₁, j₁)) :
    ∃ w, applyMove u (basicMoveQuasi i₁ i₂ j₁ j₂) w ∧ l1Dist w v < l1Dist u v := by
  obtain ⟨w, hw⟩ := basicMoveQuasi_apply (u := u) hi hj (by omega) (by omega)
  refine ⟨w, hw, ?_⟩
  have hsum : ∑ e : IdxNN n, (Int.natAbs ((v e : ℤ) - (w e : ℤ)) + quasiInd i₁ j₂ e
        + quasiInd i₂ j₁ e + quasiInd i₁ j₁ e)
      ≤ ∑ e : IdxNN n, (Int.natAbs ((v e : ℤ) - (u e : ℤ)) + quasiInd i₂ j₂ e) := by
    apply Finset.sum_le_sum
    intro e _
    have he := hw e
    rw [basicMoveQuasi_eq hi hj] at he
    have a1 := quasiInd_disj (Or.inl hi : i₁ ≠ i₂ ∨ j₂ ≠ j₁) e
    have a2 := quasiInd_disj (Or.inr hj : i₁ ≠ i₁ ∨ j₁ ≠ j₂) e
    have a3 := quasiInd_disj (Or.inl hi : i₁ ≠ i₂ ∨ j₁ ≠ j₁) e
    have a4 := quasiInd_disj (Or.inl hi : i₁ ≠ i₂ ∨ j₁ ≠ j₂) e
    have a5 := quasiInd_disj (Or.inl hi : i₁ ≠ i₂ ∨ j₂ ≠ j₂) e
    have a6 := quasiInd_disj (Or.inr hj : i₂ ≠ i₂ ∨ j₁ ≠ j₂) e
    have b1 : quasiInd i₁ j₂ e = 1 → v e < u e := fun h => by rw [quasiInd_eq_one h]; exact h1
    have b2 : quasiInd i₂ j₁ e = 1 → v e < u e := fun h => by rw [quasiInd_eq_one h]; exact h2
    have b3 : quasiInd i₁ j₁ e = 1 → u e < v e := fun h => by rw [quasiInd_eq_one h]; exact h3
    omega
  simp only [Finset.sum_add_distrib, quasiInd_sum] at hsum
  unfold l1Dist
  omega

theorem cycleMoveQuasi_l1 {n : ℕ} {u v : IdxNN n → ℕ} {r₀ r₁ r₂ c₀ c₁ c₂ : Fin n}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (k01 : c₀ ≠ c₁) (k02 : c₀ ≠ c₂) (k12 : c₁ ≠ c₂)
    (h1 : v (r₀, c₁) < u (r₀, c₁)) (h2 : v (r₁, c₂) < u (r₁, c₂))
    (h3 : v (r₂, c₀) < u (r₂, c₀)) :
    ∃ w, applyMove u (cycleMoveQuasi r₀ r₁ r₂ c₀ c₁ c₂) w ∧
      (u (r₀, c₀) < v (r₀, c₀) → l1Dist w v < l1Dist u v) := by
  have a1 := quasiInd_disj (Or.inl h01 : r₀ ≠ r₁ ∨ c₁ ≠ c₂)
  have a2 := quasiInd_disj (Or.inl h02 : r₀ ≠ r₂ ∨ c₁ ≠ c₀)
  have a3 := quasiInd_disj (Or.inl h12 : r₁ ≠ r₂ ∨ c₂ ≠ c₀)
  have b1 : ∀ e, quasiInd r₀ c₁ e = 1 → v e < u e :=
    fun e h => by rw [quasiInd_eq_one h]; exact h1
  have b2 : ∀ e, quasiInd r₁ c₂ e = 1 → v e < u e :=
    fun e h => by rw [quasiInd_eq_one h]; exact h2
  have b3 : ∀ e, quasiInd r₂ c₀ e = 1 → v e < u e :=
    fun e h => by rw [quasiInd_eq_one h]; exact h3
  obtain ⟨w, hw⟩ := exists_applyMove u (cycleMoveQuasi r₀ r₁ r₂ c₀ c₁ c₂) (by
    intro e
    rw [cycleMoveQuasi_eq h01 h02 h12 k01 k02 k12]
    have := a1 e; have := a2 e; have := a3 e; have := b1 e; have := b2 e; have := b3 e
    omega)
  refine ⟨w, hw, fun h4 => ?_⟩
  have hsum : ∑ e : IdxNN n, (Int.natAbs ((v e : ℤ) - (w e : ℤ)) + quasiInd r₀ c₁ e
        + quasiInd r₁ c₂ e + quasiInd r₂ c₀ e + quasiInd r₀ c₀ e)
      ≤ ∑ e : IdxNN n, (Int.natAbs ((v e : ℤ) - (u e : ℤ)) + quasiInd r₁ c₁ e
        + quasiInd r₂ c₂ e) := by
    apply Finset.sum_le_sum
    intro e _
    have he := hw e
    rw [cycleMoveQuasi_eq h01 h02 h12 k01 k02 k12] at he
    have := a1 e; have := a2 e; have := a3 e; have := b1 e; have := b2 e; have := b3 e
    have b4 : quasiInd r₀ c₀ e = 1 → u e < v e := fun h => by rw [quasiInd_eq_one h]; exact h4
    have := quasiInd_le r₀ c₀ e
    have := quasiInd_le r₁ c₁ e
    have := quasiInd_le r₂ c₂ e
    have := quasiInd_disj (Or.inl h01 : r₀ ≠ r₁ ∨ c₀ ≠ c₁) e
    have := quasiInd_disj (Or.inl h02 : r₀ ≠ r₂ ∨ c₀ ≠ c₂) e
    have := quasiInd_disj (Or.inl h12 : r₁ ≠ r₂ ∨ c₁ ≠ c₂) e
    omega
  simp only [Finset.sum_add_distrib, quasiInd_sum] at hsum
  unfold l1Dist
  omega

/-- If two finite sums agree and `f a < g a`, then `g b < f b` for some `b`. -/
theorem exists_lt_of_sum_eq {ι : Type*} [Fintype ι] {f g : ι → ℕ}
    (h : ∑ i, f i = ∑ i, g i) {a : ι} (ha : f a < g a) : ∃ b, g b < f b := by
  by_contra hcon
  have hle : ∀ i ∈ Finset.univ, f i ≤ g i := fun i _ => by
    by_contra hi
    exact hcon ⟨i, by omega⟩
  have := Finset.sum_lt_sum hle ⟨a, Finset.mem_univ a, ha⟩
  omega

theorem quasi_l1_step {n : ℕ} {u v : IdxNN n → ℕ} (hu : ValidQuasi u) (hv : ValidQuasi v)
    (hf : SameFiberQuasi u v) (hne : u ≠ v) :
    ∃ z ∈ MinBasisQuasi n, ∃ w, applyMove u z w ∧ l1Dist w v < l1Dist u v := by
  have offd : ∀ {i j : Fin n}, u (i, j) ≠ v (i, j) → i ≠ j := by
    intro i j h hij
    subst hij
    exact h ((hu i).trans (hv i).symm)
  have rowP : ∀ {i j : Fin n}, v (i, j) < u (i, j) → ∃ j', u (i, j') < v (i, j') :=
    fun {i j} h => exists_lt_of_sum_eq (f := fun j => v (i, j)) (g := fun j => u (i, j))
      (hf.1 i).symm h
  have colN : ∀ {i j : Fin n}, u (i, j) < v (i, j) → ∃ i', v (i', j) < u (i', j) :=
    fun {i j} h => exists_lt_of_sum_eq (f := fun i => u (i, j)) (g := fun i => v (i, j))
      (hf.2 j) h
  have h0 : ∃ i₀ j₀, v (i₀, j₀) < u (i₀, j₀) := by
    obtain ⟨⟨i, j⟩, hij⟩ := Function.ne_iff.mp hne
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · obtain ⟨i', h'⟩ := colN h
      exact ⟨i', j, h'⟩
    · exact ⟨i, j, h⟩
  obtain ⟨i₀, j₀, h00⟩ := h0
  obtain ⟨j₁, h01⟩ := rowP h00
  obtain ⟨i₁, h11⟩ := colN h01
  have n1 : i₀ ≠ j₀ := offd (by omega)
  have n2 : i₀ ≠ j₁ := offd (by omega)
  have n3 : i₁ ≠ j₁ := offd (by omega)
  have n4 : j₁ ≠ j₀ := by rintro rfl; omega
  have n5 : i₀ ≠ i₁ := by rintro rfl; omega
  by_cases hc : i₁ = j₀
  · subst hc
    obtain ⟨j₂, h12⟩ := rowP h11
    obtain ⟨i₂, h22⟩ := colN h12
    have m1 : i₁ ≠ j₂ := offd (by omega)
    have m2 : i₂ ≠ j₂ := offd (by omega)
    have m3 : j₂ ≠ j₁ := by rintro rfl; omega
    have m4 : i₁ ≠ i₂ := by rintro rfl; omega
    by_cases hc2 : i₂ = j₁
    · subst hc2
      obtain ⟨w, hw, hl⟩ := cycleMoveQuasi_l1 (u := u) (v := v)
        (r₀ := i₀) (r₁ := i₂) (r₂ := i₁) (c₀ := i₂) (c₁ := i₁) (c₂ := j₂)
        n2 n5 m4.symm m4.symm m2 m1 h00 h22 h11
      exact ⟨_, Or.inr ⟨_, _, _, _, _, _, n2, n5, m4.symm, m4.symm, m2, m1,
        n2, n1, m4.symm, m2, m1, m4, rfl⟩, w, hw, hl h01⟩
    · obtain ⟨w, hw, hl⟩ := basicMoveQuasi_l1 (u := u) (v := v) m4 m3 h11 h22 h12
      exact ⟨_, Or.inl ⟨_, _, _, _, m4, m3, m1, n3, m2, hc2, rfl⟩, w, hw, hl⟩
  · obtain ⟨w, hw, hl⟩ := basicMoveQuasi_l1 (u := u) (v := v) n5 n4 h00 h11 h01
    exact ⟨_, Or.inl ⟨_, _, _, _, n5, n4, n2, n1, n3, hc, rfl⟩, w, hw, hl⟩

theorem quasi_minBasis_reachable {n : ℕ} (u v : IdxNN n → ℕ) (hu : ValidQuasi u)
    (hv : ValidQuasi v) (hf : SameFiberQuasi u v) : Reachable (MinBasisQuasi n) u v := by
  refine reachable_of_l1_step
    (F := fun u v => ValidQuasi u ∧ ValidQuasi v ∧ SameFiberQuasi u v) ?_ u v ⟨hu, hv, hf⟩
  rintro u v ⟨hu, hv, hf⟩ hne
  obtain ⟨z, hz, w, hw, hl⟩ := quasi_l1_step hu hv hf hne
  obtain ⟨hw1, hw2⟩ := quasi_kernel_pres (minBasisQuasi_kernel hz).1 (Or.inl hw) hu
  exact ⟨w, v, ⟨hw1, hv, fun i => (hw2.1 i).symm.trans (hf.1 i),
    fun j => (hw2.2 j).symm.trans (hf.2 j)⟩, Reachable.single_pos hz hw, Reachable.refl v, hl⟩

/-! ### The two-element fiber -/

/-- Indicator table of the directed 3-cycle `a → b → c → a`. -/
def quasiTri {n : ℕ} (a b c : Fin n) : IdxNN n → ℕ :=
  fun e => quasiInd a b e + quasiInd b c e + quasiInd c a e

theorem quasiTri_valid {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ValidQuasi (quasiTri a b c) := by
  intro i
  have h : ∀ {a b : Fin n}, a ≠ b → quasiInd a b (i, i) = 0 := by
    intro a b hab
    apply quasiInd_of_ne
    intro h
    rw [Prod.mk.injEq] at h
    exact hab (h.1.symm.trans h.2)
  simp only [quasiTri, h hab, h hbc, h hac.symm]

theorem quasiTri_row {n : ℕ} (a b c i : Fin n) : ∑ j : Fin n, quasiTri a b c (i, j) =
    (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = c then 1 else 0) := by
  simp only [quasiTri, Finset.sum_add_distrib, quasiInd_row]

theorem quasiTri_col {n : ℕ} (a b c j : Fin n) : ∑ i : Fin n, quasiTri a b c (i, j) =
    (if j = b then 1 else 0) + (if j = c then 1 else 0) + (if j = a then 1 else 0) := by
  simp only [quasiTri, Finset.sum_add_distrib, quasiInd_col]

theorem quasiTri_fiber {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {w : IdxNN n → ℕ} (hw : ValidQuasi w) (hf : SameFiberQuasi (quasiTri a b c) w) :
    w = quasiTri a b c ∨ w = quasiTri a c b := by
  have hr0 : ∀ i j : Fin n, i ≠ a → i ≠ b → i ≠ c → w (i, j) = 0 := by
    intro i j h1 h2 h3
    have h := hf.1 i
    rw [quasiTri_row, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at h
    exact Finset.sum_eq_zero_iff.mp h.symm j (Finset.mem_univ j)
  have hc0 : ∀ i j : Fin n, j ≠ a → j ≠ b → j ≠ c → w (i, j) = 0 := by
    intro i j h1 h2 h3
    have h := hf.2 j
    rw [quasiTri_col, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at h
    exact Finset.sum_eq_zero_iff.mp h.symm i (Finset.mem_univ i)
  have ra : w (a, b) + w (a, c) = 1 := by
    have h := hf.1 a
    rw [quasiTri_row, Fintype.sum_eq_add b c hbc] at h
    · simpa [hab, hac] using h.symm
    · rintro x ⟨h1, h2⟩
      by_cases h3 : x = a
      · subst h3; exact hw x
      · exact hc0 a x h3 h1 h2
  have rb : w (b, a) + w (b, c) = 1 := by
    have h := hf.1 b
    rw [quasiTri_row, Fintype.sum_eq_add a c hac] at h
    · simpa [hab.symm, hbc] using h.symm
    · rintro x ⟨h1, h2⟩
      by_cases h3 : x = b
      · subst h3; exact hw x
      · exact hc0 b x h1 h3 h2
  have rc : w (c, a) + w (c, b) = 1 := by
    have h := hf.1 c
    rw [quasiTri_row, Fintype.sum_eq_add a b hab] at h
    · simpa [hac.symm, hbc.symm] using h.symm
    · rintro x ⟨h1, h2⟩
      by_cases h3 : x = c
      · subst h3; exact hw x
      · exact hc0 c x h1 h2 h3
  have ca : w (b, a) + w (c, a) = 1 := by
    have h := hf.2 a
    rw [quasiTri_col, Fintype.sum_eq_add b c hbc] at h
    · simpa [hab, hac] using h.symm
    · rintro x ⟨h1, h2⟩
      by_cases h3 : x = a
      · subst h3; exact hw x
      · exact hr0 x a h3 h1 h2
  have cb : w (a, b) + w (c, b) = 1 := by
    have h := hf.2 b
    rw [quasiTri_col, Fintype.sum_eq_add a c hac] at h
    · simpa [hab.symm, hbc] using h.symm
    · rintro x ⟨h1, h2⟩
      by_cases h3 : x = b
      · subst h3; exact hw x
      · exact hr0 x b h1 h3 h2
  have hext : ∀ t : IdxNN n → ℕ, (∀ i j : Fin n, i ≠ a → i ≠ b → i ≠ c → t (i, j) = 0) →
      (∀ i j : Fin n, j ≠ a → j ≠ b → j ≠ c → t (i, j) = 0) → ValidQuasi t →
      w (a, b) = t (a, b) → w (a, c) = t (a, c) → w (b, a) = t (b, a) →
      w (b, c) = t (b, c) → w (c, a) = t (c, a) → w (c, b) = t (c, b) → w = t := by
    intro t t1 t2 t3 e1 e2 e3 e4 e5 e6
    funext ⟨i, j⟩
    by_cases hi : i ≠ a ∧ i ≠ b ∧ i ≠ c
    · rw [hr0 i j hi.1 hi.2.1 hi.2.2, t1 i j hi.1 hi.2.1 hi.2.2]
    by_cases hj : j ≠ a ∧ j ≠ b ∧ j ≠ c
    · rw [hc0 i j hj.1 hj.2.1 hj.2.2, t2 i j hj.1 hj.2.1 hj.2.2]
    have hi' : i = a ∨ i = b ∨ i = c := by tauto
    have hj' : j = a ∨ j = b ∨ j = c := by tauto
    have hd : ∀ k, w (k, k) = t (k, k) := fun k => (hw k).trans (t3 k).symm
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
      first | assumption | exact hd _
  by_cases h1 : w (a, b) = 1
  · left
    apply hext _ _ _ (quasiTri_valid hab hac hbc)
    all_goals (simp [quasiTri, quasiInd, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]; omega)
  · right
    apply hext _ _ _ (quasiTri_valid hac hab hbc.symm)
    all_goals (simp [quasiTri, quasiInd, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]; omega)

theorem quasiTri_moveDeg {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    moveDeg (fun e => (quasiTri a c b e : ℤ) - (quasiTri a b c e : ℤ)) = 3 := by
  calc moveDeg (fun e => (quasiTri a c b e : ℤ) - (quasiTri a b c e : ℤ))
      = ∑ e : IdxNN n, quasiTri a c b e := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [quasiTri]
        have := quasiInd_disj (Or.inr hbc.symm : a ≠ a ∨ c ≠ b) e
        have := quasiInd_disj (Or.inl hab : a ≠ b ∨ c ≠ c) e
        have := quasiInd_disj (Or.inl hac : a ≠ c ∨ c ≠ a) e
        have := quasiInd_disj (Or.inl hac.symm : c ≠ a ∨ b ≠ b) e
        have := quasiInd_disj (Or.inl hbc.symm : c ≠ b ∨ b ≠ c) e
        have := quasiInd_disj (Or.inr hab.symm : c ≠ c ∨ b ≠ a) e
        have := quasiInd_disj (Or.inl hab.symm : b ≠ a ∨ a ≠ b) e
        have := quasiInd_disj (Or.inr hac : b ≠ b ∨ a ≠ c) e
        have := quasiInd_disj (Or.inl hbc : b ≠ c ∨ a ≠ a) e
        omega
    _ = 3 := by simp only [quasiTri, Finset.sum_add_distrib, quasiInd_sum]

theorem quasi_lower_bound {n : ℕ} (hn : 3 ≤ n) (M : Set (IdxNN n → ℤ))
    (hM : ∀ z ∈ M, IsKernelMoveQuasi z ∧ moveDeg z < 3) :
    ∃ u v : IdxNN n → ℕ, ValidQuasi u ∧ ValidQuasi v ∧ SameFiberQuasi u v ∧
      ¬ Reachable M u v := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩
  have hu := quasiTri_valid hab hac hbc
  refine ⟨quasiTri a b c, quasiTri a c b, hu, quasiTri_valid hac hab hbc.symm, ⟨?_, ?_⟩, ?_⟩
  · intro i; rw [quasiTri_row, quasiTri_row]; omega
  · intro j; rw [quasiTri_col, quasiTri_col]; omega
  · apply not_reachable_of_size_two_fiber (K := IsKernelMoveQuasi)
      (P := fun w => ValidQuasi w ∧ SameFiberQuasi (quasiTri a b c) w)
    · intro h
      have h1 := congrFun h (a, b)
      simp [quasiTri, quasiInd, hab, hac, hbc] at h1
    · exact fun z hz w hw => quasi_kernel_pres hz hw hu
    · intro z hz
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero (fun i _ => hz.2.1 i)
    · exact fun w hw => quasiTri_fiber hab hac hbc hw.1 hw.2
    · intro z hz
      rw [quasiTri_moveDeg hab hac hbc]
      exact hM z hz

/-- Theorem 7 (Model 3): degree-optimal Markov basis and exact Markov degree `3`. -/
theorem quasi_indep_minimal_basis_connected_proof (n : ℕ) :
    IsMarkovBasisQuasi n (MinBasisQuasi n) ∧
    (∀ z ∈ MinBasisQuasi n, moveDeg z ≤ 3) ∧
    (3 ≤ n → ∀ M : Set (IdxNN n → ℤ),
      (∀ z ∈ M, IsKernelMoveQuasi z ∧ moveDeg z < 3) →
      ∃ u v : IdxNN n → ℕ, ValidQuasi u ∧ ValidQuasi v ∧ SameFiberQuasi u v ∧
        ¬ Reachable M u v) :=
  ⟨⟨fun _ hz => (minBasisQuasi_kernel hz).1, quasi_minBasis_reachable⟩,
    fun _ hz => (minBasisQuasi_kernel hz).2, quasi_lower_bound⟩

/-! ### Factoring degree-3 cycles through degree-2 swaps -/

/-- Two-swap factorization of a cycle when the unused cell `(r₀, c₂)` is off-diagonal. -/
theorem cycle_factor_two {n : ℕ} {u w : IdxNN n → ℕ} {r₀ r₁ r₂ c₀ c₁ c₂ : Fin n}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (k01 : c₀ ≠ c₁) (k02 : c₀ ≠ c₂) (k12 : c₁ ≠ c₂)
    (d1 : r₀ ≠ c₀) (d2 : r₀ ≠ c₁) (d3 : r₁ ≠ c₁) (d4 : r₁ ≠ c₂) (d5 : r₂ ≠ c₂) (d6 : r₂ ≠ c₀)
    (hx : r₀ ≠ c₂) (h : applyMove u (cycleMoveQuasi r₀ r₁ r₂ c₀ c₁ c₂) w) :
    Reachable (Deg2MovesQuasi n) u w := by
  have e1 := h (r₀, c₁)
  have e2 := h (r₁, c₂)
  have e3 := h (r₂, c₀)
  simp [cycleMoveQuasi, k01.symm, k12.symm, h01.symm, h02.symm, h12.symm, k02] at e1 e2 e3
  obtain ⟨u1, hu1⟩ := basicMoveQuasi_apply (u := u) (i₁ := r₀) (i₂ := r₁) (j₁ := c₂) (j₂ := c₁)
    h01 k12.symm (by omega) (by omega)
  have f1 := hu1 (r₀, c₂)
  have f2 := hu1 (r₂, c₀)
  simp [basicMoveQuasi, h02.symm, h12.symm] at f1 f2
  refine Reachable.step_pos ⟨_, _, _, _, h01, k12.symm, hx, d2, d4, d3, rfl⟩ hu1
    (Reachable.single_pos (z := basicMoveQuasi r₀ r₂ c₀ c₂)
      ⟨_, _, _, _, h02, k02, d1, hx, d6, d5, rfl⟩ ?_)
  intro e
  have g1 := h e
  have g2 := hu1 e
  rw [cycleMoveQuasi_eq h01 h02 h12 k01 k02 k12] at g1
  rw [basicMoveQuasi_eq h01 k12.symm] at g2
  rw [basicMoveQuasi_eq h02 k02]
  omega

/-- Three-swap factorization of a cycle supported on `{r₀, r₁, r₂}²` via an occupied cell
`(s, r₀)` in a fourth row `s`. -/
theorem cycle_factor_three {n : ℕ} {u w : IdxNN n → ℕ} {r₀ r₁ r₂ s : Fin n}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (s0 : s ≠ r₀) (s1 : s ≠ r₁) (s2 : s ≠ r₂) (hs : 1 ≤ u (s, r₀))
    (h : applyMove u (cycleMoveQuasi r₀ r₁ r₂ r₁ r₂ r₀) w) :
    Reachable (Deg2MovesQuasi n) u w := by
  have e1 := h (r₀, r₂)
  have e2 := h (r₁, r₀)
  have e3 := h (r₂, r₁)
  simp [cycleMoveQuasi, h01, h02, h12, h01.symm, h02.symm, h12.symm] at e1 e2 e3
  obtain ⟨u1, hu1⟩ := basicMoveQuasi_apply (u := u) (i₁ := r₂) (i₂ := s) (j₁ := r₀) (j₂ := r₁)
    s2.symm h01 (by omega) hs
  have f1 := hu1 (r₀, r₂)
  have f2 := hu1 (r₁, r₀)
  have f3 := hu1 (s, r₁)
  simp [basicMoveQuasi, h02, h12, s0.symm, s1.symm, s2, h01.symm] at f1 f2 f3
  obtain ⟨u2, hu2⟩ := basicMoveQuasi_apply (u := u1) (i₁ := r₀) (i₂ := s) (j₁ := r₁) (j₂ := r₂)
    s0.symm h12 (by omega) (by omega)
  have g1 := hu2 (r₁, r₀)
  have g2 := hu2 (s, r₂)
  simp [basicMoveQuasi, s0, s1.symm, h01.symm, h12.symm] at g1 g2
  refine Reachable.step_pos
    ⟨_, _, _, _, s2.symm, h01, h02.symm, h12.symm, s0, s1, rfl⟩ hu1
    (Reachable.step_pos ⟨_, _, _, _, s0.symm, h12, h01, h02, s1, s2, rfl⟩ hu2
      (Reachable.single_pos (z := basicMoveQuasi r₁ s r₂ r₀)
        ⟨_, _, _, _, s1.symm, h02.symm, h12, h01.symm, s2, s0, rfl⟩ ?_))
  intro e
  have p1 := h e
  have p2 := hu1 e
  have p3 := hu2 e
  rw [cycleMoveQuasi_eq h01 h02 h12 h12 h01.symm h02.symm] at p1
  rw [basicMoveQuasi_eq s2.symm h01] at p2
  rw [basicMoveQuasi_eq s0.symm h12] at p3
  rw [basicMoveQuasi_eq s1.symm h02.symm]
  omega

theorem cycleMoveQuasi_rotate {n : ℕ} {r₀ r₁ r₂ c₀ c₁ c₂ : Fin n}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (k01 : c₀ ≠ c₁) (k02 : c₀ ≠ c₂) (k12 : c₁ ≠ c₂) :
    cycleMoveQuasi r₀ r₁ r₂ c₀ c₁ c₂ = cycleMoveQuasi r₁ r₂ r₀ c₁ c₂ c₀ := by
  funext e
  rw [cycleMoveQuasi_eq h01 h02 h12 k01 k02 k12,
    cycleMoveQuasi_eq h12 h01.symm h02.symm k12 k01.symm k02.symm]
  omega

theorem fin4_fourth : ∀ r₀ r₁ r₂ : Fin 4, r₀ ≠ r₁ → r₀ ≠ r₂ → r₁ ≠ r₂ →
    ∃ s : Fin 4, s ≠ r₀ ∧ s ≠ r₁ ∧ s ≠ r₂ ∧
      ∀ x : Fin 4, x = r₀ ∨ x = r₁ ∨ x = r₂ ∨ x = s := by
  decide

/-- With positive row sums, one positive degree-3 step on `4 × 4` factors through swaps. -/
theorem deg3_factor_4x4 {u w : IdxNN 4 → ℕ} {z : IdxNN 4 → ℤ} (hz : z ∈ Deg3MovesQuasi 4)
    (hu : ValidQuasi u) (hpos : ∀ i : Fin 4, 1 ≤ ∑ j : Fin 4, u (i, j))
    (h : applyMove u z w) : Reachable (Deg2MovesQuasi 4) u w := by
  obtain ⟨r₀, r₁, r₂, c₀, c₁, c₂, h01, h02, h12, k01, k02, k12,
    d1, d2, d3, d4, d5, d6, rfl⟩ := hz
  have rot1 := cycleMoveQuasi_rotate h01 h02 h12 k01 k02 k12
  have rot2 := cycleMoveQuasi_rotate h12 h01.symm h02.symm k12 k01.symm k02.symm
  by_cases x0 : r₀ = c₂
  · by_cases x1 : r₁ = c₀
    · by_cases x2 : r₂ = c₁
      · subst x0 x1 x2
        obtain ⟨s, s0, s1, s2, hall⟩ := fin4_fourth r₀ r₁ r₂ h01 h02 h12
        obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (Nat.one_le_iff_ne_zero.mp (hpos s))
        rcases hall b with rfl | rfl | rfl | rfl
        · exact cycle_factor_three h01 h02 h12 s0 s1 s2 (Nat.one_le_iff_ne_zero.mpr hb) h
        · rw [rot1] at h
          exact cycle_factor_three h12 h01.symm h02.symm s1 s2 s0
            (Nat.one_le_iff_ne_zero.mpr hb) h
        · rw [rot1, rot2] at h
          exact cycle_factor_three h02.symm h12.symm h01 s2 s0 s1
            (Nat.one_le_iff_ne_zero.mpr hb) h
        · exact absurd (hu b) hb
      · rw [rot1, rot2] at h
        exact cycle_factor_two h02.symm h12.symm h01 k02.symm k12.symm k01
          d5 d6 d1 d2 d3 d4 x2 h
    · rw [rot1] at h
      exact cycle_factor_two h12 h01.symm h02.symm k12 k01.symm k02.symm
        d3 d4 d5 d6 d1 d2 x1 h
  · exact cycle_factor_two h01 h02 h12 k01 k02 k12 d1 d2 d3 d4 d5 d6 x0 h

theorem quasi_4x4_deg2_of_minBasis {u v : IdxNN 4 → ℕ} (h : Reachable (MinBasisQuasi 4) u v) :
    ValidQuasi u → (∀ i : Fin 4, 1 ≤ ∑ j : Fin 4, u (i, j)) →
      Reachable (Deg2MovesQuasi 4) u v := by
  induction h with
  | refl _ => exact fun _ _ => Reachable.refl _
  | step hz hstep _ ih =>
    intro hu hpos
    obtain ⟨hw, hf⟩ := quasi_kernel_pres (minBasisQuasi_kernel hz).1 hstep hu
    have hposw := fun i => (hpos i).trans_eq (hf.1 i)
    refine Reachable.trans ?_ (ih hw hposw)
    rcases hz with hz | hz
    · exact Reachable.step hz hstep (Reachable.refl _)
    · rcases hstep with hp | hn
      · exact deg3_factor_4x4 hz hu hpos hp
      · exact (deg3_factor_4x4 hz hw hposw (applyMove_neg_symm hn)).symm

/-- Theorem 8 (Model 3): sharp positive-margin connectivity threshold for `4 × 4`. -/
theorem quasi_indep_4x4_positive_margin_threshold_proof :
    (∀ u v : IdxNN 4 → ℕ, ValidQuasi u → ValidQuasi v → SameFiberQuasi u v →
      (∀ i : Fin 4, 1 ≤ ∑ j : Fin 4, u (i, j)) →
      Reachable (Deg2MovesQuasi 4) u v) ∧
    (∃ u v : IdxNN 4 → ℕ, ValidQuasi u ∧ ValidQuasi v ∧ SameFiberQuasi u v ∧
      ¬ Reachable (Deg2MovesQuasi 4) u v) := by
  refine ⟨fun u v hu hv hf hpos =>
    quasi_4x4_deg2_of_minBasis (quasi_minBasis_reachable u v hu hv hf) hu hpos, ?_⟩
  refine quasi_lower_bound (by omega) _ (fun z hz => ?_)
  have h := basicMoveQuasi_kernel hz
  exact ⟨h.1, by omega⟩

end MarkovClinical
