/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MarkovClinical.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# MarkovClinical.Core

Generic lemmas for `moveDeg`, `applyMove`, `Reachable`, L1 distance between tables,
isolated-table non-reachability, and symmetric kernel move degree properties.
-/

@[expose] public section

namespace MarkovClinical

open scoped BigOperators

/-- L1 distance between two nonnegative tables. -/
def l1Dist {α : Type*} [Fintype α] (u v : α → ℕ) : ℕ :=
  ∑ e : α, Int.natAbs ((v e : ℤ) - (u e : ℤ))

theorem l1Dist_eq_zero_iff {α : Type*} [Fintype α] (u v : α → ℕ) :
    l1Dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    funext e
    have h0 : Int.natAbs ((v e : ℤ) - (u e : ℤ)) = 0 := by
      have hle : Int.natAbs ((v e : ℤ) - (u e : ℤ)) ≤ l1Dist u v :=
        Finset.single_le_sum (f := fun x => Int.natAbs ((v x : ℤ) - (u x : ℤ)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
      omega
    have heq : (v e : ℤ) - (u e : ℤ) = 0 := Int.natAbs_eq_zero.mp h0
    omega
  · intro h
    subst h
    simp [l1Dist]

theorem Reachable.trans {α : Type*} {M : Set (α → ℤ)} {u w v : α → ℕ}
    (h1 : Reachable M u w) (h2 : Reachable M w v) : Reachable M u v := by
  induction h1 with
  | refl _ => exact h2
  | step hz hstep _ ih => exact Reachable.step hz hstep (ih h2)

theorem applyMove_symm {α : Type*} {u w : α → ℕ} {z : α → ℤ}
    (h : applyMove u z w) : applyMove w (fun e => -z e) u := by
  intro e
  have he := h e
  dsimp only
  omega

theorem applyMove_neg_symm {α : Type*} {u w : α → ℕ} {z : α → ℤ}
    (h : applyMove u (fun e => -z e) w) : applyMove w z u := by
  intro e
  have he := h e
  dsimp only at he
  omega

theorem Reachable.symm {α : Type*} {M : Set (α → ℤ)} {u v : α → ℕ}
    (h : Reachable M u v) : Reachable M v u := by
  induction h with
  | refl _ => exact Reachable.refl _
  | step hz hstep _ ih =>
    apply ih.trans
    refine Reachable.step hz ?_ (Reachable.refl _)
    rcases hstep with hp | hn
    · exact Or.inr (applyMove_symm hp)
    · exact Or.inl (applyMove_neg_symm hn)

theorem Reachable.mono {α : Type*} {M₁ M₂ : Set (α → ℤ)} (hsub : M₁ ⊆ M₂)
    {u v : α → ℕ} (h : Reachable M₁ u v) : Reachable M₂ u v := by
  induction h with
  | refl _ => exact Reachable.refl _
  | step hz hstep _ ih => exact Reachable.step (hsub hz) hstep ih

theorem Reachable.step_pos {α : Type*} {M : Set (α → ℤ)} {u w v : α → ℕ} {z : α → ℤ}
    (hz : z ∈ M) (hstep : applyMove u z w) (hrest : Reachable M w v) : Reachable M u v :=
  Reachable.step hz (Or.inl hstep) hrest

theorem Reachable.step_neg {α : Type*} {M : Set (α → ℤ)} {u w v : α → ℕ} {z : α → ℤ}
    (hz : z ∈ M) (hstep : applyMove u (fun e => -z e) w) (hrest : Reachable M w v) :
    Reachable M u v :=
  Reachable.step hz (Or.inr hstep) hrest

theorem Reachable.single_pos {α : Type*} {M : Set (α → ℤ)} {u w : α → ℕ} {z : α → ℤ}
    (hz : z ∈ M) (hstep : applyMove u z w) : Reachable M u w :=
  Reachable.step_pos hz hstep (Reachable.refl w)

theorem Reachable.single_neg {α : Type*} {M : Set (α → ℤ)} {u w : α → ℕ} {z : α → ℤ}
    (hz : z ∈ M) (hstep : applyMove u (fun e => -z e) w) : Reachable M u w :=
  Reachable.step_neg hz hstep (Reachable.refl w)

/-- If `u ≠ v` and every applicable signed move from `M` leaves `u` fixed (`w = u`), then `v` is unreachable. -/
theorem not_reachable_of_isolated {α : Type*} {M : Set (α → ℤ)} {u v : α → ℕ}
    (hne : u ≠ v)
    (hiso : ∀ z ∈ M, ∀ w : α → ℕ, (applyMove u z w ∨ applyMove u (fun e => -z e) w) → w = u) :
    ¬ Reachable M u v := by
  intro h
  suffices hEq : u = v from hne hEq
  induction h with
  | refl _ => rfl
  | @step u0 w0 v0 z hz hstep hrest ih =>
    have hw : w0 = u0 := hiso z hz w0 hstep
    subst hw
    exact ih hne hiso

/-- Build `w = u + z` whenever `0 ≤ (u e : ℤ) + z e` for every cell `e`. -/
theorem exists_applyMove {α : Type*} (u : α → ℕ) (z : α → ℤ)
    (hnn : ∀ e, 0 ≤ (u e : ℤ) + z e) :
    ∃ w : α → ℕ, applyMove u z w := by
  refine ⟨fun e => ((u e : ℤ) + z e).toNat, ?_⟩
  intro e
  exact Int.toNat_of_nonneg (hnn e)

theorem sum_natCast {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : ℤ) = ∑ i ∈ s, (f i : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.natCast_add, ih]

/-- For any zero-sum integer move, `moveDeg (-z) = moveDeg z`. -/
theorem moveDeg_neg_eq {α : Type*} [Fintype α] (z : α → ℤ)
    (hsum : ∑ e : α, z e = 0) :
    moveDeg (fun e => -z e) = moveDeg z := by
  have h1 : ∀ e : α, ((z e).toNat : ℤ) - ((-z e).toNat : ℤ) = z e := by
    intro e; omega
  have h2 : ∑ e : α, (((z e).toNat : ℤ) - ((-z e).toNat : ℤ)) = 0 := by
    calc ∑ e : α, (((z e).toNat : ℤ) - ((-z e).toNat : ℤ))
        = ∑ e : α, z e := Finset.sum_congr rfl (fun e _ => h1 e)
      _ = 0 := hsum
  rw [Finset.sum_sub_distrib] at h2
  have h3 : (∑ e : α, ((z e).toNat : ℤ)) = ∑ e : α, (((-z e).toNat : ℤ)) := sub_eq_zero.mp h2
  have h4 : (moveDeg z : ℤ) = (moveDeg (fun e => -z e) : ℤ) := by
    unfold moveDeg
    rw [sum_natCast, sum_natCast]
    exact h3
  omega

/-- For any zero-sum integer move, `∑ e, Int.natAbs (z e) = 2 * moveDeg z`. -/
theorem sum_natAbs_eq_two_mul_moveDeg {α : Type*} [Fintype α] (z : α → ℤ)
    (hsum : ∑ e : α, z e = 0) :
    ∑ e : α, Int.natAbs (z e) = 2 * moveDeg z := by
  have hneg := moveDeg_neg_eq z hsum
  have hpt : ∀ e : α, Int.natAbs (z e) = (z e).toNat + (-z e).toNat := by
    intro e; omega
  calc ∑ e : α, Int.natAbs (z e)
      = ∑ e : α, ((z e).toNat + (-z e).toNat) := Finset.sum_congr rfl (fun e _ => hpt e)
    _ = (∑ e : α, (z e).toNat) + (∑ e : α, (-z e).toNat) := Finset.sum_add_distrib
    _ = moveDeg z + moveDeg (fun e => -z e) := rfl
    _ = 2 * moveDeg z := by omega

/-- Size-2 fiber obstruction: if `u ≠ v` and every `w` in the fiber equals `u` or `v`,
then no kernel basis of degree strictly below `moveDeg (v - u)` connects `u` to `v`. -/
theorem not_reachable_of_size_two_fiber {α : Type*} [Fintype α]
    {P : (α → ℕ) → Prop} {K : (α → ℤ) → Prop} {M : Set (α → ℤ)}
    {u v : α → ℕ}
    (hne : u ≠ v)
    (hK_pres : ∀ z, K z → ∀ w, (applyMove u z w ∨ applyMove u (fun e => -z e) w) → P w)
    (hK_sum : ∀ z, K z → ∑ e : α, z e = 0)
    (hfib : ∀ w, P w → w = u ∨ w = v)
    (hM : ∀ z ∈ M, K z ∧ moveDeg z < moveDeg (fun e => (v e : ℤ) - (u e : ℤ))) :
    ¬ Reachable M u v := by
  apply not_reachable_of_isolated hne
  intro z hz w hstep
  have ⟨hKz, hdeg⟩ := hM z hz
  have hPw : P w := hK_pres z hKz w hstep
  rcases hfib w hPw with hwu | hwv
  · exact hwu
  · exfalso
    rw [hwv] at hstep
    rcases hstep with hp | hn
    · have hz_eq : z = fun e => (v e : ℤ) - (u e : ℤ) := by
        funext e; have := hp e; omega
      rw [hz_eq] at hdeg
      omega
    · have hz_eq : (fun e => -z e) = fun e => (v e : ℤ) - (u e : ℤ) := by
        funext e; have he := hn e; dsimp only at he; omega
      have hdn := moveDeg_neg_eq z (hK_sum z hKz)
      rw [← hdn, hz_eq] at hdeg
      omega

/-- Strong induction on `l1Dist u v` for proving `Reachable M u v`. -/
theorem reachable_of_l1_step {α : Type*} [Fintype α]
    {F : (α → ℕ) → (α → ℕ) → Prop} {M : Set (α → ℤ)}
    (hstep : ∀ u v : α → ℕ, F u v → u ≠ v →
      ∃ u1 v1 : α → ℕ, F u1 v1 ∧ Reachable M u u1 ∧ Reachable M v1 v ∧
        l1Dist u1 v1 < l1Dist u v) :
    ∀ u v : α → ℕ, F u v → Reachable M u v := by
  intro u v hF
  suffices ∀ d : ℕ, ∀ u v : α → ℕ, l1Dist u v = d → F u v → Reachable M u v from
    this (l1Dist u v) u v rfl hF
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u v hd hF
    by_cases huv : u = v
    · subst huv; exact Reachable.refl u
    · obtain ⟨u1, v1, hF1, hu, hv, hlt⟩ := hstep u v hF huv
      rw [hd] at hlt
      exact hu.trans ((ih (l1Dist u1 v1) hlt u1 v1 rfl hF1).trans hv)

end MarkovClinical
