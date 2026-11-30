/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import Mathlib

/-!
# The real-number part of the chain ([CC] §6, Step 6)

Telescoping along one chain (`chain_lower`), the final count (`sum_sq_ge`) and a pigeonhole
principle (`exists_le_avg`), used in `FvK/Chain`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Finset

namespace ClampedCone

/-- **Telescoping** ([CC] §6, Step 6): if `Λ₀ ≥ 3λ/4` and the octave increments add up to at
most `3λ/8`, then `Λ_k ≥ 3λ/8` for all `k ≤ k₁`. -/
theorem chain_lower {k₁ : ℕ} {lam : ℝ} (Λ D : ℕ → ℝ)
    (hoct : ∀ k < k₁, |Λ (k + 1) - Λ k| ≤ D k) (h0 : 3 * lam / 4 ≤ Λ 0)
    (hsum : ∑ k ∈ range k₁, D k ≤ 3 * lam / 8) : ∀ k ≤ k₁, 3 * lam / 8 ≤ Λ k := by
  intro k hk
  have htel : Λ k - Λ 0 = ∑ i ∈ range k, (Λ (i + 1) - Λ i) := (sum_range_sub Λ k).symm
  have hD0 : ∀ i < k₁, 0 ≤ D i := fun i hi => le_trans (abs_nonneg _) (hoct i hi)
  have h1 : -(∑ i ∈ range k, D i) ≤ ∑ i ∈ range k, (Λ (i + 1) - Λ i) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun i hi => ?_
    have := hoct i (lt_of_lt_of_le (mem_range.1 hi) hk)
    linarith [neg_abs_le (Λ (i + 1) - Λ i)]
  have h2 : ∑ i ∈ range k, D i ≤ ∑ i ∈ range k₁, D i :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk)
      fun i hi _ => hD0 i (mem_range.1 hi)
  linarith

/-- **Final count** ([CC] §6, Step 6): `(k₁ + 1)(3λ/8)² ≤ ∑_{k ≤ k₁} Λ_k²`. -/
theorem sum_sq_ge {k₁ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (Λ : ℕ → ℝ)
    (h : ∀ k ≤ k₁, 3 * lam / 8 ≤ Λ k) :
    ((k₁ : ℝ) + 1) * (3 * lam / 8) ^ 2 ≤ ∑ k ∈ range (k₁ + 1), Λ k ^ 2 := by
  have : ∑ k ∈ range (k₁ + 1), (3 * lam / 8) ^ 2 ≤ ∑ k ∈ range (k₁ + 1), Λ k ^ 2 :=
    sum_le_sum fun k hk => pow_le_pow_left₀ (by positivity)
      (h k (Nat.lt_succ_iff.1 (mem_range.1 hk))) 2
  simpa using this

/-- **Pigeonhole**: among `N` values with sum `≤ T`, one is `≤ T/N`. -/
theorem exists_le_avg {s : Finset ℕ} (hs : s.Nonempty) (a : ℕ → ℝ) {T : ℝ}
    (h : ∑ j ∈ s, a j ≤ T) : ∃ j ∈ s, a j ≤ T / s.card := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  refine exists_le_of_sum_le hs ?_
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
  exact h

end ClampedCone
