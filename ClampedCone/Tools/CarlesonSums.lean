/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import Mathlib

/-!
# The double sums in the proof of [CC] Theorem 4.5

Real-number bookkeeping for `Carleson`, over the finite ranges `m ≤ n < N`: the weighted double
sums with `Σ_{m ≤ n} 2^{m-n} ≤ 2`, `Σ_{m ≤ n} (n-m+2) 2^{m-n} ≤ 6` and `Σ_{m ≤ l ≤ n} 2^{m-n} ≤ 4`
(`sum_tri_one`, `sum_tri_two`, `sum_tri_three`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Finset

namespace ClampedCone

namespace Charge

theorem sum_geom_shift_le (m N : ℕ) : ∑ n ∈ Ico m N, (1 / 2 : ℝ) ^ (n - m) ≤ 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact sum_geometric_two_le _

theorem sum_geom_reflect (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ range (n + 1), f (n - m) = ∑ j ∈ range (n + 1), f j := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  congr 1
  omega

theorem sum_geom_weight_eq (K : ℕ) :
    ∑ j ∈ range K, (1 / 2 : ℝ) ^ j * ((j : ℝ) + 2) = 6 - (2 * K + 6) * (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

theorem sum_geom_weight_le (K : ℕ) : ∑ j ∈ range K, (1 / 2 : ℝ) ^ j * ((j : ℝ) + 2) ≤ 6 := by
  rw [sum_geom_weight_eq]
  have : 0 ≤ (2 * (K : ℝ) + 6) * (1 / 2 : ℝ) ^ K := by positivity
  linarith

/-- `Σ_{m<N} Σ_{m≤n<N} 2^{m-n} (n-m+2) a_n ≤ 6 Σ_{n<N} a_n`. -/
theorem sum_tri_one {N : ℕ} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    ∑ m ∈ range N, ∑ n ∈ Ico m N, (1 / 2 : ℝ) ^ (n - m) * ((((n - m : ℕ) : ℝ) + 2) * a n) ≤
      6 * ∑ n ∈ range N, a n := by
  rw [Finset.sum_comm' (t' := range N) (s' := fun n => range (n + 1)) (fun m n => by
    simp only [mem_range, mem_Ico]; omega)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have e : ∑ m ∈ range (n + 1), (1 / 2 : ℝ) ^ (n - m) * ((((n - m : ℕ) : ℝ) + 2) * a n) =
      (∑ j ∈ range (n + 1), (1 / 2 : ℝ) ^ j * ((j : ℝ) + 2)) * a n := by
    rw [Finset.sum_mul, ← sum_geom_reflect n (fun j => (1 / 2 : ℝ) ^ j * ((j : ℝ) + 2) * a n)]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (sum_geom_weight_le _) (ha n)

/-- `Σ_{m<N} Σ_{m≤n<N} 2^{m-n} a_m ≤ 2 Σ_{m<N} a_m`. -/
theorem sum_tri_two {N : ℕ} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    ∑ m ∈ range N, ∑ n ∈ Ico m N, (1 / 2 : ℝ) ^ (n - m) * a m ≤ 2 * ∑ m ∈ range N, a m := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_geom_shift_le m N) (ha m)

/-- `Σ_{m<N} Σ_{m≤n<N} 2^{m-n} Σ_{m≤l≤n} b_l ≤ 4 Σ_{l<N} b_l`. -/
theorem sum_tri_three {N : ℕ} {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) :
    ∑ m ∈ range N, ∑ n ∈ Ico m N, (1 / 2 : ℝ) ^ (n - m) * ∑ l ∈ Ico m (n + 1), b l ≤
      4 * ∑ l ∈ range N, b l := by
  have step1 : ∀ m, ∑ n ∈ Ico m N, (1 / 2 : ℝ) ^ (n - m) * ∑ l ∈ Ico m (n + 1), b l =
      ∑ l ∈ Ico m N, ∑ n ∈ Ico l N, (1 / 2 : ℝ) ^ (n - m) * b l := by
    intro m
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm' fun n l => by simp only [mem_Ico]; omega
  simp_rw [step1]
  rw [Finset.sum_comm' (t' := range N) (s' := fun l => range (l + 1)) (fun m l => by
    simp only [mem_range, mem_Ico]; omega)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have e : ∑ m ∈ range (l + 1), ∑ n ∈ Ico l N, (1 / 2 : ℝ) ^ (n - m) * b l =
      (∑ m ∈ range (l + 1), (1 / 2 : ℝ) ^ (l - m)) * (∑ n ∈ Ico l N, (1 / 2 : ℝ) ^ (n - l)) *
        b l := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [mem_range, mem_Ico] at hm hn
    rw [← pow_add, show l - m + (n - l) = n - m by omega]
  rw [e]
  have h1 : ∑ m ∈ range (l + 1), (1 / 2 : ℝ) ^ (l - m) ≤ 2 := by
    rw [sum_geom_reflect l (fun j => (1 / 2 : ℝ) ^ j)]
    exact sum_geometric_two_le _
  have h2 := sum_geom_shift_le l N
  have h0 : 0 ≤ ∑ n ∈ Ico l N, (1 / 2 : ℝ) ^ (n - l) := Finset.sum_nonneg fun _ _ => by positivity
  have h3 : 0 ≤ ∑ m ∈ range (l + 1), (1 / 2 : ℝ) ^ (l - m) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have := hb l
  nlinarith [mul_le_mul h1 h2 h0 (by norm_num : (0 : ℝ) ≤ 2)]

end Charge

end ClampedCone
