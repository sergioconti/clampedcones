/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import Mathlib

/-!
# Sums over scales and bands (for [CC] Lemma 4.6)

Real-number bookkeeping for the proof of `second_moments`:
* the weights `w_ℓ` of Step 1 and `Σ w_ℓ ≤ 1/2` (`sum_wt_le`);
* Step 2, the choice of `a` (`sq_le_of_bands`);
* the summation over scales and bands (`coarse_box`, `fine_box`).

Namespace `ClampedCone.Moments`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

noncomputable section

namespace ClampedCone.Moments

/-- The weights: `1/(4(a+1))` on the coarse bands `ℓ ≤ m`, `2^{-(ℓ-m)}/4` on the fine bands. -/
def wt (m a ℓ : ℕ) : ℝ := if ℓ ≤ m then 1 / (4 * ((a : ℝ) + 1)) else (1 / 2) ^ (ℓ - m) / 4

theorem wt_pos (m a ℓ : ℕ) : 0 < wt m a ℓ := by
  unfold wt; split_ifs <;> positivity

theorem sum_wt_le {m a : ℕ} (ha : a ≤ m) (L : ℕ) :
    ∑ ℓ ∈ Finset.Ico (m - a) L, wt m a ℓ ≤ 1 / 2 := by
  set M := max L (m + 1)
  have h1 : ∑ ℓ ∈ Finset.Ico (m - a) L, wt m a ℓ ≤ ∑ ℓ ∈ Finset.Ico (m - a) M, wt m a ℓ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (le_max_left _ _))
      fun ℓ _ _ => (wt_pos m a ℓ).le
  rw [← Finset.sum_Ico_consecutive _ (show m - a ≤ m + 1 by omega) (le_max_right _ _)] at h1
  have hc : ∑ ℓ ∈ Finset.Ico (m - a) (m + 1), wt m a ℓ = 1 / 4 := by
    rw [Finset.sum_congr rfl fun ℓ hℓ => (show wt m a ℓ = 1 / (4 * ((a : ℝ) + 1)) by
      unfold wt; rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp at hℓ; omega))])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [show m + 1 - (m - a) = a + 1 by omega]
    push_cast; field_simp
  have hf : ∑ ℓ ∈ Finset.Ico (m + 1) M, wt m a ℓ ≤ 1 / 4 := by
    rw [Finset.sum_Ico_eq_sum_range]
    rw [Finset.sum_congr rfl fun d _ => (show wt m a (m + 1 + d) = (1 / 2) ^ (d + 1) / 4 by
      unfold wt; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        show m + 1 + d - m = d + 1 by omega])]
    rw [← Finset.sum_div]
    have : ∑ d ∈ Finset.range (M - (m + 1)), (1 / 2 : ℝ) ^ (d + 1) ≤ 1 := by
      have e : ∀ n : ℕ, ∑ d ∈ Finset.range n, (1 / 2 : ℝ) ^ (d + 1) = 1 - (1 / 2) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      rw [e]; have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (M - (m + 1)); linarith
    linarith
  linarith

/-- **Step 2** ([CC] Lemma 4.6): if `V ≤ A 4^{-a} M̃² + S_a` for all `a ≤ m`, `V ≤ M̃²` and
`V ≤ P`, then `V² ≤ 8(2A+1) M̃² (4^{-m} P + Σ_{a ≤ m} 4^{-a} S_a)`. The term `4^{-m} P` covers
the case that the right choice of `a` would exceed `m` (scales are `≥ 0`). -/
theorem sq_le_of_bands {V Mt A P : ℝ} {m : ℕ} {S : ℕ → ℝ} (hA : 0 ≤ A) (hV0 : 0 ≤ V)
    (hVM : V ≤ Mt) (hVP : V ≤ P) (hS : ∀ a, 0 ≤ S a)
    (hband : ∀ a ≤ m, V ≤ A * (1 / 4) ^ a * Mt + S a) :
    V ^ 2 ≤ 8 * (2 * A + 1) * Mt *
      ((1 / 4) ^ m * P + ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a * S a) := by
  set κ := 2 * A + 1
  have hκ : 1 ≤ κ := by simp only [κ]; linarith
  have hMt : 0 ≤ Mt := hV0.trans hVM
  have hP : 0 ≤ P := hV0.trans hVP
  have hsum : 0 ≤ ∑ a ∈ Finset.range (m + 1), (1 / 4 : ℝ) ^ a * S a :=
    Finset.sum_nonneg fun a _ => mul_nonneg (by positivity) (hS a)
  have hq : ∀ n : ℕ, 0 < (1 / 4 : ℝ) ^ n := fun n => by positivity
  by_cases h1 : V ≤ κ * (1 / 4) ^ m * Mt
  · have hq4 := hq m
    calc V ^ 2 = V * V := sq V
      _ ≤ (κ * (1 / 4) ^ m * Mt) * P := mul_le_mul h1 hVP hV0 (by positivity)
      _ ≤ 8 * κ * Mt * ((1 / 4) ^ m * P) := by
          have : 0 ≤ κ * Mt * ((1 / 4) ^ m * P) := by positivity
          nlinarith
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  push Not at h1
  have hex : ∃ a, κ * (1 / 4) ^ a * Mt ≤ V := ⟨m, h1.le⟩
  classical
  set a₀ := Nat.find hex
  have ha₀ : κ * (1 / 4) ^ a₀ * Mt ≤ V := Nat.find_spec hex
  have ha₀m : a₀ ≤ m := Nat.find_min' hex h1.le
  have hVS : V ≤ 2 * S a₀ := by
    have := hband a₀ ha₀m
    have : A * (1 / 4) ^ a₀ * Mt ≤ V / 2 := by
      have hh : 0 ≤ (1 / 4 : ℝ) ^ a₀ * Mt := by positivity
      have : A * ((1 / 4) ^ a₀ * Mt) ≤ κ * ((1 / 4) ^ a₀ * Mt) / 2 := by
        simp only [κ]; nlinarith
      nlinarith
    linarith
  have hVup : V ≤ 4 * κ * (1 / 4) ^ a₀ * Mt := by
    rcases Nat.eq_zero_or_eq_succ_pred a₀ with h0 | hs
    · rw [h0]; simp only [pow_zero, mul_one]; nlinarith
    · have hmin := Nat.find_min hex (show a₀ - 1 < a₀ by omega)
      push Not at hmin
      have e : (1 / 4 : ℝ) ^ (a₀ - 1) = 4 * (1 / 4) ^ a₀ := by
        rw [hs]; simp only [Nat.succ_sub_one, pow_succ]; ring
      rw [e] at hmin
      linarith
  have hsingle : (1 / 4 : ℝ) ^ a₀ * S a₀ ≤ ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a * S a :=
    Finset.single_le_sum (f := fun a => (1 / 4 : ℝ) ^ a * S a)
      (fun a _ => mul_nonneg (by positivity) (hS a)) (Finset.mem_range.2 (by omega))
  calc V ^ 2 = V * V := sq V
    _ ≤ (4 * κ * (1 / 4) ^ a₀ * Mt) * (2 * S a₀) := mul_le_mul hVup hVS hV0 (by positivity)
    _ = 8 * κ * Mt * ((1 / 4) ^ a₀ * S a₀) := by ring
    _ ≤ 8 * κ * Mt * ((1 / 4) ^ m * P + ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a * S a) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 0 ≤ (1 / 4 : ℝ) ^ m * P := by positivity
        linarith

/-! ### Sums over the scales -/

theorem sum_succ_half_pow_le (N : ℕ) : ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * (1 / 2) ^ m ≤ 4 := by
  have e : ∀ n : ℕ, ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * (1 / 2) ^ m =
      4 - (2 * n + 4) * (1 / 2) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [e]; have : 0 ≤ (2 * (N : ℝ) + 4) * (1 / 2) ^ N := by positivity
  linarith

theorem sum_quarter_pow_le (N : ℕ) : ∑ m ∈ Finset.range N, (1 / 4 : ℝ) ^ m ≤ 4 / 3 := by
  have e : ∀ n : ℕ, ∑ m ∈ Finset.range n, (1 / 4 : ℝ) ^ m = 4 / 3 - 4 / 3 * (1 / 4) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [e]; have : 0 ≤ (1 / 4 : ℝ) ^ N := by positivity
  linarith

/-- `(a+1) 4^{-a} ≤ 2^{-a}`. -/
theorem succ_mul_quarter_pow_le (a : ℕ) : ((a : ℝ) + 1) * (1 / 4) ^ a ≤ (1 / 2) ^ a := by
  have h : ((a : ℝ) + 1) ≤ 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self
  calc ((a : ℝ) + 1) * (1 / 4) ^ a ≤ 2 ^ a * (1 / 4) ^ a :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = (1 / 2) ^ a := by rw [← mul_pow]; norm_num

/-- The coarse bands: `Σ_{m < M} Σ_{a ≤ m} 2^{-a} Σ_{m-a ≤ ℓ ≤ m} A_ℓ ≤ 4 Σ_{ℓ < M} A_ℓ`. -/
theorem coarse_box {A : ℕ → ℝ} (hA : ∀ ℓ, 0 ≤ A ℓ) (M : ℕ) :
    ∑ j ∈ Finset.range M, ∑ m ∈ Finset.range (j + 1),
        (1 / 2 : ℝ) ^ m * ∑ ℓ ∈ Finset.Ico (j - m) (j + 1), A ℓ ≤
      4 * ∑ ℓ ∈ Finset.range M, A ℓ := by
  set N := M
  set J := Finset.range M
  have hJN : ∀ j ∈ J, j < N := fun j hj => Finset.mem_range.1 hj
  set S := ∑ ℓ ∈ Finset.range N, A ℓ
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun ℓ _ => hA ℓ
  have hrefl : ∀ j m, m ≤ j →
      ∑ ℓ ∈ Finset.Ico (j - m) (j + 1), A ℓ = ∑ d ∈ Finset.range (m + 1), A (j - d) := by
    intro j m hm
    rw [Finset.sum_Ico_eq_sum_range, show j + 1 - (j - m) = m + 1 by omega,
      ← Finset.sum_range_reflect]
    exact Finset.sum_congr rfl fun d hd => by
      rw [Finset.mem_range] at hd; congr 1; omega
  set G : ℕ → ℕ → ℝ := fun j m =>
    if m ≤ j then (1 / 2 : ℝ) ^ m * ∑ d ∈ Finset.range (m + 1), A (j - d) else 0
  have hG0 : ∀ j m, 0 ≤ G j m := fun j m => by
    simp only [G]; split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hA _)
    · exact le_rfl
  have h1 : ∀ j ∈ J, ∑ m ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ m *
      ∑ ℓ ∈ Finset.Ico (j - m) (j + 1), A ℓ ≤ ∑ m ∈ Finset.range N, G j m := fun j hj => by
    have hsub : Finset.range (j + 1) ⊆ Finset.range N := fun m hm => by
      simp only [Finset.mem_range] at hm; simp only [Finset.mem_range]
      have := hJN j hj; omega
    calc _ = ∑ m ∈ Finset.range (j + 1), G j m := Finset.sum_congr rfl fun m hm => by
          simp only [Finset.mem_range] at hm
          simp only [G, show m ≤ j by omega, ↓reduceIte, hrefl j m (by omega)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hG0 j m
  have h2 : ∀ m ∈ Finset.range N, ∑ j ∈ J, G j m ≤ ((m : ℝ) + 1) * (1 / 2) ^ m * S := by
    intro m _
    have hd : ∀ d ∈ Finset.range (m + 1), ∑ j ∈ J.filter (m ≤ ·), A (j - d) ≤ S := by
      intro d hd
      rw [Finset.mem_range] at hd
      have hsub : J.filter (m ≤ ·) ⊆ Finset.Ico d N := fun j hj => by
        simp only [Finset.mem_filter] at hj; simp only [Finset.mem_Ico]
        have := hJN j hj.1; omega
      calc _ ≤ ∑ j ∈ Finset.Ico d N, A (j - d) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hA _
        _ = ∑ k ∈ Finset.range (N - d), A k := by
            rw [Finset.sum_Ico_eq_sum_range]; simp
        _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (Nat.sub_le N d)) fun _ _ _ => hA _
    calc ∑ j ∈ J, G j m = ∑ j ∈ J.filter (m ≤ ·), (1 / 2 : ℝ) ^ m *
          ∑ d ∈ Finset.range (m + 1), A (j - d) := by
          rw [Finset.sum_filter]
      _ = (1 / 2 : ℝ) ^ m * ∑ d ∈ Finset.range (m + 1), ∑ j ∈ J.filter (m ≤ ·), A (j - d) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (1 / 2 : ℝ) ^ m * ∑ d ∈ Finset.range (m + 1), S :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc _ ≤ ∑ j ∈ J, ∑ m ∈ Finset.range N, G j m := Finset.sum_le_sum h1
    _ = ∑ m ∈ Finset.range N, ∑ j ∈ J, G j m := Finset.sum_comm
    _ ≤ ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * (1 / 2) ^ m * S := Finset.sum_le_sum h2
    _ = (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * (1 / 2) ^ m) * S := by rw [Finset.sum_mul]
    _ ≤ 4 * S := mul_le_mul_of_nonneg_right (sum_succ_half_pow_le N) hS0

/-- The fine bands: `Σ_{j ∈ J} Σ_{j < ℓ < L} 4^ℓ 2^{-(ℓ-j)} B_ℓ ≤ Σ_{ℓ < L} 4^ℓ B_ℓ`. -/
theorem fine_box {B : ℕ → ℝ} (hB : ∀ ℓ, 0 ≤ B ℓ) (J : Finset ℕ) (L : ℕ) :
    ∑ j ∈ J, ∑ ℓ ∈ Finset.Ico (j + 1) L, (4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - j) * B ℓ ≤
      ∑ ℓ ∈ Finset.range L, (4 : ℝ) ^ ℓ * B ℓ := by
  set F : ℕ → ℕ → ℝ := fun j ℓ => if j < ℓ then (4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - j) * B ℓ else 0
  have hF0 : ∀ j ℓ, 0 ≤ F j ℓ := fun j ℓ => by
    simp only [F]; split_ifs
    · exact mul_nonneg (by positivity) (hB ℓ)
    · exact le_rfl
  have h1 : ∀ j ∈ J, ∑ ℓ ∈ Finset.Ico (j + 1) L, (4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - j) * B ℓ ≤
      ∑ ℓ ∈ Finset.range L, F j ℓ := fun j _ => by
    calc _ = ∑ ℓ ∈ Finset.Ico (j + 1) L, F j ℓ := Finset.sum_congr rfl fun ℓ hℓ => by
          simp only [Finset.mem_Ico] at hℓ; simp only [F, show j < ℓ by omega, ↓reduceIte]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => by
          simp only [Finset.mem_Ico] at hℓ; simp only [Finset.mem_range]; omega)
          fun ℓ _ _ => hF0 j ℓ
  have h2 : ∀ ℓ, ∑ j ∈ J, F j ℓ ≤ (4 : ℝ) ^ ℓ * B ℓ := fun ℓ => by
    have hg : ∑ j ∈ Finset.range ℓ, (1 / 2 : ℝ) ^ (ℓ - j) ≤ 1 := by
      rw [← Finset.sum_range_reflect]
      have e : ∀ d ∈ Finset.range ℓ, (1 / 2 : ℝ) ^ (ℓ - (ℓ - 1 - d)) = (1 / 2) ^ (d + 1) :=
        fun d hd => by rw [Finset.mem_range] at hd; congr 1; omega
      rw [Finset.sum_congr rfl e]
      have : ∀ n : ℕ, ∑ d ∈ Finset.range n, (1 / 2 : ℝ) ^ (d + 1) = 1 - (1 / 2) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      rw [this]; have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ℓ; linarith
    calc ∑ j ∈ J, F j ℓ = ∑ j ∈ J.filter (· < ℓ), (4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - j) * B ℓ := by
          rw [Finset.sum_filter]
      _ ≤ ∑ j ∈ Finset.range ℓ, (4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - j) * B ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
            simp only [Finset.mem_filter] at hj; exact Finset.mem_range.2 hj.2)
            fun j _ _ => mul_nonneg (by positivity) (hB ℓ)
      _ = (4 : ℝ) ^ ℓ * B ℓ * ∑ j ∈ Finset.range ℓ, (1 / 2 : ℝ) ^ (ℓ - j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (4 : ℝ) ^ ℓ * B ℓ * 1 :=
          mul_le_mul_of_nonneg_left hg (mul_nonneg (by positivity) (hB ℓ))
      _ = _ := mul_one _
  calc _ ≤ ∑ j ∈ J, ∑ ℓ ∈ Finset.range L, F j ℓ := Finset.sum_le_sum h1
    _ = ∑ ℓ ∈ Finset.range L, ∑ j ∈ J, F j ℓ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun ℓ _ => h2 ℓ

/-- The sum over the scales `m < M` of the bounds of one scale (after the factor `ε_m⁻²`). -/
theorem sum_scales_le (M N : ℕ) {B G : ℕ → ℝ} (hB : ∀ ℓ, 0 ≤ B ℓ) (hG : ∀ ℓ, 0 ≤ G ℓ) {H : ℝ}
    (hH : 0 ≤ H) :
    ∑ m ∈ Finset.range M, ((1 / 4) ^ m * H / 4 + ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a *
        (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * B ℓ +
          ∑ ℓ ∈ Finset.Ico (m + 1) N, 4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ))) ≤
      H / 3 + 4 * ∑ ℓ ∈ Finset.range M, B ℓ +
        16 / 3 * ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * G ℓ := by
  have i1 : ∑ m ∈ Finset.range M, (1 / 4 : ℝ) ^ m * H / 4 ≤ H / 3 := by
    have e : ∑ m ∈ Finset.range M, (1 / 4 : ℝ) ^ m * H / 4 =
        (∑ m ∈ Finset.range M, (1 / 4 : ℝ) ^ m) * H / 4 := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [e]; have := sum_quarter_pow_le M; nlinarith
  have i2 : ∑ m ∈ Finset.range M, ∑ a ∈ Finset.range (m + 1), (1 / 4 : ℝ) ^ a *
      ∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * B ℓ ≤
        4 * ∑ ℓ ∈ Finset.range M, B ℓ := by
    refine le_trans (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun a _ => ?_)
      (coarse_box hB M)
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((1 / 4 : ℝ) ^ a)]
    exact mul_le_mul_of_nonneg_right (succ_mul_quarter_pow_le a)
      (Finset.sum_nonneg fun ℓ _ => hB ℓ)
  have i3 : ∑ m ∈ Finset.range M, ∑ a ∈ Finset.range (m + 1), (1 / 4 : ℝ) ^ a *
      ∑ ℓ ∈ Finset.Ico (m + 1) N, 4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ) ≤
        16 / 3 * ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * G ℓ := by
    have hF : ∀ m, 0 ≤ ∑ ℓ ∈ Finset.Ico (m + 1) N, (4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ :=
      fun m => Finset.sum_nonneg fun ℓ _ => mul_nonneg (by positivity) (hG ℓ)
    calc _ ≤ ∑ m ∈ Finset.range M, 16 / 3 *
          ∑ ℓ ∈ Finset.Ico (m + 1) N, (4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          have := sum_quarter_pow_le (m + 1)
          nlinarith [hF m]
      _ ≤ 16 / 3 * ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * G ℓ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (fine_box hG _ N) (by norm_num)
  calc _ = ∑ m ∈ Finset.range M, (1 / 4 : ℝ) ^ m * H / 4 +
        (∑ m ∈ Finset.range M, ∑ a ∈ Finset.range (m + 1), (1 / 4 : ℝ) ^ a *
          ∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * B ℓ +
        ∑ m ∈ Finset.range M, ∑ a ∈ Finset.range (m + 1), (1 / 4 : ℝ) ^ a *
          ∑ ℓ ∈ Finset.Ico (m + 1) N, 4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ)) := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ H / 3 + (4 * ∑ ℓ ∈ Finset.range M, B ℓ +
          16 / 3 * ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * G ℓ) := add_le_add i1 (add_le_add i2 i3)
    _ = _ := by ring

end ClampedCone.Moments
