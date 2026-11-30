/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Mollifier
/-!
# Choice of scales ([CC] §6, Step 2)

With `L = log(1/h)`:
`k₁ = ⌊½ log₂(1/h)⌋`, `j₁ = ⌈log₂(C₂ L)⌉`, `j₂ = ⌊⅛ log₂(1/h)⌋ - 1` (`kOne`, `jOne`, `jTwo`),
and their properties for small `h` (`scales_eventually`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

def kOne (h : ℝ) : ℕ := ⌊Real.logb 2 (1 / h) / 2⌋₊
def jOne (C₂ h : ℝ) : ℕ := ⌈Real.logb 2 (C₂ * log (1 / h))⌉₊
def jTwo (h : ℝ) : ℕ := ⌊Real.logb 2 (1 / h) / 8⌋₊ - 1

theorem log_two_bounds_S : 1 / 2 < log 2 ∧ log 2 < 1 := by
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

theorem two_pow_eq_exp_S (n : ℕ) : (2 : ℝ) ^ n = exp (n * log 2) := by
  rw [exp_nat_mul, exp_log two_pos]

/-- `log₂ y ≤ 4√y`. -/
theorem logb_two_le_sqrt_S {y : ℝ} (hy : 0 < y) : logb 2 y ≤ 4 * √y := by
  have hl := log_two_bounds_S.1
  have h1 : log y ≤ 2 * √y := by
    have := log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
    rw [Real.log_sqrt hy.le] at this; linarith
  rw [logb, div_le_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg y]

/-- `h^{-a} = e^{aL}`, `L = log(1/h)`. -/
theorem rpow_neg_eq_exp {h : ℝ} (hh : 0 < h) (a : ℝ) : h ^ (-a) = exp (a * log (1 / h)) := by
  rw [rpow_def_of_pos hh, one_div, Real.log_inv]; congr 1; ring

theorem scalesM_of_large {C₂ h : ℝ} (hC₂ : 1 ≤ C₂) (hh : 0 < h) (h80 : 80 ≤ log (1 / h))
    (hbig : 160 ^ 2 * C₂ ≤ log (1 / h)) :
    1 ≤ log (1 / h) ∧ jOne C₂ h ≤ jTwo h ∧
    log (1 / h) / 20 ≤ ((jTwo h - jOne C₂ h + 1 : ℕ) : ℝ) ∧
    (1 / 2 : ℝ) ^ jOne C₂ h ≤ 1 / (C₂ * log (1 / h)) ∧
    (4 : ℝ) ^ jTwo h ≤ h ^ (-(1 / 4 : ℝ)) ∧ (2 : ℝ) ^ kOne h ≤ h ^ (-(1 / 2 : ℝ)) ∧
    log (1 / h) ≤ ((kOne h + 1 : ℕ) : ℝ) * (2 * log 2) ∧
    (4 : ℝ) ^ (kOne h + jTwo h) ≤ h ^ (-(5 / 4 : ℝ)) ∧
    (1 / 2 : ℝ) ^ jOne C₂ h ≤ 1 / 8 := by
  set L := log (1 / h) with hLdef
  have hl := log_two_bounds_S
  have hL0 : 0 < L := by linarith
  have hlb : Real.logb 2 (1 / h) = L / log 2 := rfl
  set a := L / log 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have haL : L ≤ a := by rw [ha, le_div_iff₀ (by linarith)]; nlinarith
  have hal : a * log 2 = L := by rw [ha]; field_simp
  -- `k₁`
  have hk₁ : kOne h = ⌊a / 2⌋₊ := by unfold kOne; rw [hlb]
  have hk₁le : (kOne h : ℝ) ≤ a / 2 := by rw [hk₁]; exact Nat.floor_le (by positivity)
  have hk₁ge : a / 2 < (kOne h : ℝ) + 1 := by rw [hk₁]; exact Nat.lt_floor_add_one _
  -- `j₂`
  have hj₂ : jTwo h = ⌊a / 8⌋₊ - 1 := by unfold jTwo; rw [hlb]
  have hj₂le : (jTwo h : ℝ) ≤ a / 8 := by
    rw [hj₂]
    exact (Nat.cast_le.2 (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hj₂ge : a / 8 - 2 < (jTwo h : ℝ) := by
    have h1 : (⌊a / 8⌋₊ : ℝ) ≤ (jTwo h : ℝ) + 1 := by
      rw [hj₂]; exact_mod_cast le_tsub_add
    have := Nat.lt_floor_add_one (a / 8)
    linarith
  -- `j₁`
  have hCL : 0 < C₂ * L := by positivity
  have hCL1 : 1 ≤ C₂ * L := by nlinarith
  have hj₁ge : C₂ * L ≤ (2 : ℝ) ^ jOne C₂ h := by
    have h1 := Nat.le_ceil (logb 2 (C₂ * L))
    rw [logb_le_iff_le_rpow (by norm_num) hCL] at h1
    rwa [Real.rpow_natCast] at h1
  have hj₁le : (jOne C₂ h : ℝ) ≤ 4 * √(C₂ * L) + 1 := by
    have h0 : 0 ≤ logb 2 (C₂ * L) := Real.logb_nonneg (by norm_num) hCL1
    have := Nat.ceil_lt_add_one h0
    have := logb_two_le_sqrt_S hCL
    unfold jOne; linarith
  have hsq : 4 * √(C₂ * L) ≤ L / 40 := by
    have hs : √(C₂ * L) = √C₂ * √L := Real.sqrt_mul (by linarith) L
    have hu : 160 * √C₂ ≤ √L := by
      rw [show (160 : ℝ) * √C₂ = √(160 ^ 2 * C₂) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hbig
    have hLs : √L * √L = L := Real.mul_self_sqrt hL0.le
    have hC0 : 0 ≤ √C₂ := Real.sqrt_nonneg _
    have hsL : 0 ≤ √L := Real.sqrt_nonneg _
    rw [hs]; nlinarith
  have hgap : L / 20 + (jOne C₂ h : ℝ) ≤ (jTwo h : ℝ) + 1 := by linarith
  have hj12 : jOne C₂ h ≤ jTwo h := by
    have : (jOne C₂ h : ℝ) ≤ jTwo h := by linarith
    exact_mod_cast this
  have hhalf : (1 / 2 : ℝ) ^ jOne C₂ h ≤ 1 / (C₂ * L) := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le hCL hj₁ge
  -- exponentials
  have h4j : (4 : ℝ) ^ jTwo h ≤ exp (L / 4) := by
    rw [show (4 : ℝ) ^ jTwo h = (2 : ℝ) ^ (2 * jTwo h) by rw [pow_mul]; norm_num,
      two_pow_eq_exp_S]
    refine exp_le_exp.2 ?_
    push_cast; nlinarith
  have h2k : (2 : ℝ) ^ kOne h ≤ exp (L / 2) := by
    rw [two_pow_eq_exp_S]
    refine exp_le_exp.2 ?_
    nlinarith
  refine ⟨by linarith, hj12, ?_, hhalf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_sub hj12]; push_cast; linarith
  · rw [rpow_neg_eq_exp hh]; convert h4j using 2; ring
  · rw [rpow_neg_eq_exp hh]; convert h2k using 2; ring
  · push_cast; nlinarith
  · rw [rpow_neg_eq_exp hh, pow_add,
      show (4 : ℝ) ^ kOne h = ((2 : ℝ) ^ kOne h) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      show 5 / 4 * L = L / 2 + L / 2 + L / 4 by ring, exp_add, exp_add, ← sq]
    gcongr
  · refine hhalf.trans ?_
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)


/-- The properties of the scales used in [CC] §§6–7, for `h` small (depending on `C₂ ≥ 1`):
`1 ≤ L`; `j₁ ≤ j₂`; `N_J = j₂ - j₁ + 1 ≥ L/20`; `2^{-j₁} ≤ 1/(C₂L)`; `4^{j₂} ≤ h^{-1/4}`;
`2^{k₁} ≤ h^{-1/2}`; `(k₁ + 1) · 2 log 2 ≥ L`; `4^{k₁+j₂} ≤ h^{-5/4}`, i.e. `ε_{k₁+j₂} ≥ h^{5/8}`;
`ε_{k+j} ≤ ρ_k/8` for `j ≥ j₁`. -/
theorem scales_eventually {C₂ : ℝ} (hC₂ : 1 ≤ C₂) : ∀ᶠ h in 𝓝[>] (0 : ℝ),
    1 ≤ log (1 / h) ∧ jOne C₂ h ≤ jTwo h ∧
    log (1 / h) / 20 ≤ ((jTwo h - jOne C₂ h + 1 : ℕ) : ℝ) ∧
    (1 / 2 : ℝ) ^ jOne C₂ h ≤ 1 / (C₂ * log (1 / h)) ∧
    (4 : ℝ) ^ jTwo h ≤ h ^ (-(1 / 4 : ℝ)) ∧ (2 : ℝ) ^ kOne h ≤ h ^ (-(1 / 2 : ℝ)) ∧
    log (1 / h) ≤ ((kOne h + 1 : ℕ) : ℝ) * (2 * log 2) ∧
    (4 : ℝ) ^ (kOne h + jTwo h) ≤ h ^ (-(5 / 4 : ℝ)) ∧
    (1 / 2 : ℝ) ^ jOne C₂ h ≤ 1 / 8 := by
  have hT : Tendsto (fun h : ℝ => log (1 / h)) (𝓝[>] 0) atTop := by
    have := tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
    refine this.congr fun h => ?_
    simp [one_div, Real.log_inv]
  filter_upwards [hT.eventually (eventually_ge_atTop 80),
    hT.eventually (eventually_ge_atTop (160 ^ 2 * C₂)), self_mem_nhdsWithin] with h h80 hbig hh
  exact scalesM_of_large hC₂ hh h80 hbig

end ClampedCone
