/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.MollifierBasic
import ClampedCone.Tools.DiffQuotient
/-!
# Mollified functions on sets ([CC] Lemma 4.2, (4.1))

[CC] Lemma 4.2 for the iterated mollification `P_{[m,N)}` and one step `ω_m *`
(`setIntegral_sq_Pm_le`, `setIntegral_step_sq_le`, `setIntegral_sq_sub_mollStep_le`,
`setIntegral_varW_le`; with `Y = ℝ²` the last one is the Poincaré inequality (4.1)), and the same
bound with the cumulative kernel `Ω_m` in place of `ω_m` (`setIntegral_sq_Pm_sub_le`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

open Conv

theorem hasCompactSupport_sq' {g : E2 → ℝ} (hgc : HasCompactSupport g) :
    HasCompactSupport (fun x => g x ^ 2) :=
  hgc.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num)

/-- [CC] Lemma 4.2(i), pointwise: `|P_m g|² ≤ P_m |g|²` (Jensen). -/
theorem sq_mollIter_le (ker : Kernel) {g : E2 → ℝ} (hg : Continuous g) :
    ∀ k m (x : E2), mollIter ker m k g x ^ 2 ≤ mollIter ker m k (fun y => g y ^ 2) x
  | 0, _, _ => le_rfl
  | k + 1, m, x => by
      rw [mollIter_succ, mollIter_succ]
      refine (sq_conv_le (ker.continuous_scaled m) (ker.hasCompactSupport_scaled m)
        (ker.scaled_nonneg m) (ker.integral_scaled m) (continuous_mollIter ker hg k (m + 1))
        x).trans ?_
      exact conv_mono (ker.continuous_scaled m) (ker.hasCompactSupport_scaled m)
        (ker.scaled_nonneg m) ((continuous_mollIter ker hg k (m + 1)).pow 2)
        (continuous_mollIter ker (hg.pow 2) k (m + 1)) (sq_mollIter_le ker hg k (m + 1)) x

theorem sq_Pm_le (ker : Kernel) (m N : ℕ) {g : E2 → ℝ} (hg : Continuous g) (x : E2) :
    Pm ker m N g x ^ 2 ≤ Pm ker m N (fun y => g y ^ 2) x :=
  sq_mollIter_le ker hg _ _ x

theorem setIntegral_sq_mollIter_le (ker : Kernel) {g : E2 → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (k : ℕ) : ∀ (m : ℕ) (Y : Set E2), MeasurableSet Y → ∀ r : ℝ,
      epsM m / 2 - epsM (m + k) / 2 < r →
      ∫ x in Y, mollIter ker m k g x ^ 2 ≤ ∫ x in thickening r Y, g x ^ 2 := by
  have hg2 : IntegrableOn (fun x => g x ^ 2) univ := ((hg.pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_sq' hgc)).integrableOn
  induction k with
  | zero =>
    intro m Y hY r hr
    simp only [add_zero, sub_self] at hr
    rw [show mollIter ker m 0 g = g from rfl]
    exact setIntegral_mono_set (hg2.mono_set (subset_univ _))
      (Eventually.of_forall fun x => sq_nonneg _) (self_subset_thickening hr Y).eventuallySubset
  | succ k ih =>
    intro m Y hY r hr
    have hG := continuous_mollIter ker hg k (m + 1)
    have hGc := hasCompactSupport_mollIter ker hgc k (m + 1)
    have hG2c : HasCompactSupport fun y => mollIter ker (m + 1) k g y ^ 2 :=
      hasCompactSupport_sq' hGc
    have hC := continuous_conv (ker.continuous_scaled m) (ker.hasCompactSupport_scaled m) hG
    have hCc := conv_hasCompactSupport (ker.hasCompactSupport_scaled m) hGc
    have hC2 := continuous_conv (ker.continuous_scaled m) (ker.hasCompactSupport_scaled m)
      (hG.pow 2)
    have hC2c := conv_hasCompactSupport (ker.hasCompactSupport_scaled m) hG2c
    rw [mollIter_succ]
    have step1 : ∫ x in Y, conv (ker.scaled m) (mollIter ker (m + 1) k g) x ^ 2 ≤
        ∫ x in Y, conv (ker.scaled m) (fun y => mollIter ker (m + 1) k g y ^ 2) x := by
      refine setIntegral_mono ?_ ?_ fun x => sq_conv_le (ker.continuous_scaled m)
        (ker.hasCompactSupport_scaled m) (ker.scaled_nonneg m) (ker.integral_scaled m) hG x
      · exact ((hC.pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq' hCc)).integrableOn
      · exact (hC2.integrable_of_hasCompactSupport hC2c).integrableOn
    have step2 : ∫ x in Y, conv (ker.scaled m) (fun y => mollIter ker (m + 1) k g y ^ 2) x ≤
        ∫ x in thickening (epsM m / 4) Y, mollIter ker (m + 1) k g x ^ 2 :=
      setIntegral_conv_le (ker.continuous_scaled m) (ker.scaled_nonneg m)
        (ker.scaled_eq_zero' m) (ker.integral_scaled m) (hG.pow 2) hG2c
        (fun _ => sq_nonneg _) hY
    have step3 : ∫ x in thickening (epsM m / 4) Y, mollIter ker (m + 1) k g x ^ 2 ≤
        ∫ x in thickening (r - epsM m / 4) (thickening (epsM m / 4) Y), g x ^ 2 := by
      refine ih (m + 1) _ isOpen_thickening.measurableSet _ ?_
      rw [epsM_succ, show m + 1 + k = m + (k + 1) by ring]
      linarith
    have step4 : ∫ x in thickening (r - epsM m / 4) (thickening (epsM m / 4) Y), g x ^ 2 ≤
        ∫ x in thickening r Y, g x ^ 2 := by
      refine setIntegral_mono_set (hg2.mono_set (subset_univ _))
        (Eventually.of_forall fun x => sq_nonneg _) ?_
      refine ((thickening_thickening_subset _ _ Y).trans ?_).eventuallySubset
      rw [sub_add_cancel]
    linarith

/-- [CC] Lemma 4.2(i): `∫_Y |P_m g|² ≤ ∫_{Y + B_{ε_m/2}} |g|²`. -/
theorem setIntegral_sq_Pm_le (ker : Kernel) (m N : ℕ) {g : E2 → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) {Y : Set E2} (hY : MeasurableSet Y) :
    ∫ x in Y, Pm ker m N g x ^ 2 ≤ ∫ x in thickening (epsM m / 2) Y, g x ^ 2 :=
  setIntegral_sq_mollIter_le ker hg hgc _ m Y hY _ (by have := epsM_pos (m + (N - m)); linarith)

/-- [CC] Lemma 4.2(ii): `∫_Y ∫ ω_m(x-y)|φ(y) - φ(x)|² ≤ ε_m²/16 ∫_{Y + B_{ε_m/4}} |∇φ|²`. -/
theorem setIntegral_step_sq_le (ker : Kernel) (m : ℕ) {φ : E2 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {Y : Set E2} (hY : MeasurableSet Y) :
    ∫ x in Y, ∫ y, ker.scaled m (x - y) * (φ y - φ x) ^ 2 ≤
      epsM m ^ 2 / 16 * ∫ x in thickening (epsM m / 4) Y, (pd 0 φ x ^ 2 + pd 1 φ x ^ 2) := by
  have h := setIntegral_kernel_diff_sq_le (ker.continuous_scaled m) (ker.scaled_nonneg m)
    (ker.scaled_eq_zero' m) (ker.integral_scaled m) hφ hφc hY
  rw [div_pow] at h; norm_num at h
  exact h

/-- [CC] Lemma 4.2(ii), second part: the same bound for `∫_Y |φ - ω_m * φ|²`. -/
theorem setIntegral_sq_sub_mollStep_le (ker : Kernel) (m : ℕ) {φ : E2 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {Y : Set E2} (hY : MeasurableSet Y) :
    ∫ x in Y, (φ x - mollStep ker m φ x) ^ 2 ≤
      epsM m ^ 2 / 16 * ∫ x in thickening (epsM m / 4) Y, (pd 0 φ x ^ 2 + pd 1 φ x ^ 2) := by
  refine le_trans ?_ (setIntegral_step_sq_le ker m hφ hφc hY)
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    (integrable_kernel_diff_sq (ker.continuous_scaled m) (ker.scaled_eq_zero' m) hφ.continuous
      hφc _ Measure.restrict_le_self)
    (Eventually.of_forall fun x => sq_sub_conv_le (ker.continuous_scaled m)
      (ker.hasCompactSupport_scaled m) (ker.scaled_nonneg m) (ker.integral_scaled m)
      hφ.continuous x)

/-- [CC] Lemma 4.2(ii), third part, for families: `∫_Y Var^ω_m φ ≤ ε_m²/16 ∫_{Y+B} |∇φ|²`. -/
theorem setIntegral_varW_le {ι : Type*} [Fintype ι] (ker : Kernel) (m : ℕ) {φ : ι → E2 → ℝ}
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) (hφc : ∀ i, HasCompactSupport (φ i)) {Y : Set E2}
    (hY : MeasurableSet Y) :
    ∫ x in Y, varW ker m φ x ≤
      epsM m ^ 2 / 16 * ∫ x in thickening (epsM m / 4) Y,
        ∑ i, (pd 0 (φ i) x ^ 2 + pd 1 (φ i) x ^ 2) := by
  have hint : ∀ i, Integrable (fun x => ∫ y, ker.scaled m (x - y) * (φ i y - φ i x) ^ 2)
      (volume.restrict Y) := fun i =>
    integrable_kernel_diff_sq (ker.continuous_scaled m) (ker.scaled_eq_zero' m)
      (hφ i).continuous (hφc i) _ Measure.restrict_le_self
  have hpt : ∀ x, varW ker m φ x ≤ ∑ i, ∫ y, ker.scaled m (x - y) * (φ i y - φ i x) ^ 2 := by
    intro x
    have hw : Integrable fun y => ker.scaled m (x - y) :=
      (ker.integrable_scaled m).comp_sub_left x
    have hw1 : ∫ y, ker.scaled m (x - y) = 1 := by
      rw [integral_sub_left_eq_self (ker.scaled m) volume x, ker.integral_scaled]
    have hcs : HasCompactSupport fun y => ker.scaled m (x - y) :=
      (ker.hasCompactSupport_scaled m).comp_homeomorph (Homeomorph.subLeft x)
    have hi : ∀ {f : E2 → ℝ}, Continuous f →
        Integrable fun y => ker.scaled m (x - y) * f y := fun hf =>
      (((ker.continuous_scaled m).comp (continuous_const.sub continuous_id)).mul
        hf).integrable_of_hasCompactSupport hcs.mul_right
    unfold varW
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hi (f := fun y => (φ i y - mollStep ker m (φ i) x) ^ 2)
      (((hφ i).continuous.sub continuous_const).pow 2)]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := integral_weight_sub_mean_sq_le (w := fun y => ker.scaled m (x - y))
      (f := φ i) hw1 hw (hi (hφ i).continuous) (hi ((hφ i).continuous.pow 2)) (φ i x)
    have hc : mollStep ker m (φ i) x = ∫ y, ker.scaled m (x - y) * φ i y := conv_eq_swap _ _ _
    rw [hc]; exact h
  calc ∫ x in Y, varW ker m φ x
      ≤ ∫ x in Y, ∑ i, ∫ y, ker.scaled m (x - y) * (φ i y - φ i x) ^ 2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => integral_nonneg fun y =>
          mul_nonneg (ker.scaled_nonneg m _) (Finset.sum_nonneg fun i _ => sq_nonneg _))
          (integrable_finsetSum _ fun i _ => hint i) (Eventually.of_forall hpt)
    _ = ∑ i, ∫ x in Y, ∫ y, ker.scaled m (x - y) * (φ i y - φ i x) ^ 2 :=
        integral_finsetSum _ fun i _ => hint i
    _ ≤ ∑ i, epsM m ^ 2 / 16 * ∫ x in thickening (epsM m / 4) Y,
          (pd 0 (φ i) x ^ 2 + pd 1 (φ i) x ^ 2) :=
        Finset.sum_le_sum fun i _ => setIntegral_step_sq_le ker m (hφ i) (hφc i) hY
    _ = _ := by
        rw [← Finset.mul_sum, integral_finsetSum]
        intro i _
        exact ((continuous_gradSq (hφ i)).integrable_of_hasCompactSupport
          (hasCompactSupport_gradSq (hφc i))).integrableOn

/-- The same argument with `Ω_m` (support `B_{ε_m/2}`) in place of `ω_m` ([CC] §6, Step 5):
`∫_Y |P_{[m,N)} φ - φ|² ≤ ε_m²/4 ∫_{Y + B_{ε_m/2}} |∇φ|²`. -/
theorem setIntegral_sq_Pm_sub_le (ker : Kernel) (m N : ℕ) {φ : E2 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) {Y : Set E2} (hY : MeasurableSet Y) :
    ∫ x in Y, (Pm ker m N φ x - φ x) ^ 2 ≤
      epsM m ^ 2 / 4 * ∫ x in thickening (epsM m / 2) Y, (pd 0 φ x ^ 2 + pd 1 φ x ^ 2) := by
  rcases le_or_gt N m with hNm | hmN
  · rw [Pm_of_le ker hNm]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    exact mul_nonneg (by positivity) (setIntegral_nonneg isOpen_thickening.measurableSet
      fun x _ => gradSq_nonneg φ x)
  set Ω := OmegaK ker m (N - m - 1)
  have hΩ := continuous_OmegaK ker m (N - m - 1)
  have hΩc := hasCompactSupport_OmegaK ker m (N - m - 1)
  have hΩ0 := OmegaK_nonneg ker (N - m - 1) m
  have hΩ1 := integral_OmegaK ker (N - m - 1) m
  have hΩr := OmegaK_eq_zero' ker m (N - m - 1)
  have h := setIntegral_kernel_diff_sq_le hΩ hΩ0 hΩr hΩ1 hφ hφc hY
  rw [div_pow] at h; norm_num at h
  refine le_trans ?_ h
  rw [Pm_eq_conv ker hmN hφ.continuous]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    (integrable_kernel_diff_sq hΩ hΩr hφ.continuous hφc _ Measure.restrict_le_self)
    (Eventually.of_forall fun x => ?_)
  dsimp only
  exact le_of_eq_of_le (by ring) (sq_sub_conv_le hΩ hΩc hΩ0 hΩ1 hφ.continuous x)

end ClampedCone
