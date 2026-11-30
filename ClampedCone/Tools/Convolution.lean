/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Mollifier
/-!
# Convolution with compactly supported kernels

Generic tools for `MollifierBasic`, `Localization`, `Amplitude`: continuity, linearity,
monotonicity and locality of `conv φ g` for a continuous kernel `φ` with compact support and a
continuous `g`;
derivatives of convolutions; Jensen's inequality for weights; integrability on products;
translation of set integrals.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Conv

theorem conv_eq_convolution (φ g : E2 → ℝ) :
    conv φ g = convolution φ g (ContinuousLinearMap.mul ℝ ℝ) volume := rfl

theorem hasCompactSupport_of_eq_zero {φ : E2 → ℝ} {r : ℝ} (h : ∀ x, r ≤ ‖x‖ → φ x = 0) :
    HasCompactSupport φ :=
  HasCompactSupport.intro (isCompact_closedBall 0 r) fun x hx => h x (by
    rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)

theorem exists_radius_of_hasCompactSupport {φ : E2 → ℝ} (h : HasCompactSupport φ) :
    ∃ R, 0 ≤ R ∧ ∀ x, φ x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  exact (mem_closedBall_zero_iff.1 (hR (subset_tsupport _ hx))).trans (le_max_left _ _)

theorem exists_abs_le_of_cc {φ : E2 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ M, 0 ≤ M ∧ ∀ x, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := IsCc.exists_bound ⟨hφ, hφc⟩
  exact ⟨max M 0, le_max_right _ _, fun x => (hM x).trans (le_max_left _ _)⟩

theorem integrable_indicator_closedBall (R c : ℝ) :
    Integrable ((closedBall (0 : E2) R).indicator fun _ => c) :=
  (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const (measure_closedBall_lt_top).ne)

theorem indicator_closedBall_nonneg {R c : ℝ} (hc : 0 ≤ c) (x : E2) :
    0 ≤ (closedBall (0 : E2) R).indicator (fun _ => c) x :=
  Set.indicator_nonneg (fun _ _ => hc) x

theorem indicator_closedBall_eq {R c : ℝ} {x : E2} (hx : ‖x‖ ≤ R) :
    (closedBall (0 : E2) R).indicator (fun _ => c) x = c := by
  rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 hx)]

/-- Integrability on a product from a product bound. -/
theorem integrable_prod_of_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {F : α × β → ℝ}
    (hF : AEStronglyMeasurable F (μ.prod ν)) {a : α → ℝ} {b : β → ℝ} (ha : Integrable a μ)
    (hb : Integrable b ν) (h : ∀ p, |F p| ≤ a p.1 * b p.2) : Integrable F (μ.prod ν) :=
  (ha.mul_prod hb).mono' hF (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]; exact h p)

theorem integrable_conv_integrand {φ g : E2 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hg : Continuous g) (x : E2) : Integrable (fun y => φ y * g (x - y)) :=
  (hφ.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (hφc.mul_right (f' := fun y => g (x - y)))

theorem continuous_conv {φ g : E2 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hg : Continuous g) : Continuous (conv φ g) :=
  hφc.continuous_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hφ
    hg.locallyIntegrable

theorem conv_add {φ g g' : E2 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hg : Continuous g) (hg' : Continuous g') (x : E2) :
    conv φ (fun y => g y + g' y) x = conv φ g x + conv φ g' x := by
  unfold conv
  simp_rw [mul_add]
  exact integral_add (integrable_conv_integrand hφ hφc hg x)
    (integrable_conv_integrand hφ hφc hg' x)

theorem conv_sub {φ g g' : E2 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hg : Continuous g) (hg' : Continuous g') (x : E2) :
    conv φ (fun y => g y - g' y) x = conv φ g x - conv φ g' x := by
  unfold conv
  simp_rw [mul_sub]
  exact integral_sub (integrable_conv_integrand hφ hφc hg x)
    (integrable_conv_integrand hφ hφc hg' x)

theorem conv_smul (φ g : E2 → ℝ) (c : ℝ) (x : E2) :
    conv φ (fun y => c * g y) x = c * conv φ g x := by
  unfold conv
  simp_rw [mul_left_comm (φ _) c]
  exact integral_const_mul c _

theorem conv_const {φ : E2 → ℝ} (h1 : ∫ x, φ x = 1) (c : ℝ) (x : E2) :
    conv φ (fun _ => c) x = c := by
  unfold conv; rw [integral_mul_const, h1, one_mul]

theorem conv_mono {φ g g' : E2 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hg : Continuous g) (hg' : Continuous g') (h : ∀ y, g y ≤ g' y)
    (x : E2) : conv φ g x ≤ conv φ g' x :=
  integral_mono (integrable_conv_integrand hφ hφc hg x) (integrable_conv_integrand hφ hφc hg' x)
    fun y => mul_le_mul_of_nonneg_left (h _) (hφ0 y)

theorem conv_finset_sum {ι : Type*} (s : Finset ι) {φ : E2 → ℝ} {g : ι → E2 → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hg : ∀ i, Continuous (g i)) (x : E2) :
    conv φ (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, conv φ (g i) x := by
  unfold conv
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s fun i _ => integrable_conv_integrand hφ hφc (hg i) x

/-- `conv φ g x = ∫ φ(x - y) g(y) dy`. -/
theorem conv_eq_swap (φ g : E2 → ℝ) (x : E2) : conv φ g x = ∫ y, φ (x - y) * g y := by
  unfold conv
  rw [← integral_sub_left_eq_self (fun y => φ y * g (x - y)) volume x]
  simp

theorem conv_hasCompactSupport {φ g : E2 → ℝ} (hφc : HasCompactSupport φ)
    (hgc : HasCompactSupport g) : HasCompactSupport (conv φ g) :=
  HasCompactSupport.convolution (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hφc hgc

/-! ### Second moments for weights -/

/-- `∫ w (f - a)² = ∫ w f² - 2 a ∫ w f + a²` for a weight `w` with `∫ w = 1`. -/
theorem integral_weight_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {w f : α → ℝ}
    (hw1 : ∫ t, w t ∂μ = 1) (hwi : Integrable w μ) (hwf : Integrable (fun t => w t * f t) μ)
    (hwf2 : Integrable (fun t => w t * f t ^ 2) μ) (a : ℝ) :
    ∫ t, w t * (f t - a) ^ 2 ∂μ =
      (∫ t, w t * f t ^ 2 ∂μ) - 2 * a * (∫ t, w t * f t ∂μ) + a ^ 2 := by
  have e : ∀ t, w t * (f t - a) ^ 2 = w t * f t ^ 2 - 2 * a * (w t * f t) + a ^ 2 * w t :=
    fun t => by ring
  simp_rw [e]
  calc ∫ t, (w t * f t ^ 2 - 2 * a * (w t * f t) + a ^ 2 * w t) ∂μ
      = (∫ t, (w t * f t ^ 2 - 2 * a * (w t * f t)) ∂μ) + ∫ t, a ^ 2 * w t ∂μ :=
        integral_add (hwf2.sub (hwf.const_mul _)) (hwi.const_mul _)
    _ = _ := by
        rw [integral_sub hwf2 (hwf.const_mul _), integral_const_mul, integral_const_mul, hw1,
          mul_one]

/-- Jensen: `(∫ w f)² ≤ ∫ w f²` for a nonnegative weight with `∫ w = 1`. -/
theorem sq_integral_weight_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {w f : α → ℝ}
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∫ t, w t ∂μ = 1) (hwi : Integrable w μ)
    (hwf : Integrable (fun t => w t * f t) μ) (hwf2 : Integrable (fun t => w t * f t ^ 2) μ) :
    (∫ t, w t * f t ∂μ) ^ 2 ≤ ∫ t, w t * f t ^ 2 ∂μ := by
  have h := integral_weight_sub_sq hw1 hwi hwf hwf2 (∫ t, w t * f t ∂μ)
  have h0 : 0 ≤ ∫ t, w t * (f t - ∫ t, w t * f t ∂μ) ^ 2 ∂μ :=
    integral_nonneg fun t => mul_nonneg (hw t) (sq_nonneg _)
  nlinarith

/-- The variance is at most the second moment about any point. -/
theorem integral_weight_sub_mean_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w f : α → ℝ} (hw1 : ∫ t, w t ∂μ = 1) (hwi : Integrable w μ)
    (hwf : Integrable (fun t => w t * f t) μ) (hwf2 : Integrable (fun t => w t * f t ^ 2) μ)
    (a : ℝ) :
    ∫ t, w t * (f t - ∫ t, w t * f t ∂μ) ^ 2 ∂μ ≤ ∫ t, w t * (f t - a) ^ 2 ∂μ := by
  rw [integral_weight_sub_sq hw1 hwi hwf hwf2, integral_weight_sub_sq hw1 hwi hwf hwf2]
  nlinarith [sq_nonneg ((∫ t, w t * f t ∂μ) - a)]

/-- Jensen for a convolution: `(φ * g)² ≤ φ * g²`. -/
theorem sq_conv_le {φ g : E2 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (h1 : ∫ x, φ x = 1) (hg : Continuous g) (x : E2) :
    conv φ g x ^ 2 ≤ conv φ (fun y => g y ^ 2) x :=
  sq_integral_weight_le (w := φ) (f := fun y => g (x - y)) hφ0 h1
    (hφ.integrable_of_hasCompactSupport hφc) (integrable_conv_integrand hφ hφc hg x)
    (integrable_conv_integrand hφ hφc (hg.pow 2) x)

/-! ### Translations and thickenings -/

theorem setIntegral_comp_add_le {H : E2 → ℝ} (hH : Continuous H) (hHc : HasCompactSupport H)
    (hH0 : ∀ x, 0 ≤ H x) {Y : Set E2} (hY : MeasurableSet Y) {r : ℝ} {v : E2} (hv : ‖v‖ < r) :
    ∫ x in Y, H (x + v) ≤ ∫ x in thickening r Y, H x := by
  have hHi : Integrable H := hH.integrable_of_hasCompactSupport hHc
  rw [← integral_indicator hY, ← integral_indicator isOpen_thickening.measurableSet,
    ← integral_sub_right_eq_self (Y.indicator fun x => H (x + v)) v]
  refine integral_mono ?_ (hHi.indicator isOpen_thickening.measurableSet) fun x => ?_
  · exact ((hHi.comp_add_right v).indicator hY).comp_sub_right v
  · by_cases hx : x - v ∈ Y
    · rw [Set.indicator_of_mem hx, sub_add_cancel, Set.indicator_of_mem]
      exact mem_thickening_iff.2 ⟨x - v, hx, by rw [dist_eq_norm, sub_sub_cancel]; exact hv⟩
    · rw [Set.indicator_of_notMem hx]
      exact Set.indicator_nonneg (fun y _ => hH0 y) x

/-- `∫_Y φ * H ≤ ∫_{Y + B_r} H` for a probability kernel `φ` supported in `B_r` and `H ≥ 0`. -/
theorem setIntegral_conv_le {φ H : E2 → ℝ} {r : ℝ} (hφ : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφr : ∀ x, r ≤ ‖x‖ → φ x = 0) (h1 : ∫ x, φ x = 1) (hH : Continuous H)
    (hHc : HasCompactSupport H) (hH0 : ∀ x, 0 ≤ H x) {Y : Set E2} (hY : MeasurableSet Y) :
    ∫ x in Y, conv φ H x ≤ ∫ x in thickening r Y, H x := by
  have hφc := hasCompactSupport_of_eq_zero hφr
  obtain ⟨RH, hRH0, hRH⟩ := exists_radius_of_hasCompactSupport hHc
  obtain ⟨MH, hMH0, hMH⟩ := exists_abs_le_of_cc hH hHc
  have hint : Integrable (Function.uncurry fun x y => φ y * H (x - y))
      ((volume.restrict Y).prod volume) := by
    refine integrable_prod_of_le (a := (closedBall (0 : E2) (RH + r)).indicator fun _ => MH)
      (b := fun y => |φ y|) ?_ ((integrable_indicator_closedBall _ _).restrict)
      (hφ.integrable_of_hasCompactSupport hφc).abs fun p => ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · obtain ⟨x, y⟩ := p
      simp only [Function.uncurry_apply_pair, abs_mul]
      by_cases hy : φ y = 0
      · simp [hy]
      by_cases hxy : H (x - y) = 0
      · rw [hxy]; simp only [abs_zero, mul_zero]
        exact mul_nonneg (indicator_closedBall_nonneg hMH0 _) (abs_nonneg _)
      have hy' : ‖y‖ < r := by
        by_contra hc; exact hy (hφr y (not_lt.1 hc))
      have hx : ‖x‖ ≤ RH + r := by
        have := hRH _ hxy
        calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ RH + r := by linarith
      rw [indicator_closedBall_eq hx, mul_comm]
      exact mul_le_mul_of_nonneg_right (hMH _) (abs_nonneg _)
  unfold conv
  rw [integral_integral_swap hint]
  have hT0 : 0 ≤ ∫ x in thickening r Y, H x := setIntegral_nonneg
    isOpen_thickening.measurableSet fun x _ => hH0 x
  calc ∫ y, ∫ x in Y, φ y * H (x - y) = ∫ y, φ y * ∫ x in Y, H (x - y) := by
        congr 1; funext y; exact integral_const_mul _ _
    _ ≤ ∫ y, φ y * ∫ x in thickening r Y, H x := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (hφ0 y)
          (setIntegral_nonneg hY fun x _ => hH0 _))
          ((hφ.integrable_of_hasCompactSupport hφc).mul_const _) (Eventually.of_forall fun y => ?_)
        by_cases hy : φ y = 0
        · simp [hy]
        refine mul_le_mul_of_nonneg_left ?_ (hφ0 y)
        have hy' : ‖-y‖ < r := by
          rw [norm_neg]; by_contra hc; exact hy (hφr y (not_lt.1 hc))
        simpa only [sub_eq_add_neg] using setIntegral_comp_add_le hH hHc hH0 hY hy'
    _ = ∫ x in thickening r Y, H x := by rw [integral_mul_const, h1, one_mul]

/-! ### Derivatives of convolutions -/

theorem contDiff_conv_left {φ g : E2 → ℝ} {n : ℕ∞} (hφ : ContDiff ℝ n φ)
    (hφc : HasCompactSupport φ) (hg : Continuous g) : ContDiff ℝ n (conv φ g) :=
  hφc.contDiff_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hφ
    hg.locallyIntegrable

/-- The derivative falls on the kernel: `∂ₖ(φ * g) = ∂ₖφ * g`. -/
theorem pd_conv_left {φ g : E2 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hg : Continuous g) (k : Fin 2) (x : E2) : pd k (conv φ g) x = conv (pd k φ) g x := by
  have h := hφc.hasFDerivAt_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hφ
    hg.locallyIntegrable x
  unfold pd
  rw [conv_eq_convolution, h.fderiv, convolution_def, ContinuousLinearMap.integral_apply]
  · simp [conv]
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((ContinuousLinearMap.mul ℝ ℝ).precompL E2).continuous₂.comp₂
        (hφ.continuous_fderiv one_ne_zero) (hg.comp (continuous_const.sub continuous_id))
    · refine (hφc.fderiv ℝ).mono fun t ht => ?_
      intro h0; apply ht; simp [h0]

theorem hasFDerivAt_conv_right {φ g : E2 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hg : ContDiff ℝ 1 g) (x₀ : E2) :
    HasFDerivAt (conv φ g) (∫ y, φ y • fderiv ℝ g (x₀ - y)) x₀ := by
  obtain ⟨R, hR0, hR⟩ := exists_radius_of_hasCompactSupport hφc
  have hDg : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (R + 1)).exists_bound_of_continuousOn
    hDg.continuousOn
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x y => φ y * g (x - y))
    (F' := fun x y => φ y • fderiv ℝ g (x - y)) (bound := fun y => |φ y| * M)
    (ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (integrable_conv_integrand hφ hφc hg.continuous x).aestronglyMeasurable
  · exact integrable_conv_integrand hφ hφc hg.continuous x₀
  · exact (hφ.smul (hDg.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine Eventually.of_forall fun y x hx => ?_
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hy : φ y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_left (hM _ ?_) (abs_nonneg _)
    rw [mem_closedBall, dist_eq_norm]
    have := hR y hy
    rw [mem_ball, dist_eq_norm] at hx
    calc ‖x - y - x₀‖ = ‖(x - x₀) - y‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ R + 1 := by linarith
  · exact (hφ.integrable_of_hasCompactSupport hφc).abs.mul_const M
  · refine Eventually.of_forall fun y x _ => ?_
    have : HasFDerivAt (fun x => g (x - y)) (fderiv ℝ g (x - y)) x := by
      have h1 : HasFDerivAt (fun x : E2 => x - y) (ContinuousLinearMap.id ℝ E2) x :=
        (hasFDerivAt_id x).sub_const y
      have h2 := (hgd (x - y)).hasFDerivAt.comp x h1
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    exact this.const_mul (φ y)

/-- The derivative falls on the function: `∂ₖ(φ * g) = φ * ∂ₖg`. -/
theorem pd_conv_right {φ g : E2 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hg : ContDiff ℝ 1 g) (k : Fin 2) (x : E2) : pd k (conv φ g) x = conv φ (pd k g) x := by
  unfold pd
  rw [(hasFDerivAt_conv_right hφ hφc hg x).fderiv, ContinuousLinearMap.integral_apply]
  · simp [conv]
  · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact hφ.smul ((hg.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id))
    · exact hφc.smul_right

/-- `‖D(φ * g)‖ ≤ |Dφ| * |g|`. -/
theorem norm_fderiv_conv_left_le {φ g : E2 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hg : Continuous g) (x : E2) :
    ‖fderiv ℝ (conv φ g) x‖ ≤ conv (fun t => ‖fderiv ℝ φ t‖) (fun y => |g y|) x := by
  have h := hφc.hasFDerivAt_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hφ
    hg.locallyIntegrable x
  rw [conv_eq_convolution, h.fderiv, convolution_def]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  unfold conv
  congr 1; funext t
  have : ((ContinuousLinearMap.mul ℝ ℝ).precompL E2 (fderiv ℝ φ t)) (g (x - t)) =
      g (x - t) • fderiv ℝ φ t := by
    ext v; simp [mul_comm]
  rw [this, norm_smul, Real.norm_eq_abs, mul_comm]

/-- Associativity: `φ * (ψ * g) = (φ * ψ) * g`. -/
theorem conv_assoc {φ ψ g : E2 → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hg : Continuous g) (x₀ : E2) :
    conv φ (conv ψ g) x₀ = conv (conv φ ψ) g x₀ := by
  obtain ⟨Rφ, hRφ0, hRφ⟩ := exists_radius_of_hasCompactSupport hφc
  obtain ⟨Rψ, hRψ0, hRψ⟩ := exists_radius_of_hasCompactSupport hψc
  obtain ⟨Mψ, hMψ0, hMψ⟩ := exists_abs_le_of_cc hψ hψc
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall x₀ (Rφ + Rψ)).exists_bound_of_continuousOn
    hg.continuousOn
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg x₀ (mem_closedBall_self (by positivity)))
  rw [conv_eq_convolution, conv_eq_convolution, conv_eq_convolution, conv_eq_convolution]
  refine (convolution_assoc' (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (fun a b c => by simp [mul_assoc])
    (Eventually.of_forall fun y => (hφc.convolutionExists_left _ hφ hψ.locallyIntegrable) y)
    (Eventually.of_forall fun y => (hψc.convolutionExists_left _ hψ hg.locallyIntegrable) y)
    ?_).symm
  refine integrable_prod_of_le
    (a := (closedBall (0 : E2) (Rφ + Rψ)).indicator fun _ => Mψ * Mg) (b := fun y => |φ y|) ?_
    (integrable_indicator_closedBall _ _) (hφ.integrable_of_hasCompactSupport hφc).abs
    fun p => ?_
  · exact Continuous.aestronglyMeasurable (by
      simp only [Function.uncurry_def, ContinuousLinearMap.mul_apply']; fun_prop)
  · obtain ⟨x, y⟩ := p
    simp only [Function.uncurry_apply_pair, ContinuousLinearMap.mul_apply', abs_mul]
    have hpos : 0 ≤ (closedBall (0 : E2) (Rφ + Rψ)).indicator (fun _ => Mψ * Mg) x * |φ y| :=
      mul_nonneg (indicator_closedBall_nonneg (by positivity) _) (abs_nonneg _)
    by_cases hy : φ y = 0
    · simp [hy]
    by_cases hxy : ψ (x - y) = 0
    · simpa [hxy] using hpos
    have h1 := hRφ y hy
    have h2 := hRψ _ hxy
    have hx : ‖x‖ ≤ Rφ + Rψ := by
      calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ Rφ + Rψ := by linarith
    rw [indicator_closedBall_eq hx]
    have h3 : |g (x₀ - x)| ≤ Mg := by
      rw [← Real.norm_eq_abs]
      refine hMg _ ?_
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hx
    calc |φ y| * (|ψ (x - y)| * |g (x₀ - x)|) ≤ |φ y| * (Mψ * Mg) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hMψ _) h3 (abs_nonneg _) hMψ0) (abs_nonneg _)
      _ = Mψ * Mg * |φ y| := by ring

end ClampedCone.Conv
