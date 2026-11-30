/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Upper.Sharp
/-!
# [CC] Theorem A.1 (annuli): the upper bound

If the hole `B_R(x₀)` contains the apex (`|x₀| < R`), the cone itself is a competitor on
`B₁ ∖ B̄_R(x₀)`. Its membrane energy vanishes, and its bending density `|D²u_c(x)|²` is
`(-2)`-homogeneous, so in polar coordinates (`integral_homogAnn`) its energy is at most
`κ h² log(1/(R - |x₀|))`, `κ = ∫_{-π}^{π} |D²u_c(e^{iθ})|²`. In particular it is at most
`κ h² log(2/R)` if `|x₀| ≤ R/2`, and `κ h² log(1/R)` if `x₀ = 0`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- `|D²u_c|²` is `(-2)`-homogeneous. -/
theorem hessSqU_cone_homog (C : NLCone) {y : E2} (hy : y ≠ 0) :
    hessSqU C.y y = (‖y‖⁻¹) ^ 2 * hessSqU C.y (‖y‖⁻¹ • y) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hu0 : ‖y‖⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero hn.ne') hy
  have hy' : y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have e : ∀ α i a, pd i (pd a (C.y α)) y = ‖y‖⁻¹ * pd i (pd a (C.y α)) (‖y‖⁻¹ • y) := by
    intro α i a
    conv_lhs => rw [hy']
    exact pd_pd_homog (C.y_smooth α) (C.y_homog α) hn hu0 i a
  unfold hessSqU hessSq
  simp only [e, mul_pow, Finset.mul_sum]

/-- **The energy of the cone on an annulus around the apex**. -/
theorem cone_annulus_upper (C : NLCone) {x₀ : E2} {R : ℝ} (hxR : ‖x₀‖ < R)
    (hR1 : R - ‖x₀‖ ≤ 1) (h : ℝ) :
    ∫ x in ball (0 : E2) 1 \ closedBall x₀ R, (dO (gradU C.y x) ^ 2 + h ^ 2 * hessSqU C.y x) ≤
      C.kappa * h ^ 2 * log (1 / (R - ‖x₀‖)) := by
  set r₁ := R - ‖x₀‖
  have hr₁ : 0 < r₁ := by simp only [r₁]; linarith
  set G := hessSqU (ycReg C)
  have hG : Continuous G := continuous_hessSqU (contDiff_ycReg C)
  have hG0 : ∀ y, 0 ≤ G y := fun y => hessSqU_nonneg _ y
  have hGy : ∀ y : E2, ‖y‖ = 1 → G y = hessSqU C.y y := fun y hy => by
    simp only [G, hessSqU, hessSq]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun a _ => by
        rw [pd_pd_congr (ycReg_eventually C α (by rw [hy]; norm_num)) i a]
  set A := ball (0 : E2) 1 \ closedBall x₀ R
  have hmA : MeasurableSet A := measurableSet_ball.diff measurableSet_closedBall
  have hpt : ∀ x ∈ A, dO (gradU C.y x) ^ 2 + h ^ 2 * hessSqU C.y x =
      h ^ 2 * homogAnn G r₁ 1 x := by
    intro x hx
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx.1
    have hxr : r₁ ≤ ‖x‖ := by
      have h2 := hx.2
      rw [mem_closedBall, dist_eq_norm, not_le] at h2
      have := norm_sub_le x x₀
      simp only [r₁]; linarith
    have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hxr; linarith
    have hmem : gradU C.y x ∈ O23 := fun a b => by
      simp only [gm, gradU_apply]; exact C.isom x hx0 a b
    have hu1 : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 hx0).ne']
    rw [dO_eq_zero hmem, homogAnn, indicator_of_mem (show x ∈ annulus r₁ 1 from ⟨hxr, hx1⟩),
      hGy _ hu1, ← hessSqU_cone_homog C hx0]
    ring
  have hint : Integrable fun x => h ^ 2 * homogAnn G r₁ 1 x :=
    (integrable_homogAnn hG hr₁).const_mul _
  calc ∫ x in A, (dO (gradU C.y x) ^ 2 + h ^ 2 * hessSqU C.y x)
      = ∫ x in A, h ^ 2 * homogAnn G r₁ 1 x := setIntegral_congr_fun hmA hpt
    _ ≤ ∫ x, h ^ 2 * homogAnn G r₁ 1 x :=
        setIntegral_le_integral hint (Eventually.of_forall fun x =>
          mul_nonneg (sq_nonneg h) (homogAnn_nonneg hG0 r₁ 1 x))
    _ = C.kappa * h ^ 2 * log (1 / r₁) := by
        rw [integral_const_mul, integral_homogAnn G hr₁ hR1, ← NLCone.kappa_eq]
        ring

end ClampedCone
