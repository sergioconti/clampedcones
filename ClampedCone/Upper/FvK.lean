/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Lobe.NonNeutralFvK
/-!
# The FvK competitor for the upper bound ([CC] Remark 3.2)

The competitor is the cone regularized at scale `h`: `f_h(x) = h f̃(x/h)`, `w_h(x) = h w̃(x/h)`
with `f̃ = (1 - η_{1/4}) f_c`, `w̃ = (1 - η_{1/4}) w_c` (`fcReg`, `wReg`), which equal the cone on
`{|x| ≥ 1/2}`. Then `∇f_h(x) = ∇f̃(x/h)` is bounded, `e(w_h, f_h)(x) = e(w̃, f̃)(x/h)` vanishes for
`|x| ≥ h`, and `h²|D²f_h(x)|² = |D²f̃(x/h)|²`. The energy bound with the sharp constant is in
`Upper/Sharp`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- The in-plane displacement regularized near the apex, globally `C¹`. -/
def wReg (C : FvKCone) (c : Fin 2) : E2 → ℝ := gReg (C.w c)

theorem contDiff_wReg (C : FvKCone) (c : Fin 2) : ContDiff ℝ 1 (wReg C c) :=
  contDiff_gReg (C.w_smooth c)

theorem wReg_eventually (C : FvKCone) (c : Fin 2) {x : E2} (hx : 1 / 2 < ‖x‖) :
    wReg C c =ᶠ[𝓝 x] C.w c :=
  gReg_eventually (C.w c) hx

/-! ### Scaling -/

theorem pd_scale {g : E2 → ℝ} {h : ℝ} (hh : h ≠ 0) {x : E2}
    (hg : DifferentiableAt ℝ g (h⁻¹ • x)) (i : Fin 2) :
    pd i (fun y => h * g (h⁻¹ • y)) x = pd i g (h⁻¹ • x) := by
  have h1 : HasFDerivAt (fun y => h * g (h⁻¹ • y))
      (h • (fderiv ℝ g (h⁻¹ • x)).comp (h⁻¹ • ContinuousLinearMap.id ℝ E2)) x :=
    (hg.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul h⁻¹)).const_mul h
  unfold pd
  rw [h1.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  field_simp

/-- The competitor `f_h(x) = h f̃(x/h)`. -/
def fH (C : FvKCone) (h : ℝ) (x : E2) : ℝ := h * fcReg C (h⁻¹ • x)

/-- The competitor `w_h(x) = h w̃(x/h)`. -/
def wH (C : FvKCone) (h : ℝ) (c : Fin 2) (x : E2) : ℝ := h * wReg C c (h⁻¹ • x)

theorem pd_fH (C : FvKCone) {h : ℝ} (hh : h ≠ 0) (a : Fin 2) :
    pd a (fH C h) = fun x => pd a (fcReg C) (h⁻¹ • x) :=
  funext fun _ => pd_scale hh ((contDiff_fcReg C).differentiable (by norm_num) _) a

theorem pd_wH (C : FvKCone) {h : ℝ} (hh : h ≠ 0) (c a : Fin 2) :
    pd a (wH C h c) = fun x => pd a (wReg C c) (h⁻¹ • x) :=
  funext fun _ => pd_scale hh ((contDiff_wReg C c).differentiable (by norm_num) _) a

theorem hessSq_fH (C : FvKCone) {h : ℝ} (hh : h ≠ 0) (x : E2) :
    hessSq (fH C h) x = (h⁻¹) ^ 2 * hessSq (fcReg C) (h⁻¹ • x) := by
  have e : ∀ i a, pd i (pd a (fH C h)) x = h⁻¹ * pd i (pd a (fcReg C)) (h⁻¹ • x) := by
    intro i a
    rw [pd_fH C hh a]
    exact pd_comp_smul ((contDiff_one_pd (contDiff_fcReg C) a).differentiable one_ne_zero) _ i x
  unfold hessSq
  simp only [e, mul_pow, Finset.mul_sum]

theorem strainSq_H (C : FvKCone) {h : ℝ} (hh : h ≠ 0) (x : E2) :
    strainSq (wH C h) (fH C h) x = strainSq (fun c => wReg C c) (fcReg C) (h⁻¹ • x) := by
  unfold strainSq strain
  simp only [pd_fH C hh, pd_wH C hh]

/-! ### Homogeneity of the regularized cone outside `B₁` -/

theorem unit_of_ge_one {y : E2} (hy : 1 ≤ ‖y‖) :
    y = ‖y‖ • (‖y‖⁻¹ • y) ∧ ‖‖y‖⁻¹ • y‖ = 1 ∧ ‖y‖⁻¹ • y ≠ 0 := by
  have hn : ‖y‖ ≠ 0 := by positivity
  refine ⟨by rw [smul_smul, mul_inv_cancel₀ hn, one_smul], ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · intro h0
    have := congrArg norm h0
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn, norm_zero] at this
    exact one_ne_zero this

theorem pd_fcReg_homog (C : FvKCone) {y : E2} (hy : 1 ≤ ‖y‖) (a : Fin 2) :
    pd a (fcReg C) y = pd a (fcReg C) (‖y‖⁻¹ • y) := by
  obtain ⟨hy', hu, hu0⟩ := unit_of_ge_one hy
  rw [pd_congr (fcReg_eventually C (by linarith)) a,
    pd_congr (fcReg_eventually C (by rw [hu]; norm_num)) a, hy',
    pd_cone_homog C (by positivity) hu0, ← hy']

theorem hessSq_fcReg_homog (C : FvKCone) {y : E2} (hy : 1 ≤ ‖y‖) :
    hessSq (fcReg C) y = (‖y‖⁻¹) ^ 2 * hessSq (fcReg C) (‖y‖⁻¹ • y) := by
  obtain ⟨hy', hu, hu0⟩ := unit_of_ge_one hy
  have e : ∀ i a, pd i (pd a (fcReg C)) y = ‖y‖⁻¹ * pd i (pd a (fcReg C)) (‖y‖⁻¹ • y) := by
    intro i a
    rw [pd_pd_congr (fcReg_eventually C (by linarith)) i a,
      pd_pd_congr (fcReg_eventually C (by rw [hu]; norm_num)) i a]
    conv_lhs => rw [hy']
    exact pd_pd_cone_homog C (by positivity) hu0 i a
  unfold hessSq
  simp only [e, mul_pow, Finset.mul_sum]

theorem strainSq_reg_eq_zero (C : FvKCone) {y : E2} (hy : 1 ≤ ‖y‖) :
    strainSq (fun c => wReg C c) (fcReg C) y = 0 := by
  have hy2 : 1 / 2 < ‖y‖ := by linarith
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; linarith
  have e : ∀ i j, strain (fun c => wReg C c) (fcReg C) i j y = strain C.w C.f i j y := by
    intro i j
    unfold strain
    rw [pd_congr (fcReg_eventually C hy2), pd_congr (fcReg_eventually C hy2),
      pd_congr (wReg_eventually C j hy2), pd_congr (wReg_eventually C i hy2)]
  unfold strainSq
  simp [e, C.strain_free y hy0]

/-! ### Bounds -/

theorem norm_gradV_le (u : E2 → ℝ) (x : E2) : ‖gradV u x‖ ≤ |pd 0 u x| + |pd 1 u x| := by
  unfold gradV
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul, ev, PiLp.norm_single]

/-- Uniform bounds for the regularized cone. -/
theorem reg_bounds (C : FvKCone) : ∃ Mg MS MH : ℝ, 0 ≤ MS ∧ 0 ≤ MH ∧
    (∀ a y, |pd a (fcReg C) y| ≤ Mg) ∧
    (∀ y : E2, ‖y‖ < 1 → strainSq (fun c => wReg C c) (fcReg C) y ≤ MS) ∧
    (∀ y : E2, ‖y‖ ≤ 1 → hessSq (fcReg C) y ≤ MH) ∧
    (∀ y : E2, 1 ≤ ‖y‖ → hessSq (fcReg C) y ≤ MH * (‖y‖⁻¹) ^ 2) := by
  have hK := isCompact_closedBall (0 : E2) 1
  have cf := contDiff_fcReg C
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn
    (cf.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨MS, hMS⟩ := hK.exists_bound_of_continuousOn
    (continuous_strainSq (fun c => contDiff_wReg C c) (cf.of_le (by norm_num))).continuousOn
  obtain ⟨MH, hMH⟩ := hK.exists_bound_of_continuousOn (continuous_hessSq cf).continuousOn
  have h0 : (0 : E2) ∈ closedBall (0 : E2) 1 := by simp
  have hMS0 : 0 ≤ MS := (norm_nonneg _).trans (hMS 0 h0)
  have hMH0 : 0 ≤ MH := (norm_nonneg _).trans (hMH 0 h0)
  have hin : ∀ y : E2, ‖y‖ ≤ 1 → y ∈ closedBall (0 : E2) 1 := fun y hy => by simpa using hy
  have hH : ∀ y : E2, ‖y‖ ≤ 1 → hessSq (fcReg C) y ≤ MH := fun y hy => by
    have := hMH y (hin y hy)
    rwa [Real.norm_eq_abs, abs_of_nonneg (hessSq_nonneg _ _)] at this
  refine ⟨Mg, MS, MH, hMS0, hMH0, fun a y => ?_, fun y hy => ?_, hH, fun y hy => ?_⟩
  · have hgb : ∀ z : E2, ‖z‖ ≤ 1 → |pd a (fcReg C) z| ≤ Mg := fun z hz =>
      (abs_pd_le_norm_fderiv _ a z).trans (hMg z (hin z hz))
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · exact hgb y hy
    · rw [pd_fcReg_homog C hy.le]
      exact hgb _ (unit_of_ge_one hy.le).2.1.le
  · have := hMS y (hin y hy.le)
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at this)
  · rw [hessSq_fcReg_homog C hy, mul_comm MH]
    exact mul_le_mul_of_nonneg_left (hH _ (unit_of_ge_one hy).2.1.le) (by positivity)

/-! ### The competitor -/

theorem admissible_H (C : FvKCone) {h : ℝ} (hh : 0 < h) (h2 : h < 1 / 2) :
    Admissible C (wH C h) (fH C h) := by
  have hn : ∀ x : E2, 1 ≤ ‖x‖ → 1 / 2 ≤ ‖h⁻¹ • x‖ := fun x hx => by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hh, inv_mul_eq_div,
      le_div_iff₀ hh]
    linarith
  refine ⟨contDiff_const.mul ((contDiff_fcReg C).comp (contDiff_id.const_smul _)),
    fun c => contDiff_const.mul ((contDiff_wReg C c).comp (contDiff_id.const_smul _)),
    fun x hx => ?_, fun c x hx => ?_⟩
  · simp only [fH, fcReg, gReg_eq (hn x hx), sub_zero, one_mul,
      C.f_homog _ (inv_pos.2 hh)]
    field_simp
  · simp only [wH, wReg, gReg_eq (hn x hx), sub_zero, one_mul,
      C.w_homog c _ (inv_pos.2 hh)]
    field_simp

end ClampedCone
