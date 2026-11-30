/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Upper.FvK
import ClampedCone.Lobe.FvKLoop
import ClampedCone.Plate.Extension
/-!
# The upper bounds with the sharp constant ([CC] Proposition 2.3 and Remark 3.2)

The competitor is the cone regularized at scale `h`, `u_h(x) = h ũ(x/h)`, with `ũ` equal to
the cone on `{|y| ≥ 1/2}`. On `{|x| ≥ h}` the competitor is the cone, so the membrane term
vanishes and the bending density is `h²|D²u_c(x)|² = h²|x|⁻² G(x/|x|)`, `G := |D²u_c|²` on the
unit circle (`D²u_c` is `-1`-homogeneous). On `{|x| < h}` the density is bounded. In polar
coordinates (`integral_annulus_homog`),
`E_h ≤ M |B_h| + h² log(1/h) ∫_{-π}^{π} G(e^{iθ}) dθ = κ h² log(1/h) + K h²`,
with `κ = ∫_{-π}^{π} |D²u_c(e^{iθ})|² dθ`, which is `‖κ_FvK‖²_{L²}` (FvK) resp. `‖κ_g‖²_{L²}`
(plates) in the notation of [CC].

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-! ### Polar coordinates on an annulus -/

/-- The annulus `{r₁ ≤ |x| < r₂}`. -/
def annulus (r₁ r₂ : ℝ) : Set E2 := (fun x : E2 => ‖x‖) ⁻¹' Ico r₁ r₂

theorem measurableSet_annulus (r₁ r₂ : ℝ) : MeasurableSet (annulus r₁ r₂) :=
  measurable_norm measurableSet_Ico

/-- The `-2`-homogeneous extension of `G` from the unit circle, cut off to an annulus. -/
def homogAnn (G : E2 → ℝ) (r₁ r₂ : ℝ) (x : E2) : ℝ :=
  (annulus r₁ r₂).indicator (fun x => (‖x‖⁻¹) ^ 2 * G (‖x‖⁻¹ • x)) x

theorem homogAnn_nonneg {G : E2 → ℝ} (hG0 : ∀ x, 0 ≤ G x) (r₁ r₂ : ℝ) (x : E2) :
    0 ≤ homogAnn G r₁ r₂ x := by
  unfold homogAnn
  exact indicator_nonneg (fun x _ => mul_nonneg (by positivity) (hG0 _)) x

theorem integrable_homogAnn {G : E2 → ℝ} (hG : Continuous G) {r₁ r₂ : ℝ} (h1 : 0 < r₁) :
    Integrable (homogAnn G r₁ r₂) := by
  unfold homogAnn
  rw [integrable_indicator_iff (measurableSet_annulus r₁ r₂)]
  have hK : IsCompact (closedBall (0 : E2) r₂ ∩ {x | r₁ ≤ ‖x‖}) :=
    (isCompact_closedBall 0 r₂).inter_right (isClosed_le continuous_const continuous_norm)
  have hc : ContinuousOn (fun x : E2 => (‖x‖⁻¹) ^ 2 * G (‖x‖⁻¹ • x))
      (closedBall (0 : E2) r₂ ∩ {x | r₁ ≤ ‖x‖}) := by
    intro x hx
    have hx0 : ‖x‖ ≠ 0 := (h1.trans_le hx.2).ne'
    exact ((continuous_norm.continuousAt.inv₀ hx0).pow 2).mul
      (hG.continuousAt.comp ((continuous_norm.continuousAt.inv₀ hx0).smul
        continuousAt_id)) |>.continuousWithinAt
  refine (hc.integrableOn_compact hK).mono_set fun x hx => ?_
  simp only [annulus, mem_preimage, mem_Ico] at hx
  exact ⟨by simpa using hx.2.le, hx.1⟩

/-- **Polar coordinates on an annulus**:
`∫_{r₁ ≤ |x| < r₂} |x|⁻² G(x/|x|) dx = log(r₂/r₁) ∫_{-π}^{π} G(e^{iθ}) dθ`. -/
theorem integral_homogAnn (G : E2 → ℝ) {r₁ r₂ : ℝ} (h1 : 0 < r₁)
    (h12 : r₁ ≤ r₂) :
    ∫ x, homogAnn G r₁ r₂ x = log (r₂ / r₁) * ∫ θ in (-π)..π, G (circ θ) := by
  have e1 : ∫ x, homogAnn G r₁ r₂ x = ∫ p : ℝ × ℝ, homogAnn G r₁ r₂ (e2prod.symm p) := by
    have := e2prod_mp.integral_comp' (fun p => homogAnn G r₁ r₂ (e2prod.symm p))
    simpa using this
  rw [e1, ← integral_comp_polarCoord_symm]
  simp only [e2prod_symm_polar, smul_eq_mul]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget]
  have hcongr : EqOn (fun p : ℝ × ℝ => p.1 * homogAnn G r₁ r₂ (p.1 • circ p.2))
      (fun p => (Ico r₁ r₂).indicator (fun r => r⁻¹) p.1 * G (circ p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    simp only [mem_Ioi] at hr
    have hn : ‖r • circ θ‖ = r := norm_smul_circ hr.le θ
    have hu : r⁻¹ • (r • circ θ) = circ θ := by
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    simp only [homogAnn, annulus, indicator, mem_preimage, hn, hu]
    split_ifs
    · field_simp
    · simp
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (f := (Ico r₁ r₂).indicator (fun r => r⁻¹))
      (g := fun θ => G (circ θ))]
  congr 1
  · have hI : Ioi (0 : ℝ) ∩ Ico r₁ r₂ = Ico r₁ r₂ :=
      inter_eq_right.2 fun r (hr : r ∈ Ico r₁ r₂) => mem_Ioi.2 (h1.trans_le hr.1)
    rw [setIntegral_indicator measurableSet_Ico, hI,
      integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h12, integral_inv_of_pos h1 (h1.trans_le h12)]
  · rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]

/-! ### From a pointwise bound on the density to the energy bound -/

/-- If the energy density is `≤ M` on `B_h` and `≤ h²|x|⁻² G(x/|x|)` on `{h ≤ |x| < 1}`, then
`∫_{B₁} density ≤ M |B_h| + h² log(1/h) ∫_{-π}^{π} G(e^{iθ}) dθ`. -/
theorem lintegral_density_le {D G : E2 → ℝ} (hG : Continuous G) (hG0 : ∀ x, 0 ≤ G x)
    {M h : ℝ} (hM : 0 ≤ M) (hh : 0 < h) (h1 : h ≤ 1)
    (hD : ∀ x : E2, ‖x‖ < 1 →
      D x ≤ M * (ball (0 : E2) h).indicator 1 x + h ^ 2 * homogAnn G h 1 x) :
    ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal (D x) ≤
      ENNReal.ofReal (M * volume.real (ball (0 : E2) h) +
        h ^ 2 * (log (1 / h) * ∫ θ in (-π)..π, G (circ θ))) := by
  set B : E2 → ℝ := fun x => M * (ball (0 : E2) h).indicator 1 x + h ^ 2 * homogAnn G h 1 x
  have hB0 : ∀ x, 0 ≤ B x := fun x =>
    add_nonneg (mul_nonneg hM (indicator_nonneg (fun _ _ => zero_le_one) x))
      (mul_nonneg (by positivity) (homogAnn_nonneg hG0 h 1 x))
  have hBi : Integrable B := by
    refine Integrable.add (Integrable.const_mul ?_ M) ((integrable_homogAnn hG hh).const_mul _)
    exact (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const measure_ball_lt_top.ne)
  calc ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal (D x)
      ≤ ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal (B x) := by
        refine setLIntegral_mono_ae ?_ (Eventually.of_forall fun x hx => ?_)
        · exact (ENNReal.measurable_ofReal.comp_aemeasurable
            hBi.aestronglyMeasurable.aemeasurable.restrict)
        · exact ENNReal.ofReal_le_ofReal (hD x (by simpa using hx))
    _ ≤ ∫⁻ x, ENNReal.ofReal (B x) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x, B x) :=
        (ofReal_integral_eq_lintegral_ofReal hBi (Eventually.of_forall hB0)).symm
    _ = ENNReal.ofReal (M * volume.real (ball (0 : E2) h) +
        h ^ 2 * (log (1 / h) * ∫ θ in (-π)..π, G (circ θ))) := by
        congr 1
        rw [integral_add, integral_const_mul, integral_const_mul, integral_indicator
          measurableSet_ball, integral_homogAnn G hh h1, div_eq_mul_inv, one_mul]
        · simp
        · exact Integrable.const_mul ((integrable_indicator_iff measurableSet_ball).2
            (integrableOn_const measure_ball_lt_top.ne)) M
        · exact (integrable_homogAnn hG hh).const_mul _

theorem volume_real_ball {h : ℝ} (hh : 0 < h) :
    volume.real (ball (0 : E2) h) = h ^ 2 * volume.real (ball (0 : E2) 1) := by
  simp only [measureReal_def, Measure.addHaar_ball_of_pos volume (0 : E2) hh,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ h ^ 2)]

/-! ### The Föppl–von Kármán cone -/

/-- `κ = ∫_{-π}^{π} |D²f_c(e^{iθ})|² dθ`, which is `‖κ_FvK‖²_{L²(0,2π)}` in [CC]. -/
def FvKCone.kappa (C : FvKCone) : ℝ := ∫ θ in (-π)..π, hessSq C.f (circ θ)

theorem hessSq_fcReg_circ (C : FvKCone) (θ : ℝ) :
    hessSq (fcReg C) (circ θ) = hessSq C.f (circ θ) := by
  have hev := fcReg_eventually C (x := circ θ) (by rw [norm_circ]; norm_num)
  unfold hessSq
  simp only [pd_pd_congr hev]

theorem FvKCone.kappa_eq (C : FvKCone) :
    C.kappa = ∫ θ in (-π)..π, hessSq (fcReg C) (circ θ) := by
  simp only [FvKCone.kappa, hessSq_fcReg_circ]

/-- For `|y| ≥ 1` with `y = h⁻¹x`: `h²|D²f_h(x)|² = h²|x|⁻²|D²f̃(x/|x|)|²`. -/
theorem homog_rescale {Q : E2 → ℝ} {h : ℝ} (hh : 0 < h) {x : E2} (hx : h ≤ ‖x‖)
    (hQ : ∀ y : E2, 1 ≤ ‖y‖ → Q y = (‖y‖⁻¹) ^ 2 * Q (‖y‖⁻¹ • y)) :
    Q (h⁻¹ • x) = h ^ 2 * ((‖x‖⁻¹) ^ 2 * Q (‖x‖⁻¹ • x)) := by
  have hx0 : 0 < ‖x‖ := hh.trans_le hx
  have hny : ‖h⁻¹ • x‖ = ‖x‖ / h := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hh, inv_mul_eq_div]
  have hy : 1 ≤ ‖h⁻¹ • x‖ := by rw [hny, le_div_iff₀ hh]; linarith
  rw [hQ _ hy, hny, smul_smul]
  have e : (‖x‖ / h)⁻¹ * h⁻¹ = ‖x‖⁻¹ := by field_simp
  rw [e]
  field_simp

/-- The energy density of the FvK competitor. -/
theorem density_le_sharp (C : FvKCone) {MS MH : ℝ}
    (hMS : ∀ y : E2, ‖y‖ < 1 → strainSq (fun c => wReg C c) (fcReg C) y ≤ MS)
    (hMH : ∀ y : E2, ‖y‖ ≤ 1 → hessSq (fcReg C) y ≤ MH)
    {h : ℝ} (hh : 0 < h) {x : E2} (hx1 : ‖x‖ < 1) :
    strainSq (wH C h) (fH C h) x + h ^ 2 * hessSq (fH C h) x ≤
      (MS + MH) * (ball (0 : E2) h).indicator 1 x + h ^ 2 * homogAnn (hessSq (fcReg C)) h 1 x := by
  rw [strainSq_H C hh.ne', hessSq_fH C hh.ne']
  have hHe : h ^ 2 * ((h⁻¹) ^ 2 * hessSq (fcReg C) (h⁻¹ • x)) = hessSq (fcReg C) (h⁻¹ • x) := by
    field_simp
  rw [hHe]
  have hny : ‖h⁻¹ • x‖ = ‖x‖ / h := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hh, inv_mul_eq_div]
  rcases lt_or_ge ‖x‖ h with hxh | hxh
  · have hy : ‖h⁻¹ • x‖ < 1 := by rw [hny, div_lt_one hh]; exact hxh
    have h0 : homogAnn (hessSq (fcReg C)) h 1 x = 0 := by
      simp [homogAnn, annulus, not_le.2 hxh]
    have h1 : (ball (0 : E2) h).indicator (1 : E2 → ℝ) x = 1 := by
      simp [indicator, mem_ball_zero_iff.2 hxh]
    rw [h0, h1, mul_zero, add_zero, mul_one]
    exact add_le_add (hMS _ hy) (hMH _ hy.le)
  · have hy : 1 ≤ ‖h⁻¹ • x‖ := by rw [hny, le_div_iff₀ hh]; linarith
    have h0 : (ball (0 : E2) h).indicator (1 : E2 → ℝ) x = 0 := by
      simp [indicator, not_lt.2 hxh]
    rw [strainSq_reg_eq_zero C hy, h0, mul_zero, zero_add, zero_add,
      homog_rescale hh hxh (fun y hy => hessSq_fcReg_homog C hy)]
    simp [homogAnn, annulus, indicator, hxh, hx1]

/-- **[CC], Remark 3.2** (FvK): the cone regularized at scale `h` has bounded slope
and energy `≤ κ h² log(1/h) + K h²`, `κ = ∫_{-π}^{π}|D²f_c(e^{iθ})|² dθ`. -/
theorem fvk_upper_bound_sharp (C : FvKCone) :
    ∃ P K : ℝ, ∀ h : ℝ, 0 < h → h < 1 / 2 →
      ∃ (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ), Admissible C w f ∧
        (∀ x : E2, ‖gradient f x‖ ≤ P) ∧
        energy h w f ≤ ENNReal.ofReal (C.kappa * h ^ 2 * log (1 / h) + K * h ^ 2) := by
  obtain ⟨Mg, MS, MH, hMS0, hMH0, hMg, hMS, hMH, -⟩ := reg_bounds C
  set V := volume.real (ball (0 : E2) 1)
  refine ⟨2 * Mg, (MS + MH) * V, fun h hh h2 => ⟨wH C h, fH C h, admissible_H C hh h2,
    fun x => ?_, ?_⟩⟩
  · rw [gradient_eq_gradV]
    refine (norm_gradV_le _ x).trans ?_
    simp only [pd_fH C hh.ne']
    linarith [hMg 0 (h⁻¹ • x), hMg 1 (h⁻¹ • x)]
  · refine (lintegral_density_le (continuous_hessSq (contDiff_fcReg C)) (hessSq_nonneg _)
      (by linarith) hh (by linarith) fun x hx => density_le_sharp C hMS hMH hh hx).trans ?_
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [volume_real_ball hh, ← FvKCone.kappa_eq]
    ring

/-! ### The nonlinear cone -/

/-- The plate cone regularized near the apex: `(1 - η_{1/4}) y_c`, globally `C²`. -/
def ycReg (C : NLCone) (α : Fin 3) : E2 → ℝ := gReg (C.y α)

theorem contDiff_ycReg (C : NLCone) (α : Fin 3) : ContDiff ℝ 2 (ycReg C α) :=
  contDiff_gReg (C.y_smooth α)

theorem ycReg_eventually (C : NLCone) (α : Fin 3) {x : E2} (hx : 1 / 2 < ‖x‖) :
    ycReg C α =ᶠ[𝓝 x] C.y α :=
  gReg_eventually (C.y α) hx

/-- The competitor `u_h(x) = h ỹ(x/h)`. -/
def uH (C : NLCone) (h : ℝ) (α : Fin 3) (x : E2) : ℝ := h * ycReg C α (h⁻¹ • x)

theorem admissibleN_uH (C : NLCone) {h : ℝ} (hh : 0 < h) (h2 : h < 1 / 2) :
    AdmissibleN C (uH C h) := by
  refine ⟨fun α => contDiff_const.mul ((contDiff_ycReg C α).comp (contDiff_id.const_smul _)),
    fun α x hx => ?_⟩
  have hn : 1 / 2 ≤ ‖h⁻¹ • x‖ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hh, inv_mul_eq_div, le_div_iff₀ hh]
    linarith
  simp only [uH, ycReg, gReg_eq hn, sub_zero, one_mul, C.y_homog α _ (inv_pos.2 hh)]
  field_simp

theorem pd_uH (C : NLCone) {h : ℝ} (hh : h ≠ 0) (α : Fin 3) (a : Fin 2) :
    pd a (uH C h α) = fun x => pd a (ycReg C α) (h⁻¹ • x) :=
  funext fun _ => pd_scale hh ((contDiff_ycReg C α).differentiable (by norm_num) _) a

theorem gradU_uH (C : NLCone) {h : ℝ} (hh : h ≠ 0) (x : E2) :
    gradU (uH C h) x = gradU (ycReg C) (h⁻¹ • x) := by
  unfold gradU
  simp only [pd_uH C hh]

theorem hessSqU_uH (C : NLCone) {h : ℝ} (hh : h ≠ 0) (x : E2) :
    hessSqU (uH C h) x = (h⁻¹) ^ 2 * hessSqU (ycReg C) (h⁻¹ • x) := by
  have e : ∀ α i a, pd i (pd a (uH C h α)) x = h⁻¹ * pd i (pd a (ycReg C α)) (h⁻¹ • x) := by
    intro α i a
    rw [pd_uH C hh α a]
    exact pd_comp_smul ((contDiff_one_pd (contDiff_ycReg C α) a).differentiable one_ne_zero) _ i x
  unfold hessSqU hessSq
  simp only [e, mul_pow, Finset.mul_sum]

/-- `DU ∈ O(2,3)` where the regularized cone is the cone. -/
theorem dO_gradU_ycReg (C : NLCone) {y : E2} (hy : 1 / 2 < ‖y‖) : dO (gradU (ycReg C) y) = 0 := by
  have hy0 : y ≠ 0 := fun h0 => by rw [h0, norm_zero] at hy; linarith
  refine dO_eq_zero fun a b => ?_
  simp only [gm, gradU_apply]
  rw [show (∑ α : Fin 3, pd a (ycReg C α) y * pd b (ycReg C α) y) =
      ∑ α, pd a (C.y α) y * pd b (C.y α) y from Finset.sum_congr rfl fun α _ => by
    rw [pd_congr (ycReg_eventually C α hy), pd_congr (ycReg_eventually C α hy)],
    C.isom y hy0 a b]
  rfl

theorem hessSqU_ycReg_homog (C : NLCone) {y : E2} (hy : 1 ≤ ‖y‖) :
    hessSqU (ycReg C) y = (‖y‖⁻¹) ^ 2 * hessSqU (ycReg C) (‖y‖⁻¹ • y) := by
  obtain ⟨hy', hu, hu0⟩ := unit_of_ge_one hy
  have e : ∀ α i a, pd i (pd a (ycReg C α)) y =
      ‖y‖⁻¹ * pd i (pd a (ycReg C α)) (‖y‖⁻¹ • y) := by
    intro α i a
    rw [pd_pd_congr (ycReg_eventually C α (by linarith)) i a,
      pd_pd_congr (ycReg_eventually C α (by rw [hu]; norm_num)) i a]
    conv_lhs => rw [hy']
    exact pd_pd_homog (C.y_smooth α) (C.y_homog α) (by positivity) hu0 i a
  unfold hessSqU hessSq
  simp only [e, mul_pow, Finset.mul_sum]

theorem regN_bounds (C : NLCone) : ∃ MS MH : ℝ, 0 ≤ MS ∧ 0 ≤ MH ∧
    (∀ y : E2, ‖y‖ ≤ 1 → dO (gradU (ycReg C) y) ^ 2 ≤ MS) ∧
    (∀ y : E2, ‖y‖ ≤ 1 → hessSqU (ycReg C) y ≤ MH) := by
  have hK := isCompact_closedBall (0 : E2) 1
  have hc1 : Continuous fun y => dO (gradU (ycReg C) y) ^ 2 :=
    (continuous_dO.comp (continuous_gradU fun α => (contDiff_ycReg C α).of_le
      (by norm_num))).pow 2
  have hc2 : Continuous (hessSqU (ycReg C)) := continuous_hessSqU (contDiff_ycReg C)
  obtain ⟨MS, hMS⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨MH, hMH⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  have h0 : (0 : E2) ∈ closedBall (0 : E2) 1 := by simp
  have hin : ∀ y : E2, ‖y‖ ≤ 1 → y ∈ closedBall (0 : E2) 1 := fun y hy => by simpa using hy
  refine ⟨MS, MH, (norm_nonneg _).trans (hMS 0 h0), (norm_nonneg _).trans (hMH 0 h0),
    fun y hy => (le_abs_self _).trans ?_, fun y hy => (le_abs_self _).trans ?_⟩
  · simpa [Real.norm_eq_abs] using hMS y (hin y hy)
  · simpa [Real.norm_eq_abs] using hMH y (hin y hy)

/-- `κ = ∫_{-π}^{π} |D²y_c(e^{iθ})|² dθ`, which is `‖κ_g‖²_{L²(0,2π)}` in [CC]. -/
def NLCone.kappa (C : NLCone) : ℝ := ∫ θ in (-π)..π, hessSqU C.y (circ θ)

theorem NLCone.kappa_eq (C : NLCone) :
    C.kappa = ∫ θ in (-π)..π, hessSqU (ycReg C) (circ θ) := by
  unfold NLCone.kappa
  congr 1; funext θ
  have h : 1 / 2 < ‖circ θ‖ := by rw [norm_circ]; norm_num
  unfold hessSqU hessSq
  simp only [pd_pd_congr (ycReg_eventually C _ h)]

/-- The energy density of the plate competitor. -/
theorem densityN_le_sharp (C : NLCone) {MS MH : ℝ}
    (hMS : ∀ y : E2, ‖y‖ ≤ 1 → dO (gradU (ycReg C) y) ^ 2 ≤ MS)
    (hMH : ∀ y : E2, ‖y‖ ≤ 1 → hessSqU (ycReg C) y ≤ MH)
    {h : ℝ} (hh : 0 < h) {x : E2} (hx1 : ‖x‖ < 1) :
    dO (gradU (uH C h) x) ^ 2 + h ^ 2 * hessSqU (uH C h) x ≤
      (MS + MH) * (ball (0 : E2) h).indicator 1 x + h ^ 2 * homogAnn (hessSqU (ycReg C)) h 1 x := by
  rw [gradU_uH C hh.ne', hessSqU_uH C hh.ne']
  have hHe : h ^ 2 * ((h⁻¹) ^ 2 * hessSqU (ycReg C) (h⁻¹ • x)) =
      hessSqU (ycReg C) (h⁻¹ • x) := by field_simp
  rw [hHe]
  have hny : ‖h⁻¹ • x‖ = ‖x‖ / h := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hh, inv_mul_eq_div]
  rcases lt_or_ge ‖x‖ h with hxh | hxh
  · have hy : ‖h⁻¹ • x‖ < 1 := by rw [hny, div_lt_one hh]; exact hxh
    have h0 : homogAnn (hessSqU (ycReg C)) h 1 x = 0 := by
      simp [homogAnn, annulus, not_le.2 hxh]
    have h1 : (ball (0 : E2) h).indicator (1 : E2 → ℝ) x = 1 := by
      simp [indicator, mem_ball_zero_iff.2 hxh]
    rw [h0, h1, mul_zero, add_zero, mul_one]
    exact add_le_add (hMS _ hy.le) (hMH _ hy.le)
  · have hy : 1 ≤ ‖h⁻¹ • x‖ := by rw [hny, le_div_iff₀ hh]; linarith
    have h0 : (ball (0 : E2) h).indicator (1 : E2 → ℝ) x = 0 := by
      simp [indicator, not_lt.2 hxh]
    rw [dO_gradU_ycReg C (by linarith), h0, mul_zero, zero_add, sq, mul_zero, zero_add,
      homog_rescale hh hxh (fun y hy => hessSqU_ycReg_homog C hy)]
    simp [homogAnn, annulus, indicator, hxh, hx1]

/-- **[CC], Proposition 2.3** (plates): the cone regularized at scale `h` has energy
`≤ κ h² log(1/h) + K h²`, `κ = ∫_{-π}^{π}|D²y_c(e^{iθ})|² dθ`. -/
theorem nl_upper_bound_sharp (C : NLCone) :
    ∃ K : ℝ, ∀ h : ℝ, 0 < h → h < 1 / 2 →
      ∃ u : Fin 3 → E2 → ℝ, AdmissibleN C u ∧
        energyN h u ≤ ENNReal.ofReal (C.kappa * h ^ 2 * log (1 / h) + K * h ^ 2) := by
  obtain ⟨MS, MH, hMS0, hMH0, hMS, hMH⟩ := regN_bounds C
  set V := volume.real (ball (0 : E2) 1)
  refine ⟨(MS + MH) * V, fun h hh h2 => ⟨uH C h, admissibleN_uH C hh h2, ?_⟩⟩
  refine (lintegral_density_le (continuous_hessSqU (contDiff_ycReg C)) (hessSqU_nonneg _)
    (by linarith) hh (by linarith) fun x hx => densityN_le_sharp C hMS hMH hh hx).trans ?_
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [volume_real_ball hh, ← NLCone.kappa_eq]
  ring

end ClampedCone
