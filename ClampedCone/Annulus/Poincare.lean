/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Lobe.FvKLoop
import Sobolev.PoincareBox
/-!
# Poincaré inequality on an annulus ([CC] Appendix A)

The scale-invariant Poincaré inequality on the annulus `{R < |x - x₀| < 2R}`: for `f` of class
`C¹` there is `c ∈ ℝ` with `∫ |f - c|² ≤ C R² ∫ |Df|²`, with a universal constant `C`
(`poincare_annulus_lintegral`, `poincare_annulus`, `poincare_annulus_pd`).

Proof: the scaled polar map `y ↦ x₀ + R y₀ e^{i y₁}` maps the box `(1,2) × (-π,π)` onto the
annulus up to a null set (`lintegral_annulus_eq`, from Mathlib's polar coordinates); its Jacobian
is `R² y₀ ∈ (R², 2R²)` and its derivative has norm `≤ 3R` (`norm_fderiv_comp_polarMap_le`), and the
Poincaré inequality on boxes (`Sobolev.poincare_box_exists`) applies to the pullback.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

namespace AnnulusPoincare

/-- The box `(1,2) × (-π,π)` of polar coordinates. -/
def polarBox : Set E2 := Sobolev.Box !₂[1, -π] !₂[2, π]

/-- The scaled polar map `y ↦ x₀ + R y₀ e^{i y₁}`. -/
def polarMap (x₀ : E2) (R : ℝ) (y : E2) : E2 := x₀ + (R * y 0) • circ (y 1)

theorem measurableSet_polarBox : MeasurableSet polarBox := Sobolev.measurableSet_Box _ _

theorem mem_polarBox {y : E2} : y ∈ polarBox ↔ (1 < y 0 ∧ y 0 < 2) ∧ (-π < y 1 ∧ y 1 < π) := by
  simp [polarBox, Sobolev.Box, Fin.forall_fin_two]

theorem e2prod_apply (y : E2) : e2prod y = (y 0, y 1) := by
  simp [e2prod, MeasurableEquiv.finTwoArrow]

theorem polarBox_eq : polarBox = e2prod ⁻¹' (Ioo 1 2 ×ˢ Ioo (-π) π) := by
  ext y; simp [mem_polarBox, e2prod_apply]

theorem norm_polarMap_sub {x₀ : E2} {R : ℝ} (hR : 0 ≤ R) {y : E2} (hy : 0 ≤ y 0) :
    ‖polarMap x₀ R y - x₀‖ = R * y 0 := by
  rw [polarMap, add_sub_cancel_left, norm_smul_circ (mul_nonneg hR hy)]

theorem polarMap_mem {x₀ : E2} {R : ℝ} (hR : 0 < R) {y : E2} (hy : y ∈ polarBox) :
    polarMap x₀ R y ∈ ball x₀ (2 * R) \ closedBall x₀ R := by
  rw [mem_polarBox] at hy
  have h := norm_polarMap_sub (x₀ := x₀) hR.le (y := y) (by linarith)
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, h, not_le]
  constructor <;> nlinarith

/-- Polar coordinates on the annulus `{R < |x - x₀| < 2R}`, over the box `(1,2) × (-π,π)`. -/
theorem lintegral_annulus_eq (F : E2 → ℝ≥0∞) (x₀ : E2) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in ball x₀ (2 * R) \ closedBall x₀ R, F x =
      ENNReal.ofReal (R ^ 2) * ∫⁻ y in polarBox, ENNReal.ofReal (y 0) * F (polarMap x₀ R y) := by
  set S := ball x₀ (2 * R) \ closedBall x₀ R with hSdef
  have hS : MeasurableSet S := measurableSet_ball.diff measurableSet_closedBall
  set G : E2 → ℝ≥0∞ := S.indicator F with hG
  have h1 : ∫⁻ x in S, F x = ∫⁻ z, G (x₀ + z) := by
    rw [← lintegral_indicator hS, lintegral_add_left_eq_self]
  have h2 : ∫⁻ z, G (x₀ + z) = ENNReal.ofReal (R ^ 2) * ∫⁻ z, G (x₀ + R • z) := by
    have hR0 : R ≠ 0 := hR.ne'
    have hmap := Measure.map_addHaar_smul (volume : Measure E2) hR0
    have e := lintegral_map_equiv (fun z => G (x₀ + z))
      (Homeomorph.smulOfNeZero R hR0).toMeasurableEquiv (μ := volume)
    have hco : ⇑(Homeomorph.smulOfNeZero R hR0).toMeasurableEquiv = fun z : E2 => R • z := rfl
    rw [hco, hmap, lintegral_smul_measure, finrank_euclideanSpace_fin] at e
    rw [← e, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  have h3 : ∫⁻ z, G (x₀ + R • z) = ∫⁻ p : ℝ × ℝ, G (x₀ + R • e2prod.symm p) :=
    ((MeasurePreserving.symm e2prod e2prod_mp).lintegral_comp_emb
      e2prod.symm.measurableEmbedding (fun z => G (x₀ + R • z))).symm
  have h4 : ∫⁻ p : ℝ × ℝ, G (x₀ + R • e2prod.symm p) = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 * G (x₀ + (R * p.1) • circ p.2) := by
    rw [← lintegral_comp_polarCoord_symm]
    simp only [e2prod_symm_polar, smul_smul, smul_eq_mul]
    rfl
  have h5 : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * G (x₀ + (R * p.1) • circ p.2)
      = ∫⁻ p in Ioo 1 2 ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * F (x₀ + (R * p.1) • circ p.2) := by
    have hT : MeasurableSet (Ioo (1 : ℝ) 2 ×ˢ Ioo (-π) π) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    have hsub : (Ioo 1 2 ×ˢ Ioo (-π) π) ∩ (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) =
        Ioo 1 2 ×ˢ Ioo (-π) π :=
      inter_eq_left.2 fun p hp => ⟨mem_Ioi.2 (zero_lt_one.trans hp.1.1), hp.2⟩
    rw [← hsub, ← setLIntegral_indicator hT]
    refine setLIntegral_congr_fun ((measurableSet_Ioi.prod measurableSet_Ioo)) fun p hp => ?_
    obtain ⟨r, θ⟩ := p
    simp only [mem_prod, mem_Ioi] at hp
    have hn : ‖x₀ + (R * r) • circ θ - x₀‖ = R * r := by
      rw [add_sub_cancel_left, norm_smul_circ (by nlinarith)]
    have hiff : x₀ + (R * r) • circ θ ∈ S ↔ (r, θ) ∈ Ioo (1 : ℝ) 2 ×ˢ Ioo (-π) π := by
      simp only [hSdef, Set.mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, hn, not_le, mem_prod,
        mem_Ioo, hp.2.1, hp.2.2, and_true]
      constructor
      · rintro ⟨h1, h2⟩; constructor <;> nlinarith
      · rintro ⟨h1, h2⟩; constructor <;> nlinarith
    by_cases hm : (r, θ) ∈ Ioo (1 : ℝ) 2 ×ˢ Ioo (-π) π
    · rw [indicator_of_mem hm, hG, indicator_of_mem (hiff.2 hm)]
    · rw [indicator_of_notMem hm, hG, indicator_of_notMem (fun h => hm (hiff.1 h)), mul_zero]
  have h6 : ∫⁻ p in Ioo 1 2 ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * F (x₀ + (R * p.1) • circ p.2)
      = ∫⁻ y in polarBox, ENNReal.ofReal (y 0) * F (polarMap x₀ R y) := by
    rw [polarBox_eq, ← e2prod_mp.setLIntegral_comp_preimage_emb e2prod.measurableEmbedding]
    simp only [e2prod_apply, polarMap]
  rw [h1, h2, h3, h4, h5, h6]

/-! ### The derivative of the polar map -/

theorem norm_proj_le (i : Fin 2) : ‖(EuclideanSpace.proj i : E2 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    simpa using PiLp.norm_apply_le y i

theorem contDiff_circ {n : WithTop ℕ∞} : ContDiff ℝ n circ := by
  have e : circ = fun θ => cos θ • ev 0 + sin θ • ev 1 := funext circ_eq
  rw [e]
  exact (contDiff_cos.smul contDiff_const).add (contDiff_sin.smul contDiff_const)

theorem contDiff_polarMap {n : WithTop ℕ∞} (x₀ : E2) (R : ℝ) : ContDiff ℝ n (polarMap x₀ R) :=
  contDiff_const.add ((contDiff_const.mul (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).contDiff).smul
    (contDiff_circ.comp (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).contDiff))

theorem exists_hasFDerivAt_polarMap (x₀ : E2) {R : ℝ} (hR : 0 ≤ R) (y : E2) :
    ∃ D : E2 →L[ℝ] E2, HasFDerivAt (polarMap x₀ R) D y ∧ ‖D‖ ≤ R * (1 + |y 0|) := by
  have hc : HasFDerivAt (fun z : E2 => R * z 0) (R • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ)) y :=
    ((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt).const_mul R
  set w : E2 := -sin (y 1) • ev 0 + cos (y 1) • ev 1 with hw
  have hwn : ‖w‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [hw, Fin.sum_univ_two]
  have hcirc : HasDerivAt circ w (y 1) := by
    have := hasDerivAt_r_circ 1 (y 1); simpa [hw, neg_smul] using this
  have hf : HasFDerivAt (fun z : E2 => circ (z 1))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w).comp
        (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)) y := by
    have := hcirc.hasFDerivAt.comp y (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt
    exact this
  refine ⟨_, (hc.smul hf).const_add x₀, ?_⟩
  have h1 : ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w).comp
      (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, hwn, mul_one]
    calc ‖(1 : ℝ →L[ℝ] ℝ)‖ * ‖(EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)‖
        ≤ 1 * 1 := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · exact norm_proj_le 1
      _ = 1 := one_mul 1
  have h2 : ‖(R • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ)).smulRight (circ (y 1))‖ ≤ R := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_circ, mul_one, norm_smul,
      Real.norm_of_nonneg hR]
    exact mul_le_of_le_one_right hR (norm_proj_le 0)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hR]
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hR (abs_nonneg (y 0)))]

theorem norm_fderiv_comp_polarMap_le {f : E2 → ℝ} (x₀ : E2) {R : ℝ} (hR : 0 ≤ R) {y : E2}
    (hf : DifferentiableAt ℝ f (polarMap x₀ R y)) :
    ‖fderiv ℝ (fun z => f (polarMap x₀ R z)) y‖ ≤
      R * (1 + |y 0|) * ‖fderiv ℝ f (polarMap x₀ R y)‖ := by
  obtain ⟨D, hD, hDn⟩ := exists_hasFDerivAt_polarMap x₀ hR y
  rw [show (fun z => f (polarMap x₀ R z)) = f ∘ polarMap x₀ R from rfl,
    (hf.hasFDerivAt.comp y hD).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_comm]
  gcongr

end AnnulusPoincare

open AnnulusPoincare

/-! ### The Poincaré inequality -/

/-- **Poincaré inequality on an annulus** (`C¹` on the annulus, lower integrals): there is
`c ∈ ℝ` with `∫_{R < |x - x₀| < 2R} |f - c|² ≤ 288 π² R² ∫_{R < |x - x₀| < 2R} |Df|²`. -/
theorem poincare_annulus_lintegral {f : E2 → ℝ} {x₀ : E2} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ 1 f (ball x₀ (2 * R) \ closedBall x₀ R)) :
    ∃ c : ℝ, ∫⁻ x in ball x₀ (2 * R) \ closedBall x₀ R, ‖f x - c‖ₑ ^ 2 ≤
      ENNReal.ofReal (288 * π ^ 2 * R ^ 2) *
        ∫⁻ x in ball x₀ (2 * R) \ closedBall x₀ R, ‖fderiv ℝ f x‖ₑ ^ 2 := by
  set S := ball x₀ (2 * R) \ closedBall x₀ R with hSdef
  have hSo : IsOpen S := isOpen_ball.sdiff isClosed_closedBall
  set g : E2 → ℝ := fun y => f (polarMap x₀ R y) with hgdef
  have hg : ContDiffOn ℝ 1 g polarBox :=
    hf.comp (contDiff_polarMap x₀ R).contDiffOn fun y hy => polarMap_mem hR hy
  have hab : ∀ i, (!₂[1, -π] : E2) i < (!₂[2, π] : E2) i := by
    intro i; fin_cases i <;> simp [pi_pos]
  have hL : ∀ i, (!₂[2, π] : E2) i - (!₂[1, -π] : E2) i ≤ 2 * π := by
    intro i; fin_cases i <;> simp <;> linarith [pi_gt_three]
  obtain ⟨c, hc⟩ := Sobolev.poincare_box_exists hab hg (p := 2) (by norm_num) hL
  simp only [ENNReal.rpow_two, Nat.cast_ofNat] at hc
  change ∫⁻ y in polarBox, ‖g y - c‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * (2 * π)) ^ 2 *
    ∫⁻ y in polarBox, ‖fderiv ℝ g y‖ₑ ^ 2 at hc
  refine ⟨c, ?_⟩
  rw [lintegral_annulus_eq _ x₀ hR, lintegral_annulus_eq _ x₀ hR]
  have hval : ∀ y ∈ polarBox, ENNReal.ofReal (y 0) * ‖f (polarMap x₀ R y) - c‖ₑ ^ 2 ≤
      2 * ‖g y - c‖ₑ ^ 2 := fun y hy => by
    have h2 : y 0 < 2 := ((mem_polarBox.1 hy).1.2)
    have : ENNReal.ofReal (y 0) ≤ 2 := (ENNReal.ofReal_le_ofReal h2.le).trans_eq (by simp)
    exact mul_le_mul_left this _
  have hder : ∀ y ∈ polarBox, ‖fderiv ℝ g y‖ₑ ^ 2 ≤
      ENNReal.ofReal (9 * R ^ 2) * (ENNReal.ofReal (y 0) * ‖fderiv ℝ f (polarMap x₀ R y)‖ₑ ^ 2) :=
    fun y hy => by
    have h1 : 1 < y 0 := (mem_polarBox.1 hy).1.1
    have h2 : y 0 < 2 := (mem_polarBox.1 hy).1.2
    have hdf : DifferentiableAt ℝ f (polarMap x₀ R y) :=
      (hf.differentiableOn one_ne_zero).differentiableAt (hSo.mem_nhds (polarMap_mem hR hy))
    have hn := norm_fderiv_comp_polarMap_le x₀ hR.le hdf
    rw [abs_of_pos (by linarith)] at hn
    have hn' : ‖fderiv ℝ g y‖ ≤ 3 * R * ‖fderiv ℝ f (polarMap x₀ R y)‖ :=
      hn.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn' 2
    have : 0 ≤ ‖fderiv ℝ f (polarMap x₀ R y)‖ ^ 2 := by positivity
    nlinarith
  have hK : (2 : ℝ≥0∞) * (ENNReal.ofReal (2 * (2 * π)) ^ 2 * ENNReal.ofReal (9 * R ^ 2)) =
      ENNReal.ofReal (288 * π ^ 2 * R ^ 2) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc ENNReal.ofReal (R ^ 2) *
        ∫⁻ y in polarBox, ENNReal.ofReal (y 0) * ‖f (polarMap x₀ R y) - c‖ₑ ^ 2
      ≤ ENNReal.ofReal (R ^ 2) * ∫⁻ y in polarBox, 2 * ‖g y - c‖ₑ ^ 2 := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_polarBox hval)
    _ = ENNReal.ofReal (R ^ 2) * (2 * ∫⁻ y in polarBox, ‖g y - c‖ₑ ^ 2) := by
        rw [lintegral_const_mul' _ _ (by simp)]
    _ ≤ ENNReal.ofReal (R ^ 2) * (2 * (ENNReal.ofReal (2 * (2 * π)) ^ 2 *
          ∫⁻ y in polarBox, ‖fderiv ℝ g y‖ₑ ^ 2)) := by gcongr
    _ ≤ ENNReal.ofReal (R ^ 2) * (2 * (ENNReal.ofReal (2 * (2 * π)) ^ 2 *
          ∫⁻ y in polarBox, ENNReal.ofReal (9 * R ^ 2) *
            (ENNReal.ofReal (y 0) * ‖fderiv ℝ f (polarMap x₀ R y)‖ₑ ^ 2))) := by
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (setLIntegral_mono' measurableSet_polarBox hder)))
    _ = ENNReal.ofReal (288 * π ^ 2 * R ^ 2) * (ENNReal.ofReal (R ^ 2) *
          ∫⁻ y in polarBox, ENNReal.ofReal (y 0) * ‖fderiv ℝ f (polarMap x₀ R y)‖ₑ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hK]; ring

/-- **Poincaré inequality on an annulus**, scale invariant: for `f ∈ C¹` there is `c ∈ ℝ` with
`∫_{R < |x - x₀| < 2R} |f - c|² ≤ 288 π² R² ∫_{R < |x - x₀| < 2R} |Df|²`. -/
theorem poincare_annulus {f : E2 → ℝ} (hf : ContDiff ℝ 1 f) (x₀ : E2) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, ∫ x in ball x₀ (2 * R) \ closedBall x₀ R, (f x - c) ^ 2 ≤
      288 * π ^ 2 * R ^ 2 * ∫ x in ball x₀ (2 * R) \ closedBall x₀ R, ‖fderiv ℝ f x‖ ^ 2 := by
  set S := ball x₀ (2 * R) \ closedBall x₀ R with hSdef
  obtain ⟨c, hc⟩ := poincare_annulus_lintegral hR hf.contDiffOn
  refine ⟨c, ?_⟩
  have hSK : S ⊆ closedBall x₀ (2 * R) := sdiff_subset.trans ball_subset_closedBall
  have hI : ∀ {F : E2 → ℝ}, Continuous F → IntegrableOn F S := fun hF =>
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hSK
  have hI1 : IntegrableOn (fun x => (f x - c) ^ 2) S := hI (by fun_prop)
  have hI2 : IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 2) S :=
    hI ((hf.continuous_fderiv one_ne_zero).norm.pow 2)
  have e : ∀ a : ℝ, ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := fun a => by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have e' : ∀ L : E2 →L[ℝ] ℝ, ‖L‖ₑ ^ 2 = ENNReal.ofReal (‖L‖ ^ 2) := fun L => by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [e, e', Real.norm_eq_abs, sq_abs] at hc
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      hI1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      hI2.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 288 * π ^ 2 * R ^ 2),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hI2.lintegral_lt_top.ne) hc

/-- `|Df|² ≤ (∂₀f)² + (∂₁f)²`. -/
theorem norm_fderiv_sq_le_pd (f : E2 → ℝ) (x : E2) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ pd 0 f x ^ 2 + pd 1 f x ^ 2 := by
  have hs : 0 ≤ pd 0 f x ^ 2 + pd 1 f x ^ 2 := by positivity
  have h : ‖fderiv ℝ f x‖ ≤ √(pd 0 f x ^ 2 + pd 1 f x ^ 2) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z => by
      rw [Real.norm_eq_abs]
      calc |fderiv ℝ f x z| ≤ √(‖z‖ ^ 2 * (pd 0 f x ^ 2 + pd 1 f x ^ 2)) :=
            Real.abs_le_sqrt (sq_fderiv_apply_le f x z)
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hs)

/-- **Poincaré inequality on an annulus**, with partial derivatives. -/
theorem poincare_annulus_pd {f : E2 → ℝ} (hf : ContDiff ℝ 1 f) (x₀ : E2) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, ∫ x in ball x₀ (2 * R) \ closedBall x₀ R, (f x - c) ^ 2 ≤
      288 * π ^ 2 * R ^ 2 *
        ∫ x in ball x₀ (2 * R) \ closedBall x₀ R, (pd 0 f x ^ 2 + pd 1 f x ^ 2) := by
  obtain ⟨c, hc⟩ := poincare_annulus hf x₀ hR
  refine ⟨c, hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have hSK : ball x₀ (2 * R) \ closedBall x₀ R ⊆ closedBall x₀ (2 * R) :=
    sdiff_subset.trans ball_subset_closedBall
  refine setIntegral_mono_on ?_ ?_ (measurableSet_ball.diff measurableSet_closedBall)
    fun x _ => norm_fderiv_sq_le_pd f x
  · exact ((((hf.continuous_fderiv one_ne_zero).norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set hSK
  · have hc : Continuous fun x => pd 0 f x ^ 2 + pd 1 f x ^ 2 :=
      ((continuous_pd_of_C1 hf 0).pow 2).add ((continuous_pd_of_C1 hf 1).pow 2)
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hSK

end ClampedCone
