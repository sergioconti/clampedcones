/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Convolution
/-!
# Difference quotients against a kernel ([CC] Lemma 4.2(ii))

For a probability kernel `K ≥ 0` supported in `B_r` and `φ ∈ C¹_c`:
`∫_Y ∫ K(x - y) |φ(y) - φ(x)|² dy dx ≤ r² ∫_{Y + B_r} |∇φ|²` (`setIntegral_kernel_diff_sq_le`),
and `|φ(x) - K * φ(x)|² ≤ ∫ K(x - y) |φ(y) - φ(x)|² dy` (Jensen, `sq_sub_conv_le`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Conv

/-- `|∇φ|² = (∂₀φ)² + (∂₁φ)²`. -/
def gradSq (φ : E2 → ℝ) (x : E2) : ℝ := pd 0 φ x ^ 2 + pd 1 φ x ^ 2

theorem gradSq_nonneg (φ : E2 → ℝ) (x : E2) : 0 ≤ gradSq φ x := by
  unfold gradSq; positivity

theorem continuous_gradSq {φ : E2 → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (gradSq φ) :=
  ((continuous_pd_of_C1 hφ 0).pow 2).add ((continuous_pd_of_C1 hφ 1).pow 2)

theorem hasCompactSupport_gradSq {φ : E2 → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (gradSq φ) :=
  ((hasCompactSupport_pd hφc 0).comp_left (g := fun z : ℝ => z ^ 2) (by norm_num)).add
    ((hasCompactSupport_pd hφc 1).comp_left (g := fun z : ℝ => z ^ 2) (by norm_num))

/-- The clamp `t ↦ max 0 (min t 1)`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

theorem continuous_clamp01 : Continuous clamp01 := by unfold clamp01; fun_prop

theorem clamp01_mem (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 := by
  unfold clamp01; constructor
  · exact le_max_left _ _
  · exact max_le zero_le_one (min_le_right _ _)

theorem clamp01_of_mem {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_left ht.2, max_eq_right ht.1.le]

theorem integrable_one_Ioc : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
  integrableOn_const (by simp)

theorem norm_clamp01_smul_le (t : ℝ) (z : E2) : ‖clamp01 t • z‖ ≤ ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_mem t).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (clamp01_mem t).2

/-- `|φ(x + z) - φ(x)|² ≤ |z|² ∫₀¹ |∇φ(x + tz)|² dt`. -/
theorem sq_sub_le_integral {φ : E2 → ℝ} (hφ : ContDiff ℝ 1 φ) (x z : E2) :
    (φ (x + z) - φ x) ^ 2 ≤ ‖z‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, gradSq φ (x + clamp01 t • z) := by
  have hfd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hDc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (x + t • z)) (fderiv ℝ φ (x + t • z) z) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => x + s • z) z t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_add x
    exact (hfd (x + t • z)).hasFDerivAt.comp_hasDerivAt t h1
  have hcont : Continuous fun t : ℝ => fderiv ℝ φ (x + t • z) z :=
    (hDc.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hftc : φ (x + z) - φ x = ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ φ (x + clamp01 t • z) z := by
    rw [← setIntegral_congr_fun measurableSet_Ioc (fun t ht => by rw [clamp01_of_mem ht]),
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
        (hcont.intervalIntegrable 0 1)]
    simp
  have hcc : Continuous fun t : ℝ => fderiv ℝ φ (x + clamp01 t • z) z :=
    hcont.comp continuous_clamp01
  have hint : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun hf => (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  rw [hftc]
  have hJ := sq_integral_weight_le (μ := volume.restrict (Ioc (0 : ℝ) 1)) (w := fun _ => 1)
    (f := fun t => fderiv ℝ φ (x + clamp01 t • z) z) (fun _ => zero_le_one) (by simp)
    integrable_one_Ioc (by simp only [one_mul]; exact hint hcc)
    (by simp only [one_mul]
        exact hint (f := fun t => (fderiv ℝ φ (x + clamp01 t • z) z) ^ 2) (hcc.pow 2))
  simp only [one_mul] at hJ
  refine hJ.trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hint (f := fun t => (fderiv ℝ φ (x + clamp01 t • z) z) ^ 2) (hcc.pow 2))
    (hint (continuous_const.mul
    ((continuous_gradSq hφ).comp (continuous_const.add
      (continuous_clamp01.smul continuous_const))))) fun t => ?_
  exact sq_fderiv_apply_le φ _ _

/-- `∫_Y |φ(x + z) - φ(x)|² ≤ |z|² ∫_{Y + B_r} |∇φ|²` for `|z| < r`. -/
theorem setIntegral_sq_sub_le {φ : E2 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {Y : Set E2} (hY : MeasurableSet Y) {r : ℝ} {z : E2} (hz : ‖z‖ < r) :
    ∫ x in Y, (φ (x + z) - φ x) ^ 2 ≤ ‖z‖ ^ 2 * ∫ x in thickening r Y, gradSq φ x := by
  have hg := continuous_gradSq hφ
  have hgc := hasCompactSupport_gradSq hφc
  obtain ⟨Rg, hRg0, hRg⟩ := exists_radius_of_hasCompactSupport hgc
  obtain ⟨Mg, hMg0, hMg⟩ := exists_abs_le_of_cc hg hgc
  set G : E2 → ℝ → ℝ := fun x t => gradSq φ (x + clamp01 t • z)
  have hGc : Continuous (Function.uncurry G) :=
    hg.comp (continuous_fst.add ((continuous_clamp01.comp continuous_snd).smul continuous_const))
  have hint : Integrable (Function.uncurry G) ((volume.restrict Y).prod
      (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine integrable_prod_of_le (a := (closedBall (0 : E2) (Rg + ‖z‖)).indicator fun _ => Mg)
      (b := fun _ => (1 : ℝ)) hGc.aestronglyMeasurable
      (integrable_indicator_closedBall _ _).restrict integrable_one_Ioc fun p => ?_
    obtain ⟨x, t⟩ := p
    simp only [Function.uncurry_apply_pair, G, mul_one]
    by_cases h0 : gradSq φ (x + clamp01 t • z) = 0
    · rw [h0, abs_zero]; exact indicator_closedBall_nonneg hMg0 _
    have h1 := hRg _ h0
    have hx : ‖x‖ ≤ Rg + ‖z‖ := by
      calc ‖x‖ = ‖(x + clamp01 t • z) - clamp01 t • z‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖x + clamp01 t • z‖ + ‖clamp01 t • z‖ := norm_sub_le _ _
        _ ≤ Rg + ‖z‖ := add_le_add h1 (norm_clamp01_smul_le t z)
    rw [indicator_closedBall_eq hx]; exact hMg _
  have hT0 : 0 ≤ ∫ x in thickening r Y, gradSq φ x :=
    setIntegral_nonneg isOpen_thickening.measurableSet fun x _ => gradSq_nonneg φ x
  calc ∫ x in Y, (φ (x + z) - φ x) ^ 2
      ≤ ∫ x in Y, ‖z‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, G x t :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
          (hint.integral_prod_left.const_mul _)
          (Eventually.of_forall fun x => sq_sub_le_integral hφ x z)
    _ = ‖z‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ∫ x in Y, G x t := by
        rw [integral_const_mul, integral_integral_swap hint]
    _ ≤ ‖z‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ∫ x in thickening r Y, gradSq φ x := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Eventually.of_forall fun t => setIntegral_nonneg hY fun x _ => gradSq_nonneg φ _)
          (integrableOn_const (by simp)) (Eventually.of_forall fun t => ?_)) (sq_nonneg _)
        exact setIntegral_comp_add_le hg hgc (gradSq_nonneg φ) hY
          ((norm_clamp01_smul_le t z).trans_lt hz)
    _ = ‖z‖ ^ 2 * ∫ x in thickening r Y, gradSq φ x := by simp

/-- Integrability of `(x, z) ↦ K(-z) |φ(x + z) - φ(x)|²`. -/
theorem integrable_kernel_diff {K φ : E2 → ℝ} {r : ℝ} (hK : Continuous K)
    (hKr : ∀ z, r ≤ ‖z‖ → K z = 0) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (μ : Measure E2) [SFinite μ] (hμ : μ ≤ volume) :
    Integrable (Function.uncurry fun x z => K (-z) * (φ (x + z) - φ x) ^ 2) (μ.prod volume) := by
  have hKc := hasCompactSupport_of_eq_zero hKr
  obtain ⟨Rφ, hRφ0, hRφ⟩ := exists_radius_of_hasCompactSupport hφc
  obtain ⟨Mφ, hMφ0, hMφ⟩ := exists_abs_le_of_cc hφ hφc
  refine integrable_prod_of_le
    (a := (closedBall (0 : E2) (Rφ + r)).indicator fun _ => 4 * Mφ ^ 2)
    (b := fun z => |K (-z)|) (Continuous.aestronglyMeasurable (by fun_prop))
    ((integrable_indicator_closedBall _ _).mono_measure hμ)
    (hK.integrable_of_hasCompactSupport hKc).comp_neg.abs fun p => ?_
  obtain ⟨x, z⟩ := p
  simp only [Function.uncurry_apply_pair, abs_mul]
  have hpos : 0 ≤ (closedBall (0 : E2) (Rφ + r)).indicator (fun _ => 4 * Mφ ^ 2) x * |K (-z)| :=
    mul_nonneg (indicator_closedBall_nonneg (by positivity) _) (abs_nonneg _)
  by_cases hk : K (-z) = 0
  · simp [hk]
  have hz : ‖z‖ < r := by
    rw [← norm_neg]; by_contra hc; exact hk (hKr _ (not_lt.1 hc))
  by_cases hd : φ (x + z) - φ x = 0
  · simpa [hd] using hpos
  have hx : ‖x‖ ≤ Rφ + r := by
    by_cases h1 : φ x = 0
    · have h2 : φ (x + z) ≠ 0 := by intro h; apply hd; rw [h, h1, sub_zero]
      have := hRφ _ h2
      calc ‖x‖ = ‖(x + z) - z‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖x + z‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ Rφ + r := by linarith
    · have := hRφ _ h1; linarith [norm_nonneg z]
  rw [indicator_closedBall_eq hx, mul_comm (|K (-z)|)]
  refine mul_le_mul_of_nonneg_right (α := ℝ) ?_ (abs_nonneg (K (-z)))
  rw [abs_of_nonneg (sq_nonneg _)]
  have h3 := hMφ (x + z)
  have h4 := hMφ x
  calc (φ (x + z) - φ x) ^ 2 ≤ (|φ (x + z)| + |φ x|) ^ 2 := by
        rw [← sq_abs (φ (x + z) - φ x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 2
    _ ≤ (Mφ + Mφ) ^ 2 := pow_le_pow_left₀ (by positivity) (add_le_add h3 h4) 2
    _ = 4 * Mφ ^ 2 := by ring

theorem integral_kernel_diff_eq (K φ : E2 → ℝ) (x : E2) :
    ∫ y, K (x - y) * (φ y - φ x) ^ 2 = ∫ z, K (-z) * (φ (x + z) - φ x) ^ 2 := by
  rw [← integral_add_left_eq_self (fun y => K (x - y) * (φ y - φ x) ^ 2) x]
  simp only [sub_add_cancel_left]

theorem integrable_kernel_diff_sq {K φ : E2 → ℝ} {r : ℝ} (hK : Continuous K)
    (hKr : ∀ z, r ≤ ‖z‖ → K z = 0) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (μ : Measure E2) [SFinite μ] (hμ : μ ≤ volume) :
    Integrable (fun x => ∫ y, K (x - y) * (φ y - φ x) ^ 2) μ := by
  simp_rw [integral_kernel_diff_eq K φ]
  exact (integrable_kernel_diff hK hKr hφ hφc μ hμ).integral_prod_left

/-- [CC] Lemma 4.2(ii) for a general kernel:
`∫_Y ∫ K(x-y)|φ(y) - φ(x)|² ≤ r² ∫_{Y + B_r} |∇φ|²`. -/
theorem setIntegral_kernel_diff_sq_le {K φ : E2 → ℝ} {r : ℝ} (hK : Continuous K)
    (hK0 : ∀ z, 0 ≤ K z) (hKr : ∀ z, r ≤ ‖z‖ → K z = 0) (hK1 : ∫ z, K z = 1)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {Y : Set E2} (hY : MeasurableSet Y) :
    ∫ x in Y, ∫ y, K (x - y) * (φ y - φ x) ^ 2 ≤
      r ^ 2 * ∫ x in thickening r Y, gradSq φ x := by
  have hKc := hasCompactSupport_of_eq_zero hKr
  have hint := integrable_kernel_diff hK hKr hφ.continuous hφc (volume.restrict Y)
    Measure.restrict_le_self
  have hT0 : 0 ≤ ∫ x in thickening r Y, gradSq φ x :=
    setIntegral_nonneg isOpen_thickening.measurableSet fun x _ => gradSq_nonneg φ x
  simp_rw [integral_kernel_diff_eq K φ]
  rw [integral_integral_swap hint]
  calc ∫ z, ∫ x in Y, K (-z) * (φ (x + z) - φ x) ^ 2
      = ∫ z, K (-z) * ∫ x in Y, (φ (x + z) - φ x) ^ 2 := by
        congr 1; funext z; exact integral_const_mul _ _
    _ ≤ ∫ z, K (-z) * (r ^ 2 * ∫ x in thickening r Y, gradSq φ x) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (hK0 _)
          (setIntegral_nonneg hY fun x _ => sq_nonneg _))
          ((hK.integrable_of_hasCompactSupport hKc).comp_neg.mul_const _)
          (Eventually.of_forall fun z => ?_)
        by_cases hk : K (-z) = 0
        · simp [hk]
        have hz : ‖z‖ < r := by
          rw [← norm_neg]; by_contra hc; exact hk (hKr _ (not_lt.1 hc))
        refine mul_le_mul_of_nonneg_left ((setIntegral_sq_sub_le hφ hφc hY hz).trans ?_) (hK0 _)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz.le 2) hT0
    _ = r ^ 2 * ∫ x in thickening r Y, gradSq φ x := by
        rw [integral_mul_const, integral_neg_eq_self, hK1, one_mul]

/-- Jensen: `|φ(x) - K * φ(x)|² ≤ ∫ K(x - y) |φ(y) - φ(x)|² dy`. -/
theorem sq_sub_conv_le {K φ : E2 → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (hK0 : ∀ z, 0 ≤ K z) (hK1 : ∫ z, K z = 1) (hφ : Continuous φ) (x : E2) :
    (φ x - conv K φ x) ^ 2 ≤ ∫ y, K (x - y) * (φ y - φ x) ^ 2 := by
  have hw : Integrable fun y => K (x - y) :=
    (hK.integrable_of_hasCompactSupport hKc).comp_sub_left x
  have hw1 : ∫ y, K (x - y) = 1 := by rw [integral_sub_left_eq_self K volume x, hK1]
  have hcs : HasCompactSupport fun y => K (x - y) :=
    hKc.comp_homeomorph (Homeomorph.subLeft x)
  have hi : ∀ {f : E2 → ℝ}, Continuous f → Integrable fun y => K (x - y) * f y := fun hf =>
    ((hK.comp (continuous_const.sub continuous_id)).mul hf).integrable_of_hasCompactSupport
      hcs.mul_right
  have hJ := sq_integral_weight_le (w := fun y => K (x - y)) (f := fun y => φ y - φ x)
    (fun y => hK0 _) hw1 hw (hi (hφ.sub continuous_const)) (hi ((hφ.sub continuous_const).pow 2))
  refine le_of_eq_of_le ?_ hJ
  rw [conv_eq_swap]
  simp_rw [mul_sub]
  rw [integral_sub (hi hφ) (hw.mul_const _), integral_mul_const, hw1, one_mul]
  ring

end ClampedCone.Conv
