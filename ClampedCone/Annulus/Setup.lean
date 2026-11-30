/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Part9
/-!
# The standing hypotheses outside a disk ([CC] Appendix A)

The verification of `Plate.Setup` (the standing hypotheses of [CC] §7.2, Steps 1 and 3) for a map
`U ∈ C²_c` of which only the following is known outside the disk `B_{r₀}`: `|DU|² ≤ 4 + 2e²` on
`B₄ ∖ B_{r₀}` and `|DU|² ≤ B + 2e²` on `ℝ² ∖ B_{r₀}`, with `e = dist(DU, O(2,3))` on
`B̄₄ ∖ B_{r₀}`. This is `Plate/Part9` (`slope_ext`, `avg_ext`, `met_ext`) without the
extension of a clamped map: the pointwise bounds are used only on balls which stay outside
`B_{r₀}`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Plate

/-- The slope bound for the mollified map from a pointwise bound on the ball `B̄_{ε_m/2}(x)`. -/
theorem slope_gen (ker : Kernel) {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α))
    {D : E2 → ℝ} (hDc : Continuous D) (hDs : HasCompactSupport D) (hD0 : ∀ y, 0 ≤ D y)
    {m N : ℕ} (hm : m < N) {x : E2} {B : ℝ}
    (hb : ∀ z ∈ closedBall x (epsM m / 2), ∑ ι, gradF U ι z ^ 2 ≤ B + 2 * D z) :
    ‖gradU (PmF ker m N U) x‖ ^ 2 ≤ B + 2 * (cOm ker * 4 ^ m) * ∫ y, D y := by
  obtain ⟨hcΩ, hΩ⟩ := om_spec ker
  obtain ⟨hs, h0, -, hint1, -, hsup0, -⟩ := hΩ m N
  have hΩc := hasCompactSupport_OmK ker m N
  have hg : ∀ ι : Fin 2 × Fin 3, Continuous (gradF U ι) := fun ι =>
    continuous_pd_of_C1 ((hU ι.2).of_le (by norm_num)) ι.1
  have e1 : ∀ ι : Fin 2 × Fin 3, gradF (PmF ker m N U) ι x = Pm ker m N (gradF U ι) x :=
    fun ι => by simp only [gradF, PmF]; rw [pd_Pm ker m N ((hU ι.2).of_le (by norm_num)) ι.1]
  have hb' : ∀ ι, (gradF (PmF ker m N U) ι x) ^ 2 ≤
      ∫ y, OmK ker m N y * gradF U ι (x - y) ^ 2 := fun ι => by
    rw [e1]
    have h1 := abs_Pm_le_integral ker hm (hg ι) x
    have h2 := sq_kernelInt_le hs.continuous hΩc h0 (hg ι).abs (fun _ => abs_nonneg _) x
    rw [hint1, one_mul] at h2
    simp only [sq_abs] at h2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h3
    exact h3.trans h2
  have hi : ∀ ι : Fin 2 × Fin 3, Integrable fun y => OmK ker m N y * gradF U ι (x - y) ^ 2 :=
    fun ι => Continuous.integrable_of_hasCompactSupport
      (hs.continuous.mul (((hg ι).comp (continuous_const.sub continuous_id)).pow 2)) hΩc.mul_right
  have hiD : Integrable fun y => OmK ker m N y * (B + 2 * D (x - y)) :=
    (hs.continuous.mul (continuous_const.add (continuous_const.mul
      (hDc.comp (continuous_const.sub continuous_id))))).integrable_of_hasCompactSupport
      hΩc.mul_right
  rw [normSq_gradU_eq_sum]
  calc ∑ ι, gradF (PmF ker m N U) ι x ^ 2
      ≤ ∑ ι, ∫ y, OmK ker m N y * gradF U ι (x - y) ^ 2 := Finset.sum_le_sum fun ι _ => hb' ι
    _ = ∫ y, OmK ker m N y * ∑ ι, gradF U ι (x - y) ^ 2 := by
        rw [← integral_finsetSum _ fun ι _ => hi ι]
        congr 1; funext y; rw [Finset.mul_sum]
    _ ≤ ∫ y, OmK ker m N y * (B + 2 * D (x - y)) := by
        have hI : Integrable fun y => OmK ker m N y * ∑ ι, gradF U ι (x - y) ^ 2 := by
          have ef : (fun y => OmK ker m N y * ∑ ι, gradF U ι (x - y) ^ 2) =
              fun y => ∑ ι, OmK ker m N y * gradF U ι (x - y) ^ 2 := by
            funext y; rw [Finset.mul_sum]
          rw [ef]; exact integrable_finsetSum _ fun ι _ => hi ι
        refine integral_mono hI hiD fun y => ?_
        by_cases hy : OmK ker m N y = 0
        · simp [hy]
        · have hy' : ‖y‖ ≤ epsM m / 2 := by
            simpa using tsupport_OmK_subset ker m N (subset_tsupport _ hy)
          refine mul_le_mul_of_nonneg_left (hb _ ?_) (h0 y)
          rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy'
    _ = B + 2 * ∫ y, OmK ker m N y * D (x - y) := by
        have e : (fun y => OmK ker m N y * (B + 2 * D (x - y))) =
            fun y => B * OmK ker m N y + 2 * (OmK ker m N y * D (x - y)) := by
          funext y; ring
        have j1 : Integrable fun y => B * OmK ker m N y :=
          (hs.continuous.integrable_of_hasCompactSupport hΩc).const_mul B
        have j2 : Integrable fun y => 2 * (OmK ker m N y * D (x - y)) :=
          (Continuous.integrable_of_hasCompactSupport
            (hs.continuous.mul (hDc.comp (continuous_const.sub continuous_id)))
            hΩc.mul_right).const_mul 2
        rw [e, integral_add j1 j2, integral_const_mul, integral_const_mul, hint1, mul_one]
    _ ≤ B + 2 * (cOm ker * 4 ^ m) * ∫ y, D y := by
        have := kernelInt_le_sup hsup0 h0 hDc hDs hD0 x
        linarith

/-- The mean slope bound on `B_{ε_m/2}(x)` from a pointwise bound on that ball. -/
theorem avg_gen {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α))
    {D : E2 → ℝ} (hDc : Continuous D) (hDs : HasCompactSupport D) (hD0 : ∀ y, 0 ≤ D y)
    (m : ℕ) (x : E2) {B : ℝ}
    (hb : ∀ z ∈ ball x (epsM m / 2), ∑ ι, gradF U ι z ^ 2 ≤ B + 2 * D z) :
    ⨍ y in ball x (epsM m / 2), ∑ ι, gradF U ι y ^ 2 ≤ B + 3 * 4 ^ m * ∫ y, D y := by
  have hε := epsM_pos m
  set r := epsM m / 2
  have hr : 0 < r := by positivity
  have hv : volume.real (ball x r) = π * r ^ 2 := measureReal_ball_eq_pi x hr.le
  have hvp : 0 < volume.real (ball x r) := by rw [hv]; positivity
  have hf : Continuous fun y => ∑ ι, gradF U ι y ^ 2 :=
    continuous_finsetSum _ fun ι _ =>
      (continuous_pd_of_C1 ((hU ι.2).of_le (by norm_num)) ι.1).pow 2
  have hDi : Integrable D := hDc.integrable_of_hasCompactSupport hDs
  have hBo : ∀ {g : E2 → ℝ}, Continuous g → IntegrableOn g (ball x r) := fun hg =>
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hD : ∫ y in ball x r, D y ≤ ∫ y, D y :=
    setIntegral_le_integral hDi (Eventually.of_forall hD0)
  have h1 : ∫ y in ball x r, ∑ ι, gradF U ι y ^ 2 ≤
      B * volume.real (ball x r) + 2 * ∫ y, D y := by
    have j1 : IntegrableOn (fun _ : E2 => B) (ball x r) :=
      integrableOn_const (volume_ball_ne_top x r)
    have j2 : IntegrableOn (fun y => 2 * D y) (ball x r) := (hBo hDc).const_mul 2
    calc ∫ y in ball x r, ∑ ι, gradF U ι y ^ 2 ≤ ∫ y in ball x r, (B + 2 * D y) :=
          setIntegral_mono_on (hBo hf) (j1.add j2) measurableSet_ball fun y hy => hb y hy
      _ = B * volume.real (ball x r) + 2 * ∫ y in ball x r, D y := by
          rw [integral_add j1 j2, setIntegral_const, smul_eq_mul, integral_const_mul, mul_comm]
      _ ≤ _ := by linarith
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvp]
  have hpi := Real.pi_gt_three
  have hq : (1 / 4 : ℝ) ^ m * 4 ^ m = 1 := by rw [← mul_pow]; norm_num
  have hr2 : r ^ 2 = (1 / 4) ^ m / 4 := by
    simp only [r, epsM]; rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
  have hDn : 0 ≤ ∫ y, D y := integral_nonneg hD0
  have key : 2 * ∫ y, D y ≤ volume.real (ball x r) * (3 * 4 ^ m * ∫ y, D y) := by
    rw [hv, hr2]
    rw [show π * ((1 / 4) ^ m / 4) * (3 * 4 ^ m * ∫ y, D y) =
      3 * π / 4 * ((1 / 4) ^ m * 4 ^ m) * ∫ y, D y by ring, hq, mul_one]
    nlinarith
  nlinarith

/-- **The standing hypotheses outside `B_{r₀}`.** -/
theorem setup_of_bounds (ker : Kernel) {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α))
    (hUc : ∀ α, HasCompactSupport (U α)) {N mstar : ℕ} (hN : mstar < N) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    {e : E2 → ℝ} (hec : Continuous e) (hes : HasCompactSupport e) (he0 : ∀ y, 0 ≤ e y)
    {B : ℝ} (hB : 0 ≤ B)
    (hnear : ∀ z : E2, r₀ < ‖z‖ → ‖z‖ < 4 → ∑ ι, gradF U ι z ^ 2 ≤ 4 + 2 * e z ^ 2)
    (hfar : ∀ z : E2, r₀ < ‖z‖ → ∑ ι, gradF U ι z ^ 2 ≤ B + 2 * e z ^ 2)
    (hmet : ∀ y : E2, r₀ ≤ ‖y‖ → ‖y‖ < 4 → dO (gradU U y) ≤ e y)
    (hsmall : ∀ m ≤ mstar, 2 * (cOm ker * 4 ^ m) * (∫ y, e y ^ 2) ≤ 1 ∧
      3 * 4 ^ m * (∫ y, e y ^ 2) ≤ 1) :
    Setup ker U N mstar (B + 1) e r₀ := by
  have he2c : Continuous fun y => e y ^ 2 := hec.pow 2
  have he2s : HasCompactSupport fun y => e y ^ 2 :=
    hes.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have he20 : ∀ y, 0 ≤ e y ^ 2 := fun y => sq_nonneg _
  refine ⟨hU, hUc, hN, hr₀, by linarith, fun m hm x hx0 hx => ?_, fun m hm x hx0 => ?_,
    hec, hes, he0, fun y hy0 hy a b => ?_⟩
  · have hmN : m < N := lt_of_le_of_lt hm hN
    have hε := epsM_pos m
    have hε1 : epsM m ≤ 1 := epsM_le_one m
    refine (slope_gen ker hU he2c he2s he20 hmN (B := 4) fun z hz => hnear z ?_ ?_).trans ?_
    · rw [mem_closedBall, dist_eq_norm] at hz
      have := norm_sub_norm_le x z; rw [norm_sub_rev] at hz; linarith
    · rw [mem_closedBall, dist_eq_norm] at hz
      have h := norm_sub_le x (x - z); rw [sub_sub_cancel] at h; rw [norm_sub_rev] at hz; linarith
    · linarith [(hsmall m hm).1]
  · have hε := epsM_pos m
    refine (avg_gen hU he2c he2s he20 m x fun z hz => hfar z ?_).trans ?_
    · rw [mem_ball, dist_eq_norm] at hz
      have := norm_sub_norm_le x z; rw [norm_sub_rev] at hz; linarith
    · linarith [(hsmall m hm).2]
  · rw [gmet_eq_gm]
    refine (abs_gm_sub_le _ a b).trans ?_
    have h1 := hmet y hy0 hy
    have h0 := dO_nonneg (gradU U y)
    nlinarith [he0 y]

end ClampedCone.Plate
