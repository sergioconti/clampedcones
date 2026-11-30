/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Part9
/-!
# Proof of [CC] Theorem 2.1, part 10: real-number bookkeeping

Powers of `h` for the scales `k₁, j₁, j₂` of `FvK/Scales` ([CC] §6, Step 2), the choice of `h₀`
(`exists_h0`), and the plate energy of a `C²` map as a real integral (`energyN_eq`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Plate

theorem exists_h0 {P : ℝ → Prop} (h : ∀ᶠ h in 𝓝[>] (0 : ℝ), P h) :
    ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ → P h := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hP⟩ := h
  refine ⟨ε, hε, fun x hx hxε => hP ?_ hx⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hx]; exact hxε

theorem rpow_two_eq {h : ℝ} (_hh : 0 < h) : h ^ 2 = h ^ (2 : ℝ) := by
  rw [← Real.rpow_natCast]; norm_num

/-- `4ⁿ h² ≤ h^{3/4}` if `4^M ≤ h^{-5/4}` and `n ≤ M`. -/
theorem pow4_mul_sq_le {h : ℝ} (hh : 0 < h) {n M : ℕ} (hn : n ≤ M)
    (hM : (4 : ℝ) ^ M ≤ h ^ (-(5 / 4 : ℝ))) : (4 : ℝ) ^ n * h ^ 2 ≤ h ^ (3 / 4 : ℝ) := by
  have h1 : (4 : ℝ) ^ n ≤ 4 ^ M := pow_le_pow_right₀ (by norm_num) hn
  have h2 : h ^ (-(5 / 4 : ℝ)) * h ^ 2 = h ^ (3 / 4 : ℝ) := by
    rw [rpow_two_eq hh, ← Real.rpow_add hh]; norm_num
  rw [← h2]
  exact mul_le_mul_of_nonneg_right (h1.trans hM) (by positivity)

/-- `4^j 2^k h ≤ h^{1/4}`. -/
theorem pow_mul_le_quarter {h : ℝ} (hh : 0 < h) {j k : ℕ} (hj : (4 : ℝ) ^ j ≤ h ^ (-(1 / 4 : ℝ)))
    (hk : (2 : ℝ) ^ k ≤ h ^ (-(1 / 2 : ℝ))) : (4 : ℝ) ^ j * 2 ^ k * h ≤ h ^ (1 / 4 : ℝ) := by
  have e : h ^ (-(1 / 4 : ℝ)) * h ^ (-(1 / 2 : ℝ)) * h = h ^ (1 / 4 : ℝ) := by
    have e1 : h ^ (-(1 / 4 : ℝ)) * h ^ (-(1 / 2 : ℝ)) * h ^ (1 : ℝ) = h ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hh, ← Real.rpow_add hh]; norm_num
    rwa [Real.rpow_one] at e1
  rw [← e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hj hk (by positivity) (by positivity)) hh.le

theorem rpow_34_le_14 {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) : h ^ (3 / 4 : ℝ) ≤ h ^ (1 / 4 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)

theorem rpow_34_le_one {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) : h ^ (3 / 4 : ℝ) ≤ 1 :=
  Real.rpow_le_one hh.le hh1 (by norm_num)

theorem log_one_div_eq {h : ℝ} : log (1 / h) = -log h := by
  rw [one_div, Real.log_inv]

theorem energyN_eq {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) (h : ℝ) :
    energyN h u = ENNReal.ofReal ((∫ x in ball 0 1, dO (gradU u x) ^ 2) +
      h ^ 2 * ∫ x in ball 0 1, hessSqU u x) := by
  have hc1 : Continuous fun x => dO (gradU u x) ^ 2 :=
    (continuous_dO.comp (continuous_gradU fun α => (hu α).of_le (by norm_num))).pow 2
  have hc2 : Continuous (hessSqU u) := continuous_hessSqU hu
  have hB1 : ∀ {f : E2 → ℝ}, Continuous f → IntegrableOn f (ball (0 : E2) 1) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
      ball_subset_closedBall
  have hi : IntegrableOn (fun x => dO (gradU u x) ^ 2 + h ^ 2 * hessSqU u x) (ball (0 : E2) 1) :=
    (hB1 hc1).add ((hB1 hc2).const_mul _)
  unfold energyN
  rw [← integral_const_mul, ← integral_add (hB1 hc1) ((hB1 hc2).const_mul _),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by
      have := hessSqU_nonneg u x
      positivity)]

end ClampedCone.Plate
