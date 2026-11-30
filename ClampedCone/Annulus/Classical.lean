/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Annulus.Bound
import ClampedCone.Annulus.Glue
/-!
# [CC] Theorem A.1 (annuli): classically clamped `C²` competitors

`nl_annulus_lower_classical`: the lower bound of `nl_annulus_lower` for maps which are `C²` on a
neighbourhood of the closed annulus `B̄₁ ∖ B_R(x₀)` and clamped on `∂B₁` in the classical sense
(`u = y_c`, `Du = Dy_c`). By `glue_classical` such a map is glued to the cone in a layer of width
`ε` outside `B₁` and rescaled by `1 + ε`; the lower bound for admissible maps is applied to the
rescaled annulus at thickness `h/(1+ε)`, and `ε → 0`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- **[CC] Theorem A.1**, lower bound, for classically clamped `C²` maps. -/
theorem nl_annulus_lower_classical (C : NLCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (x₀ : E2) (R : ℝ), h ≤ R → ball x₀ (2 * R) ⊆ ball 0 1 →
      ∀ (u : Fin 3 → E2 → ℝ) (O : Set E2), IsOpen O → closedBall (0 : E2) 1 \ ball x₀ R ⊆ O →
      (∀ α, ContDiffOn ℝ 2 (u α) O) →
      (∀ α, ∀ x : E2, ‖x‖ = 1 → u α x = C.y α x ∧ ∀ i, pd i (u α) x = pd i (C.y α) x) →
        c * h ^ 2 * log (1 / R) ≤
          ∫ x in ball 0 1 \ closedBall x₀ R, (dO (gradU u x) ^ 2 + h ^ 2 * hessSqU u x) := by
  obtain ⟨c, hc, H⟩ := nl_annulus_lower C hC
  refine ⟨c, hc, fun h hh h1 x₀ R hhR hball u O hO hsub hu hbc => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le hh hhR
  have hhole : closedBall x₀ R ⊆ ball (0 : E2) 1 :=
    (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨K, hK0, hG⟩ := glue_classical C hR0 hhole hO hsub hu hbc
  set Eu := ∫ x in ball 0 1 \ closedBall x₀ R, (dO (gradU u x) ^ 2 + h ^ 2 * hessSqU u x)
  set LR := log (1 / R)
  have hxR := norm_add_le_of_ball_subset (by positivity) hball
  have hR1 : R ≤ 1 / 2 := by have := norm_nonneg x₀; linarith
  have hLR0 : 0 ≤ LR := log_nonneg (by rw [le_div_iff₀ hR0]; linarith)
  -- for every small `ε`
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
      c * h ^ 2 * LR ≤ Eu + 2 * K * ε * (1 + h ^ 2) := by
    intro ε hε hε8
    obtain ⟨w, hw, hwE⟩ := hG ε hε hε8
    set r := 1 + ε
    have hr : 0 < r := by positivity
    have hr1 : 1 ≤ r := by simp only [r]; linarith
    have hr2 : r ^ 2 ≤ 2 := by simp only [r]; nlinarith
    set h' := h / r
    have hh' : 0 < h' := by positivity
    have hh'1 : h' ≤ 1 := (div_le_self hh.le hr1).trans h1
    have hhR' : h' ≤ r⁻¹ * R := by
      simp only [h']; rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hhR (by positivity)
    have hball' : ball (r⁻¹ • x₀) (2 * (r⁻¹ * R)) ⊆ ball (0 : E2) 1 := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have hy' : r • y ∈ ball x₀ (2 * R) := by
        rw [mem_ball, dist_eq_norm]
        have e : r • y - x₀ = r • (y - r⁻¹ • x₀) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        rw [e, norm_smul, Real.norm_of_nonneg hr.le]
        calc r * ‖y - r⁻¹ • x₀‖ < r * (2 * (r⁻¹ * R)) := mul_lt_mul_of_pos_left hy hr
          _ = 2 * R := by field_simp
      have h2 := mem_ball_zero_iff.1 (hball hy')
      rw [norm_smul, Real.norm_of_nonneg hr.le] at h2
      rw [mem_ball_zero_iff]; nlinarith [norm_nonneg y]
    have hlow := H h' hh' hh'1 (r⁻¹ • x₀) (r⁻¹ * R) hhR' hball' w hw
    -- the energy of `w` as one integral
    set A' := ball (0 : E2) 1 \ closedBall (r⁻¹ • x₀) (r⁻¹ * R)
    have hmA' : MeasurableSet A' := measurableSet_ball.diff measurableSet_closedBall
    have hiD : IntegrableOn (fun x => dO (gradU w x) ^ 2) A' :=
      (((continuous_dO.comp (continuous_gradU fun α =>
        (hw.u_smooth α).of_le (by norm_num))).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E2) 1)).mono_set (sdiff_subset.trans ball_subset_closedBall)
    have hiH : IntegrableOn (hessSqU w) A' :=
      ((continuous_hessSqU hw.u_smooth).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E2) 1)).mono_set (sdiff_subset.trans ball_subset_closedBall)
    have hsplit : ∫ x in A', (dO (gradU w x) ^ 2 + h' ^ 2 * hessSqU w x) =
        (∫ x in A', dO (gradU w x) ^ 2) + h' ^ 2 * ∫ x in A', hessSqU w x := by
      rw [integral_add hiD (hiH.const_mul _), integral_const_mul]
    have hE := hwE h hh
    rw [hsplit] at hE
    -- `log(r/R) ≥ log(1/R)`
    have hlog : LR ≤ log (1 / (r⁻¹ * R)) := by
      apply log_le_log (by positivity)
      rw [one_div_le_one_div (by positivity) (by positivity)]
      exact mul_le_of_le_one_left hR0.le (inv_le_one_of_one_le₀ hr1)
    have h3 : c * h' ^ 2 * LR ≤ ((r ^ 2)⁻¹) * Eu + K * ε * (1 + h ^ 2) := by
      have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ c * h' ^ 2)
      linarith
    have eh : h' ^ 2 = (r ^ 2)⁻¹ * h ^ 2 := by simp only [h']; field_simp
    rw [eh] at h3
    have h4 : c * h ^ 2 * LR ≤ Eu + r ^ 2 * (K * ε * (1 + h ^ 2)) := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ r ^ 2)
      have e1 : r ^ 2 * (c * ((r ^ 2)⁻¹ * h ^ 2) * LR) = c * h ^ 2 * LR := by field_simp
      have e2 : r ^ 2 * ((r ^ 2)⁻¹ * Eu + K * ε * (1 + h ^ 2)) =
          Eu + r ^ 2 * (K * ε * (1 + h ^ 2)) := by field_simp
      linarith
    have h5 : r ^ 2 * (K * ε * (1 + h ^ 2)) ≤ 2 * (K * ε * (1 + h ^ 2)) :=
      mul_le_mul_of_nonneg_right hr2 (by positivity)
    linarith
  -- `ε → 0`
  by_contra hcon
  push Not at hcon
  set δ := c * h ^ 2 * LR - Eu
  have hδ : 0 < δ := by simp only [δ]; linarith
  set ε := min (1 / 8) (δ / (4 * (K + 1) * (1 + h ^ 2)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have h1 := key ε hε (min_le_left _ _)
  have h2 : 2 * K * ε * (1 + h ^ 2) ≤ δ / 2 := by
    have hεle : ε ≤ δ / (4 * (K + 1) * (1 + h ^ 2)) := min_le_right _ _
    have hp : 0 < 4 * (K + 1) * (1 + h ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left hεle (by positivity : (0 : ℝ) ≤ 2 * K * (1 + h ^ 2))
    have e : 2 * K * (1 + h ^ 2) * (δ / (4 * (K + 1) * (1 + h ^ 2))) =
        δ / 2 * (K / (K + 1)) := by field_simp; ring
    have hK1 : K / (K + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ δ / 2)
    nlinarith
  simp only [δ] at h2
  linarith

end ClampedCone
