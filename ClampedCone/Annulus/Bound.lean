/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Annulus.Lower
import ClampedCone.Annulus.Fill
import ClampedCone.Annulus.LargeR
import ClampedCone.Lobe.Radial
/-!
# [CC] Theorem A.1 (annuli): the lower bound for admissible `C²` maps

`nl_annulus_lower`: for a non-flat plate cone there is `c > 0` such that for `h ∈ (0, 1]`,
`R ≥ h` and `B_{2R}(x₀) ⊆ B₁`, every admissible `C²` map `u` (`= y_c` outside `B₁`) has energy at
least `c h² log(1/R)` on `B₁ ∖ B̄_R(x₀)`. Small holes (`log(1/R) ≥ L₀`, `h < h₀`) are
`nl_annulus_lobe` with the extension `fill_hole`; for `h ≥ h₀` the energy is monotone in `h`;
large holes (`log(1/R) < L₀`) use the ring `{1 - ρ < |x| < 1}` next to the clamped boundary
(`ring_bending_pos`, [CC] Appendix A, "large R").

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- A non-flat cone has different gradients at two points of the unit circle. -/
theorem NLCone.exists_gradU_ne (C : NLCone) (hC : ¬ C.IsFlat) :
    ∃ x₁ x₂ : E2, ‖x₁‖ = 1 ∧ ‖x₂‖ = 1 ∧ gradU C.y x₁ ≠ gradU C.y x₂ := by
  by_contra hne
  push Not at hne
  apply hC
  set e₀ : E2 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hconst : ∀ x : E2, x ≠ 0 → ∀ α a, pd a (C.y α) x = pd a (C.y α) e₀ := by
    intro x hx α a
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 := pd_homog (C.y_smooth α) (C.y_homog α) hn (x := ‖x‖⁻¹ • x)
      (by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu) a
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at h1
    have h2 := congrArg (fun P : E6 => P (a, α)) (hne _ _ hu he₀)
    simp only [gradU_apply] at h2
    rw [h1, h2]
  intro x hx α
  have h0 : ∀ i j, pd i (pd j (C.y α)) x = 0 := fun i j => by
    have hev : pd j (C.y α) =ᶠ[𝓝 x] fun _ => pd j (C.y α) e₀ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact hconst y hy α j
    rw [pd_congr hev]; simp [pd]
  simp [hessSq, h0]

/-- If `B_r(x₀) ⊆ B₁` then `|x₀| + r ≤ 1`. -/
theorem norm_add_le_of_ball_subset {x₀ : E2} {r : ℝ} (hr : 0 < r)
    (h : ball x₀ r ⊆ ball (0 : E2) 1) : ‖x₀‖ + r ≤ 1 := by
  have hx₀ : ‖x₀‖ < 1 := mem_ball_zero_iff.1 (h (mem_ball_self hr))
  by_contra hc
  push Not at hc
  set t := 1 - ‖x₀‖
  have ht : 0 < t := by simp only [t]; linarith
  obtain ⟨w, hw1, hw⟩ : ∃ w : E2, ‖w‖ = 1 ∧ ‖x₀ + t • w‖ = ‖x₀‖ + t := by
    by_cases h0 : x₀ = 0
    · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
      simp [h0, norm_smul, abs_of_pos ht]
    · have hn : 0 < ‖x₀‖ := norm_pos_iff.2 h0
      refine ⟨‖x₀‖⁻¹ • x₀, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], ?_⟩
      have e : x₀ + t • (‖x₀‖⁻¹ • x₀) = (1 + t / ‖x₀‖) • x₀ := by
        rw [smul_smul, add_smul, one_smul, div_eq_mul_inv]
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
  have hy : x₀ + t • w ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hw1, mul_one,
      Real.norm_of_nonneg ht.le]
    simp only [t]; linarith
  have := mem_ball_zero_iff.1 (h hy)
  rw [hw] at this; simp only [t] at this; linarith

/-- **[CC] Theorem A.1**, lower bound, for admissible `C²` maps. -/
theorem nl_annulus_lower (C : NLCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (x₀ : E2) (R : ℝ), h ≤ R → ball x₀ (2 * R) ⊆ ball 0 1 →
      ∀ u : Fin 3 → E2 → ℝ, AdmissibleN C u →
        c * h ^ 2 * log (1 / R) ≤ (∫ x in ball 0 1 \ closedBall x₀ R, dO (gradU u x) ^ 2) +
          h ^ 2 * ∫ x in ball 0 1 \ closedBall x₀ R, hessSqU u x := by
  obtain ⟨b₀, hb₀, hb₀c, hrad, lam, hlam0, hlam⟩ :=
    lobeN_nonNeutral C (C.nonNeutral_of_not_isFlat hC)
  obtain ⟨c₁, hc₁, h₀, hh₀, L₀, hsmall⟩ :=
    nl_annulus_lobe C hb₀ hb₀c hrad hlam0 hlam fill_hole
  obtain ⟨x₁, x₂, hx₁, hx₂, hne⟩ := C.exists_gradU_ne hC
  set L₁ := max L₀ 1
  have hL₁ : 1 ≤ L₁ := le_max_right _ _
  set ρ := min (1 / 2) (exp (-L₁))
  have hρ0 : 0 < ρ := lt_min (by norm_num) (exp_pos _)
  obtain ⟨c₂, hc₂, hlarge⟩ := ring_bending_pos C hx₁ hx₂ hne ρ hρ0 (min_le_left _ _)
  set c := min (c₁ * min 1 (h₀ ^ 2 / 4)) (c₂ / L₁)
  have hc : 0 < c := lt_min (mul_pos hc₁ (lt_min one_pos (by positivity))) (by positivity)
  refine ⟨c, hc, fun h hh hh1 x₀ R hhR hball u hu => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le hh hhR
  have hxR := norm_add_le_of_ball_subset (by positivity) hball
  set A := ball (0 : E2) 1 \ closedBall x₀ R
  have hmA : MeasurableSet A := measurableSet_ball.diff measurableSet_closedBall
  set Dd := ∫ x in A, dO (gradU u x) ^ 2
  set Iu := ∫ x in A, hessSqU u x
  have hDd0 : 0 ≤ Dd := setIntegral_nonneg hmA fun x _ => sq_nonneg _
  have hIu0 : 0 ≤ Iu := setIntegral_nonneg hmA fun x _ => hessSqU_nonneg u x
  set LR := log (1 / R)
  have hR1 : R ≤ 1 / 2 := by have := norm_nonneg x₀; linarith
  have hLR0 : 0 < LR := log_pos (by rw [lt_div_iff₀ hR0]; linarith)
  have hcLR : 0 ≤ LR := hLR0.le
  by_cases hsm : L₁ ≤ LR
  · have hL₀ : L₀ ≤ LR := (le_max_left _ _).trans hsm
    by_cases hh₀' : h < h₀
    · have := hsmall h hh hh₀' x₀ R hhR hL₀ hball u hu
      have hcc : c ≤ c₁ := (min_le_left _ _).trans (mul_le_of_le_one_right hc₁.le (min_le_left _ _))
      have := mul_le_mul_of_nonneg_right hcc (mul_nonneg (sq_nonneg h) hcLR)
      linarith
    · push Not at hh₀'
      set h' := h₀ / 2
      have hh' : 0 < h' := by positivity
      have hh'h : h' < h := by simp only [h']; linarith
      have := hsmall h' hh' (by simp only [h']; linarith) x₀ R (hh'h.le.trans hhR) hL₀ hball u hu
      have hmono : h' ^ 2 * Iu ≤ h ^ 2 * Iu :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh'.le hh'h.le 2) hIu0
      have hcc : c ≤ c₁ * (h₀ ^ 2 / 4) :=
        (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁.le)
      have hh2 : h ^ 2 ≤ 1 := by nlinarith
      have e1 : c₁ * (h₀ ^ 2 / 4) = c₁ * h' ^ 2 := by simp only [h']; ring
      have : c * h ^ 2 * LR ≤ c₁ * h' ^ 2 * LR := by
        calc c * h ^ 2 * LR ≤ c₁ * (h₀ ^ 2 / 4) * h ^ 2 * LR :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (sq_nonneg h)) hcLR
          _ ≤ c₁ * (h₀ ^ 2 / 4) * 1 * LR := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2 ?_) hcLR
              positivity
          _ = c₁ * h' ^ 2 * LR := by rw [e1, mul_one]
      linarith
  · push Not at hsm
    -- the ring next to the clamped boundary lies in the annulus
    have hsub : {x : E2 | 1 - ρ < ‖x‖ ∧ ‖x‖ < 1} ⊆ A := by
      intro y hy
      refine ⟨mem_ball_zero_iff.2 hy.2, ?_⟩
      rw [mem_closedBall, dist_eq_norm, not_le]
      have hρR : ρ ≤ R := by
        refine (min_le_right _ _).trans ?_
        have : -L₁ < log R := by
          have : log (1 / R) = -log R := by rw [one_div, log_inv]
          linarith
        calc exp (-L₁) ≤ exp (log R) := exp_le_exp.2 this.le
          _ = R := exp_log hR0
      have := norm_sub_norm_le y x₀
      linarith [hy.1]
    have hI := hlarge u hu
    have hIA : ∫ x in {x : E2 | 1 - ρ < ‖x‖ ∧ ‖x‖ < 1}, hessSqU u x ≤ Iu := by
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun y => hessSqU_nonneg u y)
        (Eventually.of_forall hsub)
      exact ((continuous_hessSqU hu.u_smooth).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E2) 1)).mono_set
        (sdiff_subset.trans ball_subset_closedBall)
    have hcc : c * LR ≤ c₂ := by
      have h1 : c ≤ c₂ / L₁ := min_le_right _ _
      calc c * LR ≤ c₂ / L₁ * L₁ := mul_le_mul h1 hsm.le hcLR (by positivity)
        _ = c₂ := by field_simp
    have : c * h ^ 2 * LR ≤ h ^ 2 * Iu := by
      calc c * h ^ 2 * LR = h ^ 2 * (c * LR) := by ring
        _ ≤ h ^ 2 * Iu := mul_le_mul_of_nonneg_left (hcc.trans (hI.trans hIA)) (sq_nonneg h)
    linarith

end ClampedCone
