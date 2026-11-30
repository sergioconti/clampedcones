/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Sobolev.Density2
import Sobolev.SecondOrder

/-!
# Density argument ([CC] §2.3), part 3: mollification near the cone

`mol n g = ρₙ ⋆ g` with the kernels `shrinkingBump n` of `rigidity` (radius `1/(n+1)`).
* locality outside `B̄_{1+1/(n+1)}` (`mol_eventuallyEq`);
* derivatives of mollified `C¹`/`C²` functions (`pd_mol`);
* uniform convergence on `B̄₂` for continuous functions (`eventually_abs_mol_sub_le`);
* weak derivatives agree a.e. with classical ones on `{|x| > 1}` where the function agrees with a
  `C¹` one (`ae_weak_eq_pd`);
* `∫ (f)² = ‖f‖₂²` (`lintegral_ofReal_sq_eq`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal Convolution

noncomputable section

namespace ClampedCone.Density

open DeGiorgi Sobolev

/-- `ρₙ ⋆ g`. -/
def mol (n : ℕ) (g : E2 → ℝ) : E2 → ℝ :=
  (shrinkingBump (d := 2) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

/-- The radius `1/(n+1)`. -/
def rad (n : ℕ) : ℝ := (shrinkingBump (d := 2) n).rOut

theorem eventually_rad_lt {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, rad n < δ := by
  have : Tendsto rad atTop (𝓝 0) := tendsto_shrinkingBump_rOut
  exact this.eventually (gt_mem_nhds hδ)

theorem mol_apply (n : ℕ) (g : E2 → ℝ) (x : E2) :
    mol n g x = ∫ t, (shrinkingBump (d := 2) n).normed volume t * g (x - t) := by
  simp [mol, convolution_def]

/-- Locality: if `g = g'` a.e. on `{|y| ≥ 1}`, then `ρₙ ⋆ g = ρₙ ⋆ g'` on `{|x| > 1 + rₙ}`. -/
theorem mol_eq_of_ae {g g' : E2 → ℝ} (hg : ∀ᵐ y : E2, 1 ≤ ‖y‖ → g y = g' y) (n : ℕ) {x : E2}
    (hx : 1 + rad n < ‖x‖) : mol n g x = mol n g' x := by
  rw [mol_apply, mol_apply]
  refine integral_congr_ae ?_
  have h1 := ((volume : Measure E2).measurePreserving_sub_left x).quasiMeasurePreserving.ae hg
  filter_upwards [h1] with t ht
  by_cases hts : t ∈ Function.support ((shrinkingBump (d := 2) n).normed volume)
  · rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at hts
    have : 1 ≤ ‖x - t‖ := by
      have := norm_sub_norm_le x t
      unfold rad at hx; linarith
    rw [ht this]
  · rw [Function.notMem_support] at hts
    simp [hts]

theorem mol_eventuallyEq {g g' : E2 → ℝ} (hg : ∀ᵐ y : E2, 1 ≤ ‖y‖ → g y = g' y) (n : ℕ)
    {x : E2} (hx : 1 + rad n < ‖x‖) : mol n g =ᶠ[𝓝 x] mol n g' := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (Set.mem_ofPred.2 hx)] with y hy
  exact mol_eq_of_ae hg n hy

theorem contDiff_mol {g : E2 → ℝ} (hg : LocallyIntegrable g volume) (n : ℕ) :
    ContDiff ℝ ∞ (mol n g) :=
  contDiff_mollify hg n

/-- `∂ᵢ (ρₙ ⋆ g) = ρₙ ⋆ ∂ᵢ g` for `g ∈ C¹`. -/
theorem pd_mol {g : E2 → ℝ} (hg : ContDiff ℝ 1 g) (n : ℕ) (i : Fin 2) :
    pd i (mol n g) = mol n (pd i g) :=
  pdC_convolution_eq_of_hasWeakPartialDeriv (shrinkingBump (d := 2) n).contDiff_normed
    (shrinkingBump (d := 2) n).hasCompactSupport_normed hg.continuous.locallyIntegrable
    (HasWeakPartialDeriv.of_contDiff isOpen_univ hg)

/-- `∂ᵢ (ρₙ ⋆ g) = ρₙ ⋆ Gᵢ` for a weak derivative on `ℝ²`. -/
theorem pd_mol_weak {g G : E2 → ℝ} {i : Fin 2} (hg : LocallyIntegrable g volume)
    (hw : HasWeakPartialDeriv i G g univ) (n : ℕ) : pd i (mol n g) = mol n G :=
  pdC_convolution_eq_of_hasWeakPartialDeriv (shrinkingBump (d := 2) n).contDiff_normed
    (shrinkingBump (d := 2) n).hasCompactSupport_normed hg hw

theorem abs_mol_sub_le {g : E2 → ℝ} (hg : Continuous g) (n : ℕ) {x : E2} {δ : ℝ}
    (h : ∀ y ∈ ball x (rad n), |g y - g x| ≤ δ) : |mol n g x - g x| ≤ δ := by
  have := ContDiffBump.dist_normed_convolution_le (φ := shrinkingBump (d := 2) n)
    (μ := volume) (x₀ := x) hg.aestronglyMeasurable (fun y hy => by
      rw [Real.dist_eq]; exact h y hy)
  rwa [Real.dist_eq] at this

/-- Uniform convergence of `ρₙ ⋆ g → g` on `B̄₂` for continuous `g`. -/
theorem eventually_abs_mol_sub_le {g : E2 → ℝ} (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : E2, ‖x‖ ≤ 2 → |mol n g x - g x| ≤ δ := by
  have huc : UniformContinuousOn g (closedBall (0 : E2) 3) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨η, hη, hηg⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
  filter_upwards [eventually_rad_lt (lt_min hη one_pos)] with n hn x hx
  refine abs_mol_sub_le hg n fun y hy => ?_
  rw [mem_ball] at hy
  have hy3 : y ∈ closedBall (0 : E2) 3 := by
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' y x
    rw [← dist_eq_norm] at this
    have := min_le_right η 1
    linarith
  have hx3 : x ∈ closedBall (0 : E2) 3 := by rw [mem_closedBall_zero_iff]; linarith
  have := hηg y hy3 x hx3 (hy.trans (hn.trans_le (min_le_left _ _)))
  rw [Real.dist_eq] at this
  exact this.le

/-! ### Weak derivatives near the cone -/

theorem hasWeakPartialDeriv_congr_ae {i : Fin 2} {g f f' : E2 → ℝ} {Ω : Set E2}
    (h : HasWeakPartialDeriv i g f Ω) (hff : f =ᵐ[volume.restrict Ω] f') :
    HasWeakPartialDeriv i g f' Ω := by
  intro φ hφ hφc hφs
  rw [← h φ hφ hφc hφs]
  refine integral_congr_ae ?_
  filter_upwards [hff] with x hx
  rw [hx]

/-- If `g = ∂ᵢf` weakly on `ℝ²` and `f = f̃ ∈ C¹` a.e. on `{|x| > 1}`, then `g = ∂ᵢf̃` a.e.
there. -/
theorem ae_weak_eq_pd {i : Fin 2} {g f ft : E2 → ℝ} (h : HasWeakPartialDeriv i g f univ)
    (hg : LocallyIntegrable g volume) (hft : ContDiff ℝ 1 ft)
    (heq : ∀ᵐ x : E2, 1 < ‖x‖ → f x = ft x) : ∀ᵐ x : E2, 1 < ‖x‖ → g x = pd i ft x := by
  set Ω : Set E2 := {x | 1 < ‖x‖}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have h1 : HasWeakPartialDeriv i g ft Ω :=
    hasWeakPartialDeriv_congr_ae (h.restrict hΩ (subset_univ _))
      ((ae_restrict_iff' hΩ.measurableSet).2 heq)
  have h2 := HasWeakPartialDeriv.of_contDiff (i := i) hΩ hft
  have := HasWeakPartialDeriv.ae_eq hΩ h1 h2 (hg.mono_measure Measure.restrict_le_self)
    ((continuous_pd_of_C1 hft i).locallyIntegrable.mono_measure Measure.restrict_le_self)
  exact (ae_restrict_iff' hΩ.measurableSet).1 this

/-- `∫ f² = ‖f‖₂²`. -/
theorem lintegral_ofReal_sq_eq {f : E2 → ℝ} {μ : Measure E2} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  have e : ∀ x, ‖f x‖ₑ ^ (ENNReal.toReal 2) = ENNReal.ofReal (f x ^ 2) := fun x => by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    simp [sq_abs]
  simp_rw [e]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- If `‖fₙ‖_{L²(μ)} → 0`, then `∫ fₙ² dμ → 0`. -/
theorem tendsto_lintegral_sq {f : ℕ → E2 → ℝ} {μ : Measure E2}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f n x ^ 2) ∂μ) atTop (𝓝 0) := by
  simp_rw [lintegral_ofReal_sq_eq (hf _)]
  have := (ENNReal.continuous_pow 2).tendsto 0 |>.comp h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  exact this

end ClampedCone.Density
