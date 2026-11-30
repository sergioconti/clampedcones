/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Smooth.Plate
import ClampedCone.Annulus.Classical
import ClampedCone.Annulus.Upper

/-!
# `PlateAnnulusScaling` ([CC] Theorem A.1)

* Lower bound: a competitor clamped on `∂B₁` is `C²` on a neighbourhood of the closed annulus,
  with `u = u_c`, `Du = Du_c` on `∂B₁`; this is `ClampedCone.nl_annulus_lower_classical` for the
  plate cone of `Γ` (`ucC`), and the integrand of `plateEnergyAnnulus` is the one of the library
  on the annulus (`plateEnergyAnnulus_eq`).
* Upper bound: if `|x₀| ≤ R/2` the apex lies in the hole, the cone is a competitor, and its
  energy is at most `κ h² log(1/(R - |x₀|))` (`ClampedCone.cone_annulus_upper`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Real MeasureTheory Metric Set Filter Topology
open scoped Matrix ENNReal

noncomputable section

namespace ClampedConeSmooth

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- On the annulus the integrand is the one of the library. -/
theorem plateEnergyAnnulus_eq {u : ℝ² → ℝ³} {U : Set ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) {x₀ : ℝ²} {R : ℝ} (hAU : closedBall 0 1 \ ball x₀ R ⊆ U)
    (h : ℝ) :
    plateEnergyAnnulus h x₀ R u = ∫ x in ball 0 1 \ closedBall x₀ R,
      (ClampedCone.dO (ClampedCone.gradU (fun α y => u y α) x) ^ 2 +
        h ^ 2 * ClampedCone.hessSqU (fun α y => u y α) x) := by
  unfold plateEnergyAnnulus
  refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) fun x hx => ?_
  have hxU : x ∈ U := hAU ⟨ball_subset_closedBall hx.1, fun h' => hx.2 (ball_subset_closedBall h')⟩
  exact plateDens_eq hU hu hxU h

section Bounds

variable {Γ : ℝ → ℝ³} (hΓ : ContDiff ℝ 2 Γ) (hper : ∀ θ, Γ (θ + 2 * π) = Γ θ)
include hΓ hper

/-- **Lower bound** for clamped `C²` competitors on annuli. -/
theorem plate_annulus_lower (hS : ∀ θ, ‖Γ θ‖ = 1) (hsp : ∀ θ, ‖deriv Γ θ‖ = 1)
    (hgc : ¬ ∃ a b : ℝ³, ∀ θ, Γ θ = cos θ • a + sin θ • b) :
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (x₀ : ℝ²) (R : ℝ), h ≤ R →
      ball x₀ (2 * R) ⊆ ball 0 1 → ∀ u : ℝ² → ℝ³, IsClampedPlateAnnulus Γ x₀ R u →
      c * h ^ 2 * log (1 / R) ≤ plateEnergyAnnulus h x₀ R u := by
  set C := ClampedConeStatement.toNLCone (ucC Γ) (ucC_smooth hΓ hper) ucC_homog
    (ucC_isom hΓ hper hS hsp)
  have hC : ¬ C.IsFlat := ClampedConeStatement.not_isFlat_nl C (ucC_nonflat hΓ hper hgc)
  obtain ⟨c, hc, H⟩ := ClampedCone.nl_annulus_lower_classical C hC
  refine ⟨c, hc, fun h hh h1 x₀ R hhR hball u ⟨⟨U, hUo, hAU, hu⟩, hbc⟩ => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le hh hhR
  have hcirc : ∀ x : ℝ², ‖x‖ = 1 → x = er (Complex.arg (toC x)) := fun x hx =>
    eq_er_of_norm_eq_one hx
  have hxU : ∀ x : ℝ², ‖x‖ = 1 → x ∈ U := fun x hx => hAU ⟨by
      rw [mem_closedBall_zero_iff]; exact hx.le, fun hxb => by
      have := mem_ball_zero_iff.1 (hball ((ball_subset_ball (by linarith)) hxb))
      linarith⟩
  have hdc : ∀ x : ℝ², x ≠ 0 → DifferentiableAt ℝ (cone Γ) x := fun x hx =>
    differentiableAt_cone (contDiff_one_of_two hΓ) hper hx
  have hbc' : ∀ α, ∀ x : ℝ², ‖x‖ = 1 → (fun y => u y α) x = C.y α x ∧
      ∀ i, ClampedCone.pd i (fun y => u y α) x = ClampedCone.pd i (C.y α) x := by
    intro α x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    refine ⟨?_, fun i => ?_⟩
    · change u x α = ucC Γ α x
      rw [hcirc x hx, ucC_eq]
      set θ := Complex.arg (toC x)
      change u (er θ) α = cone Γ (er θ) α
      rw [cone_er hper, ← (hbc θ).1, er_eq]
    · have hdu := differentiableAt_of_contDiffOn hUo hu two_ne_zero (hxU x hx)
      have hDu : fderiv ℝ u x = fderiv ℝ (cone Γ) x := by
        rw [hcirc x hx]; exact fderiv_eq_of_clamped hΓ hper hbc _
      change ClampedConeStatement.pd i (fun y => u y α) x =
        ClampedConeStatement.pd i (ucC Γ α) x
      rw [pd_component hdu, ucC_eq, pd_component (hdc x hx0), hDu]
  have key := H h hh h1 x₀ R hhR hball (fun α y => u y α) U hUo hAU
    (fun α => contDiffOn_component hu α) hbc'
  rw [plateEnergyAnnulus_eq hUo hu hAU h]
  exact key

/-- **Upper bound**: for `|x₀| ≤ R/2` the cone is a competitor on the annulus. -/
theorem plate_annulus_upper (hS : ∀ θ, ‖Γ θ‖ = 1) (hsp : ∀ θ, ‖deriv Γ θ‖ = 1) :
    ∀ (x₀ : ℝ²) (R : ℝ), 0 < R → R ≤ 1 → ‖x₀‖ ≤ R / 2 →
      ∃ u : ℝ² → ℝ³, IsClampedPlateAnnulus Γ x₀ R u ∧ ∀ h : ℝ,
        plateEnergyAnnulus h x₀ R u ≤
          (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) * h ^ 2 * log (2 / R) ∧
        (x₀ = 0 → plateEnergyAnnulus h x₀ R u ≤
          (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) * h ^ 2 * log (1 / R)) := by
  intro x₀ R hR hR1 hx₀
  set C := ClampedConeStatement.toNLCone (ucC Γ) (ucC_smooth hΓ hper) ucC_homog
    (ucC_isom hΓ hper hS hsp)
  have hxR : ‖x₀‖ < R := by linarith
  have hAU : closedBall (0 : ℝ²) 1 \ ball x₀ R ⊆ ({0}ᶜ : Set ℝ²) := fun x hx (h0 : x = 0) => by
    apply hx.2; rw [h0, mem_ball, dist_eq_norm, zero_sub, norm_neg]; exact hxR
  have hcone := contDiffOn_cone hΓ hper (n := 2)
  refine ⟨cone Γ, ⟨⟨{0}ᶜ, isOpen_compl_singleton, hAU, hcone⟩, fun θ => ?_⟩, fun h => ?_⟩
  · rw [← er_eq, ← eθ_eq, fderiv_ucone_er hΓ hper, fderiv_ucone_eθ hΓ hper, cone_er hper]
    exact ⟨rfl, rfl, rfl⟩
  · have hE := ClampedCone.cone_annulus_upper C hxR (by linarith [norm_nonneg x₀]) h
    have hκ : C.kappa = ∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2 :=
      kappaPlate_ucC hΓ hper
    rw [hκ] at hE
    have hE' : plateEnergyAnnulus h x₀ R (cone Γ) ≤
        (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) * h ^ 2 * log (1 / (R - ‖x₀‖)) := by
      rw [plateEnergyAnnulus_eq isOpen_compl_singleton hcone hAU h]
      exact hE
    have hκ0 : 0 ≤ (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) * h ^ 2 :=
      mul_nonneg (intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _)
        (sq_nonneg h)
    have hr : 0 < R - ‖x₀‖ := by linarith
    refine ⟨hE'.trans (mul_le_mul_of_nonneg_left ?_ hκ0), fun h0 => ?_⟩
    · apply log_le_log (by positivity)
      rw [div_le_div_iff₀ hr hR]; linarith
    · subst h0
      rw [norm_zero, sub_zero] at hE'
      exact hE'

end Bounds

/-- [CC], Theorem A.1 (annular domains), smooth data. -/
theorem plateAnnulusScaling_proof : PlateAnnulusScaling := fun _ hΓ hper hS hsp hgc =>
  ⟨plate_annulus_lower hΓ hper hS hsp hgc, plate_annulus_upper hΓ hper hS hsp⟩

end ClampedConeSmooth
