/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Annulus.Setup
import ClampedCone.Sobolev.Density1
/-!
# Centring the annuli at the hole ([CC] Appendix A)

In [CC] Appendix A the annuli of the chain are centred at the centre `x₀` of the hole. Here the
map is moved instead: `chainMap U x₀ s x = s⁻¹ U(x₀ + s x)`, so that the annuli of [CC] §7.2,
centred at `0`, become annuli centred at `x₀` with radii multiplied by `s`. First derivatives are
unchanged, second derivatives are multiplied by `s`, and `∫ |D²U|²` is invariant.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Annulus

/-- `x ↦ s⁻¹ U(x₀ + s x)`. -/
def chainMap (U : Fin 3 → E2 → ℝ) (x₀ : E2) (s : ℝ) : Fin 3 → E2 → ℝ :=
  fun α x => s⁻¹ * U α (x₀ + s • x)

theorem chainMap_eq (U : Fin 3 → E2 → ℝ) (x₀ : E2) (s : ℝ) (α : Fin 3) :
    chainMap U x₀ s α = fun x => s⁻¹ * (fun y => U α (x₀ + y)) (s • x) := rfl

theorem pd_shift_left {g : E2 → ℝ} (x₀ : E2) (i : Fin 2) :
    pd i (fun y => g (x₀ + y)) = fun y => pd i g (x₀ + y) := by
  funext y; unfold pd; rw [fderiv_comp_add_left]

theorem contDiff_chainMap {U : Fin 3 → E2 → ℝ} {n : WithTop ℕ∞} (hU : ∀ α, ContDiff ℝ n (U α))
    (x₀ : E2) (s : ℝ) (α : Fin 3) : ContDiff ℝ n (chainMap U x₀ s α) := by
  rw [chainMap_eq]
  exact Density.contDiff_rescale ((hU α).comp (contDiff_const.add contDiff_id)) s

theorem pd_chainMap {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) (x₀ : E2) {s : ℝ}
    (hs : s ≠ 0) (α : Fin 3) (i : Fin 2) (x : E2) :
    pd i (chainMap U x₀ s α) x = pd i (U α) (x₀ + s • x) := by
  have hd : Differentiable ℝ (fun y => U α (x₀ + y)) :=
    ((hU α).differentiable (by norm_num)).comp ((differentiable_const x₀).add differentiable_id)
  rw [chainMap_eq, Density.pd_rescale hd hs, pd_shift_left]

theorem pd_pd_chainMap {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) (x₀ : E2) {s : ℝ}
    (hs : s ≠ 0) (α : Fin 3) (i j : Fin 2) (x : E2) :
    pd i (pd j (chainMap U x₀ s α)) x = s * pd i (pd j (U α)) (x₀ + s • x) := by
  have h2 : ContDiff ℝ 2 (fun y => U α (x₀ + y)) := (hU α).comp (contDiff_const.add contDiff_id)
  rw [chainMap_eq, Density.pd_pd_rescale h2 hs, pd_shift_left, pd_shift_left]

theorem gradU_chainMap {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) (x₀ : E2) {s : ℝ}
    (hs : s ≠ 0) (x : E2) : gradU (chainMap U x₀ s) x = gradU U (x₀ + s • x) := by
  ext ι; simp only [gradU_apply, pd_chainMap hU x₀ hs]

theorem hessSqU_chainMap {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) (x₀ : E2) {s : ℝ}
    (hs : s ≠ 0) (x : E2) :
    hessSqU (chainMap U x₀ s) x = s ^ 2 * hessSqU U (x₀ + s • x) := by
  simp only [hessSqU, hessSq, pd_pd_chainMap hU x₀ hs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

/-- `∫ f(x₀ + s x) dx = s⁻² ∫ f`. -/
theorem integral_comp_affine (f : E2 → ℝ) (x₀ : E2) {s : ℝ} (hs : 0 < s) :
    ∫ x, f (x₀ + s • x) = (s ^ 2)⁻¹ * ∫ y, f y := by
  have h1 := Measure.integral_comp_smul (μ := (volume : Measure E2)) (fun y => f (x₀ + y)) s
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul] at h1
  rw [h1, integral_add_left_eq_self (fun y => f y) x₀]

theorem integral_hessSqU_chainMap {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α))
    (x₀ : E2) {s : ℝ} (hs : 0 < s) :
    ∫ x, hessSqU (chainMap U x₀ s) x = ∫ y, hessSqU U y := by
  simp_rw [hessSqU_chainMap hU x₀ hs.ne']
  rw [integral_const_mul, integral_comp_affine (hessSqU U) x₀ hs]
  field_simp

theorem hasCompactSupport_chainMap {U : Fin 3 → E2 → ℝ} (hUc : ∀ α, HasCompactSupport (U α))
    (x₀ : E2) {s : ℝ} (hs : s ≠ 0) (α : Fin 3) : HasCompactSupport (chainMap U x₀ s α) := by
  rw [chainMap_eq]
  have h1 : HasCompactSupport (fun y => U α (x₀ + y)) :=
    (hUc α).comp_homeomorph (Homeomorph.addLeft x₀)
  have h2 : HasCompactSupport (fun x => (fun y => U α (x₀ + y)) (s • x)) :=
    h1.comp_homeomorph (Homeomorph.smulOfNeZero s hs)
  exact h2.mul_left

/-- A continuous cutoff, `= 0` on `‖x‖ ≤ a`, `= 1` on `‖x‖ ≥ b`. -/
def rampUp (a b : ℝ) (x : E2) : ℝ := min 1 (max 0 ((‖x‖ - a) / (b - a)))

/-- A continuous cutoff, `= 1` on `‖x‖ ≤ 4`, `= 0` on `‖x‖ ≥ 5`. -/
def rampDown (x : E2) : ℝ := min 1 (max 0 (5 - ‖x‖))

theorem continuous_rampUp (a b : ℝ) : Continuous (rampUp a b) :=
  continuous_const.min (continuous_const.max ((continuous_norm.sub continuous_const).div_const _))

theorem continuous_rampDown : Continuous rampDown :=
  continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm))

theorem rampUp_mem (a b : ℝ) (x : E2) : 0 ≤ rampUp a b x ∧ rampUp a b x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem rampDown_mem (x : E2) : 0 ≤ rampDown x ∧ rampDown x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem rampUp_eq_one {a b : ℝ} (hab : a < b) {x : E2} (hx : b ≤ ‖x‖) : rampUp a b x = 1 := by
  unfold rampUp
  have : 1 ≤ (‖x‖ - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [max_eq_right (by linarith), min_eq_left this]

theorem rampUp_eq_zero {a b : ℝ} (hab : a < b) {x : E2} (hx : ‖x‖ ≤ a) : rampUp a b x = 0 := by
  unfold rampUp
  have : (‖x‖ - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_left this, min_eq_right zero_le_one]

theorem rampDown_eq_one {x : E2} (hx : ‖x‖ ≤ 4) : rampDown x = 1 := by
  unfold rampDown; rw [max_eq_right (by linarith), min_eq_left (by linarith)]

theorem rampDown_eq_zero {x : E2} (hx : 5 ≤ ‖x‖) : rampDown x = 0 := by
  unfold rampDown; rw [max_eq_left (by linarith), min_eq_right zero_le_one]

end ClampedCone.Annulus
