/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Sobolev.GlueRescale
import ClampedCone.LowerBounds
import Sobolev.ThicknessAverage
import Rigidity.FJM
import Rigidity.LipschitzCube
import ClampedCone.ThreeD.Part6
/-!
# Three-dimensional elasticity ([CC] Theorem 2.2, §8)

Points of the slab `ℝ² × I_h` are
`z ∈ ℝ^{2+1}` with `z' = projInit z` and `z₃ = z (Fin.last 2)` (`Sobolev.cylinder` of `rigidity`).
The cone is extended by the Kirchhoff–Love ansatz `y_c(z) = u_c(z') + z₃ ν_c(z')`, with
`ν_c = ∂₁u_c × ∂₂u_c` (`cone3`). Competitors are in `W^{1,2}` of the slab (weak derivatives of
`rigidity`) and equal `y_c` a.e. on `{|z'| ≥ 1}` (glued form of the lateral Dirichlet condition).
The energy per unit thickness is `h⁻¹ ∫_{B₁ × I_h} dist²(∇y, SO(3))`.

Proof ([CC] §8, `ThreeD/Part1`–`Part6`): rigidity on the cube of side `h` centred at every point
(`fjm_on_Qc`), the plate map `u = y_R + kh * (ȳ - y_R)` built from the thickness average, the
pointwise estimate (`pointwise_bound`), Tonelli and rescaling by `λ = 1 + h/4`
(`threeD_reduction`), then the `C²` plate theorem (`nl_lower_bound_of_not_isFlat`, [CC]
Theorem 2.1) at thickness `h/λ`. The bound is proved for `h < h₀`; `AllH` extends it to
`h ∈ (0, 1]`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

/-- The slab `ℝ² × (-h/2, h/2)`. -/
def slab (h : ℝ) : Set E3s := Sobolev.cylinder (univ : Set E2) (-(h / 2)) (h / 2)

/-- The cylinder `B_R × (-h/2, h/2)`. -/
def cylB (R h : ℝ) : Set E3s := Sobolev.cylinder (ball (0 : E2) R) (-(h / 2)) (h / 2)

/-- `dist(F, SO(3))` (Frobenius). -/
def dSO (P : EuclideanSpace ℝ (Fin 3 × Fin 3)) : ℝ := infDist P SO3

/-- 3D competitors: `y ∈ W^{1,2}(B₂ × I_h)` with weak derivatives `Dy α i = ∂ᵢ y_α` on the slab,
equal to `y_c` a.e. on `{|z'| ≥ 1}`. -/
structure Admissible3 (C : NLCone) (h : ℝ) (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ) :
    Prop where
  grad : ∀ α i, DeGiorgi.HasWeakPartialDeriv i (Dy α i) (y α) (slab h)
  memLp : ∀ α, MemLp (y α) 2 (volume.restrict (cylB 2 h)) ∧
    ∀ i, MemLp (Dy α i) 2 (volume.restrict (cylB 2 h))
  eq_cone : ∀ α, ∀ᵐ z : E3s, z ∈ slab h → 1 ≤ ‖Sobolev.projInit z‖ → y α z = cone3 C α z

/-- The energy per unit thickness, `h⁻¹ ∫_{B₁ × I_h} dist²(∇y, SO(3))`. -/
def energy3 (h : ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal h⁻¹ * ∫⁻ z in cylB 1 h,
    ENNReal.ofReal (dSO (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => Dy ι.1 ι.2 z) ^ 2)

/-- **[CC], Theorem 2.2** (three-dimensional elasticity). -/
theorem threeD_lower_bound_of_not_isFlat (C : NLCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ y Dy, Admissible3 C h y Dy →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy3 h Dy := by
  obtain ⟨c, hc, h₀, hh₀, hpl⟩ := nl_lower_bound_of_not_isFlat C hC
  obtain ⟨A, C₂, hA, hC₂, hred⟩ := ThreeD.threeD_reduction stdKernel C
  refine ⟨c / (8 * (A + 1)), by positivity, min (min h₀ (1 / 8)) (exp (-(8 * C₂ / c))),
    by positivity, fun h hh hh1 y Dy hy => ?_⟩
  have hh0 : h < h₀ := hh1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh8 : h < 1 / 8 := hh1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hhe : h < exp (-(8 * C₂ / c)) := hh1.trans_le (min_le_right _ _)
  have H : ThreeD.Hyp h y Dy := ⟨hy.grad, fun α => (hy.memLp α).1, fun α k => (hy.memLp α).2 k⟩
  obtain ⟨w, hw, hE⟩ := hred h hh hh8.le y Dy H hy.eq_cone
  have hE' : energyN (h / (1 + h / 4)) w ≤ ENNReal.ofReal A * energy3 h Dy +
      ENNReal.ofReal (C₂ * h ^ 2) := hE
  set t := h / (1 + h / 4) with ht_def
  have hl0 : 0 < 1 + h / 4 := by linarith
  have ht0 : 0 < t := div_pos hh hl0
  have htle : t ≤ h := div_le_self hh.le (by linarith)
  have htge : h / 2 ≤ t := by
    rw [ht_def, le_div_iff₀ hl0]; nlinarith
  have hl := (hpl t ht0 (htle.trans_lt hh0) w hw).trans hE'
  by_cases hinf : energy3 h Dy = ⊤
  · rw [hinf]; exact le_top
  set e := (energy3 h Dy).toReal with he_def
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have hEe : energy3 h Dy = ENNReal.ofReal e := (ENNReal.ofReal_toReal hinf).symm
  rw [hEe, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hl
  have hl' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hl
  -- logarithms
  have hlogh : 8 * C₂ / c ≤ log (1 / h) := by
    rw [one_div, Real.log_inv]
    have := Real.log_lt_log hh hhe
    rw [Real.log_exp] at this
    linarith
  have hL0 : 0 ≤ log (1 / h) := (div_nonneg (by positivity) hc.le).trans hlogh
  have hlogt : log (1 / h) ≤ log (1 / t) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le ht0 htle)
  have ht2 : h ^ 2 / 4 ≤ t ^ 2 := by nlinarith
  have h1 : c * (h ^ 2 / 4) * log (1 / h) ≤ c * t ^ 2 * log (1 / t) := by
    have := mul_le_mul ht2 hlogt hL0 (sq_nonneg t)
    nlinarith
  have h2 : C₂ * h ^ 2 ≤ c / 8 * h ^ 2 * log (1 / h) := by
    have := mul_le_mul_of_nonneg_left hlogh (by positivity : (0 : ℝ) ≤ c / 8 * h ^ 2)
    have e8 : c / 8 * h ^ 2 * (8 * C₂ / c) = C₂ * h ^ 2 := by field_simp
    linarith
  have h3 : c / 8 * h ^ 2 * log (1 / h) ≤ (A + 1) * e := by nlinarith
  rw [hEe, ENNReal.ofReal_le_ofReal_iff he0]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end ClampedCone
