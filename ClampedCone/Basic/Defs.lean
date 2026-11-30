/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import Mathlib

/-!
# Definitions for the FvK problem ([CC] §3.1)

Definitions for the formalization of [CC] for the FvK problem,
Theorem 3.1: the FvK energy `energy`, the exact FvK cones `FvKCone`, the gradient loop `gradLoop`,
non-neutrality `FvKCone.NonNeutral` ([CC] Lemma 5.2(i)) and the `C²` competitors `Admissible`.

Conventions.
* The plane is `E2 = EuclideanSpace ℝ (Fin 2)`; `pd i g` is the partial derivative `∂ᵢ g`.
* The in-plane displacement is a pair of scalar functions `w : Fin 2 → E2 → ℝ`.
* Competitors are glued to the cone: `f = f_c` and `w = w_c` on `{‖x‖ ≥ 1}`. For maps that are
  `C²` across `∂B₁` this is the clamped boundary condition `f = f_c`, `∇f = ∇f_c`, `w = w_c` on
  `∂B₁`, and it is the form in which the proof uses the data ([CC], Section 6, Step 1); see
  `README.md`. `Admissible` is the class of `C²` competitors (`C¹` for `w`); Sobolev competitors
  are reduced to it by density (`Sobolev/`).
* Energies are lower Lebesgue integrals, so they are meaningful without integrability side
  conditions.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace ClampedCone

/-- The plane `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The partial derivative `∂ᵢ g`. -/
def pd (i : Fin 2) (g : E2 → ℝ) (x : E2) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

/-- The FvK strain `e_ij(w,f) = ½(∂ᵢwⱼ + ∂ⱼwᵢ) + ½ ∂ᵢf ∂ⱼf`. -/
def strain (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ) (i j : Fin 2) (x : E2) : ℝ :=
  (pd i (w j) x + pd j (w i) x) / 2 + pd i f x * pd j f x / 2

/-- `|e(w,f)|²` (Frobenius). -/
def strainSq (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ) (x : E2) : ℝ :=
  ∑ i, ∑ j, strain w f i j x ^ 2

/-- `|D²f|²` (Frobenius). -/
def hessSq (f : E2 → ℝ) (x : E2) : ℝ :=
  ∑ i, ∑ j, pd i (pd j f) x ^ 2

/-- `det D²f`. -/
def hessDet (f : E2 → ℝ) (x : E2) : ℝ :=
  pd 0 (pd 0 f) x * pd 1 (pd 1 f) x - pd 0 (pd 1 f) x * pd 1 (pd 0 f) x

/-- The FvK energy `I_h(w,f) = ∫_{B₁} |e(w,f)|² + h²|D²f|²`. -/
def energy (h : ℝ) (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball (0 : E2) 1, ENNReal.ofReal (strainSq w f x + h ^ 2 * hessSq f x)

/-- An exact FvK cone with apex `0`: `1`-homogeneous, smooth away from `0`, strain free.
Example: `f_c = ρ φ(θ)` with `∫(φ'² - φ²) = 0` and the `w_c` of [CC], Section 3.1. -/
structure FvKCone where
  /-- out-of-plane displacement `f_c` -/
  f : E2 → ℝ
  /-- in-plane displacement `w_c` -/
  w : Fin 2 → E2 → ℝ
  f_smooth : ContDiffOn ℝ 2 f {0}ᶜ
  w_smooth : ∀ j, ContDiffOn ℝ 1 (w j) {0}ᶜ
  f_homog : ∀ t : ℝ, 0 < t → ∀ x : E2, f (t • x) = t * f x
  w_homog : ∀ j, ∀ t : ℝ, 0 < t → ∀ x : E2, w j (t • x) = t * w j x
  strain_free : ∀ x : E2, x ≠ 0 → ∀ i j, strain w f i j x = 0

/-- The unit circle, `θ ↦ (cos θ, sin θ)`. -/
def circ (θ : ℝ) : E2 := !₂[cos θ, sin θ]

/-- The gradient loop `θ ↦ ∇f_c(cos θ, sin θ)` of the cone ([CC], Lemma 5.2(i)). -/
def gradLoop (C : FvKCone) (θ : ℝ) : E2 := gradient C.f (circ θ)

/-- The line integral `∫₀^{2π} b(γ(θ)) · γ'(θ) dθ`. -/
def lineIntegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : E → E)
    (γ : ℝ → E) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), ⟪b (γ θ), deriv γ θ⟫

/-- The cone is flat: `D²f_c = 0` away from the apex. -/
def FvKCone.IsFlat (C : FvKCone) : Prop :=
  ∀ x : E2, x ≠ 0 → hessSq C.f x = 0

/-- The gradient loop of the cone is not a null current: some smooth compactly supported
vector field has a nonzero line integral along it ([CC], Lemma 5.2(i)). -/
def FvKCone.NonNeutral (C : FvKCone) : Prop :=
  ∃ b : E2 → E2, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ lineIntegral b (gradLoop C) ≠ 0

/-- Admissible competitors (`C²` class): glued to the cone outside the open unit disk. -/
structure Admissible (C : FvKCone) (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ) : Prop where
  f_smooth : ContDiff ℝ 2 f
  w_smooth : ∀ j, ContDiff ℝ 1 (w j)
  f_eq : ∀ x : E2, 1 ≤ ‖x‖ → f x = C.f x
  w_eq : ∀ j, ∀ x : E2, 1 ≤ ‖x‖ → w j x = C.w j x

end ClampedCone
