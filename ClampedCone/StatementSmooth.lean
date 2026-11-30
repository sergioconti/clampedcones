/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import Mathlib

/-!
# Clamped conical sheets: the main results for smooth data

This file imports only Mathlib and introduces no notion beyond the energies, the clamped boundary
conditions and the cross product; they are written out with Mathlib's derivative `fderiv` and
integral `∫`. It states the main results of S. Conti, P. Dondl, *A logarithmic lower bound for
clamped conical sheets* (cited as [CC]; the full reference is in `README.md`) for a smooth (`C²`)
cone and smooth (`C²`, resp. `C¹`) competitors, which satisfy the clamped boundary conditions on
the unit circle in the classical sense:

* `PlateScaling`: [CC], Theorem 2.1 and Proposition 2.3 (nonlinear plates);
* `FvKScaling`: [CC], Theorem 3.1 and Remark 3.2 (Föppl–von Kármán);
* `ThreeDScaling`: [CC], Theorem 2.2 and Proposition 2.3 (three-dimensional elasticity);
* `PlateAnnulusScaling`: [CC], Theorem A.1 (nonlinear plates on annular domains).

Each statement gives the lower bound `E_h ≥ c h² log(1/h)` for every competitor and the upper bound
`E_h ≤ κ h² log(1/h) + C h²` for some competitor, with the sharp constant `κ`. The proofs are in
`ClampedCone/MainSmooth.lean`. They derive these statements from the general ones in
`ClampedCone/Statement.lean` (Sobolev competitors, cones described abstractly).

**Notation.**
`ℝ² = EuclideanSpace ℝ (Fin 2)` and `ℝ³ = EuclideanSpace ℝ (Fin 3)`, with coordinates `x 0, x 1`
(resp. `z 0, z 1, z 2`) and the Euclidean norm `‖·‖`. `!₂[a, b]` is the point with coordinates
`a, b`. `e i` is the `i`-th standard basis vector (indices start at `0`).

For `u : ℝ² → ℝ³`, `fderiv ℝ u x` is the derivative `Du(x)`, so `fderiv ℝ u x (e i) α = ∂ᵢu^α(x)`
and `fderiv ℝ (fderiv ℝ u) x (e i) (e j) α = ∂ᵢ∂ⱼu^α(x)`.

The competitors are differentiable on an open set containing the closed disk (resp. cylinder), so
these are the classical derivatives, also on the boundary. `deriv Γ` is the derivative `Γ'` of a
curve. `∫ x in A, g x` is the Lebesgue integral over `A`, `∫ θ in 0..2 * π, g θ` the integral over
`(0, 2π)`.

`sInf` is the infimum of a set of reals, and `log` is the natural logarithm.

The point `!₂[cos θ, sin θ]` runs over the unit circle `∂B₁`, and `!₂[cos θ, sin θ]`,
`!₂[-sin θ, cos θ]` are the radial and the angular unit vectors there.

`ContDiff ℝ k g` says that `g` is `Cᵏ`, `ContDiffOn ℝ k g U` that it is `Cᵏ` on `U`.

**Choices.**
The rims `Γ`, `φ` are only assumed `C²`, and the lower bounds are stated for `C²` (resp. `C¹` for
the in-plane displacement and in three dimensions) competitors, which includes smooth ones.

A curve with `|Γ| = |Γ'| = 1` is a great circle iff it is `a cos θ + b sin θ` (with `a, b`
orthonormal).

`dist(·, O(2,3))` and `dist(·, SO(3))` are written as infima over matrices with the Frobenius norm.
The cone itself does not appear: the clamped boundary conditions `u = u_c`, `Du = Du_c` on `∂B₁` are
written in terms of `Γ`, using `u_c(r cos θ, r sin θ) = r Γ(θ)`, i.e., `u_c = Γ`, `∂_r u_c = Γ` and
`∂_θ u_c = Γ'` on `∂B₁`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Real
open scoped Matrix

noncomputable section

namespace ClampedConeSmooth

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector `eᵢ` of `ℝⁿ`. -/
abbrev e {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

/-- The cross product `a × b` in `ℝ³`. -/
def cross (a b : ℝ³) : ℝ³ :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-! ### Nonlinear plates -/

/-- The plate energy `E_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h² |D²u|²`, where
`dist²(Du, O(2,3)) = inf {|Du − R|² : R ∈ ℝ^{3×2}, RᵀR = Id}` and `|·|` is the Euclidean
(Frobenius) norm. -/
def plateEnergy (h : ℝ) (u : ℝ² → ℝ³) : ℝ :=
  ∫ x in Metric.ball 0 1,                                             -- ∫_{B₁}
    sInf {d | ∃ R : Matrix (Fin 3) (Fin 2) ℝ, Rᵀ * R = 1 ∧            -- inf over R ∈ O(2,3) of
      d = ∑ α, ∑ i, (fderiv ℝ u x (e i) α - R α i) ^ 2} +             -- Σ_{α,i} (∂ᵢu^α − R_{αi})²
    h ^ 2 * ∑ α, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ u) x (e i) (e j) α ^ 2  -- + h² Σ (∂ᵢ∂ⱼu^α)²

/-- `u` is clamped to the cone `u_c(r cos θ, r sin θ) = r Γ(θ)`: it is `C²` on an open set
containing the closed unit disk, and `u = u_c`, `Du = Du_c` on `∂B₁`. On `∂B₁` the cone has
radial derivative `∂_r u_c = Γ(θ)` and angular derivative `∂_θ u_c = Γ'(θ)`. -/
def IsClampedPlate (Γ : ℝ → ℝ³) (u : ℝ² → ℝ³) : Prop :=
  (∃ U : Set ℝ², IsOpen U ∧ Metric.closedBall 0 1 ⊆ U ∧        -- U open, U ⊇ B̄₁,
    ContDiffOn ℝ 2 u U) ∧                                      -- u ∈ C²(U)
  ∀ θ : ℝ, u !₂[cos θ, sin θ] = Γ θ ∧                          -- u = u_c on ∂B₁
    fderiv ℝ u !₂[cos θ, sin θ] !₂[cos θ, sin θ] = Γ θ ∧       -- ∂_r u = ∂_r u_c = Γ
    fderiv ℝ u !₂[cos θ, sin θ] !₂[-sin θ, cos θ] = deriv Γ θ  -- ∂_θ u = ∂_θ u_c = Γ'

/-- **[CC], Theorem 2.1 and Proposition 2.3** (nonlinear plates), for smooth competitors.

Let `Γ : ℝ → ℝ³` be a `C²`, `2π`-periodic curve on the unit sphere with unit speed, which is not a
great circle, i.e., not of the form `a cos θ + b sin θ`. There is `c > 0` such that the energy of
every competitor clamped to the d-cone `u_c(r cos θ, r sin θ) = r Γ(θ)` is at least
`c h² log(1/h)`, and there is `C` such that for every `h` some competitor has energy at most
`κ h² log(1/h) + C h²`, with `κ = ∫₀^{2π} |Γ'' + Γ|² = ∫₀^{2π} κ_g²` (`κ_g` the geodesic
curvature of `Γ`). -/
def PlateScaling : Prop :=
  ∀ Γ : ℝ → ℝ³, ContDiff ℝ 2 Γ → (∀ θ, Γ (θ + 2 * π) = Γ θ) →  -- Γ ∈ C², 2π-periodic
    (∀ θ, ‖Γ θ‖ = 1) → (∀ θ, ‖deriv Γ θ‖ = 1) →                -- |Γ| = 1, |Γ'| = 1
    (¬ ∃ a b : ℝ³, ∀ θ, Γ θ = cos θ • a + sin θ • b) →         -- Γ is not a great circle
    (∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ u : ℝ² → ℝ³, IsClampedPlate Γ u →
      c * h ^ 2 * log (1 / h) ≤ plateEnergy h u) ∧             -- lower bound
    (∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ u : ℝ² → ℝ³, IsClampedPlate Γ u ∧
      plateEnergy h u ≤                                        -- upper bound, κ = ∫ |Γ'' + Γ|²
        (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) * h ^ 2 * log (1 / h) + C * h ^ 2)

/-! ### Annular domains -/

/-- The plate energy on the annulus `B₁ ∖ B̄_R(x₀)`, with the integrand of `plateEnergy`. -/
def plateEnergyAnnulus (h : ℝ) (x₀ : ℝ²) (R : ℝ) (u : ℝ² → ℝ³) : ℝ :=
  ∫ x in Metric.ball 0 1 \ Metric.closedBall x₀ R,                    -- ∫_{B₁ ∖ B̄_R(x₀)}
    sInf {d | ∃ Q : Matrix (Fin 3) (Fin 2) ℝ, Qᵀ * Q = 1 ∧            -- inf over Q ∈ O(2,3) of
      d = ∑ α, ∑ i, (fderiv ℝ u x (e i) α - Q α i) ^ 2} +             -- Σ_{α,i} (∂ᵢu^α − Q_{αi})²
    h ^ 2 * ∑ α, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ u) x (e i) (e j) α ^ 2  -- + h² Σ (∂ᵢ∂ⱼu^α)²

/-- `u` is clamped to the cone `u_c(r cos θ, r sin θ) = r Γ(θ)` on the annulus `B₁ ∖ B̄_R(x₀)`:
it is `C²` on an open set containing the closed annulus `B̄₁ ∖ B_R(x₀)`, and `u = u_c`,
`Du = Du_c` on `∂B₁` (as in `IsClampedPlate`). Nothing is imposed on `∂B_R(x₀)`. -/
def IsClampedPlateAnnulus (Γ : ℝ → ℝ³) (x₀ : ℝ²) (R : ℝ) (u : ℝ² → ℝ³) : Prop :=
  (∃ U : Set ℝ², IsOpen U ∧                                      -- U open,
    Metric.closedBall 0 1 \ Metric.ball x₀ R ⊆ U ∧                -- U ⊇ B̄₁ ∖ B_R(x₀),
    ContDiffOn ℝ 2 u U) ∧                                        -- u ∈ C²(U)
  ∀ θ : ℝ, u !₂[cos θ, sin θ] = Γ θ ∧                            -- u = u_c on ∂B₁
    fderiv ℝ u !₂[cos θ, sin θ] !₂[cos θ, sin θ] = Γ θ ∧         -- ∂_r u = ∂_r u_c = Γ
    fderiv ℝ u !₂[cos θ, sin θ] !₂[-sin θ, cos θ] = deriv Γ θ    -- ∂_θ u = ∂_θ u_c = Γ'

/-- **[CC], Theorem A.1** (annular domains), for smooth competitors.

Let `Γ` be as in `PlateScaling`. There is `c > 0` such that for `h ∈ (0, 1]`, every `x₀` and every
`R ≥ h` with `B_{2R}(x₀) ⊆ B₁`, every competitor clamped to the cone on `B₁ ∖ B̄_R(x₀)` has energy
at least `c h² log(1/R)`; `c` does not depend on `x₀`. Conversely, if `R ≤ 1` and `|x₀| ≤ R/2`,
then the cone is a competitor (`u` below), with energy at most `κ h² log(2/R)`, and at most
`κ h² log(1/R)` if `x₀ = 0`, where `κ = ∫₀^{2π} |Γ'' + Γ|²`. -/
def PlateAnnulusScaling : Prop :=
  ∀ Γ : ℝ → ℝ³, ContDiff ℝ 2 Γ → (∀ θ, Γ (θ + 2 * π) = Γ θ) →  -- Γ ∈ C², 2π-periodic
    (∀ θ, ‖Γ θ‖ = 1) → (∀ θ, ‖deriv Γ θ‖ = 1) →                -- |Γ| = 1, |Γ'| = 1
    (¬ ∃ a b : ℝ³, ∀ θ, Γ θ = cos θ • a + sin θ • b) →         -- Γ is not a great circle
    (∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (x₀ : ℝ²) (R : ℝ), h ≤ R →
      Metric.ball x₀ (2 * R) ⊆ Metric.ball 0 1 →               -- B_{2R}(x₀) ⊆ B₁
      ∀ u : ℝ² → ℝ³, IsClampedPlateAnnulus Γ x₀ R u →
      c * h ^ 2 * log (1 / R) ≤ plateEnergyAnnulus h x₀ R u) ∧  -- lower bound
    (∀ (x₀ : ℝ²) (R : ℝ), 0 < R → R ≤ 1 → ‖x₀‖ ≤ R / 2 →
      ∃ u : ℝ² → ℝ³, IsClampedPlateAnnulus Γ x₀ R u ∧ ∀ h : ℝ,
        plateEnergyAnnulus h x₀ R u ≤                          -- upper bound, κ = ∫ |Γ'' + Γ|²
          (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) * h ^ 2 * log (2 / R) ∧
        (x₀ = 0 → plateEnergyAnnulus h x₀ R u ≤
          (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) * h ^ 2 * log (1 / R)))

/-! ### Föppl–von Kármán -/

/-- The FvK energy `I_h(w, f) = ∫_{B₁} |e(w, f)|² + h² |D²f|²` of an in-plane displacement
`w : ℝ² → ℝ²` and an out-of-plane displacement `f : ℝ² → ℝ`, with the strain
`e(w, f)ᵢⱼ = (∂ᵢwⱼ + ∂ⱼwᵢ)/2 + ∂ᵢf ∂ⱼf/2`. -/
def fvkEnergy (h : ℝ) (w : ℝ² → ℝ²) (f : ℝ² → ℝ) : ℝ :=
  ∫ x in Metric.ball 0 1,                                             -- ∫_{B₁}
    ∑ i, ∑ j, ((fderiv ℝ w x (e i) j + fderiv ℝ w x (e j) i) / 2 +    -- Σ_{ij} ((∂ᵢwⱼ + ∂ⱼwᵢ)/2
      fderiv ℝ f x (e i) * fderiv ℝ f x (e j) / 2) ^ 2 +              --   + ∂ᵢf ∂ⱼf/2)²
    h ^ 2 * ∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) x (e i) (e j) ^ 2         -- + h² Σ (∂ᵢ∂ⱼf)²

/-- `(w, f)` is clamped to the FvK cone `f_c = r φ(θ)`, `w_c = r (-φ(θ)²/2 e_r + β(θ) e_θ)`:
`f` is `C²` and `w` is `C¹` on an open set containing the closed unit disk, and `f = f_c`,
`Df = Df_c`, `w = w_c` on `∂B₁` (`∂_r f_c = φ(θ)`, `∂_θ f_c = φ'(θ)` there). -/
def IsClampedFvK (φ β : ℝ → ℝ) (w : ℝ² → ℝ²) (f : ℝ² → ℝ) : Prop :=
  (∃ U : Set ℝ², IsOpen U ∧ Metric.closedBall 0 1 ⊆ U ∧            -- U open, U ⊇ B̄₁,
    ContDiffOn ℝ 2 f U ∧ ContDiffOn ℝ 1 w U) ∧                     -- f ∈ C²(U), w ∈ C¹(U)
  ∀ θ : ℝ, f !₂[cos θ, sin θ] = φ θ ∧                              -- f = f_c on ∂B₁
    fderiv ℝ f !₂[cos θ, sin θ] !₂[cos θ, sin θ] = φ θ ∧           -- ∂_r f = ∂_r f_c = φ
    fderiv ℝ f !₂[cos θ, sin θ] !₂[-sin θ, cos θ] = deriv φ θ ∧    -- ∂_θ f = ∂_θ f_c = φ'
    w !₂[cos θ, sin θ] =                                           -- w = w_c on ∂B₁
      (-φ θ ^ 2 / 2) • !₂[cos θ, sin θ] + β θ • !₂[-sin θ, cos θ]

/-- **[CC], Theorem 3.1 and Remark 3.2** (Föppl–von Kármán), for smooth competitors.

Let `φ, β : ℝ → ℝ` be `2π`-periodic, `φ` of class `C²`, with `β' = (φ² − φ'²)/2`; this says that
the cone `f_c = r φ(θ)`, `w_c = r (-φ(θ)²/2 e_r + β(θ) e_θ)` has no strain, `e(w_c, f_c) = 0`
(such `β` exists iff `∫₀^{2π} φ'² − φ² = 0`). Let `f_c` be non-flat (not linear), i.e., `φ` is not
of the form `a cos θ + b sin θ`. There is `c > 0` such that the energy of every competitor
clamped to the cone is at least `c h² log(1/h)`, and there is `C` such that for every `h` some
competitor has energy at most `κ h² log(1/h) + C h²`, `κ = ∫₀^{2π} (φ + φ'')²`. -/
def FvKScaling : Prop :=
  ∀ φ β : ℝ → ℝ, ContDiff ℝ 2 φ →                              -- φ ∈ C²
    (∀ θ, φ (θ + 2 * π) = φ θ) → (∀ θ, β (θ + 2 * π) = β θ) →  -- φ, β 2π-periodic
    (∀ θ, HasDerivAt β ((φ θ ^ 2 - deriv φ θ ^ 2) / 2) θ) →    -- β' = (φ² − φ'²)/2
    (¬ ∃ a b : ℝ, ∀ θ, φ θ = a * cos θ + b * sin θ) →          -- f_c is not linear
    (∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (w : ℝ² → ℝ²) (f : ℝ² → ℝ), IsClampedFvK φ β w f →
      c * h ^ 2 * log (1 / h) ≤ fvkEnergy h w f) ∧             -- lower bound
    (∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ (w : ℝ² → ℝ²) (f : ℝ² → ℝ), IsClampedFvK φ β w f ∧
      fvkEnergy h w f ≤                                        -- upper bound, κ = ∫ (φ + φ'')²
        (∫ θ in 0..2 * π, (φ θ + deriv (deriv φ) θ) ^ 2) * h ^ 2 * log (1 / h) + C * h ^ 2)

/-! ### Three-dimensional elasticity -/

/-- The energy per unit thickness `h⁻¹ ∫_{B₁ × (-h/2, h/2)} dist²(Dy, SO(3))` of
`y : ℝ³ → ℝ³`, where `dist²(Dy, SO(3)) = inf {|Dy − R|² : R ∈ ℝ^{3×3}, RᵀR = Id, det R = 1}`. -/
def energy3d (h : ℝ) (y : ℝ³ → ℝ³) : ℝ :=
  h⁻¹ * ∫ z in {z : ℝ³ | z 0 ^ 2 + z 1 ^ 2 < 1 ∧ |z 2| < h / 2},        -- h⁻¹ ∫_{B₁ × (-h/2, h/2)}
    sInf {d | ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧  -- inf over R ∈ SO(3) of
      d = ∑ α, ∑ k, (fderiv ℝ y z (e k) α - R α k) ^ 2}                 -- Σ_{α,k} (∂ₖy^α − R_{αk})²

/-- `y` is clamped on the lateral boundary `∂B₁ × [-h/2, h/2]` to the Kirchhoff–Love extension
`y_c(x, t) = u_c(x) + t ν_c(x)` of the cone `u_c(r cos θ, r sin θ) = r Γ(θ)`, whose unit normal
is `ν_c = Γ × Γ'` on `∂B₁`: `y` is `C¹` on an open set containing the closed cylinder
`B̄₁ × [-h/2, h/2]`, and `y = y_c` on its lateral boundary. -/
def IsClamped3d (Γ : ℝ → ℝ³) (h : ℝ) (y : ℝ³ → ℝ³) : Prop :=
  (∃ U : Set ℝ³, IsOpen U ∧
    {z : ℝ³ | z 0 ^ 2 + z 1 ^ 2 ≤ 1 ∧ |z 2| ≤ h / 2} ⊆ U ∧     -- U open, U ⊇ B̄₁ × [-h/2, h/2],
    ContDiffOn ℝ 1 y U) ∧                                      -- y ∈ C¹(U)
  ∀ θ t : ℝ, |t| ≤ h / 2 →                                     -- on ∂B₁ × [-h/2, h/2]:
    y !₂[cos θ, sin θ, t] = Γ θ + t • cross (Γ θ) (deriv Γ θ)  -- y = u_c + t ν_c

/-- **[CC], Theorem 2.2 and Proposition 2.3** (three-dimensional elasticity), for smooth
competitors.

Let `Γ` be as in `PlateScaling`. There is `c > 0` such that for every `h ∈ (0, 1]` the energy per
unit thickness of every competitor clamped on the lateral boundary of `B₁ × (-h/2, h/2)` is at
least `c h² log(1/h)`, and there is `C` such that for every `h` some competitor has energy per
unit thickness at most `(κ/12) h² log(1/h) + C h²`, `κ = ∫₀^{2π} |Γ'' + Γ|²`. -/
def ThreeDScaling : Prop :=
  ∀ Γ : ℝ → ℝ³, ContDiff ℝ 2 Γ → (∀ θ, Γ (θ + 2 * π) = Γ θ) →  -- Γ ∈ C², 2π-periodic
    (∀ θ, ‖Γ θ‖ = 1) → (∀ θ, ‖deriv Γ θ‖ = 1) →                -- |Γ| = 1, |Γ'| = 1
    (¬ ∃ a b : ℝ³, ∀ θ, Γ θ = cos θ • a + sin θ • b) →         -- Γ is not a great circle
    (∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ y : ℝ³ → ℝ³, IsClamped3d Γ h y →
      c * h ^ 2 * log (1 / h) ≤ energy3d h y) ∧                -- lower bound
    (∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ y : ℝ³ → ℝ³, IsClamped3d Γ h y ∧
      energy3d h y ≤                                           -- upper bound, κ = ∫ |Γ'' + Γ|²
        (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) / 12 * h ^ 2 * log (1 / h) + C * h ^ 2)

end ClampedConeSmooth
