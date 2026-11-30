/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import Mathlib

/-!
# Clamped conical sheets: the main results, stated in plain Mathlib

This file imports **only Mathlib**. It contains short, self-contained definitions and the
statements of the main results of S. Conti, P. Dondl, *A logarithmic lower bound for clamped
conical sheets* (cited as [CC]; the full reference is in `README.md`), as
propositions `def … : Prop`. The proofs are in `ClampedCone/Main.lean`
(`ClampedConeStatement.fvkLowerBound_proof`, …), which derives these statements from the
theorems of the library and prints the axioms used. A reader who wants to check *what* has been
proved only needs to read this file.

* `FvKLowerBound`: [CC], Theorem 3.1 (Föppl–von Kármán), `C²` competitors;
* `FvKLowerBoundSobolev`: the same for Sobolev competitors `w ∈ W^{1,2}`, `f ∈ W^{2,2}`;
* `PlateLowerBound`: [CC], Theorem 2.1 (nonlinear plates), `C²` competitors;
* `PlateLowerBoundSobolev`: the same for `W^{2,2}` competitors;
* `ThreeDLowerBound`: [CC], Theorem 2.2 (three-dimensional elasticity), `W^{1,2}` competitors;
* `PlateUpperBound`, `FvKUpperBound`: [CC], Proposition 2.3 (plates) and Remark 3.2 (FvK),
  the upper bounds `κ h² log(1/h) + K h²` with the sharp constant `κ`;
* `ThreeDUpperBound`: [CC], Proposition 2.3 (three dimensions), the upper bound
  `(κ/12) h² log(1/h) + K h²` for the energy per unit thickness;
* `FvKNonNeutral`, `PlateNonNeutral`: [CC], Lemma 5.2(i),(ii), non-neutrality of the gradient
  loop, resp. of the loop of normals, of a non-flat cone.

## Conventions and formalization choices

* **Spaces.** `E2 = ℝ²`, `E3 = ℝ³` (`EuclideanSpace`, with Lebesgue measure `volume`);
  `B₁ = Metric.ball 0 1`. A map into `ℝ^k` is given by its components, e.g.
  `u : Fin 3 → E2 → ℝ`, `u α` the `α`-th component. Matrices are elements of
  `EuclideanSpace ℝ (I × J)`, whose norm is the Frobenius norm; `dist(P, S)` is
  `Metric.infDist P S`. `log` is the natural logarithm.
* **Derivatives.** `pd i g x = ∂ᵢg(x)` is the classical partial derivative
  (`fderiv ℝ g x eᵢ`; it is `0` where `g` is not differentiable, but it is only evaluated
  where it is). `gradient f x` is Mathlib's gradient. Weak derivatives
  (`HasWeakPartialDeriv`) are defined as usual, by integration against smooth compactly
  supported test functions; the definition is a verbatim copy of the one of the DeGiorgi
  library used in the proofs.
* **Energies** are lower Lebesgue integrals `∫⁻` of nonnegative functions with values in
  `[0, ∞]` (`ENNReal.ofReal t = max t 0`). No integrability side condition is needed: if the
  energy is infinite, a lower bound holds trivially, and an upper bound `≤ ENNReal.ofReal (…)`
  says in particular that the energy is finite.
* **The cone** is described abstractly, not through the profile `φ` (FvK) or the curve `Γ`
  (plates) of [CC]: an FvK cone is a pair `(f_c, w_c)` of `1`-homogeneous maps, `f_c ∈ C²` and
  `w_c ∈ C¹` away from the apex `0`, with vanishing strain `e(w_c, f_c) = 0` away from `0`;
  a plate cone is a `1`-homogeneous map `u_c : ℝ² → ℝ³`, `C²` away from `0`, with
  `Du_cᵀ Du_c = Id` away from `0` (an exact isometry). The cones `f_c = ρ φ(θ)`,
  `w_c = ρ (α(θ) e_ρ + β(θ) e_θ)` resp. `u_c = ρ Γ(θ)` of [CC] are of this form, and only `C²`
  (instead of `C^∞`) regularity is assumed. *Non-flat* (`κ ≢ 0` resp. `κ_g ≢ 0` in [CC]) means
  that some second partial derivative of `f_c` (resp. of a component of `u_c`) is nonzero at
  some `x ≠ 0`.
* **Clamped boundary conditions without traces.** Competitors are defined on all of `ℝ²`
  (resp. on the slab `ℝ² × I_h`) and are glued to the cone: they equal the cone on
  `{|x| ≥ 1}` (everywhere for `C²` maps, almost everywhere for Sobolev maps). For `C²` maps this
  says `u = u_c`, `Du = Du_c` on `∂B₁` (and similarly for `(w, f)`); for Sobolev maps it is the
  clamped condition of [CC] in the sense of traces (a map in `W^{2,2}(B₁)` with the traces of
  `u_c`, `Du_c` on `∂B₁` extends by `u_c` to a `W^{2,2}_loc(ℝ²)` map, and conversely). The
  energies only see `B₁` (resp. `B₁ × I_h`). Sobolev competitors are given together with their
  weak derivatives, which are square integrable on compact sets (resp. on `B₂ × I_h`), and the
  energies are computed from the weak derivatives.
* **Constants.** `c` (and `P`, `K` in the upper bounds) depend only on the cone, not on `h` or
  on the competitor. All bounds are stated for `h ∈ (0, 1]`. In the FvK upper bound, `P` is a
  bound on the slope of the competitor.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Metric Set
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace ClampedConeStatement

/-! ### Basic notation -/

/-- The plane `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The (classical) partial derivative `∂ᵢg(x) = Dg(x) eᵢ`. -/
def pd (i : Fin 2) (g : E2 → ℝ) (x : E2) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

/-- `g` is positively `1`-homogeneous: `g(t x) = t g(x)` for `t > 0`. -/
def IsOneHomogeneous (g : E2 → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x : E2, g (t • x) = t * g x

/-- `|D²g(x)|² = ∑ᵢⱼ (∂ᵢ∂ⱼg(x))²`, the squared Frobenius norm of the Hessian. -/
def hessSq (g : E2 → ℝ) (x : E2) : ℝ :=
  ∑ i, ∑ j, pd i (pd j g) x ^ 2

/-- The point `e^{iθ} = (cos θ, sin θ)` of the unit circle. -/
def circ (θ : ℝ) : E2 := !₂[cos θ, sin θ]

/-- The line integral `∫₀^{2π} b(γ(θ)) · γ'(θ) dθ` of a vector field `b` along a loop `γ`. -/
def lineIntegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : E → E)
    (γ : ℝ → E) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), ⟪b (γ θ), deriv γ θ⟫

/-- `g` is square integrable on every compact subset of `ℝ²` (`g ∈ L²_loc(ℝ²)`). -/
def IsL2Loc (g : E2 → ℝ) : Prop :=
  ∀ K : Set E2, IsCompact K → MemLp g 2 (volume.restrict K)

/-- **Weak partial derivatives.** `HasWeakPartialDeriv i g f Ω`: `g` is the weak partial
derivative `∂ᵢf` of `f` on `Ω ⊆ ℝ^d`, i.e. `∫_Ω f ∂ᵢφ = -∫_Ω g φ` for every smooth compactly
supported `φ` with support in `Ω`. (A verbatim copy of `DeGiorgi.HasWeakPartialDeriv`.) -/
def HasWeakPartialDeriv {d : ℕ} (i : Fin d) (g f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ →
    HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x in Ω, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
      -∫ x in Ω, g x * φ x

/-! ### Föppl–von Kármán -/

/-- The FvK strain `e(w,f)ᵢⱼ = ½(∂ᵢwⱼ + ∂ⱼwᵢ) + ½ ∂ᵢf ∂ⱼf`, for an in-plane displacement
`w : ℝ² → ℝ²` (components `w 0`, `w 1`) and an out-of-plane displacement `f : ℝ² → ℝ`
(`u` in [CC], Section 3). -/
def strain (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ) (i j : Fin 2) (x : E2) : ℝ :=
  (pd i (w j) x + pd j (w i) x) / 2 + pd i f x * pd j f x / 2

/-- The FvK energy `I_h(w,f) = ∫_{B₁} |e(w,f)|² + h²|D²f|²` ([CC], Section 3). -/
def fvkEnergy (h : ℝ) (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal (∑ i, ∑ j, strain w f i j x ^ 2 + h ^ 2 * hessSq f x)

/-- The FvK energy computed from weak derivatives: `Gw i j = ∂ⱼwᵢ`, `Gf i = ∂ᵢf`,
`Hf i j = ∂ⱼ∂ᵢf`. -/
def fvkEnergyW (h : ℝ) (Gw : Fin 2 → Fin 2 → E2 → ℝ) (Gf : Fin 2 → E2 → ℝ)
    (Hf : Fin 2 → Fin 2 → E2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal
    (∑ i, ∑ j, ((Gw i j x + Gw j i x) / 2 + Gf i x * Gf j x / 2) ^ 2 +
      h ^ 2 * ∑ i, ∑ j, Hf i j x ^ 2)

/-- The sharp constant `κ = ∫_{-π}^{π} |D²f_c(e^{iθ})|² dθ` of the FvK cone; this is
`‖κ‖²_{L²(0,2π)}` in [CC] (`|D²f_c(e^{iθ})| = |φ + φ''|(θ)`). -/
def kappaFvK (f_c : E2 → ℝ) : ℝ :=
  ∫ θ in (-π)..π, hessSq f_c (circ θ)

/-- **[CC], Theorem 3.1** (Föppl–von Kármán), for `C²` competitors.

Let `(w_c, f_c)` be a non-flat FvK cone: `1`-homogeneous, `f_c` of class `C²` and `w_c` of
class `C¹` on `ℝ² ∖ {0}`, strain free (`e(w_c, f_c) = 0` on `ℝ² ∖ {0}`), and with
`∂ᵢ∂ⱼf_c(x) ≠ 0` for some `x ≠ 0` and some `i, j`. There is `c > 0` such that for every
`h ∈ (0, 1]` and every competitor `(w, f)` with `f ∈ C²(ℝ²)`, `w ∈ C¹(ℝ²; ℝ²)` and
`(w, f) = (w_c, f_c)` on `{|x| ≥ 1}`, `I_h(w, f) ≥ c h² log(1/h)`. No bound on `∇f` is assumed. -/
def FvKLowerBound : Prop :=
  ∀ (f_c : E2 → ℝ) (w_c : Fin 2 → E2 → ℝ),
    ContDiffOn ℝ 2 f_c {0}ᶜ → (∀ j, ContDiffOn ℝ 1 (w_c j) {0}ᶜ) →
    IsOneHomogeneous f_c → (∀ j, IsOneHomogeneous (w_c j)) →
    (∀ x : E2, x ≠ 0 → ∀ i j, strain w_c f_c i j x = 0) →
    (∃ x : E2, x ≠ 0 ∧ ∃ i j, pd i (pd j f_c) x ≠ 0) →
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ),
        ContDiff ℝ 2 f → (∀ j, ContDiff ℝ 1 (w j)) →
        (∀ x : E2, 1 ≤ ‖x‖ → f x = f_c x) → (∀ j, ∀ x : E2, 1 ≤ ‖x‖ → w j x = w_c j x) →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ fvkEnergy h w f

/-- **[CC], Theorem 3.1** (Föppl–von Kármán), for Sobolev competitors.

Same cones as in `FvKLowerBound`. The competitors are `w ∈ W^{1,2}_loc(ℝ²; ℝ²)` and
`f ∈ W^{2,2}_loc(ℝ²)`, given with their weak derivatives `Gw i j = ∂ⱼwᵢ`, `Gf i = ∂ᵢf`,
`Hf i j = ∂ⱼ(Gf i)` (all in `L²_loc`), and equal to `(w_c, f_c)` a.e. on `{|x| ≥ 1}`. No bound
on `Gf` is assumed. -/
def FvKLowerBoundSobolev : Prop :=
  ∀ (f_c : E2 → ℝ) (w_c : Fin 2 → E2 → ℝ),
    ContDiffOn ℝ 2 f_c {0}ᶜ → (∀ j, ContDiffOn ℝ 1 (w_c j) {0}ᶜ) →
    IsOneHomogeneous f_c → (∀ j, IsOneHomogeneous (w_c j)) →
    (∀ x : E2, x ≠ 0 → ∀ i j, strain w_c f_c i j x = 0) →
    (∃ x : E2, x ≠ 0 ∧ ∃ i j, pd i (pd j f_c) x ≠ 0) →
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (w : Fin 2 → E2 → ℝ) (Gw : Fin 2 → Fin 2 → E2 → ℝ) (f : E2 → ℝ)
        (Gf : Fin 2 → E2 → ℝ) (Hf : Fin 2 → Fin 2 → E2 → ℝ),
        (∀ i j, HasWeakPartialDeriv j (Gw i j) (w i) univ) →
        (∀ i, HasWeakPartialDeriv i (Gf i) f univ) →
        (∀ i j, HasWeakPartialDeriv j (Hf i j) (Gf i) univ) →
        (∀ i, IsL2Loc (w i)) → (∀ i j, IsL2Loc (Gw i j)) →
        IsL2Loc f → (∀ i, IsL2Loc (Gf i)) → (∀ i j, IsL2Loc (Hf i j)) →
        (∀ i, ∀ᵐ x : E2, 1 ≤ ‖x‖ → w i x = w_c i x) →
        (∀ᵐ x : E2, 1 ≤ ‖x‖ → f x = f_c x) →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ fvkEnergyW h Gw Gf Hf

/-- **[CC], Remark 3.2** (FvK upper bound with the sharp constant).

For every FvK cone `(w_c, f_c)` (flat or not) there are `P` and `K` such that for every
`h ∈ (0, 1]` there is a `C²` competitor `(w, f)` as in `FvKLowerBound`, with slope
`|∇f| ≤ P` everywhere, and `I_h(w, f) ≤ κ h² log(1/h) + K h²`, `κ = kappaFvK f_c`. -/
def FvKUpperBound : Prop :=
  ∀ (f_c : E2 → ℝ) (w_c : Fin 2 → E2 → ℝ),
    ContDiffOn ℝ 2 f_c {0}ᶜ → (∀ j, ContDiffOn ℝ 1 (w_c j) {0}ᶜ) →
    IsOneHomogeneous f_c → (∀ j, IsOneHomogeneous (w_c j)) →
    (∀ x : E2, x ≠ 0 → ∀ i j, strain w_c f_c i j x = 0) →
    ∃ P K : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ),
        ContDiff ℝ 2 f ∧ (∀ j, ContDiff ℝ 1 (w j)) ∧
        (∀ x : E2, 1 ≤ ‖x‖ → f x = f_c x) ∧ (∀ j, ∀ x : E2, 1 ≤ ‖x‖ → w j x = w_c j x) ∧
        (∀ x : E2, ‖gradient f x‖ ≤ P) ∧
        fvkEnergy h w f ≤ ENNReal.ofReal (kappaFvK f_c * h ^ 2 * log (1 / h) + K * h ^ 2)

/-- **[CC], Lemma 5.2(i)** (non-neutrality, FvK).

For a non-flat FvK cone the gradient loop `γ_c(θ) = ∇f_c(e^{iθ})` is not a null current: there
is a smooth compactly supported vector field `b : ℝ² → ℝ²` with
`∫₀^{2π} b(γ_c) · γ_c' dθ ≠ 0`. -/
def FvKNonNeutral : Prop :=
  ∀ (f_c : E2 → ℝ) (w_c : Fin 2 → E2 → ℝ),
    ContDiffOn ℝ 2 f_c {0}ᶜ → (∀ j, ContDiffOn ℝ 1 (w_c j) {0}ᶜ) →
    IsOneHomogeneous f_c → (∀ j, IsOneHomogeneous (w_c j)) →
    (∀ x : E2, x ≠ 0 → ∀ i j, strain w_c f_c i j x = 0) →
    (∃ x : E2, x ≠ 0 ∧ ∃ i j, pd i (pd j f_c) x ≠ 0) →
    ∃ b : E2 → E2, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      lineIntegral b (fun θ => gradient f_c (circ θ)) ≠ 0

/-! ### Nonlinear plates -/

/-- `3 × 2` matrices, with the Frobenius norm: the entry `(i, α)` is row `α`, column `i`. -/
abbrev Mat32 := EuclideanSpace ℝ (Fin 2 × Fin 3)

/-- The Jacobian matrix `Du(x)` of `u : ℝ² → ℝ³`: entry `(i, α)` is `∂ᵢu^α(x)`. -/
def jac (u : Fin 3 → E2 → ℝ) (x : E2) : Mat32 :=
  WithLp.toLp 2 fun ι => pd ι.1 (u ι.2) x

/-- `O(2,3) = {P ∈ ℝ^{3×2} : PᵀP = Id}`. -/
def O23 : Set Mat32 :=
  {P | ∀ i j : Fin 2, ∑ α : Fin 3, P (i, α) * P (j, α) = if i = j then 1 else 0}

/-- `dist(P, O(2,3))` (Frobenius norm). -/
def distO23 (P : Mat32) : ℝ := infDist P O23

/-- The plate energy `E_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h²|D²u|²` ([CC], Section 2.1). -/
def plateEnergy (h : ℝ) (u : Fin 3 → E2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in ball (0 : E2) 1,
    ENNReal.ofReal (distO23 (jac u x) ^ 2 + h ^ 2 * ∑ α, hessSq (u α) x)

/-- The plate energy computed from weak derivatives: `G α i = ∂ᵢu^α`, `H α i j = ∂ⱼ∂ᵢu^α`. -/
def plateEnergyW (h : ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ x in ball (0 : E2) 1,
    ENNReal.ofReal (distO23 (WithLp.toLp 2 fun ι : Fin 2 × Fin 3 => G ι.2 ι.1 x) ^ 2 +
      h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2)

/-- The sharp constant `κ = ∫_{-π}^{π} |D²u_c(e^{iθ})|² dθ` of the plate cone; this is
`‖κ_g‖²_{L²(0,2π)}` in [CC] (`|D²u_c(e^{iθ})| = |κ_g(θ)|`). -/
def kappaPlate (u_c : Fin 3 → E2 → ℝ) : ℝ :=
  ∫ θ in (-π)..π, ∑ α, hessSq (u_c α) (circ θ)

/-- The cross product in `ℝ³`. -/
def cross (p q : E3) : E3 :=
  WithLp.toLp 2 ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]

/-- The column `∂ᵢu(x) ∈ ℝ³` of the Jacobian of `u : ℝ² → ℝ³`. -/
def pdVec (u : Fin 3 → E2 → ℝ) (i : Fin 2) (x : E2) : E3 :=
  WithLp.toLp 2 fun α => pd i (u α) x

/-- The normal `ν(x) = ∂₁u(x) × ∂₂u(x)`; for the cone and `x ≠ 0` it is the unit normal
`ν_c = Γ × Γ'` of [CC]. -/
def normal (u : Fin 3 → E2 → ℝ) (x : E2) : E3 := cross (pdVec u 0 x) (pdVec u 1 x)

/-- **[CC], Theorem 2.1** (nonlinear plates), for `C²` competitors.

Let `u_c : ℝ² → ℝ³` be a non-flat plate cone: `1`-homogeneous, `C²` on `ℝ² ∖ {0}`, an isometry
(`∂ᵢu_c · ∂ⱼu_c = δᵢⱼ` on `ℝ² ∖ {0}`), and with `∂ᵢ∂ⱼu_c^α(x) ≠ 0` for some `x ≠ 0`, `α`, `i`,
`j`. There is `c > 0` such that for every `h ∈ (0, 1]` and every `u ∈ C²(ℝ²; ℝ³)` with
`u = u_c` on `{|x| ≥ 1}`, `E_h(u) ≥ c h² log(1/h)`. -/
def PlateLowerBound : Prop :=
  ∀ u_c : Fin 3 → E2 → ℝ,
    (∀ α, ContDiffOn ℝ 2 (u_c α) {0}ᶜ) → (∀ α, IsOneHomogeneous (u_c α)) →
    (∀ x : E2, x ≠ 0 → ∀ i j : Fin 2,
      ∑ α, pd i (u_c α) x * pd j (u_c α) x = if i = j then 1 else 0) →
    (∃ x : E2, x ≠ 0 ∧ ∃ α i j, pd i (pd j (u_c α)) x ≠ 0) →
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ u : Fin 3 → E2 → ℝ,
        (∀ α, ContDiff ℝ 2 (u α)) → (∀ α, ∀ x : E2, 1 ≤ ‖x‖ → u α x = u_c α x) →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ plateEnergy h u

/-- **[CC], Theorem 2.1** (nonlinear plates), for `W^{2,2}` competitors.

Same cones as in `PlateLowerBound`. The competitors are `u ∈ W^{2,2}_loc(ℝ²; ℝ³)`, given with
their weak derivatives `G α i = ∂ᵢu^α`, `H α i j = ∂ⱼ(G α i)` (all in `L²_loc`), and equal to
`u_c` a.e. on `{|x| ≥ 1}`. -/
def PlateLowerBoundSobolev : Prop :=
  ∀ u_c : Fin 3 → E2 → ℝ,
    (∀ α, ContDiffOn ℝ 2 (u_c α) {0}ᶜ) → (∀ α, IsOneHomogeneous (u_c α)) →
    (∀ x : E2, x ≠ 0 → ∀ i j : Fin 2,
      ∑ α, pd i (u_c α) x * pd j (u_c α) x = if i = j then 1 else 0) →
    (∃ x : E2, x ≠ 0 ∧ ∃ α i j, pd i (pd j (u_c α)) x ≠ 0) →
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (u : Fin 3 → E2 → ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ),
        (∀ α i, HasWeakPartialDeriv i (G α i) (u α) univ) →
        (∀ α i j, HasWeakPartialDeriv j (H α i j) (G α i) univ) →
        (∀ α, IsL2Loc (u α)) → (∀ α i, IsL2Loc (G α i)) → (∀ α i j, IsL2Loc (H α i j)) →
        (∀ α, ∀ᵐ x : E2, 1 ≤ ‖x‖ → u α x = u_c α x) →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ plateEnergyW h G H

/-- **[CC], Proposition 2.3** (plates; upper bound with the sharp constant).

For every plate cone `u_c` (flat or not) there is `K` such that for every `h ∈ (0, 1]` there
is `u ∈ C²(ℝ²; ℝ³)` with `u = u_c` on `{|x| ≥ 1}` and `E_h(u) ≤ κ h² log(1/h) + K h²`,
`κ = kappaPlate u_c`. -/
def PlateUpperBound : Prop :=
  ∀ u_c : Fin 3 → E2 → ℝ,
    (∀ α, ContDiffOn ℝ 2 (u_c α) {0}ᶜ) → (∀ α, IsOneHomogeneous (u_c α)) →
    (∀ x : E2, x ≠ 0 → ∀ i j : Fin 2,
      ∑ α, pd i (u_c α) x * pd j (u_c α) x = if i = j then 1 else 0) →
    ∃ K : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ u : Fin 3 → E2 → ℝ,
        (∀ α, ContDiff ℝ 2 (u α)) ∧ (∀ α, ∀ x : E2, 1 ≤ ‖x‖ → u α x = u_c α x) ∧
        plateEnergy h u ≤ ENNReal.ofReal (kappaPlate u_c * h ^ 2 * log (1 / h) + K * h ^ 2)

/-- The partial derivative `∂ₖg(e) = Dg(e) eₖ` of `g : ℝ³ → ℝ`. -/
def pd3 (k : Fin 3) (g : E3 → ℝ) (e : E3) : ℝ :=
  fderiv ℝ g e (EuclideanSpace.single k 1)

/-- The curl of a vector field `b : ℝ³ → ℝ³`. -/
def curl (b : E3 → E3) (e : E3) : E3 :=
  WithLp.toLp 2 ![pd3 1 (fun v => b v 2) e - pd3 2 (fun v => b v 1) e,
    pd3 2 (fun v => b v 0) e - pd3 0 (fun v => b v 2) e,
    pd3 0 (fun v => b v 1) e - pd3 1 (fun v => b v 0) e]

/-- **[CC], Lemma 5.2(ii)** (non-neutrality, plates).

For a non-flat plate cone the loop of normals `ν_c(θ) = ∂₁u_c × ∂₂u_c(e^{iθ})` is not a null
current: there is a smooth compactly supported vector field `b : ℝ³ → ℝ³` with
`∫₀^{2π} b(ν_c) · ν_c' dθ ≠ 0` and, in addition, `curl b(e) ∥ e` for `1/2 ≤ |e| ≤ 3`. -/
def PlateNonNeutral : Prop :=
  ∀ u_c : Fin 3 → E2 → ℝ,
    (∀ α, ContDiffOn ℝ 2 (u_c α) {0}ᶜ) → (∀ α, IsOneHomogeneous (u_c α)) →
    (∀ x : E2, x ≠ 0 → ∀ i j : Fin 2,
      ∑ α, pd i (u_c α) x * pd j (u_c α) x = if i = j then 1 else 0) →
    (∃ x : E2, x ≠ 0 ∧ ∃ α i j, pd i (pd j (u_c α)) x ≠ 0) →
    ∃ b : E3 → E3, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      lineIntegral b (fun θ => normal u_c (circ θ)) ≠ 0 ∧
      ∀ e : E3, 1 / 2 ≤ ‖e‖ → ‖e‖ ≤ 3 → cross (curl b e) e = 0

/-! ### Three-dimensional elasticity -/

/-- The horizontal part `z' = (z₀, z₁) ∈ ℝ²` of a point `z = (z', z₂) ∈ ℝ³`. -/
def horiz (z : E3) : E2 := !₂[z 0, z 1]

/-- The slab `ℝ² × I_h`, `I_h = (-h/2, h/2)`. -/
def slab (h : ℝ) : Set E3 := {z | z 2 ∈ Ioo (-(h / 2)) (h / 2)}

/-- The cylinder `B_R × I_h`. -/
def cyl (R h : ℝ) : Set E3 := {z | horiz z ∈ ball (0 : E2) R ∧ z 2 ∈ Ioo (-(h / 2)) (h / 2)}

/-- The Kirchhoff–Love extension `y_c(z', z₂) = u_c(z') + z₂ ν_c(z')` of the plate cone
(component `α`). -/
def cone3 (u_c : Fin 3 → E2 → ℝ) (α : Fin 3) (z : E3) : ℝ :=
  u_c α (horiz z) + z 2 * normal u_c (horiz z) α

/-- `SO(3) = {R ∈ ℝ^{3×3} : RᵀR = Id, det R = 1}`; the entry `(α, i)` is row `α`, column
`i`. -/
def SO3 : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
  {P | (∀ i j : Fin 3, ∑ α : Fin 3, P (α, i) * P (α, j) = if i = j then 1 else 0) ∧
    Matrix.det (Matrix.of fun α i => P (α, i)) = 1}

/-- `dist(P, SO(3))` (Frobenius norm). -/
def distSO3 (P : EuclideanSpace ℝ (Fin 3 × Fin 3)) : ℝ := infDist P SO3

/-- The energy per unit thickness `h⁻¹ ∫_{B₁ × I_h} dist²(∇y, SO(3))`, computed from the weak
derivatives `Dy α i = ∂ᵢy^α`. -/
def energy3 (h : ℝ) (Dy : Fin 3 → Fin 3 → E3 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal h⁻¹ * ∫⁻ z in cyl 1 h,
    ENNReal.ofReal (distSO3 (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => Dy ι.1 ι.2 z) ^ 2)

/-- **[CC], Theorem 2.2** (three-dimensional elasticity).

Same cones as in `PlateLowerBound`. There is `c > 0` such that for every `h ∈ (0, 1]` and
every `y : ℝ² × I_h → ℝ³` with weak derivatives `Dy α i = ∂ᵢy^α` on the slab, `y` and `∇y` in
`L²(B₂ × I_h)`, and `y = y_c` (the Kirchhoff–Love extension of the cone) a.e. on
`{|z'| ≥ 1}`, the energy per unit thickness is `≥ c h² log(1/h)`. -/
def ThreeDLowerBound : Prop :=
  ∀ u_c : Fin 3 → E2 → ℝ,
    (∀ α, ContDiffOn ℝ 2 (u_c α) {0}ᶜ) → (∀ α, IsOneHomogeneous (u_c α)) →
    (∀ x : E2, x ≠ 0 → ∀ i j : Fin 2,
      ∑ α, pd i (u_c α) x * pd j (u_c α) x = if i = j then 1 else 0) →
    (∃ x : E2, x ≠ 0 ∧ ∃ α i j, pd i (pd j (u_c α)) x ≠ 0) →
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (y : Fin 3 → E3 → ℝ) (Dy : Fin 3 → Fin 3 → E3 → ℝ),
        (∀ α i, HasWeakPartialDeriv i (Dy α i) (y α) (slab h)) →
        (∀ α, MemLp (y α) 2 (volume.restrict (cyl 2 h))) →
        (∀ α i, MemLp (Dy α i) 2 (volume.restrict (cyl 2 h))) →
        (∀ α, ∀ᵐ z : E3, z ∈ slab h → 1 ≤ ‖horiz z‖ → y α z = cone3 u_c α z) →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy3 h Dy

/-- **[CC], Proposition 2.3** (three dimensions; upper bound with the sharp constant).

For every plate cone `u_c` (flat or not) there is `K` such that for every `h ∈ (0, 1]` there is
a competitor `y` as in `ThreeDLowerBound` (weak derivatives `Dy α i = ∂ᵢy^α` on the slab, `y` and
`Dy` in `L²(B₂ × I_h)`, `y = y_c` a.e. on `{|z'| ≥ 1}`) whose energy per unit thickness is
`≤ (κ/12) h² log(1/h) + K h²`, `κ = kappaPlate u_c`. -/
def ThreeDUpperBound : Prop :=
  ∀ u_c : Fin 3 → E2 → ℝ,
    (∀ α, ContDiffOn ℝ 2 (u_c α) {0}ᶜ) → (∀ α, IsOneHomogeneous (u_c α)) →
    (∀ x : E2, x ≠ 0 → ∀ i j : Fin 2,
      ∑ α, pd i (u_c α) x * pd j (u_c α) x = if i = j then 1 else 0) →
    ∃ K : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ (y : Fin 3 → E3 → ℝ) (Dy : Fin 3 → Fin 3 → E3 → ℝ),
        (∀ α i, HasWeakPartialDeriv i (Dy α i) (y α) (slab h)) ∧
        (∀ α, MemLp (y α) 2 (volume.restrict (cyl 2 h))) ∧
        (∀ α i, MemLp (Dy α i) 2 (volume.restrict (cyl 2 h))) ∧
        (∀ α, ∀ᵐ z : E3, z ∈ slab h → 1 ≤ ‖horiz z‖ → y α z = cone3 u_c α z) ∧
        energy3 h Dy ≤ ENNReal.ofReal (kappaPlate u_c / 12 * h ^ 2 * log (1 / h) + K * h ^ 2)

end ClampedConeStatement
