/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Basic.Calculus
/-!
# Iterated mollification ([CC] §4.1, §4.2): definitions

A kernel `ω ∈ C^∞_c(B_{1/4})`, nonnegative, radial, with `∫ω = 1` (`Kernel`); its dyadic rescalings
`ω_m(x) = 4^m ω(2^m x)`, `ε_m = 2^{-m}`; one mollification step `ω_m * g` (`mollStep`); the finite
iterated mollification `P_{[m,N)} g = ω_m * ω_{m+1} * ⋯ * ω_{N-1} * g` (`Pm`, with `Pm ω m N g = g`
for `N ≤ m`), see `README.md` (finest index); the cumulative kernel `Ω_m = ω_m * ⋯ * ω_{N-1}`
(`OmegaK`); the local variances `Var^ω_n` (`varW`) and `Var^B_m` (`varB`); the covariance
`Cov_m(u)` (`covM`); the created charge `Q_m(F) = det D²P_{[m,N)}F - P_{[m,N)} det D²F`
(`charge`) and the one-step charge `Q'_n(G,H)` (`charge1`); the defect `δ_m` (`defect`) and the
remainder `r_N(F)` of the finest band (`finestRem`).

Families of scalar functions `φ : ι → E2 → ℝ` (`ι` a finite type) stand for vector- or
matrix-valued maps, as elsewhere in this development (`U : Fin 3 → E2 → ℝ`); norms are Euclidean
(Frobenius) norms `Σ_i φ_i²`.

Only definitions; the properties are proved in `MollifierBasic`, `Amplitude`, `Localization`,
`OneStep`, `Defect`, `Carleson`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- A mollifier ([CC] §4.1): smooth, nonnegative, radial, vanishing outside `B_{1/4}`, with
integral `1`. The finiteness of `C_F` follows from Glaeser's inequality (`Kernel.glaeser`). -/
structure Kernel where
  /-- The kernel `ω`. -/
  toFun : E2 → ℝ
  smooth : ContDiff ℝ ∞ toFun
  nonneg : ∀ x, 0 ≤ toFun x
  eq_zero : ∀ x, 1 / 4 ≤ ‖x‖ → toFun x = 0
  radial : ∀ x y, ‖x‖ = ‖y‖ → toFun x = toFun y
  integral_eq_one : ∫ x, toFun x = 1

instance : CoeFun Kernel fun _ => E2 → ℝ := ⟨Kernel.toFun⟩

/-- The dyadic length scales `ε_m = 2^{-m}`. -/
def epsM (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m

/-- `ω_m(x) = 4^m ω(2^m x)`, supported in `B_{ε_m/4}`, with integral `1`. -/
def Kernel.scaled (ker : Kernel) (m : ℕ) (x : E2) : ℝ := (4 : ℝ) ^ m * ker (((2 : ℝ) ^ m) • x)

/-- Convolution `(φ * g)(x) = ∫ φ(y) g(x - y) dy`. -/
def conv (φ g : E2 → ℝ) (x : E2) : ℝ := ∫ y, φ y * g (x - y)

/-- One mollification step at scale `ε_m`: `ω_m * g`. -/
def mollStep (ker : Kernel) (m : ℕ) (g : E2 → ℝ) : E2 → ℝ := conv (ker.scaled m) g

/-- `k` mollification steps starting at scale `m`: `ω_m * ω_{m+1} * ⋯ * ω_{m+k-1} * g`. -/
def mollIter (ker : Kernel) : ℕ → ℕ → (E2 → ℝ) → E2 → ℝ
  | _, 0, g => g
  | m, k + 1, g => mollStep ker m (mollIter ker (m + 1) k g)

/-- The finite iterated mollification `P_{[m,N)} g = ω_m * ⋯ * ω_{N-1} * g` (`= g` if `N ≤ m`).
In [CC] `N = ∞`; here `N` is a fixed finest index (see `README.md`). -/
def Pm (ker : Kernel) (m N : ℕ) (g : E2 → ℝ) : E2 → ℝ := mollIter ker m (N - m) g

/-- The same, componentwise, for families. -/
def PmF {ι : Type*} (ker : Kernel) (m N : ℕ) (U : ι → E2 → ℝ) : ι → E2 → ℝ :=
  fun i => Pm ker m N (U i)

/-- The cumulative kernel `ω_m * ω_{m+1} * ⋯ * ω_{m+k}` (`k + 1` factors). For `m < N`,
`P_{[m,N)} g = OmegaK ω m (N - m - 1) * g` (`MollifierBasic`). -/
def OmegaK (ker : Kernel) : ℕ → ℕ → E2 → ℝ
  | m, 0 => ker.scaled m
  | m, k + 1 => conv (ker.scaled m) (OmegaK ker (m + 1) k)

/-- `Var^ω_n φ(x) = ∫ ω_n(x - y) |φ(y) - ω_n * φ(x)|² dy`, the variance of `φ` under the
probability measure `ω_n(x - ·)`. -/
def varW {ι : Type*} [Fintype ι] (ker : Kernel) (n : ℕ) (φ : ι → E2 → ℝ) (x : E2) : ℝ :=
  ∫ y, ker.scaled n (x - y) * ∑ i, (φ i y - mollStep ker n (φ i) x) ^ 2

/-- The mean of `φ` on the ball `B_{ε_m/2}(x)`. -/
def ballAvg (m : ℕ) (g : E2 → ℝ) (x : E2) : ℝ := ⨍ y in ball x (epsM m / 2), g y

/-- `Var^B_m φ(x) = ⨍_{B_{ε_m/2}(x)} |φ - φ_{B_{ε_m/2}(x)}|²`. -/
def varB {ι : Type*} [Fintype ι] (m : ℕ) (φ : ι → E2 → ℝ) (x : E2) : ℝ :=
  ⨍ y in ball x (epsM m / 2), ∑ i, (φ i y - ballAvg m (φ i) x) ^ 2

/-- The gradient `Du` of `u : Fin d → E2 → ℝ` as a family indexed by `Fin 2 × Fin d`. -/
def gradF {d : ℕ} (u : Fin d → E2 → ℝ) : Fin 2 × Fin d → E2 → ℝ := fun ι => pd ι.1 (u ι.2)

/-- The Hessian `D²F` of a scalar `F` as a family indexed by `Fin 2 × Fin 2`. -/
def hessF (F : E2 → ℝ) : Fin 2 × Fin 2 → E2 → ℝ := fun ι => pd ι.1 (pd ι.2 F)

/-- `Cov_m(u)_{ab} = P_m(∂_a u · ∂_b u) - ∂_a u_m · ∂_b u_m`, the commutator of `P_{[m,N)}` with
`Du ↦ DuᵀDu`. -/
def covM {d : ℕ} (ker : Kernel) (m N : ℕ) (u : Fin d → E2 → ℝ) (a b : Fin 2) (x : E2) : ℝ :=
  Pm ker m N (fun y => ∑ α, pd a (u α) y * pd b (u α) y) x -
    ∑ α, pd a (Pm ker m N (u α)) x * pd b (Pm ker m N (u α)) x

/-- The symmetric bilinear form `½ cof D²u : D²v`; `cofForm u u = det D²u`. -/
def cofForm (u v : E2 → ℝ) (x : E2) : ℝ :=
  (pd 0 (pd 0 u) x * pd 1 (pd 1 v) x + pd 1 (pd 1 u) x * pd 0 (pd 0 v) x -
    pd 0 (pd 1 u) x * pd 1 (pd 0 v) x - pd 1 (pd 0 u) x * pd 0 (pd 1 v) x) / 2

/-- The created charge `Q_m(F) = det D²P_{[m,N)}F - P_{[m,N)} det D²F` ([CC] §4.2). -/
def charge (ker : Kernel) (m N : ℕ) (F : E2 → ℝ) (x : E2) : ℝ :=
  hessDet (Pm ker m N F) x - Pm ker m N (hessDet F) x

/-- The charge of one step, `Q'_n(G,H) = ½ cof D²G^{(n)} : D²H^{(n)} - ω_n * (½ cof D²G : D²H)`,
`G^{(n)} = ω_n * G`. -/
def charge1 (ker : Kernel) (n : ℕ) (G H : E2 → ℝ) (x : E2) : ℝ :=
  cofForm (mollStep ker n G) (mollStep ker n H) x - mollStep ker n (cofForm G H) x

/-- The defect `δ_m = ‖D²F_{m+1}‖² - ‖D²F_m‖²` of the `m`-th step, `F_m = P_{[m,N)} F`. -/
def defect (ker : Kernel) (m N : ℕ) (F : E2 → ℝ) : ℝ :=
  (∫ x, hessSq (Pm ker (m + 1) N F) x) - ∫ x, hessSq (Pm ker m N F) x

/-- The remainder of the finest band, `r_N(F) = ‖D²F - ω_{N-1} * D²F‖²_{L²}`
(see `README.md`). -/
def finestRem (ker : Kernel) (N : ℕ) (F : E2 → ℝ) : ℝ :=
  ∫ x, ∑ ι, (hessF F ι x - mollStep ker (N - 1) (hessF F ι) x) ^ 2

end ClampedCone
