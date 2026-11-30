/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import Mathlib

/-!
# Cones in polar coordinates

For a `2π`-periodic `G : ℝ → F` we define the `1`-homogeneous map `cone G x = |x| G(arg x)` on
`ℝ²`, so that `cone G (r e_r(θ)) = r G(θ)` (`cone_smul_er`). If `G` is `Cᵏ`, then `cone G` is
`Cᵏ` on `ℝ² ∖ {0}` (`contDiffOn_cone`; `arg` is smooth off the negative real axis, and
`arg(-z) + π` is a smooth choice of the angle off the positive real axis). Its first and second
derivatives on the ray `r e_r(θ)` are computed by differentiating along the ray and along the
circle (`fderiv_cone`, `fderiv_fderiv_cone`):

* `Dcone G (r e_r) v = (v · e_r) G + (v · e_θ) G'`,
* `D²cone G (r e_r) (w, v) = (w · e_θ)(v · e_θ) r⁻¹ (G + G'')`.

Finally `eq_cos_sin_of_add_deriv_deriv_eq_zero`: a solution of `G'' + G = 0` is
`G(0) cos θ + G'(0) sin θ`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Real Set Filter Topology

noncomputable section

namespace ClampedConeSmooth

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### The polar frame -/

/-- The radial unit vector `e_r(θ) = (cos θ, sin θ)`. -/
def er (θ : ℝ) : ℝ² := cos θ • EuclideanSpace.single 0 1 + sin θ • EuclideanSpace.single 1 1

/-- The angular unit vector `e_θ(θ) = (-sin θ, cos θ)`. -/
def eθ (θ : ℝ) : ℝ² := (-sin θ) • EuclideanSpace.single 0 1 + cos θ • EuclideanSpace.single 1 1

@[simp] theorem er_apply_zero (θ : ℝ) : er θ 0 = cos θ := by simp [er]
@[simp] theorem er_apply_one (θ : ℝ) : er θ 1 = sin θ := by simp [er]
@[simp] theorem eθ_apply_zero (θ : ℝ) : eθ θ 0 = -sin θ := by simp [eθ]
@[simp] theorem eθ_apply_one (θ : ℝ) : eθ θ 1 = cos θ := by simp [eθ]

theorem er_eq (θ : ℝ) : er θ = !₂[cos θ, sin θ] := by
  ext i; fin_cases i <;> simp

theorem eθ_eq (θ : ℝ) : eθ θ = !₂[-sin θ, cos θ] := by
  ext i; fin_cases i <;> simp

theorem hasDerivAt_er (θ : ℝ) : HasDerivAt er (eθ θ) θ := by
  have h := ((hasDerivAt_cos θ).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((hasDerivAt_sin θ).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  exact h

theorem hasDerivAt_eθ (θ : ℝ) : HasDerivAt eθ (-er θ) θ := by
  have h := ((hasDerivAt_sin θ).neg.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((hasDerivAt_cos θ).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)).congr_deriv ?_
  ext i; fin_cases i <;> simp

theorem contDiff_er {n : WithTop ℕ∞} : ContDiff ℝ n er :=
  (contDiff_cos.smul contDiff_const).add (contDiff_sin.smul contDiff_const)

theorem contDiff_eθ {n : WithTop ℕ∞} : ContDiff ℝ n eθ :=
  (contDiff_sin.neg.smul contDiff_const).add (contDiff_cos.smul contDiff_const)

theorem norm_er (θ : ℝ) : ‖er θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [cos_sq_add_sin_sq]

/-- `v = (v · e_r) e_r + (v · e_θ) e_θ`. -/
theorem eq_er_add_eθ (v : ℝ²) (θ : ℝ) :
    v = (v 0 * cos θ + v 1 * sin θ) • er θ + (-(v 0) * sin θ + v 1 * cos θ) • eθ θ := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, er_apply_zero, eθ_apply_zero,
      smul_eq_mul]
    linear_combination (-(v 0)) * sin_sq_add_cos_sq θ
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, er_apply_one, eθ_apply_one,
      smul_eq_mul]
    linear_combination (-(v 1)) * sin_sq_add_cos_sq θ

/-! ### The angle -/

/-- The complex number `x₀ + i x₁`. -/
def toC (x : ℝ²) : ℂ := ⟨x 0, x 1⟩

@[simp] theorem toC_re (x : ℝ²) : (toC x).re = x 0 := rfl
@[simp] theorem toC_im (x : ℝ²) : (toC x).im = x 1 := rfl

theorem contDiff_toC {n : WithTop ℕ∞} : ContDiff ℝ n toC := by
  have : toC = fun x : ℝ² => Complex.equivRealProdCLM.symm (x 0, x 1) := by
    funext x; rfl
  rw [this]
  have h0 : ContDiff ℝ n (fun x : ℝ² => x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ n (fun x : ℝ² => x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
  exact Complex.equivRealProdCLM.symm.contDiff.comp (h0.prodMk h1)

theorem norm_toC (x : ℝ²) : ‖toC x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  simp [toC, sq]

theorem toC_ne_zero {x : ℝ²} (hx : x ≠ 0) : toC x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_toC]; exact norm_ne_zero_iff.2 hx

theorem toC_smul_er (r θ : ℝ) :
    toC (r • er θ) = (r : ℂ) * ((Real.Angle.cos (θ : Real.Angle) : ℂ) +
      (Real.Angle.sin (θ : Real.Angle) : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Every `x` is `|x| e_r(arg x)`. -/
theorem eq_norm_smul_er (x : ℝ²) : x = ‖x‖ • er (Complex.arg (toC x)) := by
  have h := Complex.norm_mul_cos_add_sin_mul_I (toC x)
  rw [norm_toC] at h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, toC_re, toC_im, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.mul_re, Complex.mul_im] at h0 h1
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, er_apply_zero, smul_eq_mul]; linarith
  · simp only [Fin.mk_one, PiLp.smul_apply, er_apply_one, smul_eq_mul]; linarith

theorem arg_toC_smul {t : ℝ} (ht : 0 < t) (x : ℝ²) :
    Complex.arg (toC (t • x)) = Complex.arg (toC x) := by
  have : toC (t • x) = (t : ℂ) * toC x := by apply Complex.ext <;> simp [toC]
  rw [this, Complex.arg_real_mul _ ht]

/-! ### Cones -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `1`-homogeneous map `cone G x = |x| G(arg x)`. -/
def cone (G : ℝ → F) (x : ℝ²) : F := ‖x‖ • G (Complex.arg (toC x))

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem eq_of_angle_eq [AddCommGroup F] {G : ℝ → F} (hper : ∀ θ, G (θ + 2 * π) = G θ) {a b : ℝ}
    (h : (a : Real.Angle) = b) : G a = G b := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hp : Function.Periodic G (2 * π) := hper
  rw [show a = b + k * (2 * π) by linarith]
  exact hp.int_mul k b

theorem cone_smul_er {G : ℝ → F} (hper : ∀ θ, G (θ + 2 * π) = G θ) {r : ℝ} (hr : 0 ≤ r)
    (θ : ℝ) : cone G (r • er θ) = r • G θ := by
  rcases eq_or_lt_of_le hr with h | h
  · subst h; simp [cone]
  · unfold cone
    rw [norm_smul, norm_er, mul_one, Real.norm_of_nonneg hr]
    congr 1
    apply eq_of_angle_eq hper
    rw [toC_smul_er, Complex.arg_mul_cos_add_sin_mul_I_coe_angle h]

theorem cone_smul (G : ℝ → F) {t : ℝ} (ht : 0 < t) (x : ℝ²) :
    cone G (t • x) = t • cone G x := by
  unfold cone
  rw [arg_toC_smul ht, norm_smul, Real.norm_of_nonneg ht.le, mul_smul]

/-- Off the positive real axis, `arg(-z) + π` is a smooth choice of the angle. -/
theorem cone_eq_neg {G : ℝ → F} (hper : ∀ θ, G (θ + 2 * π) = G θ) {x : ℝ²} (hx : x ≠ 0) :
    cone G x = ‖x‖ • G (Complex.arg (-toC x) + π) := by
  unfold cone
  congr 1
  apply eq_of_angle_eq hper
  rw [Real.Angle.coe_add, Complex.arg_neg_coe_angle (toC_ne_zero hx), add_assoc, ← two_nsmul,
    Real.Angle.two_nsmul_coe_pi, add_zero]

/-- `arg` is smooth on the slit plane. -/
theorem contDiffAt_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n Complex.arg z := by
  have h := (Complex.imCLM.contDiff.contDiffAt).comp z
    ((Complex.contDiffAt_log hz (n := n)).restrict_scalars ℝ)
  have e : (Complex.imCLM ∘ Complex.log) = Complex.arg := by
    funext w; simp [Complex.log_im]
  rwa [e] at h

theorem contDiffOn_cone {G : ℝ → F} {n : WithTop ℕ∞} (hG : ContDiff ℝ n G)
    (hper : ∀ θ, G (θ + 2 * π) = G θ) : ContDiffOn ℝ n (cone G) {0}ᶜ := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  refine ContDiffAt.contDiffWithinAt ?_
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane (toC_ne_zero hx0) with h | h
  · exact (contDiffAt_norm ℝ hx0).smul
      (hG.contDiffAt.comp x ((contDiffAt_arg h).comp x contDiff_toC.contDiffAt))
  · have hev : (fun y => ‖y‖ • G (Complex.arg (-toC y) + π)) =ᶠ[𝓝 x] cone G :=
      Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds hx0) fun y hy =>
        (cone_eq_neg hper hy).symm
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
    exact (contDiffAt_norm ℝ hx0).smul (hG.contDiffAt.comp x
      (((contDiffAt_arg h).comp x contDiff_toC.neg.contDiffAt).add contDiffAt_const))

/-! ### Derivatives along rays and circles -/

/-- `DF(r e_r) e_r` is the derivative of `s ↦ F (s e_r)` at `r`. -/
theorem fderiv_apply_er {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ² → E} {r θ : ℝ} (hd : DifferentiableAt ℝ Φ (r • er θ)) {A : E}
    (h : HasDerivAt (fun s : ℝ => Φ (s • er θ)) A r) : fderiv ℝ Φ (r • er θ) (er θ) = A := by
  have h1 : HasDerivAt (fun s : ℝ => Φ (s • er θ)) (fderiv ℝ Φ (r • er θ) ((1 : ℝ) • er θ)) r :=
    hd.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const (er θ))
  rw [one_smul] at h1
  exact h1.unique h

/-- If `F (r e_r(t)) = B t` for all `t`, then `r DF(r e_r(θ)) e_θ = B'(θ)`. -/
theorem fderiv_apply_eθ_of_angular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ² → E} {r θ : ℝ} (hd : DifferentiableAt ℝ Φ (r • er θ)) {B : ℝ → E} {B' : E}
    (hB : HasDerivAt B B' θ) (h : ∀ t, Φ (r • er t) = B t) :
    r • fderiv ℝ Φ (r • er θ) (eθ θ) = B' := by
  have h1 : HasDerivAt (fun t : ℝ => Φ (r • er t)) (fderiv ℝ Φ (r • er θ) (r • eθ θ)) θ :=
    hd.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_er θ).const_smul r)
  rw [show (fun t => Φ (r • er t)) = B from funext h] at h1
  rw [← map_smul]
  exact h1.unique hB

theorem differentiableAt_cone {G : ℝ → F} (hG : ContDiff ℝ 1 G)
    (hper : ∀ θ, G (θ + 2 * π) = G θ) {x : ℝ²} (hx : x ≠ 0) : DifferentiableAt ℝ (cone G) x :=
  ((contDiffOn_cone hG hper).differentiableOn one_ne_zero).differentiableAt
    (isOpen_compl_singleton.mem_nhds hx)

/-- **The derivative of a cone**: `Dcone G (r e_r) v = (v · e_r) G + (v · e_θ) G'`. -/
theorem fderiv_cone {G G' : ℝ → F} (hG : ContDiff ℝ 1 G) (hper : ∀ θ, G (θ + 2 * π) = G θ)
    (hG' : ∀ θ, HasDerivAt G (G' θ) θ) {r : ℝ} (hr : 0 < r) (θ : ℝ) (v : ℝ²) :
    fderiv ℝ (cone G) (r • er θ) v =
      (v 0 * cos θ + v 1 * sin θ) • G θ + (-(v 0) * sin θ + v 1 * cos θ) • G' θ := by
  have hx : r • er θ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_smul, norm_er, mul_one, Real.norm_of_nonneg hr.le]; exact hr.ne'
  have hd := differentiableAt_cone hG hper hx
  have h1 : fderiv ℝ (cone G) (r • er θ) (er θ) = G θ := by
    refine fderiv_apply_er hd ?_
    have h3 : HasDerivAt (fun s : ℝ => s • G θ) ((1 : ℝ) • G θ) r :=
      (hasDerivAt_id r).smul_const (G θ)
    rw [one_smul] at h3
    exact h3.congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds hr) fun s hs =>
      cone_smul_er hper (le_of_lt hs) θ)
  have h2 : r • fderiv ℝ (cone G) (r • er θ) (eθ θ) = r • G' θ :=
    fderiv_apply_eθ_of_angular hd ((hG' θ).const_smul r) fun t => cone_smul_er hper hr.le t
  have h2' : fderiv ℝ (cone G) (r • er θ) (eθ θ) = G' θ := smul_right_injective F hr.ne' h2
  conv_lhs => rw [eq_er_add_eθ v θ]
  rw [map_add, map_smul, map_smul, h1, h2']

theorem fderiv_cone_differentiableAt {G : ℝ → F} (hG : ContDiff ℝ 2 G)
    (hper : ∀ θ, G (θ + 2 * π) = G θ) {x : ℝ²} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fderiv ℝ (cone G)) x := by
  have h := (contDiffOn_cone hG hper).fderiv_of_isOpen isOpen_compl_singleton
    (m := 1) (by norm_num)
  exact (h.differentiableOn one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hx)

/-- **The second derivative of a cone**:
`D²cone G (r e_r) (w, v) = (w · e_θ)(v · e_θ) r⁻¹ (G + G'')`. -/
theorem fderiv_fderiv_cone {G G' G'' : ℝ → F} (hG : ContDiff ℝ 2 G)
    (hper : ∀ θ, G (θ + 2 * π) = G θ) (hG' : ∀ θ, HasDerivAt G (G' θ) θ)
    (hG'' : ∀ θ, HasDerivAt G' (G'' θ) θ) {r : ℝ} (hr : 0 < r) (θ : ℝ) (w v : ℝ²) :
    fderiv ℝ (fderiv ℝ (cone G)) (r • er θ) w v =
      ((-(w 0) * sin θ + w 1 * cos θ) * (-(v 0) * sin θ + v 1 * cos θ) / r) •
        (G θ + G'' θ) := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hx : r • er θ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_smul, norm_er, mul_one, Real.norm_of_nonneg hr.le]; exact hr.ne'
  have hdA := fderiv_cone_differentiableAt hG hper hx
  -- the map `y ↦ DF(y) v`
  set ev : (ℝ² →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have hdB : DifferentiableAt ℝ (fun y => fderiv ℝ (cone G) y v) (r • er θ) :=
    ev.differentiableAt.comp _ hdA
  have hB : ∀ y, fderiv ℝ (fun y => fderiv ℝ (cone G) y v) (r • er θ) y =
      fderiv ℝ (fderiv ℝ (cone G)) (r • er θ) y v := fun y => by
    have := (ev.hasFDerivAt.comp (r • er θ) hdA.hasFDerivAt).fderiv
    rw [show (fun y => fderiv ℝ (cone G) y v) = ev ∘ fderiv ℝ (cone G) from rfl, this]
    rfl
  set c : ℝ → ℝ := fun t => v 0 * cos t + v 1 * sin t
  set s : ℝ → ℝ := fun t => -(v 0) * sin t + v 1 * cos t
  have h1 : fderiv ℝ (fderiv ℝ (cone G)) (r • er θ) (er θ) v = 0 := by
    rw [← hB]
    refine fderiv_apply_er hdB ?_
    have hc : HasDerivAt (fun _ : ℝ => c θ • G θ + s θ • G' θ) 0 r := hasDerivAt_const _ _
    exact hc.congr_of_eventuallyEq (Filter.mem_of_superset (Ioi_mem_nhds hr)
      fun ρ (hρ : 0 < ρ) => fderiv_cone hG1 hper hG' hρ θ v)
  have hc : HasDerivAt c (s θ) θ := by
    have := ((hasDerivAt_cos θ).const_mul (v 0)).add ((hasDerivAt_sin θ).const_mul (v 1))
    convert this using 1; simp only [s]; ring
  have hs : HasDerivAt s (-c θ) θ := by
    have := ((hasDerivAt_sin θ).const_mul (-(v 0))).add ((hasDerivAt_cos θ).const_mul (v 1))
    convert this using 1; simp only [c]; ring
  have h2 : r • fderiv ℝ (fderiv ℝ (cone G)) (r • er θ) (eθ θ) v = s θ • (G θ + G'' θ) := by
    rw [← hB]
    refine fderiv_apply_eθ_of_angular hdB (B := fun t => c t • G t + s t • G' t) ?_
      (fun t => fderiv_cone hG1 hper hG' hr t v)
    have := (hc.smul (hG' θ)).add (hs.smul (hG'' θ))
    convert this using 1
    simp only [smul_add, neg_smul]
    abel
  have h2' : fderiv ℝ (fderiv ℝ (cone G)) (r • er θ) (eθ θ) v = (s θ / r) • (G θ + G'' θ) := by
    rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  conv_lhs => rw [eq_er_add_eθ w θ]
  simp only [map_add, map_smul]
  simp only [add_apply, smul_apply, h1, h2', smul_zero, zero_add,
    smul_smul]
  congr 1
  simp only [s]
  ring

/-! ### The equation `G'' + G = 0` -/

section ODE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A solution of `y'' + y = 0` with `y(0) = y'(0) = 0` vanishes (`|y|² + |y'|²` is constant). -/
theorem eq_zero_of_hasDerivAt_neg {y y' : ℝ → H} (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (-y t) t) (h0 : y 0 = 0) (h0' : y' 0 = 0) (t : ℝ) : y t = 0 := by
  set E : ℝ → ℝ := fun t => ‖y t‖ ^ 2 + ‖y' t‖ ^ 2 with hE_def
  have hE : ∀ t, HasDerivAt E 0 t := fun t => by
    have h := ((hy t).norm_sq).add ((hy' t).norm_sq)
    convert h using 1
    rw [inner_neg_right, real_inner_comm]; ring
  have hc : E t = E 0 :=
    is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt) (fun t => (hE t).deriv) t 0
  have hE0 : E 0 = 0 := by simp [hE_def, h0, h0']
  have h1 : ‖y t‖ ^ 2 = 0 := by
    have := hc.trans hE0
    simp only [hE_def] at this
    nlinarith [sq_nonneg ‖y t‖, sq_nonneg ‖y' t‖]
  simpa using h1

/-- A solution of `G'' + G = 0` is `G(0) cos t + G'(0) sin t`. -/
theorem eq_cos_sin_of_add_eq_zero {G G' G'' : ℝ → H} (hG' : ∀ t, HasDerivAt G (G' t) t)
    (hG'' : ∀ t, HasDerivAt G' (G'' t) t) (h : ∀ t, G'' t + G t = 0) (t : ℝ) :
    G t = cos t • G 0 + sin t • G' 0 := by
  have key := eq_zero_of_hasDerivAt_neg (y := fun t => G t - cos t • G 0 - sin t • G' 0)
    (y' := fun t => G' t + sin t • G 0 - cos t • G' 0) (fun t => ?_) (fun t => ?_)
    (by simp) (by simp) t
  · exact sub_eq_zero.1 (by rw [← sub_sub]; exact key)
  · have := ((hG' t).sub ((hasDerivAt_cos t).smul_const (G 0))).sub
      ((hasDerivAt_sin t).smul_const (G' 0))
    convert this using 1
    simp only [neg_smul, sub_neg_eq_add]
  · have := ((hG'' t).add ((hasDerivAt_sin t).smul_const (G 0))).sub
      ((hasDerivAt_cos t).smul_const (G' 0))
    convert this using 1
    have ht := h t
    rw [← eq_neg_iff_add_eq_zero] at ht
    rw [ht, neg_smul, sub_neg_eq_add]
    abel

/-- If `G` is not of the form `a cos t + b sin t`, then `G'' + G ≢ 0`. -/
theorem exists_add_ne_zero {G G' G'' : ℝ → H} (hG' : ∀ t, HasDerivAt G (G' t) t)
    (hG'' : ∀ t, HasDerivAt G' (G'' t) t) (hG : ¬ ∃ a b : H, ∀ t, G t = cos t • a + sin t • b) :
    ∃ t, G t + G'' t ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact hG ⟨G 0, G' 0, eq_cos_sin_of_add_eq_zero hG' hG'' fun t => by rw [add_comm]; exact hc t⟩

end ODE

end ClampedConeSmooth
