/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Smooth.Common
import ClampedCone.Main

/-!
# `PlateScaling` from `PlateLowerBoundSobolev` and `PlateUpperBound`

* The plate cone `u_c = cone Γ` (`u_c(r e_r(θ)) = r Γ(θ)`) satisfies the hypotheses of
  `ClampedCone.Statement`: it is `C²` off the origin, `1`-homogeneous and an isometry
  (`Du_c e_r = Γ`, `Du_c e_θ = Γ'`, and `Γ ⊥ Γ'`); its Hessian on the unit circle is
  `D²u_c(e_r)(w, v) = (w · e_θ)(v · e_θ)(Γ + Γ'')`, so it is non-flat if `Γ'' + Γ ≢ 0`, which
  holds if `Γ` is not a great circle, and `κ = ∫ |Γ'' + Γ|²`.
* A competitor clamped on `∂B₁` is glued to the cone outside `B₁`; the glued map and its glued
  first derivatives are continuous across `∂B₁` (`u = u_c`, `Du = Du_c` there), so the glued
  first and second derivatives are its weak derivatives (`hasWeakPartialDeriv_glue`).
* Conversely, the `C²` competitor of the upper bound equals the cone outside `B₁`, so it
  satisfies the boundary conditions (`fderiv_eq_of_eqOn_outside`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Real MeasureTheory Metric Set Filter Topology
open scoped Matrix ENNReal

noncomputable section

namespace ClampedConeSmooth

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Curves -/

section Curve

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Γ : ℝ → H}

theorem hasDerivAt_of_contDiff (hΓ : ContDiff ℝ 2 Γ) (θ : ℝ) :
    HasDerivAt Γ (deriv Γ θ) θ :=
  ((hΓ.differentiable (by norm_num)) θ).hasDerivAt

theorem hasDerivAt_deriv_of_contDiff (hΓ : ContDiff ℝ 2 Γ) (θ : ℝ) :
    HasDerivAt (deriv Γ) (deriv (deriv Γ) θ) θ := by
  have h : ContDiff ℝ 1 (deriv Γ) := (contDiff_succ_iff_deriv.1 hΓ).2.2
  exact ((h.differentiable one_ne_zero) θ).hasDerivAt

theorem periodic_deriv (hper : ∀ θ, Γ (θ + 2 * π) = Γ θ) (θ : ℝ) :
    deriv Γ (θ + 2 * π) = deriv Γ θ := by
  rw [← deriv_comp_add_const]
  congr 1
  funext t
  exact hper t

theorem contDiff_one_of_two (hΓ : ContDiff ℝ 2 Γ) : ContDiff ℝ 1 Γ := hΓ.of_le (by norm_num)

/-- `|Γ| = 1` gives `Γ · Γ' = 0`. -/
theorem inner_deriv_eq_zero (hΓ : ContDiff ℝ 2 Γ) (hS : ∀ θ, ‖Γ θ‖ = 1) (θ : ℝ) :
    inner ℝ (Γ θ) (deriv Γ θ) = 0 := by
  have h := (hasDerivAt_of_contDiff hΓ θ).norm_sq
  have hc : (fun t => ‖Γ t‖ ^ 2) = fun _ => (1 : ℝ) := funext fun t => by rw [hS t, one_pow]
  rw [hc] at h
  have := h.unique (hasDerivAt_const θ (1 : ℝ))
  linarith

end Curve

/-! ### The plate cone -/

/-- The components of the plate cone `u_c = cone Γ`. -/
def ucC (Γ : ℝ → ℝ³) : Fin 3 → ℝ² → ℝ := fun α x => cone Γ x α

theorem ucC_eq (Γ : ℝ → ℝ³) (α : Fin 3) : ucC Γ α = fun x => cone Γ x α := rfl

theorem ne_zero_of_pos_smul_er {r θ : ℝ} (hr : 0 < r) : r • er θ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_smul, norm_er, mul_one, Real.norm_of_nonneg hr.le]; exact hr.ne'

theorem er_ne_zero (θ : ℝ) : er θ ≠ 0 := by
  simpa [one_smul] using ne_zero_of_pos_smul_er (θ := θ) one_pos

theorem inner_eq_sum (a b : ℝ³) : inner ℝ a b = ∑ α, a α * b α := by
  simp [PiLp.inner_apply, mul_comm]

section Cone

variable {Γ : ℝ → ℝ³} (hΓ : ContDiff ℝ 2 Γ) (hper : ∀ θ, Γ (θ + 2 * π) = Γ θ)
include hΓ hper

theorem ucC_smooth (α : Fin 3) : ContDiffOn ℝ 2 (ucC Γ α) {0}ᶜ :=
  contDiffOn_component (contDiffOn_cone hΓ hper) α

omit hΓ hper in
theorem ucC_homog (α : Fin 3) : ClampedConeStatement.IsOneHomogeneous (ucC Γ α) :=
  fun t ht x => by simp [ucC, cone_smul Γ ht x]

theorem fderiv_ucone {r : ℝ} (hr : 0 < r) (θ : ℝ) (v : ℝ²) :
    fderiv ℝ (cone Γ) (r • er θ) v =
      (v 0 * cos θ + v 1 * sin θ) • Γ θ + (-(v 0) * sin θ + v 1 * cos θ) • deriv Γ θ :=
  fderiv_cone (contDiff_one_of_two hΓ) hper (hasDerivAt_of_contDiff hΓ) hr θ v

theorem fderiv_fderiv_ucone {r : ℝ} (hr : 0 < r) (θ : ℝ) (w v : ℝ²) :
    fderiv ℝ (fderiv ℝ (cone Γ)) (r • er θ) w v =
      ((-(w 0) * sin θ + w 1 * cos θ) * (-(v 0) * sin θ + v 1 * cos θ) / r) •
        (Γ θ + deriv (deriv Γ) θ) :=
  fderiv_fderiv_cone hΓ hper (hasDerivAt_of_contDiff hΓ) (hasDerivAt_deriv_of_contDiff hΓ) hr θ
    w v

/-- `Du_c(e_r) e_r = Γ`, `Du_c(e_r) e_θ = Γ'`. -/
theorem fderiv_ucone_er (θ : ℝ) : fderiv ℝ (cone Γ) (er θ) (er θ) = Γ θ := by
  have h := fderiv_ucone hΓ hper one_pos θ (er θ)
  rw [one_smul] at h
  rw [h]
  simp only [er_apply_zero, er_apply_one]
  rw [show cos θ * cos θ + sin θ * sin θ = 1 by nlinarith [sin_sq_add_cos_sq θ],
    show -cos θ * sin θ + sin θ * cos θ = 0 by ring, one_smul, zero_smul, add_zero]

theorem fderiv_ucone_eθ (θ : ℝ) : fderiv ℝ (cone Γ) (er θ) (eθ θ) = deriv Γ θ := by
  have h := fderiv_ucone hΓ hper one_pos θ (eθ θ)
  rw [one_smul] at h
  rw [h]
  simp only [eθ_apply_zero, eθ_apply_one]
  rw [show -sin θ * cos θ + cos θ * sin θ = 0 by ring,
    show -(-sin θ) * sin θ + cos θ * cos θ = 1 by nlinarith [sin_sq_add_cos_sq θ], one_smul,
    zero_smul, zero_add]

/-- The cone is an isometry: `∂ᵢu_c · ∂ⱼu_c = δᵢⱼ` off the origin. -/
theorem ucC_isom (hS : ∀ θ, ‖Γ θ‖ = 1) (hsp : ∀ θ, ‖deriv Γ θ‖ = 1) (x : ℝ²) (hx : x ≠ 0)
    (i j : Fin 2) :
    ∑ α, ClampedConeStatement.pd i (ucC Γ α) x * ClampedConeStatement.pd j (ucC Γ α) x =
      if i = j then 1 else 0 := by
  have hd := differentiableAt_cone (contDiff_one_of_two hΓ) hper hx
  simp only [ucC_eq, pd_component hd]
  rw [← inner_eq_sum]
  set θ := Complex.arg (toC x)
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hxe : x = ‖x‖ • er θ := eq_norm_smul_er x
  have h0 := inner_deriv_eq_zero hΓ hS θ
  have h1 : inner ℝ (Γ θ) (Γ θ) = 1 := by rw [real_inner_self_eq_norm_sq, hS θ, one_pow]
  have h2 : inner ℝ (deriv Γ θ) (deriv Γ θ) = 1 := by
    rw [real_inner_self_eq_norm_sq, hsp θ, one_pow]
  have h0' : inner ℝ (deriv Γ θ) (Γ θ) = 0 := by rw [real_inner_comm]; exact h0
  rw [hxe, fderiv_ucone hΓ hper hr θ, fderiv_ucone hΓ hper hr θ]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h0,
    h1, h2, h0']
  fin_cases i <;> fin_cases j <;> simp [e] <;>
    nlinarith [sin_sq_add_cos_sq θ]

/-- The Hessian of the cone on the unit circle. -/
theorem pd_pd_ucC (θ : ℝ) (α : Fin 3) (i j : Fin 2) :
    ClampedConeStatement.pd i (ClampedConeStatement.pd j (ucC Γ α)) (er θ) =
      ((-(e i 0) * sin θ + e i 1 * cos θ) * (-(e j 0) * sin θ + e j 1 * cos θ)) *
        (Γ θ + deriv (deriv Γ) θ) α := by
  have h := pd_pd_component isOpen_compl_singleton (contDiffOn_cone hΓ hper)
    (show er θ ∈ ({0}ᶜ : Set ℝ²) from er_ne_zero θ) α i j
  rw [ucC_eq, h]
  have h2 := fderiv_fderiv_ucone hΓ hper one_pos θ (e i) (e j)
  rw [one_smul] at h2
  rw [h2, div_one, PiLp.smul_apply, smul_eq_mul]

/-- `Σ_{ij} |∂ᵢ∂ⱼu_c(e_r)|² = |Γ'' + Γ|²`. -/
theorem hessSq_ucC (θ : ℝ) :
    ∑ α, ClampedConeStatement.hessSq (ucC Γ α) (ClampedConeStatement.circ θ) =
      ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2 := by
  rw [circ_eq_er]
  simp only [ClampedConeStatement.hessSq, pd_pd_ucC hΓ hper]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fin.sum_univ_two, e, PiLp.single_apply, PiLp.add_apply, Real.norm_eq_abs,
    sq_abs]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  have hsc := sin_sq_add_cos_sq θ
  set V := Γ θ α + deriv (deriv Γ) θ α
  rw [show deriv (deriv Γ) θ α + Γ θ α = V by ring]
  linear_combination (V ^ 2 * (sin θ ^ 2 + cos θ ^ 2 + 1)) * hsc

/-- Non-flatness: if `Γ` is not a great circle, some second derivative of `u_c` is nonzero. -/
theorem ucC_nonflat (hgc : ¬ ∃ a b : ℝ³, ∀ θ, Γ θ = cos θ • a + sin θ • b) :
    ∃ x : ℝ², x ≠ 0 ∧ ∃ α i j,
      ClampedConeStatement.pd i (ClampedConeStatement.pd j (ucC Γ α)) x ≠ 0 := by
  obtain ⟨θ, hθ⟩ := exists_add_ne_zero (hasDerivAt_of_contDiff hΓ)
    (hasDerivAt_deriv_of_contDiff hΓ) hgc
  obtain ⟨α, hα⟩ : ∃ α, (Γ θ + deriv (deriv Γ) θ) α ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hθ (by ext α; simpa using hc α)
  refine ⟨er θ, er_ne_zero θ, α, ?_⟩
  rcases ne_or_eq (sin θ) 0 with hs | hs
  · refine ⟨0, 0, ?_⟩
    rw [pd_pd_ucC hΓ hper]
    have h0 : (-(e (0 : Fin 2) 0) * sin θ + e (0 : Fin 2) 1 * cos θ) = -sin θ := by simp [e]
    rw [h0]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hs) (neg_ne_zero.2 hs)) hα
  · have hc : cos θ ≠ 0 := by
      intro hc; have := sin_sq_add_cos_sq θ; rw [hs, hc] at this; norm_num at this
    refine ⟨1, 1, ?_⟩
    rw [pd_pd_ucC hΓ hper]
    have h1 : (-(e (1 : Fin 2) 0) * sin θ + e (1 : Fin 2) 1 * cos θ) = cos θ := by simp [e]
    rw [h1]
    exact mul_ne_zero (mul_ne_zero hc hc) hα

/-- The sharp constant: `κ = ∫₀^{2π} |Γ'' + Γ|²`. -/
theorem kappaPlate_ucC :
    ClampedConeStatement.kappaPlate (ucC Γ) = ∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2 := by
  unfold ClampedConeStatement.kappaPlate
  simp only [hessSq_ucC hΓ hper]
  have hp : Function.Periodic (fun θ => ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) (2 * π) := fun θ => by
    simp only [periodic_deriv (periodic_deriv hper), hper]
  have := hp.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  exact this

end Cone

/-! ### The energy -/

/-- The integrand of `plateEnergy`. -/
def plateDens (h : ℝ) (u : ℝ² → ℝ³) (x : ℝ²) : ℝ :=
  sInf {d | ∃ R : Matrix (Fin 3) (Fin 2) ℝ, Rᵀ * R = 1 ∧
      d = ∑ α, ∑ i, (fderiv ℝ u x (e i) α - R α i) ^ 2} +
    h ^ 2 * ∑ α, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ u) x (e i) (e j) α ^ 2

theorem plateEnergy_eq (h : ℝ) (u : ℝ² → ℝ³) :
    plateEnergy h u = ∫ x in ball (0 : ℝ²) 1, plateDens h u x := rfl

theorem plateDens_nonneg (h : ℝ) (u : ℝ² → ℝ³) (x : ℝ²) : 0 ≤ plateDens h u x :=
  add_nonneg (Real.sInf_nonneg fun _ ⟨_, _, hd⟩ => hd ▸
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Where `u` is `C²`, the integrand is the one of `ClampedCone.Statement`. -/
theorem plateDens_eq {u : ℝ² → ℝ³} {U : Set ℝ²} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {x : ℝ²} (hx : x ∈ U) (h : ℝ) :
    plateDens h u x = ClampedConeStatement.distO23
        (ClampedConeStatement.jac (fun α y => u y α) x) ^ 2 +
      h ^ 2 * ∑ α, ClampedConeStatement.hessSq (fun y => u y α) x := by
  have hd := differentiableAt_of_contDiffOn hU hu two_ne_zero hx
  have hj : ClampedConeStatement.jac (fun α y => u y α) x =
      WithLp.toLp 2 fun ι : Fin 2 × Fin 3 =>
        (Matrix.of fun α i => fderiv ℝ u x (e i) α) ι.2 ι.1 := by
    unfold ClampedConeStatement.jac
    congr 1; funext ι; exact pd_component hd ι.2 ι.1
  rw [hj, ← sInf_O23]
  simp only [ClampedConeStatement.hessSq, pd_pd_component hU hu hx]
  rfl

theorem continuousOn_plateDens {u : ℝ² → ℝ³} {U : Set ℝ²} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (h : ℝ) : ContinuousOn (plateDens h u) U := by
  have hc : ContinuousOn (fun x => ClampedConeStatement.distO23
        (ClampedConeStatement.jac (fun α y => u y α) x) ^ 2 +
      h ^ 2 * ∑ α, ClampedConeStatement.hessSq (fun y => u y α) x) U := by
    have hpd : ∀ α i, ContinuousOn (ClampedConeStatement.pd i (fun y => u y α)) U := fun α i =>
      continuousOn_pd hU ((contDiffOn_component hu α).of_le (by norm_num)) i
    have hH : ContinuousOn (fun x => ∑ α, ClampedConeStatement.hessSq (fun y => u y α) x) U := by
      refine continuousOn_finsetSum _ fun α _ => ?_
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      exact (continuousOn_pd hU (contDiffOn_pd hU (contDiffOn_component hu α) j) i).pow 2
    refine (((continuous_infDist_pt _).comp_continuousOn ?_).pow 2).add (continuousOn_const.mul hH)
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun ι => hpd ι.2 ι.1)
  exact hc.congr fun x hx => plateDens_eq hU hu hx h

/-! ### The bounds -/

section Bounds

variable {Γ : ℝ → ℝ³} (hΓ : ContDiff ℝ 2 Γ) (hper : ∀ θ, Γ (θ + 2 * π) = Γ θ)
include hΓ hper

/-- A clamped competitor has the derivative of the cone on `∂B₁`. -/
theorem fderiv_eq_of_clamped {u : ℝ² → ℝ³} (hbc : ∀ θ : ℝ, u !₂[cos θ, sin θ] = Γ θ ∧
    fderiv ℝ u !₂[cos θ, sin θ] !₂[cos θ, sin θ] = Γ θ ∧
    fderiv ℝ u !₂[cos θ, sin θ] !₂[-sin θ, cos θ] = deriv Γ θ) (θ : ℝ) :
    fderiv ℝ u (er θ) = fderiv ℝ (cone Γ) (er θ) := by
  obtain ⟨_, h1, h2⟩ := hbc θ
  rw [← er_eq] at h1 h2
  rw [← eθ_eq] at h2
  exact clm_eq_of_er_eθ (by rw [h1, fderiv_ucone_er hΓ hper])
    (by rw [h2, fderiv_ucone_eθ hΓ hper])

/-- **Lower bound** for clamped `C²` competitors, from `PlateLowerBoundSobolev`. -/
theorem plate_lower (hS : ∀ θ, ‖Γ θ‖ = 1) (hsp : ∀ θ, ‖deriv Γ θ‖ = 1)
    (hgc : ¬ ∃ a b : ℝ³, ∀ θ, Γ θ = cos θ • a + sin θ • b) :
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ u : ℝ² → ℝ³, IsClampedPlate Γ u →
      c * h ^ 2 * log (1 / h) ≤ plateEnergy h u := by
  obtain ⟨c, hc, H⟩ := ClampedConeStatement.plateLowerBoundSobolev_proof (ucC Γ)
    (ucC_smooth hΓ hper) ucC_homog (ucC_isom hΓ hper hS hsp) (ucC_nonflat hΓ hper hgc)
  refine ⟨c, hc, fun h hh h1 u ⟨⟨U, hUo, hBU, hu⟩, hbc⟩ => ?_⟩
  set ρ : ℝ² → ℝ := fun x => ‖x‖
  have hρ : Continuous ρ := continuous_norm
  have hSU : {x | ρ x ≤ 1} ∩ univ ⊆ U := fun x hx => hBU (mem_closedBall_zero_iff.2 hx.1)
  have hSV : {x | 1 ≤ ρ x} ∩ univ ⊆ ({0}ᶜ : Set ℝ²) := fun x hx (h0 : x = 0) => by
    have := hx.1; simp only [mem_ofPred_eq, ρ, h0, norm_zero] at this; linarith
  have hcirc : ∀ x : ℝ², ρ x = 1 → x = er (Complex.arg (toC x)) := fun x hx =>
    eq_er_of_norm_eq_one hx
  -- `u = u_c` and `Du = Du_c` on `∂B₁`
  have h0 : ∀ α, ∀ x ∈ (univ : Set ℝ²), ρ x = 1 → u x α = ucC Γ α x := fun α x _ hx => by
    rw [hcirc x hx, ucC_eq]
    set θ := Complex.arg (toC x)
    change u (er θ) α = cone Γ (er θ) α
    rw [cone_er hper, ← (hbc θ).1, er_eq]
  have hDu : ∀ x : ℝ², ρ x = 1 → fderiv ℝ u x = fderiv ℝ (cone Γ) x := fun x hx => by
    rw [hcirc x hx]; exact fderiv_eq_of_clamped hΓ hper hbc _
  have hdu : ∀ x ∈ U, DifferentiableAt ℝ u x := fun x hx =>
    differentiableAt_of_contDiffOn hUo hu two_ne_zero hx
  have hdc : ∀ x ∈ ({0}ᶜ : Set ℝ²), DifferentiableAt ℝ (cone Γ) x := fun x hx =>
    differentiableAt_cone (contDiff_one_of_two hΓ) hper hx
  have h1' : ∀ α i, ∀ x ∈ (univ : Set ℝ²), ρ x = 1 →
      ClampedConeStatement.pd i (fun y => u y α) x = ClampedConeStatement.pd i (ucC Γ α) x :=
    fun α i x _ hx => by
      have hx0 : x ≠ 0 := by rintro rfl; simp [ρ] at hx
      rw [pd_component (hdu x (hSU ⟨hx.le, trivial⟩)), ucC_eq, pd_component (hdc x hx0), hDu x hx]
  -- regularity of the pieces
  have hu1 : ∀ α, ContDiffOn ℝ 1 (fun y => u y α) U := fun α =>
    (contDiffOn_component hu α).of_le (by norm_num)
  have hc1 : ∀ α, ContDiffOn ℝ 1 (ucC Γ α) {0}ᶜ := fun α =>
    (ucC_smooth hΓ hper α).of_le (by norm_num)
  have hu2 : ∀ α i, ContDiffOn ℝ 1 (ClampedConeStatement.pd i (fun y => u y α)) U :=
    fun α i => contDiffOn_pd hUo (contDiffOn_component hu α) i
  have hc2 : ∀ α i, ContDiffOn ℝ 1 (ClampedConeStatement.pd i (ucC Γ α)) {0}ᶜ :=
    fun α i => contDiffOn_pd isOpen_compl_singleton (ucC_smooth hΓ hper α) i
  -- the glued Sobolev competitor
  set ug : Fin 3 → ℝ² → ℝ := fun α => glue ρ (fun y => u y α) (ucC Γ α)
  set G : Fin 3 → Fin 2 → ℝ² → ℝ := fun α i =>
    glue ρ (ClampedConeStatement.pd i (fun y => u y α)) (ClampedConeStatement.pd i (ucC Γ α))
  set Hs : Fin 3 → Fin 2 → Fin 2 → ℝ² → ℝ := fun α i j =>
    glue ρ (ClampedConeStatement.pd j (ClampedConeStatement.pd i (fun y => u y α)))
      (ClampedConeStatement.pd j (ClampedConeStatement.pd i (ucC Γ α)))
  have hG : ∀ α i, ClampedConeStatement.HasWeakPartialDeriv i (G α i) (ug α) univ :=
    fun α i => hasWeakPartialDeriv_glue isOpen_univ convex_univ hρ convex_norm_le_one
      volume_norm_eq_one hUo isOpen_compl_singleton hSU hSV (hu1 α) (hc1 α) (h0 α) i
  have hH : ∀ α i j, ClampedConeStatement.HasWeakPartialDeriv j (Hs α i j) (G α i) univ :=
    fun α i j => hasWeakPartialDeriv_glue isOpen_univ convex_univ hρ convex_norm_le_one
      volume_norm_eq_one hUo isOpen_compl_singleton hSU hSV (hu2 α i) (hc2 α i) (h1' α i) j
  have hL2 : ∀ {f₁ f₂ : ℝ² → ℝ}, ContinuousOn f₁ U → ContinuousOn f₂ {0}ᶜ →
      ClampedConeStatement.IsL2Loc (glue ρ f₁ f₂) := fun h₁ h₂ K hK =>
    memLp_glue hK hρ (h₁.mono fun x hx => hSU ⟨hx.1, trivial⟩)
      (h₂.mono fun x hx => hSV ⟨hx.1, trivial⟩) 2
  have hout : ∀ α, ∀ᵐ x : ℝ², 1 ≤ ‖x‖ → ug α x = ucC Γ α x := fun α =>
    Eventually.of_forall fun x hx => by
      rcases eq_or_lt_of_le hx with hx1 | hx1
      · rw [show ug α x = u x α from glue_of_le (show ρ x ≤ 1 from hx1.ge)]
        exact h0 α x trivial hx1.symm
      · exact glue_of_lt hx1
  have key := H h hh h1 ug G Hs hG hH (fun α => hL2 (hu1 α).continuousOn (hc1 α).continuousOn)
    (fun α i => hL2 (hu2 α i).continuousOn (hc2 α i).continuousOn)
    (fun α i j => hL2 (continuousOn_pd hUo (hu2 α i) j)
      (continuousOn_pd isOpen_compl_singleton (hc2 α i) j)) hout
  -- the energy of the glued competitor
  have hE : ClampedConeStatement.plateEnergyW h G Hs = ENNReal.ofReal (plateEnergy h u) := by
    rw [plateEnergy_eq, ofReal_integral_ball hBU (continuousOn_plateDens hUo hu h)
      fun x _ => plateDens_nonneg h u x]
    unfold ClampedConeStatement.plateEnergyW
    refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hx1 : ρ x ≤ 1 := (mem_ball_zero_iff.1 hx).le
    rw [plateDens_eq hUo hu (hBU (ball_subset_closedBall hx)) h]
    congr 2
    · congr 2
      unfold ClampedConeStatement.jac
      congr 1; funext ι; exact glue_of_le hx1
    · congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      unfold ClampedConeStatement.hessSq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Hs α j i x = _ from glue_of_le hx1]
  rw [hE] at key
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae
    (ae_restrict_of_forall_mem measurableSet_ball fun x _ => plateDens_nonneg h u x))).1 key

/-- **Upper bound**, from `PlateUpperBound`: the competitor equals the cone outside `B₁`, so it
is clamped. -/
theorem plate_upper (hS : ∀ θ, ‖Γ θ‖ = 1) (hsp : ∀ θ, ‖deriv Γ θ‖ = 1) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ u : ℝ² → ℝ³, IsClampedPlate Γ u ∧
      plateEnergy h u ≤
        (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) * h ^ 2 * log (1 / h) + C * h ^ 2 := by
  obtain ⟨K, H⟩ := ClampedConeStatement.plateUpperBound_proof (ucC Γ) (ucC_smooth hΓ hper)
    ucC_homog (ucC_isom hΓ hper hS hsp)
  refine ⟨max K 0, fun h hh h1 => ?_⟩
  obtain ⟨u', hu', hue, hE⟩ := H h hh h1
  set u : ℝ² → ℝ³ := fun x => WithLp.toLp 2 fun α => u' α x
  have hu : ContDiff ℝ 2 u := contDiff_euclidean.2 hu'
  have hout : ∀ y : ℝ², 1 ≤ ‖y‖ → u y = cone Γ y := fun y hy => by
    ext α; exact hue α y hy
  have hDu : ∀ θ, fderiv ℝ u (er θ) = fderiv ℝ (cone Γ) (er θ) := fun θ =>
    fderiv_eq_of_eqOn_outside (norm_er θ) (hu.differentiable (by norm_num) _)
      (differentiableAt_cone (contDiff_one_of_two hΓ) hper (er_ne_zero θ)) hout
  refine ⟨u, ⟨⟨univ, isOpen_univ, subset_univ _, hu.contDiffOn⟩, fun θ => ?_⟩, ?_⟩
  · rw [← er_eq, ← eθ_eq, hDu, fderiv_ucone_er hΓ hper, fderiv_ucone_eθ hΓ hper,
      hout _ (norm_er θ).ge, cone_er hper]
    exact ⟨rfl, rfl, rfl⟩
  · have hκ0 : 0 ≤ ∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
    have hlog : 0 ≤ log (1 / h) := log_nonneg (by rw [le_div_iff₀ hh]; linarith)
    have hR : 0 ≤ (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) * h ^ 2 * log (1 / h) +
        max K 0 * h ^ 2 := by positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hR, plateEnergy_eq,
      ofReal_integral_ball (subset_univ _) (continuousOn_plateDens isOpen_univ hu.contDiffOn h)
        fun x _ => plateDens_nonneg h u x]
    have hEq : ClampedConeStatement.plateEnergy h u' =
        ∫⁻ x in ball (0 : ℝ²) 1, ENNReal.ofReal (plateDens h u x) := by
      unfold ClampedConeStatement.plateEnergy
      refine setLIntegral_congr_fun measurableSet_ball fun x _ => ?_
      rw [plateDens_eq isOpen_univ hu.contDiffOn (mem_univ x) h]
    rw [← hEq]
    refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [kappaPlate_ucC hΓ hper]
    gcongr
    exact le_max_left _ _

end Bounds

end ClampedConeSmooth
