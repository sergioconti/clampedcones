/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Smooth.Plate

/-!
# `FvKScaling` from `FvKLowerBoundSobolev` and `FvKUpperBound`

The FvK cone is `f_c = cone φ` and `w_c = cone W` with `W = -φ²/2 e_r + β e_θ`, i.e.
`f_c(r e_r) = r φ`, `w_c(r e_r) = r (-φ²/2 e_r + β e_θ)`. On the ray through `e_r(θ)`,
`Df_c = φ e_r + φ' e_θ` and `Dw_c = W ⊗ e_r + W' ⊗ e_θ` with
`W' = (-φφ' - β) e_r + (β' - φ²/2) e_θ`; the strain vanishes iff `β' = (φ² - φ'²)/2`
(`strain_fcC_wcC`). As for plates, `D²f_c(e_r)(w, v) = (w · e_θ)(v · e_θ)(φ + φ'')`
(non-flatness, `κ = ∫ (φ + φ'')²`), clamped competitors are glued to the cone, and the
competitor of the upper bound is clamped.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Real MeasureTheory Metric Set Filter Topology
open scoped Matrix ENNReal

noncomputable section

namespace ClampedConeSmooth

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The profile `W = -φ²/2 e_r + β e_θ` of the in-plane displacement of the FvK cone. -/
def fvkW (φ β : ℝ → ℝ) (θ : ℝ) : ℝ² := (-φ θ ^ 2 / 2) • er θ + β θ • eθ θ

/-- Its derivative, `W' = (-φφ' - β) e_r + (β' - φ²/2) e_θ`, with `β' = (φ² - φ'²)/2`. -/
def fvkW' (φ β : ℝ → ℝ) (θ : ℝ) : ℝ² :=
  (-(φ θ * deriv φ θ) - β θ) • er θ + (-(deriv φ θ ^ 2) / 2) • eθ θ

/-- The components of the in-plane displacement `w_c = cone W` of the FvK cone. -/
def wcC (φ β : ℝ → ℝ) : Fin 2 → ℝ² → ℝ := fun j x => cone (fvkW φ β) x j

theorem wcC_eq (φ β : ℝ → ℝ) (j : Fin 2) : wcC φ β j = fun x => cone (fvkW φ β) x j := rfl

section Cone

variable {φ β : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφp : ∀ θ, φ (θ + 2 * π) = φ θ)
  (hβp : ∀ θ, β (θ + 2 * π) = β θ) (hβ : ∀ θ, HasDerivAt β ((φ θ ^ 2 - deriv φ θ ^ 2) / 2) θ)

include hφ hβ in
theorem hasDerivAt_fvkW (θ : ℝ) : HasDerivAt (fvkW φ β) (fvkW' φ β θ) θ := by
  have h1 : HasDerivAt (fun t => -φ t ^ 2 / 2) (-(φ θ * deriv φ θ)) θ := by
    have := (((hasDerivAt_of_contDiff hφ θ).pow 2).neg).div_const 2
    convert this using 1; push_cast; ring
  have := (h1.smul (hasDerivAt_er θ)).add ((hβ θ).smul (hasDerivAt_eθ θ))
  refine this.congr_deriv ?_
  simp only [fvkW', smul_neg]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

include hφp hβp in
theorem fvkW_periodic (θ : ℝ) : fvkW φ β (θ + 2 * π) = fvkW φ β θ := by
  simp only [fvkW, er, eθ, hφp, hβp, cos_add_two_pi, sin_add_two_pi]

include hφ hβ in
theorem contDiff_β : ContDiff ℝ 1 β := by
  refine contDiff_one_iff_deriv.2 ⟨fun θ => (hβ θ).differentiableAt, ?_⟩
  have e : deriv β = fun θ => (φ θ ^ 2 - deriv φ θ ^ 2) / 2 := funext fun θ => (hβ θ).deriv
  rw [e]
  have hd : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  exact ((hφ.continuous.pow 2).sub (hd.pow 2)).div_const 2

include hφ hβ in
theorem contDiff_fvkW : ContDiff ℝ 1 (fvkW φ β) :=
  ((((hφ.of_le (by norm_num)).pow 2).neg.div_const 2).smul contDiff_er).add
    ((contDiff_β hφ hβ).smul contDiff_eθ)

include hφ hφp hβp hβ in
theorem wcC_smooth (j : Fin 2) : ContDiffOn ℝ 1 (wcC φ β j) {0}ᶜ :=
  contDiffOn_component (contDiffOn_cone (contDiff_fvkW hφ hβ) (fvkW_periodic hφp hβp)) j

theorem fcC_homog : ClampedConeStatement.IsOneHomogeneous (cone φ) :=
  fun t ht x => by rw [cone_smul φ ht x, smul_eq_mul]

theorem wcC_homog (j : Fin 2) : ClampedConeStatement.IsOneHomogeneous (wcC φ β j) :=
  fun t ht x => by simp [wcC, cone_smul _ ht x]

include hφ hφp hβp hβ in
/-- **The FvK cone has no strain** off the origin. -/
theorem strain_fcC_wcC (x : ℝ²) (hx : x ≠ 0) (i j : Fin 2) :
    ClampedConeStatement.strain (wcC φ β) (cone φ) i j x = 0 := by
  obtain ⟨r, θ, hr, rfl⟩ := exists_polar hx
  have hW := contDiff_fvkW hφ hβ
  have hWp := fvkW_periodic hφp hβp
  have hdW := differentiableAt_cone hW hWp hx
  unfold ClampedConeStatement.strain
  simp only [wcC_eq, pd_component hdW]
  unfold ClampedConeStatement.pd
  rw [fderiv_cone hW hWp (hasDerivAt_fvkW hφ hβ) hr, fderiv_cone hW hWp (hasDerivAt_fvkW hφ hβ) hr,
    fderiv_cone (hφ.of_le (by norm_num)) hφp (hasDerivAt_of_contDiff hφ) hr,
    fderiv_cone (hφ.of_le (by norm_num)) hφp (hasDerivAt_of_contDiff hφ) hr]
  simp only [fvkW, fvkW', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [e] <;> ring

include hφ hφp in
/-- The Hessian of `f_c` on the unit circle. -/
theorem pd_pd_fcC (θ : ℝ) (i j : Fin 2) :
    ClampedConeStatement.pd i (ClampedConeStatement.pd j (cone φ)) (er θ) =
      ((-(e i 0) * sin θ + e i 1 * cos θ) * (-(e j 0) * sin θ + e j 1 * cos θ)) *
        (φ θ + deriv (deriv φ) θ) := by
  rw [pd_pd_scalar isOpen_compl_singleton (contDiffOn_cone hφ hφp)
    (show er θ ∈ ({0}ᶜ : Set ℝ²) from er_ne_zero' θ)]
  have h2 := fderiv_fderiv_cone hφ hφp (hasDerivAt_of_contDiff hφ)
    (hasDerivAt_deriv_of_contDiff hφ) one_pos θ (e i) (e j)
  rw [one_smul] at h2
  rw [h2, div_one, smul_eq_mul]

include hφ hφp in
theorem hessSq_fcC (θ : ℝ) :
    ClampedConeStatement.hessSq (cone φ) (ClampedConeStatement.circ θ) =
      (φ θ + deriv (deriv φ) θ) ^ 2 := by
  rw [circ_eq_er]
  simp only [ClampedConeStatement.hessSq, pd_pd_fcC hφ hφp, Fin.sum_univ_two]
  simp only [e, PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  have hsc := sin_sq_add_cos_sq θ
  set V := φ θ + deriv (deriv φ) θ
  linear_combination (V ^ 2 * (sin θ ^ 2 + cos θ ^ 2 + 1)) * hsc

include hφ hφp in
theorem fcC_nonflat (hnl : ¬ ∃ a b : ℝ, ∀ θ, φ θ = a * cos θ + b * sin θ) :
    ∃ x : ℝ², x ≠ 0 ∧ ∃ i j,
      ClampedConeStatement.pd i (ClampedConeStatement.pd j (cone φ)) x ≠ 0 := by
  obtain ⟨θ, hθ⟩ := exists_add_ne_zero (hasDerivAt_of_contDiff hφ)
    (hasDerivAt_deriv_of_contDiff hφ) fun ⟨a, b, h⟩ =>
      hnl ⟨a, b, fun t => by rw [h t, smul_eq_mul, smul_eq_mul]; ring⟩
  refine ⟨er θ, er_ne_zero' θ, ?_⟩
  rcases ne_or_eq (sin θ) 0 with hs | hs
  · refine ⟨0, 0, ?_⟩
    rw [pd_pd_fcC hφ hφp]
    have h0 : (-(e (0 : Fin 2) 0) * sin θ + e (0 : Fin 2) 1 * cos θ) = -sin θ := by simp [e]
    rw [h0]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hs) (neg_ne_zero.2 hs)) hθ
  · have hc : cos θ ≠ 0 := by
      intro hc; have := sin_sq_add_cos_sq θ; rw [hs, hc] at this; norm_num at this
    refine ⟨1, 1, ?_⟩
    rw [pd_pd_fcC hφ hφp]
    have h1 : (-(e (1 : Fin 2) 0) * sin θ + e (1 : Fin 2) 1 * cos θ) = cos θ := by simp [e]
    rw [h1]
    exact mul_ne_zero (mul_ne_zero hc hc) hθ

include hφ hφp in
theorem kappaFvK_fcC :
    ClampedConeStatement.kappaFvK (cone φ) = ∫ θ in 0..2 * π, (φ θ + deriv (deriv φ) θ) ^ 2 := by
  unfold ClampedConeStatement.kappaFvK
  simp only [hessSq_fcC hφ hφp]
  have hp : Function.Periodic (fun θ => (φ θ + deriv (deriv φ) θ) ^ 2) (2 * π) := fun θ => by
    simp only [periodic_deriv (periodic_deriv hφp), hφp]
  have := hp.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  exact this

end Cone

/-! ### The energy -/

/-- The integrand of `fvkEnergy`. -/
def fvkDens (h : ℝ) (w : ℝ² → ℝ²) (f : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  ∑ i, ∑ j, ((fderiv ℝ w x (e i) j + fderiv ℝ w x (e j) i) / 2 +
      fderiv ℝ f x (e i) * fderiv ℝ f x (e j) / 2) ^ 2 +
    h ^ 2 * ∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) x (e i) (e j) ^ 2

theorem fvkEnergy_eq (h : ℝ) (w : ℝ² → ℝ²) (f : ℝ² → ℝ) :
    fvkEnergy h w f = ∫ x in ball (0 : ℝ²) 1, fvkDens h w f x := rfl

theorem fvkDens_nonneg (h : ℝ) (w : ℝ² → ℝ²) (f : ℝ² → ℝ) (x : ℝ²) : 0 ≤ fvkDens h w f x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _))

theorem fvkDens_eq {w : ℝ² → ℝ²} {f : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 1 w U) (hf : ContDiffOn ℝ 2 f U) {x : ℝ²} (hx : x ∈ U) (h : ℝ) :
    fvkDens h w f x = ∑ i, ∑ j, ClampedConeStatement.strain (fun j y => w y j) f i j x ^ 2 +
      h ^ 2 * ClampedConeStatement.hessSq f x := by
  have hd := differentiableAt_of_contDiffOn hU hw one_ne_zero hx
  unfold fvkDens ClampedConeStatement.strain ClampedConeStatement.hessSq
  simp only [pd_component hd, pd_pd_scalar hU hf hx]
  rfl

theorem continuousOn_fvkDens {w : ℝ² → ℝ²} {f : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hw : ContDiffOn ℝ 1 w U) (hf : ContDiffOn ℝ 2 f U) (h : ℝ) :
    ContinuousOn (fvkDens h w f) U := by
  have hc : ContinuousOn (fun x => ∑ i, ∑ j,
      ClampedConeStatement.strain (fun j y => w y j) f i j x ^ 2 +
      h ^ 2 * ClampedConeStatement.hessSq f x) U := by
    have hpw : ∀ j i, ContinuousOn (ClampedConeStatement.pd i (fun y => w y j)) U := fun j i =>
      continuousOn_pd hU (contDiffOn_component hw j) i
    have hpf : ∀ i, ContinuousOn (ClampedConeStatement.pd i f) U := fun i =>
      continuousOn_pd hU (hf.of_le (by norm_num)) i
    have hS : ContinuousOn (fun x => ∑ i, ∑ j,
        ClampedConeStatement.strain (fun j y => w y j) f i j x ^ 2) U := by
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      unfold ClampedConeStatement.strain
      exact ((((hpw j i).add (hpw i j)).div_const 2).add
        (((hpf i).mul (hpf j)).div_const 2)).pow 2
    have hH : ContinuousOn (fun x => ClampedConeStatement.hessSq f x) U := by
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      exact (continuousOn_pd hU (contDiffOn_pd hU hf j) i).pow 2
    exact hS.add (continuousOn_const.mul hH)
  exact hc.congr fun x hx => fvkDens_eq hU hw hf hx h

/-! ### The bounds -/

section Bounds

variable {φ β : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφp : ∀ θ, φ (θ + 2 * π) = φ θ)
  (hβp : ∀ θ, β (θ + 2 * π) = β θ) (hβ : ∀ θ, HasDerivAt β ((φ θ ^ 2 - deriv φ θ ^ 2) / 2) θ)
include hφ hφp hβp hβ

/-- **Lower bound** for clamped competitors, from `FvKLowerBoundSobolev`. -/
theorem fvk_lower (hnl : ¬ ∃ a b : ℝ, ∀ θ, φ θ = a * cos θ + b * sin θ) :
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (w : ℝ² → ℝ²) (f : ℝ² → ℝ), IsClampedFvK φ β w f →
      c * h ^ 2 * log (1 / h) ≤ fvkEnergy h w f := by
  have hW := contDiff_fvkW hφ hβ
  have hWp := fvkW_periodic hφp hβp
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  obtain ⟨c, hc, H⟩ := ClampedConeStatement.fvkLowerBoundSobolev_proof (cone φ) (wcC φ β)
    (contDiffOn_cone hφ hφp) (wcC_smooth hφ hφp hβp hβ) fcC_homog wcC_homog
    (strain_fcC_wcC hφ hφp hβp hβ) (fcC_nonflat hφ hφp hnl)
  refine ⟨c, hc, fun h hh h1 w f ⟨⟨U, hUo, hBU, hf, hw⟩, hbc⟩ => ?_⟩
  set ρ : ℝ² → ℝ := fun x => ‖x‖
  have hρ : Continuous ρ := continuous_norm
  have hSU : {x | ρ x ≤ 1} ∩ univ ⊆ U := fun x hx => hBU (mem_closedBall_zero_iff.2 hx.1)
  have hSV : {x | 1 ≤ ρ x} ∩ univ ⊆ ({0}ᶜ : Set ℝ²) := fun x hx (h0 : x = 0) => by
    have := hx.1; simp only [mem_ofPred_eq, ρ, h0, norm_zero] at this; linarith
  have hcirc : ∀ x : ℝ², ρ x = 1 → x = er (Complex.arg (toC x)) := fun x hx =>
    eq_er_of_norm_eq_one hx
  -- boundary values
  have hwb : ∀ j, ∀ x ∈ (univ : Set ℝ²), ρ x = 1 → w x j = wcC φ β j x := fun j x _ hx => by
    rw [hcirc x hx, wcC_eq]
    set θ := Complex.arg (toC x)
    change w (er θ) j = cone (fvkW φ β) (er θ) j
    rw [cone_er hWp, er_eq, (hbc θ).2.2.2, ← er_eq, ← eθ_eq]
    rfl
  have hfb : ∀ x ∈ (univ : Set ℝ²), ρ x = 1 → f x = cone φ x := fun x _ hx => by
    rw [hcirc x hx]
    set θ := Complex.arg (toC x)
    rw [cone_er hφp, er_eq, (hbc θ).1]
  have hDf : ∀ x : ℝ², ρ x = 1 → fderiv ℝ f x = fderiv ℝ (cone φ) x := fun x hx => by
    rw [hcirc x hx]
    set θ := Complex.arg (toC x)
    obtain ⟨_, h1, h2, _⟩ := hbc θ
    rw [← er_eq] at h1 h2
    rw [← eθ_eq] at h2
    exact clm_eq_of_er_eθ
      (by rw [h1, fderiv_cone_er_er hφ1 hφp (hasDerivAt_of_contDiff hφ)])
      (by rw [h2, fderiv_cone_er_eθ hφ1 hφp (hasDerivAt_of_contDiff hφ)])
  have hpfb : ∀ i, ∀ x ∈ (univ : Set ℝ²), ρ x = 1 →
      ClampedConeStatement.pd i f x = ClampedConeStatement.pd i (cone φ) x := fun i x _ hx => by
    unfold ClampedConeStatement.pd; rw [hDf x hx]
  -- regularity of the pieces
  have hw1 : ∀ j, ContDiffOn ℝ 1 (fun y => w y j) U := fun j => contDiffOn_component hw j
  have hwc1 : ∀ j, ContDiffOn ℝ 1 (wcC φ β j) {0}ᶜ := wcC_smooth hφ hφp hβp hβ
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by norm_num)
  have hfc : ContDiffOn ℝ 2 (cone φ) {0}ᶜ := contDiffOn_cone hφ hφp
  have hf2 : ∀ i, ContDiffOn ℝ 1 (ClampedConeStatement.pd i f) U := fun i => contDiffOn_pd hUo hf i
  have hfc2 : ∀ i, ContDiffOn ℝ 1 (ClampedConeStatement.pd i (cone φ)) {0}ᶜ := fun i =>
    contDiffOn_pd isOpen_compl_singleton hfc i
  -- the glued Sobolev competitor
  set wg : Fin 2 → ℝ² → ℝ := fun j => glue ρ (fun y => w y j) (wcC φ β j)
  set Gw : Fin 2 → Fin 2 → ℝ² → ℝ := fun i j =>
    glue ρ (ClampedConeStatement.pd j (fun y => w y i)) (ClampedConeStatement.pd j (wcC φ β i))
  set fg : ℝ² → ℝ := glue ρ f (cone φ)
  set Gf : Fin 2 → ℝ² → ℝ := fun i =>
    glue ρ (ClampedConeStatement.pd i f) (ClampedConeStatement.pd i (cone φ))
  set Hf : Fin 2 → Fin 2 → ℝ² → ℝ := fun i j =>
    glue ρ (ClampedConeStatement.pd j (ClampedConeStatement.pd i f))
      (ClampedConeStatement.pd j (ClampedConeStatement.pd i (cone φ)))
  have hGw : ∀ i j, ClampedConeStatement.HasWeakPartialDeriv j (Gw i j) (wg i) univ :=
    fun i j => hasWeakPartialDeriv_glue isOpen_univ convex_univ hρ convex_norm_le_one
      volume_norm_eq_one hUo isOpen_compl_singleton hSU hSV (hw1 i) (hwc1 i) (hwb i) j
  have hGf : ∀ i, ClampedConeStatement.HasWeakPartialDeriv i (Gf i) fg univ :=
    fun i => hasWeakPartialDeriv_glue isOpen_univ convex_univ hρ convex_norm_le_one
      volume_norm_eq_one hUo isOpen_compl_singleton hSU hSV hf1 (hfc.of_le (by norm_num)) hfb i
  have hHf : ∀ i j, ClampedConeStatement.HasWeakPartialDeriv j (Hf i j) (Gf i) univ :=
    fun i j => hasWeakPartialDeriv_glue isOpen_univ convex_univ hρ convex_norm_le_one
      volume_norm_eq_one hUo isOpen_compl_singleton hSU hSV (hf2 i) (hfc2 i) (hpfb i) j
  have hL2 : ∀ {f₁ f₂ : ℝ² → ℝ}, ContinuousOn f₁ U → ContinuousOn f₂ {0}ᶜ →
      ClampedConeStatement.IsL2Loc (glue ρ f₁ f₂) := fun h₁ h₂ K hK =>
    memLp_glue hK hρ (h₁.mono fun x hx => hSU ⟨hx.1, trivial⟩)
      (h₂.mono fun x hx => hSV ⟨hx.1, trivial⟩) 2
  have hout : ∀ {f₁ f₂ : ℝ² → ℝ}, (∀ x ∈ (univ : Set ℝ²), ρ x = 1 → f₁ x = f₂ x) →
      ∀ᵐ x : ℝ², 1 ≤ ‖x‖ → glue ρ f₁ f₂ x = f₂ x := fun h12 =>
    Eventually.of_forall fun x hx => by
      rcases eq_or_lt_of_le hx with hx1 | hx1
      · rw [glue_of_le (show ρ x ≤ 1 from hx1.ge)]; exact h12 x trivial hx1.symm
      · exact glue_of_lt hx1
  have key := H h hh h1 wg Gw fg Gf Hf hGw hGf hHf
    (fun i => hL2 (hw1 i).continuousOn (hwc1 i).continuousOn)
    (fun i j => hL2 (continuousOn_pd hUo (hw1 i) j) (continuousOn_pd isOpen_compl_singleton
      (hwc1 i) j))
    (hL2 hf.continuousOn hfc.continuousOn)
    (fun i => hL2 (hf2 i).continuousOn (hfc2 i).continuousOn)
    (fun i j => hL2 (continuousOn_pd hUo (hf2 i) j)
      (continuousOn_pd isOpen_compl_singleton (hfc2 i) j))
    (fun i => hout (hwb i)) (hout hfb)
  have hE : ClampedConeStatement.fvkEnergyW h Gw Gf Hf = ENNReal.ofReal (fvkEnergy h w f) := by
    rw [fvkEnergy_eq, ofReal_integral_ball hBU (continuousOn_fvkDens hUo hw hf h)
      fun x _ => fvkDens_nonneg h w f x]
    unfold ClampedConeStatement.fvkEnergyW
    refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hx1 : ρ x ≤ 1 := (mem_ball_zero_iff.1 hx).le
    rw [fvkDens_eq hUo hw hf (hBU (ball_subset_closedBall hx)) h]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold ClampedConeStatement.strain
      rw [show Gw i j x = _ from glue_of_le hx1, show Gw j i x = _ from glue_of_le hx1,
        show Gf i x = _ from glue_of_le hx1, show Gf j x = _ from glue_of_le hx1, add_comm
          (ClampedConeStatement.pd j (fun y => w y i) x)]
    · congr 1
      unfold ClampedConeStatement.hessSq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Hf j i x = _ from glue_of_le hx1]
  rw [hE] at key
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae
    (ae_restrict_of_forall_mem measurableSet_ball fun x _ => fvkDens_nonneg h w f x))).1 key

/-- **Upper bound**, from `FvKUpperBound`. -/
theorem fvk_upper :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ (w : ℝ² → ℝ²) (f : ℝ² → ℝ), IsClampedFvK φ β w f ∧
      fvkEnergy h w f ≤
        (∫ θ in 0..2 * π, (φ θ + deriv (deriv φ) θ) ^ 2) * h ^ 2 * log (1 / h) + C * h ^ 2 := by
  have hW := contDiff_fvkW hφ hβ
  have hWp := fvkW_periodic hφp hβp
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  obtain ⟨P, K, H⟩ := ClampedConeStatement.fvkUpperBound_proof (cone φ) (wcC φ β)
    (contDiffOn_cone hφ hφp) (wcC_smooth hφ hφp hβp hβ) fcC_homog wcC_homog
    (strain_fcC_wcC hφ hφp hβp hβ)
  refine ⟨max K 0, fun h hh h1 => ?_⟩
  obtain ⟨w', f, hf, hw', hfe, hwe, -, hE⟩ := H h hh h1
  set w : ℝ² → ℝ² := fun x => WithLp.toLp 2 fun j => w' j x
  have hw : ContDiff ℝ 1 w := contDiff_euclidean.2 hw'
  have hDf : ∀ θ, fderiv ℝ f (er θ) = fderiv ℝ (cone φ) (er θ) := fun θ =>
    fderiv_eq_of_eqOn_outside (norm_er θ) (hf.differentiable (by norm_num) _)
      (differentiableAt_cone hφ1 hφp (er_ne_zero' θ)) hfe
  refine ⟨w, f, ⟨⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn, hw.contDiffOn⟩, fun θ => ?_⟩,
    ?_⟩
  · rw [← er_eq, ← eθ_eq, hDf, fderiv_cone_er_er hφ1 hφp (hasDerivAt_of_contDiff hφ),
      fderiv_cone_er_eθ hφ1 hφp (hasDerivAt_of_contDiff hφ), hfe _ (norm_er θ).ge, cone_er hφp]
    refine ⟨rfl, rfl, rfl, ?_⟩
    ext j
    rw [show w (er θ) j = w' j (er θ) from rfl, hwe j _ (norm_er θ).ge, wcC_eq]
    simp only [cone_er hWp, fvkW]
  · have hκ0 : 0 ≤ ∫ θ in 0..2 * π, (φ θ + deriv (deriv φ) θ) ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
    have hlog : 0 ≤ log (1 / h) := log_nonneg (by rw [le_div_iff₀ hh]; linarith)
    have hR : 0 ≤ (∫ θ in 0..2 * π, (φ θ + deriv (deriv φ) θ) ^ 2) * h ^ 2 * log (1 / h) +
        max K 0 * h ^ 2 := by positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hR, fvkEnergy_eq,
      ofReal_integral_ball (subset_univ _)
        (continuousOn_fvkDens isOpen_univ hw.contDiffOn hf.contDiffOn h)
        fun x _ => fvkDens_nonneg h w f x]
    have hEq : ClampedConeStatement.fvkEnergy h w' f =
        ∫⁻ x in ball (0 : ℝ²) 1, ENNReal.ofReal (fvkDens h w f x) := by
      unfold ClampedConeStatement.fvkEnergy
      refine setLIntegral_congr_fun measurableSet_ball fun x _ => ?_
      rw [fvkDens_eq isOpen_univ hw.contDiffOn hf.contDiffOn (mem_univ x) h]
    rw [← hEq]
    refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [kappaFvK_fcC hφ hφp]
    gcongr
    exact le_max_left _ _

end Bounds

end ClampedConeSmooth
