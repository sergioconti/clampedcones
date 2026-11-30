/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Lobe.FvKLoop
import ClampedCone.Basic.RegularizedCone
/-!
# Non-flat cones are not neutral ([CC] Lemma 5.2(i))

`γ(θ) = ∇f_c(e^{iθ})` has velocity `V(θ) = D²f_c(e^{iθ}) e_θ`, parallel to `e_θ` by the
`0`-homogeneity of `∇f_c`. Outside a countable set of parameters, two passages through the same
point have the same velocity (transversal double points and isolated zeros of
`γ(θ+π) - γ(θ)` are countable). If all line integrals of `b ∈ C^∞_c` along `γ` vanished, so would
`∫ 1_{γ(I)}(γ) v·γ'` for a short arc `I` around a point with `v = γ'(θ₀) ≠ 0`; but this integrand is
`≥ 0` a.e. and `> 0` on `I`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

theorem gradLoop_eq (C : FvKCone) : gradLoop C = fun θ => gradV (fcReg C) (circ θ) := by
  funext θ
  have h := fcReg_eventually C (x := circ θ) (by rw [norm_circ]; norm_num)
  simp only [gradLoop, gradient_eq_gradV, gradV, pd_congr h]

/-- `H_{ia}(θ) = ∂ᵢ∂ₐf_c(e^{iθ})`. -/
def hessC (C : FvKCone) (i a : Fin 2) (θ : ℝ) : ℝ := pd i (pd a (fcReg C)) (circ θ)

/-- The components of the velocity `V = H e_θ`. -/
def velC (C : FvKCone) (a : Fin 2) (θ : ℝ) : ℝ := -sin θ * hessC C 0 a θ + cos θ * hessC C 1 a θ

/-- The velocity of the gradient loop. -/
def loopV (C : FvKCone) (θ : ℝ) : E2 := velC C 0 θ • ev 0 + velC C 1 θ • ev 1

theorem hasDerivAt_gradLoop (C : FvKCone) (θ : ℝ) :
    HasDerivAt (gradLoop C) (loopV C θ) θ := by
  have hu := contDiff_fcReg C
  have hc := hasDerivAt_r_circ 1 θ
  simp only [one_smul] at hc
  have h := (hasFDerivAt_gradV hu (circ θ)).comp_hasDerivAt θ hc
  rw [gradLoop_eq]
  refine h.congr_deriv ?_
  ext i
  fin_cases i <;> simp [loopV, velC, hessC, pd]

theorem continuous_hessC (C : FvKCone) (i a : Fin 2) : Continuous (hessC C i a) :=
  (continuous_pd_of_C1 (contDiff_one_pd (contDiff_fcReg C) a) i).comp
    (by unfold circ; exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
          fun_prop))

theorem continuous_loopV (C : FvKCone) : Continuous (loopV C) := by
  have hv : ∀ a, Continuous (velC C a) := fun a =>
    ((continuous_sin.neg).mul (continuous_hessC C 0 a)).add
      (continuous_cos.mul (continuous_hessC C 1 a))
  exact ((hv 0).smul continuous_const).add ((hv 1).smul continuous_const)

theorem loopV_periodic (C : FvKCone) : Function.Periodic (loopV C) (2 * π) := fun θ => by
  simp only [loopV, velC, hessC, circ_periodic θ, sin_add_two_pi, cos_add_two_pi]

/-- `0`-homogeneity: `D²f_c(e^{iθ}) e_ρ = 0`. -/
theorem hessC_radial (C : FvKCone) (θ : ℝ) (a : Fin 2) :
    cos θ * hessC C 0 a θ + sin θ * hessC C 1 a θ = 0 := by
  set u := fcReg C
  have hu := contDiff_fcReg C
  set g : ℝ → ℝ := fun t => pd a u (t • circ θ)
  -- `g` is constant near `t = 1`
  have hconst : g =ᶠ[𝓝 1] fun _ => pd a u (circ θ) := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    have ht0 : 0 < t := by simp at ht; linarith
    have hn : 1 / 2 < ‖t • circ θ‖ := by rw [norm_smul_circ ht0.le]; exact ht
    have hn1 : 1 / 2 < ‖circ θ‖ := by rw [norm_circ]; norm_num
    simp only [g]
    rw [pd_congr (fcReg_eventually C hn), pd_congr (fcReg_eventually C hn1),
      pd_cone_homog C ht0 (circ_ne_zero θ)]
  have hd : HasDerivAt g (fderiv ℝ (pd a u) (circ θ) (circ θ)) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => t • circ θ) (circ θ) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (circ θ)
    have h2 := (((contDiff_one_pd hu a).differentiable one_ne_zero)
      ((1 : ℝ) • circ θ)).hasFDerivAt.comp_hasDerivAt 1 h1
    rw [one_smul] at h2
    exact h2
  have h0 : fderiv ℝ (pd a u) (circ θ) (circ θ) = 0 := by
    rw [← hd.deriv, hconst.deriv_eq]; simp
  have e := congrArg (fderiv ℝ (pd a u) (circ θ)) (circ_eq θ)
  rw [e, map_add, map_smul, map_smul] at h0
  simpa [hessC, pd] using h0

theorem hessC_symm (C : FvKCone) (θ : ℝ) : hessC C 1 0 θ = hessC C 0 1 θ := by
  simp only [hessC, pd_comm (contDiff_fcReg C) 1 0]

/-- `V(θ) · e_ρ(θ) = 0`, i.e. `V ∥ e_θ`. -/
theorem velC_radial (C : FvKCone) (θ : ℝ) : cos θ * velC C 0 θ + sin θ * velC C 1 θ = 0 := by
  have h0 := hessC_radial C θ 0
  have h1 := hessC_radial C θ 1
  have hs := hessC_symm C θ
  simp only [velC]
  linear_combination (-sin θ) * h0 + cos θ * h1 + (cos θ ^ 2 + sin θ ^ 2) * hs

/-! ### Non-flat cones have a non-constant gradient loop -/

/-- Every `x ≠ 0` is `|x| e^{iθ}`. -/
theorem exists_polar {x : E2} (hx : x ≠ 0) : ∃ θ : ℝ, x = ‖x‖ • circ θ := by
  set z : ℂ := ⟨x 0, x 1⟩
  have hn : ‖z‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [z, Fin.sum_univ_two]
  have hz : z ≠ 0 := by
    intro h
    apply hx
    have h0 : x 0 = 0 := by simpa [z] using congrArg Complex.re h
    have h1 : x 1 = 0 := by simpa [z] using congrArg Complex.im h
    ext i; fin_cases i <;> simp [h0, h1]
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  refine ⟨Complex.arg z, ?_⟩
  ext i
  fin_cases i
  · simp only [circ]
    simp [Complex.cos_arg hz, hn, z]; field_simp
  · simp only [circ]
    simp [Complex.sin_arg, hn, z]; field_simp

/-- `D²f_c` is homogeneous of degree `-1`. -/
theorem pd_pd_cone_homog (C : FvKCone) {t : ℝ} (ht : 0 < t) {x : E2} (hx : x ≠ 0) (i a : Fin 2) :
    pd i (pd a C.f) (t • x) = t⁻¹ * pd i (pd a C.f) x := by
  have hd : ∀ y : E2, y ≠ 0 → DifferentiableAt ℝ (pd a C.f) y := fun y hy =>
    ((contDiffOn_pd C.f_smooth a).differentiableOn one_ne_zero).differentiableAt
      (isOpen_compl_singleton.mem_nhds hy)
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  have e : (fun y => pd a C.f (t • y)) =ᶠ[𝓝 x] pd a C.f := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact pd_cone_homog C ht hy a
  have h1 : HasFDerivAt (fun y => pd a C.f (t • y))
      ((fderiv ℝ (pd a C.f) (t • x)).comp (t • ContinuousLinearMap.id ℝ E2)) x :=
    (hd _ htx).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
  have h2 := h1.congr_of_eventuallyEq e.symm
  have := congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
    (h2.unique (hd x hx).hasFDerivAt)
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at this
  change fderiv ℝ (pd a C.f) (t • x) (EuclideanSpace.single i 1) =
    t⁻¹ * fderiv ℝ (pd a C.f) x (EuclideanSpace.single i 1)
  rw [← this]; field_simp

/-- **Non-flat ⇒ the gradient loop moves**. -/
theorem exists_loopV_ne_zero (C : FvKCone) (hC : ¬ C.IsFlat) : ∃ θ, loopV C θ ≠ 0 := by
  by_contra h
  push Not at h
  apply hC
  intro x hx
  obtain ⟨θ, hθ⟩ := exists_polar hx
  have hv : ∀ a, velC C a θ = 0 := fun a => by
    have := congrArg (fun v : E2 => v a) (h θ)
    fin_cases a <;> simpa [loopV] using this
  have hH : ∀ i a, hessC C i a θ = 0 := by
    intro i a
    have h1 := hessC_radial C θ a
    have h2 := hv a
    simp only [velC] at h2
    have hc := cos_sq_add_sin_sq θ
    have e0 : hessC C 0 a θ = cos θ * (cos θ * hessC C 0 a θ + sin θ * hessC C 1 a θ) -
        sin θ * (-sin θ * hessC C 0 a θ + cos θ * hessC C 1 a θ) := by
      linear_combination -(hessC C 0 a θ) * hc
    have e1 : hessC C 1 a θ = sin θ * (cos θ * hessC C 0 a θ + sin θ * hessC C 1 a θ) +
        cos θ * (-sin θ * hessC C 0 a θ + cos θ * hessC C 1 a θ) := by
      linear_combination -(hessC C 1 a θ) * hc
    rw [h1, h2] at e0 e1
    fin_cases i
    · simpa using e0
    · simpa using e1
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hcone : ∀ i a, pd i (pd a C.f) x = 0 := fun i a => by
    rw [hθ, pd_pd_cone_homog C hr (circ_ne_zero θ)]
    have := hH i a
    simp only [hessC] at this
    rw [pd_pd_congr (fcReg_eventually C (x := circ θ) (by rw [norm_circ]; norm_num))] at this
    rw [this, mul_zero]
  simp [hessSq, hcone]

/-! ### Isolated points -/

/-- The isolated points of `S`. -/
def isoPts {X : Type*} [TopologicalSpace X] (S : Set X) : Set X :=
  {x | x ∈ S ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∈ S → y = x}

/-- In a second countable space, a set has countably many isolated points. -/
theorem isoPts_countable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (S : Set X) : (isoPts S).Countable := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  have hW : ∀ x ∈ isoPts S, ∃ W ∈ B, x ∈ W ∧ ∀ y ∈ W, y ∈ S → y = x := fun x hx => by
    obtain ⟨-, U, hU, hUS⟩ := hx
    obtain ⟨W, hWB, hxW, hWU⟩ := hB.mem_nhds_iff.1 hU
    exact ⟨W, hWB, hxW, fun y hy hyS => hUS y (hWU hy) hyS⟩
  choose! W hWB hxW hWS using hW
  refine Set.MapsTo.countable_of_injOn (f := W) (fun x hx => hWB x hx) (fun x hx y hy hxy => ?_) hBc
  have := hWS x hx y (hxy ▸ hxW y hy) hy.1
  exact this.symm

/-- A zero with a lower-bounded derivative is isolated. -/
theorem isolated_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X → E2}
    {L : X →L[ℝ] E2} {x₀ : X} (hF : HasFDerivAt F L x₀) (h0 : F x₀ = 0) {c : ℝ} (hc : 0 < c)
    (hL : ∀ h, c * ‖h‖ ≤ ‖L h‖) : ∃ U ∈ 𝓝 x₀, ∀ y ∈ U, F y = 0 → y = x₀ := by
  have ho := hF.isLittleO.def (half_pos hc)
  refine ⟨_, ho, fun y hy hFy => ?_⟩
  simp only [mem_ofPred_eq, hFy, h0, sub_zero, zero_sub, norm_neg] at hy
  have := hL (y - x₀)
  have hn : ‖y - x₀‖ = 0 := by nlinarith [norm_nonneg (y - x₀)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hn)

theorem abs_apply_le_norm (p : E2) (i : Fin 2) : |p i| ≤ ‖p‖ := by
  rw [EuclideanSpace.norm_eq]
  calc |p i| = √((p i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(∑ j, ‖p j‖ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have := Finset.single_le_sum (f := fun j => ‖p j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
      simpa [Real.norm_eq_abs, sq_abs] using this

/-- `det(p, w) = p₀w₁ - p₁w₀`. -/
def det2 (p w : E2) : ℝ := p 0 * w 1 - p 1 * w 0

theorem abs_det2_le (p w : E2) : |det2 p w| ≤ 2 * ‖p‖ * ‖w‖ := by
  unfold det2
  have h := fun i j => mul_le_mul (abs_apply_le_norm p i) (abs_apply_le_norm w j)
    (abs_nonneg _) (norm_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith [h 0 1, h 1 0]

/-- For independent `v, w`: `c max(|α|,|β|) ≤ |αv - βw|`. -/
theorem lower_bound_indep {v w : E2} (hd : det2 v w ≠ 0) :
    ∃ c > (0 : ℝ), ∀ h : ℝ × ℝ, c * ‖h‖ ≤ ‖h.1 • v - h.2 • w‖ := by
  have hv : v ≠ 0 := fun h => hd (by simp [det2, h])
  have hvw : 0 < ‖v‖ + ‖w‖ := by have := norm_pos_iff.2 hv; positivity
  refine ⟨|det2 v w| / (4 * (‖v‖ + ‖w‖)), by positivity, fun h => ?_⟩
  set p := h.1 • v - h.2 • w
  have e1 : det2 p w = h.1 * det2 v w := by simp [p, det2]; ring
  have e2 : det2 p v = h.2 * det2 v w := by simp [p, det2]; ring
  have b1 := abs_det2_le p w
  have b2 := abs_det2_le p v
  rw [e1, abs_mul] at b1
  rw [e2, abs_mul] at b2
  have hn : ‖h‖ ≤ |h.1| + |h.2| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (by linarith [abs_nonneg h.2]) (by linarith [abs_nonneg h.1])
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hp := norm_nonneg p
  nlinarith [abs_nonneg h.1, abs_nonneg h.2, abs_nonneg (det2 v w), norm_nonneg v, norm_nonneg w]

/-! ### Exceptional parameters -/

theorem gradLoop_periodic (C : FvKCone) : Function.Periodic (gradLoop C) (2 * π) := fun θ => by
  simp only [gradLoop, circ_periodic θ]

/-- `V(θ) = s(θ) e_θ(θ)`, `s = V·e_θ`. -/
theorem loopV_apply (C : FvKCone) (θ : ℝ) :
    loopV C θ 0 = -sin θ * (-sin θ * velC C 0 θ + cos θ * velC C 1 θ) ∧
    loopV C θ 1 = cos θ * (-sin θ * velC C 0 θ + cos θ * velC C 1 θ) := by
  have h := velC_radial C θ
  have hc := sin_sq_add_cos_sq θ
  constructor
  · simp only [loopV]; simp
    linear_combination cos θ * h - velC C 0 θ * hc
  · simp only [loopV]; simp
    linear_combination sin θ * h - velC C 1 θ * hc

/-- The parameters at which some other passage has a different nonzero velocity. -/
def excSet (C : FvKCone) : Set ℝ :=
  {θ | ∃ θ', gradLoop C θ' = gradLoop C θ ∧ loopV C θ ≠ 0 ∧ loopV C θ' ≠ 0 ∧
    loopV C θ' ≠ loopV C θ}

/-- **Step 1**: the exceptional parameters are countable. -/
theorem excSet_countable (C : FvKCone) : (excSet C).Countable := by
  set γ := gradLoop C
  set V := loopV C
  set Q : Set (ℝ × ℝ) := {p | γ p.1 = γ p.2}
  set Zd : Set ℝ := {t | γ (t + π) - γ t = 0}
  refine (((isoPts_countable Q).image Prod.fst).union (isoPts_countable Zd)).mono ?_
  rintro θ ⟨θ', hγ, hV, hV', hne⟩
  by_cases hd : det2 (V θ) (V θ') ≠ 0
  · -- transversal: `(θ, θ')` is an isolated point of `Q`
    left
    refine ⟨(θ, θ'), ⟨hγ.symm, ?_⟩, rfl⟩
    obtain ⟨c, hc, hL⟩ := lower_bound_indep hd
    have hF := ((hasDerivAt_gradLoop C θ).hasFDerivAt.comp (θ, θ')
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (θ, θ')))).sub
      ((hasDerivAt_gradLoop C θ').hasFDerivAt.comp (θ, θ')
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (θ, θ'))))
    obtain ⟨U, hU, hUz⟩ := isolated_zero (F := fun p : ℝ × ℝ => γ p.1 - γ p.2) hF
      (by simp [γ, hγ]) hc fun h => by simpa using hL h
    exact ⟨U, hU, fun y hy hyQ => hUz y hy (by simp only [Q, mem_ofPred_eq] at hyQ; simp [hyQ])⟩
  · -- parallel velocities: `θ' = θ + π` modulo `2π`
    right
    push Not at hd
    obtain ⟨a0, a1⟩ := loopV_apply C θ
    obtain ⟨b0, b1⟩ := loopV_apply C θ'
    set sθ := -sin θ * velC C 0 θ + cos θ * velC C 1 θ
    set sθ' := -sin θ' * velC C 0 θ' + cos θ' * velC C 1 θ'
    have hs : sθ ≠ 0 := fun h0 => hV (by
      ext i; fin_cases i
      · simp only [Fin.zero_eta]; rw [a0, h0, mul_zero]; rfl
      · simp only [Fin.mk_one]; rw [a1, h0, mul_zero]; rfl)
    have hs' : sθ' ≠ 0 := fun h0 => hV' (by
      ext i; fin_cases i
      · simp only [Fin.zero_eta]; rw [b0, h0, mul_zero]; rfl
      · simp only [Fin.mk_one]; rw [b1, h0, mul_zero]; rfl)
    have hdet : det2 (V θ) (V θ') = sθ * sθ' * sin (θ' - θ) := by
      simp only [det2, V, a0, a1, b0, b1, sin_sub]; ring
    rw [hdet] at hd
    have hsin : sin (θ' - θ) = 0 := by
      rcases mul_eq_zero.1 hd with h | h
      · exact absurd h (mul_ne_zero hs hs')
      · exact h
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hsin
    obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
    · exfalso
      apply hne
      have : θ' = θ + (m : ℤ) * (2 * π) := by rw [hm] at hk; push_cast at hk; linarith
      rw [this]; exact (loopV_periodic C).int_mul m θ
    · have hθ' : θ' = (θ + π) + (m : ℤ) * (2 * π) := by rw [hm] at hk; push_cast at hk; linarith
      have hγπ : γ (θ + π) = γ θ' := by rw [hθ']; exact ((gradLoop_periodic C).int_mul m _).symm
      have hVπ : V (θ + π) = V θ' := by rw [hθ']; exact ((loopV_periodic C).int_mul m _).symm
      refine ⟨show γ (θ + π) - γ θ = 0 by rw [hγπ]; exact sub_eq_zero.2 hγ, ?_⟩
      have hD : HasDerivAt (fun t => γ (t + π) - γ t) (V (θ + π) - V θ) θ := by
        exact (hasDerivAt_gradLoop C (θ + π)).comp_add_const θ π |>.sub (hasDerivAt_gradLoop C θ)
      have hd' : V (θ + π) - V θ ≠ 0 := by rw [hVπ]; exact sub_ne_zero.2 hne
      obtain ⟨U, hU, hUz⟩ := isolated_zero (X := ℝ) hD.hasFDerivAt
        (show γ (θ + π) - γ θ = 0 by rw [hγπ]; exact sub_eq_zero.2 hγ) (norm_pos_iff.2 hd')
        fun h => by
          simp [norm_smul, mul_comm]
      exact ⟨U, hU, fun y hy hyZ => hUz y hy hyZ⟩

/-! ### Smooth approximations of `1_K` -/

/-- `φₙ * 1_{K_{2/(n+1)}}`: smooth, compactly supported, `= 1` on `K`, `= 0` at distance
`> 3/(n+1)`. -/
def cutK (K : Set E2) (n : ℕ) : E2 → ℝ :=
  moll (bumpSeq n) ((cthickening (2 / ((n : ℝ) + 1)) K).indicator 1)

theorem cutK_props {K : Set E2} (hK : IsCompact K) (n : ℕ) :
    ContDiff ℝ ∞ (cutK K n) ∧ HasCompactSupport (cutK K n) ∧ (∀ x, |cutK K n x| ≤ 1) ∧
      (∀ x ∈ K, cutK K n x = 1) ∧
      (∀ x, (∀ z ∈ K, 3 / ((n : ℝ) + 1) < dist x z) → cutK K n x = 0) := by
  set φ := bumpSeq n
  set Kn := cthickening (2 / ((n : ℝ) + 1)) K
  have hKn : IsCompact Kn := hK.cthickening
  set g : E2 → ℝ := Kn.indicator 1
  have hgi : Integrable g :=
    (integrable_indicator_iff hKn.measurableSet).2 (integrableOn_const hKn.measure_lt_top.ne)
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro hKn fun x hx => indicator_of_notMem hx _
  have hr : φ.rOut = 1 / ((n : ℝ) + 1) := rfl
  have hmeas : ∀ x, AEStronglyMeasurable (fun y => g (x - y)) volume := fun x =>
    ((measurable_const.indicator hKn.measurableSet).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hint : ∀ x, Integrable fun y => φ.normed volume y * g (x - y) := fun x =>
    (φ.integrable_normed (μ := volume)).mul_bdd (c := 1) (hmeas x)
      (Eventually.of_forall fun y => by
        by_cases h : x - y ∈ Kn <;> simp [g, h])
  -- the integrand is `φ` near `K` and `0` far from it
  have hval : ∀ x c, (∀ y ∈ ball (0 : E2) φ.rOut, g (x - y) = c) → cutK K n x = c := by
    intro x c hc
    change ∫ y, φ.normed volume y * g (x - y) = c
    have : ∀ y, φ.normed volume y * g (x - y) = c * φ.normed volume y := fun y => by
      by_cases hy : y ∈ ball (0 : E2) φ.rOut
      · rw [hc y hy, mul_comm]
      · rw [← φ.support_normed_eq (μ := volume)] at hy
        simp [Function.notMem_support.1 hy]
    simp_rw [this, integral_const_mul, φ.integral_normed, mul_one]
  refine ⟨?_, hasCompactSupport_moll _ (bumpSeq_rOut_le n) hgc, fun x => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · unfold cutK
    rw [moll_eq_convolution]
    exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hgi.locallyIntegrable
  · change |∫ y, φ.normed volume y * g (x - y)| ≤ 1
    have h0 : 0 ≤ ∫ y, φ.normed volume y * g (x - y) := integral_nonneg fun y =>
      mul_nonneg (φ.nonneg_normed y) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have h1 : ∫ y, φ.normed volume y * g (x - y) ≤ ∫ y, φ.normed volume y :=
      integral_mono (hint x) (φ.integrable_normed (μ := volume)) fun y => by
        have := φ.nonneg_normed (μ := volume) y
        have hg1 : g (x - y) ≤ 1 := by
          by_cases h : x - y ∈ Kn
          · rw [show g (x - y) = 1 from indicator_of_mem h _]
          · rw [show g (x - y) = 0 from indicator_of_notMem h _]; norm_num
        calc φ.normed volume y * g (x - y) ≤ φ.normed volume y * 1 :=
              mul_le_mul_of_nonneg_left hg1 this
          _ = _ := mul_one _
    rw [φ.integral_normed] at h1
    rw [abs_of_nonneg h0]; exact h1
  · refine hval x 1 fun y hy => ?_
    have hy' : ‖y‖ < 1 / ((n : ℝ) + 1) := by rw [← hr]; simpa using hy
    refine indicator_of_mem (mem_cthickening_of_dist_le _ x _ K hx ?_) _
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have : 1 / ((n : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) := by gcongr; norm_num
    linarith
  · refine hval x 0 fun y hy => indicator_of_notMem (fun hmem => ?_) _
    have hy' : ‖y‖ < 1 / ((n : ℝ) + 1) := by rw [← hr]; simpa using hy
    have hmem' : x - y ∈ cthickening (2 / ((n : ℝ) + 1)) K := hmem
    rw [hK.cthickening_eq_biUnion_closedBall (by positivity : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1))]
      at hmem'
    simp only [mem_iUnion, mem_closedBall] at hmem'
    obtain ⟨z, hz, hdz⟩ := hmem'
    have h1 := hx z hz
    have h2 : dist x z ≤ dist (x - y) z + ‖y‖ := by
      have := dist_triangle x (x - y) z
      rw [dist_eq_norm x (x - y), sub_sub_cancel] at this; linarith
    have : 3 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    linarith

/-! ### Conclusion -/

theorem continuous_gradLoop (C : FvKCone) : Continuous (gradLoop C) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_gradLoop C θ).continuousAt

/-- **[CC] Lemma 5.2(i)**: non-flat cones are not neutral. -/
theorem nonNeutral_of_not_isFlat (C : FvKCone) (hC : ¬ C.IsFlat) : C.NonNeutral := by
  by_contra hN
  have hzero : ∀ b : E2 → E2, ContDiff ℝ ∞ b → HasCompactSupport b →
      lineIntegral b (gradLoop C) = 0 := fun b hb hbc => by
    by_contra h; exact hN ⟨b, hb, hbc, h⟩
  set γ := gradLoop C
  set V := loopV C
  obtain ⟨θ₀, hθ₀⟩ := exists_loopV_ne_zero C hC
  set v := V θ₀
  set c := ‖v‖ ^ 2 / 2
  have hc : 0 < c := by have := norm_pos_iff.2 hθ₀; positivity
  have hiv : Continuous fun θ => inner ℝ v (V θ) := continuous_const.inner (continuous_loopV C)
  -- a neighbourhood of `θ₀` where `v · V ≥ c`
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ θ, dist θ θ₀ < ε → c < inner ℝ v (V θ) := by
    have h1 : c < inner ℝ v (V θ₀) := by
      rw [real_inner_self_eq_norm_sq]; simp only [c]
      have := pow_pos (norm_pos_iff.2 hθ₀) 2; linarith
    exact Metric.eventually_nhds_iff.1 (hiv.continuousAt.eventually (lt_mem_nhds h1))
  set δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set I := Icc (θ₀ - δ) (θ₀ + δ)
  have hIV : ∀ θ ∈ I, c ≤ inner ℝ v (V θ) := fun θ hθ => by
    refine (hεV θ ?_).le
    rw [Real.dist_eq, abs_lt]
    have := min_le_left (ε / 2) 1
    constructor <;> linarith [hθ.1, hθ.2]
  set K := γ '' I
  have hK : IsCompact K := isCompact_Icc.image (continuous_gradLoop C)
  set f : ℝ → ℝ := fun θ => K.indicator 1 (γ θ) * inner ℝ v (V θ)
  set a := θ₀ - π
  have hab : a ≤ a + 2 * π := by linarith [pi_pos]
  have hfm : Measurable f :=
    ((measurable_const.indicator hK.measurableSet).comp (continuous_gradLoop C).measurable).mul
      hiv.measurable
  -- (1) the integral of `f` is positive
  have hpos : 0 < ∫ θ in a..a + 2 * π, f θ := by
    have hae : ∀ᵐ θ ∂volume, I.indicator (fun _ => c) θ ≤ f θ := by
      have hnull : volume (excSet C) = 0 := (excSet_countable C).measure_zero _
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with θ hθ
      by_cases hθI : θ ∈ I
      · rw [indicator_of_mem hθI]
        have h1 : K.indicator (1 : E2 → ℝ) (γ θ) = 1 := indicator_of_mem (mem_image_of_mem γ hθI) _
        simp only [f]; rw [h1, one_mul]
        exact hIV θ hθI
      · rw [indicator_of_notMem hθI]
        simp only [f]
        by_cases hK' : γ θ ∈ K
        · rw [indicator_of_mem hK', Pi.one_apply, one_mul]
          obtain ⟨θ'', hθ'', hγ''⟩ := hK'
          by_cases hV0 : V θ = 0
          · rw [hV0, inner_zero_right]
          · have hc'' := hIV θ'' hθ''
            have hV'' : V θ'' ≠ 0 := fun h => by
              rw [h, inner_zero_right] at hc''; linarith
            have heq : V θ'' = V θ := by
              by_contra hne
              exact hθ ⟨θ'', hγ'', hV0, hV'', hne⟩
            rw [← heq]; linarith
        · rw [indicator_of_notMem hK', zero_mul]
    have hfi : IntervalIntegrable f volume a (a + 2 * π) := by
      refine (hiv.intervalIntegrable a (a + 2 * π)).mono_fun hfm.aestronglyMeasurable ?_
      refine Eventually.of_forall fun θ => ?_
      simp only [f, Real.norm_eq_abs, abs_mul]
      by_cases h : γ θ ∈ K <;> simp [h]
    have hIi : IntervalIntegrable (I.indicator fun _ => c) volume a (a + 2 * π) :=
      (intervalIntegrable_const (c := c)).mono_fun
        (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
        (Eventually.of_forall fun θ => by
          by_cases h : θ ∈ I <;> simp [h, abs_of_pos hc, hc.le])
    have hmono := intervalIntegral.integral_mono_ae hab hIi hfi hae
    have hIsub : I ⊆ Ioc a (a + 2 * π) := fun θ hθ => by
      simp only [a]; constructor <;> linarith [hθ.1, hθ.2, pi_gt_three]
    have hval : ∫ θ in a..a + 2 * π, I.indicator (fun _ => c) θ = c * (2 * δ) := by
      rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Icc,
        inter_eq_right.2 hIsub, setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
      rw [max_eq_left (by linarith)]; ring
    rw [hval] at hmono
    have : 0 < c * (2 * δ) := by positivity
    linarith
  -- (2) the integral of `f` vanishes
  have hzf : ∫ θ in a..a + 2 * π, f θ = 0 := by
    set F : ℕ → ℝ → ℝ := fun n θ => cutK K n (γ θ) * inner ℝ v (V θ)
    have hFn : ∀ n, ∫ θ in a..a + 2 * π, F n θ = 0 := fun n => by
      obtain ⟨hs, hcs, -, -, -⟩ := cutK_props hK n
      have hb := hzero (fun p => cutK K n p • v) (hs.smul contDiff_const) hcs.smul_right
      have hper : Function.Periodic (F n) (2 * π) := fun θ => by
        change cutK K n (gradLoop C (θ + 2 * π)) * inner ℝ v (loopV C (θ + 2 * π)) =
          cutK K n (gradLoop C θ) * inner ℝ v (loopV C θ)
        rw [gradLoop_periodic C θ, loopV_periodic C θ]
      unfold lineIntegral at hb
      have e : (fun θ => inner ℝ (cutK K n (γ θ) • v) (deriv γ θ)) = F n := by
        funext θ
        rw [(hasDerivAt_gradLoop C θ).deriv, real_inner_smul_left]
      rw [e] at hb
      rw [hper.intervalIntegral_add_eq a 0, zero_add]
      exact hb
    have hlim : Tendsto (fun n => ∫ θ in a..a + 2 * π, F n θ) atTop
        (𝓝 (∫ θ in a..a + 2 * π, f θ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun θ => |inner ℝ v (V θ)|) (Eventually.of_forall fun n => ?_)
        (Eventually.of_forall fun n => Eventually.of_forall fun θ _ => ?_)
        (hiv.abs.intervalIntegrable _ _) (Eventually.of_forall fun θ _ => ?_)
      · exact (((cutK_props hK n).1.continuous.comp (continuous_gradLoop C)).mul
          hiv).aestronglyMeasurable
      · simp only [F, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) ((cutK_props hK n).2.2.1 _)
      · simp only [F, f]
        refine Tendsto.mul_const _ ?_
        by_cases hθ : γ θ ∈ K
        · rw [indicator_of_mem hθ]
          exact tendsto_const_nhds.congr fun n => ((cutK_props hK n).2.2.2.1 _ hθ).symm
        · rw [indicator_of_notMem hθ]
          rcases K.eq_empty_or_nonempty with hKe | hKne
          · refine tendsto_const_nhds.congr fun n => ?_
            exact ((cutK_props hK n).2.2.2.2 _ (by simp [hKe])).symm
          obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne
            (continuous_const.dist continuous_id).continuousOn (f := fun z => dist (γ θ) z)
          have hd : 0 < dist (γ θ) z₀ := dist_pos.2 fun h => hθ (h ▸ hz₀)
          have hev : ∀ᶠ n : ℕ in atTop, 3 / ((n : ℝ) + 1) < dist (γ θ) z₀ := by
            have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3).eventually
              (gt_mem_nhds (show (3 : ℝ) * 0 < dist (γ θ) z₀ by simpa using hd))
            filter_upwards [this] with n hn
            rw [show (3 : ℝ) / ((n : ℝ) + 1) = 3 * (1 / ((n : ℝ) + 1)) by ring]
            exact hn
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with n hn
          exact ((cutK_props hK n).2.2.2.2 _ fun z hz => lt_of_lt_of_le hn (hmin hz)).symm
    exact tendsto_nhds_unique hlim (by simp only [hFn]; exact tendsto_const_nhds)
  linarith

end ClampedCone
