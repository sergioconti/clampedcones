/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.FvK.Extension
import ClampedCone.Basic.Weights
/-!
# Polar coordinates and the gradient loop of the FvK cone

Ingredients for the radial form of the lobe functional ([CC] Lemma 5.1(i), `Lobe/Radial`) and
for [CC] Lemma 5.2(i): polar coordinates on `E2` (`integral_polar`), the `0`-homogeneity of
`∇f_c` (`pd_cone_homog`), and the derivative of `θ ↦ ∇u(r e^{iθ})` (`hasDerivAt_gradV_circ`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-! ### Polar coordinates on `E2` -/

theorem norm_circ (θ : ℝ) : ‖circ θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [circ, Fin.sum_univ_two]

theorem norm_smul_circ {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖r • circ θ‖ = r := by
  rw [norm_smul, norm_circ, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]

/-- `E2 ≃ ℝ × ℝ`, `x ↦ (x₀, x₁)`, volume preserving. -/
def e2prod : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem e2prod_mp : MeasurePreserving e2prod volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

theorem e2prod_symm_polar (p : ℝ × ℝ) :
    e2prod.symm (polarCoord.symm p) = p.1 • circ p.2 := by
  ext i
  fin_cases i <;> simp [e2prod, polarCoord, circ, MeasurableEquiv.finTwoArrow]

/-- **Polar coordinates** for continuous functions supported in `{1 ≤ |x| ≤ 4}`. -/
theorem integral_polar {F : E2 → ℝ} (hF : Continuous F)
    (hFs : ∀ x, F x ≠ 0 → 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4) :
    ∫ x, F x = ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, r * F (r • circ θ) := by
  have h1 : ∫ x, F x = ∫ p : ℝ × ℝ, F (e2prod.symm p) := by
    have := e2prod_mp.integral_comp' (fun p => F (e2prod.symm p))
    simpa using this
  rw [h1, ← integral_comp_polarCoord_symm]
  simp only [e2prod_symm_polar, smul_eq_mul]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod]
  refine setIntegral_prod (fun p : ℝ × ℝ => p.1 * F (p.1 • circ p.2)) ?_
  have hc : Continuous fun p : ℝ × ℝ => p.1 * F (p.1 • circ p.2) := by
    refine continuous_fst.mul (hF.comp (continuous_fst.smul ?_))
    have : Continuous circ := by
      unfold circ
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
            Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
            fun_prop)
    exact this.comp continuous_snd
  have hbox : IntegrableOn (fun p : ℝ × ℝ => p.1 * F (p.1 • circ p.2))
      (Icc (-4 : ℝ) 4 ×ˢ Icc (-π) π) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine hbox.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_
  rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hnot⟩
  simp only [mem_Ioi, mem_Ioo] at hr hθ
  have hr4 : 4 < r := by
    by_contra h
    push Not at h
    exact hnot ⟨⟨by linarith, h⟩, hθ.1.le, hθ.2.le⟩
  have : F (r • circ θ) = 0 := by
    by_contra hne
    have := (hFs _ hne).2
    rw [norm_smul_circ hr.le] at this; linarith
  simp [this]

/-! ### Ingredients -/

theorem gradient_eq_gradV (f : E2 → ℝ) (x : E2) : gradient f x = gradV f x := by
  ext i
  have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E2)
    (x := EuclideanSpace.single i 1) (y := fderiv ℝ f x)
  rw [EuclideanSpace.inner_single_right] at this
  rw [gradV_apply]
  simpa [gradient, pd] using this

/-- `∇f_c` is `0`-homogeneous. -/
theorem pd_cone_homog (C : FvKCone) {t : ℝ} (ht : 0 < t) {x : E2} (hx : x ≠ 0) (a : Fin 2) :
    pd a C.f (t • x) = pd a C.f x := by
  have hd : ∀ y : E2, y ≠ 0 → DifferentiableAt ℝ C.f y := fun y hy =>
    (C.f_smooth.differentiableOn (by norm_num)).differentiableAt
      (isOpen_compl_singleton.mem_nhds hy)
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  have e : (fun y => C.f (t • y)) = fun y => t * C.f y := funext fun y => C.f_homog t ht y
  have h1 : HasFDerivAt (fun y => C.f (t • y))
      ((fderiv ℝ C.f (t • x)).comp (t • ContinuousLinearMap.id ℝ E2)) x :=
    (hd _ htx).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
  have h2 : HasFDerivAt (fun y => t * C.f y) (t • fderiv ℝ C.f x) x :=
    (hd x hx).hasFDerivAt.const_mul t
  rw [e] at h1
  have := congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at this
  unfold pd
  exact mul_left_cancel₀ ht.ne' this

theorem circ_eq (θ : ℝ) : circ θ = cos θ • ev 0 + sin θ • ev 1 := by
  ext i; fin_cases i <;> simp [circ]

theorem circ_ne_zero (θ : ℝ) : circ θ ≠ 0 := fun h => by
  have := norm_circ θ; rw [h, norm_zero] at this; exact zero_ne_one this

theorem circ_periodic : Function.Periodic circ (2 * π) := fun θ => by
  simp [circ_eq, cos_add_two_pi, sin_add_two_pi]

/-- The derivative of `θ ↦ r e^{iθ}`. -/
theorem hasDerivAt_r_circ (r θ : ℝ) :
    HasDerivAt (fun θ => r • circ θ) (r • (-sin θ • ev 0 + cos θ • ev 1)) θ := by
  have h := (((hasDerivAt_cos θ).smul_const (ev 0)).add
    ((hasDerivAt_sin θ).smul_const (ev 1))).const_smul r
  have e : (fun θ => r • circ θ) = fun θ => r • (cos θ • ev 0 + sin θ • ev 1) :=
    funext fun θ => by rw [circ_eq]
  rw [e]
  exact h.congr_deriv (by rw [neg_smul])

/-- The derivative of `θ ↦ ∇u(r e^{iθ})`, paired with `b`. -/
theorem hasDerivAt_gradV_circ {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (b : E2 → E2) (r θ : ℝ) :
    ∃ V : E2, HasDerivAt (fun θ => gradV u (r • circ θ)) V θ ∧
      inner ℝ (b (gradV u (r • circ θ))) V = r * (cos θ * bDot b u 1 (r • circ θ) -
        sin θ * bDot b u 0 (r • circ θ)) := by
  have h := (hasFDerivAt_gradV hu (r • circ θ)).comp_hasDerivAt θ (hasDerivAt_r_circ r θ)
  refine ⟨_, h, ?_⟩
  have hl : ∀ a, fderiv ℝ (pd a u) (r • circ θ) (r • (-sin θ • ev 0 + cos θ • ev 1)) =
      r * (-sin θ * pd 0 (pd a u) (r • circ θ) + cos θ * pd 1 (pd a u) (r • circ θ)) :=
    fun a => by simp only [map_smul, map_add, smul_eq_mul, pd]
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.smulRight_apply,
    inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right, hl]
  simp only [bDot, bc, conj_trivial, one_mul]
  ring

end ClampedCone
