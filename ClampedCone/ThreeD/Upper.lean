/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Upper.Sharp
import ClampedCone.ThreeD.Lower
import ClampedCone.AllH
/-!
# The three-dimensional upper bound ([CC] Proposition 2.3, three dimensions)

The competitor is the Kirchhoff–Love extension of the cone regularized at scale `h`,
`y_h(z', z₃) = u_h(z') + z₃ N_h(z') = h Y(z/h)`, where `Y(z) = ũ(z') + z₃ ν̃(z')` is the
globally `C¹` map `ThreeD.coneR`: `ũ = (1 - η_{1/4}) u_c` is the regularized cone (`NLCone.yR`,
equal to `ycReg`) and `ν̃ = ∂₁ũ × ∂₂ũ` its (not necessarily unit) normal. For `|z'| ≥ h/2` the
competitor is the Kirchhoff–Love extension `y_c = u_c + z₃ ν_c` of the cone.

On `{|z'| ≥ h}`, `∇y = (Du_c + z₃ Dν_c | ν_c)` and `(Du_c | ν_c) ∈ SO(3)`, so
`dist(∇y, SO(3)) ≤ |z₃| |Dν_c|`, and `|Dν_c| ≤ |D²u_c|` (`sum_Dn_sq_le`: `∂ᵢν = ∂ᵢ∂₁u × ∂₂u +
∂₁u × ∂ᵢ∂₂u`, Lagrange's identity, `∂ⱼu · ∂ᵢ∂ⱼu = 0`). On `{|z'| < h}` the density is bounded
(unlike in [CC], `ν̃` need not be a unit vector there; see `FORMALIZATION-NOTES.md`).
Integrating in `z₃` (`∫_{-h/2}^{h/2} z₃² dz₃ = h³/12`) reduces the energy per unit thickness to
the two-dimensional bound of `Upper/Sharp` (`lintegral_density_le`) with `|D²u_c|²/12`:
`E^{3d}_h(y_h) ≤ (κ/12) h² log(1/h) + K h²` for all `h ∈ (0, 1]`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric Sobolev
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

open ThreeD

variable (C : NLCone)

/-! ### The derivative of the normal -/

theorem ycReg_eq_yR : ycReg C = C.yR := rfl

theorem isom_yR {x : E2} (hx : 1 / 2 < ‖x‖) (i j : Fin 2) :
    ∑ α, pd i (C.yR α) x * pd j (C.yR α) x = if i = j then 1 else 0 := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  simp only [pd_yR_eq C hx]
  exact C.isom x hx0 i j

theorem differentiable_pd_yR (i : Fin 2) (β : Fin 3) : Differentiable ℝ (pd i (C.yR β)) :=
  (contDiff_one_pd (C.contDiff_yR β) i).differentiable one_ne_zero

/-- `∂ⱼu · ∂ᵢ∂ⱼu = ½ ∂ᵢ|∂ⱼu|² = 0`. -/
theorem sum_pd_mul_pd_pd {x : E2} (hx : 1 / 2 < ‖x‖) (i j : Fin 2) :
    ∑ β, pd j (C.yR β) x * pd i (pd j (C.yR β)) x = 0 := by
  have hd := differentiable_pd_yR C j
  have hev : (fun y => pd j (C.yR 0) y * pd j (C.yR 0) y + pd j (C.yR 1) y * pd j (C.yR 1) y +
      pd j (C.yR 2) y * pd j (C.yR 2) y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (Set.mem_ofPred.2 hx)] with y hy
    have := isom_yR C hy j j
    simpa [Fin.sum_univ_three] using this
  have h1 := pd_congr hev i
  have h0 : pd i (fun _ : E2 => (1 : ℝ)) x = 0 := by simp [pd]
  rw [h0, pd_add (((hd 0).fun_mul (hd 0)).fun_add ((hd 1).fun_mul (hd 1)))
    ((hd 2).fun_mul (hd 2)), pd_add ((hd 0).fun_mul (hd 0)) ((hd 1).fun_mul (hd 1)),
    pd_mul (hd 0) (hd 0), pd_mul (hd 1) (hd 1), pd_mul (hd 2) (hd 2)] at h1
  simp only [Fin.sum_univ_three]
  linarith

/-- `|∂ᵢν̃|² ≤ |∂ᵢ∂₁ũ|² + |∂ᵢ∂₂ũ|²` where `ũ` is the cone. -/
theorem sum_sq_pd_nuR_le {x : E2} (hx : 1 / 2 < ‖x‖) (i : Fin 2) :
    ∑ α, pd i (fun x => nuR C x α) x ^ 2 ≤
      ∑ α, (pd i (pd 0 (C.yR α)) x ^ 2 + pd i (pd 1 (C.yR α)) x ^ 2) := by
  have hd0 := differentiable_pd_yR C 0
  have hd1 := differentiable_pd_yR C 1
  have e0 : (fun x => nuR C x 0) = fun x =>
      pd 0 (C.yR 1) x * pd 1 (C.yR 2) x - pd 0 (C.yR 2) x * pd 1 (C.yR 1) x :=
    funext fun x => (nuR_apply C x).1
  have e1 : (fun x => nuR C x 1) = fun x =>
      pd 0 (C.yR 2) x * pd 1 (C.yR 0) x - pd 0 (C.yR 0) x * pd 1 (C.yR 2) x :=
    funext fun x => (nuR_apply C x).2.1
  have e2 : (fun x => nuR C x 2) = fun x =>
      pd 0 (C.yR 0) x * pd 1 (C.yR 1) x - pd 0 (C.yR 1) x * pd 1 (C.yR 0) x :=
    funext fun x => (nuR_apply C x).2.2
  simp only [Fin.sum_univ_three]
  rw [e0, e1, e2, pd_sub ((hd0 1).fun_mul (hd1 2)) ((hd0 2).fun_mul (hd1 1)),
    pd_sub ((hd0 2).fun_mul (hd1 0)) ((hd0 0).fun_mul (hd1 2)),
    pd_sub ((hd0 0).fun_mul (hd1 1)) ((hd0 1).fun_mul (hd1 0)),
    pd_mul (hd0 1) (hd1 2), pd_mul (hd0 2) (hd1 1), pd_mul (hd0 2) (hd1 0),
    pd_mul (hd0 0) (hd1 2), pd_mul (hd0 0) (hd1 1), pd_mul (hd0 1) (hd1 0)]
  have hp := isom_yR C hx 0 0
  have hq := isom_yR C hx 1 1
  have hpq := isom_yR C hx 0 1
  have hap := sum_pd_mul_pd_pd C hx i 0
  have hbq := sum_pd_mul_pd_pd C hx i 1
  simp only [Fin.sum_univ_three, ite_true, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
    ite_false] at hp hq hpq hap hbq
  set p0 := pd 0 (C.yR 0) x
  set p1 := pd 0 (C.yR 1) x
  set p2 := pd 0 (C.yR 2) x
  set q0 := pd 1 (C.yR 0) x
  set q1 := pd 1 (C.yR 1) x
  set q2 := pd 1 (C.yR 2) x
  set a0 := pd i (pd 0 (C.yR 0)) x
  set a1 := pd i (pd 0 (C.yR 1)) x
  set a2 := pd i (pd 0 (C.yR 2)) x
  set b0 := pd i (pd 1 (C.yR 0)) x
  set b1 := pd i (pd 1 (C.yR 1)) x
  set b2 := pd i (pd 1 (C.yR 2)) x
  have key : (a1 * q2 + p1 * b2 - (a2 * q1 + p2 * b1)) ^ 2 +
      (a2 * q0 + p2 * b0 - (a0 * q2 + p0 * b2)) ^ 2 +
      (a0 * q1 + p0 * b1 - (a1 * q0 + p1 * b0)) ^ 2 =
      (a0 ^ 2 + b0 ^ 2 + (a1 ^ 2 + b1 ^ 2) + (a2 ^ 2 + b2 ^ 2)) -
        (a0 * q0 + a1 * q1 + a2 * q2) ^ 2 - (p0 * b0 + p1 * b1 + p2 * b2) ^ 2 := by
    linear_combination (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * hq + (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) * hp +
      2 * (q0 * b0 + q1 * b1 + q2 * b2) * hap - 2 * (a0 * b0 + a1 * b1 + a2 * b2) * hpq
  nlinarith [sq_nonneg (a0 * q0 + a1 * q1 + a2 * q2), sq_nonneg (p0 * b0 + p1 * b1 + p2 * b2)]

/-- `|Dν̃|² ≤ |D²ũ|²` where `ũ` is the cone. -/
theorem sum_Dn_sq_le {x : E2} (hx : 1 / 2 < ‖x‖) :
    ∑ α, ∑ k, Dn C x α k ^ 2 ≤ hessSqU C.yR x := by
  have h0 := sum_sq_pd_nuR_le C hx 0
  have h1 := sum_sq_pd_nuR_le C hx 1
  simp only [Fin.sum_univ_three] at h0 h1
  simp only [Dn, hessSqU, hessSq, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  nlinarith

/-- On `{|z'| > 1/2}`: `dist²(∇Y, SO(3)) ≤ z₃² |D²ũ(z')|²`. -/
theorem dist_fderiv_coneR_sq_le {w : E3s} (hw : 1 / 2 < ‖projInit w‖) :
    infDist (toE9 fun α k => fderiv ℝ (coneR C α) w (EuclideanSpace.single k 1)) SO3 ^ 2 ≤
      w (Fin.last 2) ^ 2 * hessSqU C.yR (projInit w) := by
  have h1 := infDist_le_dist_of_mem (ThreeD.R0_mem C hw)
    (x := toE9 fun α k => fderiv ℝ (coneR C α) w (EuclideanSpace.single k 1))
  calc _ ≤ dist (toE9 fun α k => fderiv ℝ (coneR C α) w (EuclideanSpace.single k 1))
        (toE9 (ThreeD.R0 C (projInit w))) ^ 2 := pow_le_pow_left₀ infDist_nonneg h1 2
    _ = w (Fin.last 2) ^ 2 * ∑ α, ∑ k, Dn C (projInit w) α k ^ 2 := by
        rw [dist_toE9, Real.sq_sqrt (by positivity)]
        simp_rw [fderiv_coneR, add_sub_cancel_left, mul_pow, ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Dn_sq_le C hw) (sq_nonneg _)

/-- `dist²(∇Y, SO(3))` is bounded on `{|z'| ≤ 1, |z₃| ≤ 1/2}`. -/
theorem exists_core_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : E3s, ‖projInit w‖ ≤ 1 →
    |w (Fin.last 2)| ≤ 1 / 2 →
    infDist (toE9 fun α k => fderiv ℝ (coneR C α) w (EuclideanSpace.single k 1)) SO3 ^ 2 ≤
      M := by
  have hc : Continuous fun w : E3s =>
      infDist (toE9 fun α k => fderiv ℝ (coneR C α) w (EuclideanSpace.single k 1)) SO3 ^ 2 := by
    refine ((continuous_infDist_pt SO3).comp ?_).pow 2
    unfold toE9
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ι => ?_)
    exact ((contDiff_coneR C ι.1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK : IsCompact ((fun q : E2 × ℝ => cylPt q.1 q.2) ''
      (closedBall (0 : E2) 1 ×ˢ Icc (-(1 / 2)) (1 / 2))) :=
    ((isCompact_closedBall 0 1).prod isCompact_Icc).image continuous_cylPt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun w hw1 hw2 => ?_⟩
  have hmem : w ∈ (fun q : E2 × ℝ => cylPt q.1 q.2) ''
      (closedBall (0 : E2) 1 ×ˢ Icc (-(1 / 2)) (1 / 2)) :=
    ⟨(projInit w, w (Fin.last 2)), ⟨mem_closedBall_zero_iff.2 hw1, abs_le.1 hw2⟩,
      cylPt_projInit w⟩
  have := hM w hmem
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-! ### The competitor -/

/-- The three-dimensional competitor `y_h(z) = h Y(z/h)`, `Y(z) = ũ(z') + z₃ ν̃(z')`. -/
def y3H (h : ℝ) (α : Fin 3) (z : E3s) : ℝ := h * coneR C α (h⁻¹ • z)

/-- Its partial derivatives `∂ᵢy_h^α`. -/
def Dy3H (h : ℝ) (α i : Fin 3) (z : E3s) : ℝ :=
  fderiv ℝ (y3H C h α) z (EuclideanSpace.single i 1)

theorem contDiff_y3H (h : ℝ) (α : Fin 3) : ContDiff ℝ 1 (y3H C h α) :=
  contDiff_const.mul ((contDiff_coneR C α).comp (contDiff_id.const_smul _))

theorem fderiv_y3H {h : ℝ} (hh : h ≠ 0) (α : Fin 3) (z v : E3s) :
    fderiv ℝ (y3H C h α) z v = fderiv ℝ (coneR C α) (h⁻¹ • z) v := by
  have hd : DifferentiableAt ℝ (coneR C α) (h⁻¹ • z) :=
    ((contDiff_coneR C α).differentiable one_ne_zero) _
  have h1 : HasFDerivAt (fun z : E3s => h * coneR C α (h⁻¹ • z))
      (h • (fderiv ℝ (coneR C α) (h⁻¹ • z)).comp (h⁻¹ • ContinuousLinearMap.id ℝ E3s)) z :=
    (hd.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul h⁻¹)).const_mul h
  have e : y3H C h α = fun z : E3s => h * coneR C α (h⁻¹ • z) := rfl
  rw [e, h1.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  field_simp

theorem norm_projInit_smul {h : ℝ} (hh : 0 < h) (z : E3s) :
    ‖projInit (h⁻¹ • z)‖ = ‖projInit z‖ / h := by
  rw [map_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hh, inv_mul_eq_div]

/-- The competitor is the Kirchhoff–Love extension of the cone on `{|z'| ≥ h/2}`. -/
theorem y3H_eq_cone {h : ℝ} (hh : 0 < h) (α : Fin 3) {z : E3s} (hz : h / 2 < ‖projInit z‖) :
    y3H C h α z = cone3 C α z := by
  have hz' : 1 / 2 < ‖projInit (h⁻¹ • z)‖ := by
    rw [norm_projInit_smul hh, lt_div_iff₀ hh]; linarith
  have hz0 : projInit z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz; linarith
  have hcol : ∀ i, C.col i (h⁻¹ • projInit z) = C.col i (projInit z) := fun i => by
    ext β
    simp [NLCone.col, pd_homog (C.y_smooth β) (C.y_homog β) (inv_pos.2 hh) hz0]
  unfold y3H
  rw [coneR_eq C hz' α]
  simp only [cone3, map_smul, PiLp.smul_apply, smul_eq_mul,
    C.y_homog α _ (inv_pos.2 hh), hcol, NLCone.nu]
  field_simp

theorem isCompact_cyl (R h : ℝ) : IsCompact ((fun q : E2 × ℝ => cylPt q.1 q.2) ''
    (closedBall (0 : E2) R ×ˢ Icc (-(h / 2)) (h / 2))) :=
  ((isCompact_closedBall 0 R).prod isCompact_Icc).image continuous_cylPt

theorem cylB_subset_compact (R h : ℝ) : cylB R h ⊆ (fun q : E2 × ℝ => cylPt q.1 q.2) ''
    (closedBall (0 : E2) R ×ˢ Icc (-(h / 2)) (h / 2)) := fun z hz =>
  ⟨(projInit z, z (Fin.last 2)), ⟨ball_subset_closedBall hz.1, Ioo_subset_Icc_self hz.2⟩,
    cylPt_projInit z⟩

/-- The competitor is admissible: `C¹`, hence with weak derivatives `Dy3H`, square integrable on
`B₂ × I_h`, and equal to the Kirchhoff–Love extension of the cone on `{|z'| ≥ 1}`. -/
theorem admissible3_y3H {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    Admissible3 C h (y3H C h) (Dy3H C h) where
  grad α i := DeGiorgi.HasWeakPartialDeriv.of_contDiff (isOpen_slab h) (contDiff_y3H C h α)
  memLp α := by
    have hmono := Measure.restrict_mono (cylB_subset_compact 2 h) (le_refl (volume : Measure E3s))
    refine ⟨(memLp_restrict_of_continuous (contDiff_y3H C h α).continuous
      (isCompact_cyl 2 h)).mono_measure hmono, fun i => ?_⟩
    exact (memLp_restrict_of_continuous
      (((contDiff_y3H C h α).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (isCompact_cyl 2 h)).mono_measure hmono
  eq_cone α := Eventually.of_forall fun z _ hz => y3H_eq_cone C hh α (by linarith)

/-! ### The energy -/

theorem homogAnn_div (G : E2 → ℝ) (r₁ r₂ c : ℝ) (x : E2) :
    homogAnn (fun y => G y / c) r₁ r₂ x = homogAnn G r₁ r₂ x / c := by
  unfold homogAnn indicator; split_ifs <;> ring

theorem measurable_homogAnn {G : E2 → ℝ} (hG : Continuous G) (r₁ r₂ : ℝ) :
    Measurable (homogAnn G r₁ r₂) := by
  unfold homogAnn
  refine Measurable.indicator ?_ (measurableSet_annulus r₁ r₂)
  exact (measurable_norm.inv.pow_const 2).mul
    (hG.measurable.comp (measurable_norm.inv.smul measurable_id))

/-- The energy density of the competitor at `z ∈ B₁ × I_h`:
`dist²(∇y_h, SO(3)) ≤ M 1_{B_h}(z') + z₃² 1_{h ≤ |z'| < 1} |z'|⁻² |D²u_c(z'/|z'|)|²`. -/
theorem dSO_Dy3H_sq_le {M h : ℝ} (hh : 0 < h)
    (hM : ∀ w : E3s, ‖projInit w‖ ≤ 1 → |w (Fin.last 2)| ≤ 1 / 2 →
      infDist (toE9 fun α k => fderiv ℝ (coneR C α) w (EuclideanSpace.single k 1)) SO3 ^ 2 ≤
        M)
    {z : E3s} (hz : z ∈ cylB 1 h) :
    dSO (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => Dy3H C h ι.1 ι.2 z) ^ 2 ≤
      M * (ball (0 : E2) h).indicator 1 (projInit z) +
        z (Fin.last 2) ^ 2 * homogAnn (hessSqU (ycReg C)) h 1 (projInit z) := by
  have e : dSO (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => Dy3H C h ι.1 ι.2 z) =
      infDist (toE9 fun α k => fderiv ℝ (coneR C α) (h⁻¹ • z) (EuclideanSpace.single k 1))
        SO3 := by
    simp only [dSO, Dy3H, fderiv_y3H C hh.ne']
    rfl
  rw [e]
  obtain ⟨hz1, hz2⟩ := hz
  have hx1 : ‖projInit z‖ < 1 := mem_ball_zero_iff.1 hz1
  have hw3 : (h⁻¹ • z) (Fin.last 2) = h⁻¹ * z (Fin.last 2) := rfl
  have hwp : projInit (h⁻¹ • z) = h⁻¹ • projInit z := map_smul _ _ _
  have hH0 := homogAnn_nonneg (hessSqU_nonneg (ycReg C)) h 1 (projInit z)
  rcases lt_or_ge ‖projInit z‖ h with hxh | hxh
  · have h1 : (ball (0 : E2) h).indicator (1 : E2 → ℝ) (projInit z) = 1 := by
      simp [indicator, mem_ball_zero_iff.2 hxh]
    rw [h1, mul_one]
    refine (hM _ ?_ ?_).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hH0))
    · rw [norm_projInit_smul hh]; exact ((div_lt_one hh).2 hxh).le
    · rw [hw3, abs_mul, abs_inv, abs_of_pos hh, inv_mul_le_iff₀ hh, abs_le]
      constructor <;> linarith [hz2.1, hz2.2]
  · have h0 : (ball (0 : E2) h).indicator (1 : E2 → ℝ) (projInit z) = 0 := by
      simp [indicator, not_lt.2 hxh]
    have hy : 1 ≤ ‖projInit (h⁻¹ • z)‖ := by
      rw [norm_projInit_smul hh, le_div_iff₀ hh]; linarith
    rw [h0, mul_zero, zero_add]
    refine (dist_fderiv_coneR_sq_le C (by linarith)).trans (le_of_eq ?_)
    rw [hw3, hwp, ← ycReg_eq_yR, homog_rescale hh hxh (fun y hy => hessSqU_ycReg_homog C hy)]
    have hA : homogAnn (hessSqU (ycReg C)) h 1 (projInit z) =
        (‖projInit z‖⁻¹) ^ 2 * hessSqU (ycReg C) (‖projInit z‖⁻¹ • projInit z) := by
      simp [homogAnn, annulus, indicator, hxh, hx1]
    rw [hA]
    field_simp

/-- Integration in the thickness variable: `∫_{-h/2}^{h/2} (F + t² H) dt = h F + (h³/12) H`. -/
theorem lintegral_cylB_eq {h : ℝ} (hh : 0 < h) {F H : E2 → ℝ} (hF : Measurable F)
    (hH : Measurable H) (hF0 : ∀ x, 0 ≤ F x) (hH0 : ∀ x, 0 ≤ H x) :
    ∫⁻ z in cylB 1 h, ENNReal.ofReal (F (projInit z) + z (Fin.last 2) ^ 2 * H (projInit z)) =
      ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal (h * F x + h ^ 3 / 12 * H x) := by
  have hmp := measurePreserving_cylEquiv_restrict (ball (0 : E2) 1) (-(h / 2)) (h / 2)
  set g : E3s → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (F (projInit z) + z (Fin.last 2) ^ 2 * H (projInit z)) with hg_def
  have hl : Measurable fun z : E3s => z (Fin.last 2) :=
    (EuclideanSpace.proj (Fin.last 2) : E3s →L[ℝ] ℝ).continuous.measurable
  have hg : Measurable g :=
    ENNReal.measurable_ofReal.comp ((hF.comp projInit.continuous.measurable).add
      ((hl.pow_const 2).mul (hH.comp projInit.continuous.measurable)))
  change ∫⁻ z in cylinder (ball (0 : E2) 1) (-(h / 2)) (h / 2), g z = _
  rw [← hmp.lintegral_comp_emb (cylEquiv (m := 2)).measurableEmbedding g,
    lintegral_prod (fun q => g (cylEquiv q)) (hg.comp (cylEquiv (m := 2)).measurable).aemeasurable]
  refine lintegral_congr fun x => ?_
  simp only [hg_def, cylEquiv_apply, projInit_cylPt, cylPt_last]
  have hint : IntegrableOn (fun t : ℝ => F x + t ^ 2 * H x) (Ioo (-(h / 2)) (h / 2)) :=
    (by fun_prop : Continuous fun t : ℝ => F x + t ^ 2 * H x).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun t => add_nonneg (hF0 x) (mul_nonneg (sq_nonneg t) (hH0 x)))]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _ |>.mul_const _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_pow]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- The energy bound of [CC], Proposition 2.3 (three dimensions) for the Kirchhoff–Love
extension `y3H C h` of the cone regularized at scale `h`. -/
theorem threeD_upper_bound_y3H (C : NLCone) :
    ∃ K : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      energy3 h (Dy3H C h) ≤ ENNReal.ofReal (C.kappa / 12 * h ^ 2 * log (1 / h) + K * h ^ 2) := by
  obtain ⟨M, hM0, hM⟩ := exists_core_bound C
  set G : E2 → ℝ := hessSqU (ycReg C) with hG_def
  have hGc : Continuous G := continuous_hessSqU (contDiff_ycReg C)
  refine ⟨M * volume.real (ball (0 : E2) 1), fun h hh h1 => ?_⟩
  set F : E2 → ℝ := fun x => M * (ball (0 : E2) h).indicator 1 x with hF_def
  set H : E2 → ℝ := homogAnn G h 1 with hH_def
  have hF : Measurable F := measurable_const.mul (measurable_one.indicator measurableSet_ball)
  have hH : Measurable H := measurable_homogAnn hGc h 1
  have hF0 : ∀ x, 0 ≤ F x := fun x =>
    mul_nonneg hM0 (indicator_nonneg (fun _ _ => zero_le_one) x)
  have hH0 : ∀ x, 0 ≤ H x := homogAnn_nonneg (hessSqU_nonneg _) h 1
  have hcyl : MeasurableSet (cylB 1 h) := (isOpen_cylinder isOpen_ball _ _).measurableSet
  have step1 : ∫⁻ z in cylB 1 h, ENNReal.ofReal
      (dSO (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => Dy3H C h ι.1 ι.2 z) ^ 2) ≤
      ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal (h * F x + h ^ 3 / 12 * H x) := by
    rw [← lintegral_cylB_eq hh hF hH hF0 hH0]
    exact setLIntegral_mono' hcyl fun z hz =>
      ENNReal.ofReal_le_ofReal (dSO_Dy3H_sq_le C hh hM hz)
  have step2 : ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal (h * F x + h ^ 3 / 12 * H x) =
      ENNReal.ofReal h * ∫⁻ x in ball (0 : E2) 1,
        ENNReal.ofReal (F x + h ^ 2 * homogAnn (fun y => G y / 12) h 1 x) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul hh.le, homogAnn_div]
    congr 1
    simp only [hH_def]
    ring
  have step3 := lintegral_density_le (G := fun y => G y / 12)
    (D := fun x => F x + h ^ 2 * homogAnn (fun y => G y / 12) h 1 x) (hGc.div_const 12)
    (fun x => div_nonneg (hessSqU_nonneg _ x) (by norm_num)) hM0 hh h1 (fun x _ => le_rfl)
  unfold energy3
  calc ENNReal.ofReal h⁻¹ * ∫⁻ z in cylB 1 h, ENNReal.ofReal
        (dSO (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => Dy3H C h ι.1 ι.2 z) ^ 2)
      ≤ ENNReal.ofReal h⁻¹ * (ENNReal.ofReal h * ENNReal.ofReal
          (M * volume.real (ball (0 : E2) h) +
            h ^ 2 * (log (1 / h) * ∫ θ in (-π)..π, G (circ θ) / 12))) := by
        gcongr
        exact step1.trans (step2.trans_le (by gcongr))
    _ = ENNReal.ofReal (M * volume.real (ball (0 : E2) h) +
            h ^ 2 * (log (1 / h) * ∫ θ in (-π)..π, G (circ θ) / 12)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hh.le), inv_mul_cancel₀ hh.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (C.kappa / 12 * h ^ 2 * log (1 / h) +
          M * volume.real (ball (0 : E2) 1) * h ^ 2) := by
        rw [volume_real_ball hh, intervalIntegral.integral_div, NLCone.kappa_eq, ← hG_def]
        congr 1
        ring

/-- **[CC], Proposition 2.3** (three dimensions): the Kirchhoff–Love extension of the cone
regularized at scale `h` is admissible and has energy per unit thickness
`≤ (κ/12) h² log(1/h) + K h²`, `κ = ∫_{-π}^{π}|D²u_c(e^{iθ})|² dθ`, for all `h ∈ (0, 1]`. -/
theorem threeD_upper_bound (C : NLCone) :
    ∃ K : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ), Admissible3 C h y Dy ∧
        energy3 h Dy ≤ ENNReal.ofReal (C.kappa / 12 * h ^ 2 * log (1 / h) + K * h ^ 2) := by
  obtain ⟨K, H⟩ := threeD_upper_bound_y3H C
  exact ⟨K, fun h hh h1 => ⟨y3H C h, Dy3H C h, admissible3_y3H C hh h1, H h hh h1⟩⟩

end ClampedCone
