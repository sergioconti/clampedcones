/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.ThreeD.Part1
import ClampedCone.Lobe.NonNeutralPlate
/-!
# Proof of [CC] Theorem 2.2, part 2: the cone in three dimensions

The Kirchhoff–Love extension `y_c = u_c + x₃ ν_c` (`E3s`, `NLCone.nu`, `cone3`),
a globally `C¹` version `coneR` (equal to it on `{|x'| > 1/2}`), and:
* the collar estimate: a competitor equal to `y_c` on `{|x'| ≥ 1}` has
  `dist(∇y, SO(3)) ≤ K h/2` a.e. on `{1 ≤ |x'| < 2} × I_h` (`collar_dist_le`);
* its thickness average equals `u_c` a.e. on `{|x'| ≥ 1}` (`thicknessAvg_eq_cone`);
* the cylinder over the unit circle is a null set (`volume_projInit_sphere`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric Sobolev
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone
namespace ThreeD

/-- `ℝ^{2+1}`; points `z` with `z' = projInit z` and `z₃ = z (Fin.last 2)`. -/
abbrev _root_.ClampedCone.E3s := EuclideanSpace ℝ (Fin (2 + 1))

/-- The normal `ν_c(x') = ∂₁u_c × ∂₂u_c` of the cone (unit for `x' ≠ 0`). -/
def _root_.ClampedCone.NLCone.nu (C : NLCone) (x : E2) : E3 := cross3 (C.col 0 x) (C.col 1 x)

/-- The Kirchhoff–Love extension of the cone, `y_c(z) = u_c(z') + z₃ ν_c(z')`. -/
def _root_.ClampedCone.cone3 (C : NLCone) (α : Fin 3) (z : E3s) : ℝ :=
  C.y α (projInit z) + z (Fin.last 2) * C.nu (projInit z) α

/-- The columns of the regularized cone. -/
def colR (C : NLCone) (i : Fin 2) (x : E2) : E3 := WithLp.toLp 2 fun α => pd i (C.yR α) x

/-- The normal of the regularized cone. -/
def nuR (C : NLCone) (x : E2) : E3 := cross3 (colR C 0 x) (colR C 1 x)

/-- The regularized Kirchhoff–Love extension (globally `C¹`). -/
def coneR (C : NLCone) (α : Fin 3) (z : E3s) : ℝ :=
  C.yR α (projInit z) + z (Fin.last 2) * nuR C (projInit z) α

variable (C : NLCone)

@[simp] theorem colR_apply (i : Fin 2) (x : E2) (α : Fin 3) : colR C i x α = pd i (C.yR α) x :=
  rfl

theorem pd_yR_eq {x : E2} (hx : 1 / 2 < ‖x‖) (i : Fin 2) (α : Fin 3) :
    pd i (C.yR α) x = pd i (C.y α) x := by
  unfold pd NLCone.yR
  rw [(gReg_eventually (C.y α) hx).fderiv_eq]

theorem yR_eq {x : E2} (hx : 1 / 2 < ‖x‖) (α : Fin 3) : C.yR α x = C.y α x :=
  (gReg_eventually (C.y α) hx).eq_of_nhds

theorem colR_eq {x : E2} (hx : 1 / 2 < ‖x‖) (i : Fin 2) : colR C i x = C.col i x := by
  ext α; simp [NLCone.col, pd_yR_eq C hx]

theorem coneR_eq {z : E3s} (hz : 1 / 2 < ‖projInit z‖) (α : Fin 3) :
    coneR C α z = cone3 C α z := by
  simp [coneR, cone3, nuR, NLCone.nu, colR_eq C hz, yR_eq C hz]

theorem nuR_apply (x : E2) :
    nuR C x 0 = pd 0 (C.yR 1) x * pd 1 (C.yR 2) x - pd 0 (C.yR 2) x * pd 1 (C.yR 1) x ∧
    nuR C x 1 = pd 0 (C.yR 2) x * pd 1 (C.yR 0) x - pd 0 (C.yR 0) x * pd 1 (C.yR 2) x ∧
    nuR C x 2 = pd 0 (C.yR 0) x * pd 1 (C.yR 1) x - pd 0 (C.yR 1) x * pd 1 (C.yR 0) x := by
  simp [nuR, cross3]

theorem contDiff_nuR (α : Fin 3) : ContDiff ℝ 1 fun x => nuR C x α := by
  have hp : ∀ (i : Fin 2) (β : Fin 3), ContDiff ℝ 1 (pd i (C.yR β)) :=
    fun i β => contDiff_one_pd (C.contDiff_yR β) i
  fin_cases α
  · simp only [Fin.zero_eta, (nuR_apply C _).1]
    exact ((hp 0 1).mul (hp 1 2)).sub ((hp 0 2).mul (hp 1 1))
  · simp only [Fin.mk_one, (nuR_apply C _).2.1]
    exact ((hp 0 2).mul (hp 1 0)).sub ((hp 0 0).mul (hp 1 2))
  · simp only [Fin.reduceFinMk, (nuR_apply C _).2.2]
    exact ((hp 0 0).mul (hp 1 1)).sub ((hp 0 1).mul (hp 1 0))

theorem contDiff_coneR (α : Fin 3) : ContDiff ℝ 1 (coneR C α) := by
  unfold coneR
  refine (((C.contDiff_yR α).of_le (by norm_num)).comp projInit.contDiff).add ?_
  exact (EuclideanSpace.proj (Fin.last 2) : E3s →L[ℝ] ℝ).contDiff.mul
    ((contDiff_nuR C α).comp projInit.contDiff)

/-- The rotation `(∂₁y_c, ∂₂y_c, ν_c)`. -/
def R0 (x : E2) : Fin 3 → Fin 3 → ℝ := fun α k => ![colR C 0 x α, colR C 1 x α, nuR C x α] k

/-- The derivative of the normal, as the first two columns of a `3 × 3` matrix. -/
def Dn (x : E2) : Fin 3 → Fin 3 → ℝ :=
  fun α k => ![pd 0 (fun x => nuR C x α) x, pd 1 (fun x => nuR C x α) x, 0] k

theorem fderiv_coneR (α : Fin 3) (z : E3s) (k : Fin 3) :
    fderiv ℝ (coneR C α) z (EuclideanSpace.single k 1) =
      R0 C (projInit z) α k + z (Fin.last 2) * Dn C (projInit z) α k := by
  have h1 : HasFDerivAt (fun z : E3s => C.yR α (projInit z))
      ((fderiv ℝ (C.yR α) (projInit z)).comp projInit) z :=
    (((C.contDiff_yR α).differentiable (by norm_num)) _).hasFDerivAt.comp z
      projInit.hasFDerivAt
  have h2 : HasFDerivAt (fun z : E3s => nuR C (projInit z) α)
      ((fderiv ℝ (fun x => nuR C x α) (projInit z)).comp projInit) z :=
    (((contDiff_nuR C α).differentiable (by norm_num)) _).hasFDerivAt.comp z
      projInit.hasFDerivAt
  have h3 : HasFDerivAt (fun z : E3s => z (Fin.last 2))
      (EuclideanSpace.proj (Fin.last 2) : E3s →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (Fin.last 2) : E3s →L[ℝ] ℝ).hasFDerivAt
  have h := h1.add (h3.mul h2)
  have he : coneR C α = fun z : E3s => C.yR α (projInit z) + z (Fin.last 2) *
      nuR C (projInit z) α := rfl
  have h' : HasFDerivAt (coneR C α) _ z := h
  rw [h'.fderiv]
  fin_cases k
  · have hp : projInit (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = EuclideanSpace.single 0 1 :=
      projInit_single (m := 2) 0
    simp [R0, Dn, hp, pd]
  · have hp : projInit (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = EuclideanSpace.single 1 1 :=
      projInit_single (m := 2) 1
    simp [R0, Dn, hp, pd]
  · have hp : projInit (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
      ext j; fin_cases j <;> simp
    simp [R0, Dn, hp]

theorem R0_mem {x : E2} (hx : 1 / 2 < ‖x‖) : toE9 (R0 C x) ∈ SO3 := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hI : ∀ i j : Fin 2, ∑ α, colR C i x α * colR C j x α = if i = j then 1 else 0 := by
    intro i j
    simp only [colR_apply, pd_yR_eq C hx]
    exact C.isom x hx0 i j
  have h00 := hI 0 0
  have h01 := hI 0 1
  have h11 := hI 1 1
  simp only [Fin.sum_univ_three, ite_true, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
    ite_false] at h00 h01 h11
  obtain ⟨n0, n1, n2⟩ := nuR_apply C x
  simp only [colR_apply] at h00 h01 h11
  set a0 := pd 0 (C.yR 0) x
  set a1 := pd 0 (C.yR 1) x
  set a2 := pd 0 (C.yR 2) x
  set b0 := pd 1 (C.yR 0) x
  set b1 := pd 1 (C.yR 1) x
  set b2 := pd 1 (C.yR 2) x
  have hnn : nuR C x 0 * nuR C x 0 + nuR C x 1 * nuR C x 1 + nuR C x 2 * nuR C x 2 = 1 := by
    rw [n0, n1, n2]
    have e01 : a0 * b0 + a1 * b1 + a2 * b2 = 0 := by simpa using h01
    linear_combination (b0 * b0 + b1 * b1 + b2 * b2) * h00 + h11 -
      (a0 * b0 + a1 * b1 + a2 * b2) * e01
  refine ⟨fun i j => ?_, ?_⟩
  · have e01 : a0 * b0 + a1 * b1 + a2 * b2 = 0 := by simpa using h01
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, toE9_apply, R0, Nat.succ_eq_add_one, Nat.reduceAdd,
          colR_apply, Matrix.cons_val_zero, Fin.sum_univ_three, ↓reduceIte, Fin.mk_one,
          Matrix.cons_val_one, zero_ne_one, Fin.reduceFinMk, Matrix.cons_val, Fin.reduceEq,
          one_ne_zero] <;>
      first
      | linear_combination h00
      | linear_combination h11
      | linear_combination e01
      | linear_combination hnn
      | (rw [n0, n1, n2]; ring)
  · rw [Matrix.det_fin_three]
    simp only [toE9_apply, Matrix.of_apply, R0, colR_apply]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    rw [n0, n1, n2] at hnn ⊢
    linear_combination hnn

/-- Bound for the derivative of the normal on `{1 ≤ |x| ≤ 2}`. -/
theorem exists_Dn_bound : ∃ K, 0 ≤ K ∧ ∀ x : E2, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 →
    ∑ α, ∑ k, Dn C x α k ^ 2 ≤ K ^ 2 := by
  have hc : Continuous fun x => ∑ α, ∑ k, Dn C x α k ^ 2 := by
    refine continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun k _ => ?_
    refine Continuous.pow ?_ 2
    fin_cases k
    · exact ((contDiff_nuR C α).continuous_fderiv one_ne_zero).clm_apply continuous_const
    · exact ((contDiff_nuR C α).continuous_fderiv one_ne_zero).clm_apply continuous_const
    · exact continuous_const
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨√(max B 0), Real.sqrt_nonneg _, fun x _ hx2 => ?_⟩
  rw [Real.sq_sqrt (le_max_right _ _)]
  have := hB x (mem_closedBall_zero_iff.2 hx2)
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

theorem dist_fderiv_coneR_le {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x : E2, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 → ∑ α, ∑ k, Dn C x α k ^ 2 ≤ K ^ 2) {z : E3s}
    (hz1 : 1 ≤ ‖projInit z‖) (hz2 : ‖projInit z‖ ≤ 2) :
    infDist (toE9 fun α k => fderiv ℝ (coneR C α) z (EuclideanSpace.single k 1)) SO3 ≤
      K * |z (Fin.last 2)| := by
  refine (infDist_le_dist_of_mem (R0_mem C (x := projInit z) (by linarith))).trans ?_
  rw [dist_toE9]
  simp_rw [fderiv_coneR, add_sub_cancel_left, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [← Real.sqrt_sq hK0]
  exact Real.sqrt_le_sqrt (hK _ hz1 hz2)

/-! ### Null sets and the thickness average of the cone -/

theorem volume_projInit_sphere : volume {z : E3s | ‖projInit z‖ = 1} = 0 := by
  have hpre : (cylEquiv (m := 2)) ⁻¹' {z : E3s | ‖projInit z‖ = 1} =
      sphere (0 : E2) 1 ×ˢ (univ : Set ℝ) := by
    ext q; simp
  rw [← (cylEquiv_measurePreserving (m := 2)).measure_preimage_equiv, hpre,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_sphere volume (0 : E2) 1,
    zero_mul]

theorem integral_Ioo_affine (h c n : ℝ) (hh : 0 < h) :
    ∫ t in Ioo (-(h / 2)) (h / 2), (c + t * n) = h * c := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.mul_const n),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- The thickness average of a competitor is the cone on `{|x'| ≥ 1}`. -/
theorem thicknessAvg_eq_cone {h : ℝ} (hh : 0 < h) {Y : E3s → ℝ} {α : Fin 3}
    (heq : ∀ᵐ z : E3s, z ∈ cylinder (univ : Set E2) (-(h / 2)) (h / 2) →
      1 ≤ ‖projInit z‖ → Y z = cone3 C α z) :
    ∀ᵐ x : E2, 1 ≤ ‖x‖ → thicknessAvg (-(h / 2)) (h / 2) Y x = C.y α x := by
  have h1 := (cylEquiv_measurePreserving (m := 2)).quasiMeasurePreserving.ae heq
  rw [Measure.volume_eq_prod] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  filter_upwards [h2] with x hx hx1
  have h3 : ∀ᵐ t ∂(volume.restrict (Ioo (-(h / 2)) (h / 2))),
      Y (cylPt x t) = C.y α x + t * C.nu x α := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hx] with t ht htI
    have := ht (by simp [htI]) (by simpa using hx1)
    simp only [cylEquiv_apply, cone3, projInit_cylPt, cylPt_last] at this
    exact this
  unfold thicknessAvg
  rw [integral_congr_ae h3, integral_Ioo_affine h _ _ hh]
  field_simp
  ring

/-! ### The collar -/

/-- On the collar `{1 < |x'| < 2}`, the weak derivatives of a competitor are those of the cone. -/
theorem collar_ae {h : ℝ} {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (hgrad : ∀ α k, DeGiorgi.HasWeakPartialDeriv k (Dy α k) (y α)
      (cylinder (univ : Set E2) (-(h / 2)) (h / 2)))
    (hmem : ∀ α k, MemLp (Dy α k) 2
        (volume.restrict (cylinder (ball (0 : E2) 2) (-(h / 2)) (h / 2))))
    (heq : ∀ α, ∀ᵐ z : E3s, z ∈ cylinder (univ : Set E2) (-(h / 2)) (h / 2) →
      1 ≤ ‖projInit z‖ → y α z = cone3 C α z) :
    ∀ᵐ z ∂(volume.restrict (cylinder {x : E2 | 1 < ‖x‖ ∧ ‖x‖ < 2} (-(h / 2)) (h / 2))),
      ∀ α k, Dy α k z = fderiv ℝ (coneR C α) z (EuclideanSpace.single k 1) := by
  set V := cylinder {x : E2 | 1 < ‖x‖ ∧ ‖x‖ < 2} (-(h / 2)) (h / 2) with hV
  have hVo : IsOpen V := isOpen_cylinder
    ((isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).inter
      (isOpen_lt continuous_norm (continuous_const (y := (2 : ℝ))))) _ _
  have hVs : V ⊆ cylinder (univ : Set E2) (-(h / 2)) (h / 2) := fun z hz => ⟨mem_univ _, hz.2⟩
  have hV2 : V ⊆ cylinder (ball (0 : E2) 2) (-(h / 2)) (h / 2) :=
    fun z hz => ⟨mem_ball_zero_iff.2 hz.1.2, hz.2⟩
  rw [ae_all_iff]; intro α; rw [ae_all_iff]; intro k
  have h1 := (hgrad α k).restrict hVo hVs
  have h2 : DeGiorgi.HasWeakPartialDeriv k
      (fun z => fderiv ℝ (coneR C α) z (EuclideanSpace.single k 1)) (y α) V := by
    intro φ hφ hφc hφs
    have := DeGiorgi.HasWeakPartialDeriv.of_contDiff hVo (i := k) (contDiff_coneR C α) φ hφ hφc
      hφs
    rw [← this]
    refine setIntegral_congr_ae hVo.measurableSet ?_
    filter_upwards [heq α] with z hz hzV
    rw [hz (hVs hzV) hzV.1.1.le, ← coneR_eq C (by linarith [hzV.1.1]) α]
  refine h1.ae_eq hVo h2 ?_ ?_
  · exact ((hmem α k).mono_measure (Measure.restrict_mono hV2 le_rfl)).locallyIntegrable
      one_le_two
  · exact (((contDiff_coneR C α).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).locallyIntegrable

/-- The collar estimate: `dist(∇y, SO(3)) ≤ K h/2` a.e. on `{1 ≤ |x'| < 2} × I_h`. -/
theorem collar_dist_le : ∃ K, 0 ≤ K ∧ ∀ {h : ℝ} {y : Fin 3 → E3s → ℝ}
    {Dy : Fin 3 → Fin 3 → E3s → ℝ},
    (∀ α k, DeGiorgi.HasWeakPartialDeriv k (Dy α k) (y α)
      (cylinder (univ : Set E2) (-(h / 2)) (h / 2))) →
    (∀ α k, MemLp (Dy α k) 2 (volume.restrict (cylinder (ball (0 : E2) 2) (-(h / 2)) (h / 2)))) →
    (∀ α, ∀ᵐ z : E3s, z ∈ cylinder (univ : Set E2) (-(h / 2)) (h / 2) →
      1 ≤ ‖projInit z‖ → y α z = cone3 C α z) →
    ∀ᵐ z : E3s, z ∈ cylinder {x : E2 | 1 ≤ ‖x‖ ∧ ‖x‖ < 2} (-(h / 2)) (h / 2) →
      infDist (toE9 fun α k => Dy α k z) SO3 ≤ K * (h / 2) := by
  obtain ⟨K, hK0, hK⟩ := exists_Dn_bound C
  refine ⟨K, hK0, fun {h y Dy} hgrad hmem heq => ?_⟩
  have h1 := collar_ae C hgrad hmem heq
  have hVo : IsOpen (cylinder {x : E2 | 1 < ‖x‖ ∧ ‖x‖ < 2} (-(h / 2)) (h / 2)) :=
    isOpen_cylinder ((isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).inter
      (isOpen_lt continuous_norm (continuous_const (y := (2 : ℝ))))) _ _
  rw [ae_restrict_iff' hVo.measurableSet] at h1
  have h2 : ∀ᵐ z : E3s, z ∉ {z : E3s | ‖projInit z‖ = 1} :=
    measure_eq_zero_iff_ae_notMem.1 volume_projInit_sphere
  filter_upwards [h1, h2] with z hz hz2 hzc
  have hne : ‖projInit z‖ ≠ 1 := hz2
  have h1z : 1 < ‖projInit z‖ := lt_of_le_of_ne hzc.1.1 (Ne.symm hne)
  have hD := hz ⟨⟨h1z, hzc.1.2⟩, hzc.2⟩
  simp_rw [hD]
  refine (dist_fderiv_coneR_le C hK0 hK hzc.1.1 hzc.1.2.le).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hK0
  have := hzc.2
  rw [mem_Ioo] at this
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

end ThreeD
end ClampedCone
