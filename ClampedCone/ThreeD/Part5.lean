/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.ThreeD.Part4
/-!
# Proof of [CC] Theorem 2.2, part 5: the pointwise estimate

[CC] §8, Step 2. At a point `p` with `|p| + h < 2`, with `M` the matrix of the rigidity estimate
on the cube `Qc p h` centred at `p`:
`|∂ᵢu(p) - Mᵢ|² ≤ 2K₀² h⁻² ∫_S |∂ᵢȳ - Mᵢ|² + 2K₀²L²h²` and
`|∂ⱼ∂ᵢu(p)|² ≤ 3B² + 3K₁² h⁻⁴ ∫_S |∂ᵢȳ - Mᵢ|² + 3K₁²L²` (`S = Sq p h`), hence
`dist²(Du(p), O(2,3)) + h²|D²u(p)|² ≤ A h⁻³ ∫_{Qc p h} dist²(∇y, SO(3)) + B h²` (`pointwise_bound`).
This is [CC] (8.1).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric Sobolev
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone
namespace ThreeD

open Conv

variable (ker : Kernel) (C : NLCone)

theorem far_of_notMem_Sq {p w : E2} {h : ℝ} (hw : w ∉ Sq p h) : h / 2 ≤ ‖p - w‖ := by
  simp only [Sq, Rigidity.cube, mem_ofPred_eq, not_forall, not_lt] at hw
  obtain ⟨j, hj⟩ := hw
  rw [norm_sub_rev]
  exact hj.trans (Rigidity.abs_apply_sub_le w p j)

theorem measurableSet_Sq (p : E2) (h : ℝ) : MeasurableSet (Sq p h) :=
  Rigidity.measurableSet_cube _ _

theorem volume_Sq_lt_top (p : E2) {h : ℝ} (hh : 0 < h) : volume (Sq p h) < ⊤ := by
  rw [volume_Sq p hh]; exact ENNReal.ofReal_lt_top

theorem volume_Sq_toReal (p : E2) {h : ℝ} (hh : 0 < h) : (volume (Sq p h)).toReal = h ^ 2 := by
  rw [volume_Sq p hh, ENNReal.toReal_ofReal (by positivity)]

/-- A bounded kernel vanishing off `S` times an integrable function on `S`. -/
theorem integrable_kernel_mul {p : E2} {h : ℝ} {κ F : E2 → ℝ} (hκ : Continuous κ) {K : ℝ}
    (hK : ∀ v, |κ v| ≤ K) (hκS : ∀ w, w ∉ Sq p h → κ (p - w) = 0)
    (hF : IntegrableOn F (Sq p h)) : Integrable fun w => κ (p - w) * F w := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Sq p h) ?_
    fun w hw => by simp [hκS w hw]
  exact hF.bdd_mul (hκ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hK _)

/-- Splitting `κ * (∂ᵢȳ - ∂ᵢy_R)` at `p`. -/
theorem conv_gF_eq {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (H : Hyp h y Dy) {p : E2} (hp : ‖p‖ + h < 2) (α : Fin 3) (i : Fin 2) {κ : E2 → ℝ}
    (hκ : Continuous κ) (hκc : HasCompactSupport κ) {K : ℝ} (hK : ∀ v, |κ v| ≤ K)
    (hκS : ∀ w, w ∉ Sq p h → κ (p - w) = 0) (m : ℝ) :
    conv κ (gF C h Dy α i) p =
      (∫ w, κ (p - w) * (Ybar h Dy α i w - m)) + (m - pd i (C.yR α) p) * (∫ v, κ v) +
        ∫ w, κ (p - w) * (pd i (C.yR α) p - pd i (C.yR α) w) := by
  have hSb : Sq p h ⊆ ball (0 : E2) 2 := Sq_subset_ball hh hp
  have hY : IntegrableOn (Ybar h Dy α i) (Sq p h) :=
    (integrableOn_ball_of_memLp (memLp_Ybar hh H α i)).mono_set hSb
  have hc : Continuous (pd i (C.yR α)) :=
    ((C.contDiff_yR α).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have i1 : Integrable fun w => κ (p - w) * (Ybar h Dy α i w - m) :=
    integrable_kernel_mul hκ hK hκS (hY.sub (integrableOn_const (C := m)
    (volume_Sq_lt_top p hh).ne))
  have i2 : Integrable fun w => κ (p - w) := by
    have := (hκ.integrable_of_hasCompactSupport (μ := (volume : Measure E2)) hκc).comp_sub_left p
    exact this
  have i3 : Integrable fun w => κ (p - w) * (pd i (C.yR α) p - pd i (C.yR α) w) :=
    integrable_kernel_mul hκ hK hκS ((integrableOn_const (C := pd i (C.yR α) p)
    (volume_Sq_lt_top p hh).ne).sub ((integrableOn_ball_of_continuous hc).mono_set hSb))
  rw [conv_eq_swap]
  have e : ∀ w, κ (p - w) * gF C h Dy α i w = κ (p - w) * (Ybar h Dy α i w - m) +
      ((m - pd i (C.yR α) p) * κ (p - w) +
        κ (p - w) * (pd i (C.yR α) p - pd i (C.yR α) w)) := by
    intro w; simp only [gF]; ring
  simp_rw [e]
  have i2' : Integrable fun w => (m - pd i (C.yR α) p) * κ (p - w) := i2.const_mul _
  have i23 : Integrable fun w => (m - pd i (C.yR α) p) * κ (p - w) +
      κ (p - w) * (pd i (C.yR α) p - pd i (C.yR α) w) := i2'.add i3
  rw [integral_add i1 i23, integral_add i2' i3,
    integral_const_mul, integral_sub_left_eq_self (fun v => κ v) volume p]
  ring

/-- Lipschitz and second-derivative bounds for the regularized cone on `B̄₂`. -/
theorem yR_bounds : ∃ L B : ℝ, 0 ≤ L ∧ 0 ≤ B ∧ ∀ (α : Fin 3) (i : Fin 2),
    (∀ v ∈ closedBall (0 : E2) 2, ∀ w ∈ closedBall (0 : E2) 2,
      |pd i (C.yR α) v - pd i (C.yR α) w| ≤ L * ‖v - w‖) ∧
    ∀ j : Fin 2, ∀ v ∈ closedBall (0 : E2) 2, |pd j (pd i (C.yR α)) v| ≤ B := by
  have hc1 : ∀ (α : Fin 3) (i : Fin 2), ContDiff ℝ 1 (pd i (C.yR α)) :=
    fun α i => contDiff_one_pd (C.contDiff_yR α) i
  have hcf : Continuous fun v => ∑ α : Fin 3, ∑ i : Fin 2, ‖fderiv ℝ (pd i (C.yR α)) v‖ :=
    continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun i _ =>
      ((hc1 α i).continuous_fderiv one_ne_zero).norm
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn
    hcf.continuousOn
  have hfL : ∀ α i, ∀ v ∈ closedBall (0 : E2) 2, ‖fderiv ℝ (pd i (C.yR α)) v‖ ≤ max L 0 := by
    intro α i v hv
    have h1 := hL v hv
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖fderiv ℝ (pd i (C.yR α)) v‖ ≤
        ∑ α : Fin 3, ∑ i : Fin 2, ‖fderiv ℝ (pd i (C.yR α)) v‖ := by
      refine (Finset.single_le_sum (f := fun i : Fin 2 => ‖fderiv ℝ (pd i (C.yR α)) v‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans ?_
      exact Finset.single_le_sum (f := fun α : Fin 3 => ∑ i : Fin 2,
        ‖fderiv ℝ (pd i (C.yR α)) v‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ α)
    exact h2.trans ((le_abs_self _).trans (h1.trans (le_max_left _ _)))
  refine ⟨max L 0, max L 0, le_max_right _ _, le_max_right _ _, fun α i => ⟨?_, ?_⟩⟩
  · intro v hv w hw
    have := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => ((hc1 α i).differentiable one_ne_zero) x) (hfL α i)
      (convex_closedBall (0 : E2) 2) hw hv
    rwa [Real.norm_eq_abs] at this
  · intro j v hv
    have h1 := hfL α i v hv
    have : |pd j (pd i (C.yR α)) v| ≤ ‖fderiv ℝ (pd i (C.yR α)) v‖ := by
      unfold pd
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [PiLp.norm_single, norm_one, mul_one]
    exact this.trans h1

theorem sq_kernel_F_le {h : ℝ} (hh : 0 < h) {p : E2} {κ : E2 → ℝ} {K : ℝ} (hK : ∀ v, |κ v| ≤ K)
    (hκS : ∀ w, w ∉ Sq p h → κ (p - w) = 0) {F : E2 → ℝ}
    (hF : MemLp F 2 (volume.restrict (Sq p h))) :
    (∫ w, κ (p - w) * F w) ^ 2 ≤ K ^ 2 * h ^ 2 * ∫ w in Sq p h, F w ^ 2 := by
  have := sq_integral_le_of_bound (volume_Sq_lt_top p hh) hK p hκS hF
  rwa [volume_Sq_toReal p hh] at this

theorem sq_kernel_E_le {h : ℝ} (hh : 0 < h) {p : E2} {κ : E2 → ℝ} {K : ℝ} (hK : ∀ v, |κ v| ≤ K)
    (hκS : ∀ w, w ∉ Sq p h → κ (p - w) = 0) {g : E2 → ℝ} (hg : Continuous g) {L : ℝ}
    (_hL0 : 0 ≤ L) (hgL : ∀ w ∈ Sq p h, |g p - g w| ≤ L * h) :
    (∫ w, κ (p - w) * (g p - g w)) ^ 2 ≤ K ^ 2 * L ^ 2 * h ^ 6 := by
  have : IsFiniteMeasure (volume.restrict (Sq p h)) := ⟨by simpa using volume_Sq_lt_top p hh⟩
  have hb : ∀ᵐ w ∂(volume.restrict (Sq p h)), ‖g p - g w‖ ≤ L * h :=
    (ae_restrict_iff' (measurableSet_Sq p h)).2 (ae_of_all _ fun w hw => by
      rw [Real.norm_eq_abs]; exact hgL w hw)
  have hF : MemLp (fun w => g p - g w) 2 (volume.restrict (Sq p h)) :=
    MemLp.of_bound (continuous_const.sub hg).aestronglyMeasurable (L * h) hb
  have h1 := sq_kernel_F_le hh hK hκS hF
  have h2 : ∫ w in Sq p h, (g p - g w) ^ 2 ≤ ∫ _w in Sq p h, (L * h) ^ 2 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrableOn_const (volume_Sq_lt_top p hh).ne) ?_
    filter_upwards [hb] with w hw
    rw [Real.norm_eq_abs] at hw
    exact (sq_abs (g p - g w)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hw 2)
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_Sq_toReal p hh] at h2
  calc _ ≤ K ^ 2 * h ^ 2 * ∫ w in Sq p h, (g p - g w) ^ 2 := h1
    _ ≤ K ^ 2 * h ^ 2 * (h ^ 2 * (L * h) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = K ^ 2 * L ^ 2 * h ^ 6 := by ring

/-- **The pointwise estimate** ([CC] (8.1)). -/
theorem pointwise_bound : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {h : ℝ}, 0 < h →
    ∀ {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}, Hyp h y Dy → ∀ {p : E2},
    ‖p‖ + h < 2 →
    dO (gradU (uM ker C h y) p) ^ 2 + h ^ 2 * hessSqU (uM ker C h y) p ≤
      A * (h ^ 3)⁻¹ * (∫ z in Qc p h, dSy Dy z ^ 2) + B * h ^ 2 := by
  obtain ⟨K0, K1, hK0, hK1, hkb⟩ := kh_bounds ker
  obtain ⟨L, B2, hL, hB2, hyb⟩ := yR_bounds C
  obtain ⟨CF, hCF, hfjm⟩ := fjm_on_Qc
  refine ⟨(4 + 4 * K0 ^ 2 + 6 * K1 ^ 2) * CF + 4, 24 * K0 ^ 2 * L ^ 2 + 36 * B2 ^ 2 +
    36 * K1 ^ 2 * L ^ 2, by positivity, by positivity, ?_⟩
  intro h hh y Dy H p hp
  obtain ⟨M, hMSO, hM⟩ := hfjm hh H hp
  set Ie := ∫ z in Qc p h, ∑ α, ∑ k, (Dy α k z - M α k) ^ 2 with hIe_def
  set Id := ∫ z in Qc p h, dSy Dy z ^ 2 with hId_def
  have hId0 : 0 ≤ Id := integral_nonneg fun _ => sq_nonneg _
  have hball : closedBall p (h / 2) ⊆ ball (0 : E2) 2 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - p‖ + ‖p‖ := norm_add_le _ _
      _ < 2 := by linarith
  have hSc : Sq p h ⊆ closedBall (0 : E2) 2 :=
    (Sq_subset_ball hh hp).trans ball_subset_closedBall
  have hpc : p ∈ closedBall (0 : E2) 2 := by
    rw [mem_closedBall_zero_iff]; linarith [norm_nonneg p]
  have : IsFiniteMeasure (volume.restrict (Sq p h)) := ⟨by simpa using volume_Sq_lt_top p hh⟩
  set F : Fin 3 → Fin 2 → E2 → ℝ := fun α i w => Ybar h Dy α i w - M α (Fin.castSucc i)
    with hF_def
  have hFm : ∀ α i, MemLp (F α i) 2 (volume.restrict (Sq p h)) := fun α i =>
    (memLp_thicknessAvg_Sq hh (memLp_Qc hh H hp α (Fin.castSucc i))).sub (memLp_const _)
  have hJ : ∀ α i, ∫ w in Sq p h, F α i w ^ 2 ≤
      h⁻¹ * ∫ z in Qc p h, (Dy α (Fin.castSucc i) z - M α (Fin.castSucc i)) ^ 2 :=
    fun α i => jensen_Qc hh (memLp_Qc hh H hp α (Fin.castSucc i)) _
  set T := ∑ α, ∑ i, ∫ w in Sq p h, F α i w ^ 2 with hT_def
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hT : T ≤ h⁻¹ * Ie := by
    have hint : ∀ α k, IntegrableOn (fun z => (Dy α k z - M α k) ^ 2) (Qc p h) := by
      have : IsFiniteMeasure (volume.restrict (Qc p h)) :=
        ⟨by simpa using volume_Qc_lt_top p hh⟩
      exact fun α k => ((memLp_Qc hh H hp α k).sub (memLp_const _)).integrable_sq
    have e : Ie = ∑ α, ∑ k, ∫ z in Qc p h, (Dy α k z - M α k) ^ 2 := by
      rw [hIe_def, integral_finsetSum _ fun α _ => integrable_finsetSum _ fun k _ => hint α k]
      exact Finset.sum_congr rfl fun α _ => integral_finsetSum _ fun k _ => hint α k
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Fin.sum_univ_castSucc (f := fun k => ∫ z in Qc p h, (Dy α k z - M α k) ^ 2), mul_add,
      Finset.mul_sum]
    have hl : 0 ≤ h⁻¹ * ∫ z in Qc p h, (Dy α (Fin.last 2) z - M α (Fin.last 2)) ^ 2 :=
      mul_nonneg (inv_nonneg.2 hh.le) (integral_nonneg fun _ => sq_nonneg _)
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hJ α i
    linarith
  have hκ0S : ∀ w, w ∉ Sq p h → kh ker h (p - w) = 0 :=
    fun w hw => kh_far ker hh _ (far_of_notMem_Sq hw)
  have hκ1S : ∀ j : Fin 2, ∀ w, w ∉ Sq p h → pd j (kh ker h) (p - w) = 0 :=
    fun j w hw => pd_kh_far ker hh j _ (far_of_notMem_Sq hw)
  have hgL : ∀ α (i : Fin 2), ∀ w ∈ Sq p h, |pd i (C.yR α) p - pd i (C.yR α) w| ≤ L * h := by
    intro α i w hw
    refine ((hyb α i).1 p hpc w (hSc hw)).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [norm_sub_rev]; exact norm_sub_le_of_mem_Sq hh hw
  have hcR : ∀ α (i : Fin 2), Continuous (pd i (C.yR α)) := fun α i =>
    ((C.contDiff_yR α).continuous_fderiv (by norm_num)).clm_apply continuous_const
  -- the gradient
  have hg : ∀ α i, (pd i (uM ker C h y α) p - M α (Fin.castSucc i)) ^ 2 ≤
      2 * K0 ^ 2 * (h ^ 2)⁻¹ * (∫ w in Sq p h, F α i w ^ 2) + 2 * K0 ^ 2 * L ^ 2 * h ^ 2 := by
    intro α i
    rw [pd_uM ker C hh H α i hball, conv_gF_eq C hh H hp α i (contDiff_kh ker h).continuous
      (hasCompactSupport_kh ker hh) (fun v => (hkb h hh v).1) hκ0S (M α (Fin.castSucc i)),
      integral_kh ker hh]
    set a := ∫ w, kh ker h (p - w) * (Ybar h Dy α i w - M α (Fin.castSucc i))
    set e := ∫ w, kh ker h (p - w) * (pd i (C.yR α) p - pd i (C.yR α) w)
    have ha : a ^ 2 ≤ (K0 / h ^ 2) ^ 2 * h ^ 2 * ∫ w in Sq p h, F α i w ^ 2 :=
      sq_kernel_F_le hh (fun v => (hkb h hh v).1) hκ0S (hFm α i)
    have he : e ^ 2 ≤ (K0 / h ^ 2) ^ 2 * L ^ 2 * h ^ 6 :=
      sq_kernel_E_le hh (fun v => (hkb h hh v).1) hκ0S (hcR α i) hL (hgL α i)
    have c1 : (K0 / h ^ 2) ^ 2 * h ^ 2 = K0 ^ 2 * (h ^ 2)⁻¹ := by field_simp
    have c2 : (K0 / h ^ 2) ^ 2 * L ^ 2 * h ^ 6 = K0 ^ 2 * L ^ 2 * h ^ 2 := by field_simp
    rw [c1] at ha; rw [c2] at he
    have : pd i (C.yR α) p + (a + (M α (Fin.castSucc i) - pd i (C.yR α) p) * 1 + e) -
        M α (Fin.castSucc i) = a + e := by ring
    rw [this]
    have hae : (a + e) ^ 2 ≤ 2 * a ^ 2 + 2 * e ^ 2 := by nlinarith [sq_nonneg (a - e)]
    linarith
  -- the Hessian
  have hH : ∀ α (i j : Fin 2), (pd j (pd i (uM ker C h y α)) p) ^ 2 ≤
      3 * B2 ^ 2 + 3 * K1 ^ 2 * (h ^ 4)⁻¹ * (∫ w in Sq p h, F α i w ^ 2) + 3 * K1 ^ 2 * L ^ 2 := by
    intro α i j
    rw [pd_pd_uM ker C hh H α i j hball, conv_gF_eq C hh H hp α i
      (contDiff_pd_smooth (contDiff_kh ker h) j).continuous
      ((hasCompactSupport_kh ker hh).fderiv_apply (𝕜 := ℝ) _) (fun v => (hkb h hh v).2 j)
      (hκ1S j) (M α (Fin.castSucc i)),
      integral_pd_eq_zero (contDiff_kh ker h) (hasCompactSupport_kh ker hh) j, mul_zero, add_zero]
    have hb := (hyb α i).2 j p hpc
    set a := ∫ w, pd j (kh ker h) (p - w) * (Ybar h Dy α i w - M α (Fin.castSucc i))
    set e := ∫ w, pd j (kh ker h) (p - w) * (pd i (C.yR α) p - pd i (C.yR α) w)
    have ha : a ^ 2 ≤ (K1 / h ^ 3) ^ 2 * h ^ 2 * ∫ w in Sq p h, F α i w ^ 2 :=
      sq_kernel_F_le hh (fun v => (hkb h hh v).2 j) (hκ1S j) (hFm α i)
    have he : e ^ 2 ≤ (K1 / h ^ 3) ^ 2 * L ^ 2 * h ^ 6 :=
      sq_kernel_E_le hh (fun v => (hkb h hh v).2 j) (hκ1S j) (hcR α i) hL (hgL α i)
    set b := pd j (pd i (C.yR α)) p
    have c1 : (K1 / h ^ 3) ^ 2 * h ^ 2 = K1 ^ 2 * (h ^ 4)⁻¹ := by field_simp
    have c2 : (K1 / h ^ 3) ^ 2 * L ^ 2 * h ^ 6 = K1 ^ 2 * L ^ 2 := by field_simp
    rw [c1] at ha; rw [c2] at he
    have hb2 : b ^ 2 ≤ B2 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hae : (b + a + e) ^ 2 ≤ 3 * b ^ 2 + 3 * a ^ 2 + 3 * e ^ 2 := by
      nlinarith [sq_nonneg (a - e), sq_nonneg (a - b), sq_nonneg (b - e)]
    linarith
  -- the distance of `Du(p)` to `O(2,3)`
  set dM := infDist (toE9 M) SO3 with hdM_def
  have hdM : h ^ 3 * dM ^ 2 ≤ 2 * Ie + 2 * Id := by
    have hIe0 : 0 ≤ Ie := integral_nonneg fun _ => by positivity
    rw [hdM_def, infDist_zero_of_mem hMSO]; nlinarith
  set D := dist (gradU (uM ker C h y) p) (toE6 M) with hD_def
  have hD : D ^ 2 = ∑ i : Fin 2, ∑ α : Fin 3,
      (pd i (uM ker C h y α) p - M α (Fin.castSucc i)) ^ 2 := by
    rw [hD_def, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
    simp [gradU_apply, toE6, Real.dist_eq, sq_abs]
  have hdO : dO (gradU (uM ker C h y) p) ≤ dM + D :=
    infDist_le_infDist_add_dist.trans (add_le_add_left (dO_toE6_le M) _)
  have hdO0 : 0 ≤ dO (gradU (uM ker C h y) p) := infDist_nonneg
  have hdM0 : 0 ≤ dM := infDist_nonneg
  have hD0 : 0 ≤ D := dist_nonneg
  have hdO2 : dO (gradU (uM ker C h y) p) ^ 2 ≤ 2 * dM ^ 2 + 2 * D ^ 2 := by
    nlinarith [sq_nonneg (dM - D)]
  have hD2 : D ^ 2 ≤ 2 * K0 ^ 2 * ((h ^ 2)⁻¹ * T) + 12 * K0 ^ 2 * L ^ 2 * h ^ 2 := by
    rw [hD]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ => hg α i).trans
      (le_of_eq ?_)
    simp only [hT_def, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  have hHs : hessSqU (uM ker C h y) p ≤
      36 * B2 ^ 2 + 36 * K1 ^ 2 * L ^ 2 + 6 * K1 ^ 2 * ((h ^ 4)⁻¹ * T) := by
    unfold hessSqU hessSq
    refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => hH α j i).trans (le_of_eq ?_)
    simp only [hT_def, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  -- bookkeeping in `h`
  have hh3 : (h ^ 3)⁻¹ * (h ^ 3 * dM ^ 2) = dM ^ 2 := by field_simp
  have hdM' : dM ^ 2 ≤ 2 * ((h ^ 3)⁻¹ * Ie) + 2 * ((h ^ 3)⁻¹ * Id) := by
    rw [← hh3]
    have := mul_le_mul_of_nonneg_left hdM (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ h ^ 3))
    linarith
  have hW : (h ^ 2)⁻¹ * T ≤ (h ^ 3)⁻¹ * Ie := by
    have := mul_le_mul_of_nonneg_left hT (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ h ^ 2))
    have e : (h ^ 2)⁻¹ * (h⁻¹ * Ie) = (h ^ 3)⁻¹ * Ie := by field_simp
    linarith
  have hW' : h ^ 2 * ((h ^ 4)⁻¹ * T) = (h ^ 2)⁻¹ * T := by field_simp
  have hX : (h ^ 3)⁻¹ * Ie ≤ CF * ((h ^ 3)⁻¹ * Id) := by
    have := mul_le_mul_of_nonneg_left hM (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ h ^ 3))
    linarith
  have hH2 : h ^ 2 * hessSqU (uM ker C h y) p ≤
      (36 * B2 ^ 2 + 36 * K1 ^ 2 * L ^ 2) * h ^ 2 + 6 * K1 ^ 2 * ((h ^ 2)⁻¹ * T) :=
    calc h ^ 2 * hessSqU (uM ker C h y) p ≤
        h ^ 2 * (36 * B2 ^ 2 + 36 * K1 ^ 2 * L ^ 2 + 6 * K1 ^ 2 * ((h ^ 4)⁻¹ * T)) :=
          mul_le_mul_of_nonneg_left hHs (by positivity)
      _ = _ := by rw [← hW']; ring
  generalize (h ^ 2)⁻¹ * T = W at hW hD2 hH2
  generalize (h ^ 3)⁻¹ * Ie = X at hW hX hdM'
  have hK0W : K0 ^ 2 * W ≤ K0 ^ 2 * (CF * ((h ^ 3)⁻¹ * Id)) :=
    mul_le_mul_of_nonneg_left (hW.trans hX) (sq_nonneg _)
  have hK1W : K1 ^ 2 * W ≤ K1 ^ 2 * (CF * ((h ^ 3)⁻¹ * Id)) :=
    mul_le_mul_of_nonneg_left (hW.trans hX) (sq_nonneg _)
  have hA : ((4 + 4 * K0 ^ 2 + 6 * K1 ^ 2) * CF + 4) * (h ^ 3)⁻¹ * Id =
      ((4 + 4 * K0 ^ 2 + 6 * K1 ^ 2) * CF + 4) * ((h ^ 3)⁻¹ * Id) := by ring
  rw [hA]
  generalize (h ^ 3)⁻¹ * Id = Y at hX hdM' hK0W hK1W ⊢
  nlinarith

end ThreeD
end ClampedCone
