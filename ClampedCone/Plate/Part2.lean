/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Part1
/-!
# Proof of [CC] Theorem 2.1, part 2: the membrane identity

The identity `Det(U) = -½ curl curl (g - Id)` ([CC] (U3)) in weak form for `U ∈ C²_c`
(`integral_mul_DetU`), proved by approximation with `P_{[m,m+1)} U` (a smooth map) as in
`FvK/Part2`, and the resulting dual bound `abs_integral_mul_DetU_le`:
`|∫ φ Det U| ≤ 6H(3|Y|^{1/2}‖e‖₂ + ‖e‖₂²)` if `|D²φ| ≤ H` vanishes off `Y` and
`|g - Id| ≤ 3e(3 + e)` on `Y`. This pointwise bound replaces the splitting `g - Id = G₁ + G₂`
of (U3).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Plate

/-! ### Uniform approximation -/

theorem pd_const_fun (c : ℝ) (i : Fin 2) : pd i (fun _ : E2 => c) = fun _ => 0 := by
  funext x; simp [pd]

/-! ### `det D²U = -curl curl (½ ∇U ⊗ ∇U)` for `U ∈ C²_c` -/

/-! ### The plate form: `Det U = -½ curl curl (g - Id)` -/

/-- `∫ ∂ᵢ∂ᵢφ = 0` for `φ ∈ C²_c`. -/
theorem integral_pd_pd_self {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (i : Fin 2) : ∫ x, pd i (pd i φ) x = 0 := by
  have h := integral_mul_pd_eq_neg (contDiff_one_pd hφ i) (hasCompactSupport_pd hφc i)
    (contDiff_const (c := (1 : ℝ))) i
  rw [pd_const_fun] at h
  simp only [mul_zero, integral_zero, mul_one] at h
  linarith

/-- **[CC] (U3)**: `∫ φ Det U = -½ ∫ (g - Id) : cof D²φ` for `U ∈ C²_c`, `φ ∈ C^∞_c`. -/
theorem integral_mul_DetU (ker : Kernel) {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α))
    (hUc : ∀ α, HasCompactSupport (U α)) {φ : E2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, φ x * DetU U x = -(1 / 2) * ∫ x, cofDotS (fun y => gmet U 0 0 y - 1) (gmet U 0 1)
      (fun y => gmet U 1 1 y - 1) φ x := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hcd : ∀ α, Continuous (hessDet (U α)) := fun α => by
    unfold hessDet
    exact ((continuous_pd_pd (hU α) 0 0).mul (continuous_pd_pd (hU α) 1 1)).sub
      ((continuous_pd_pd (hU α) 0 1).mul (continuous_pd_pd (hU α) 1 0))
  have hi1 : ∀ α, Integrable fun x => φ x * hessDet (U α) x := fun α =>
    (hφ2.continuous.mul (hcd α)).integrable_of_hasCompactSupport hφc.mul_right
  have hqc : ∀ α, HasCompactSupport (quadDot (U α) φ) := fun α =>
    HasCompactSupport.intro hφc fun x hx => by
      simp [quadDot, cofDotS, pd_pd_eq_zero_of_notMem_tsupport hx]
  have hi2 : ∀ α, Integrable (quadDot (U α) φ) := fun α =>
    (continuous_quadDot ((hU α).of_le (by norm_num)) hφ2).integrable_of_hasCompactSupport (hqc α)
  have e1 : ∫ x, φ x * DetU U x = ∑ α, ∫ x, φ x * hessDet (U α) x := by
    rw [← integral_finsetSum _ fun α _ => hi1 α]
    congr 1; funext x; simp only [DetU, Finset.mul_sum]
  rw [e1]
  simp only [integral_hessDet_C2 ker (hU _) (hUc _) hφ hφc]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun α _ => hi2 α]
  have hp : ∀ i, Integrable fun x => pd i (pd i φ) x := fun i =>
    (continuous_pd_pd hφ2 i i).integrable_of_hasCompactSupport (hasCompactSupport_pd_pd hφc i i)
  have hc2 : Continuous (cofDotS (fun y => gmet U 0 0 y - 1) (gmet U 0 1)
      (fun y => gmet U 1 1 y - 1) φ) := by
    have hg : ∀ a b, Continuous (gmet U a b) := fun a b =>
      continuous_finsetSum _ fun α _ => (continuous_pd_of_C1 ((hU α).of_le (by norm_num)) a).mul
        (continuous_pd_of_C1 ((hU α).of_le (by norm_num)) b)
    unfold cofDotS
    exact ((((hg 0 0).sub continuous_const).mul (continuous_pd_pd hφ2 1 1)).sub
      ((continuous_const.mul (hg 0 1)).mul (continuous_pd_pd hφ2 0 1))).add
      (((hg 1 1).sub continuous_const).mul (continuous_pd_pd hφ2 0 0))
  have hc2i : Integrable (cofDotS (fun y => gmet U 0 0 y - 1) (gmet U 0 1)
      (fun y => gmet U 1 1 y - 1) φ) :=
    hc2.integrable_of_hasCompactSupport (HasCompactSupport.intro hφc fun x hx => by
      simp [cofDotS, pd_pd_eq_zero_of_notMem_tsupport hx])
  have e2 : (fun x => ∑ α, quadDot (U α) φ x) = fun x =>
      (1 / 2) * cofDotS (fun y => gmet U 0 0 y - 1) (gmet U 0 1) (fun y => gmet U 1 1 y - 1) φ x
        + (1 / 2) * (pd 1 (pd 1 φ) x + pd 0 (pd 0 φ) x) := by
    funext x
    simp only [quadDot, cofDotS, gmet, Fin.sum_univ_three]
    ring
  have j1 : Integrable (fun x => (1 / 2 : ℝ) * cofDotS (fun y => gmet U 0 0 y - 1) (gmet U 0 1)
      (fun y => gmet U 1 1 y - 1) φ x) := hc2i.const_mul _
  have j2 : Integrable (fun x => (1 / 2 : ℝ) * (pd 1 (pd 1 φ) x + pd 0 (pd 0 φ) x)) :=
    ((hp 1).add (hp 0)).const_mul _
  rw [e2, integral_add j1 j2,
    integral_const_mul, integral_const_mul, integral_add (hp 1) (hp 0),
    integral_pd_pd_self hφ2 hφc 1, integral_pd_pd_self hφ2 hφc 0]
  ring

/-- `|S : cof D²φ| ≤ (|S₀₀| + 2|S₀₁| + |S₁₁|) H` if `|∂ₐ∂_bφ| ≤ H`. -/
theorem abs_cofDotS_le_H {S₀₀ S₀₁ S₁₁ φ : E2 → ℝ} {H : ℝ} {x : E2}
    (hH : ∀ a b, |pd a (pd b φ) x| ≤ H) :
    |cofDotS S₀₀ S₀₁ S₁₁ φ x| ≤ (|S₀₀ x| + 2 * |S₀₁ x| + |S₁₁ x|) * H := by
  unfold cofDotS
  have a1 := mul_le_mul_of_nonneg_left (hH 1 1) (abs_nonneg (S₀₀ x))
  have a2 := mul_le_mul_of_nonneg_left (hH 0 1) (abs_nonneg (S₀₁ x))
  have a3 := mul_le_mul_of_nonneg_left (hH 0 0) (abs_nonneg (S₁₁ x))
  calc |S₀₀ x * pd 1 (pd 1 φ) x - 2 * S₀₁ x * pd 0 (pd 1 φ) x + S₁₁ x * pd 0 (pd 0 φ) x|
      ≤ |S₀₀ x * pd 1 (pd 1 φ) x| + |2 * S₀₁ x * pd 0 (pd 1 φ) x| +
          |S₁₁ x * pd 0 (pd 0 φ) x| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
        nlinarith

/-- **The membrane bound** ([CC] §7.2, Step 4): if `D²φ` vanishes off `Y`, `|D²φ| ≤ H`, and
`|g - Id| ≤ 3e(3 + e)` on `Y`, then `|∫ φ Det U| ≤ 6H(3|Y|^{1/2}‖e‖₂ + ‖e‖₂²)`. -/
theorem abs_integral_mul_DetU_le (ker : Kernel) {U : Fin 3 → E2 → ℝ}
    (hU : ∀ α, ContDiff ℝ 2 (U α)) (hUc : ∀ α, HasCompactSupport (U α)) {φ : E2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {Y : Set E2} (hY : IsCompact Y)
    (hφY : ∀ x ∉ Y, ∀ a b, pd a (pd b φ) x = 0) {H : ℝ} (hH : ∀ a b x, |pd a (pd b φ) x| ≤ H)
    {e : E2 → ℝ} (he : Continuous e) (hec : HasCompactSupport e) (he0 : ∀ y, 0 ≤ e y)
    (hmet : ∀ y ∈ Y, ∀ a b, |gmet U a b y - kron a b| ≤ 3 * e y * (3 + e y)) :
    |∫ x, φ x * DetU U x| ≤ 6 * H * (3 * √(volume.real Y) * √(∫ y, e y ^ 2) + ∫ y, e y ^ 2) := by
  have hH0 : 0 ≤ H := le_trans (abs_nonneg _) (hH 0 0 0)
  rw [integral_mul_DetU ker hU hUc hφ hφc]
  set f := cofDotS (fun y => gmet U 0 0 y - 1) (gmet U 0 1) (fun y => gmet U 1 1 y - 1) φ
  have hf0 : ∀ x ∉ Y, f x = 0 := fun x hx => by
    simp [f, cofDotS, hφY x hx]
  have hfb : ∀ x ∈ Y, |f x| ≤ 12 * H * (3 * e x + e x ^ 2) := fun x hx => by
    refine (abs_cofDotS_le_H fun a b => hH a b x).trans ?_
    have m00 := hmet x hx 0 0
    have m01 := hmet x hx 0 1
    have m11 := hmet x hx 1 1
    simp only [kron, ite_true, show (0 : Fin 2) ≠ 1 by decide, ite_false, sub_zero] at m00 m01 m11
    have : |gmet U 0 0 x - 1| + 2 * |gmet U 0 1 x| + |gmet U 1 1 x - 1| ≤
        12 * (3 * e x + e x ^ 2) := by linarith
    have := mul_le_mul_of_nonneg_right this hH0
    linarith
  have hc : Continuous fun x => 12 * H * (3 * e x + e x ^ 2) :=
    continuous_const.mul ((continuous_const.mul he).add (he.pow 2))
  have hYi : ∀ {u : E2 → ℝ}, Continuous u → IntegrableOn u Y := fun hu =>
    hu.continuousOn.integrableOn_compact hY
  have hg : ∀ a b, Continuous (gmet U a b) := fun a b =>
    continuous_finsetSum _ fun α _ => (continuous_pd_of_C1 ((hU α).of_le (by norm_num)) a).mul
      (continuous_pd_of_C1 ((hU α).of_le (by norm_num)) b)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hfc : Continuous f := by
    simp only [f, cofDotS]
    exact ((((hg 0 0).sub continuous_const).mul (continuous_pd_pd hφ2 1 1)).sub
      ((continuous_const.mul (hg 0 1)).mul (continuous_pd_pd hφ2 0 1))).add
      (((hg 1 1).sub continuous_const).mul (continuous_pd_pd hφ2 0 0))
  have h1 : |∫ x, f x| ≤ ∫ x in Y, 12 * H * (3 * e x + e x ^ 2) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0]
    exact (abs_integral_le_integral_abs).trans (setIntegral_mono_on (hYi hfc).abs (hYi hc)
      hY.measurableSet fun x hx => hfb x hx)
  have he2c : Continuous fun y => e y ^ 2 := he.pow 2
  have he2s : HasCompactSupport fun y => e y ^ 2 :=
    hec.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have he2 : Integrable (fun y => e y ^ 2) volume := he2c.integrable_of_hasCompactSupport he2s
  have hcs : ∫ x in Y, e x ≤ √(volume.real Y) * √(∫ y, e y ^ 2) := by
    have := setIntegral_mul_le_sqrt hY continuous_const he (fun _ => zero_le_one) he0
    simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one] at this
    refine this.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    exact setIntegral_le_integral he2 (Eventually.of_forall fun _ => sq_nonneg _)
  have hY2 : ∫ x in Y, e x ^ 2 ≤ ∫ y, e y ^ 2 :=
    setIntegral_le_integral he2 (Eventually.of_forall fun _ => sq_nonneg _)
  have e3 : ∫ x in Y, 12 * H * (3 * e x + e x ^ 2) =
      12 * H * (3 * ∫ x in Y, e x) + 12 * H * ∫ x in Y, e x ^ 2 := by
    have i1 : IntegrableOn (fun x => 3 * e x) Y := hYi (continuous_const.mul he)
    have i2 : IntegrableOn (fun x => e x ^ 2) Y := hYi (he.pow 2)
    rw [integral_const_mul, integral_add i1 i2, integral_const_mul]
    ring
  have ea : |-(1 / 2 : ℝ) * ∫ x, f x| = (1 / 2) * |∫ x, f x| := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [ea]
  rw [e3] at h1
  have k1 := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 36 * H)
  have k2 := mul_le_mul_of_nonneg_left hY2 (by positivity : (0 : ℝ) ≤ 12 * H)
  linarith

end ClampedCone.Plate
