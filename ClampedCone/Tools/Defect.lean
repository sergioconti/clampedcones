/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.OneStep
import ClampedCone.Tools.Taylor
/-!
# Defects ([CC] Lemma 4.4)

For `F ∈ C²_c`, `F_m = P_{[m,N)} F` and `δ_m = ‖D²F_{m+1}‖² - ‖D²F_m‖²` (`defect`):
`δ_m = ∫ Var^ω_m(D²F_{m+1}) ≥ 0` (`defect_eq`), [CC] Lemma 4.4(i) as a finite sum
(`sum_defect_le`), (ii)–(iv) (`defect_bounds`), and the remainder `r_N(F)` of the finest band
(`finest_band_eq`, `tendsto_finestRem`). The constant `C_F` comes from `Kernel.glaeser`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

namespace Charge

theorem hessSq_eq_sum (f : E2 → ℝ) (x : E2) : hessSq f x = ∑ ι, hessF f ι x ^ 2 := by
  simp [hessSq, hessF, Fintype.sum_prod_type]

theorem hasCompactSupport_hessF {G : E2 → ℝ} (hGc : HasCompactSupport G) (ι : Fin 2 × Fin 2) :
    HasCompactSupport (hessF G ι) := hasCompactSupport_pd_pd hGc ι.1 ι.2

theorem hasCompactSupport_sum_sq {ι : Type*} [Fintype ι] {φ : ι → E2 → ℝ}
    (hφc : ∀ i, HasCompactSupport (φ i)) : HasCompactSupport fun y => ∑ i, φ i y ^ 2 := by
  have : (fun y => ∑ i, φ i y ^ 2) = ∑ i, fun y => φ i y ^ 2 := by funext y; simp
  rw [this]
  exact HasCompactSupport.finset_sum fun i _ =>
    (hφc i).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)

theorem integrable_sum_sq {ι : Type*} [Fintype ι] {φ : ι → E2 → ℝ} (hφ : ∀ i, Continuous (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)) : Integrable fun y => ∑ i, φ i y ^ 2 :=
  (continuous_finsetSum _ fun i _ => (hφ i).pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_sum_sq hφc)

/-- `δ_m` for `m < N`, as an integral of the local variance. -/
theorem defect_eq (ker : Kernel) {m N : ℕ} (h : m < N) {F : E2 → ℝ} (hF : ContDiff ℝ 2 F)
    (hFc : HasCompactSupport F) :
    defect ker m N F = ∫ x, varW ker m (hessF (Pm ker (m + 1) N F)) x := by
  set G := Pm ker (m + 1) N F
  have hG : ContDiff ℝ 2 G := contDiff_two_Pm ker _ _ hF
  have hGc : HasCompactSupport G := hasCompactSupport_Pm ker _ _ hFc
  have hFm : Pm ker m N F = mollStep ker m G := Pm_of_lt ker h F
  have cA := continuous_hessF hG
  have sA := hasCompactSupport_hessF hGc
  have e1 : ∀ x, hessSq (Pm ker m N F) x = ∑ ι, mollStep ker m (hessF G ι) x ^ 2 := fun x => by
    rw [hFm, hessSq_eq_sum]
    exact Finset.sum_congr rfl fun ι _ => by rw [hessF_mollStep ker m hG]
  unfold defect
  rw [show hessSq (Pm ker m N F) = _ from funext e1,
    show hessSq G = _ from funext (hessSq_eq_sum G),
    show varW ker m (hessF G) = _ from funext (varW_eq ker m cA)]
  beta_reduce
  have i1 : Integrable fun x => mollStep ker m (fun y => ∑ i, hessF G i y ^ 2) x :=
    (continuous_mollStep ker m (continuous_finsetSum _ fun ι _ =>
      (cA ι).pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_mollStep ker m (hasCompactSupport_sum_sq sA))
  have i2 : Integrable fun x => ∑ i, mollStep ker m (hessF G i) x ^ 2 :=
    integrable_sum_sq (fun ι => continuous_mollStep ker m (cA ι))
      (fun ι => hasCompactSupport_mollStep ker m (sA ι))
  rw [integral_sub i1 i2, integral_mollStep ker m (f := fun y => ∑ i, hessF G i y ^ 2)
    (continuous_finsetSum _ fun ι _ => (cA ι).pow 2) (hasCompactSupport_sum_sq sA)]

theorem integrable_sq_sub {f g : E2 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Integrable fun x => (f x - g x) ^ 2 := by
  have h : HasCompactSupport fun x => f x - g x := hfc.sub hgc
  have h2 : HasCompactSupport fun x => (f x - g x) ^ 2 :=
    h.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  exact ((hf.sub hg).pow 2).integrable_of_hasCompactSupport h2

theorem thickening_univ' {δ : ℝ} (hδ : 0 < δ) : thickening δ (univ : Set E2) = univ :=
  Set.eq_univ_of_univ_subset (self_subset_thickening hδ univ)

/-- Pointwise form of [CC] Lemma 4.4(ii): with the derivative on the kernel and Glaeser's
inequality, `ε_m² |∂ᵢ(ω_m * A)(x)|² ≤ G π/16 ∫ ω_m(x-y) |A(y) - ω_m * A(x)|² dy`. -/
theorem sq_pd_mollStep_le (ker : Kernel) {Gl : ℝ} (hGl0 : 0 ≤ Gl)
    (hGl : ∀ (m : ℕ) (x : E2), ‖fderiv ℝ (ker.scaled m) x‖ ^ 2 ≤ Gl * 16 ^ m * ker.scaled m x)
    (m : ℕ) {A : E2 → ℝ} (hA : Continuous A) (i : Fin 2) (x : E2) :
    epsM m ^ 2 * pd i (mollStep ker m A) x ^ 2 ≤
      Gl * π / 16 * ∫ y, ker.scaled m (x - y) * (A y - mollStep ker m A x) ^ 2 := by
  set K := ker.scaled m
  set a := mollStep ker m A x
  set r := epsM m / 4
  set χ : E2 → ℝ := (closedBall (0 : E2) r).indicator 1
  set C := Gl * 16 ^ m
  set V := ∫ y, K (x - y) * (A y - a) ^ 2
  have hK1 : ContDiff ℝ 1 K := (ker.contDiff_scaled m).of_le (by simp)
  have hKc : HasCompactSupport K := ker.hasCompactSupport_scaled m
  have cdK : Continuous (pd i K) := continuous_pd_of_C1 hK1 i
  have sdK : HasCompactSupport (pd i K) := hasCompactSupport_pd hKc i
  have hr : 0 ≤ r := by unfold r; linarith [epsM_pos m]
  have hC : 0 ≤ C := by positivity
  -- the derivative falls on the kernel, and `∫ ∂ᵢω_m = 0`
  have e1 : pd i (mollStep ker m A) x = ∫ y, pd i K (x - y) * (A y - a) := by
    have h1 := pd_conv_kernel hK1 hKc hA i x
    have h0 : ∫ y, pd i K (x - y) * 1 = 0 := by
      have h2 := pd_conv_kernel hK1 hKc (g := fun _ => (1 : ℝ)) continuous_const i x
      have hc : conv K (fun _ => (1 : ℝ)) = fun _ => 1 := by
        funext z; rw [conv_eq]; simp [K, integral_kernel_sub, ker.integral_scaled]
      rw [hc] at h2
      rw [← h2]
      unfold pd
      simp
    simp_rw [mul_sub]
    rw [integral_sub (integrable_kernel_mul cdK sdK hA x)
      (integrable_kernel_mul cdK sdK continuous_const x)]
    have e3 : ∫ y, pd i K (x - y) * a = 0 := by
      have : (fun y => pd i K (x - y) * a) = fun y => a * (pd i K (x - y) * 1) := by
        funext y; ring
      rw [this, integral_const_mul, h0, mul_zero]
    rw [e3, sub_zero]
    exact h1
  -- the pointwise bound on `∂ᵢω_m`
  have hpt : ∀ z, |pd i K z| ≤ √(C * χ z) * √(K z) := by
    intro z
    have hg : ‖fderiv ℝ K z‖ ^ 2 ≤ C * K z := hGl m z
    have hpd : |pd i K z| ≤ ‖fderiv ℝ K z‖ := by
      unfold pd
      calc |fderiv ℝ K z (EuclideanSpace.single i 1)| =
          ‖fderiv ℝ K z (EuclideanSpace.single i 1)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ K z‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ K z‖ := by rw [PiLp.norm_single, norm_one, mul_one]
    by_cases hz : z ∈ closedBall (0 : E2) r
    · have hχ : χ z = 1 := by simp [χ, hz]
      rw [hχ, mul_one, ← Real.sqrt_mul hC]
      calc |pd i K z| ≤ ‖fderiv ℝ K z‖ := hpd
        _ = √(‖fderiv ℝ K z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(C * K z) := Real.sqrt_le_sqrt hg
    · have hK0 : K z = 0 := ker.scaled_eq_zero m (le_of_lt (not_le.1 (by simpa using hz)))
      have : ‖fderiv ℝ K z‖ ^ 2 ≤ 0 := by rw [hK0, mul_zero] at hg; exact hg
      have : ‖fderiv ℝ K z‖ = 0 := by nlinarith [norm_nonneg (fderiv ℝ K z)]
      rw [hK0, Real.sqrt_zero, mul_zero]
      linarith
  -- integrated form
  have iχ : Integrable fun y => χ (x - y) := by
    have : Integrable χ := (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top (x := (0 : E2)) (r := r)).ne)
    exact this.comp_sub_left x
  have iV : Integrable fun y => K (x - y) * (A y - a) ^ 2 :=
    integrable_kernel_mul (ker.continuous_scaled m) hKc ((hA.sub continuous_const).pow 2) x
  have hvol : ∫ y, χ (x - y) = r ^ 2 * π := by
    rw [integral_sub_left_eq_self (fun y => χ y) volume x, integral_indicator_one
      measurableSet_closedBall, volume_closedBall_real r hr]
  have key : ∀ t : ℝ, 0 < t → |∫ y, pd i K (x - y) * (A y - a)| ≤
      (t * (C * (r ^ 2 * π)) + V / t) / 2 := by
    intro t ht
    have hint : Integrable fun y => t / 2 * (C * χ (x - y)) + 1 / (2 * t) *
        (K (x - y) * (A y - a) ^ 2) :=
      (iχ.const_mul C).const_mul _ |>.add (iV.const_mul _)
    calc |∫ y, pd i K (x - y) * (A y - a)| ≤ ∫ y, |pd i K (x - y) * (A y - a)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, (t / 2 * (C * χ (x - y)) + 1 / (2 * t) * (K (x - y) * (A y - a) ^ 2)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) hint
            (Eventually.of_forall fun y => ?_)
          change |pd i K (x - y) * (A y - a)| ≤
            t / 2 * (C * χ (x - y)) + 1 / (2 * t) * (K (x - y) * (A y - a) ^ 2)
          have hχ0 : 0 ≤ χ (x - y) := by
            simp only [χ]; exact indicator_nonneg (fun _ _ => zero_le_one) _
          have hK0 : 0 ≤ K (x - y) := ker.scaled_nonneg m _
          have h1 := sqrt_mul_sqrt_le (mul_nonneg hC hχ0) (mul_nonneg hK0 (sq_nonneg (A y - a))) ht
          rw [Real.sqrt_mul hK0, Real.sqrt_sq_eq_abs] at h1
          rw [abs_mul]
          calc |pd i K (x - y)| * |A y - a| ≤ √(C * χ (x - y)) * √(K (x - y)) * |A y - a| :=
                mul_le_mul_of_nonneg_right (hpt _) (abs_nonneg _)
            _ = √(C * χ (x - y)) * (√(K (x - y)) * |A y - a|) := by ring
            _ ≤ (t * (C * χ (x - y)) + K (x - y) * (A y - a) ^ 2 / t) / 2 := h1
            _ = _ := by field_simp
      _ = _ := by
          rw [integral_add ((iχ.const_mul C).const_mul _) (iV.const_mul _), integral_const_mul,
            integral_const_mul, integral_const_mul, hvol]
          field_simp
          rfl
  have h2 := le_sqrt_mul_sqrt (by positivity) (integral_nonneg fun y =>
    mul_nonneg (ker.scaled_nonneg m _) (sq_nonneg _)) key
  have h3 : pd i (mollStep ker m A) x ^ 2 ≤ C * (r ^ 2 * π) * V := by
    rw [e1]
    have h4 : 0 ≤ √(C * (r ^ 2 * π)) * √V := by positivity
    calc (∫ y, pd i K (x - y) * (A y - a)) ^ 2 = |∫ y, pd i K (x - y) * (A y - a)| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (√(C * (r ^ 2 * π)) * √V) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = C * (r ^ 2 * π) * V := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (integral_nonneg fun y =>
            mul_nonneg (ker.scaled_nonneg m _) (sq_nonneg _))]
  have hε : epsM m ^ 2 * (C * (r ^ 2 * π)) = Gl * π / 16 := by
    have h16 : (16 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 4 = 1 := by
      rw [← pow_mul, mul_comm m 4, pow_mul, ← mul_pow]; norm_num
    simp only [C, r, epsM]
    linear_combination Gl * π / 16 * h16
  have hV0 : 0 ≤ V := integral_nonneg fun y => mul_nonneg (ker.scaled_nonneg m _) (sq_nonneg _)
  calc epsM m ^ 2 * pd i (mollStep ker m A) x ^ 2 ≤ epsM m ^ 2 * (C * (r ^ 2 * π) * V) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = Gl * π / 16 * V := by rw [← hε]; ring

theorem epsM_succ_sq (m : ℕ) : epsM m ^ 2 = 4 * epsM (m + 1) ^ 2 := by
  unfold epsM; rw [pow_succ]; ring

/-- [CC] Lemma 4.4(ii) with the constant `G π / 8`. -/
theorem defect_ii (ker : Kernel) {Gl : ℝ} (hGl0 : 0 ≤ Gl)
    (hGl : ∀ (m : ℕ) (x : E2), ‖fderiv ℝ (ker.scaled m) x‖ ^ 2 ≤ Gl * 16 ^ m * ker.scaled m x)
    {F : E2 → ℝ} (hF : ContDiff ℝ 2 F) (hFc : HasCompactSupport F) {m N : ℕ} (h : m < N) :
    epsM m ^ 2 * ∫ x, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        pd i (pd j (pd k (Pm ker m N F))) x ^ 2 ≤ Gl * π / 8 * defect ker m N F := by
  set G := Pm ker (m + 1) N F
  have hG : ContDiff ℝ 2 G := contDiff_two_Pm ker _ _ hF
  have hGc : HasCompactSupport G := hasCompactSupport_Pm ker _ _ hFc
  have hFm : Pm ker m N F = mollStep ker m G := Pm_of_lt ker h F
  rw [defect_eq ker h hF hFc, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
    ((integrable_varW ker m (continuous_hessF hG) (hasCompactSupport_hessF hGc)).const_mul _)
    (Eventually.of_forall fun x => ?_)
  change epsM m ^ 2 * ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      pd i (pd j (pd k (Pm ker m N F))) x ^ 2 ≤ Gl * π / 8 * varW ker m (hessF G) x
  have e : ∀ i j k : Fin 2, pd i (pd j (pd k (Pm ker m N F))) x =
      pd i (mollStep ker m (hessF G (j, k))) x := fun i j k => by
    rw [hFm, pd_pd_mollStep ker m hG j k]; rfl
  simp_rw [e]
  have hv : varW ker m (hessF G) x = ∑ ι, ∫ y, ker.scaled m (x - y) *
      (hessF G ι y - mollStep ker m (hessF G ι) x) ^ 2 := by
    unfold varW
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ fun ι _ => integrable_kernel_mul (ker.continuous_scaled m)
      (ker.hasCompactSupport_scaled m) (((continuous_hessF hG ι).sub continuous_const).pow 2) x
  rw [hv]
  have L : epsM m ^ 2 * ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      pd i (mollStep ker m (hessF G (j, k))) x ^ 2 =
      ∑ i : Fin 2, ∑ ι, epsM m ^ 2 * pd i (mollStep ker m (hessF G ι)) x ^ 2 := by
    simp only [Finset.mul_sum, Fintype.sum_prod_type]
  rw [L]
  calc ∑ i : Fin 2, ∑ ι, epsM m ^ 2 * pd i (mollStep ker m (hessF G ι)) x ^ 2
      ≤ ∑ i : Fin 2, ∑ ι, Gl * π / 16 * ∫ y, ker.scaled m (x - y) *
          (hessF G ι y - mollStep ker m (hessF G ι) x) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ι _ =>
          sq_pd_mollStep_le ker hGl0 hGl m (continuous_hessF hG ι) i x
    _ = Gl * π / 8 * ∑ ι, ∫ y, ker.scaled m (x - y) *
          (hessF G ι y - mollStep ker m (hessF G ι) x) ^ 2 := by
        rw [Fin.sum_univ_two, ← Finset.mul_sum]; ring

theorem sum_third_eq (G : E2 → ℝ) (x : E2) :
    ∑ ι : Fin 2 × Fin 2, (pd 0 (hessF G ι) x ^ 2 + pd 1 (hessF G ι) x ^ 2) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, pd i (pd j (pd k G)) x ^ 2 := by
  simp only [hessF, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem sum_third_eq' (G : E2 → ℝ) (x : E2) :
    ∑ i : Fin 2, ∑ k : Fin 2, (pd 0 (pd k (pd i G)) x ^ 2 + pd 1 (pd k (pd i G)) x ^ 2) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, pd i (pd j (pd k G)) x ^ 2 := by
  simp only [Fin.sum_univ_two]
  ring

end Charge

open Charge

theorem defect_nonneg (ker : Kernel) (m N : ℕ) {F : E2 → ℝ} (hF : ContDiff ℝ 2 F)
    (hFc : HasCompactSupport F) : 0 ≤ defect ker m N F := by
  rcases lt_or_ge m N with h | h
  · rw [defect_eq ker h hF hFc]; exact integral_nonneg fun x => varW_nonneg ker m _ x
  · unfold defect; rw [Pm_of_le ker (by omega : N ≤ m + 1), Pm_of_le ker h]; simp

/-- [CC] Lemma 4.4(i), finite version: `Σ_{m₀ ≤ m < N} δ_m = ‖D²F‖² - ‖D²F_{m₀}‖² ≤ ‖D²F‖²`. -/
theorem sum_defect_le (ker : Kernel) (m₀ N : ℕ) {F : E2 → ℝ} (_hF : ContDiff ℝ 2 F)
    (_hFc : HasCompactSupport F) :
    ∑ m ∈ Finset.Ico m₀ N, defect ker m N F ≤ ∫ x, hessSq F x := by
  set f : ℕ → ℝ := fun k => ∫ x, hessSq (Pm ker (m₀ + k) N F) x
  rw [Finset.sum_Ico_eq_sum_range]
  have e : ∑ k ∈ Finset.range (N - m₀), defect ker (m₀ + k) N F =
      ∑ k ∈ Finset.range (N - m₀), (f (k + 1) - f k) := Finset.sum_congr rfl fun k _ => rfl
  rw [e, Finset.sum_range_sub f]
  simp only [f]
  rw [Pm_of_le ker (by omega : N ≤ m₀ + (N - m₀))]
  have : 0 ≤ ∫ x, hessSq (Pm ker (m₀ + 0) N F) x := integral_nonneg fun x => hessSq_nonneg _ x
  linarith

/-- [CC] Lemma 4.4(ii)–(iv), with one constant `C_F`:
(ii) `ε_m² ‖D³F_m‖² ≤ C_F δ_m` (`m < N`);
(iii) `‖D²F_{m+1} - D²F_m‖² ≤ C_F δ_{m+1}` (`m + 1 < N`);
(iv) `‖∇F_{m+1} - ∇F_m‖² ≤ C_F ε_m² δ_{m+1}` (`m + 1 < N`). -/
theorem defect_bounds (ker : Kernel) : ∃ CF, 0 ≤ CF ∧ ∀ {F : E2 → ℝ}, ContDiff ℝ 2 F →
    HasCompactSupport F → ∀ {m N : ℕ},
    (m < N → epsM m ^ 2 * ∫ x, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        pd i (pd j (pd k (Pm ker m N F))) x ^ 2 ≤ CF * defect ker m N F) ∧
    (m + 1 < N → ∫ x, ∑ ι, (hessF (Pm ker (m + 1) N F) ι x - hessF (Pm ker m N F) ι x) ^ 2 ≤
        CF * defect ker (m + 1) N F) ∧
    (m + 1 < N → ∫ x, ∑ i : Fin 2, (pd i (Pm ker (m + 1) N F) x - pd i (Pm ker m N F) x) ^ 2 ≤
        CF * epsM m ^ 2 * defect ker (m + 1) N F) := by
  obtain ⟨Gl, hGl0, hGl⟩ := ker.glaeser
  refine ⟨Gl * π / 8, by positivity, fun {F} hF hFc {m N} =>
      ⟨fun h => defect_ii ker hGl0 hGl hF hFc h,
    fun h => ?_, fun h => ?_⟩⟩
  · -- (iii)
    set G := Pm ker (m + 1) N F
    have hGs : ContDiff ℝ ∞ G := contDiff_Pm ker h hF.continuous
    have hG : ContDiff ℝ 2 G := hGs.of_le (by simp)
    have hGc : HasCompactSupport G := hasCompactSupport_Pm ker _ _ hFc
    have hFm : Pm ker m N F = mollStep ker m G := Pm_of_lt ker (by omega) F
    have hii := defect_ii ker hGl0 hGl hF hFc h
    have hA : ∀ ι : Fin 2 × Fin 2, ContDiff ℝ 1 (hessF G ι) := fun ι =>
      (contDiff_pd_smooth (contDiff_pd_smooth hGs ι.2) ι.1).of_le (by simp)
    have hloc : ∀ ι, ∫ x, (hessF G ι x - mollStep ker m (hessF G ι) x) ^ 2 ≤
        epsM m ^ 2 / 16 * ∫ x, (pd 0 (hessF G ι) x ^ 2 + pd 1 (hessF G ι) x ^ 2) := fun ι => by
      have := setIntegral_sq_sub_mollStep_le ker m (hA ι) (hasCompactSupport_hessF hGc ι)
        MeasurableSet.univ
      rwa [thickening_univ' (by linarith [epsM_pos m]), setIntegral_univ, setIntegral_univ] at this
    have iA : ∀ ι, Integrable fun x => (hessF G ι x - mollStep ker m (hessF G ι) x) ^ 2 :=
      fun ι => integrable_sq_sub (continuous_hessF hG ι) (continuous_mollStep ker m
        (continuous_hessF hG ι)) (hasCompactSupport_hessF hGc ι) (hasCompactSupport_mollStep ker m
            (hasCompactSupport_hessF hGc ι))
    have iB : ∀ ι : Fin 2 × Fin 2, Integrable fun x => pd 0 (hessF G ι) x ^ 2 +
        pd 1 (hessF G ι) x ^ 2 := fun ι => integrable_gradSq (hA ι) (hasCompactSupport_hessF hGc ι)
    have hδ : 0 ≤ defect ker (m + 1) N F := defect_nonneg ker _ _ hF hFc
    simp_rw [hFm, hessF_mollStep ker m hG]
    rw [integral_finsetSum _ fun ι _ => iA ι]
    calc ∑ ι, ∫ x, (hessF G ι x - mollStep ker m (hessF G ι) x) ^ 2
        ≤ ∑ ι, epsM m ^ 2 / 16 * ∫ x, (pd 0 (hessF G ι) x ^ 2 + pd 1 (hessF G ι) x ^ 2) :=
          Finset.sum_le_sum fun ι _ => hloc ι
      _ = epsM m ^ 2 / 16 * ∫ x, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
            pd i (pd j (pd k G)) x ^ 2 := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ fun ι _ => iB ι]
          simp_rw [sum_third_eq]
      _ = (epsM (m + 1) ^ 2 * ∫ x, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
            pd i (pd j (pd k G)) x ^ 2) / 4 := by rw [epsM_succ_sq]; ring
      _ ≤ (Gl * π / 8 * defect ker (m + 1) N F) / 4 := by gcongr
      _ ≤ Gl * π / 8 * defect ker (m + 1) N F := by
          have : 0 ≤ Gl * π / 8 * defect ker (m + 1) N F := by positivity
          linarith
  · -- (iv)
    set G := Pm ker (m + 1) N F
    have hGs : ContDiff ℝ ∞ G := contDiff_Pm ker h hF.continuous
    have hG : ContDiff ℝ 2 G := hGs.of_le (by simp)
    have hGc : HasCompactSupport G := hasCompactSupport_Pm ker _ _ hFc
    have hFm : Pm ker m N F = mollStep ker m G := Pm_of_lt ker (by omega) F
    have hii := defect_ii ker hGl0 hGl hF hFc h
    have hψ : ∀ i : Fin 2, ContDiff ℝ 2 (pd i G) := fun i =>
      (contDiff_pd_smooth hGs i).of_le (by simp)
    have hδ : 0 ≤ defect ker (m + 1) N F := defect_nonneg ker _ _ hF hFc
    have iA : ∀ i : Fin 2, Integrable fun x => (pd i G x - mollStep ker m (pd i G) x) ^ 2 :=
      fun i => integrable_sq_sub (hψ i).continuous (continuous_mollStep ker m (hψ i).continuous)
        (hasCompactSupport_pd hGc i) (hasCompactSupport_mollStep ker m (hasCompactSupport_pd hGc i))
    have iB : ∀ i : Fin 2, Integrable fun x => ∑ k : Fin 2,
        (pd 0 (pd k (pd i G)) x ^ 2 + pd 1 (pd k (pd i G)) x ^ 2) := fun i =>
      integrable_finsetSum _ fun k _ => integrable_gradSq (contDiff_one_pd (hψ i) k)
        (hasCompactSupport_pd (hasCompactSupport_pd hGc i) k)
    have e : ∀ i : Fin 2, pd i (Pm ker m N F) = mollStep ker m (pd i G) := fun i => by
      rw [hFm, pd_mollStep ker m (hG.of_le (by norm_num))]
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => iA i]
    calc ∑ i : Fin 2, ∫ x, (pd i G x - mollStep ker m (pd i G) x) ^ 2
        ≤ ∑ i : Fin 2, (epsM m / 4) ^ 4 / 4 * ∫ x, ∑ k : Fin 2,
            (pd 0 (pd k (pd i G)) x ^ 2 + pd 1 (pd k (pd i G)) x ^ 2) :=
          Finset.sum_le_sum fun i _ => integral_sq_sub_mollStep_le_two ker m (hψ i)
            (hasCompactSupport_pd hGc i)
      _ = (epsM m / 4) ^ 4 / 4 * ∫ x, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
            pd i (pd j (pd k G)) x ^ 2 := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => iB i]
          simp_rw [sum_third_eq']
      _ = epsM m ^ 2 / 256 * (epsM (m + 1) ^ 2 * ∫ x, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
            pd i (pd j (pd k G)) x ^ 2) := by
          rw [show (epsM m / 4) ^ 4 = epsM m ^ 2 * epsM m ^ 2 / 256 by ring, epsM_succ_sq m]
          ring
      _ ≤ epsM m ^ 2 / 256 * (Gl * π / 8 * defect ker (m + 1) N F) := by gcongr
      _ ≤ Gl * π / 8 * epsM m ^ 2 * defect ker (m + 1) N F := by
          have : 0 ≤ Gl * π / 8 * epsM m ^ 2 * defect ker (m + 1) N F := by positivity
          nlinarith

/-- The finest band: `‖D²F - D²F_{N-1}‖² = r_N(F)`. -/
theorem finest_band_eq (ker : Kernel) {N : ℕ} (hN : 0 < N) {F : E2 → ℝ} (hF : ContDiff ℝ 2 F)
    (_hFc : HasCompactSupport F) :
    ∫ x, ∑ ι, (hessF F ι x - hessF (Pm ker (N - 1) N F) ι x) ^ 2 = finestRem ker N F := by
  have e : Pm ker (N - 1) N F = mollStep ker (N - 1) F := by
    rw [Pm_of_lt ker (by omega : N - 1 < N), Pm_of_le ker (by omega : N ≤ N - 1 + 1)]
  rw [e]
  unfold finestRem
  simp_rw [hessF_mollStep ker (N - 1) hF]

theorem finestRem_nonneg (ker : Kernel) (N : ℕ) (F : E2 → ℝ) : 0 ≤ finestRem ker N F :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `r_N(F) → 0` as `N → ∞`, for `F ∈ C²_c` (uniform continuity of `D²F`). -/
theorem tendsto_finestRem (ker : Kernel) {F : E2 → ℝ} (hF : ContDiff ℝ 2 F)
    (hFc : HasCompactSupport F) : Tendsto (fun N => finestRem ker N F) atTop (𝓝 0) := by
  set Kι : Fin 2 × Fin 2 → Set E2 := fun ι => cthickening 1 (tsupport (hessF F ι))
  have hK : ∀ ι, IsCompact (Kι ι) := fun ι => (hasCompactSupport_hessF hFc ι).isCompact.cthickening
  set V := ∑ ι, volume.real (Kι ι)
  have hV : 0 ≤ V := Finset.sum_nonneg fun ι _ => measureReal_nonneg
  have key : ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, finestRem ker N F ≤ η ^ 2 * V := by
    intro η hη
    have h1 : ∀ᶠ k in atTop, ∀ ι, ∀ x, |mollStep ker k (hessF F ι) x - hessF F ι x| ≤ η := by
      rw [eventually_all]
      exact fun ι => mollStep_unif ker (continuous_hessF hF ι) (hasCompactSupport_hessF hFc ι) hη
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually h1] with N hN
    unfold finestRem
    have iI : ∀ ι, Integrable fun x => η ^ 2 * (Kι ι).indicator 1 x := fun ι =>
      ((integrable_indicator_iff (hK ι).measurableSet).2
        (integrableOn_const (hK ι).measure_lt_top.ne)).const_mul _
    calc ∫ x, ∑ ι, (hessF F ι x - mollStep ker (N - 1) (hessF F ι) x) ^ 2
        ≤ ∫ x, ∑ ι, η ^ 2 * (Kι ι).indicator 1 x := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _) (integrable_finsetSum _ fun ι _ => iI ι)
            (Eventually.of_forall fun x => Finset.sum_le_sum fun ι _ => ?_)
          by_cases hx : x ∈ Kι ι
          · rw [indicator_of_mem hx, Pi.one_apply, mul_one, ← sq_abs, abs_sub_comm]
            exact pow_le_pow_left₀ (abs_nonneg _) (hN ι x) 2
          · rw [indicator_of_notMem hx, mul_zero, mollStep_eq_zero ker hx,
              image_eq_zero_of_notMem_tsupport fun h => hx (self_subset_cthickening _ h)]
            simp
      _ = η ^ 2 * V := by
          rw [integral_finsetSum _ fun ι _ => iI ι, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ι _ => ?_
          rw [integral_const_mul, integral_indicator_one (hK ι).measurableSet]
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun N => lt_of_lt_of_le ha (finestRem_nonneg ker N F),
    fun a ha => ?_⟩
  set η := √(a / (2 * (V + 1)))
  have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
  filter_upwards [key η hη] with N hN
  have : η ^ 2 * V < a := by
    rw [Real.sq_sqrt (by positivity)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end ClampedCone
