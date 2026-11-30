/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Carleson
import ClampedCone.FvK.Part3
import ClampedCone.Tools.Amplitude
import ClampedCone.Tools.Moments
import ClampedCone.FvK.Annuli
import ClampedCone.FvK.Scales
import ClampedCone.FvK.Chain
import ClampedCone.Plate.Gauss
import ClampedCone.Lobe.PlateBall
import ClampedCone.Plate.Extension
/-!
# Proof of [CC] Theorem 2.1, part 1: tools for `P_{[m,N)}`

General facts about `P_{[m,N)}`: locality bounds, the kernel representation `P_m g = Ω_m * g`
and its derivative (the derivative falls on the kernel), weighted kernel integrals, the Hessian
bound `|D²P_m g| ≤ c₂ ε_m⁻¹ sup|∇g|` (`hess_Pm_bound`, from [CC] Lemma 4.1(i)), local `L²`
bounds ([CC] Lemma 4.2(i)), and the continuity of ball averages and of `Var^B_m`.

All helpers of the proof of Theorem 2.1 live in the namespace `ClampedCone.Plate` (to avoid
name clashes with the proof of Theorem 3.1 in `FvK/`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff Convolution

noncomputable section

namespace ClampedCone.Plate

/-! ### Basic facts on `P_m` -/

/-! ### The kernel representation -/

/-- The cumulative kernel used for `P_{[m,N)}`, `m < N`. -/
def OmK (ker : Kernel) (m N : ℕ) : E2 → ℝ := OmegaK ker m (N - m - 1)

theorem Pm_eq_integral (ker : Kernel) {m N : ℕ} (h : m < N) {g : E2 → ℝ} (hg : Continuous g)
    (x : E2) : Pm ker m N g x = ∫ y, OmK ker m N y * g (x - y) := by
  rw [Pm_eq_conv ker h hg]; rfl

/-- The properties of the cumulative kernel, in the form used here. -/
theorem OmK_props (ker : Kernel) : ∃ c₁, 0 ≤ c₁ ∧ ∀ m N : ℕ,
    ContDiff ℝ ∞ (OmK ker m N) ∧ (∀ x, 0 ≤ OmK ker m N x) ∧
    (∀ x, OmK ker m N (-x) = OmK ker m N x) ∧ (∫ x, OmK ker m N x = 1) ∧
    (∀ x, epsM m / 2 ≤ ‖x‖ → OmK ker m N x = 0) ∧
    (∀ x, OmK ker m N x ≤ c₁ * 4 ^ m) ∧ (∀ x, ‖fderiv ℝ (OmK ker m N) x‖ ≤ c₁ * 8 ^ m) ∧
    (∫ x, ‖fderiv ℝ (OmK ker m N) x‖) ≤ c₁ * 2 ^ m := by
  obtain ⟨c₁, hc₁, h⟩ := OmegaK_props ker
  exact ⟨c₁, hc₁, fun m N => h m (N - m - 1)⟩

theorem hasCompactSupport_OmK (ker : Kernel) (m N : ℕ) : HasCompactSupport (OmK ker m N) := by
  obtain ⟨c₁, -, h⟩ := OmK_props ker
  obtain ⟨-, -, -, -, h0, -⟩ := h m N
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) (epsM m / 2)) fun x hx => ?_
  exact h0 x (by simp at hx; linarith)

/-- The derivative of `P_m A` falls on the kernel: `∂ₖ P_m A(x) = ∫ A(t) ∂ₖΩ(x - t) dt`. -/
theorem pd_Pm_eq_integral (ker : Kernel) {m N : ℕ} (h : m < N) {A : E2 → ℝ}
    (hA : Continuous A) (k : Fin 2) (x : E2) :
    pd k (Pm ker m N A) x = ∫ t, A t * pd k (OmK ker m N) (x - t) := by
  obtain ⟨c₁, -, hΩ⟩ := OmK_props ker
  obtain ⟨hs, -⟩ := hΩ m N
  have hc := hasCompactSupport_OmK ker m N
  have e1 : Pm ker m N A = A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] OmK ker m N := by
    funext y
    rw [Pm_eq_conv ker h hA, Conv.conv_eq_swap]
    simp only [convolution_mul]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only [OmK]; ring)
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hA.locallyIntegrable (μ := volume)) (hs.of_le (by simp)) x
  unfold pd
  rw [e1, hd.fderiv, convolution_precompR_apply _ (hA.locallyIntegrable (μ := volume))
    (hc.fderiv (𝕜 := ℝ))
    (hs.continuous_fderiv (by simp))]
  rfl

theorem abs_pd_OmK_le (ker : Kernel) (m N : ℕ) (k : Fin 2) (y : E2) :
    |pd k (OmK ker m N) y| ≤ ‖fderiv ℝ (OmK ker m N) y‖ := by
  unfold pd
  refine ((fderiv ℝ (OmK ker m N) y).le_opNorm _).trans ?_
  simp

/-- `|∂ₖ P_m A(x)| ≤ ∫ |∇Ω(y)| |A(x - y)| dy`. -/
theorem abs_pd_Pm_le (ker : Kernel) {m N : ℕ} (h : m < N) {A : E2 → ℝ}
    (hA : Continuous A) (k : Fin 2) (x : E2) :
    |pd k (Pm ker m N A) x| ≤ ∫ y, ‖fderiv ℝ (OmK ker m N) y‖ * |A (x - y)| := by
  rw [pd_Pm_eq_integral ker h hA]
  rw [← integral_sub_left_eq_self (fun t => A t * pd k (OmK ker m N) (x - t)) volume x]
  simp only [sub_sub_cancel]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ?_ (Eventually.of_forall fun y => ?_))
  · obtain ⟨c₁, -, hΩ⟩ := OmK_props ker
    obtain ⟨hs, -⟩ := hΩ m N
    have hc := hasCompactSupport_OmK ker m N
    refine Continuous.integrable_of_hasCompactSupport
      (((hs.continuous_fderiv (by simp)).norm).mul
          (hA.comp (continuous_const.sub continuous_id)).abs)
      ((hc.fderiv (𝕜 := ℝ)).norm.mul_right)
  · simp only
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_pd_OmK_le ker m N k y) (abs_nonneg _)

/-- `|P_m A(x)| ≤ ∫ Ω(y) |A(x - y)| dy`. -/
theorem abs_Pm_le_integral (ker : Kernel) {m N : ℕ} (h : m < N) {A : E2 → ℝ}
    (hA : Continuous A) (x : E2) :
    |Pm ker m N A x| ≤ ∫ y, OmK ker m N y * |A (x - y)| := by
  obtain ⟨c₁, -, hΩ⟩ := OmK_props ker
  obtain ⟨hs, h0, -⟩ := hΩ m N
  rw [Pm_eq_integral ker h hA]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ?_ (Eventually.of_forall fun y => ?_))
  · exact Continuous.integrable_of_hasCompactSupport
      (hs.continuous.mul (hA.comp (continuous_const.sub continuous_id)).abs)
      (hasCompactSupport_OmK ker m N).mul_right
  · simp only; rw [abs_mul, abs_of_nonneg (h0 y)]

/-! ### Weighted kernel integrals -/

section KernelInt

variable {K f : E2 → ℝ}

theorem continuous_kernelInt (hK : Continuous K) (hKc : HasCompactSupport K) (hf : Continuous f) :
    Continuous fun x => ∫ y, K y * f (x - y) := by
  have := hKc.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hK
    hf.locallyIntegrable (μ := volume)
  exact this

theorem integrable_kernelInt (hK : Continuous K) (hKc : HasCompactSupport K) (hf : Continuous f)
    (hfc : HasCompactSupport f) : Integrable fun x => ∫ y, K y * f (x - y) := by
  exact (continuous_kernelInt hK hKc hf).integrable_of_hasCompactSupport
    (hKc.convolution (ContinuousLinearMap.mul ℝ ℝ) hfc (μ := volume))

/-- `∫ₓ ∫_y K(y) f(x - y) = (∫K)(∫f)`. -/
theorem integral_kernelInt (hK : Continuous K) (hKc : HasCompactSupport K) (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    ∫ x, ∫ y, K y * f (x - y) = (∫ y, K y) * ∫ x, f x := by
  have hFi : Integrable (Function.uncurry fun x y => K y * f (x - y)) (volume.prod volume) := by
    have hFc : Continuous (Function.uncurry fun x y : E2 => K y * f (x - y)) :=
      (hK.comp continuous_snd).mul (hf.comp (continuous_fst.sub continuous_snd))
    refine hFc.integrable_of_hasCompactSupport ?_
    obtain ⟨R, hR⟩ := hKc.isCompact.isBounded.subset_closedBall 0
    obtain ⟨R', hR'⟩ := hfc.isCompact.isBounded.subset_closedBall 0
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : E2) (R + R')).prod
      (isCompact_closedBall (0 : E2) R)) fun p hp => ?_
    simp only [Function.uncurry]
    by_cases h1 : p.2 ∈ tsupport K
    · by_cases h2 : p.1 - p.2 ∈ tsupport f
      · exfalso; apply hp
        have a1 : ‖p.2‖ ≤ R := by simpa using hR h1
        have a2 : ‖p.1 - p.2‖ ≤ R' := by simpa using hR' h2
        refine ⟨?_, by simpa using a1⟩
        simp only [mem_closedBall_zero_iff]
        calc ‖p.1‖ = ‖(p.1 - p.2) + p.2‖ := by rw [sub_add_cancel]
          _ ≤ ‖p.1 - p.2‖ + ‖p.2‖ := norm_add_le _ _
          _ ≤ R + R' := by linarith
      · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
  rw [integral_integral_swap hFi]
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => f x) y]

/-- `∫ K(y) f(x - y) ≤ (sup K) ∫ f` for `f ≥ 0`. -/
theorem kernelInt_le_sup {S : ℝ} (hKS : ∀ y, K y ≤ S) (hK0 : ∀ y, 0 ≤ K y)
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ y, 0 ≤ f y)
    (x : E2) : ∫ y, K y * f (x - y) ≤ S * ∫ y, f y := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have hfi' : Integrable fun y => f (x - y) := hfi.comp_sub_left x
  calc ∫ y, K y * f (x - y) ≤ ∫ y, S * f (x - y) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (hK0 y) (hf0 _))
          (hfi'.const_mul S) (Eventually.of_forall fun y =>
            mul_le_mul_of_nonneg_right (hKS y) (hf0 _))
    _ = S * ∫ y, f y := by rw [integral_const_mul, integral_sub_left_eq_self (fun y => f y)]

/-- Pointwise Cauchy–Schwarz: `(∫ K(y) f(x-y))² ≤ (∫K) ∫ K(y) f(x-y)²` for `K ≥ 0`. -/
theorem sq_kernelInt_le (hK : Continuous K) (hKc : HasCompactSupport K) (hK0 : ∀ y, 0 ≤ K y)
    (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y) (x : E2) :
    (∫ y, K y * f (x - y)) ^ 2 ≤ (∫ y, K y) * ∫ y, K y * f (x - y) ^ 2 := by
  have ha : Continuous fun y => √(K y) := Real.continuous_sqrt.comp hK
  have hb : Continuous fun y => √(K y) * f (x - y) :=
    ha.mul (hf.comp (continuous_const.sub continuous_id))
  have hac : HasCompactSupport fun y => √(K y) :=
    hKc.comp_left (g := Real.sqrt) Real.sqrt_zero
  have hbc : HasCompactSupport fun y => √(K y) * f (x - y) := hac.mul_right
  have c1 : Continuous fun y => (√(K y)) ^ 2 := ha.pow 2
  have c2 : Continuous fun y => (√(K y) * f (x - y)) ^ 2 := hb.pow 2
  have c3 : Continuous fun y => √(K y) * (√(K y) * f (x - y)) := ha.mul hb
  have s1 : HasCompactSupport fun y => (√(K y)) ^ 2 :=
    hac.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have s2 : HasCompactSupport fun y => (√(K y) * f (x - y)) ^ 2 :=
    hbc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have s3 : HasCompactSupport fun y => √(K y) * (√(K y) * f (x - y)) := hac.mul_right
  have i1 : Integrable (fun y => (√(K y)) ^ 2) volume := c1.integrable_of_hasCompactSupport s1
  have i2 : Integrable (fun y => (√(K y) * f (x - y)) ^ 2) volume :=
    c2.integrable_of_hasCompactSupport s2
  have i3 : Integrable (fun y => √(K y) * (√(K y) * f (x - y))) volume :=
    c3.integrable_of_hasCompactSupport s3
  have h := ClampedCone.integral_mul_le_sqrt (μ := volume) (f := fun y => √(K y))
    (g := fun y => √(K y) * f (x - y))
    (fun y => Real.sqrt_nonneg _) (fun y => mul_nonneg (Real.sqrt_nonneg _) (hf0 _)) i1 i2 i3
  have e1 : (fun y => √(K y) * (√(K y) * f (x - y))) = fun y => K y * f (x - y) := by
    funext y; rw [← mul_assoc, Real.mul_self_sqrt (hK0 y)]
  have e2 : (fun y => (√(K y)) ^ 2) = K := by funext y; exact Real.sq_sqrt (hK0 y)
  have e3 : (fun y => (√(K y) * f (x - y)) ^ 2) = fun y => K y * f (x - y) ^ 2 := by
    funext y; rw [mul_pow, Real.sq_sqrt (hK0 y)]
  rw [e1, e2, e3] at h
  have h0 : 0 ≤ ∫ y, K y * f (x - y) :=
    integral_nonneg fun y => mul_nonneg (hK0 y) (hf0 _)
  calc (∫ y, K y * f (x - y)) ^ 2 ≤ (√(∫ y, K y) * √(∫ y, K y * f (x - y) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = _ := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg hK0),
          Real.sq_sqrt (integral_nonneg fun y => mul_nonneg (hK0 y) (sq_nonneg _))]

end KernelInt

/-! ### The Hessian bound -/

/-! ### Local `L²` bounds -/

/-! ### Continuity of ball averages and of `Var^B_m` -/

theorem setIntegral_ball_eq_conv (r : ℝ) (F : E2 → ℝ) (x : E2) :
    ∫ y in ball x r, F y = ∫ t, F t * (ball (0 : E2) r).indicator (fun _ => (1 : ℝ)) (x - t) := by
  rw [← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ ball x r
  · have ht' : x - t ∈ ball (0 : E2) r := by
      rw [mem_ball, dist_eq_norm] at ht; rw [mem_ball_zero_iff, norm_sub_rev]; exact ht
    simp [indicator_of_mem ht, indicator_of_mem ht']
  · have ht' : x - t ∉ ball (0 : E2) r := by
      rw [mem_ball, dist_eq_norm] at ht; rw [mem_ball_zero_iff, norm_sub_rev]; exact ht
    simp [indicator_of_notMem ht, indicator_of_notMem ht']

theorem continuous_setIntegral_ball (r : ℝ) {F : E2 → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) : Continuous fun x => ∫ y in ball x r, F y := by
  simp only [setIntegral_ball_eq_conv r F]
  have hloc : LocallyIntegrable ((ball (0 : E2) r).indicator fun _ => (1 : ℝ)) volume := by
    refine Integrable.locallyIntegrable ?_
    rw [integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const (measure_ball_lt_top).ne
  have := hFc.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hF hloc (μ := volume)
  exact this

theorem continuous_ballAvg (m : ℕ) {g : E2 → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Continuous (ballAvg m g) := by
  have e : ballAvg m g = fun x => (volume.real (ball (0 : E2) (epsM m / 2)))⁻¹ *
      ∫ y in ball x (epsM m / 2), g y := by
    funext x; rw [ballAvg, setAverage_eq, smul_eq_mul, Moments.vol_ball_center]
  rw [e]
  exact continuous_const.mul (continuous_setIntegral_ball _ hg hgc)

/-- `Var^B_m φ` is continuous for continuous compactly supported `φ`. -/
theorem continuous_varB {ι : Type*} [Fintype ι] (m : ℕ) {φ : ι → E2 → ℝ}
    (hφ : ∀ i, Continuous (φ i)) (hφc : ∀ i, HasCompactSupport (φ i)) :
    Continuous (varB m φ) := by
  set r := epsM m / 2
  set V := volume.real (ball (0 : E2) r)
  have hint : ∀ (x : E2) (g : E2 → ℝ), Continuous g → IntegrableOn g (ball x r) := fun x g hg =>
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have e : varB m φ = fun x => V⁻¹ * (∑ i, ((∫ y in ball x r, φ i y ^ 2) -
      2 * ballAvg m (φ i) x * (∫ y in ball x r, φ i y) + V * ballAvg m (φ i) x ^ 2)) := by
    funext x
    rw [varB, setAverage_eq, smul_eq_mul, Moments.vol_ball_center]
    congr 1
    rw [integral_finsetSum _ fun i _ => hint x (fun y => (φ i y - ballAvg m (φ i) x) ^ 2)
      (((hφ i).sub continuous_const).pow 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 : (fun y => (φ i y - ballAvg m (φ i) x) ^ 2) =
        fun y => (φ i y ^ 2 - 2 * ballAvg m (φ i) x * φ i y) + ballAvg m (φ i) x ^ 2 := by
      funext y; ring
    have j1 : IntegrableOn (fun y => φ i y ^ 2) (ball x r) := hint x _ ((hφ i).pow 2)
    have j2 : IntegrableOn (fun y => 2 * ballAvg m (φ i) x * φ i y) (ball x r) :=
      (hint x _ (hφ i)).const_mul _
    have j3 : IntegrableOn (fun _ : E2 => ballAvg m (φ i) x ^ 2) (ball x r) :=
      integrableOn_const (volume_ball_ne_top x r)
    have j12 : IntegrableOn (fun y => φ i y ^ 2 - 2 * ballAvg m (φ i) x * φ i y) (ball x r) :=
      j1.sub j2
    rw [e2, integral_add j12 j3, integral_sub j1 j2,
      integral_const_mul, setIntegral_const, smul_eq_mul, Moments.vol_ball_center]
  rw [e]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have c1 : Continuous fun y => φ i y ^ 2 := (hφ i).pow 2
  have s1 : HasCompactSupport fun y => φ i y ^ 2 :=
    (hφc i).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have h1 : Continuous fun x => ∫ y in ball x r, φ i y ^ 2 := continuous_setIntegral_ball r c1 s1
  have h2 : Continuous fun x => ∫ y in ball x r, φ i y := continuous_setIntegral_ball r (hφ i)
      (hφc i)
  have h3 : Continuous (ballAvg m (φ i)) := continuous_ballAvg m (hφ i) (hφc i)
  have h4 : Continuous fun x => 2 * ballAvg m (φ i) x * ∫ y in ball x r, φ i y :=
    (continuous_const.mul h3).mul h2
  have h5 : Continuous fun x => V * ballAvg m (φ i) x ^ 2 := continuous_const.mul (h3.pow 2)
  exact (h1.sub h4).add h5

/-- `Var^B_m φ` vanishes far from the supports. -/
theorem varB_eq_zero_of_ball {ι : Type*} [Fintype ι] (m : ℕ) {φ : ι → E2 → ℝ} {x : E2}
    (h : ∀ y ∈ ball x (epsM m / 2), ∀ i, φ i y = 0) : varB m φ x = 0 := by
  have hb : ∀ i, ballAvg m (φ i) x = 0 := fun i => by
    rw [ballAvg, setAverage_eq, setIntegral_congr_fun measurableSet_ball (g := fun _ => 0)
      fun y hy => h y hy i]
    simp
  rw [varB, setAverage_eq, setIntegral_congr_fun measurableSet_ball (g := fun _ => 0)
    fun y hy => by simp [hb, h y hy]]
  simp

theorem hasCompactSupport_varB {ι : Type*} [Fintype ι] (m : ℕ) {φ : ι → E2 → ℝ}
    (hφc : ∀ i, HasCompactSupport (φ i)) : HasCompactSupport (varB m φ) := by
  have hb : ∃ R, ∀ i y, R < ‖y‖ → φ i y = 0 := by
    choose R hR using fun i => (hφc i).isCompact.isBounded.subset_closedBall 0
    refine ⟨∑ i, |R i|, fun i y hy => image_eq_zero_of_notMem_tsupport fun hm => ?_⟩
    have := hR i hm
    simp only [mem_closedBall_zero_iff] at this
    have : |R i| ≤ ∑ i, |R i| :=
      Finset.single_le_sum (f := fun i => |R i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (R i)]
  obtain ⟨R, hR⟩ := hb
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) (|R| + epsM m)) fun x hx => ?_
  simp only [mem_closedBall_zero_iff, not_le] at hx
  refine varB_eq_zero_of_ball m fun y hy i => hR i y ?_
  rw [mem_ball, dist_eq_norm] at hy
  have := norm_sub_norm_le x y
  rw [norm_sub_rev] at hy
  have := epsM_pos m
  linarith [le_abs_self R, norm_sub_rev x y]

end ClampedCone.Plate
