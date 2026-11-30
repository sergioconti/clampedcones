/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Localization
/-!
# One mollification step: elementary facts ([CC] §4.2)

Elementary facts about `ω_n *` used in `OneStep`, `Defect`, `Carleson`: the kernel form
`conv K g x = ∫ K(x - y) g(y) dy`, linearity, adjointness for even kernels (Fubini),
`∫ ω_n * f = ∫ f`, derivatives falling on the kernel, the covariance identity for one step, the
identity `Var^ω_n φ = ω_n * |φ|² - |ω_n * φ|²` (`varW_eq`), weighted Cauchy–Schwarz, uniform
convergence `ω_n * g → g` (`mollStep_unif`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

namespace Charge

/-! ### Real inequalities -/

/-- If `X ≤ (tA + B/t)/2` for all `t > 0`, then `X ≤ √A √B`. -/
theorem le_sqrt_mul_sqrt {X A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → X ≤ (t * A + B / t) / 2) : X ≤ √A * √B := by
  rcases hA.eq_or_lt with hA0 | hA0
  · rw [← hA0, Real.sqrt_zero, zero_mul]
    by_contra hX
    push Not at hX
    have h1 := h ((B + 1) / X) (by positivity)
    rw [← hA0, mul_zero, zero_add, div_div_eq_mul_div] at h1
    have : B * X / (B + 1) < X := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  rcases hB.eq_or_lt with hB0 | hB0
  · rw [← hB0, Real.sqrt_zero, mul_zero]
    by_contra hX
    push Not at hX
    have h1 := h (X / A) (by positivity)
    rw [← hB0, zero_div, add_zero, div_mul_cancel₀ _ hA0.ne'] at h1
    linarith
  · have hsA := Real.sqrt_pos.2 hA0
    have hsB := Real.sqrt_pos.2 hB0
    have h1 := h (√B / √A) (div_pos hsB hsA)
    have eA : A = √A ^ 2 := (Real.sq_sqrt hA).symm
    have eB : B = √B ^ 2 := (Real.sq_sqrt hB).symm
    have e : (√B / √A * A + B / (√B / √A)) / 2 = √A * √B := by
      rw [eA, eB]
      rw [Real.sqrt_sq hsA.le, Real.sqrt_sq hsB.le]
      field_simp
      ring
    linarith

/-- `√a √b ≤ (t a + b / t) / 2`. -/
theorem sqrt_mul_sqrt_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    √a * √b ≤ (t * a + b / t) / 2 := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have key : 2 * t * (√a * √b) ≤ t ^ 2 * a + b := by
    nlinarith [sq_nonneg (t * √a - √b)]
  rw [show (t * a + b / t) / 2 = (t ^ 2 * a + b) / (2 * t) by field_simp,
    le_div_iff₀ (by positivity)]
  linarith

/-! ### Kernels -/

section Kernels

variable {K : E2 → ℝ}

theorem hasCompactSupport_comp_sub (hKc : HasCompactSupport K) (x : E2) :
    HasCompactSupport fun y => K (x - y) :=
  hKc.comp_homeomorph (Homeomorph.subLeft x)

theorem continuous_comp_sub (hK : Continuous K) (x : E2) : Continuous fun y => K (x - y) :=
  hK.comp (continuous_const.sub continuous_id)

theorem integrable_kernel_mul (hK : Continuous K) (hKc : HasCompactSupport K) {g : E2 → ℝ}
    (hg : Continuous g) (x : E2) : Integrable fun y => K (x - y) * g y :=
  ((continuous_comp_sub hK x).mul hg).integrable_of_hasCompactSupport
    (hasCompactSupport_comp_sub hKc x).mul_right

theorem integrable_kernel (hK : Continuous K) (hKc : HasCompactSupport K) (x : E2) :
    Integrable fun y => K (x - y) :=
  (continuous_comp_sub hK x).integrable_of_hasCompactSupport (hasCompactSupport_comp_sub hKc x)

/-- The kernel form of the convolution. -/
theorem conv_eq (K g : E2 → ℝ) (x : E2) : conv K g x = ∫ y, K (x - y) * g y := by
  unfold conv
  rw [← integral_sub_left_eq_self (fun y => K (x - y) * g y) volume x]
  simp only [sub_sub_cancel]

theorem integral_kernel_sub (K : E2 → ℝ) (x : E2) : ∫ y, K (x - y) = ∫ y, K y :=
  integral_sub_left_eq_self (fun y => K y) volume x

/-- Adjointness of the convolution with an even kernel (Fubini). -/
theorem integral_mul_conv (hK : Continuous K) (hKc : HasCompactSupport K)
    (hKe : ∀ x, K (-x) = K x) {f Ψ : E2 → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hΨ : Continuous Ψ) :
    ∫ x, Ψ x * conv K f x = ∫ y, conv K Ψ y * f y := by
  simp_rw [conv_eq]
  have h1 : ∀ x, Ψ x * ∫ y, K (x - y) * f y = ∫ y, Ψ x * (K (x - y) * f y) := fun x =>
    (integral_const_mul _ _).symm
  have h2 : ∀ y, (∫ x, K (y - x) * Ψ x) * f y = ∫ x, Ψ x * (K (x - y) * f y) := fun y => by
    rw [← integral_mul_const]
    congr 1
    funext x
    rw [show K (x - y) = K (y - x) by rw [← hKe, neg_sub]]
    ring
  simp_rw [h1, h2]
  refine integral_integral_swap_of_hasCompactSupport (μ := volume) (ν := volume) ?_ ?_
  · exact (hΨ.comp continuous_fst).mul
      ((hK.comp (continuous_fst.sub continuous_snd)).mul (hf.comp continuous_snd))
  · refine HasCompactSupport.intro ((hfc.isCompact.add hKc.isCompact).prod hfc.isCompact) ?_
    rintro ⟨x, y⟩ hxy
    simp only [Function.uncurry_apply_pair]
    by_cases hy : y ∈ tsupport f
    · have hK0 : x - y ∉ tsupport K := fun h => hxy ⟨by
        simpa using Set.add_mem_add hy h, hy⟩
      rw [image_eq_zero_of_notMem_tsupport hK0]; ring
    · rw [image_eq_zero_of_notMem_tsupport hy]; ring

/-- `∫ K * f = ∫ f` for `∫ K = 1`. -/
theorem integral_conv (hK : Continuous K) (hKc : HasCompactSupport K)
    (hKe : ∀ x, K (-x) = K x) (hK1 : ∫ x, K x = 1) {f : E2 → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : ∫ x, conv K f x = ∫ x, f x := by
  have := integral_mul_conv hK hKc hKe hf hfc (Ψ := fun _ => 1) continuous_const
  simp only [one_mul] at this
  rw [this]
  congr 1
  funext y
  rw [conv_eq]
  simp [integral_kernel_sub, hK1]

/-- Derivative falling on the kernel. -/
theorem pd_conv_kernel (hK : ContDiff ℝ 1 K) (hKc : HasCompactSupport K) {g : E2 → ℝ}
    (hg : Continuous g) (i : Fin 2) (x : E2) :
    pd i (conv K g) x = ∫ y, pd i K (x - y) * g y := by
  have e : conv K g = convolution g K (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext z
    rw [conv_eq, convolution_def]
    congr 1
    funext y
    simp [mul_comm]
  have h := hKc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hg.locallyIntegrable (μ := volume)) hK x
  unfold pd
  rw [e, h.fderiv, convolution_precompR_apply _ (hg.locallyIntegrable (μ := volume))
      (hKc.fderiv (𝕜 := ℝ))
    (hK.continuous_fderiv one_ne_zero), convolution_def]
  congr 1
  funext y
  simp [mul_comm]

theorem conv_const_mul (K : E2 → ℝ) (c : ℝ) (f : E2 → ℝ) (x : E2) :
    conv K (fun y => c * f y) x = c * conv K f x := by
  simp only [conv_eq]
  rw [← integral_const_mul]
  congr 1; funext y; ring

theorem conv_sum (hK : Continuous K) (hKc : HasCompactSupport K) {ι : Type*} (s : Finset ι)
    {f : ι → E2 → ℝ} (hf : ∀ i, Continuous (f i)) (x : E2) :
    conv K (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, conv K (f i) x := by
  simp only [conv_eq, Finset.mul_sum]
  exact integral_finsetSum s fun i _ => integrable_kernel_mul hK hKc (hf i) x

/-- The covariance identity: `∫ w (p - P)(q - Q) = ∫ w p q - P Q`, `P = ∫ w p`, `Q = ∫ w q`. -/
theorem integral_cov {w p q : E2 → ℝ} (hw : Integrable w) (hw1 : ∫ y, w y = 1)
    (hp : Integrable fun y => w y * p y) (hq : Integrable fun y => w y * q y)
    (hpq : Integrable fun y => w y * (p y * q y)) :
    ∫ y, w y * ((p y - ∫ z, w z * p z) * (q y - ∫ z, w z * q z)) =
      (∫ y, w y * (p y * q y)) - (∫ z, w z * p z) * ∫ z, w z * q z := by
  set P := ∫ z, w z * p z
  set Q := ∫ z, w z * q z
  have e : (fun y => w y * ((p y - P) * (q y - Q))) = fun y =>
      w y * (p y * q y) - Q * (w y * p y) - P * (w y * q y) + P * Q * w y := by
    funext y; ring
  have i1 : Integrable fun y => w y * (p y * q y) - Q * (w y * p y) := hpq.sub (hp.const_mul Q)
  have i2 : Integrable fun y => w y * (p y * q y) - Q * (w y * p y) - P * (w y * q y) :=
    i1.sub (hq.const_mul P)
  rw [e, integral_add i2 (hw.const_mul _), integral_sub i1 (hq.const_mul P),
    integral_sub hpq (hp.const_mul Q), integral_const_mul, integral_const_mul, integral_const_mul,
    hw1]
  ring

/-- The covariance identity for a bilinear combination, in kernel form. -/
theorem integral_cov_family (hK : Continuous K) (hKc : HasCompactSupport K) (hK1 : ∫ x, K x = 1)
    (x : E2) {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → E2 → ℝ) (b : κ → E2 → ℝ)
    (ha : ∀ i, Continuous (a i)) (hb : ∀ k, Continuous (b k)) (c : ι → κ → ℝ) :
    ∫ y, K (x - y) * ∑ i, ∑ k, c i k * ((a i y - conv K (a i) x) * (b k y - conv K (b k) x)) =
      (∫ y, K (x - y) * ∑ i, ∑ k, c i k * (a i y * b k y)) -
        ∑ i, ∑ k, c i k * (conv K (a i) x * conv K (b k) x) := by
  have hw := integrable_kernel hK hKc x
  have hw1 : ∫ y, K (x - y) = 1 := by rw [integral_kernel_sub, hK1]
  have iab : ∀ i k, Integrable fun y => K (x - y) * (a i y * b k y) := fun i k =>
    integrable_kernel_mul hK hKc ((ha i).mul (hb k)) x
  have icov : ∀ i k, Integrable fun y =>
      K (x - y) * ((a i y - conv K (a i) x) * (b k y - conv K (b k) x)) := fun i k =>
    integrable_kernel_mul hK hKc (((ha i).sub continuous_const).mul ((hb k).sub continuous_const)) x
  have e1 : ∀ y, K (x - y) * ∑ i, ∑ k, c i k * ((a i y - conv K (a i) x) * (b k y - conv K (b k) x))
      = ∑ i, ∑ k, c i k * (K (x - y) * ((a i y - conv K (a i) x) * (b k y - conv K (b k) x))) :=
    fun y => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      ring
  have e2 : ∀ y, K (x - y) * ∑ i, ∑ k, c i k * (a i y * b k y)
      = ∑ i, ∑ k, c i k * (K (x - y) * (a i y * b k y)) := fun y => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      ring
  simp_rw [e1, e2]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (icov i k).const_mul _,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (iab i k).const_mul _,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (icov i k).const_mul _,
    integral_finsetSum _ fun k _ => (iab i k).const_mul _, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_const_mul, ← mul_sub]
  congr 1
  have := integral_cov hw hw1 (integrable_kernel_mul hK hKc (ha i) x)
    (integrable_kernel_mul hK hKc (hb k) x) (iab i k)
  rw [conv_eq K (a i) x, conv_eq K (b k) x]
  exact this

/-- Weighted Cauchy–Schwarz in kernel form. -/
theorem abs_integral_kernel_le (hK : Continuous K) (hKc : HasCompactSupport K)
    (hK0 : ∀ x, 0 ≤ K x) (x : E2) {ι κ : Type*} [Fintype ι] [Fintype κ] {f : E2 → ℝ}
    {Y : ι → E2 → ℝ} {Z : κ → E2 → ℝ} (hY : ∀ i, Continuous (Y i))
    (hZ : ∀ k, Continuous (Z k)) {c : ℝ} (hc : 0 ≤ c)
    (hfb : ∀ y, |f y| ≤ c * (√(∑ i, Y i y ^ 2) * √(∑ k, Z k y ^ 2))) :
    |∫ y, K (x - y) * f y| ≤
      c * (√(∫ y, K (x - y) * ∑ i, Y i y ^ 2) * √(∫ y, K (x - y) * ∑ k, Z k y ^ 2)) := by
  have cY : Continuous fun y => ∑ i, Y i y ^ 2 := continuous_finsetSum _ fun i _ => (hY i).pow 2
  have cZ : Continuous fun y => ∑ k, Z k y ^ 2 := continuous_finsetSum _ fun k _ => (hZ k).pow 2
  have iY := integrable_kernel_mul hK hKc cY x
  have iZ := integrable_kernel_mul hK hKc cZ x
  have A0 : 0 ≤ ∫ y, K (x - y) * ∑ i, Y i y ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hK0 _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have B0 : 0 ≤ ∫ y, K (x - y) * ∑ k, Z k y ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hK0 _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have key : ∀ t : ℝ, 0 < t → |∫ y, K (x - y) * f y| ≤
      (t * (c ^ 2 * ∫ y, K (x - y) * ∑ i, Y i y ^ 2) +
        (∫ y, K (x - y) * ∑ k, Z k y ^ 2) / t) / 2 := by
    intro t ht
    have hint : Integrable fun y => t * c ^ 2 / 2 * (K (x - y) * ∑ i, Y i y ^ 2) +
        1 / (2 * t) * (K (x - y) * ∑ k, Z k y ^ 2) :=
      (iY.const_mul _).add (iZ.const_mul _)
    calc |∫ y, K (x - y) * f y| ≤ ∫ y, |K (x - y) * f y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, (t * c ^ 2 / 2 * (K (x - y) * ∑ i, Y i y ^ 2) +
            1 / (2 * t) * (K (x - y) * ∑ k, Z k y ^ 2)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) hint
            (Eventually.of_forall fun y => ?_)
          have hb := hfb y
          change |K (x - y) * f y| ≤ t * c ^ 2 / 2 * (K (x - y) * ∑ i, Y i y ^ 2) +
            1 / (2 * t) * (K (x - y) * ∑ k, Z k y ^ 2)
          rw [abs_mul, abs_of_nonneg (hK0 _)]
          have hK := hK0 (x - y)
          -- c √a √b ≤ (t c² a + b / t) / 2
          set a := ∑ i, Y i y ^ 2
          set b := ∑ k, Z k y ^ 2
          have hsa : √a ^ 2 = a := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (Y i y))
          have hsb : √b ^ 2 = b := Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (Z k y))
          have hcs : c * (√a * √b) ≤ t * c ^ 2 / 2 * a + 1 / (2 * t) * b := by
            have key : 2 * t * (c * (√a * √b)) ≤ t ^ 2 * c ^ 2 * a + b := by
              have e1 : t ^ 2 * c ^ 2 * a = (t * c * √a) ^ 2 := by rw [mul_pow, hsa]; ring
              have e2 : b = √b ^ 2 := hsb.symm
              nlinarith [sq_nonneg (t * c * √a - √b)]
            rw [show t * c ^ 2 / 2 * a + 1 / (2 * t) * b = (t ^ 2 * c ^ 2 * a + b) / (2 * t) by
              field_simp, le_div_iff₀ (by positivity)]
            linarith
          calc K (x - y) * |f y| ≤ K (x - y) * (c * (√a * √b)) :=
                mul_le_mul_of_nonneg_left hb hK
            _ ≤ K (x - y) * (t * c ^ 2 / 2 * a + 1 / (2 * t) * b) :=
                mul_le_mul_of_nonneg_left hcs hK
            _ = _ := by ring
      _ = _ := by
          rw [integral_add (iY.const_mul _) (iZ.const_mul _), integral_const_mul,
            integral_const_mul]
          field_simp
  have := le_sqrt_mul_sqrt (mul_nonneg (sq_nonneg c) A0) B0 key
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at this
  linarith

end Kernels

/-! ### One mollification step -/

section Step

variable (ker : Kernel)

theorem scaled_even (n : ℕ) : ∀ x, ker.scaled n (-x) = ker.scaled n x := ker.scaled_neg n

theorem mollStep_eq (n : ℕ) (g : E2 → ℝ) (x : E2) :
    mollStep ker n g x = ∫ y, ker.scaled n (x - y) * g y := conv_eq _ _ _

theorem contDiff_mollStep (n : ℕ) {g : E2 → ℝ} (hg : Continuous g) :
    ContDiff ℝ ∞ (mollStep ker n g) := by
  rw [mollStep_eq_Pm]; exact contDiff_Pm ker (Nat.lt_succ_self n) hg

theorem continuous_mollStep (n : ℕ) {g : E2 → ℝ} (hg : Continuous g) :
    Continuous (mollStep ker n g) := (contDiff_mollStep ker n hg).continuous

theorem hasCompactSupport_mollStep (n : ℕ) {g : E2 → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (mollStep ker n g) := by
  rw [mollStep_eq_Pm]; exact hasCompactSupport_Pm ker _ _ hg

theorem pd_pd_mollStep (n : ℕ) {g : E2 → ℝ} (hg : ContDiff ℝ 2 g) (i j : Fin 2) :
    pd i (pd j (mollStep ker n g)) = mollStep ker n (pd i (pd j g)) := by
  rw [pd_mollStep ker n (hg.of_le (by norm_num)), pd_mollStep ker n (contDiff_one_pd hg j)]

theorem mollStep_add (n : ℕ) {f g : E2 → ℝ} (hf : Continuous f) (hg : Continuous g) (x : E2) :
    mollStep ker n (fun y => f y + g y) x = mollStep ker n f x + mollStep ker n g x :=
  Conv.conv_add (ker.continuous_scaled n) (ker.hasCompactSupport_scaled n) hf hg x

theorem mollStep_sub (n : ℕ) {f g : E2 → ℝ} (hf : Continuous f) (hg : Continuous g) (x : E2) :
    mollStep ker n (fun y => f y - g y) x = mollStep ker n f x - mollStep ker n g x :=
  Conv.conv_sub (ker.continuous_scaled n) (ker.hasCompactSupport_scaled n) hf hg x

theorem mollStep_const_mul (n : ℕ) (c : ℝ) (f : E2 → ℝ) (x : E2) :
    mollStep ker n (fun y => c * f y) x = c * mollStep ker n f x := conv_const_mul _ _ _ _

theorem mollStep_sum (n : ℕ) {ι : Type*} (s : Finset ι) {f : ι → E2 → ℝ}
    (hf : ∀ i, Continuous (f i)) (x : E2) :
    mollStep ker n (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, mollStep ker n (f i) x :=
  conv_sum (ker.continuous_scaled n) (ker.hasCompactSupport_scaled n) s hf x

/-- Adjointness of `ω_n *`. -/
theorem integral_mul_mollStep (n : ℕ) {f Ψ : E2 → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hΨ : Continuous Ψ) :
    ∫ x, Ψ x * mollStep ker n f x = ∫ y, mollStep ker n Ψ y * f y :=
  integral_mul_conv (ker.continuous_scaled n) (ker.hasCompactSupport_scaled n)
    (scaled_even ker n) hf hfc hΨ

theorem integral_mollStep (n : ℕ) {f : E2 → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ x, mollStep ker n f x = ∫ x, f x :=
  integral_conv (ker.continuous_scaled n) (ker.hasCompactSupport_scaled n) (scaled_even ker n)
    (ker.integral_scaled n) hf hfc

/-- `Var^ω_n φ = ω_n * |φ|² - |ω_n * φ|²`. -/
theorem varW_eq {ι : Type*} [Fintype ι] (n : ℕ) {φ : ι → E2 → ℝ} (hφ : ∀ i, Continuous (φ i))
    (x : E2) :
    varW ker n φ x = mollStep ker n (fun y => ∑ i, φ i y ^ 2) x -
      ∑ i, mollStep ker n (φ i) x ^ 2 := by
  classical
  have hK := ker.continuous_scaled n
  have hKc := ker.hasCompactSupport_scaled n
  have h := integral_cov_family hK hKc (ker.integral_scaled n) x φ φ hφ hφ
    (fun i k => if i = k then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  unfold varW
  have e1 : (fun y => ker.scaled n (x - y) * ∑ i, (φ i y - mollStep ker n (φ i) x) ^ 2) =
      fun y => ker.scaled n (x - y) * ∑ i, ((φ i y - conv (ker.scaled n) (φ i) x) *
        (φ i y - conv (ker.scaled n) (φ i) x)) := by
    funext y; simp [sq, mollStep]
  rw [e1, h, mollStep_eq]
  simp [sq, mollStep]

theorem varW_nonneg {ι : Type*} [Fintype ι] (n : ℕ) (φ : ι → E2 → ℝ) (x : E2) :
    0 ≤ varW ker n φ x :=
  integral_nonneg fun _ => mul_nonneg (ker.scaled_nonneg n _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem continuous_varW {ι : Type*} [Fintype ι] (n : ℕ) {φ : ι → E2 → ℝ}
    (hφ : ∀ i, Continuous (φ i)) : Continuous (varW ker n φ) := by
  have e : varW ker n φ = fun x => mollStep ker n (fun y => ∑ i, φ i y ^ 2) x -
      ∑ i, mollStep ker n (φ i) x ^ 2 := funext (varW_eq ker n hφ)
  rw [e]
  exact (continuous_mollStep ker n (continuous_finsetSum _ fun i _ => (hφ i).pow 2)).sub
    (continuous_finsetSum _ fun i _ => (continuous_mollStep ker n (hφ i)).pow 2)

theorem hasCompactSupport_varW {ι : Type*} [Fintype ι] (n : ℕ) {φ : ι → E2 → ℝ}
    (hφ : ∀ i, Continuous (φ i)) (hφc : ∀ i, HasCompactSupport (φ i)) :
    HasCompactSupport (varW ker n φ) := by
  have e : varW ker n φ = fun x => mollStep ker n (fun y => ∑ i, φ i y ^ 2) x -
      ∑ i, mollStep ker n (φ i) x ^ 2 := funext (varW_eq ker n hφ)
  rw [e]
  have h1 : HasCompactSupport fun y => ∑ i, φ i y ^ 2 := by
    have : (fun y => ∑ i, φ i y ^ 2) = ∑ i, fun y => φ i y ^ 2 := by funext y; simp
    rw [this]
    exact HasCompactSupport.finset_sum fun i _ =>
      (hφc i).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  refine (hasCompactSupport_mollStep ker n h1).sub ?_
  have : (fun x => ∑ i, mollStep ker n (φ i) x ^ 2) = ∑ i, fun x => mollStep ker n (φ i) x ^ 2 := by
    funext y; simp
  rw [this]
  exact HasCompactSupport.finset_sum fun i _ =>
    (hasCompactSupport_mollStep ker n (hφc i)).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)

theorem integrable_varW {ι : Type*} [Fintype ι] (n : ℕ) {φ : ι → E2 → ℝ}
    (hφ : ∀ i, Continuous (φ i)) (hφc : ∀ i, HasCompactSupport (φ i)) :
    Integrable (varW ker n φ) :=
  (continuous_varW ker n hφ).integrable_of_hasCompactSupport (hasCompactSupport_varW ker n hφ hφc)

/-- `ω_k * g → g` uniformly, for `g ∈ C_c`. -/
theorem mollStep_unif {g : E2 → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ k in atTop, ∀ x, |mollStep ker k g x - g x| ≤ η := by
  obtain ⟨δ, hδ, h⟩ :=
    Metric.uniformContinuous_iff.mp (hgc.uniformContinuous_of_continuous hg) η hη
  have ht : ∀ᶠ k : ℕ in atTop, epsM k / 4 < δ := by
    have : Tendsto (fun k => epsM k / 4) atTop (𝓝 0) := by
      unfold epsM
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).div_const 4
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [ht] with k hk x
  have hsupp : Function.support (ker.scaled k) ⊆ ball 0 (epsM k / 4) := fun y hy => by
    rw [mem_ball_zero_iff]
    by_contra h'
    exact hy (ker.scaled_eq_zero k (not_lt.1 h'))
  have := dist_convolution_le (μ := volume) (f := ker.scaled k) (g := g) (x₀ := x)
    (z₀ := g x) hη.le hsupp (ker.scaled_nonneg k) (ker.integral_scaled k) hg.aestronglyMeasurable
    fun y hy => (h (lt_trans (mem_ball.1 hy) hk)).le
  rw [Real.dist_eq] at this
  exact this

theorem epsM_le_one (k : ℕ) : epsM k ≤ 1 := by
  unfold epsM; exact pow_le_one₀ (by norm_num) (by norm_num)

theorem mollStep_eq_zero {g : E2 → ℝ} {k : ℕ} {x : E2} (hx : x ∉ cthickening 1 (tsupport g)) :
    mollStep ker k g x = 0 := by
  unfold mollStep conv
  have : ∀ y, ker.scaled k y * g (x - y) = 0 := fun y => by
    by_cases hy : ‖y‖ < epsM k / 4
    · have hxy : x - y ∉ tsupport g := fun h => hx (mem_cthickening_of_dist_le x (x - y) 1 _ h
        (by rw [dist_eq_norm, sub_sub_cancel]; linarith [epsM_le_one k]))
      rw [image_eq_zero_of_notMem_tsupport hxy, mul_zero]
    · rw [ker.scaled_eq_zero k (not_lt.1 hy), zero_mul]
  simp [this]

end Step

end Charge

end ClampedCone
