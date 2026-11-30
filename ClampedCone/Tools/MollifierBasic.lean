/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Convolution
/-!
# Iterated mollification: basic properties ([CC] §4.1, (K1)–(K3))

- support, integral and smoothness of `ω_m`; Glaeser's inequality for `ω_m` (`Kernel.glaeser`),
  which gives the constant `C_F`;
- `P_{[m,N)}`: smoothness, derivatives commute, compact support, locality (K1);
- the cumulative kernel `Ω_m`: `P_{[m,N)} g = Ω_m * g`, (K2), (K3);
- an explicit kernel `stdKernel`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

open Conv

/-- `ε_m = 2^{-m} > 0`. -/
theorem epsM_pos (m : ℕ) : 0 < epsM m := by unfold epsM; positivity

theorem Kernel.scaled_nonneg (ker : Kernel) (m : ℕ) (x : E2) : 0 ≤ ker.scaled m x := by
  unfold Kernel.scaled; exact mul_nonneg (by positivity) (ker.nonneg _)

theorem epsM_succ (m : ℕ) : epsM (m + 1) = epsM m / 2 := by
  unfold epsM; rw [pow_succ]; ring

theorem two_pow_mul_epsM (m : ℕ) : (2 : ℝ) ^ m * epsM m = 1 := by
  unfold epsM; rw [← mul_pow]; norm_num

theorem Kernel.scaled_eq_zero (ker : Kernel) (m : ℕ) {x : E2} (hx : epsM m / 4 ≤ ‖x‖) :
    ker.scaled m x = 0 := by
  unfold Kernel.scaled
  rw [ker.eq_zero _ ?_, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 := two_pow_mul_epsM m
  have : (2 : ℝ) ^ m * (epsM m / 4) ≤ 2 ^ m * ‖x‖ :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  linarith

theorem Kernel.integral_scaled (ker : Kernel) (m : ℕ) : ∫ x, ker.scaled m x = 1 := by
  unfold Kernel.scaled
  rw [integral_const_mul, Measure.integral_comp_smul, finrank_euclideanSpace_fin,
    ker.integral_eq_one, smul_eq_mul, mul_one, abs_of_pos (by positivity), ← pow_mul,
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm m 2, mul_inv_cancel₀ (by positivity)]

theorem Kernel.contDiff_scaled (ker : Kernel) (m : ℕ) : ContDiff ℝ ∞ (ker.scaled m) := by
  unfold Kernel.scaled
  exact contDiff_const.mul (ker.smooth.comp (contDiff_id.const_smul _))

theorem Kernel.scaled_neg (ker : Kernel) (m : ℕ) (x : E2) : ker.scaled m (-x) = ker.scaled m x := by
  unfold Kernel.scaled
  rw [ker.radial (((2 : ℝ) ^ m) • -x) (((2 : ℝ) ^ m) • x) (by rw [smul_neg, norm_neg])]

theorem Kernel.continuous_scaled (ker : Kernel) (m : ℕ) : Continuous (ker.scaled m) :=
  (ker.contDiff_scaled m).continuous

theorem Kernel.scaled_eq_zero' (ker : Kernel) (m : ℕ) :
    ∀ x : E2, epsM m / 4 ≤ ‖x‖ → ker.scaled m x = 0 := fun _ hx => ker.scaled_eq_zero m hx

theorem Kernel.hasCompactSupport_scaled (ker : Kernel) (m : ℕ) :
    HasCompactSupport (ker.scaled m) :=
  hasCompactSupport_of_eq_zero (ker.scaled_eq_zero' m)

theorem Kernel.hasCompactSupport (ker : Kernel) : HasCompactSupport ker.toFun :=
  hasCompactSupport_of_eq_zero ker.eq_zero

theorem Kernel.integrable_scaled (ker : Kernel) (m : ℕ) : Integrable (ker.scaled m) :=
  (ker.continuous_scaled m).integrable_of_hasCompactSupport (ker.hasCompactSupport_scaled m)

theorem Kernel.hasFDerivAt_scaled (ker : Kernel) (m : ℕ) (x : E2) :
    HasFDerivAt (ker.scaled m) (((4 : ℝ) ^ m * 2 ^ m) • fderiv ℝ ker.toFun (((2 : ℝ) ^ m) • x))
      x := by
  have h1 : HasFDerivAt (fun x : E2 => ((2 : ℝ) ^ m) • x)
      (((2 : ℝ) ^ m) • ContinuousLinearMap.id ℝ E2) x :=
    (((2 : ℝ) ^ m) • ContinuousLinearMap.id ℝ E2).hasFDerivAt
  have h2 := ((ker.smooth.differentiable (by simp)) (((2 : ℝ) ^ m) • x)).hasFDerivAt.comp x h1
  have h3 : HasFDerivAt (ker.scaled m) _ x := h2.const_mul ((4 : ℝ) ^ m)
  refine h3.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
    Function.comp_apply, ContinuousLinearMap.coe_id', id_eq, map_smul, smul_eq_mul]
  ring

theorem Kernel.norm_fderiv_scaled (ker : Kernel) (m : ℕ) (x : E2) :
    ‖fderiv ℝ (ker.scaled m) x‖ = 8 ^ m * ‖fderiv ℝ ker.toFun (((2 : ℝ) ^ m) • x)‖ := by
  rw [(ker.hasFDerivAt_scaled m x).fderiv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), ← mul_pow]
  norm_num

/-- A second-order Taylor bound: `f(x + u) ≤ f(x) + Df(x)u + M|u|²/2` if `‖D²f‖ ≤ M`. -/
theorem taylor_le {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M) (x u : E2) :
    f (x + u) ≤ f x + fderiv ℝ f x u + M / 2 * ‖u‖ ^ 2 := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  set ψ : ℝ → ℝ := fun s => f (x + s • u) - s * fderiv ℝ f x u - M / 2 * ‖u‖ ^ 2 * s ^ 2
  have hψ : ∀ s, HasDerivAt ψ (fderiv ℝ f (x + s • u) u - fderiv ℝ f x u
      - M / 2 * ‖u‖ ^ 2 * (2 * s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x + s • u) u s := by
      simpa using ((hasDerivAt_id s).smul_const u).const_add x
    have h2 := (hfd (x + s • u)).hasFDerivAt.comp_hasDerivAt s h1
    have h3 := (hasDerivAt_id s).mul_const (fderiv ℝ f x u)
    have h4 := ((hasDerivAt_id s).pow 2).const_mul (M / 2 * ‖u‖ ^ 2)
    convert (h2.sub h3).sub h4 using 1
    · rfl
    · simp only [id_eq, one_mul, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hanti : AntitoneOn ψ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ => (hψ s).continuousAt.continuousWithinAt)
      (fun s _ => (hψ s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hψ s).deriv]
    have hmv := (convex_univ : Convex ℝ (univ : Set E2)).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ f) (fun y _ => hd y) (fun y _ => hM y) (mem_univ x) (mem_univ (x + s • u))
    have h5 : fderiv ℝ f (x + s • u) u - fderiv ℝ f x u ≤
        ‖fderiv ℝ f (x + s • u) - fderiv ℝ f x‖ * ‖u‖ := by
      have := (fderiv ℝ f (x + s • u) - fderiv ℝ f x).le_opNorm u
      rw [sub_apply, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1] at hmv
    have h6 := mul_le_mul_of_nonneg_right hmv (norm_nonneg u)
    nlinarith [norm_nonneg u]
  have := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [ψ, one_smul, one_mul, zero_smul, add_zero, zero_mul, one_pow, mul_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at this
  linarith

/-- Glaeser's inequality: `|∇f|² ≤ 2M f` for `f ≥ 0` with `‖D²f‖ ≤ M`. -/
theorem glaeser_aux {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (hf0 : ∀ x, 0 ≤ f x) {M : ℝ}
    (hM0 : 0 < M) (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M) (x : E2) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ 2 * M * f x := by
  have hb : ∀ u, |fderiv ℝ f x u| ≤ √(2 * M * f x) * ‖u‖ := by
    intro u
    rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (by have := hf0 x; positivity)]
    apply Real.abs_le_sqrt
    by_cases hu : u = 0
    · simp [hu]
    have hN : 0 < ‖u‖ ^ 2 := by positivity
    set a := fderiv ℝ f x u
    set N := ‖u‖ ^ 2
    set t := -a / (M * N)
    have h := taylor_le hf hM x (t • u)
    have h0 := hf0 (x + t • u)
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
    have e : t * a + M / 2 * (t ^ 2 * N) = -(a ^ 2 / (2 * M * N)) := by
      simp only [t]; field_simp; ring
    have h7 : a ^ 2 / (2 * M * N) ≤ f x := by linarith
    rw [div_le_iff₀ (by positivity)] at h7
    linarith
  have hn : ‖fderiv ℝ f x‖ ≤ √(2 * M * f x) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hb
  calc ‖fderiv ℝ f x‖ ^ 2 ≤ √(2 * M * f x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = 2 * M * f x := Real.sq_sqrt (by have := hf0 x; positivity)

theorem exists_bound_fderiv_fderiv {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ M, 0 < M ∧ ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M := by
  obtain ⟨C, hC⟩ := ((hf.fderiv_right (m := 1) (by simp)).continuous_fderiv one_ne_zero
    ).bounded_above_of_compact_support ((hfc.fderiv ℝ).fderiv ℝ)
  exact ⟨max C 1, by positivity, fun y => (hC y).trans (le_max_left _ _)⟩

/-- Glaeser's inequality for `ω_m`: `|∇ω_m|² ≤ G 16^m ω_m`. With `supp ω_m ⊂ B_{ε_m/4}` this gives
`∫_{ω_m>0} |∇ω_m|²/ω_m ≤ G 16^m |B_{ε_m/4}| = (G π/16) 4^m`, the bound `4^m C_F` of [CC] §4.1. -/
theorem Kernel.glaeser (ker : Kernel) : ∃ G, 0 ≤ G ∧ ∀ (m : ℕ) (x : E2),
    ‖fderiv ℝ (ker.scaled m) x‖ ^ 2 ≤ G * 16 ^ m * ker.scaled m x := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_fderiv_fderiv ker.smooth ker.hasCompactSupport
  refine ⟨2 * M, by positivity, fun m x => ?_⟩
  have h := glaeser_aux (ker.smooth.of_le (by simp)) ker.nonneg hM0 hM (((2 : ℝ) ^ m) • x)
  rw [ker.norm_fderiv_scaled, mul_pow, Kernel.scaled]
  calc ((8 : ℝ) ^ m) ^ 2 * ‖fderiv ℝ ker.toFun (((2 : ℝ) ^ m) • x)‖ ^ 2
      ≤ ((8 : ℝ) ^ m) ^ 2 * (2 * M * ker.toFun (((2 : ℝ) ^ m) • x)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * M * 16 ^ m * (4 ^ m * ker.toFun (((2 : ℝ) ^ m) • x)) := by
        rw [← pow_mul, mul_comm m 2, pow_mul, show ((8 : ℝ) ^ 2) = 16 * 4 by norm_num, mul_pow]
        ring

theorem Pm_of_le (ker : Kernel) {m N : ℕ} (h : N ≤ m) (g : E2 → ℝ) : Pm ker m N g = g := by
  unfold Pm; rw [Nat.sub_eq_zero_of_le h]; rfl

theorem Pm_of_lt (ker : Kernel) {m N : ℕ} (h : m < N) (g : E2 → ℝ) :
    Pm ker m N g = mollStep ker m (Pm ker (m + 1) N g) := by
  unfold Pm
  obtain ⟨k, hk⟩ : ∃ k, N - m = k + 1 := ⟨N - m - 1, by omega⟩
  rw [hk, mollIter, show N - (m + 1) = k by omega]

/-! ### Iterated mollification: induction on the number of steps -/

theorem mollIter_succ (ker : Kernel) (m k : ℕ) (g : E2 → ℝ) :
    mollIter ker m (k + 1) g = conv (ker.scaled m) (mollIter ker (m + 1) k g) := rfl

theorem continuous_mollIter (ker : Kernel) {g : E2 → ℝ} (hg : Continuous g) :
    ∀ k m, Continuous (mollIter ker m k g)
  | 0, _ => hg
  | k + 1, m => continuous_conv (ker.continuous_scaled m) (ker.hasCompactSupport_scaled m)
      (continuous_mollIter ker hg k (m + 1))

theorem contDiff_one_mollIter (ker : Kernel) {g : E2 → ℝ} (hg : ContDiff ℝ 1 g) :
    ∀ k m, ContDiff ℝ 1 (mollIter ker m k g)
  | 0, _ => hg
  | k + 1, m => contDiff_conv_left ((ker.contDiff_scaled m).of_le (by simp))
      (ker.hasCompactSupport_scaled m) (continuous_mollIter ker hg.continuous k (m + 1))

theorem pd_mollIter (ker : Kernel) {g : E2 → ℝ} (hg : ContDiff ℝ 1 g) (i : Fin 2) :
    ∀ k m, pd i (mollIter ker m k g) = mollIter ker m k (pd i g)
  | 0, _ => rfl
  | k + 1, m => by
      funext x
      rw [mollIter_succ, mollIter_succ, pd_conv_right (ker.continuous_scaled m)
        (ker.hasCompactSupport_scaled m) (contDiff_one_mollIter ker hg k (m + 1)),
        pd_mollIter ker hg i k (m + 1)]

theorem hasCompactSupport_mollIter (ker : Kernel) {g : E2 → ℝ} (hg : HasCompactSupport g) :
    ∀ k m, HasCompactSupport (mollIter ker m k g)
  | 0, _ => hg
  | k + 1, m => conv_hasCompactSupport (ker.hasCompactSupport_scaled m)
      (hasCompactSupport_mollIter ker hg k (m + 1))

theorem mollIter_congr (ker : Kernel) {g g' : E2 → ℝ} :
    ∀ k m (x : E2), (∀ y ∈ closedBall x (epsM m / 2 - epsM (m + k) / 2), g y = g' y) →
      mollIter ker m k g x = mollIter ker m k g' x
  | 0, m, x, h => h x (mem_closedBall_self (by simp))
  | k + 1, m, x, h => by
      rw [mollIter_succ, mollIter_succ]
      unfold conv
      congr 1; funext y
      by_cases hy : epsM m / 4 ≤ ‖y‖
      · rw [ker.scaled_eq_zero m hy, zero_mul, zero_mul]
      rw [not_le] at hy
      congr 1
      refine mollIter_congr ker k (m + 1) (x - y) fun z hz => h z ?_
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      rw [epsM_succ, show m + 1 + k = m + (k + 1) by ring] at hz
      calc ‖z - x‖ = ‖(z - (x - y)) - y‖ := by congr 1; abel
        _ ≤ ‖z - (x - y)‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ epsM m / 2 - epsM (m + (k + 1)) / 2 := by linarith

theorem mollIter_add (ker : Kernel) {g g' : E2 → ℝ} (hg : Continuous g) (hg' : Continuous g') :
    ∀ k m, mollIter ker m k (fun y => g y + g' y) =
      fun x => mollIter ker m k g x + mollIter ker m k g' x
  | 0, _ => rfl
  | k + 1, m => by
      funext x
      rw [mollIter_succ, mollIter_succ, mollIter_succ, mollIter_add ker hg hg' k (m + 1)]
      exact conv_add (ker.continuous_scaled m) (ker.hasCompactSupport_scaled m)
        (continuous_mollIter ker hg k (m + 1)) (continuous_mollIter ker hg' k (m + 1)) x

theorem mollIter_mono (ker : Kernel) {g g' : E2 → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (h : ∀ y, g y ≤ g' y) : ∀ k m x, mollIter ker m k g x ≤ mollIter ker m k g' x
  | 0, _, x => h x
  | k + 1, m, x => by
      rw [mollIter_succ, mollIter_succ]
      exact conv_mono (ker.continuous_scaled m) (ker.hasCompactSupport_scaled m)
        (ker.scaled_nonneg m) (continuous_mollIter ker hg k (m + 1))
        (continuous_mollIter ker hg' k (m + 1)) (mollIter_mono ker hg hg' h k (m + 1)) x

theorem mollIter_const (ker : Kernel) (c : ℝ) :
    ∀ k m, mollIter ker m k (fun _ => c) = fun _ => c
  | 0, _ => rfl
  | k + 1, m => by
      funext x
      rw [mollIter_succ, mollIter_const ker c k (m + 1)]
      exact conv_const (ker.integral_scaled m) c x

theorem continuous_Pm (ker : Kernel) (m N : ℕ) {g : E2 → ℝ} (hg : Continuous g) :
    Continuous (Pm ker m N g) := continuous_mollIter ker hg _ _

/-- `P_{[m,N)} g` is smooth for `m < N` and continuous `g`. -/
theorem contDiff_Pm (ker : Kernel) {m N : ℕ} (h : m < N) {g : E2 → ℝ} (hg : Continuous g) :
    ContDiff ℝ ∞ (Pm ker m N g) := by
  rw [Pm_of_lt ker h]
  exact contDiff_conv_left (ker.contDiff_scaled m) (ker.hasCompactSupport_scaled m)
    (continuous_Pm ker _ _ hg)

/-- Derivatives commute with mollification. -/
theorem pd_Pm (ker : Kernel) (m N : ℕ) {g : E2 → ℝ} (hg : ContDiff ℝ 1 g) (i : Fin 2) :
    pd i (Pm ker m N g) = Pm ker m N (pd i g) := pd_mollIter ker hg i _ _

theorem mollStep_eq_Pm (ker : Kernel) (m : ℕ) (g : E2 → ℝ) :
    mollStep ker m g = Pm ker m (m + 1) g := by
  rw [Pm_of_lt ker (Nat.lt_succ_self m), Pm_of_le ker le_rfl]

theorem pd_mollStep (ker : Kernel) (m : ℕ) {g : E2 → ℝ} (hg : ContDiff ℝ 1 g) (i : Fin 2) :
    pd i (mollStep ker m g) = mollStep ker m (pd i g) := by
  rw [mollStep_eq_Pm, mollStep_eq_Pm, pd_Pm ker m (m + 1) hg i]

theorem hasCompactSupport_Pm (ker : Kernel) (m N : ℕ) {g : E2 → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (Pm ker m N g) := hasCompactSupport_mollIter ker hg _ _

/-- (K1), locality: `P_{[m,N)} g(x)` depends only on `g` on `B_{ε_m/2}(x)`. -/
theorem Pm_congr (ker : Kernel) (m N : ℕ) {g g' : E2 → ℝ} {x : E2}
    (h : ∀ y ∈ ball x (epsM m / 2), g y = g' y) : Pm ker m N g x = Pm ker m N g' x := by
  refine mollIter_congr ker _ m x fun y hy => h y ?_
  rw [mem_closedBall] at hy
  rw [mem_ball]
  have := epsM_pos (m + (N - m))
  linarith

/-- `P_{[m,N)}` is linear and monotone, and fixes constants. -/
theorem Pm_add (ker : Kernel) (m N : ℕ) {g g' : E2 → ℝ} (hg : Continuous g) (hg' : Continuous g') :
    Pm ker m N (fun y => g y + g' y) = fun x => Pm ker m N g x + Pm ker m N g' x :=
  mollIter_add ker hg hg' _ _

theorem Pm_mono (ker : Kernel) (m N : ℕ) {g g' : E2 → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (h : ∀ y, g y ≤ g' y) (x : E2) : Pm ker m N g x ≤ Pm ker m N g' x :=
  mollIter_mono ker hg hg' h _ _ x

theorem Pm_const (ker : Kernel) (m N : ℕ) (c : ℝ) : Pm ker m N (fun _ => c) = fun _ => c :=
  mollIter_const ker c _ _

/-! ### The cumulative kernel -/

theorem OmegaK_zero (ker : Kernel) (m : ℕ) : OmegaK ker m 0 = ker.scaled m := rfl

theorem OmegaK_succ (ker : Kernel) (m k : ℕ) :
    OmegaK ker m (k + 1) = conv (ker.scaled m) (OmegaK ker (m + 1) k) := rfl

theorem OmegaK_eq_zero (ker : Kernel) :
    ∀ k m (x : E2), epsM m / 2 - epsM (m + k + 1) / 2 ≤ ‖x‖ → OmegaK ker m k x = 0
  | 0, m, x, hx => by
      rw [OmegaK_zero]
      refine ker.scaled_eq_zero m ?_
      rw [add_zero, epsM_succ] at hx; linarith
  | k + 1, m, x, hx => by
      rw [OmegaK_succ]
      unfold conv
      have : (fun y => ker.scaled m y * OmegaK ker (m + 1) k (x - y)) = fun _ => 0 := by
        funext y
        by_cases hy : epsM m / 4 ≤ ‖y‖
        · rw [ker.scaled_eq_zero m hy, zero_mul]
        rw [not_le] at hy
        rw [OmegaK_eq_zero ker k (m + 1) (x - y) ?_, mul_zero]
        have := norm_sub_norm_le x y
        rw [epsM_succ, show m + 1 + k + 1 = m + (k + 1) + 1 by ring]
        linarith
      rw [this, integral_zero]

theorem OmegaK_eq_zero' (ker : Kernel) (m k : ℕ) (x : E2) (hx : epsM m / 2 ≤ ‖x‖) :
    OmegaK ker m k x = 0 :=
  OmegaK_eq_zero ker k m x (by have := epsM_pos (m + k + 1); linarith)

theorem hasCompactSupport_OmegaK (ker : Kernel) (m k : ℕ) : HasCompactSupport (OmegaK ker m k) :=
  hasCompactSupport_of_eq_zero (OmegaK_eq_zero' ker m k)

theorem contDiff_OmegaK (ker : Kernel) : ∀ k m, ContDiff ℝ ∞ (OmegaK ker m k)
  | 0, m => ker.contDiff_scaled m
  | k + 1, m => contDiff_conv_left (ker.contDiff_scaled m) (ker.hasCompactSupport_scaled m)
      (contDiff_OmegaK ker k (m + 1)).continuous

theorem continuous_OmegaK (ker : Kernel) (m k : ℕ) : Continuous (OmegaK ker m k) :=
  (contDiff_OmegaK ker k m).continuous

theorem integrable_OmegaK (ker : Kernel) (m k : ℕ) : Integrable (OmegaK ker m k) :=
  (continuous_OmegaK ker m k).integrable_of_hasCompactSupport (hasCompactSupport_OmegaK ker m k)

theorem OmegaK_nonneg (ker : Kernel) : ∀ k m (x : E2), 0 ≤ OmegaK ker m k x
  | 0, m, x => ker.scaled_nonneg m x
  | k + 1, m, _ => integral_nonneg fun y =>
      mul_nonneg (ker.scaled_nonneg m y) (OmegaK_nonneg ker k (m + 1) _)

theorem integral_OmegaK (ker : Kernel) : ∀ k m, ∫ x, OmegaK ker m k x = 1
  | 0, m => ker.integral_scaled m
  | k + 1, m => by
      rw [OmegaK_succ, conv_eq_convolution, integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
        (ker.integrable_scaled m)
        (integrable_OmegaK ker (m + 1) k), ker.integral_scaled, integral_OmegaK ker k (m + 1)]
      simp

theorem OmegaK_neg (ker : Kernel) : ∀ k m (x : E2), OmegaK ker m k (-x) = OmegaK ker m k x
  | 0, m, x => ker.scaled_neg m x
  | k + 1, m, x => by
      rw [OmegaK_succ]
      unfold conv
      rw [← integral_neg_eq_self]
      congr 1; funext y
      rw [ker.scaled_neg, show -x - -y = -(x - y) by abel, OmegaK_neg ker k (m + 1)]

theorem mollIter_eq_conv (ker : Kernel) {g : E2 → ℝ} (hg : Continuous g) :
    ∀ k m, mollIter ker m (k + 1) g = conv (OmegaK ker m k) g
  | 0, m => rfl
  | k + 1, m => by
      funext x
      rw [mollIter_succ, mollIter_eq_conv ker hg k (m + 1), OmegaK_succ]
      exact conv_assoc (ker.continuous_scaled m) (ker.hasCompactSupport_scaled m)
        (continuous_OmegaK ker _ _) (hasCompactSupport_OmegaK ker _ _) hg x

/-- `P_{[m,N)} g = Ω_m * g` for `m < N`. -/
theorem Pm_eq_conv (ker : Kernel) {m N : ℕ} (h : m < N) {g : E2 → ℝ} (hg : Continuous g) :
    Pm ker m N g = conv (OmegaK ker m (N - m - 1)) g := by
  unfold Pm
  rw [show N - m = (N - m - 1) + 1 by omega]
  exact mollIter_eq_conv ker hg _ m

theorem integral_norm_fderiv_scaled (ker : Kernel) (m : ℕ) :
    ∫ x, ‖fderiv ℝ (ker.scaled m) x‖ = 2 ^ m * ∫ x, ‖fderiv ℝ ker.toFun x‖ := by
  simp_rw [ker.norm_fderiv_scaled]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => ‖fderiv ℝ ker.toFun x‖),
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity), ← mul_assoc]
  congr 1
  rw [← pow_mul, mul_comm m 2, pow_mul, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
  field_simp
  norm_num

theorem integrable_norm_fderiv_OmegaK (ker : Kernel) (m k : ℕ) :
    Integrable fun x => ‖fderiv ℝ (OmegaK ker m k) x‖ :=
  (((contDiff_OmegaK ker k m).continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport
    ((hasCompactSupport_OmegaK ker m k).fderiv ℝ).norm

/-- (K1), (K2), (K3) for the cumulative kernel: smooth, nonnegative, even, integral `1`,
supported in `B_{ε_m/2}`, `|Ω_m| ≤ c₁ 4^m`, `|∇Ω_m| ≤ c₁ 8^m`, `‖∇Ω_m‖_{L¹} ≤ c₁ 2^m`. -/
theorem OmegaK_props (ker : Kernel) : ∃ c₁, 0 ≤ c₁ ∧ ∀ m k : ℕ,
    ContDiff ℝ ∞ (OmegaK ker m k) ∧ (∀ x, 0 ≤ OmegaK ker m k x) ∧
    (∀ x, OmegaK ker m k (-x) = OmegaK ker m k x) ∧ (∫ x, OmegaK ker m k x = 1) ∧
    (∀ x, epsM m / 2 ≤ ‖x‖ → OmegaK ker m k x = 0) ∧
    (∀ x, OmegaK ker m k x ≤ c₁ * 4 ^ m) ∧ (∀ x, ‖fderiv ℝ (OmegaK ker m k) x‖ ≤ c₁ * 8 ^ m) ∧
    (∫ x, ‖fderiv ℝ (OmegaK ker m k) x‖) ≤ c₁ * 2 ^ m := by
  obtain ⟨Sω, hSω⟩ := ker.smooth.continuous.bounded_above_of_compact_support ker.hasCompactSupport
  obtain ⟨Sd, hSd⟩ := (ker.smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (ker.hasCompactSupport.fderiv ℝ)
  set Id := ∫ x, ‖fderiv ℝ ker.toFun x‖
  set c₁ := max (max (max Sω Sd) Id) 0
  have hc0 : 0 ≤ c₁ := le_max_right _ _
  have hSω' : ∀ x, ker x ≤ c₁ := fun x =>
    (le_abs_self _).trans ((hSω x).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _))))
  have hSd' : ∀ x, ‖fderiv ℝ ker.toFun x‖ ≤ c₁ := fun x =>
    (hSd x).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hId : Id ≤ c₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hω4 : ∀ m y, ker.scaled m y ≤ c₁ * 4 ^ m := fun m y => by
    unfold Kernel.scaled; rw [mul_comm c₁]
    exact mul_le_mul_of_nonneg_left (hSω' _) (by positivity)
  have hω8 : ∀ m y, ‖fderiv ℝ (ker.scaled m) y‖ ≤ c₁ * 8 ^ m := fun m y => by
    rw [ker.norm_fderiv_scaled, mul_comm c₁]
    exact mul_le_mul_of_nonneg_left (hSd' _) (by positivity)
  refine ⟨c₁, hc0, fun m k => ⟨contDiff_OmegaK ker k m, OmegaK_nonneg ker k m, OmegaK_neg ker k m,
    integral_OmegaK ker k m, OmegaK_eq_zero' ker m k, ?_, ?_, ?_⟩⟩
  · intro x
    cases k with
    | zero => exact hω4 m x
    | succ k =>
      rw [OmegaK_succ]
      unfold conv
      calc ∫ y, ker.scaled m y * OmegaK ker (m + 1) k (x - y)
          ≤ ∫ y, c₁ * 4 ^ m * OmegaK ker (m + 1) k (x - y) :=
            integral_mono (integrable_conv_integrand (ker.continuous_scaled m)
              (ker.hasCompactSupport_scaled m) (continuous_OmegaK ker _ _) x)
              (((integrable_OmegaK ker (m + 1) k).comp_sub_left x).const_mul _)
              fun y => mul_le_mul_of_nonneg_right (hω4 m y) (OmegaK_nonneg ker _ _ _)
        _ = c₁ * 4 ^ m := by
            rw [integral_const_mul, integral_sub_left_eq_self (OmegaK ker (m + 1) k),
              integral_OmegaK, mul_one]
  · intro x
    cases k with
    | zero => exact hω8 m x
    | succ k =>
      rw [OmegaK_succ]
      refine (norm_fderiv_conv_left_le ((ker.contDiff_scaled m).of_le (by simp))
        (ker.hasCompactSupport_scaled m) (continuous_OmegaK ker _ _) x).trans ?_
      unfold conv
      calc ∫ y, ‖fderiv ℝ (ker.scaled m) y‖ * |OmegaK ker (m + 1) k (x - y)|
          ≤ ∫ y, c₁ * 8 ^ m * OmegaK ker (m + 1) k (x - y) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity)
              (((integrable_OmegaK ker (m + 1) k).comp_sub_left x).const_mul _)
              (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [abs_of_nonneg (OmegaK_nonneg ker _ _ _)]
            exact mul_le_mul_of_nonneg_right (hω8 m y) (OmegaK_nonneg ker _ _ _)
        _ = c₁ * 8 ^ m := by
            rw [integral_const_mul, integral_sub_left_eq_self (OmegaK ker (m + 1) k),
              integral_OmegaK, mul_one]
  · have h0 : ∫ x, ‖fderiv ℝ (ker.scaled m) x‖ ≤ c₁ * 2 ^ m := by
      rw [integral_norm_fderiv_scaled, mul_comm c₁]
      exact mul_le_mul_of_nonneg_left hId (by positivity)
    cases k with
    | zero => exact h0
    | succ k =>
      rw [OmegaK_succ]
      have hi1 : Integrable fun x => ‖fderiv ℝ (ker.scaled m) x‖ :=
        integrable_norm_fderiv_OmegaK ker m 0
      have hi2 : Integrable fun y => |OmegaK ker (m + 1) k y| := (integrable_OmegaK ker _ _).abs
      calc ∫ x, ‖fderiv ℝ (conv (ker.scaled m) (OmegaK ker (m + 1) k)) x‖
          ≤ ∫ x, conv (fun t => ‖fderiv ℝ (ker.scaled m) t‖)
              (fun y => |OmegaK ker (m + 1) k y|) x := by
            refine integral_mono (integrable_norm_fderiv_OmegaK ker m (k + 1)) ?_ fun x =>
              norm_fderiv_conv_left_le ((ker.contDiff_scaled m).of_le (by simp))
                (ker.hasCompactSupport_scaled m) (continuous_OmegaK ker _ _) x
            rw [conv_eq_convolution]
            exact hi1.integrable_convolution _ hi2
        _ = (∫ x, ‖fderiv ℝ (ker.scaled m) x‖) * ∫ y, |OmegaK ker (m + 1) k y| := by
            rw [conv_eq_convolution, integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hi1 hi2]
            rfl
        _ ≤ c₁ * 2 ^ m := by
            simp_rw [abs_of_nonneg (OmegaK_nonneg ker _ _ _)]
            rw [integral_OmegaK, mul_one]; exact h0

/-- The profile of `stdKernel`. -/
def stdProfile (x : E2) : ℝ := expNegInvGlue (1 - 16 * ‖x‖ ^ 2)

theorem contDiff_stdProfile : ContDiff ℝ ∞ stdProfile :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

theorem stdProfile_eq_zero {x : E2} (hx : 1 / 4 ≤ ‖x‖) : stdProfile x = 0 := by
  unfold stdProfile
  refine expNegInvGlue.zero_of_nonpos ?_
  nlinarith

theorem integral_stdProfile_pos : 0 < ∫ y : E2, stdProfile y :=
  contDiff_stdProfile.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := 0) (hasCompactSupport_of_eq_zero fun _ hx => stdProfile_eq_zero hx)
    (fun _ => expNegInvGlue.nonneg _) (by
      unfold stdProfile; rw [norm_zero]; exact (expNegInvGlue.pos_of_pos (by norm_num)).ne')

/-- An explicit kernel, `ω(x) = c · exp(-1/(1 - 16|x|²))` for `|x| < 1/4`. -/
def stdKernel : Kernel where
  toFun x := (∫ y : E2, expNegInvGlue (1 - 16 * ‖y‖ ^ 2))⁻¹ * expNegInvGlue (1 - 16 * ‖x‖ ^ 2)
  smooth := contDiff_const.mul contDiff_stdProfile
  nonneg x := mul_nonneg (inv_nonneg.2 integral_stdProfile_pos.le) (expNegInvGlue.nonneg _)
  eq_zero x hx := by
    change _ * stdProfile x = 0
    rw [stdProfile_eq_zero hx, mul_zero]
  radial x y h := by rw [h]
  integral_eq_one := by
    rw [integral_const_mul]
    exact inv_mul_cancel₀ integral_stdProfile_pos.ne'

end ClampedCone
