/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.MollifierBasic
import ClampedCone.Tools.Convolution
import ClampedCone.Plate.Distance
import Sobolev.ThicknessAverage
import Rigidity.FJM
import Rigidity.LipschitzCube
import Rigidity.FJMAffine

/-!
# Proof of [CC] Theorem 2.2, part 1: tools

Generic tools for the proof of [CC] Theorem 2.2 (§8):
* the mollifier `kh ker h` at a real scale `h` (support in `B_{h/4}`, `∫ = 1`, `|kh| ≤ K₀ h⁻²`,
  `|∂ⱼkh| ≤ K₁ h⁻³`, `∫ ∂ⱼkh = 0`);
* convolution `conv φ g` with a locally integrable `g`: smoothness, derivatives, and integration by
  parts against a weak derivative (`conv_pd_eq_of_weak`);
* the Cauchy–Schwarz bound `(∫ φ(x - y) F y)² ≤ K² |S| ∫_S F²`;
* `SO(3)` as a set of `3 × 3` arrays (`SO3`), and the
  comparison with `distSO`, `fnorm` of `rigidity` and with `dist(·, O(2,3))`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone
namespace ThreeD

open Conv

/-! ### The mollifier at scale `h` -/

/-- `kh(x) = h⁻² ω(x/h)`, supported in `B_{h/4}`. -/
def kh (ker : Kernel) (h : ℝ) (x : E2) : ℝ := (h⁻¹) ^ 2 * ker (h⁻¹ • x)

variable (ker : Kernel)

theorem contDiff_kh (h : ℝ) : ContDiff ℝ ∞ (kh ker h) :=
  contDiff_const.mul (ker.smooth.comp (contDiff_id.const_smul _))

theorem kh_eq_zero {h : ℝ} (hh : 0 < h) {x : E2} (hx : h / 4 ≤ ‖x‖) : kh ker h x = 0 := by
  unfold kh
  rw [ker.eq_zero _ ?_, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hh)]
  rw [le_inv_mul_iff₀ hh]; linarith

theorem hasCompactSupport_kh {h : ℝ} (hh : 0 < h) : HasCompactSupport (kh ker h) :=
  hasCompactSupport_of_eq_zero fun _ hx => kh_eq_zero ker hh hx

theorem integral_kh {h : ℝ} (hh : 0 < h) : ∫ x, kh ker h x = 1 := by
  unfold kh
  rw [integral_const_mul, Measure.integral_comp_smul, finrank_euclideanSpace_fin,
    ker.integral_eq_one, smul_eq_mul, mul_one, abs_of_pos (by positivity)]
  field_simp

/-- A partial derivative vanishes where the function vanishes on a neighbourhood. -/
theorem pd_eq_zero_of_far {g : E2 → ℝ} {r : ℝ} (hg : ∀ v : E2, r ≤ ‖v‖ → g v = 0) (i : Fin 2)
    {v : E2} (hv : r < ‖v‖) : pd i g v = 0 := by
  have hev : g =ᶠ[𝓝 v] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hv] with w hw
    exact hg w (le_of_lt hw)
  unfold pd
  rw [hev.fderiv_eq]
  simp

theorem hasFDerivAt_kh (h : ℝ) (x : E2) :
    HasFDerivAt (kh ker h) (((h⁻¹) ^ 2 * h⁻¹) • fderiv ℝ ker.toFun (h⁻¹ • x)) x := by
  have h1 : HasFDerivAt (fun x : E2 => h⁻¹ • x) (h⁻¹ • ContinuousLinearMap.id ℝ E2) x :=
    (h⁻¹ • ContinuousLinearMap.id ℝ E2).hasFDerivAt
  have h2 := ((ker.smooth.differentiable (by simp)) (h⁻¹ • x)).hasFDerivAt.comp x h1
  have h3 : HasFDerivAt (kh ker h) _ x := h2.const_mul ((h⁻¹) ^ 2)
  refine h3.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
    Function.comp_apply, ContinuousLinearMap.coe_id', id_eq, map_smul, smul_eq_mul]
  ring

theorem pd_kh (h : ℝ) (j : Fin 2) (x : E2) :
    pd j (kh ker h) x = (h⁻¹) ^ 3 * pd j ker.toFun (h⁻¹ • x) := by
  unfold pd
  rw [(hasFDerivAt_kh ker h x).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Bounds for the mollifier. -/
theorem kh_bounds : ∃ K₀ K₁ : ℝ, 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ ∀ h : ℝ, 0 < h → ∀ x : E2,
    |kh ker h x| ≤ K₀ / h ^ 2 ∧ ∀ j : Fin 2, |pd j (kh ker h) x| ≤ K₁ / h ^ 3 := by
  obtain ⟨K₀, hK₀, hb₀⟩ := exists_abs_le_of_cc ker.smooth.continuous ker.hasCompactSupport
  have hcj : ∀ j : Fin 2, Continuous (pd j ker.toFun) := fun j =>
    (ker.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsj : ∀ j : Fin 2, HasCompactSupport (pd j ker.toFun) := fun j =>
    ker.hasCompactSupport.fderiv_apply (𝕜 := ℝ) _
  choose K hK0 hK using fun j => exists_abs_le_of_cc (hcj j) (hsj j)
  refine ⟨K₀, ∑ j, K j, hK₀, Finset.sum_nonneg fun j _ => hK0 j, fun h hh x => ⟨?_, fun j => ?_⟩⟩
  · unfold kh
    rw [abs_mul, abs_of_nonneg (by positivity), div_eq_mul_inv, mul_comm K₀, inv_pow]
    exact mul_le_mul_of_nonneg_left (hb₀ _) (by positivity)
  · rw [pd_kh, abs_mul, abs_of_nonneg (by positivity), div_eq_mul_inv, mul_comm (∑ j, K j),
      inv_pow]
    refine mul_le_mul_of_nonneg_left ((hK j _).trans ?_) (by positivity)
    exact Finset.single_le_sum (f := K) (fun j _ => hK0 j) (Finset.mem_univ j)

theorem integral_pd_eq_zero {φ : E2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (j : Fin 2) : ∫ x, pd j φ x = 0 := by
  have h := DeGiorgi.HasWeakPartialDeriv.of_contDiff (Ω := (univ : Set E2)) isOpen_univ
    (i := j) (f := fun _ => (1 : ℝ)) contDiff_const φ hφ hφc (subset_univ _)
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul,
    integral_zero, neg_zero, one_mul, Measure.restrict_univ] at h
  exact h

/-! ### Convolution with a locally integrable function -/

theorem contDiff_conv_li {φ g : E2 → ℝ} {n : ℕ∞} (hφ : ContDiff ℝ n φ)
    (hφc : HasCompactSupport φ) (hg : LocallyIntegrable g) : ContDiff ℝ n (conv φ g) :=
  hφc.contDiff_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hφ hg

theorem pd_conv_li {φ g : E2 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hg : LocallyIntegrable g) (k : Fin 2) (x : E2) : pd k (conv φ g) x = conv (pd k φ) g x := by
  have h := hφc.hasFDerivAt_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hφ
    hg x
  unfold pd
  rw [conv_eq_convolution, h.fderiv, convolution_def, ContinuousLinearMap.integral_apply]
  · simp [conv]
  · exact (hφc.fderiv ℝ).convolutionExists_left ((ContinuousLinearMap.mul ℝ ℝ).precompL E2)
      (hφ.continuous_fderiv one_ne_zero) hg x

/-- Integration by parts against a weak derivative: `(∂ᵢκ) * F = κ * G` at `x` if `G = ∂ᵢF`
weakly on `Ω ⊇ B̄_r(x)` and `κ` vanishes off `B_r`. -/
theorem conv_pd_eq_of_weak {Ω : Set E2} {F G : E2 → ℝ} {i : Fin 2}
    (hw : DeGiorgi.HasWeakPartialDeriv i G F Ω) {κ : E2 → ℝ} (hκ : ContDiff ℝ ∞ κ) {r : ℝ}
    (hκr : ∀ v : E2, r ≤ ‖v‖ → κ v = 0) {x : E2} (hx : closedBall x r ⊆ Ω) :
    conv (pd i κ) F x = conv κ G x := by
  rw [conv_eq_swap, conv_eq_swap]
  set ψ : E2 → ℝ := fun y => κ (x - y) with hψ_def
  have hfar : ∀ y, y ∉ closedBall x r → r < ‖x - y‖ := fun y hy => by
    rw [mem_closedBall, not_le, dist_comm, dist_eq_norm] at hy; exact hy
  have hψ : ContDiff ℝ ∞ ψ := hκ.comp (contDiff_const.sub contDiff_id)
  have hψ0 : ∀ y, y ∉ closedBall x r → ψ y = 0 := fun y hy => hκr _ (hfar y hy).le
  have hψc : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall x r) hψ0
  have hts : tsupport ψ ⊆ Ω := by
    refine (closure_minimal (fun y hy => ?_) isClosed_closedBall).trans hx
    by_contra h; exact hy (hψ0 y h)
  have hd : ∀ y, fderiv ℝ ψ y (EuclideanSpace.single i 1) = -pd i κ (x - y) := by
    intro y
    have h1 : HasFDerivAt (fun y : E2 => x - y) (-ContinuousLinearMap.id ℝ E2) y := by
      simpa using (hasFDerivAt_id y).const_sub x
    have h2 := ((hκ.differentiable (by simp)) (x - y)).hasFDerivAt.comp y h1
    have hψe : ψ = κ ∘ HSub.hSub x := rfl
    rw [hψe, h2.fderiv]
    simp [pd]
  have h := hw ψ hψ hψc hts
  simp_rw [hd, mul_neg, integral_neg, neg_inj] at h
  have e1 : ∫ y, pd i κ (x - y) * F y = ∫ y in Ω, F y * pd i κ (x - y) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp_rw [mul_comm]
    · intro y hy
      rw [pd_eq_zero_of_far hκr i (hfar y fun h' => hy (hx h')), mul_zero]
  have e2 : ∫ y, κ (x - y) * G y = ∫ y in Ω, G y * ψ y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp_rw [hψ_def, mul_comm]
    · intro y hy
      rw [hψ0 y fun h' => hy (hx h'), mul_zero]
  rw [e1, e2, h]

/-- Cauchy–Schwarz on a set of finite measure. -/
theorem sq_integral_le_of_bound {S : Set E2} (hSf : volume S < ⊤) {φ F : E2 → ℝ} {K : ℝ}
    (hK : ∀ v, |φ v| ≤ K) (x : E2) (hφS : ∀ y, y ∉ S → φ (x - y) = 0)
    (hF : MemLp F 2 (volume.restrict S)) :
    (∫ y, φ (x - y) * F y) ^ 2 ≤ K ^ 2 * (volume S).toReal * ∫ y in S, F y ^ 2 := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hSf⟩
  have hFi : Integrable F (volume.restrict S) := hF.integrable one_le_two
  have hF2 : Integrable (fun y => F y ^ 2) (volume.restrict S) := hF.integrable_sq
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have e1 : ∫ y, φ (x - y) * F y = ∫ y in S, φ (x - y) * F y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [hφS y hy]).symm
  have h1 : |∫ y in S, φ (x - y) * F y| ≤ K * ∫ y in S, |F y| := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hFi.abs.const_mul K) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _)
  set V := (volume S).toReal with hV
  have h2 : (∫ y in S, |F y|) ^ 2 ≤ V * ∫ y in S, F y ^ 2 := by
    have hV0' : 0 ≤ V := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hV0' with hV0 | hV0
    · have hS0 : volume S = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).1 hV0.symm with h | h
        · exact h
        · exact absurd h hSf.ne
      simp [Measure.restrict_eq_zero.2 hS0]
    have hw := sq_integral_weight_le (μ := volume.restrict S) (w := fun _ => V⁻¹)
      (f := fun y => |F y|) (fun _ => (inv_pos.2 hV0).le)
      (by rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, ← hV,
        mul_inv_cancel₀ hV0.ne'])
      (integrable_const _) (hFi.abs.const_mul _) (by simpa using hF2.const_mul V⁻¹)
    simp only [sq_abs] at hw
    rw [integral_const_mul, integral_const_mul, mul_pow] at hw
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg V)
    calc (∫ y in S, |F y|) ^ 2 = V ^ 2 * (V⁻¹ ^ 2 * (∫ y in S, |F y|) ^ 2) := by
          field_simp
      _ ≤ V ^ 2 * (V⁻¹ * ∫ y in S, F y ^ 2) := this
      _ = V * ∫ y in S, F y ^ 2 := by field_simp
  rw [e1]
  calc (∫ y in S, φ (x - y) * F y) ^ 2 = |∫ y in S, φ (x - y) * F y| ^ 2 := (sq_abs _).symm
    _ ≤ (K * ∫ y in S, |F y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = K ^ 2 * (∫ y in S, |F y|) ^ 2 := by ring
    _ ≤ K ^ 2 * (V * ∫ y in S, F y ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg K)
    _ = _ := by ring

/-! ### `SO(3)` and `O(2,3)` -/

/-- `3 × 3` arrays, index `(α, i)` = row `α`, column `i`. -/
abbrev E9 := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- `SO(3)`, as a subset of `ℝ^{3×3}` (index `(α, i)` = row `α`, column `i`). -/
def _root_.ClampedCone.SO3 : Set E9 :=
  {P | (∀ i j : Fin 3, ∑ α : Fin 3, P (α, i) * P (α, j) = if i = j then 1 else 0) ∧
    Matrix.det (Matrix.of fun α i => P (α, i)) = 1}

/-- The array of a matrix. -/
def toE9 (M : Fin 3 → Fin 3 → ℝ) : E9 := WithLp.toLp 2 fun ι => M ι.1 ι.2

/-- The first two columns, as an element of `E6` (index `(i, α)`). -/
def toE6 (M : Fin 3 → Fin 3 → ℝ) : E6 := WithLp.toLp 2 fun ι : Idx => M ι.2 (Fin.castSucc ι.1)

@[simp] theorem toE9_apply (M : Fin 3 → Fin 3 → ℝ) (ι : Fin 3 × Fin 3) : toE9 M ι = M ι.1 ι.2 :=
  rfl

theorem one_mem_SO3 : toE9 (fun α i => if α = i then 1 else 0) ∈ SO3 := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]
  · have : (Matrix.of fun α i => toE9 (fun α i => if α = i then (1 : ℝ) else 0) (α, i)) = 1 := by
      ext α i; simp [Matrix.one_apply]
    rw [this, Matrix.det_one]

theorem SO3_nonempty : SO3.Nonempty := ⟨_, one_mem_SO3⟩

theorem norm_sub_toE9_sq (M N : Fin 3 → Fin 3 → ℝ) :
    ‖toE9 M - toE9 N‖ ^ 2 = ∑ α, ∑ i, (M α i - N α i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [Real.norm_eq_abs, sq_abs]

theorem dist_toE9 (M N : Fin 3 → Fin 3 → ℝ) :
    dist (toE9 M) (toE9 N) = √(∑ α, ∑ i, (M α i - N α i) ^ 2) := by
  rw [dist_eq_norm, ← norm_sub_toE9_sq, Real.sqrt_sq (norm_nonneg _)]

theorem mem_SO3_iff_matrix (P : E9) :
    P ∈ SO3 ↔ Matrix.of (fun α i => P (α, i)) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    ext i j
    simp [Matrix.mul_apply, h1 i j, Matrix.one_apply]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => ?_, h2⟩
    have := congrFun (congrFun h1 i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this

open Rigidity Rigidity.CofDist in
theorem fnorm_matL_sub_sq (M N : Fin 3 → Fin 3 → ℝ) :
    fnorm (matL (Matrix.of M) - matL (Matrix.of N)) ^ 2 = ∑ α, ∑ i, (M α i - N α i) ^ 2 := by
  rw [← matL_sub, fnorm_matL_sq]
  rfl

open Rigidity Rigidity.CofDist in
/-- The `dist(F, SO(3))` of `rigidity` is at most ours. -/
theorem distSO_matL_le (M : Fin 3 → Fin 3 → ℝ) :
    distSO (matL (Matrix.of M)) ≤ infDist (toE9 M) SO3 := by
  rw [le_infDist SO3_nonempty]
  intro P hP
  have hR := (isRotation_matL_iff _).2 ((mem_SO3_iff_matrix P).1 hP)
  refine (distSO_le _ hR).trans (le_of_eq ?_)
  have hP' : P = toE9 fun α i => P (α, i) := rfl
  rw [hP', dist_toE9, ← Real.sqrt_sq (fnorm_nonneg _)]
  congr 1
  exact fnorm_matL_sub_sq _ _

/-- `dist(F', O(2,3)) ≤ dist(F, SO(3))` for the first two columns `F'` of `F`. -/
theorem dO_toE6_le (M : Fin 3 → Fin 3 → ℝ) : dO (toE6 M) ≤ infDist (toE9 M) SO3 := by
  rw [le_infDist SO3_nonempty]
  intro P hP
  set P' : E6 := toE6 fun α i => P (α, i) with hP'
  have hmem : P' ∈ O23 := by
    intro a b
    have h := hP.1 (Fin.castSucc a) (Fin.castSucc b)
    simp only [gm, hP', toE6, kron]
    rw [h]
    simp [Fin.castSucc_inj]
  refine (infDist_le_dist_of_mem hmem).trans ?_
  have hP9 : P = toE9 fun α i => P (α, i) := rfl
  rw [hP9, dist_toE9, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [hP', toE6, Real.dist_eq, sq_abs, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three]
  have : ∀ a : ℝ, 0 ≤ a ^ 2 := fun a => sq_nonneg a
  simp only [Fin.castSucc_zero, Fin.castSucc_one]
  nlinarith [this (M 0 2 - P (0, 2)), this (M 1 2 - P (1, 2)), this (M 2 2 - P (2, 2))]

end ThreeD
end ClampedCone
