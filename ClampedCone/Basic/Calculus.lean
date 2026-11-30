/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Basic.Defs
/-!
# Basic calculus

Partial derivatives (`pd`) of sums, products and compositions, symmetry of mixed partials,
regularity of partial derivatives, continuous and smooth functions with compact support, and the
standard mollification `moll` with a normalized bump. Shared by all parts of the proof.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- Continuous with compact support. -/
def IsCc (g : E2 → ℝ) : Prop := Continuous g ∧ HasCompactSupport g

/-- Smooth with compact support. -/
def IsSmoothCc (g : E2 → ℝ) : Prop := ContDiff ℝ ∞ g ∧ HasCompactSupport g

/-- `∂ᵢ g` of a `C^{n+1}_c` function is `Cⁿ_c`. -/
theorem contDiff_pd {g : E2 → ℝ} {n : ℕ∞} (hg : ContDiff ℝ (n + 1) g) (i : Fin 2) :
    ContDiff ℝ n (pd i g) :=
  (hg.fderiv_right le_rfl).clm_apply contDiff_const

theorem hasCompactSupport_pd {g : E2 → ℝ} (hgc : HasCompactSupport g) (i : Fin 2) :
    HasCompactSupport (pd i g) :=
  (hgc.fderiv ℝ).comp_left (g := fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (by simp)

theorem contDiff_one_pd {g : E2 → ℝ} (hg : ContDiff ℝ 2 g) (i : Fin 2) : ContDiff ℝ 1 (pd i g) :=
  (hg.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- Symmetry of mixed partials: `∂ᵢ∂ⱼφ = ∂ⱼ∂ᵢφ` for `φ ∈ C²`. -/
theorem pd_comm {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) (i j : Fin 2) :
    pd i (pd j φ) = pd j (pd i φ) := by
  funext x
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : ∀ a b : Fin 2, pd a (pd b φ) x =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    unfold pd
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
    simp
  rw [e, e, (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq]

theorem pd_mul {f g : E2 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 2)
    (x : E2) : pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  unfold pd
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp; ring

theorem pd_sub {f g : E2 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 2)
    (x : E2) : pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  unfold pd; rw [fderiv_fun_sub (hf x) (hg x)]; rfl

theorem pd_add {f g : E2 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 2)
    (x : E2) : pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  unfold pd; rw [fderiv_fun_add (hf x) (hg x)]; rfl

theorem pd_neg (f : E2 → ℝ) (i : Fin 2) (x : E2) : pd i (fun y => -f y) x = -pd i f x := by
  unfold pd; rw [fderiv_fun_neg]; rfl

theorem pd_const_mul (c : ℝ) {f : E2 → ℝ} (hf : Differentiable ℝ f) (i : Fin 2) (x : E2) :
    pd i (fun y => c * f y) x = c * pd i f x := by
  unfold pd; rw [((hf x).hasFDerivAt.const_mul c).fderiv]; simp

theorem continuous_pd_of_C1 {g : E2 → ℝ} (hg : ContDiff ℝ 1 g) (i : Fin 2) :
    Continuous (pd i g) :=
  (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Mollification `φ * g` with the normalized bump `φ`. -/
def moll (φ : ContDiffBump (0 : E2)) (g : E2 → ℝ) (x : E2) : ℝ :=
  ∫ y, φ.normed volume y * g (x - y)

theorem moll_eq_convolution (φ : ContDiffBump (0 : E2)) (g : E2 → ℝ) :
    moll φ g = convolution (φ.normed volume) g (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext x; rfl

theorem moll_eq_zero (φ : ContDiffBump (0 : E2)) (hr : φ.rOut ≤ 1) {g : E2 → ℝ} {x : E2}
    (hx : x ∉ cthickening 1 (tsupport g)) : moll φ g x = 0 := by
  unfold moll
  have : ∀ y, φ.normed volume y * g (x - y) = 0 := fun y => by
    by_cases hy : y ∈ ball (0 : E2) φ.rOut
    · have hxy : x - y ∉ tsupport g := fun h => hx (mem_cthickening_of_dist_le x (x - y) 1 _ h
        (by rw [dist_eq_norm, sub_sub_cancel]; rw [mem_ball_zero_iff] at hy; linarith))
      rw [image_eq_zero_of_notMem_tsupport hxy, mul_zero]
    · rw [← φ.support_normed_eq (μ := volume)] at hy
      rw [Function.notMem_support.1 hy, zero_mul]
  simp [this]

theorem hasCompactSupport_moll (φ : ContDiffBump (0 : E2)) (hr : φ.rOut ≤ 1) {g : E2 → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (moll φ g) :=
  HasCompactSupport.intro (hg.isCompact.cthickening) fun _ hx => moll_eq_zero φ hr hx

/-- The bumps `φₙ` with radii `1/(2(n+1))`, `1/(n+1)`. -/
def bumpSeq (n : ℕ) : ContDiffBump (0 : E2) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) this]; linarith

theorem bumpSeq_rOut_le (n : ℕ) : (bumpSeq n).rOut ≤ 1 := by
  change 1 / ((n : ℝ) + 1) ≤ 1
  rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem hessSq_nonneg (g : E2 → ℝ) (x : E2) : 0 ≤ hessSq g x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `∂ᵢ (x ↦ g(c x)) = c (∂ᵢ g)(c x)`. -/
theorem pd_comp_smul {g : E2 → ℝ} (hg : Differentiable ℝ g) (c : ℝ) (i : Fin 2) (x : E2) :
    pd i (fun y => g (c • y)) x = c * pd i g (c • x) := by
  have h : HasFDerivAt (fun y => g (c • y))
      ((fderiv ℝ g (c • x)).comp (c • ContinuousLinearMap.id ℝ E2)) x :=
    (hg (c • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  unfold pd
  rw [h.fderiv]
  simp

theorem volume_closedBall_real (r : ℝ) (hr : 0 ≤ r) :
    volume.real (closedBall (0 : E2) r) = r ^ 2 * π := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal pi_pos.le]

/-- The Kronecker delta. -/
def kron (a b : Fin 2) : ℝ := if a = b then 1 else 0

theorem continuous_strain {W : Fin 2 → E2 → ℝ} (hW : ∀ c, ContDiff ℝ 1 (W c)) {F : E2 → ℝ}
    (hF : ContDiff ℝ 1 F) (a b : Fin 2) : Continuous (strain W F a b) := by
  unfold strain
  exact (((continuous_pd_of_C1 (hW b) a).add (continuous_pd_of_C1 (hW a) b)).div_const 2).add
    (((continuous_pd_of_C1 hF a).mul (continuous_pd_of_C1 hF b)).div_const 2)

theorem continuous_strainSq {w : Fin 2 → E2 → ℝ} {f : E2 → ℝ} (hw : ∀ c, ContDiff ℝ 1 (w c))
    (hf : ContDiff ℝ 1 f) : Continuous (strainSq w f) := by
  unfold strainSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_strain hw hf i j).pow 2

theorem contDiff_pd_smooth {g : E2 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 2) :
    ContDiff ℝ ∞ (pd i g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

theorem IsSmoothCc.isCc {g : E2 → ℝ} (hg : IsSmoothCc g) : IsCc g := ⟨hg.1.continuous, hg.2⟩

theorem IsCc.integrable {g : E2 → ℝ} (hg : IsCc g) : Integrable g :=
  hg.1.integrable_of_hasCompactSupport hg.2

theorem IsCc.exists_bound {g : E2 → ℝ} (hg : IsCc g) : ∃ M, ∀ y, |g y| ≤ M := by
  obtain ⟨M, hM⟩ := hg.1.bounded_above_of_compact_support hg.2
  exact ⟨M, fun y => by simpa using hM y⟩

theorem IsSmoothCc.pd {g : E2 → ℝ} (hg : IsSmoothCc g) (i : Fin 2) : IsSmoothCc (pd i g) :=
  ⟨contDiff_pd_smooth hg.1 i, hasCompactSupport_pd hg.2 i⟩

/-! ### Second derivatives -/

theorem continuous_pd_pd {g : E2 → ℝ} (hg : ContDiff ℝ 2 g) (i j : Fin 2) :
    Continuous (pd i (pd j g)) :=
  continuous_pd_of_C1 (contDiff_one_pd hg j) i

theorem hasCompactSupport_pd_pd {g : E2 → ℝ} (hgc : HasCompactSupport g) (i j : Fin 2) :
    HasCompactSupport (pd i (pd j g)) :=
  hasCompactSupport_pd (hasCompactSupport_pd hgc j) i

theorem continuous_hessSq {g : E2 → ℝ} (hg : ContDiff ℝ 2 g) : Continuous (hessSq g) := by
  unfold hessSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_pd_pd hg i j).pow 2

theorem integrable_hessSq {g : E2 → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    MeasureTheory.Integrable (hessSq g) := by
  have e : hessSq g = fun x => ∑ i, ∑ j, pd i (pd j g) x * pd i (pd j g) x := by
    funext x; simp only [hessSq, pow_two]
  rw [e]
  refine MeasureTheory.integrable_finsetSum _ fun i _ =>
    MeasureTheory.integrable_finsetSum _ fun j _ => ?_
  exact ((continuous_pd_pd hg i j).mul (continuous_pd_pd hg i j)).integrable_of_hasCompactSupport
    (hasCompactSupport_pd_pd hgc i j).mul_left

theorem continuous_hessDet {g : E2 → ℝ} (hg : ContDiff ℝ 2 g) : Continuous (hessDet g) := by
  unfold hessDet
  exact ((continuous_pd_pd hg 0 0).mul (continuous_pd_pd hg 1 1)).sub
    ((continuous_pd_pd hg 0 1).mul (continuous_pd_pd hg 1 0))

theorem abs_pd_le_norm_fderiv (g : E2 → ℝ) (i : Fin 2) (x : E2) : |pd i g x| ≤ ‖fderiv ℝ g x‖ := by
  unfold pd
  have := (fderiv ℝ g x).le_opNorm (EuclideanSpace.single i 1)
  simpa [PiLp.norm_single] using this

theorem sq_fderiv_apply_le (φ : E2 → ℝ) (p z : E2) :
    (fderiv ℝ φ p z) ^ 2 ≤ ‖z‖ ^ 2 * (pd 0 φ p ^ 2 + pd 1 φ p ^ 2) := by
  have hz : z = z 0 • EuclideanSpace.single 0 1 + z 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hn : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [sq_abs]
  have he : fderiv ℝ φ p z = z 0 * pd 0 φ p + z 1 * pd 1 φ p := by
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]; rfl
  rw [he, hn]
  nlinarith [sq_nonneg (z 0 * pd 1 φ p - z 1 * pd 0 φ p)]

end ClampedCone
