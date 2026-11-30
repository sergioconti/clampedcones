/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.OneStepBasic
/-!
# The Piola identity for `C²` functions (for [CC] Lemma 4.3(ii))

`2 · ½ cof D²G : D²H = div(cof D²G ∇H)`, tested against a `C¹` function `φ`, for `G, H ∈ C²_c`
(`integral_mul_cofForm`). The rows of `cof D²G` are divergence free only after one more
derivative, so the identity is proved first for smooth `G` (integration by parts) and then for
`G ∈ C²_c` by approximation with the bump mollification `moll` of `Basic/Calculus`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

namespace Charge

/-- The two components of `cof(D²u) ∇w`. -/
def cW0 (u w : E2 → ℝ) (x : E2) : ℝ :=
  pd 1 (pd 1 u) x * pd 0 w x - pd 0 (pd 1 u) x * pd 1 w x

def cW1 (u w : E2 → ℝ) (x : E2) : ℝ :=
  -(pd 0 (pd 1 u) x * pd 0 w x) + pd 0 (pd 0 u) x * pd 1 w x

theorem continuous_cofForm {u v : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    Continuous (cofForm u v) := by
  unfold cofForm
  have cu := continuous_pd_pd hu
  have cv := continuous_pd_pd hv
  exact (((((cu 0 0).mul (cv 1 1)).add ((cu 1 1).mul (cv 0 0))).sub ((cu 0 1).mul (cv 1 0))).sub
    ((cu 1 0).mul (cv 0 1))).div_const 2

theorem hasCompactSupport_cofForm {u v : E2 → ℝ} (hvc : HasCompactSupport v) :
    HasCompactSupport (cofForm u v) := by
  have h := hasCompactSupport_pd_pd hvc
  have e : cofForm u v = fun x => (pd 0 (pd 0 u) x * pd 1 (pd 1 v) x +
      pd 1 (pd 1 u) x * pd 0 (pd 0 v) x - pd 0 (pd 1 u) x * pd 1 (pd 0 v) x -
      pd 1 (pd 0 u) x * pd 0 (pd 1 v) x) * (1 / 2) := by
    funext x; unfold cofForm; ring
  rw [e]
  exact (((((h 1 1).mul_left).add (h 0 0).mul_left).sub (h 1 0).mul_left).sub
    (h 0 1).mul_left).mul_right

theorem continuous_cW0 {u w : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w) :
    Continuous (cW0 u w) := by
  unfold cW0
  exact ((continuous_pd_pd hu 1 1).mul (continuous_pd_of_C1 hw 0)).sub
    ((continuous_pd_pd hu 0 1).mul (continuous_pd_of_C1 hw 1))

theorem continuous_cW1 {u w : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w) :
    Continuous (cW1 u w) := by
  unfold cW1
  exact ((continuous_pd_pd hu 0 1).mul (continuous_pd_of_C1 hw 0)).neg.add
    ((continuous_pd_pd hu 0 0).mul (continuous_pd_of_C1 hw 1))

theorem hasCompactSupport_cW0 {u w : E2 → ℝ} (hwc : HasCompactSupport w) :
    HasCompactSupport (cW0 u w) := by
  unfold cW0
  exact (hasCompactSupport_pd hwc 0).mul_left.sub (hasCompactSupport_pd hwc 1).mul_left

theorem hasCompactSupport_cW1 {u w : E2 → ℝ} (hwc : HasCompactSupport w) :
    HasCompactSupport (cW1 u w) := by
  unfold cW1
  exact (hasCompactSupport_pd hwc 0).mul_left.neg.add (hasCompactSupport_pd hwc 1).mul_left

/-- Integration by parts against a `C¹` function. -/
theorem integral_mul_pd {φ V : E2 → ℝ} (hφ : ContDiff ℝ 1 φ) (hV : ContDiff ℝ 1 V)
    (hVc : HasCompactSupport V) (i : Fin 2) :
    ∫ x, φ x * pd i V x = -∫ x, pd i φ x * V x := by
  have cφ := hφ.continuous
  have cdφ := continuous_pd_of_C1 hφ i
  have cV := hV.continuous
  have cdV := continuous_pd_of_C1 hV i
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((cdφ.mul cV).integrable_of_hasCompactSupport hVc.mul_left)
    ((cφ.mul cdV).integrable_of_hasCompactSupport (hasCompactSupport_pd hVc i).mul_left)
    ((cφ.mul cV).integrable_of_hasCompactSupport hVc.mul_left)
    (fun x _ => (hφ.differentiable one_ne_zero) x) (fun x _ => (hV.differentiable one_ne_zero) x)

/-- `div(cof(D²u)∇w) = 2 · ½ cof D²u : D²w` for smooth `u`, `w ∈ C²`. -/
theorem div_cW {u w : E2 → ℝ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ 2 w) (x : E2) :
    pd 0 (cW0 u w) x + pd 1 (cW1 u w) x = 2 * cofForm u w x := by
  have s : ∀ i j, ContDiff ℝ ∞ (pd i (pd j u)) := fun i j =>
    contDiff_pd_smooth (contDiff_pd_smooth hu j) i
  have d : ∀ i j, Differentiable ℝ (pd i (pd j u)) := fun i j => (s i j).differentiable (by simp)
  have dw : ∀ i, Differentiable ℝ (pd i w) := fun i =>
    (contDiff_one_pd hw i).differentiable one_ne_zero
  have e0 : pd 0 (cW0 u w) x = (pd 0 (pd 1 (pd 1 u)) x * pd 0 w x +
      pd 1 (pd 1 u) x * pd 0 (pd 0 w) x) -
      (pd 0 (pd 0 (pd 1 u)) x * pd 1 w x + pd 0 (pd 1 u) x * pd 0 (pd 1 w) x) := by
    rw [show cW0 u w = fun y => pd 1 (pd 1 u) y * pd 0 w y - pd 0 (pd 1 u) y * pd 1 w y from rfl,
      pd_sub (f := fun y => pd 1 (pd 1 u) y * pd 0 w y) (g := fun y => pd 0 (pd 1 u) y * pd 1 w y)
        ((d 1 1).mul (dw 0)) ((d 0 1).mul (dw 1)), pd_mul (d 1 1) (dw 0),
      pd_mul (d 0 1) (dw 1)]
  have e1 : pd 1 (cW1 u w) x = -(pd 1 (pd 0 (pd 1 u)) x * pd 0 w x +
      pd 0 (pd 1 u) x * pd 1 (pd 0 w) x) +
      (pd 1 (pd 0 (pd 0 u)) x * pd 1 w x + pd 0 (pd 0 u) x * pd 1 (pd 1 w) x) := by
    rw [show cW1 u w = fun y => -(pd 0 (pd 1 u) y * pd 0 w y) + pd 0 (pd 0 u) y * pd 1 w y from
      rfl, pd_add (f := fun y => -(pd 0 (pd 1 u) y * pd 0 w y))
        (g := fun y => pd 0 (pd 0 u) y * pd 1 w y) ((d 0 1).mul (dw 0)).neg
        ((d 0 0).mul (dw 1)),
      pd_neg (fun y => pd 0 (pd 1 u) y * pd 0 w y), pd_mul (d 0 1) (dw 0), pd_mul (d 0 0) (dw 1)]
  have c : ∀ {f : E2 → ℝ}, ContDiff ℝ ∞ f → ∀ i j, pd i (pd j f) = pd j (pd i f) :=
    fun hf i j => pd_comm (hf.of_le (by simp)) i j
  have c1 : pd 1 (pd 0 (pd 1 u)) x = pd 0 (pd 1 (pd 1 u)) x :=
    congrFun (c (contDiff_pd_smooth hu 1) 1 0) x
  have c2 : pd 0 (pd 0 (pd 1 u)) x = pd 1 (pd 0 (pd 0 u)) x := by
    rw [c hu 0 1]; exact congrFun (c (contDiff_pd_smooth hu 0) 0 1) x
  have c3 : pd 1 (pd 0 u) x = pd 0 (pd 1 u) x := congrFun (c hu 1 0) x
  rw [e0, e1, c1, c2]
  unfold cofForm
  rw [c3]
  ring

theorem contDiff_cW0 {u w : E2 → ℝ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (cW0 u w) := by
  have s : ∀ i j, ContDiff ℝ 1 (pd i (pd j u)) := fun i j =>
    (contDiff_pd_smooth (contDiff_pd_smooth hu j) i).of_le (by simp)
  unfold cW0
  exact ((s 1 1).mul (contDiff_one_pd hw 0)).sub ((s 0 1).mul (contDiff_one_pd hw 1))

theorem contDiff_cW1 {u w : E2 → ℝ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (cW1 u w) := by
  have s : ∀ i j, ContDiff ℝ 1 (pd i (pd j u)) := fun i j =>
    (contDiff_pd_smooth (contDiff_pd_smooth hu j) i).of_le (by simp)
  unfold cW1
  exact ((s 0 1).mul (contDiff_one_pd hw 0)).neg.add ((s 0 0).mul (contDiff_one_pd hw 1))

/-- The Piola identity, tested, for smooth `u`. -/
theorem integral_mul_cofForm_smooth {φ u w : E2 → ℝ} (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ ∞ u)
    (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) :
    ∫ x, φ x * (2 * cofForm u w x) = -∫ x, (pd 0 φ x * cW0 u w x + pd 1 φ x * cW1 u w x) := by
  have h0 := contDiff_cW0 hu hw
  have h1 := contDiff_cW1 hu hw
  have hc0 := hasCompactSupport_cW0 (u := u) hwc
  have hc1 := hasCompactSupport_cW1 (u := u) hwc
  have i0 := integral_mul_pd hφ h0 hc0 0
  have i1 := integral_mul_pd hφ h1 hc1 1
  have j0 : Integrable fun x => φ x * pd 0 (cW0 u w) x :=
    (hφ.continuous.mul (continuous_pd_of_C1 h0 0)).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hc0 0).mul_left
  have j1 : Integrable fun x => φ x * pd 1 (cW1 u w) x :=
    (hφ.continuous.mul (continuous_pd_of_C1 h1 1)).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hc1 1).mul_left
  have k0 : Integrable fun x => pd 0 φ x * cW0 u w x :=
    ((continuous_pd_of_C1 hφ 0).mul h0.continuous).integrable_of_hasCompactSupport hc0.mul_left
  have k1 : Integrable fun x => pd 1 φ x * cW1 u w x :=
    ((continuous_pd_of_C1 hφ 1).mul h1.continuous).integrable_of_hasCompactSupport hc1.mul_left
  have e : (fun x => φ x * (2 * cofForm u w x)) =
      fun x => φ x * pd 0 (cW0 u w) x + φ x * pd 1 (cW1 u w) x := by
    funext x; rw [← div_cW hu hw x]; ring
  rw [e, integral_add j0 j1, i0, i1, integral_add k0 k1]
  ring

/-! ### Bump mollification -/

theorem contDiff_bmoll (φ : ContDiffBump (0 : E2)) {g : E2 → ℝ} (hg : Continuous g) :
    ContDiff ℝ ∞ (moll φ g) := by
  rw [moll_eq_convolution]
  exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    hg.locallyIntegrable

theorem pd_bmoll (φ : ContDiffBump (0 : E2)) {g : E2 → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (i : Fin 2) (x : E2) : pd i (moll φ g) x = moll φ (pd i g) x := by
  have hloc := (φ.integrable_normed (μ := volume)).locallyIntegrable
  have h := hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hloc hg x
  rw [← moll_eq_convolution] at h
  unfold pd
  rw [h.fderiv, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hloc (hgc.fderiv ℝ)
    (hg.continuous_fderiv one_ne_zero), moll_eq_convolution]

theorem pd_pd_bmoll (φ : ContDiffBump (0 : E2)) {F : E2 → ℝ} (hF : ContDiff ℝ 2 F)
    (hFc : HasCompactSupport F) (i j : Fin 2) :
    pd i (pd j (moll φ F)) = moll φ (pd i (pd j F)) := by
  have h1 : pd j (moll φ F) = moll φ (pd j F) :=
    funext (pd_bmoll φ (hF.of_le (by norm_num)) hFc j)
  rw [h1]
  exact funext (pd_bmoll φ (contDiff_one_pd hF j) (hasCompactSupport_pd hFc j) i)

theorem bmoll_unif {g : E2 → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ n in atTop, ∀ x, |moll (bumpSeq n) g x - g x| ≤ η := by
  obtain ⟨δ, hδ, h⟩ :=
    Metric.uniformContinuous_iff.mp (hgc.uniformContinuous_of_continuous hg) η hη
  have ht : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hδ)
  filter_upwards [ht] with n hn x
  have := ContDiffBump.dist_normed_convolution_le (φ := bumpSeq n) (μ := volume) (x₀ := x)
    (ε := η) hg.aestronglyMeasurable fun y hy => by
      refine (h ?_).le
      exact lt_of_lt_of_le (mem_ball.1 hy) (le_of_lt hn)
  have e : moll (bumpSeq n) g =
      convolution ((bumpSeq n).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext x; rfl
  rw [← e, Real.dist_eq] at this
  exact this

/-- A real inequality for the approximation step. -/
theorem abs_comb_le {p q r a b c e f g d00 d01 d10 d11 η : ℝ} (h00 : |d00| ≤ η) (h01 : |d01| ≤ η)
    (h10 : |d10| ≤ η) (h11 : |d11| ≤ η) :
    |p * (d00 * a + d11 * b - d01 * c - d10 * e) + (q * (d11 * f - d01 * g) +
      r * (-(d01 * f) + d00 * g))| ≤
      η * (|p| * (|a| + |b| + |c| + |e|) + (|q| + |r|) * (|f| + |g|)) := by
  have m : ∀ x d y : ℝ, |d| ≤ η → |x * (d * y)| ≤ η * (|x| * |y|) := fun x d y hd => by
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right hd (abs_nonneg y)
    have := mul_le_mul_of_nonneg_left this (abs_nonneg x)
    linarith
  have b1 := abs_le.1 (m p d00 a h00)
  have b2 := abs_le.1 (m p d11 b h11)
  have b3 := abs_le.1 (m p d01 c h01)
  have b4 := abs_le.1 (m p d10 e h10)
  have b5 := abs_le.1 (m q d11 f h11)
  have b6 := abs_le.1 (m q d01 g h01)
  have b7 := abs_le.1 (m r d01 f h01)
  have b8 := abs_le.1 (m r d00 g h00)
  rw [abs_le]
  constructor <;> nlinarith [b1, b2, b3, b4, b5, b6, b7, b8]

/-- **The Piola identity**, tested: for `φ ∈ C¹`, `G, H ∈ C²_c`,
`∫ φ · 2 (½ cof D²G : D²H) = -∫ ∇φ · cof(D²G) ∇H`. -/
theorem integral_mul_cofForm {φ G H : E2 → ℝ} (hφ : ContDiff ℝ 1 φ) (hG : ContDiff ℝ 2 G)
    (hGc : HasCompactSupport G) (hH : ContDiff ℝ 2 H) (hHc : HasCompactSupport H) :
    ∫ x, φ x * (2 * cofForm G H x) = -∫ x, (pd 0 φ x * cW0 G H x + pd 1 φ x * cW1 G H x) := by
  set E : (E2 → ℝ) → ℝ := fun u => (∫ x, φ x * (2 * cofForm u H x)) +
    ∫ x, (pd 0 φ x * cW0 u H x + pd 1 φ x * cW1 u H x) with hE
  suffices h : E G = 0 by simp only [E] at h; linarith
  have cφ := hφ.continuous
  have cφ0 := continuous_pd_of_C1 hφ 0
  have cφ1 := continuous_pd_of_C1 hφ 1
  have cH := continuous_pd_pd hH
  have cH1 : ∀ i, Continuous (pd i H) := fun i => continuous_pd_of_C1 (hH.of_le (by norm_num)) i
  set hh : E2 → ℝ := fun x => |φ x| * (|pd 1 (pd 1 H) x| + |pd 0 (pd 0 H) x| +
    |pd 1 (pd 0 H) x| + |pd 0 (pd 1 H) x|) + (|pd 0 φ x| + |pd 1 φ x|) * (|pd 0 H x| + |pd 1 H x|)
  have ihh : Integrable hh := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (cφ.abs.mul (((((cH 1 1).abs.add (cH 0 0).abs).add (cH 1 0).abs).add
        (cH 0 1).abs))).add ((cφ0.abs.add cφ1.abs).mul ((cH1 0).abs.add (cH1 1).abs))
    · have hc := hasCompactSupport_pd_pd hHc
      have hc1 := hasCompactSupport_pd hHc
      refine HasCompactSupport.add ?_ ?_
      · refine HasCompactSupport.mul_left (f' := fun x => |pd 1 (pd 1 H) x| +
          |pd 0 (pd 0 H) x| + |pd 1 (pd 0 H) x| + |pd 0 (pd 1 H) x|) ?_
        exact ((((hc 1 1).abs.add (hc 0 0).abs).add (hc 1 0).abs).add (hc 0 1).abs)
      · exact HasCompactSupport.mul_left (f' := fun x => |pd 0 H x| + |pd 1 H x|)
          (((hc1 0).abs).add (hc1 1).abs)
  -- integrability of the pieces of `E u`
  have iA : ∀ {u : E2 → ℝ}, ContDiff ℝ 2 u → Integrable fun x => φ x * (2 * cofForm u H x) :=
    fun hu =>
      (cφ.mul ((continuous_cofForm hu hH).const_smul (2 : ℝ))).integrable_of_hasCompactSupport
      ((hasCompactSupport_cofForm hHc).smul_left (f := fun _ => (2 : ℝ))).mul_left
  have iB : ∀ {u : E2 → ℝ}, ContDiff ℝ 2 u →
      Integrable fun x => pd 0 φ x * cW0 u H x + pd 1 φ x * cW1 u H x := fun hu =>
    ((cφ0.mul (continuous_cW0 hu (hH.of_le (by norm_num)))).integrable_of_hasCompactSupport
      (hasCompactSupport_cW0 hHc).mul_left).add
    ((cφ1.mul (continuous_cW1 hu (hH.of_le (by norm_num)))).integrable_of_hasCompactSupport
      (hasCompactSupport_cW1 hHc).mul_left)
  have key : ∀ η : ℝ, 0 < η → |E G| ≤ η * ∫ x, hh x := by
    intro η hη
    have hev : ∀ᶠ k in atTop, ∀ i j : Fin 2, ∀ x,
        |moll (bumpSeq k) (pd i (pd j G)) x - pd i (pd j G) x| ≤ η := by
      rw [eventually_all]; intro i
      rw [eventually_all]; intro j
      exact bmoll_unif (continuous_pd_pd hG i j) (hasCompactSupport_pd_pd hGc i j) hη
    obtain ⟨k, hk⟩ := hev.exists
    set u := moll (bumpSeq k) G
    have hu : ContDiff ℝ ∞ u := contDiff_bmoll _ hG.continuous
    have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
    have hEu : E u = 0 := by
      simp only [E]
      rw [integral_mul_cofForm_smooth hφ hu hH hHc]
      ring
    have hd : ∀ i j : Fin 2, ∀ x, |pd i (pd j G) x - pd i (pd j u) x| ≤ η := fun i j x => by
      rw [pd_pd_bmoll _ hG hGc, abs_sub_comm]; exact hk i j x
    have hdiff : E G - E u = ∫ x, (φ x * (2 * cofForm G H x) - φ x * (2 * cofForm u H x) +
        ((pd 0 φ x * cW0 G H x + pd 1 φ x * cW1 G H x) -
          (pd 0 φ x * cW0 u H x + pd 1 φ x * cW1 u H x))) := by
      have j1 : Integrable fun x => φ x * (2 * cofForm G H x) - φ x * (2 * cofForm u H x) :=
        (iA hG).sub (iA hu2)
      have j2 : Integrable fun x => (pd 0 φ x * cW0 G H x + pd 1 φ x * cW1 G H x) -
          (pd 0 φ x * cW0 u H x + pd 1 φ x * cW1 u H x) := (iB hG).sub (iB hu2)
      rw [integral_add j1 j2, integral_sub (iA hG) (iA hu2), integral_sub (iB hG) (iB hu2)]
      simp only [E]
      ring
    have hpt : ∀ x, |φ x * (2 * cofForm G H x) - φ x * (2 * cofForm u H x) +
        ((pd 0 φ x * cW0 G H x + pd 1 φ x * cW1 G H x) -
          (pd 0 φ x * cW0 u H x + pd 1 φ x * cW1 u H x))| ≤ η * hh x := fun x => by
      have := abs_comb_le (p := φ x) (q := pd 0 φ x) (r := pd 1 φ x)
        (a := pd 1 (pd 1 H) x) (b := pd 0 (pd 0 H) x) (c := pd 1 (pd 0 H) x)
        (e := pd 0 (pd 1 H) x) (f := pd 0 H x) (g := pd 1 H x) (hd 0 0 x) (hd 0 1 x) (hd 1 0 x)
        (hd 1 1 x)
      have e : φ x * (2 * cofForm G H x) - φ x * (2 * cofForm u H x) +
          ((pd 0 φ x * cW0 G H x + pd 1 φ x * cW1 G H x) -
            (pd 0 φ x * cW0 u H x + pd 1 φ x * cW1 u H x)) =
          φ x * ((pd 0 (pd 0 G) x - pd 0 (pd 0 u) x) * pd 1 (pd 1 H) x +
            (pd 1 (pd 1 G) x - pd 1 (pd 1 u) x) * pd 0 (pd 0 H) x -
            (pd 0 (pd 1 G) x - pd 0 (pd 1 u) x) * pd 1 (pd 0 H) x -
            (pd 1 (pd 0 G) x - pd 1 (pd 0 u) x) * pd 0 (pd 1 H) x) +
          (pd 0 φ x * ((pd 1 (pd 1 G) x - pd 1 (pd 1 u) x) * pd 0 H x -
            (pd 0 (pd 1 G) x - pd 0 (pd 1 u) x) * pd 1 H x) +
          pd 1 φ x * (-((pd 0 (pd 1 G) x - pd 0 (pd 1 u) x) * pd 0 H x) +
            (pd 0 (pd 0 G) x - pd 0 (pd 0 u) x) * pd 1 H x)) := by
        unfold cofForm cW0 cW1; ring
      rw [e]
      exact this
    rw [← sub_zero (E G), ← hEu, hdiff, ← integral_const_mul]
    calc _ ≤ ∫ x, |φ x * (2 * cofForm G H x) - φ x * (2 * cofForm u H x) +
          ((pd 0 φ x * cW0 G H x + pd 1 φ x * cW1 G H x) -
            (pd 0 φ x * cW0 u H x + pd 1 φ x * cW1 u H x))| := abs_integral_le_integral_abs
      _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (ihh.const_mul η) (Eventually.of_forall hpt)
  have I0 : 0 ≤ ∫ x, hh x := integral_nonneg fun x => by positivity
  by_contra hne
  have hpos : 0 < |E G| := abs_pos.2 hne
  have := key (|E G| / (2 * ((∫ x, hh x) + 1))) (by positivity)
  have : |E G| / (2 * ((∫ x, hh x) + 1)) * ∫ x, hh x < |E G| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end Charge

end ClampedCone
