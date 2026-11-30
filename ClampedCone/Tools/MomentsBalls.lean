/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Amplitude
import ClampedCone.Tools.Defect
/-!
# Variances on balls (for [CC] Lemma 4.6)

Elementary facts about `Var^B_m` (`varB`):
* the variance is at most the second moment about any point (`varB_le_moment`);
* weighted convexity `Var(f₀ + Σ f_k) ≤ Var f₀/w₀ + Σ Var f_k/w_k` for `w₀ + Σ w_k ≤ 1`
  (`varB_add_sum_le`);
* `Var^B_m f ≤ (ε_m/2)² L` if `|Df|² ≤ L` (`varB_le_lip`);
* integrated forms: `∫ ⨍_{B(x)} |f(y) - f(x)|² dy dx ≤ (ε_m/2)² ‖Df‖²` (`integral_momB_le`) and
  `∫ ⨍_{B(x)} |f|² dy dx ≤ ‖f‖²` (`integral_sqB_le`), by translations and Tonelli.

Namespace `ClampedCone.Moments`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone.Moments

/-- `|∇h|²`. -/
def gsq (h : E2 → ℝ) (x : E2) : ℝ := pd 0 h x ^ 2 + pd 1 h x ^ 2

theorem gsq_nonneg (h : E2 → ℝ) (x : E2) : 0 ≤ gsq h x := by unfold gsq; positivity

theorem continuous_gsq {h : E2 → ℝ} (hh : ContDiff ℝ 1 h) : Continuous (gsq h) :=
  ((continuous_pd_of_C1 hh 0).pow 2).add ((continuous_pd_of_C1 hh 1).pow 2)

theorem hasCompactSupport_gsq {h : E2 → ℝ} (hh : HasCompactSupport h) :
    HasCompactSupport (gsq h) := by
  unfold gsq
  exact ((hasCompactSupport_pd hh 0).comp_left (g := fun t : ℝ => t ^ 2) (by simp)).add
    ((hasCompactSupport_pd hh 1).comp_left (g := fun t : ℝ => t ^ 2) (by simp))

theorem integrable_gsq {h : E2 → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    Integrable (gsq h) :=
  (continuous_gsq hh).integrable_of_hasCompactSupport (hasCompactSupport_gsq hc)

/-! ### Averages on balls -/

theorem vol_ball_pos {r : ℝ} (hr : 0 < r) (x : E2) : 0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

theorem vol_ball_center (x : E2) (r : ℝ) :
    volume.real (ball x r) = volume.real (ball (0 : E2) r) := by
  simp only [measureReal_def, Measure.addHaar_ball_center]

theorem integrableOn_ball {g : E2 → ℝ} (hg : Continuous g) (x : E2) (r : ℝ) :
    IntegrableOn g (ball x r) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall

theorem avg_eq (g : E2 → ℝ) (x : E2) (r : ℝ) :
    ⨍ y in ball x r, g y = (volume.real (ball x r))⁻¹ * ∫ y in ball x r, g y := by
  rw [setAverage_eq, smul_eq_mul]

theorem avg_nonneg {g : E2 → ℝ} (hg : ∀ y, 0 ≤ g y) (x : E2) (r : ℝ) :
    0 ≤ ⨍ y in ball x r, g y := by
  rw [avg_eq]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
    (setIntegral_nonneg measurableSet_ball fun y _ => hg y)

theorem avg_le_of_le {g : E2 → ℝ} (hg : Continuous g) {r : ℝ} (hr : 0 < r) (x : E2) {c : ℝ}
    (h : ∀ y ∈ ball x r, g y ≤ c) : ⨍ y in ball x r, g y ≤ c := by
  have hV := vol_ball_pos hr x
  rw [avg_eq]
  calc (volume.real (ball x r))⁻¹ * ∫ y in ball x r, g y
      ≤ (volume.real (ball x r))⁻¹ * ∫ _ in ball x r, c :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_ball hg x r)
          (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball h)
          (inv_nonneg.2 hV.le)
    _ = c := by rw [setIntegral_const, smul_eq_mul]; field_simp

/-- Scalar case: the variance on a ball is at most the second moment about `c`. -/
theorem avg_sq_sub_avg_le {g : E2 → ℝ} (hg : Continuous g) {r : ℝ} (hr : 0 < r) (x : E2)
    (c : ℝ) :
    ⨍ y in ball x r, (g y - ⨍ z in ball x r, g z) ^ 2 ≤ ⨍ y in ball x r, (g y - c) ^ 2 := by
  set V := volume.real (ball x r)
  have hV : 0 < V := vol_ball_pos hr x
  set gb := ⨍ z in ball x r, g z
  have hgb : ∫ y in ball x r, g y = V * gb := by
    have : gb = V⁻¹ * ∫ y in ball x r, g y := avg_eq g x r
    rw [this, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have hi := integrableOn_ball hg x r
  have hi2 := integrableOn_ball (g := fun y => g y ^ 2) (hg.pow 2) x r
  have e : ∀ c' : ℝ, ∫ y in ball x r, (g y - c') ^ 2 =
      (∫ y in ball x r, g y ^ 2) - 2 * c' * (V * gb) + V * c' ^ 2 := by
    intro c'
    have : (fun y => (g y - c') ^ 2) = fun y => (g y ^ 2 - 2 * c' * g y) + c' ^ 2 := by
      funext y; ring
    have i1 : IntegrableOn (fun y => g y ^ 2 - 2 * c' * g y) (ball x r) :=
      hi2.sub (hi.const_mul (2 * c'))
    have i2 : IntegrableOn (fun y => 2 * c' * g y) (ball x r) := hi.const_mul (2 * c')
    have h1 : ∫ y in ball x r, (g y ^ 2 - 2 * c' * g y + c' ^ 2) =
        (∫ y in ball x r, (g y ^ 2 - 2 * c' * g y)) + ∫ _ in ball x r, c' ^ 2 :=
      integral_add i1 (integrableOn_const measure_ball_lt_top.ne)
    have h2 : ∫ y in ball x r, (g y ^ 2 - 2 * c' * g y) =
        (∫ y in ball x r, g y ^ 2) - ∫ y in ball x r, 2 * c' * g y := integral_sub hi2 i2
    rw [this, h1, h2, integral_const_mul, hgb, setIntegral_const, smul_eq_mul]
  rw [avg_eq, avg_eq, e, e]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hV.le)
  nlinarith [mul_nonneg hV.le (sq_nonneg (gb - c))]

theorem epsM_half_pos (m : ℕ) : 0 < epsM m / 2 := by have := epsM_pos m; positivity

/-- The variance on a ball is at most the second moment about any point `c`. -/
theorem varB_le_moment {ι : Type*} [Fintype ι] (m : ℕ) {f : ι → E2 → ℝ}
    (hf : ∀ i, Continuous (f i)) (x : E2) (c : ι → ℝ) :
    varB m f x ≤ ⨍ y in ball x (epsM m / 2), ∑ i, (f i y - c i) ^ 2 := by
  have hr := epsM_half_pos m
  have hi : ∀ (c' : ι → ℝ) i, IntegrableOn (fun y => (f i y - c' i) ^ 2) (ball x (epsM m / 2)) :=
    fun c' i => integrableOn_ball (((hf i).sub continuous_const).pow 2) x _
  unfold varB ballAvg
  rw [avg_eq, avg_eq,
    integral_finsetSum _ fun i _ => hi (fun i => ⨍ y in ball x (epsM m / 2), f i y) i,
    integral_finsetSum _ fun i _ => hi c i, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := avg_sq_sub_avg_le (hf i) hr x (c i)
  rw [← avg_eq (fun y => (f i y - ⨍ y in ball x (epsM m / 2), f i y) ^ 2),
    ← avg_eq (fun y => (f i y - c i) ^ 2)]
  exact this

theorem varB_nonneg {ι : Type*} [Fintype ι] (m : ℕ) (f : ι → E2 → ℝ) (x : E2) :
    0 ≤ varB m f x :=
  avg_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) x _

theorem ballAvg_add_sum {ι κ : Type*} (m : ℕ) {f₀ : ι → E2 → ℝ}
    (hf₀ : ∀ i, Continuous (f₀ i)) (s : Finset κ) {f : κ → ι → E2 → ℝ}
    (hf : ∀ k i, Continuous (f k i)) (i : ι) (x : E2) :
    ballAvg m (fun y => f₀ i y + ∑ k ∈ s, f k i y) x =
      ballAvg m (f₀ i) x + ∑ k ∈ s, ballAvg m (f k i) x := by
  unfold ballAvg
  rw [avg_eq, avg_eq, integral_add (integrableOn_ball (hf₀ i) x _)
      (integrable_finsetSum _ fun k _ => integrableOn_ball (hf k i) x _),
    integral_finsetSum _ fun k _ => integrableOn_ball (hf k i) x _, mul_add, Finset.mul_sum]
  simp only [avg_eq]

/-- `(p + Σ q_k)² ≤ p²/w₀ + Σ q_k²/w_k` if `w₀ + Σ w_k ≤ 1`. -/
theorem sq_add_sum_le {κ : Type*} (s : Finset κ) (p : ℝ) (q : κ → ℝ) {w₀ : ℝ} {w : κ → ℝ}
    (hw₀ : 0 < w₀) (hw : ∀ k ∈ s, 0 < w k) (hw1 : w₀ + ∑ k ∈ s, w k ≤ 1) :
    (p + ∑ k ∈ s, q k) ^ 2 ≤ p ^ 2 / w₀ + ∑ k ∈ s, q k ^ 2 / w k := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs
    simp only [Finset.sum_empty, add_zero] at hw1 ⊢
    rw [le_div_iff₀ hw₀]
    exact mul_le_of_le_one_right (sq_nonneg _) hw1
  have hW : 0 < ∑ k ∈ s, w k := Finset.sum_pos hw hs
  have h2 := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Fin 2))
    ![p, ∑ k ∈ s, q k] (g := ![w₀, ∑ k ∈ s, w k]) (by
      intro i _; fin_cases i <;> simp [hw₀, hW])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have h3 := Finset.sq_sum_div_le_sum_sq_div s q hw
  have h4 : (p + ∑ k ∈ s, q k) ^ 2 ≤ (p + ∑ k ∈ s, q k) ^ 2 / (w₀ + ∑ k ∈ s, w k) := by
    rw [le_div_iff₀ (by linarith)]
    exact mul_le_of_le_one_right (sq_nonneg _) hw1
  linarith

/-- **Weighted convexity of the variance**: `Var(f₀ + Σ f_k) ≤ Var f₀/w₀ + Σ Var f_k/w_k` if
`w₀ + Σ w_k ≤ 1` ([CC] Lemma 4.6, Step 1). -/
theorem varB_add_sum_le {ι κ : Type*} [Fintype ι] (m : ℕ) {f₀ : ι → E2 → ℝ}
    (hf₀ : ∀ i, Continuous (f₀ i)) (s : Finset κ) {f : κ → ι → E2 → ℝ}
    (hf : ∀ k i, Continuous (f k i)) {w₀ : ℝ} {w : κ → ℝ} (hw₀ : 0 < w₀)
    (hw : ∀ k ∈ s, 0 < w k) (hw1 : w₀ + ∑ k ∈ s, w k ≤ 1) (x : E2) :
    varB m (fun i y => f₀ i y + ∑ k ∈ s, f k i y) x ≤
      varB m f₀ x / w₀ + ∑ k ∈ s, varB m (f k) x / w k := by
  set r := epsM m / 2
  have hr : 0 < r := epsM_half_pos m
  set V := volume.real (ball x r)
  have hV : 0 < V := vol_ball_pos hr x
  set a₀ : ι → ℝ := fun i => ballAvg m (f₀ i) x
  set a : κ → ι → ℝ := fun k i => ballAvg m (f k i) x
  have hc₀ : Continuous fun y => ∑ i, (f₀ i y - a₀ i) ^ 2 :=
    continuous_finsetSum _ fun i _ => ((hf₀ i).sub continuous_const).pow 2
  have hc : ∀ k, Continuous fun y => ∑ i, (f k i y - a k i) ^ 2 := fun k =>
    continuous_finsetSum _ fun i _ => ((hf k i).sub continuous_const).pow 2
  have hL : varB m (fun i y => f₀ i y + ∑ k ∈ s, f k i y) x =
      V⁻¹ * ∫ y in ball x r, ∑ i, ((f₀ i y - a₀ i) + ∑ k ∈ s, (f k i y - a k i)) ^ 2 := by
    unfold varB
    rw [avg_eq]
    congr 2; funext y; congr 1; funext i
    rw [ballAvg_add_sum m hf₀ s hf i x, Finset.sum_sub_distrib]
    ring
  have hR₀ : varB m f₀ x = V⁻¹ * ∫ y in ball x r, ∑ i, (f₀ i y - a₀ i) ^ 2 := by
    unfold varB; rw [avg_eq]
  have hR : ∀ k, varB m (f k) x = V⁻¹ * ∫ y in ball x r, ∑ i, (f k i y - a k i) ^ 2 := by
    intro k; unfold varB; rw [avg_eq]
  have hpt : ∀ y, ∑ i, ((f₀ i y - a₀ i) + ∑ k ∈ s, (f k i y - a k i)) ^ 2 ≤
      (∑ i, (f₀ i y - a₀ i) ^ 2) / w₀ + ∑ k ∈ s, (∑ i, (f k i y - a k i) ^ 2) / w k := by
    intro y
    calc _ ≤ ∑ i, ((f₀ i y - a₀ i) ^ 2 / w₀ + ∑ k ∈ s, (f k i y - a k i) ^ 2 / w k) :=
          Finset.sum_le_sum fun i _ => sq_add_sum_le s _ _ hw₀ hw hw1
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_div]
  have hint : IntegrableOn (fun y => (∑ i, (f₀ i y - a₀ i) ^ 2) / w₀ +
      ∑ k ∈ s, (∑ i, (f k i y - a k i) ^ 2) / w k) (ball x r) :=
    integrableOn_ball ((hc₀.div_const _).add (continuous_finsetSum _ fun k _ =>
      (hc k).div_const _)) x r
  rw [hL, hR₀]
  simp only [hR]
  calc V⁻¹ * ∫ y in ball x r, ∑ i, ((f₀ i y - a₀ i) + ∑ k ∈ s, (f k i y - a k i)) ^ 2
      ≤ V⁻¹ * ∫ y in ball x r, ((∑ i, (f₀ i y - a₀ i) ^ 2) / w₀ +
          ∑ k ∈ s, (∑ i, (f k i y - a k i) ^ 2) / w k) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_ball
          (continuous_finsetSum _ fun i _ => (((hf₀ i).sub continuous_const).add
            (continuous_finsetSum _ fun k _ => (hf k i).sub continuous_const)).pow 2) x r)
          hint measurableSet_ball fun y _ => hpt y) (inv_nonneg.2 hV.le)
    _ = _ := by
        rw [integral_add (integrableOn_ball (hc₀.div_const _) x r)
            (integrable_finsetSum _ fun k _ => integrableOn_ball ((hc k).div_const _) x r),
          integral_finsetSum _ fun k _ => integrableOn_ball ((hc k).div_const _) x r,
          integral_div, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun k _ => by rw [integral_div]; ring

/-! ### Lipschitz bound -/

theorem fderiv_apply_E2 (L : E2 →L[ℝ] ℝ) (y : E2) :
    L y = y 0 * L (EuclideanSpace.single 0 1) + y 1 * L (EuclideanSpace.single 1 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr y]
  simp [Fin.sum_univ_two, map_add, map_smul]

/-- `(∫₀¹ f)² ≤ ∫₀¹ f²`. -/
theorem sq_integral_unit_le {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ τ in (0 : ℝ)..1, f τ) ^ 2 ≤ ∫ τ in (0 : ℝ)..1, f τ ^ 2 := by
  set m := ∫ τ in (0 : ℝ)..1, f τ
  have h0 : 0 ≤ ∫ τ in (0 : ℝ)..1, (f τ - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun τ _ => sq_nonneg _
  have e : ∫ τ in (0 : ℝ)..1, (f τ - m) ^ 2 =
      (∫ τ in (0 : ℝ)..1, f τ ^ 2) - 2 * m * m + m ^ 2 := by
    have : (fun τ => (f τ - m) ^ 2) = fun τ => f τ ^ 2 - 2 * m * f τ + m ^ 2 := by
      funext τ; ring
    rw [this, intervalIntegral.integral_add (f := fun τ => f τ ^ 2 - 2 * m * f τ)
      (g := fun _ => m ^ 2) (((hf.pow 2).sub (continuous_const.mul hf)).intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_sub (f := fun τ => f τ ^ 2)
      (g := fun τ => 2 * m * f τ) ((hf.pow 2).intervalIntegrable 0 1)
      ((continuous_const.mul hf).intervalIntegrable 0 1), intervalIntegral.integral_const_mul]
    simp [m]
  rw [e] at h0
  nlinarith

/-- `(h(x - y) - h(x))² ≤ |y|² ∫₀¹ |∇h(x - τy)|² dτ`. -/
theorem sq_sub_le_line {h : E2 → ℝ} (hh : ContDiff ℝ 1 h) (x y : E2) :
    (h (x - y) - h x) ^ 2 ≤ ‖y‖ ^ 2 * ∫ τ in (0 : ℝ)..1, gsq h (x - τ • y) := by
  have hd := hh.differentiable one_ne_zero
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  set φ' : ℝ → ℝ := fun τ => -fderiv ℝ h (x - τ • y) y
  have hφ : ∀ τ, HasDerivAt (fun τ => h (x - τ • y)) (φ' τ) τ := fun τ => by
    have h1 : HasDerivAt (fun τ : ℝ => x - τ • y) (-y) τ := by
      simpa using ((hasDerivAt_id τ).smul_const y).const_sub x
    have := (hd (x - τ • y)).hasFDerivAt.comp_hasDerivAt τ h1
    rw [map_neg] at this
    exact this
  have hc : Continuous φ' :=
    ((hcd.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
      continuous_const).neg
  have hftc : ∫ τ in (0 : ℝ)..1, φ' τ = h (x - y) - h x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hφ τ)
      (hc.intervalIntegrable _ _)]
    simp
  have hpt : ∀ τ, φ' τ ^ 2 ≤ ‖y‖ ^ 2 * gsq h (x - τ • y) := fun τ => by
    simp only [φ', neg_sq, gsq, pd]
    rw [fderiv_apply_E2, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y 0 * fderiv ℝ h (x - τ • y) (EuclideanSpace.single 1 1) -
      y 1 * fderiv ℝ h (x - τ • y) (EuclideanSpace.single 0 1))]
  have hg : Continuous fun τ : ℝ => gsq h (x - τ • y) :=
    (continuous_gsq hh).comp (continuous_const.sub (continuous_id.smul continuous_const))
  rw [← hftc]
  refine (sq_integral_unit_le hc).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one ((hc.pow 2).intervalIntegrable _ _)
    ((continuous_const.mul hg).intervalIntegrable _ _) fun τ _ => hpt τ

/-- `Var^B_m f ≤ (ε_m/2)² L` if `Σ_i |∇f_i|² ≤ L` everywhere. -/
theorem varB_le_lip {ι : Type*} [Fintype ι] (m : ℕ) {f : ι → E2 → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) {L : ℝ} (hL : ∀ z, ∑ i, gsq (f i) z ≤ L) (x : E2) :
    varB m f x ≤ (epsM m / 2) ^ 2 * L := by
  set r := epsM m / 2
  have hr : 0 < r := epsM_half_pos m
  have hL0 : 0 ≤ L := (Finset.sum_nonneg fun i _ => gsq_nonneg _ _).trans (hL 0)
  refine (varB_le_moment m (fun i => (hf i).continuous) x fun i => f i x).trans ?_
  refine avg_le_of_le (continuous_finsetSum _ fun i _ =>
    ((hf i).continuous.sub continuous_const).pow 2) hr x fun y hy => ?_
  have hxy : ‖x - y‖ ^ 2 ≤ r ^ 2 := by
    rw [mem_ball, dist_eq_norm] at hy
    rw [norm_sub_rev]; exact pow_le_pow_left₀ (norm_nonneg _) hy.le 2
  have hline : ∀ i, (f i y - f i x) ^ 2 ≤
      ‖x - y‖ ^ 2 * ∫ τ in (0 : ℝ)..1, gsq (f i) (x - τ • (x - y)) := fun i => by
    have := sq_sub_le_line (hf i) x (x - y)
    rwa [sub_sub_cancel] at this
  have hcont : ∀ i, Continuous fun τ : ℝ => gsq (f i) (x - τ • (x - y)) := fun i =>
    (continuous_gsq (hf i)).comp (continuous_const.sub (continuous_id.smul continuous_const))
  calc ∑ i, (f i y - f i x) ^ 2
      ≤ ∑ i, ‖x - y‖ ^ 2 * ∫ τ in (0 : ℝ)..1, gsq (f i) (x - τ • (x - y)) :=
        Finset.sum_le_sum fun i _ => hline i
    _ = ‖x - y‖ ^ 2 * ∫ τ in (0 : ℝ)..1, ∑ i, gsq (f i) (x - τ • (x - y)) := by
        rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum fun i _ =>
          (hcont i).intervalIntegrable _ _]
    _ ≤ r ^ 2 * L := by
        apply mul_le_mul hxy _ (intervalIntegral.integral_nonneg zero_le_one fun τ _ =>
          Finset.sum_nonneg fun i _ => gsq_nonneg _ _) (sq_nonneg _)
        calc ∫ τ in (0 : ℝ)..1, ∑ i, gsq (f i) (x - τ • (x - y))
            ≤ ∫ _ in (0 : ℝ)..1, L :=
              intervalIntegral.integral_mono_on zero_le_one
                ((continuous_finsetSum _ fun i _ => hcont i).intervalIntegrable _ _)
                intervalIntegrable_const fun τ _ => hL _
          _ = L := by simp

/-! ### Integrated averages (translations and Tonelli) -/

theorem stronglyMeasurable_setIntegral_ball {r : ℝ} {G : E2 → E2 → ℝ}
    (hG : Continuous (Function.uncurry G)) :
    StronglyMeasurable fun x => ∫ y in ball x r, G x y := by
  have e : (fun x => ∫ y in ball x r, G x y) =
      fun x => ∫ y, ({p : E2 × E2 | dist p.2 p.1 < r}.indicator (Function.uncurry G)) (x, y) := by
    funext x
    rw [← integral_indicator measurableSet_ball]
    congr 1
  rw [e]
  have hs : MeasurableSet {p : E2 × E2 | dist p.2 p.1 < r} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact ((hG.measurable.indicator hs).stronglyMeasurable).integral_prod_right'

theorem lintegral_ball_eq {r : ℝ} {g : E2 → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    (x : E2) :
    ENNReal.ofReal (∫ y in ball x r, g y) =
      ∫⁻ z in ball (0 : E2) r, ENNReal.ofReal (g (x + z)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_ball hg x r) (ae_of_all _ hg0),
    ← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    ← lintegral_add_left_eq_self _ x]
  congr 1; funext z
  simp only [Set.indicator, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]

/-- `∫ ⨍_{B_r(x)} G(x, y) dy dx ≤ B` if `∫ G(x, x + z) dx ≤ B` for `|z| < r`. -/
theorem integral_avg_le {r : ℝ} (hr : 0 < r) {G : E2 → E2 → ℝ}
    (hG : Continuous (Function.uncurry G)) (hG0 : ∀ x y, 0 ≤ G x y) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ ball (0 : E2) r, ∫⁻ x, ENNReal.ofReal (G x (x + z)) ≤ ENNReal.ofReal B) :
    Integrable (fun x => ⨍ y in ball x r, G x y) ∧ ∫ x, ⨍ y in ball x r, G x y ≤ B := by
  set V := volume.real (ball (0 : E2) r)
  have hV : 0 < V := vol_ball_pos hr 0
  have hGx : ∀ x, Continuous (G x) := fun x => hG.comp (Continuous.prodMk_right x)
  have e1 : ∀ x, ⨍ y in ball x r, G x y = V⁻¹ * ∫ y in ball x r, G x y := fun x => by
    rw [avg_eq, vol_ball_center]
  have hnn : ∀ x, 0 ≤ ⨍ y in ball x r, G x y := fun x => avg_nonneg (hG0 x) x r
  have hmeas : AEStronglyMeasurable (fun x => ⨍ y in ball x r, G x y) := by
    simp only [e1]
    exact ((stronglyMeasurable_setIntegral_ball hG).const_mul _).aestronglyMeasurable
  have hF : Measurable (Function.uncurry fun x z => ENNReal.ofReal (G x (x + z))) :=
    (ENNReal.continuous_ofReal.comp (hG.comp (continuous_fst.prodMk
      (continuous_fst.add continuous_snd)))).measurable
  have hlin : ∫⁻ x, ENNReal.ofReal (⨍ y in ball x r, G x y) ≤ ENNReal.ofReal B := by
    calc ∫⁻ x, ENNReal.ofReal (⨍ y in ball x r, G x y)
        = ∫⁻ x, ENNReal.ofReal V⁻¹ *
            ∫⁻ z in ball (0 : E2) r, ENNReal.ofReal (G x (x + z)) := by
          congr 1; funext x
          rw [e1, ENNReal.ofReal_mul (inv_nonneg.2 hV.le), lintegral_ball_eq (hGx x) (hG0 x) x]
      _ = ENNReal.ofReal V⁻¹ *
            ∫⁻ z in ball (0 : E2) r, ∫⁻ x, ENNReal.ofReal (G x (x + z)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_lintegral_swap hF.aemeasurable
      _ ≤ ENNReal.ofReal V⁻¹ * ∫⁻ _ in ball (0 : E2) r, ENNReal.ofReal B := by
          gcongr ENNReal.ofReal V⁻¹ * ?_
          exact setLIntegral_mono measurable_const hB
      _ = ENNReal.ofReal B := by
          rw [setLIntegral_const, ← ofReal_measureReal measure_ball_lt_top.ne,
            ← ENNReal.ofReal_mul hB0, ← ENNReal.ofReal_mul (inv_nonneg.2 hV.le)]
          congr 1
          field_simp
          rw [mul_comm]
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hlin

/-- `momB m f x = ⨍_{B_{ε_m/2}(x)} |f(y) - f(x)|² dy`. -/
def momB {ι : Type*} [Fintype ι] (m : ℕ) (f : ι → E2 → ℝ) (x : E2) : ℝ :=
  ⨍ y in ball x (epsM m / 2), ∑ i, (f i y - f i x) ^ 2

/-- `sqB m f x = ⨍_{B_{ε_m/2}(x)} |f|²`. -/
def sqB {ι : Type*} [Fintype ι] (m : ℕ) (f : ι → E2 → ℝ) (x : E2) : ℝ :=
  ⨍ y in ball x (epsM m / 2), ∑ i, f i y ^ 2

theorem momB_nonneg {ι : Type*} [Fintype ι] (m : ℕ) (f : ι → E2 → ℝ) (x : E2) :
    0 ≤ momB m f x :=
  avg_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) x _

theorem sqB_nonneg {ι : Type*} [Fintype ι] (m : ℕ) (f : ι → E2 → ℝ) (x : E2) :
    0 ≤ sqB m f x :=
  avg_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) x _

theorem varB_le_momB {ι : Type*} [Fintype ι] (m : ℕ) {f : ι → E2 → ℝ}
    (hf : ∀ i, Continuous (f i)) (x : E2) : varB m f x ≤ momB m f x :=
  varB_le_moment m hf x fun i => f i x

theorem varB_le_sqB {ι : Type*} [Fintype ι] (m : ℕ) {f : ι → E2 → ℝ}
    (hf : ∀ i, Continuous (f i)) (x : E2) : varB m f x ≤ sqB m f x := by
  simpa [sqB] using varB_le_moment m hf x 0

/-- Translations: `∫ (h(x - y) - h(x))² dx ≤ |y|² ∫ |∇h|²`. -/
theorem lintegral_sq_sub_le {h : E2 → ℝ} (hh : ContDiff ℝ 1 h) (y : E2) :
    ∫⁻ x, ENNReal.ofReal ((h (x - y) - h x) ^ 2) ≤
      ENNReal.ofReal (‖y‖ ^ 2) * ∫⁻ x, ENNReal.ofReal (gsq h x) := by
  have hg := continuous_gsq hh
  have hgn : ∀ z, 0 ≤ gsq h z := gsq_nonneg h
  have hline : ∀ x, ENNReal.ofReal (∫ τ in (0 : ℝ)..1, gsq h (x - τ • y)) =
      ∫⁻ τ in Ioc (0 : ℝ) 1, ENNReal.ofReal (gsq h (x - τ • y)) := fun x => by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact ofReal_integral_eq_lintegral_ofReal
      ((hg.comp (continuous_const.sub (continuous_id.smul continuous_const))).integrableOn_Icc
        |>.mono_set Ioc_subset_Icc_self) (Eventually.of_forall fun τ => hgn _)
  calc ∫⁻ x, ENNReal.ofReal ((h (x - y) - h x) ^ 2)
      ≤ ∫⁻ x, ENNReal.ofReal (‖y‖ ^ 2) *
          ENNReal.ofReal (∫ τ in (0 : ℝ)..1, gsq h (x - τ • y)) :=
        lintegral_mono fun x => by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (sq_sub_le_line hh x y)
    _ = ENNReal.ofReal (‖y‖ ^ 2) *
          ∫⁻ x, ∫⁻ τ in Ioc (0 : ℝ) 1, ENNReal.ofReal (gsq h (x - τ • y)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; simp only [hline]
    _ = ENNReal.ofReal (‖y‖ ^ 2) *
          ∫⁻ τ in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (gsq h (x - τ • y)) := by
        congr 1
        refine lintegral_lintegral_swap ?_
        exact (ENNReal.continuous_ofReal.comp (hg.comp (continuous_fst.sub
          (continuous_snd.smul continuous_const)))).measurable.aemeasurable
    _ = ENNReal.ofReal (‖y‖ ^ 2) * ∫⁻ τ in Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (gsq h x) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioc fun τ _ => ?_
        exact lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (gsq h x)) (τ • y)
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc]; simp

/-- **Integrated Poincaré on balls**: `∫ ⨍_{B(x)} |f(y) - f(x)|² dy dx ≤ (ε_m/2)² ‖Df‖²`. -/
theorem integral_momB_le {ι : Type*} [Fintype ι] (m : ℕ) {f : ι → E2 → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hfc : ∀ i, HasCompactSupport (f i)) :
    Integrable (momB m f) ∧ ∫ x, momB m f x ≤ (epsM m / 2) ^ 2 * ∫ x, ∑ i, gsq (f i) x := by
  have hr := epsM_half_pos m
  have hI : ∀ i, Integrable (gsq (f i)) := fun i => integrable_gsq (hf i) (hfc i)
  refine integral_avg_le (G := fun x y => ∑ i, (f i y - f i x) ^ 2) hr ?_ ?_ ?_ ?_
  · exact continuous_finsetSum _ fun i _ => (((hf i).continuous.comp continuous_snd).sub
      ((hf i).continuous.comp continuous_fst)).pow 2
  · exact fun x y => Finset.sum_nonneg fun i _ => sq_nonneg _
  · exact mul_nonneg (sq_nonneg _)
      (integral_nonneg fun x => Finset.sum_nonneg fun i _ => gsq_nonneg _ _)
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    rw [lintegral_finsetSum _ (f := fun i x => ENNReal.ofReal ((f i (x + z) - f i x) ^ 2))
      fun i _ => (ENNReal.continuous_ofReal.comp
      ((((hf i).continuous.comp (continuous_id.add continuous_const)).sub
        (hf i).continuous).pow 2) : Continuous fun x =>
          ENNReal.ofReal ((f i (x + z) - f i x) ^ 2)).measurable,
      integral_finsetSum _ fun i _ => hI i, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (sq_nonneg _)
        (integral_nonneg fun x => gsq_nonneg _ _)]
    refine Finset.sum_le_sum fun i _ => ?_
    have := lintegral_sq_sub_le (hf i) (-z)
    simp only [sub_neg_eq_add, norm_neg] at this
    refine this.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hI i) (ae_of_all _ (gsq_nonneg _)),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hz.le 2) (integral_nonneg fun x => gsq_nonneg _ _))

/-- `∫ ⨍_{B(x)} |f|² dy dx ≤ ‖f‖²`. -/
theorem integral_sqB_le {ι : Type*} [Fintype ι] (m : ℕ) {f : ι → E2 → ℝ}
    (hf : ∀ i, Continuous (f i)) (hfc : ∀ i, HasCompactSupport (f i)) :
    Integrable (sqB m f) ∧ ∫ x, sqB m f x ≤ ∫ x, ∑ i, f i x ^ 2 := by
  have hr := epsM_half_pos m
  have hI : Integrable fun x => ∑ i, f i x ^ 2 := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hc : HasCompactSupport fun x => f i x ^ 2 :=
      (hfc i).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    exact ((hf i).pow 2).integrable_of_hasCompactSupport hc
  have hI0 : ∀ x, 0 ≤ ∑ i, f i x ^ 2 := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  refine integral_avg_le (G := fun _ y => ∑ i, f i y ^ 2) hr ?_ (fun _ y => hI0 y)
    (integral_nonneg hI0) ?_
  · exact continuous_finsetSum _ fun i _ => ((hf i).comp continuous_snd).pow 2
  · intro z _
    rw [lintegral_add_right_eq_self (fun x => ENNReal.ofReal (∑ i, f i x ^ 2)) z,
      ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hI0)]

end ClampedCone.Moments
