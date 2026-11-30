/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Lobe.Plate
import ClampedCone.Annulus.Poincare
/-!
# Filling the hole of an annulus ([CC] Appendix A)

A map `u ∈ C²(ℝ², ℝ³)` is modified inside `B_{7R/4}(x₀)` to a map `v ∈ C²` with
`∫_{B_{2R}(x₀)} |D²v|² ≤ C ∫_{B_{2R}(x₀) ∖ B̄_R(x₀)} |D²u|²` (`fill_hole`); the constant is
universal, and only the values of `u` on the annulus enter the bound.

Construction: `v = ψ (u - A) + A` componentwise, with `A` affine and `ψ(x) = Ψ((x - x₀)/R)` a
smooth radial cutoff, `Ψ = 0` on `B_{√2}` and `Ψ = 1` off `B_{√3}` (`cutΨ`). The slope of `A` is
chosen by the Poincaré inequality on the annulus (`poincare_annulus_pd`) applied to `∂ⱼu`, its
value by the Poincaré inequality applied to `u - DA (x - x₀)`, so that
`∫ |u - A|² ≤ C R² ∫ |Du - DA|² ≤ C² R⁴ ∫ |D²u|²` on the annulus. Then
`D²v = D²ψ (u - A) + Dψ ⊗ D(u - A) + D(u - A) ⊗ Dψ + ψ D²u` with `|Dψ| ≲ 1/R`, `|D²ψ| ≲ 1/R²`,
and `D²v = 0` on `B̄_R(x₀)`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

namespace FillHole

/-! ### The cutoff -/

/-- The radial cutoff `Ψ(y) = smoothTransition(|y|² - 2)`: `0` on `B̄_{√2}`, `1` off `B_{√3}`. -/
def cutΨ (y : E2) : ℝ := Real.smoothTransition (‖y‖ ^ 2 - 2)

theorem contDiff_cutΨ {n : ℕ∞} : ContDiff ℝ n cutΨ :=
  Real.smoothTransition.contDiff.comp (contDiff_norm_sq ℝ |>.sub contDiff_const)

theorem cutΨ_eq_zero {y : E2} (hy : ‖y‖ ^ 2 ≤ 2) : cutΨ y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutΨ_eq_one {y : E2} (hy : 3 ≤ ‖y‖ ^ 2) : cutΨ y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem abs_cutΨ_le (y : E2) : |cutΨ y| ≤ 1 := by
  unfold cutΨ
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem isOpen_lt_two : IsOpen {z : E2 | ‖z‖ ^ 2 < 2} :=
  isOpen_lt (continuous_norm.pow 2) continuous_const

theorem pd_cutΨ_eq_zero {y : E2} (hy : ‖y‖ ^ 2 < 2) (j : Fin 2) : pd j cutΨ y = 0 := by
  have h : cutΨ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_lt_two.mem_nhds hy] with z hz
    exact cutΨ_eq_zero (le_of_lt hz)
  unfold pd; rw [h.fderiv_eq]; simp

theorem pd_pd_cutΨ_eq_zero {y : E2} (hy : ‖y‖ ^ 2 < 2) (i j : Fin 2) :
    pd i (pd j cutΨ) y = 0 := by
  have h : pd j cutΨ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_lt_two.mem_nhds hy] with z hz
    exact pd_cutΨ_eq_zero hz j
  change fderiv ℝ (pd j cutΨ) y _ = 0
  rw [h.fderiv_eq]; simp

/-- Bounds for the derivatives of `Ψ` on `B̄₂`. -/
theorem exists_bound_cutΨ : ∃ M1 M2 : ℝ, ∀ y : E2, ‖y‖ ≤ 2 →
    (∀ j, |pd j cutΨ y| ≤ M1) ∧ ∀ i j, |pd i (pd j cutΨ) y| ≤ M2 := by
  have hC : ContDiff ℝ 2 cutΨ := contDiff_cutΨ
  have h1 : Continuous fun y => ∑ j, |pd j cutΨ y| :=
    continuous_finsetSum _ fun j _ => (continuous_pd_of_C1 (hC.of_le (by norm_num)) j).abs
  have h2 : Continuous fun y => ∑ i, ∑ j, |pd i (pd j cutΨ) y| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_pd_pd hC i j).abs
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn
    h1.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : E2) 2).exists_bound_of_continuousOn
    h2.continuousOn
  refine ⟨M1, M2, fun y hy => ⟨fun j => ?_, fun i j => ?_⟩⟩
  · have hy' : y ∈ closedBall (0 : E2) 2 := mem_closedBall_zero_iff.2 hy
    have := hM1 y hy'
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at this
    exact (Finset.single_le_sum (fun k _ => abs_nonneg (pd k cutΨ y)) (Finset.mem_univ j)).trans
      this
  · have hy' : y ∈ closedBall (0 : E2) 2 := mem_closedBall_zero_iff.2 hy
    have := hM2 y hy'
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)] at this
    refine le_trans ?_ this
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg (pd k (pd _ cutΨ) y)) (Finset.mem_univ i))
    exact Finset.single_le_sum (fun k _ => abs_nonneg (pd i (pd k cutΨ) y)) (Finset.mem_univ j)

/-! ### Derivatives -/

/-- `∂ᵢ (y ↦ g(c (y - x₀))) = c (∂ᵢ g)(c (x - x₀))`. -/
theorem pd_comp_aff {g : E2 → ℝ} (hg : Differentiable ℝ g) (c : ℝ) (x₀ : E2) (i : Fin 2)
    (x : E2) : pd i (fun y => g (c • (y - x₀))) x = c * pd i g (c • (x - x₀)) := by
  have h : HasFDerivAt (fun y => g (c • (y - x₀)))
      ((fderiv ℝ g (c • (x - x₀))).comp (c • ContinuousLinearMap.id ℝ E2)) x :=
    (hg _).hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const x₀).const_smul c)
  unfold pd
  rw [h.fderiv]
  simp

theorem hasFDerivAt_lin (L : E2 →L[ℝ] ℝ) (x₀ x : E2) :
    HasFDerivAt (fun y => L (y - x₀)) L x := by
  have := L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
  rw [ContinuousLinearMap.comp_id] at this
  exact this

theorem pd_sub_lin {f : E2 → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (L : E2 →L[ℝ] ℝ) (x₀ : E2)
    (j : Fin 2) (x : E2) :
    pd j (fun y => f y - (c + L (y - x₀))) x = pd j f x - L (EuclideanSpace.single j 1) := by
  have h := (hf x).hasFDerivAt.sub ((hasFDerivAt_lin L x₀ x).const_add c)
  unfold pd
  rw [show (fun y => f y - (c + L (y - x₀))) = f - fun y => c + L (y - x₀) from rfl, h.fderiv]
  rfl

theorem pd_const (c : ℝ) (i : Fin 2) (x : E2) : pd i (fun _ => c) x = 0 := by
  unfold pd; simp

/-- `∂ᵢ∂ⱼ(ψ w + A) = ∂ᵢ∂ⱼψ w + ∂ⱼψ ∂ᵢw + ∂ᵢψ ∂ⱼw + ψ ∂ᵢ∂ⱼw` for `A` affine. -/
theorem pd_pd_mul_add_aff {ψ w : E2 → ℝ} (hψ : ContDiff ℝ 2 ψ) (hw : ContDiff ℝ 2 w)
    (c : ℝ) (L : E2 →L[ℝ] ℝ) (x₀ : E2) (i j : Fin 2) (x : E2) :
    pd i (pd j (fun y => ψ y * w y + (c + L (y - x₀)))) x =
      pd i (pd j ψ) x * w x + pd j ψ x * pd i w x + pd i ψ x * pd j w x +
        ψ x * pd i (pd j w) x := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hwd : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hψ1 : Differentiable ℝ (pd j ψ) := (contDiff_one_pd hψ j).differentiable one_ne_zero
  have hw1 : Differentiable ℝ (pd j w) := (contDiff_one_pd hw j).differentiable one_ne_zero
  have hA : Differentiable ℝ (fun y => c + L (y - x₀)) := fun y =>
    ((hasFDerivAt_lin L x₀ y).const_add c).differentiableAt
  have e : pd j (fun y => ψ y * w y + (c + L (y - x₀))) =
      fun y => (pd j ψ y * w y + ψ y * pd j w y) + L (EuclideanSpace.single j 1) := by
    funext y
    rw [pd_add (f := fun y => ψ y * w y) (hψd.mul hwd) hA j y, pd_mul hψd hwd j y]
    congr 1
    unfold pd
    rw [((hasFDerivAt_lin L x₀ y).const_add c).fderiv]
  rw [e, pd_add (f := fun y => pd j ψ y * w y + ψ y * pd j w y)
      ((hψ1.mul hwd).add (hψd.mul hw1)) (differentiable_const _) i x, pd_const, add_zero,
    pd_add (f := fun y => pd j ψ y * w y) (g := fun y => ψ y * pd j w y) (hψ1.mul hwd)
      (hψd.mul hw1), pd_mul hψ1 hwd, pd_mul hψd hw1]
  ring

/-- The elementary bound for one entry of `D²v`. -/
theorem sq_four_le {X Y Z ψ w wi wj h P M1 M2 : ℝ} (hX : |X| ≤ P ^ 2 * M2) (hY : |Y| ≤ P * M1)
    (hZ : |Z| ≤ P * M1) (hψ : |ψ| ≤ 1) :
    (X * w + Y * wi + Z * wj + ψ * h) ^ 2 ≤
      4 * ((P ^ 2 * M2) ^ 2 * w ^ 2 + (P * M1) ^ 2 * wi ^ 2 + (P * M1) ^ 2 * wj ^ 2 + h ^ 2) := by
  have sq : ∀ {a b : ℝ}, |a| ≤ b → a ^ 2 ≤ b ^ 2 := fun {a b} hab => by
    have := pow_le_pow_left₀ (abs_nonneg a) hab 2
    rwa [sq_abs] at this
  have h1 : (X * w) ^ 2 ≤ (P ^ 2 * M2) ^ 2 * w ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (sq hX) (sq_nonneg _)
  have h2 : (Y * wi) ^ 2 ≤ (P * M1) ^ 2 * wi ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (sq hY) (sq_nonneg _)
  have h3 : (Z * wj) ^ 2 ≤ (P * M1) ^ 2 * wj ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (sq hZ) (sq_nonneg _)
  have h4 : (ψ * h) ^ 2 ≤ h ^ 2 := by
    rw [mul_pow]
    have := sq hψ
    rw [one_pow] at this
    nlinarith [sq_nonneg h]
  set a := X * w; set b := Y * wi; set c := Z * wj; set d := ψ * h
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

/-! ### One component -/

/-- The construction for one component, with the bounds `M1`, `M2` on `DΨ`, `D²Ψ`. -/
theorem fill_one {M1 M2 : ℝ} (hM : ∀ y : E2, ‖y‖ ≤ 2 →
      (∀ j, |pd j cutΨ y| ≤ M1) ∧ ∀ i j, |pd i (pd j cutΨ) y| ≤ M2)
    {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (x₀ : E2) {R : ℝ} (hR : 0 < R) :
    ∃ g : E2 → ℝ, ContDiff ℝ 2 g ∧ (∀ x, 7 / 4 * R < ‖x - x₀‖ → g x = f x) ∧
      ∫ x in ball x₀ (2 * R), hessSq g x ≤
        16 * (M2 ^ 2 + M1 ^ 2 + 1) * ((288 * π ^ 2) ^ 2 + 288 * π ^ 2 + 1) *
          ∫ x in ball x₀ (2 * R) \ closedBall x₀ R, hessSq f x := by
  set S := ball x₀ (2 * R) \ closedBall x₀ R with hSdef
  set CQ := 288 * π ^ 2 with hCQ
  set K := 16 * (M2 ^ 2 + M1 ^ 2 + 1) with hK
  have hCQ0 : 0 ≤ CQ := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hS : MeasurableSet S := measurableSet_ball.diff measurableSet_closedBall
  have hSK : S ⊆ closedBall x₀ (2 * R) := sdiff_subset.trans ball_subset_closedBall
  have hIS : ∀ {F : E2 → ℝ}, Continuous F → IntegrableOn F S := fun hF =>
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hSK
  have hIB : ∀ {F : E2 → ℝ}, Continuous F → IntegrableOn F (ball x₀ (2 * R)) := fun hF =>
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  -- the slope of the affine map
  choose b hb using fun j => poincare_annulus_pd (contDiff_one_pd hf j) x₀ hR
  set L : E2 →L[ℝ] ℝ := b 0 • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) +
    b 1 • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ) with hL
  have hLj : ∀ j, L (EuclideanSpace.single j 1) = b j := by
    intro j; fin_cases j <;> simp [hL]
  have hLc : ContDiff ℝ 2 (fun y => L (y - x₀)) :=
    L.contDiff.comp (contDiff_id.sub contDiff_const)
  -- the value of the affine map
  have hg0 : ContDiff ℝ 1 (fun y => f y - (0 + L (y - x₀))) :=
    (hf.sub (contDiff_const.add hLc)).of_le (by norm_num)
  obtain ⟨a, ha⟩ := poincare_annulus_pd hg0 x₀ hR
  set w : E2 → ℝ := fun y => f y - (a + L (y - x₀)) with hw
  have hwC : ContDiff ℝ 2 w := hf.sub (contDiff_const.add hLc)
  have hpdw : ∀ j y, pd j w y = pd j f y - b j := fun j y => by
    rw [hw, pd_sub_lin hfd, hLj]
  have hpdpdw : ∀ i j y, pd i (pd j w) y = pd i (pd j f) y := fun i j y => by
    have e : pd j w = fun y => pd j f y - b j := funext (hpdw j)
    rw [e, pd_sub ((contDiff_one_pd hf j).differentiable one_ne_zero) (differentiable_const _),
      pd_const, sub_zero]
  -- the cutoff
  set P := R⁻¹ with hP
  have hP0 : 0 < P := inv_pos.2 hR
  have hPR : P * R = 1 := inv_mul_cancel₀ hR.ne'
  set ψ : E2 → ℝ := fun y => cutΨ (P • (y - x₀)) with hψ
  have hcut2 : ContDiff ℝ 2 cutΨ := contDiff_cutΨ
  have hψC : ContDiff ℝ 2 ψ :=
    hcut2.comp ((contDiff_id.sub contDiff_const).const_smul P)
  have hpdψ : ∀ j y, pd j ψ y = P * pd j cutΨ (P • (y - x₀)) := fun j y =>
    pd_comp_aff (hcut2.differentiable (by norm_num)) _ _ _ _
  have hpdpdψ : ∀ i j y, pd i (pd j ψ) y = P * (P * pd i (pd j cutΨ) (P • (y - x₀))) :=
    fun i j y => by
    have hd : Differentiable ℝ (pd j cutΨ) := (contDiff_one_pd hcut2 j).differentiable one_ne_zero
    rw [show pd j ψ = fun y => P * pd j cutΨ (P • (y - x₀)) from funext (hpdψ j),
      pd_const_mul (f := fun y => pd j cutΨ (P • (y - x₀))) _
        (hd.comp ((differentiable_id.sub_const x₀).const_smul P)),
      pd_comp_aff hd]
  -- the competitor
  set g : E2 → ℝ := fun y => ψ y * w y + (a + L (y - x₀)) with hg
  have hgC : ContDiff ℝ 2 g := (hψC.mul hwC).add (contDiff_const.add hLc)
  have hform : ∀ i j x, pd i (pd j g) x =
      pd i (pd j ψ) x * w x + pd j ψ x * pd i w x + pd i ψ x * pd j w x +
        ψ x * pd i (pd j f) x := fun i j x => by
    rw [hg, pd_pd_mul_add_aff hψC hwC, hpdpdw]
  have hnorm : ∀ x, ‖P • (x - x₀)‖ = P * ‖x - x₀‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg hP0.le]
  refine ⟨g, hgC, fun x hx => ?_, ?_⟩
  · have h1 : ψ x = 1 := by
      refine cutΨ_eq_one ?_
      rw [hnorm]
      have h2 := mul_lt_mul_of_pos_left hx hP0
      have h3 : P * (7 / 4 * R) = 7 / 4 := by rw [mul_left_comm, hPR, mul_one]
      nlinarith
    simp only [hg, h1, hw, one_mul]; ring
  -- the pointwise bound
  set B : E2 → ℝ := fun x => K * (P ^ 4 * w x ^ 2 + P ^ 2 * (pd 0 w x ^ 2 + pd 1 w x ^ 2) +
    hessSq f x) with hB
  have hpdC : ∀ {F : E2 → ℝ}, ContDiff ℝ 2 F → ∀ j, Continuous (pd j F) := fun hF j =>
    continuous_pd_of_C1 (hF.of_le (by norm_num)) j
  have hBc : Continuous B :=
    continuous_const.mul (((continuous_const.mul (hwC.continuous.pow 2)).add
      (continuous_const.mul (((hpdC hwC 0).pow 2).add ((hpdC hwC 1).pow 2)))).add
        (continuous_hessSq hf))
  have hpt : ∀ x ∈ ball x₀ (2 * R), hessSq g x ≤ S.indicator B x := fun x hx => by
    have hx2 : ‖x - x₀‖ < 2 * R := by rwa [mem_ball, dist_eq_norm] at hx
    have hy2 : ‖P • (x - x₀)‖ ≤ 2 := by
      rw [hnorm]
      have := mul_lt_mul_of_pos_left hx2 hP0
      rw [mul_left_comm, hPR, mul_one] at this
      exact this.le
    by_cases hxR : x ∈ closedBall x₀ R
    · have hxR' : ‖x - x₀‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hxR
      have hy : ‖P • (x - x₀)‖ ^ 2 < 2 := by
        rw [hnorm]
        have h1 : P * ‖x - x₀‖ ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hxR' hP0.le
          rwa [hPR] at this
        nlinarith [norm_nonneg (x - x₀), mul_nonneg hP0.le (norm_nonneg (x - x₀))]
      have hzero : ∀ i j, pd i (pd j g) x = 0 := fun i j => by
        rw [hform, hpdpdψ, hpdψ, hpdψ, pd_pd_cutΨ_eq_zero hy, pd_cutΨ_eq_zero hy,
          pd_cutΨ_eq_zero hy, show ψ x = 0 from cutΨ_eq_zero hy.le]
        ring
      rw [indicator_of_notMem (fun h => (show x ∈ ball x₀ (2 * R) \ closedBall x₀ R from h).2 hxR)]
      simp [hessSq, hzero]
    · have hxS : x ∈ S := ⟨hx, hxR⟩
      rw [indicator_of_mem hxS]
      obtain ⟨hM1, hM2⟩ := hM _ hy2
      have hψ1 : ∀ j, |pd j ψ x| ≤ P * M1 := fun j => by
        rw [hpdψ, abs_mul, abs_of_pos hP0]
        exact mul_le_mul_of_nonneg_left (hM1 j) hP0.le
      have hψ2 : ∀ i j, |pd i (pd j ψ) x| ≤ P ^ 2 * M2 := fun i j => by
        rw [hpdpdψ, ← mul_assoc, abs_mul, abs_of_pos (by positivity), ← sq]
        exact mul_le_mul_of_nonneg_left (hM2 i j) (by positivity)
      have hψ0 : |ψ x| ≤ 1 := abs_cutΨ_le _
      have hb := fun i j => sq_four_le (w := w x) (wi := pd i w x) (wj := pd j w x)
        (h := pd i (pd j f) x) (hψ2 i j) (hψ1 j) (hψ1 i) hψ0
      have h00 := hb 0 0
      have h01 := hb 0 1
      have h10 := hb 1 0
      have h11 := hb 1 1
      simp only [hessSq, Fin.sum_univ_two, hform, hB, hK]
      have q1 : 0 ≤ (M1 ^ 2 + 1) * (P ^ 4 * w x ^ 2) := by positivity
      have q2 : 0 ≤ (M2 ^ 2 + 1) * (P ^ 2 * (pd 0 w x ^ 2 + pd 1 w x ^ 2)) := by positivity
      have q3 : 0 ≤ (M1 ^ 2 + M2 ^ 2) * (pd 0 (pd 0 f) x ^ 2 + pd 0 (pd 1 f) x ^ 2 +
        (pd 1 (pd 0 f) x ^ 2 + pd 1 (pd 1 f) x ^ 2)) := by positivity
      have q4 : 0 ≤ pd 0 (pd 0 f) x ^ 2 + pd 0 (pd 1 f) x ^ 2 +
        (pd 1 (pd 0 f) x ^ 2 + pd 1 (pd 1 f) x ^ 2) := by positivity
      linarith
  -- integration
  have hint : ∫ x in ball x₀ (2 * R), hessSq g x ≤ ∫ x in S, B x := by
    calc ∫ x in ball x₀ (2 * R), hessSq g x ≤ ∫ x in ball x₀ (2 * R), S.indicator B x :=
          setIntegral_mono_on (hIB (continuous_hessSq hgC)) ((hIB hBc).indicator hS)
            measurableSet_ball hpt
      _ = ∫ x in S, B x := by
          rw [setIntegral_indicator hS, inter_eq_right.2 (sdiff_subset : S ⊆ ball x₀ (2 * R))]
  set Iw := ∫ x in S, w x ^ 2 with hIw
  set I1 := ∫ x in S, (pd 0 w x ^ 2 + pd 1 w x ^ 2) with hI1
  set I2 := ∫ x in S, hessSq f x with hI2
  have cw : Continuous fun x => w x ^ 2 := hwC.continuous.pow 2
  have c1 : Continuous fun x => pd 0 w x ^ 2 + pd 1 w x ^ 2 :=
    ((hpdC hwC 0).pow 2).add ((hpdC hwC 1).pow 2)
  have hBint : ∫ x in S, B x = K * (P ^ 4 * Iw + P ^ 2 * I1 + I2) := by
    simp only [hB]
    rw [integral_const_mul,
      integral_add (f := fun x => P ^ 4 * w x ^ 2 + P ^ 2 * (pd 0 w x ^ 2 + pd 1 w x ^ 2))
        (((hIS cw).const_mul _).add ((hIS c1).const_mul _)) (hIS (continuous_hessSq hf)),
      integral_add (f := fun x => P ^ 4 * w x ^ 2)
        (g := fun x => P ^ 2 * (pd 0 w x ^ 2 + pd 1 w x ^ 2))
        ((hIS cw).const_mul _) ((hIS c1).const_mul _), integral_const_mul, integral_const_mul]
  have hfb : ∀ j, Continuous fun x => (pd j f x - b j) ^ 2 := fun j =>
    ((hpdC hf j).sub continuous_const).pow 2
  have hff : ∀ j, Continuous fun x => pd 0 (pd j f) x ^ 2 + pd 1 (pd j f) x ^ 2 := fun j =>
    ((continuous_pd_pd hf 0 j).pow 2).add ((continuous_pd_pd hf 1 j).pow 2)
  have h1 : I1 ≤ CQ * R ^ 2 * I2 := by
    have e1 : I1 = (∫ x in S, (pd 0 f x - b 0) ^ 2) + ∫ x in S, (pd 1 f x - b 1) ^ 2 := by
      rw [← integral_add (hIS (hfb 0)) (hIS (hfb 1)), hI1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hpdw]
    have e2 : I2 = (∫ x in S, (pd 0 (pd 0 f) x ^ 2 + pd 1 (pd 0 f) x ^ 2)) +
        ∫ x in S, (pd 0 (pd 1 f) x ^ 2 + pd 1 (pd 1 f) x ^ 2) := by
      rw [← integral_add (hIS (hff 0)) (hIS (hff 1)), hI2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [hessSq, Fin.sum_univ_two]
      ring
    rw [e1, e2, mul_add]
    exact add_le_add (hb 0) (hb 1)
  have h2 : Iw ≤ CQ * R ^ 2 * I1 := by
    calc Iw = ∫ x in S, (f x - (0 + L (x - x₀)) - a) ^ 2 := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [hw]; ring
      _ ≤ _ := ha
      _ = CQ * R ^ 2 * I1 := by
          congr 1
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only
          rw [pd_sub_lin hfd, pd_sub_lin hfd, hpdw, hpdw, hLj, hLj]
  have hI1n : 0 ≤ I1 := setIntegral_nonneg hS fun x _ => by positivity
  have hI2n : 0 ≤ I2 := setIntegral_nonneg hS fun x _ => hessSq_nonneg f x
  have hP4 : P ^ 4 * Iw ≤ CQ ^ 2 * I2 :=
    calc P ^ 4 * Iw ≤ P ^ 4 * (CQ * R ^ 2 * I1) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ P ^ 4 * (CQ * R ^ 2 * (CQ * R ^ 2 * I2)) := by gcongr
      _ = (P * R) ^ 4 * CQ ^ 2 * I2 := by ring
      _ = CQ ^ 2 * I2 := by rw [hPR]; ring
  have hP2 : P ^ 2 * I1 ≤ CQ * I2 :=
    calc P ^ 2 * I1 ≤ P ^ 2 * (CQ * R ^ 2 * I2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (P * R) ^ 2 * CQ * I2 := by ring
      _ = CQ * I2 := by rw [hPR]; ring
  calc ∫ x in ball x₀ (2 * R), hessSq g x ≤ ∫ x in S, B x := hint
    _ = K * (P ^ 4 * Iw + P ^ 2 * I1 + I2) := hBint
    _ ≤ K * (CQ ^ 2 * I2 + CQ * I2 + I2) := mul_le_mul_of_nonneg_left (by linarith) hK0
    _ = K * (CQ ^ 2 + CQ + 1) * I2 := by ring

end FillHole

open FillHole

/-- **Filling the hole of an annulus** ([CC] Appendix A): `u ∈ C²` is modified in `B_{7R/4}(x₀)` to
`v ∈ C²` with `∫_{B_{2R}(x₀)} |D²v|² ≤ C_P ∫_{B_{2R}(x₀) ∖ B̄_R(x₀)} |D²u|²`, with a universal
constant `C_P`. -/
theorem fill_hole : ∃ CP, 0 ≤ CP ∧ ∀ (u : Fin 3 → E2 → ℝ), (∀ α, ContDiff ℝ 2 (u α)) →
    ∀ (x₀ : E2) (R : ℝ), 0 < R →
    ∃ v : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (v α)) ∧
      (∀ α x, 7 / 4 * R < ‖x - x₀‖ → v α x = u α x) ∧
      ∫ x in Metric.ball x₀ (2 * R), hessSqU v x ≤
        CP * ∫ x in Metric.ball x₀ (2 * R) \ Metric.closedBall x₀ R, hessSqU u x := by
  obtain ⟨M1, M2, hM⟩ := exists_bound_cutΨ
  refine ⟨16 * (M2 ^ 2 + M1 ^ 2 + 1) * ((288 * π ^ 2) ^ 2 + 288 * π ^ 2 + 1), by positivity,
    fun u hu x₀ R hR => ?_⟩
  choose v hvC hvu hvb using fun α => fill_one hM (hu α) x₀ hR
  refine ⟨v, hvC, hvu, ?_⟩
  have hI : ∀ {F : E2 → ℝ} {s : Set E2}, Continuous F → s ⊆ closedBall x₀ (2 * R) →
      IntegrableOn F s := fun hF hs =>
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hs
  have hS : ball x₀ (2 * R) \ closedBall x₀ R ⊆ closedBall x₀ (2 * R) :=
    sdiff_subset.trans ball_subset_closedBall
  simp only [hessSqU]
  rw [integral_finsetSum _ fun α _ => hI (continuous_hessSq (hvC α)) ball_subset_closedBall,
    integral_finsetSum _ fun α _ => hI (continuous_hessSq (hu α)) hS, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => hvb α

end ClampedCone
