/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Part9
/-!
# The top scale for a translated cone ([CC] Appendix A, top scale)

For the annular domains of [CC] Appendix A the cone is centered at a point `a` with `|a| ≤ 1/8`.
At the top scale the lobe functional of the translated cone `y_c(· + a)` (regularized at the
apex) differs from that of `y_c` by at most `A₁ |a|` (`lobeN_translate_le`). This follows from
the Lipschitz estimate [CC] Lemma 5.1(iv) (`FieldC.lip`): on `T_* = {1 ≤ |x| ≤ 2}` the points
`x + a` stay in `{7/8 ≤ |x| ≤ 17/8}`, where `y_c` is `C²` and isometric, so
`|D y_c(x + a) - D y_c(x)| ≤ C |a|` and the Hessians are bounded. The gradient bound required by
`FieldC.lip` is `gradU_translate_le`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

namespace Translate

open Plate

theorem pd_shift {φ : E2 → ℝ} (a : E2) (k : Fin 2) (x : E2) :
    pd k (fun y => φ (y + a)) x = pd k φ (x + a) := by
  unfold pd; rw [fderiv_comp_add_right]

theorem gradU_shift (U : Fin 3 → E2 → ℝ) (a x : E2) :
    gradU (fun α y => U α (y + a)) x = gradU U (x + a) := by
  ext ι; simp only [gradU_apply, pd_shift]

theorem d2U_shift (U : Fin 3 → E2 → ℝ) (a : E2) (i : Fin 2) (ι : Idx) (x : E2) :
    d2U (fun α y => U α (y + a)) i ι x = d2U U i ι (x + a) := by
  unfold d2U
  rw [show pd ι.1 (fun y => U ι.2 (y + a)) = fun y => pd ι.1 (U ι.2) (y + a) from
    funext fun y => pd_shift a ι.1 y, pd_shift]

/-- `|∇y_c| = √2` away from the regularized apex. -/
theorem cone_grad_le (C : NLCone) {y : E2} (hy : 1 / 2 < ‖y‖) : ‖gradU C.yR y‖ ≤ √5 := by
  have hy0 : y ≠ 0 := fun h0 => by rw [h0, norm_zero] at hy; linarith
  have e1 : ∀ α, C.yR α =ᶠ[𝓝 y] C.y α := fun α => gReg_eventually (C.y α) hy
  have hgm : ∀ a, gm (gradU C.yR y) a a = 1 := fun a => by
    simp only [gm, gradU_apply]
    rw [show (∑ α : Fin 3, pd a (C.yR α) y * pd a (C.yR α) y) =
      ∑ α, pd a (C.y α) y * pd a (C.y α) y from Finset.sum_congr rfl fun α _ => by
        rw [pd_congr (e1 α)], C.isom y hy0 a a]
    simp
  refine Real.le_sqrt_of_sq_le ?_
  rw [normSq_eq_sum, Fin.sum_univ_two, hgm, hgm]; norm_num

theorem norm_add_bounds {x a : E2} (hx : x ∈ topT) (ha : ‖a‖ ≤ 1 / 8) :
    1 / 2 < ‖x + a‖ ∧ ‖x + a‖ ≤ 3 := by
  have h1 := norm_add_le x a
  have h2 := norm_sub_norm_le x (-a)
  rw [sub_neg_eq_add, norm_neg] at h2
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- A bound for `D²y_c` (regularized) on `B̄₃`. -/
theorem exists_fderiv_bound (C : NLCone) :
    ∃ M, 0 ≤ M ∧ ∀ α (b : Fin 2), ∀ y ∈ closedBall (0 : E2) 3,
      ‖fderiv ℝ (pd b (C.yR α)) y‖ ≤ M := by
  set F : E2 → ℝ := fun y => ∑ α : Fin 3, ∑ b : Fin 2, ‖fderiv ℝ (pd b (C.yR α)) y‖
  have hF : Continuous F := continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun b _ =>
    ((contDiff_one_pd (C.contDiff_yR α) b).continuous_fderiv one_ne_zero).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E2) 3).exists_bound_of_continuousOn hF.continuousOn
  have hF0 : ∀ y, 0 ≤ F y := fun y =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hle : ∀ y ∈ closedBall (0 : E2) 3, F y ≤ M := fun y hy => by
    have := hM y hy; rw [Real.norm_eq_abs, abs_of_nonneg (hF0 y)] at this; exact this
  refine ⟨M, (hF0 0).trans (hle 0 (mem_closedBall_self (by norm_num))), fun α b y hy => ?_⟩
  refine le_trans ?_ (hle y hy)
  have h1 : ‖fderiv ℝ (pd b (C.yR α)) y‖ ≤ ∑ b : Fin 2, ‖fderiv ℝ (pd b (C.yR α)) y‖ :=
    Finset.single_le_sum (f := fun b => ‖fderiv ℝ (pd b (C.yR α)) y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  exact h1.trans (Finset.single_le_sum
    (f := fun α => ∑ b : Fin 2, ‖fderiv ℝ (pd b (C.yR α)) y‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α))

end Translate

open Plate Translate in
theorem gradU_translate_le (C : NLCone) {a : E2} (ha : ‖a‖ ≤ 1 / 8) :
    ∀ x ∈ topT, ‖gradU (fun α x => C.yR α (x + a)) x‖ ≤ √5 := fun x hx => by
  rw [gradU_shift]; exact cone_grad_le C (norm_add_bounds hx ha).1

open Plate Translate in
theorem lobeN_translate_le (C : NLCone) {b₀ : E3 → E3} {Zc CG CL Cb : ℝ}
    (hF : FieldC b₀ Zc CG CL Cb) : ∃ A₁, 0 ≤ A₁ ∧ ∀ a : E2, ‖a‖ ≤ 1 / 8 →
      |lobeN (bP b₀) (etaR 0) (fun α x => C.yR α (x + a)) - lobeN (bP b₀) (etaR 0) C.yR| ≤
        A₁ * ‖a‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_fderiv_bound C
  have hcη := eta_spec.1
  have hT := isCompact_topT
  set c := 2 * cEta * 6 * M * (24 * M)
  have hc0 : 0 ≤ c := by positivity
  have hvol : 0 ≤ volume.real topT := measureReal_nonneg
  refine ⟨CL * (volume.real topT * c), mul_nonneg hF.CL_nn (mul_nonneg hvol hc0),
    fun a ha => ?_⟩
  set U : Fin 3 → E2 → ℝ := fun α x => C.yR α (x + a)
  have hV : ∀ α, ContDiff ℝ 2 (C.yR α) := fun α => C.contDiff_yR α
  have hU : ∀ α, ContDiff ℝ 2 (U α) := fun α =>
    (C.contDiff_yR α).comp (contDiff_id.add contDiff_const)
  have hmemT : ∀ x, (pd 0 (etaR 0) x ≠ 0 ∨ pd 1 (etaR 0) x ≠ 0) → x ∈ topT := fun x hx => by
    by_contra h
    rcases hx with hx | hx
    · exact hx (pd_etaR_zero_eq_zero h 0)
    · exact hx (pd_etaR_zero_eq_zero h 1)
  have hlip := hF.lip (η := etaR 0) (U := U) (V := C.yR)
    ((contDiff_etaR 0).of_le (by simp)) (hasCompactSupport_etaR _) hU hV
    (fun x hx => ⟨gradU_translate_le C ha x (hmemT x hx),
      cone_grad_le C (by linarith [(hmemT x hx).1])⟩)
  refine hlip.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hF.CL_nn
  have hball : ∀ y : E2, ‖y‖ ≤ 3 → y ∈ closedBall (0 : E2) 3 := fun y hy => by
    rw [mem_closedBall_zero_iff]; exact hy
  have hd2 : ∀ y : E2, ‖y‖ ≤ 3 → ∀ i ι, |d2U C.yR i ι y| ≤ M := fun y hy i ι =>
    (abs_pd_le_norm_fderiv _ i y).trans (hM ι.2 ι.1 y (hball y hy))
  have hH : ∀ y : E2, ‖y‖ ≤ 3 → nHessU C.yR y ≤ 12 * M := fun y hy => by
    unfold nHessU
    calc ∑ i : Fin 2, ∑ ι : Idx, |d2U C.yR i ι y| ≤ ∑ _i : Fin 2, ∑ _ι : Idx, M :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ι _ => hd2 y hy i ι
      _ = 12 * M := by simp; ring
  have hpt : ∀ x, nGrad (etaR 0) x * nGradU (fun α y => U α y - C.yR α y) x *
      (nHessU U x + nHessU C.yR x) ≤ topT.indicator (fun _ => c * ‖a‖) x := fun x => by
    by_cases hx : x ∈ topT
    · rw [indicator_of_mem hx]
      obtain ⟨hxa1, hxa3⟩ := norm_add_bounds hx ha
      have hx3 : ‖x‖ ≤ 3 := by linarith [hx.2]
      have hn : nGrad (etaR 0) x ≤ 2 * cEta := by
        have h0 := eta_spec.2 0 0 x; have h1 := eta_spec.2 0 1 x
        simp only [epsM, pow_zero, div_one] at h0 h1
        unfold nGrad; linarith
      have hn0 : 0 ≤ nGrad (etaR 0) x := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hg : nGradU (fun α y => U α y - C.yR α y) x ≤ 6 * M * ‖a‖ := by
        unfold nGradU
        calc ∑ ι : Idx, |gradU (fun α y => U α y - C.yR α y) x ι|
            ≤ ∑ _ι : Idx, M * ‖a‖ := Finset.sum_le_sum fun ι _ => by
              rw [gradU_apply, pd_sub ((hU ι.2).differentiable (by norm_num))
                ((hV ι.2).differentiable (by norm_num)), pd_shift]
              have hdiff : ∀ y ∈ closedBall (0 : E2) 3,
                  DifferentiableAt ℝ (pd ι.1 (C.yR ι.2)) y := fun y _ =>
                ((contDiff_one_pd (hV ι.2) ι.1).differentiable one_ne_zero) y
              have := (convex_closedBall (0 : E2) 3).norm_image_sub_le_of_norm_fderiv_le
                hdiff (fun y hy => hM ι.2 ι.1 y hy) (hball x hx3) (hball _ hxa3)
              rw [Real.norm_eq_abs, add_sub_cancel_left] at this
              exact this
          _ = 6 * M * ‖a‖ := by simp; ring
      have hg0 : 0 ≤ nGradU (fun α y => U α y - C.yR α y) x :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hh : nHessU U x + nHessU C.yR x ≤ 24 * M := by
        have e : nHessU U x = nHessU C.yR (x + a) := by
          unfold nHessU; simp only [U, d2U_shift]
        rw [e]; linarith [hH _ hxa3, hH x hx3]
      have hh0 : 0 ≤ nHessU U x + nHessU C.yR x := add_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      calc nGrad (etaR 0) x * nGradU (fun α y => U α y - C.yR α y) x *
            (nHessU U x + nHessU C.yR x) ≤ 2 * cEta * (6 * M * ‖a‖) * (24 * M) :=
            mul_le_mul (mul_le_mul hn hg hg0 (by positivity)) hh hh0 (by positivity)
        _ = c * ‖a‖ := by simp only [c]; ring
    · rw [indicator_of_notMem hx]
      simp [nGrad, pd_etaR_zero_eq_zero hx 0, pd_etaR_zero_eq_zero hx 1]
  have hint1 : Integrable fun x => nGrad (etaR 0) x *
      nGradU (fun α y => U α y - C.yR α y) x * (nHessU U x + nHessU C.yR x) := by
    have hηc : Continuous (nGrad (etaR 0)) := by
      unfold nGrad
      exact (continuous_pd_of_C1 ((contDiff_etaR _).of_le (by simp)) 0).abs.add
        (continuous_pd_of_C1 ((contDiff_etaR _).of_le (by simp)) 1).abs
    refine ((hηc.mul (continuous_nGradU fun α => ((hU α).sub (hV α)).of_le (by norm_num))).mul
      ((continuous_nHessU hU).add (continuous_nHessU hV))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro hT fun x hx => ?_
    simp [nGrad, pd_etaR_zero_eq_zero hx 0, pd_etaR_zero_eq_zero hx 1]
  have hint2 : Integrable (topT.indicator fun _ => c * ‖a‖) := by
    rw [integrable_indicator_iff hT.measurableSet]
    exact continuousOn_const.integrableOn_compact hT
  refine (integral_mono hint1 hint2 hpt).trans (le_of_eq ?_)
  rw [integral_indicator_const _ hT.measurableSet, smul_eq_mul]; ring

end ClampedCone
