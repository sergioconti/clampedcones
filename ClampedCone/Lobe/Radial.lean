/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.FvK.Annuli
import ClampedCone.Plate.Gauss
import ClampedCone.Lobe.FvKLoop
/-!
# The lobe functional of the cone ([CC] Lemma 5.1(i))

Radial form of `Λ_{η_0}` with the weight `η_0 = etaR 0` (transition on `(1,2)`), for maps equal
to the cone near `supp ∇η_0` (`lobe_etaW_eq`, `lobeN_etaW_eq`), and the non-neutrality
hypothesis in lobe form (`lobe_nonNeutral`, `lobeN_nonNeutral`), for FvK and for plates (with
the field `bP b₀` of [CC] (7.1), `b₀` with radial curl).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace ClampedCone

/-! ### The weight `η_0 = etaR 0` -/

namespace Radial

theorem etaR_zero : etaR 0 = etaW := funext fun x => by simp [etaR]

theorem pd_etaW (i : Fin 2) (x : E2) : pd i etaW x = deriv chiW (‖x‖ ^ 2) * (2 * x i) := by
  have h1 : HasFDerivAt (fun y : E2 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := ((contDiff_chiW.differentiable (by simp)) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x h1
  unfold pd
  rw [show (etaW : E2 → ℝ) = chiW ∘ fun y : E2 => ‖y‖ ^ 2 from rfl, h2.fderiv]
  simp [EuclideanSpace.inner_single_right]

theorem deriv_chiW_eq_zero {s : ℝ} (hs : s < 1 ∨ 4 < s) : deriv chiW s = 0 := by
  rcases hs with h | h
  · have : chiW =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds h] with y hy using chiW_eq_one (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have : chiW =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with y hy using chiW_eq_zero (le_of_lt hy)
    rw [this.deriv_eq]; simp

theorem pd_etaW_eq_zero {x : E2} (hx : ‖x‖ < 1 ∨ 2 < ‖x‖) (i : Fin 2) : pd i etaW x = 0 := by
  rw [pd_etaW, deriv_chiW_eq_zero (by
    rcases hx with h | h
    · left; nlinarith [norm_nonneg x]
    · right; nlinarith), zero_mul]

/-- `∫₀^∞ 2r χ'(r²) dr = -1`. -/
theorem integral_chiW : ∫ r in Ioi (0 : ℝ), 2 * r * deriv chiW (r ^ 2) = -1 := by
  have hz : ∀ r ∈ Ioi (0 : ℝ) \ Ioc 0 3, 2 * r * deriv chiW (r ^ 2) = 0 := fun r hr => by
    have : 3 < r := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at hr; exact hr.2 hr.1
    rw [deriv_chiW_eq_zero (Or.inr (by nlinarith)), mul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hz,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hd : ∀ r, HasDerivAt (fun r => chiW (r ^ 2)) (2 * r * deriv chiW (r ^ 2)) r := fun r => by
    have := ((contDiff_chiW.differentiable (by simp)) (r ^ 2)).hasDerivAt.comp r
      (hasDerivAt_pow 2 r)
    exact this.congr_deriv (by push_cast; ring)
  have hc : Continuous fun r : ℝ => 2 * r * deriv chiW (r ^ 2) :=
    (continuous_const.mul continuous_id).mul
      ((contDiff_chiW.continuous_deriv (by simp)).comp (continuous_pow 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hc.intervalIntegrable _ _), chiW_eq_zero (by norm_num), chiW_eq_one (by norm_num)]
  norm_num

theorem supp_of_ne {x : E2} (h : ¬ (1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4)) : ‖x‖ < 1 ∨ 2 < ‖x‖ := by
  rw [not_and_or, not_le, not_le] at h
  rcases h with h | h
  · left; linarith
  · right; linarith

theorem out_of_shell {r : ℝ} (hr0 : 0 < r) (h : ¬ (1 / 2 < r ∧ r < 3)) (θ : ℝ) :
    (‖r • circ θ‖ < 1 ∨ 2 < ‖r • circ θ‖) ∧ deriv chiW (r ^ 2) = 0 := by
  have hr' : r ≤ 1 / 2 ∨ 3 ≤ r := by
    rw [not_and_or, not_lt, not_lt] at h; exact h
  rw [norm_smul_circ hr0.le]
  refine ⟨?_, deriv_chiW_eq_zero ?_⟩
  · rcases hr' with h | h
    · left; linarith
    · right; linarith
  · rcases hr' with h | h
    · left; nlinarith
    · right; nlinarith

/-- **Radial form of `Λ_{η₀}`** (FvK) for maps equal to the cone on `{1/2 < |x| < 3}`. -/
theorem lobe_etaW_eq (C : FvKCone) {b : E2 → E2} (hb : ContDiff ℝ 1 b) {u : E2 → ℝ}
    (hu : ContDiff ℝ 2 u) (hu' : ∀ x : E2, 1 / 2 < ‖x‖ → ‖x‖ < 3 → u x = C.f x) :
    lobe b etaW u = lineIntegral b (gradLoop C) := by
  set F : E2 → ℝ := fun x => pd 0 etaW x * bDot b u 1 x - pd 1 etaW x * bDot b u 0 x
  have hη1 : ContDiff ℝ 1 etaW := contDiff_etaW.of_le (by simp)
  have hbD : ∀ i, Continuous (bDot b u i) := fun i => by
    have hq : ∀ a, Continuous (pd i (pd a u)) := fun a =>
      continuous_pd_of_C1 (contDiff_one_pd hu a) i
    have hg := continuous_gradV (hu.of_le (by norm_num))
    unfold bDot
    exact (((contDiff_bc hb 0).continuous.comp hg).mul (hq 0)).add
      (((contDiff_bc hb 1).continuous.comp hg).mul (hq 1))
  have hFc : Continuous F := ((continuous_pd_of_C1 hη1 0).mul (hbD 1)).sub
    ((continuous_pd_of_C1 hη1 1).mul (hbD 0))
  have hFs : ∀ x, F x ≠ 0 → 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4 := fun x hx => by
    by_contra h
    apply hx
    have := supp_of_ne h
    simp [F, pd_etaW_eq_zero this 0, pd_etaW_eq_zero this 1]
  set Γ := gradLoop C
  set g : ℝ → ℝ := fun θ => inner ℝ (b (Γ θ)) (deriv Γ θ)
  have key : ∀ r ∈ Ioi (0 : ℝ), ∀ θ : ℝ,
      r * F (r • circ θ) = 2 * r * deriv chiW (r ^ 2) * g θ := by
    intro r hr θ
    have hr0 : 0 < r := hr
    have hn := norm_smul_circ hr0.le θ
    by_cases hr14 : 1 / 2 < r ∧ r < 3
    · have hΓ : Γ = fun θ => gradV u (r • circ θ) := by
        funext θ'
        have hn' := norm_smul_circ hr0.le θ'
        have hev : u =ᶠ[𝓝 (r • circ θ')] C.f := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
            (Set.mem_ofPred.2 (show 1 / 2 < ‖r • circ θ'‖ by rw [hn']; exact hr14.1)),
            (isOpen_lt continuous_norm continuous_const).mem_nhds
            (show ‖r • circ θ'‖ < 3 by rw [hn']; exact hr14.2)] with y h1 h2
          exact hu' y h1 h2
        simp only [Γ, gradLoop, gradient_eq_gradV, gradV, pd_congr hev,
          pd_cone_homog C hr0 (circ_ne_zero θ')]
      obtain ⟨V, hV, hVi⟩ := hasDerivAt_gradV_circ hu b r θ
      have hg : g θ = r * (cos θ * bDot b u 1 (r • circ θ) - sin θ * bDot b u 0 (r • circ θ)) := by
        simp only [g]
        rw [hΓ, hV.deriv]; exact hVi
      have hp : ∀ i, pd i etaW (r • circ θ) = deriv chiW (r ^ 2) * (2 * (r • circ θ) i) :=
        fun i => by rw [pd_etaW, hn]
      rw [hg]
      simp only [F, hp]
      simp [circ]; ring
    · obtain ⟨hx, hd⟩ := out_of_shell hr0 hr14 θ
      simp [F, pd_etaW_eq_zero hx 0, pd_etaW_eq_zero hx 1, hd]
  have hΓp : Function.Periodic Γ (2 * π) := fun θ => by
    simp only [Γ, gradLoop, circ_periodic θ]
  have hgp : Function.Periodic g (2 * π) := fun θ => by
    have hd : deriv Γ (θ + 2 * π) = deriv Γ θ := by
      have := deriv_comp_add_const (f := Γ) (a := 2 * π) (x := θ)
      rw [← this]
      exact congrArg (fun f => deriv f θ) (funext hΓp)
    simp only [g, hd, hΓp θ]
  have hL : ∫ θ in Ioo (-π) π, g θ = lineIntegral b Γ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have := hgp.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at this
    rw [this]; rfl
  unfold lobe
  rw [integral_polar hFc hFs]
  have h1 : ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, r * F (r • circ θ) =
      ∫ r in Ioi (0 : ℝ), 2 * r * deriv chiW (r ^ 2) * ∫ θ in Ioo (-π) π, g θ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun θ => key r hr θ)
  rw [h1, integral_mul_const, integral_chiW, hL]
  ring

/-- **Radial form of `Λ_{η₀}`** (plates) for maps equal to the cone on `{1/2 < |x| < 3}`. -/
theorem lobeN_etaW_eq (C : NLCone) {b : E6 → E6} (hb : ContDiff ℝ 1 b) {U : Fin 3 → E2 → ℝ}
    (hU : ∀ α, ContDiff ℝ 2 (U α))
    (hU' : ∀ α, ∀ x : E2, 1 / 2 < ‖x‖ → ‖x‖ < 3 → U α x = C.y α x) :
    lobeN b etaW U = lineIntegral b (yLoop C) := by
  set F : E2 → ℝ := fun x => pd 0 etaW x * bDotN b U 1 x - pd 1 etaW x * bDotN b U 0 x
  have hη1 : ContDiff ℝ 1 etaW := contDiff_etaW.of_le (by simp)
  have hbD : ∀ i, Continuous (bDotN b U i) := fun i => by
    have hg := continuous_gradU fun α => (hU α).of_le (by norm_num)
    unfold bDotN
    exact continuous_finsetSum _ fun ι _ =>
      ((contDiff_bc6 hb ι).continuous.comp hg).mul (continuous_d2U hU i ι)
  have hFc : Continuous F := ((continuous_pd_of_C1 hη1 0).mul (hbD 1)).sub
    ((continuous_pd_of_C1 hη1 1).mul (hbD 0))
  have hFs : ∀ x, F x ≠ 0 → 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4 := fun x hx => by
    by_contra h
    apply hx
    have := supp_of_ne h
    simp [F, pd_etaW_eq_zero this 0, pd_etaW_eq_zero this 1]
  set Γ := yLoop C
  set g : ℝ → ℝ := fun θ => ⟪b (Γ θ), deriv Γ θ⟫
  have key : ∀ r ∈ Ioi (0 : ℝ), ∀ θ : ℝ,
      r * F (r • circ θ) = 2 * r * deriv chiW (r ^ 2) * g θ := by
    intro r hr θ
    have hr0 : 0 < r := hr
    have hn := norm_smul_circ hr0.le θ
    by_cases hr14 : 1 / 2 < r ∧ r < 3
    · have hΓ : Γ = fun θ => gradU U (r • circ θ) := by
        funext θ'
        have hn' := norm_smul_circ hr0.le θ'
        have hev : ∀ α, U α =ᶠ[𝓝 (r • circ θ')] C.y α := fun α => by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
            (Set.mem_ofPred.2 (show 1 / 2 < ‖r • circ θ'‖ by rw [hn']; exact hr14.1)),
            (isOpen_lt continuous_norm continuous_const).mem_nhds
            (show ‖r • circ θ'‖ < 3 by rw [hn']; exact hr14.2)] with y h1 h2
          exact hU' α y h1 h2
        ext ι
        simp only [Γ, yLoop, gradU, PiLp.toLp_apply, pd_congr (hev ι.2),
          pd_homog (C.y_smooth ι.2) (C.y_homog ι.2) hr0 (circ_ne_zero θ')]
      obtain ⟨V, hV, hVi⟩ := hasDerivAt_gradU_circ hU b r θ
      have hg : g θ = r * (cos θ * bDotN b U 1 (r • circ θ) -
          sin θ * bDotN b U 0 (r • circ θ)) := by
        simp only [g]
        rw [hΓ, hV.deriv]; exact hVi
      have hp : ∀ i, pd i etaW (r • circ θ) = deriv chiW (r ^ 2) * (2 * (r • circ θ) i) :=
        fun i => by rw [pd_etaW, hn]
      rw [hg]
      simp only [F, hp]
      simp [circ]; ring
    · obtain ⟨hx, hd⟩ := out_of_shell hr0 hr14 θ
      simp [F, pd_etaW_eq_zero hx 0, pd_etaW_eq_zero hx 1, hd]
  have hΓp : Function.Periodic Γ (2 * π) := fun θ => by
    simp only [Γ, yLoop, circ_periodic θ]
  have hgp : Function.Periodic g (2 * π) := fun θ => by
    have hd : deriv Γ (θ + 2 * π) = deriv Γ θ := by
      have := deriv_comp_add_const (f := Γ) (a := 2 * π) (x := θ)
      rw [← this]
      exact congrArg (fun f => deriv f θ) (funext hΓp)
    simp only [g, hd, hΓp θ]
  have hL : ∫ θ in Ioo (-π) π, g θ = lineIntegral b Γ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have := hgp.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at this
    rw [this]; rfl
  unfold lobeN
  rw [integral_polar hFc hFs]
  have h1 : ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, r * F (r • circ θ) =
      ∫ r in Ioi (0 : ℝ), 2 * r * deriv chiW (r ^ 2) * ∫ θ in Ioo (-π) π, g θ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun θ => key r hr θ)
  rw [h1, integral_mul_const, integral_chiW, hL]
  ring

theorem curl3_neg (b₀ : E3 → E3) (e : E3) : curl3 (-b₀) e = -curl3 b₀ e := by
  have h : ∀ c, bc3 (-b₀) c = fun v => -bc3 b₀ c v := fun c => funext fun v => rfl
  have hp : ∀ d c, pd3 d (bc3 (-b₀) c) e = -pd3 d (bc3 b₀ c) e := fun d c => by
    simp only [pd3, h, fderiv_fun_neg]; rfl
  ext i
  fin_cases i <;> simp [curl3, hp] <;> ring

theorem lineIntegral_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : E → E)
    (γ : ℝ → E) : lineIntegral (-b) γ = -lineIntegral b γ := by
  unfold lineIntegral
  simp only [Pi.neg_apply, inner_neg_left, intervalIntegral.integral_neg]

end Radial

open Radial in
/-- FvK: from a non-neutral cone, a field `b` with `Λ_{η_0}(u) = λ > 0` for every `C²` map `u`
equal to the cone near `supp ∇η_0 = {1 ≤ |x| ≤ 2}`. -/
theorem lobe_nonNeutral (C : FvKCone) (hC : C.NonNeutral) :
    ∃ b : E2 → E2, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ ∃ lam > (0 : ℝ),
      ∀ u : E2 → ℝ, ContDiff ℝ 2 u → (∀ x : E2, 1 / 2 < ‖x‖ → ‖x‖ < 3 → u x = C.f x) →
        lobe b (etaR 0) u = lam := by
  obtain ⟨b, hb, hbc, hL⟩ := hC
  rw [etaR_zero]
  rcases lt_or_gt_of_ne hL with h | h
  · refine ⟨-b, hb.neg, hbc.neg, -lineIntegral b (gradLoop C), by linarith, fun u hu hu' => ?_⟩
    have hb' : ContDiff ℝ 1 (-b) := hb.neg.of_le (by simp)
    rw [lobe_etaW_eq C hb' hu hu', lineIntegral_neg]
  · exact ⟨b, hb, hbc, _, h, fun u hu hu' => lobe_etaW_eq C (hb.of_le (by simp)) hu hu'⟩

open Radial in
/-- Plates: from a non-neutral cone, `b₀ ∈ C^∞_c` with radial curl on the shell and
`Λ_{η_0}(U) = λ > 0` (field `bP b₀`) for every `C²` map `U` equal to the cone near
`{1 ≤ |x| ≤ 2}`. -/
theorem lobeN_nonNeutral (C : NLCone) (hC : C.NonNeutral) :
    ∃ b₀ : E3 → E3, ContDiff ℝ ∞ b₀ ∧ HasCompactSupport b₀ ∧
      (∀ e : E3, 1 / 2 ≤ ‖e‖ → ‖e‖ ≤ 3 → cross3 (curl3 b₀ e) e = 0) ∧ ∃ lam > (0 : ℝ),
        ∀ U : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (U α)) →
          (∀ α, ∀ x : E2, 1 / 2 < ‖x‖ → ‖x‖ < 3 → U α x = C.y α x) →
            lobeN (bP b₀) (etaR 0) U = lam := by
  obtain ⟨b₀, hb, hbc, hL, hrad⟩ := C.exists_radialCurl hC
  rw [etaR_zero]
  rcases lt_or_gt_of_ne hL with h | h
  · refine ⟨-b₀, hb.neg, hbc.neg, fun e h1 h3 => ?_, -lineIntegral b₀ (normalLoop C), by linarith,
      fun U hU hU' => ?_⟩
    · rw [curl3_neg, ← neg_one_smul ℝ (curl3 b₀ e), cross3_smul_left, hrad e h1 h3, smul_zero]
    · have hb' : ContDiff ℝ 1 (bP (-b₀)) := (contDiff_bP hb.neg).of_le (by simp)
      rw [lobeN_etaW_eq C hb' hU hU', ← lineIntegral_neg]
      exact lineIntegral_bP C _
  · refine ⟨b₀, hb, hbc, hrad, _, h, fun U hU hU' => ?_⟩
    exact (lobeN_etaW_eq C ((contDiff_bP hb).of_le (by simp)) hU hU').trans (lineIntegral_bP C _)

end ClampedCone
