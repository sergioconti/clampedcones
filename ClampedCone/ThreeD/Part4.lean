/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.ThreeD.Part3
/-!
# Proof of [CC] Theorem 2.2, part 4: the plate map

[CC] §8, Step 1. From a competitor `y` (thickness `h`) we build the `C²` plate map
`u = y_R + kh * 1_{B₂}(ȳ - y_R)` (`uM`), where `ȳ` is the thickness average and `y_R` the
regularized cone. Since `ȳ = u_c` on `{|x| ≥ 1}`, `u = u_c` on `{|x| ≥ 1 + h/4}` (`uM_eq_cone`).
Its derivatives are `∂ᵢu = ∂ᵢy_R + kh * (∂ᵢȳ - ∂ᵢy_R)` and
`∂ⱼ∂ᵢu = ∂ⱼ∂ᵢy_R + ∂ⱼkh * (∂ᵢȳ - ∂ᵢy_R)` (`pd_uM`, `pd_pd_uM`), with `∂ᵢȳ` the thickness average
of the weak derivative.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric Sobolev
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone
namespace ThreeD

open Conv

variable (ker : Kernel) (C : NLCone)

/-- The thickness average `ȳ_α`. -/
def ybar (h : ℝ) (y : Fin 3 → E3s → ℝ) (α : Fin 3) : E2 → ℝ :=
  thicknessAvg (-(h / 2)) (h / 2) (y α)

/-- The thickness average of `∂ᵢy_α`. -/
def Ybar (h : ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ) (α : Fin 3) (i : Fin 2) : E2 → ℝ :=
  thicknessAvg (-(h / 2)) (h / 2) (Dy α (Fin.castSucc i))

/-- `1_{B₂}(ȳ - y_R)`. -/
def fF (h : ℝ) (y : Fin 3 → E3s → ℝ) (α : Fin 3) : E2 → ℝ :=
  (ball (0 : E2) 2).indicator fun x => ybar h y α x - C.yR α x

/-- Its weak derivative on `B₂`. -/
def gF (h : ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ) (α : Fin 3) (i : Fin 2) : E2 → ℝ :=
  fun x => Ybar h Dy α i x - pd i (C.yR α) x

/-- The plate map. -/
def uM (h : ℝ) (y : Fin 3 → E3s → ℝ) (α : Fin 3) (x : E2) : ℝ :=
  C.yR α x + conv (kh ker h) (fF C h y α) x

theorem cyl_ball_subset (h : ℝ) :
    Sobolev.cylinder (ball (0 : E2) 2) (-(h / 2)) (h / 2) ⊆
      Sobolev.cylinder (univ : Set E2) (-(h / 2)) (h / 2) :=
  fun _ hz => ⟨mem_univ _, hz.2⟩

theorem memLp_ybar {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (H : Hyp h y Dy) (α : Fin 3) : MemLp (ybar h y α) 2 (volume.restrict (ball (0 : E2) 2)) := by
  have := memLp_thicknessAvg (m := 2) (Ω' := ball (0 : E2) 2) (a := -(h / 2)) (b := h / 2)
    (by linarith) (p := 2) one_le_two (by rw [ENNReal.ofReal_ofNat]; exact H.memy α)
  simpa [ybar] using this

theorem memLp_Ybar {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (H : Hyp h y Dy) (α : Fin 3) (i : Fin 2) :
    MemLp (Ybar h Dy α i) 2 (volume.restrict (ball (0 : E2) 2)) := by
  have := memLp_thicknessAvg (m := 2) (Ω' := ball (0 : E2) 2) (a := -(h / 2)) (b := h / 2)
    (by linarith) (p := 2) one_le_two
        (by rw [ENNReal.ofReal_ofNat]; exact H.memD α (Fin.castSucc i))
  simpa [Ybar] using this

theorem integrableOn_ball_of_memLp {F : E2 → ℝ}
    (hF : MemLp F 2 (volume.restrict (ball (0 : E2) 2))) :
    IntegrableOn F (ball (0 : E2) 2) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : E2) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact hF.integrable one_le_two

theorem integrableOn_ball_of_continuous {F : E2 → ℝ} (hF : Continuous F) :
    IntegrableOn F (ball (0 : E2) 2) :=
  (hF.locallyIntegrable (μ := (volume : Measure E2))).integrableOn_isCompact
    (isCompact_closedBall (0 : E2) 2) |>.mono_set ball_subset_closedBall

theorem integrable_fF {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (H : Hyp h y Dy) (α : Fin 3) : Integrable (fF C h y α) := by
  unfold fF
  rw [integrable_indicator_iff measurableSet_ball]
  exact (integrableOn_ball_of_memLp (memLp_ybar hh H α)).sub
    (integrableOn_ball_of_continuous (C.contDiff_yR α).continuous)

/-- Weak derivative of a difference (integrable data). -/
theorem weak_sub {Ω : Set E2} {i : Fin 2} {f₁ f₂ g₁ g₂ : E2 → ℝ}
    (h₁ : DeGiorgi.HasWeakPartialDeriv i g₁ f₁ Ω) (h₂ : DeGiorgi.HasWeakPartialDeriv i g₂ f₂ Ω)
    (hf₁ : IntegrableOn f₁ Ω) (hf₂ : IntegrableOn f₂ Ω) (hg₁ : IntegrableOn g₁ Ω)
    (hg₂ : IntegrableOn g₂ Ω) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => g₁ x - g₂ x) (fun x => f₁ x - f₂ x) Ω := by
  intro φ hφ hφc hφs
  have hd : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨Kd, -, hKd⟩ := exists_abs_le_of_cc hd (hφc.fderiv_apply (𝕜 := ℝ) _)
  obtain ⟨K, -, hK⟩ := exists_abs_le_of_cc hφ.continuous hφc
  have i1 : ∀ {f : E2 → ℝ}, IntegrableOn f Ω →
      IntegrableOn (fun x => f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) Ω :=
    fun hf => hf.mul_bdd hd.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hKd x)
  have i2 : ∀ {f : E2 → ℝ}, IntegrableOn f Ω → IntegrableOn (fun x => f x * φ x) Ω :=
    fun hf => hf.mul_bdd hφ.continuous.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hK x)
  simp_rw [sub_mul]
  rw [integral_sub (i1 hf₁) (i1 hf₂), integral_sub (i2 hg₁) (i2 hg₂), h₁ φ hφ hφc hφs,
    h₂ φ hφ hφc hφs]
  ring

theorem hasWeakPartialDeriv_fF {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ}
    {Dy : Fin 3 → Fin 3 → E3s → ℝ} (H : Hyp h y Dy) (α : Fin 3) (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i (gF C h Dy α i) (fF C h y α) (ball (0 : E2) 2) := by
  have h1 : DeGiorgi.HasWeakPartialDeriv i (Ybar h Dy α i) (ybar h y α) (ball (0 : E2) 2) :=
    hasWeakPartialDeriv_thicknessAvg (m := 2) isOpen_ball (by linarith) (p := 2) one_le_two
      (by rw [ENNReal.ofReal_ofNat]; exact H.memy α)
      (by rw [ENNReal.ofReal_ofNat]; exact H.memD α (Fin.castSucc i))
      ((H.grad α (Fin.castSucc i)).restrict (isOpen_cylinder isOpen_ball _ _)
        (cyl_ball_subset h))
  have h2 : DeGiorgi.HasWeakPartialDeriv i (fun x => pd i (C.yR α) x) (C.yR α)
      (ball (0 : E2) 2) :=
    DeGiorgi.HasWeakPartialDeriv.of_contDiff isOpen_ball ((C.contDiff_yR α).of_le (by norm_num))
  have h3 := weak_sub h1 h2
    (integrableOn_ball_of_memLp (memLp_ybar hh H α))
    (integrableOn_ball_of_continuous (C.contDiff_yR α).continuous)
    (integrableOn_ball_of_memLp (memLp_Ybar hh H α i))
    (integrableOn_ball_of_continuous
      (((C.contDiff_yR α).continuous_fderiv (by norm_num)).clm_apply continuous_const))
  intro φ hφ hφc hφs
  have := h3 φ hφ hφc hφs
  change _ = -∫ x in ball (0 : E2) 2, (fun x => Ybar h Dy α i x - pd i (C.yR α) x) x * φ x
  rw [← this]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  simp [fF, indicator_of_mem hx]

theorem contDiff_uM {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (H : Hyp h y Dy) (α : Fin 3) : ContDiff ℝ 2 (uM ker C h y α) :=
  (C.contDiff_yR α).add (contDiff_conv_li ((contDiff_kh ker h).of_le (by simp))
    (hasCompactSupport_kh ker hh) (integrable_fF C hh H α).locallyIntegrable)

/-- `u = u_c` on `{|x| ≥ 1 + h/4}`. -/
theorem uM_eq_cone {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ}
    (heq : ∀ α, ∀ᵐ z : E3s, z ∈ Sobolev.cylinder (univ : Set E2) (-(h / 2)) (h / 2) →
      1 ≤ ‖projInit z‖ → y α z = cone3 C α z) (α : Fin 3) {x : E2} (hx : 1 + h / 4 ≤ ‖x‖) :
    uM ker C h y α x = C.y α x := by
  have hc := thicknessAvg_eq_cone C hh (heq α)
  have h0 : conv (kh ker h) (fF C h y α) x = 0 := by
    rw [conv_eq_swap]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hc] with w hw
    simp only [Pi.zero_apply]
    by_cases hxw : h / 4 ≤ ‖x - w‖
    · rw [kh_eq_zero ker hh hxw, zero_mul]
    · push Not at hxw
      have hw1 : 1 < ‖w‖ := by
        have := norm_sub_norm_le x (x - w)
        rw [sub_sub_cancel] at this
        linarith
      have hz : fF C h y α w = 0 := by
        unfold fF ybar
        by_cases hw2 : w ∈ ball (0 : E2) 2
        · rw [indicator_of_mem hw2, hw hw1.le, yR_eq C (by linarith) α, sub_self]
        · rw [indicator_of_notMem hw2]
      rw [hz, mul_zero]
  rw [uM, h0, add_zero, yR_eq C (by linarith) α]

/-- `∂ᵢu` as a function. -/
theorem pd_uM_fun {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (H : Hyp h y Dy) (α : Fin 3) (i : Fin 2) :
    pd i (uM ker C h y α) = fun x => pd i (C.yR α) x + conv (pd i (kh ker h)) (fF C h y α) x := by
  funext x
  have hli := (integrable_fF C hh H α).locallyIntegrable
  have hd1 : Differentiable ℝ (C.yR α) := (C.contDiff_yR α).differentiable (by norm_num)
  have hd2 : Differentiable ℝ (conv (kh ker h) (fF C h y α)) :=
    (contDiff_conv_li ((contDiff_kh ker h).of_le (by simp)) (hasCompactSupport_kh ker hh)
      hli (n := 1)).differentiable one_ne_zero
  rw [show uM ker C h y α = fun x => C.yR α x + conv (kh ker h) (fF C h y α) x from rfl,
    pd_add hd1 hd2, pd_conv_li ((contDiff_kh ker h).of_le (by simp)) (hasCompactSupport_kh ker hh)
      hli]

theorem kh_far {h : ℝ} (hh : 0 < h) : ∀ v : E2, h / 2 ≤ ‖v‖ → kh ker h v = 0 :=
  fun _ hv => kh_eq_zero ker hh (by linarith)

theorem pd_kh_far {h : ℝ} (hh : 0 < h) (j : Fin 2) :
    ∀ v : E2, h / 2 ≤ ‖v‖ → pd j (kh ker h) v = 0 :=
  fun _ hv => pd_eq_zero_of_far (fun _ hw => kh_eq_zero ker hh hw) j (by linarith)

/-- `∂ᵢu = ∂ᵢy_R + kh * (∂ᵢȳ - ∂ᵢy_R)` near `B₂`. -/
theorem pd_uM {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (H : Hyp h y Dy) (α : Fin 3) (i : Fin 2) {x : E2} (hx : closedBall x (h / 2) ⊆ ball 0 2) :
    pd i (uM ker C h y α) x = pd i (C.yR α) x + conv (kh ker h) (gF C h Dy α i) x := by
  rw [pd_uM_fun ker C hh H α i]
  simp only
  rw [conv_pd_eq_of_weak (hasWeakPartialDeriv_fF C hh H α i) (contDiff_kh ker h) (kh_far ker hh)
    hx]

/-- `∂ⱼ∂ᵢu = ∂ⱼ∂ᵢy_R + ∂ⱼkh * (∂ᵢȳ - ∂ᵢy_R)` near `B₂`. -/
theorem pd_pd_uM {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (H : Hyp h y Dy) (α : Fin 3) (i j : Fin 2) {x : E2} (hx : closedBall x (h / 2) ⊆ ball 0 2) :
    pd j (pd i (uM ker C h y α)) x =
      pd j (pd i (C.yR α)) x + conv (pd j (kh ker h)) (gF C h Dy α i) x := by
  rw [pd_uM_fun ker C hh H α i]
  have hli := (integrable_fF C hh H α).locallyIntegrable
  have hs : ContDiff ℝ ∞ (pd i (kh ker h)) := contDiff_pd_smooth (contDiff_kh ker h) i
  have hsc : HasCompactSupport (pd i (kh ker h)) :=
    (hasCompactSupport_kh ker hh).fderiv_apply (𝕜 := ℝ) _
  have hd1 : Differentiable ℝ (pd i (C.yR α)) :=
    (contDiff_one_pd (C.contDiff_yR α) i).differentiable one_ne_zero
  have hd2 : Differentiable ℝ (conv (pd i (kh ker h)) (fF C h y α)) :=
    (contDiff_conv_li (hs.of_le (by simp)) hsc hli (n := 1)).differentiable one_ne_zero
  rw [pd_add hd1 hd2, pd_conv_li (hs.of_le (by simp)) hsc hli,
    pd_comm ((contDiff_kh ker h).of_le (by simp)) j i,
    conv_pd_eq_of_weak (hasWeakPartialDeriv_fF C hh H α i)
      (contDiff_pd_smooth (contDiff_kh ker h) j) (pd_kh_far ker hh j) hx]

end ThreeD
end ClampedCone
