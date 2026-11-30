/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Basic.Weights
/-!
# Regularization near the apex

`gReg g = (1 - η_{1/4}) g` (`η_{1/4} = etaR 2`): of class `Cⁿ` if `g` is `Cⁿ` away from `0`
(`contDiff_gReg`), and equal to `g` on `{|x| > 1/2}` (`gReg_eventually`). The FvK cone regularized
near the apex is `fcReg C = gReg f_c`; it is used for the gradient loop of the cone ([CC]
Lemma 5.2(i)), the top scale of the FvK proof ([CC] §6, Step 5) and the FvK upper bound ([CC]
Remark 3.2).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- `g` regularized near the apex: `(1 - η_{1/4}) g`. -/
def gReg (g : E2 → ℝ) (x : E2) : ℝ := (1 - etaR 2 x) * g x

theorem contDiff_gReg {n : ℕ} {g : E2 → ℝ} (hs : ContDiffOn ℝ n g {0}ᶜ) :
    ContDiff ℝ n (gReg g) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · have hev : gReg g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
      rw [hx, mem_ball, dist_zero_right] at hy
      simp [gReg, etaR2_eq_one hy.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have h1 : ContDiffAt ℝ n g x := hs.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
    exact (contDiffAt_const.sub
      ((contDiff_etaR 2).of_le (by exact_mod_cast le_top)).contDiffAt).mul h1

theorem gReg_eq {g : E2 → ℝ} {x : E2} (hx : 1 / 2 ≤ ‖x‖) : gReg g x = g x := by
  simp [gReg, etaR2_eq_zero hx]

theorem gReg_eventually (g : E2 → ℝ) {x : E2} (hx : 1 / 2 < ‖x‖) : gReg g =ᶠ[𝓝 x] g := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (Set.mem_ofPred.2 hx)] with y hy
  exact gReg_eq hy.le

/-- The FvK cone regularized near the apex: `(1 - η_{1/4}) f_c`, globally `C²`. -/
def fcReg (C : FvKCone) : E2 → ℝ := gReg C.f

theorem contDiff_fcReg (C : FvKCone) : ContDiff ℝ 2 (fcReg C) := contDiff_gReg C.f_smooth

theorem fcReg_eventually (C : FvKCone) {x : E2} (hx : 1 / 2 < ‖x‖) : fcReg C =ᶠ[𝓝 x] C.f :=
  gReg_eventually C.f hx

end ClampedCone
