/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Basic.Calculus
/-!
# Radial weights

The weights `η_ρ(x) = χ(|x|/ρ)` of [CC] §5, with `χ = 1` on `[0,1]` and `χ = 0` on `[2,∞)`, written
as `η_ρ(x) = χ_W(|x|²/ρ²)` with `χ_W(s) = 1` for `s ≤ 1` and `0` for `s ≥ 4` (`chiW`; smooth at
`0`): `etaW = η_1` and `etaR k = η_{2^{-k}}`. The annuli and the properties used in [CC] §6, Step 2
are in `FvK/Annuli`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace ClampedCone

/-- The profile: `1` for `s ≤ 1`, `0` for `s ≥ 4`. -/
def chiW (s : ℝ) : ℝ := Real.smoothTransition ((4 - s) / 3)

/-- `η_1(x) = χ_W(|x|²)`: `1` on `B̄₁`, `0` off `B₂`. -/
def etaW (x : E2) : ℝ := chiW (‖x‖ ^ 2)

/-- `η_k(x) = η_1(2^k x)`. -/
def etaR (k : ℕ) (x : E2) : ℝ := etaW (((2 : ℝ) ^ k) • x)

theorem contDiff_chiW : ContDiff ℝ ∞ chiW :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem contDiff_etaW : ContDiff ℝ ∞ etaW := contDiff_chiW.comp (contDiff_norm_sq ℝ)

theorem chiW_eq_one {s : ℝ} (hs : s ≤ 1) : chiW s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem chiW_eq_zero {s : ℝ} (hs : 4 ≤ s) : chiW s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [div_le_iff₀ (by norm_num)]; linarith)

theorem hasCompactSupport_etaW : HasCompactSupport etaW :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E2) 2) fun x hx =>
    chiW_eq_zero (by simp at hx; nlinarith)

theorem contDiff_etaR (k : ℕ) : ContDiff ℝ ∞ (etaR k) := by
  exact contDiff_etaW.comp (contDiff_id.const_smul _)

theorem hasCompactSupport_etaR (k : ℕ) : HasCompactSupport (etaR k) := by
  exact hasCompactSupport_etaW.comp_smul (by positivity)

theorem etaR2_eq_one {x : E2} (hx : ‖x‖ ≤ 1 / 4) : etaR 2 x = 1 := by
  refine chiW_eq_one ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith [norm_nonneg x]

theorem etaR2_eq_zero {x : E2} (hx : 1 / 2 ≤ ‖x‖) : etaR 2 x = 0 := by
  refine chiW_eq_zero ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith [norm_nonneg x]

end ClampedCone
