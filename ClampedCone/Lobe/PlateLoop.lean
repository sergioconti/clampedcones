/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.GaussTools
/-!
# The gradient loop of the plate cone

`θ ↦ Dy_c(e^{iθ})` (`yLoop`), its derivative, and the loop of normals `NP (yLoop C θ) =
normalLoop C θ`, of unit length.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace ClampedCone

theorem hasDerivAt_gradU_circ {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) (b : E6 → E6)
    (r θ : ℝ) :
    ∃ V : E6, HasDerivAt (fun θ => gradU U (r • circ θ)) V θ ∧
      ⟪b (gradU U (r • circ θ)), V⟫ = r * (cos θ * bDotN b U 1 (r • circ θ) -
        sin θ * bDotN b U 0 (r • circ θ)) := by
  have h := (hasFDerivAt_gradU hU (r • circ θ)).comp_hasDerivAt θ (hasDerivAt_r_circ r θ)
  refine ⟨_, h, ?_⟩
  have hl : ∀ ι : Idx, fderiv ℝ (pd ι.1 (U ι.2)) (r • circ θ)
      (r • (-sin θ • ev 0 + cos θ • ev 1)) =
      r * (-sin θ * d2U U 0 ι (r • circ θ) + cos θ * d2U U 1 ι (r • circ θ)) :=
    fun ι => by simp only [map_smul, map_add, smul_eq_mul, d2U, pd]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    inner_sum, inner_smul_right, hl]
  simp only [bDotN, bc6, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]
  ring

/-- The loop `θ ↦ Dy_c(e^{iθ})`. -/
def yLoop (C : NLCone) (θ : ℝ) : E6 := gradU C.y (circ θ)

theorem yLoop_eq (C : NLCone) : yLoop C = fun θ => gradU C.yR (circ θ) := by
  funext θ; ext ι
  simp only [yLoop, gradU, PiLp.toLp_apply]
  exact (pd_congr (gReg_eventually (C.y ι.2) (by rw [norm_circ]; norm_num)) ι.1).symm

theorem hasDerivAt_yLoop (C : NLCone) (θ : ℝ) :
    ∃ V : E6, HasDerivAt (yLoop C) V θ := by
  have hc := hasDerivAt_r_circ 1 θ
  simp only [one_smul] at hc
  rw [yLoop_eq]
  exact ⟨_, (hasFDerivAt_gradU (fun α => C.contDiff_yR α) (circ θ)).comp_hasDerivAt θ hc⟩

theorem NP_yLoop (C : NLCone) (θ : ℝ) : NP (yLoop C θ) = normalLoop C θ := rfl

theorem normSq_normalLoop (C : NLCone) (θ : ℝ) : ‖normalLoop C θ‖ ^ 2 = 1 := by
  rw [← C.nrm_eq, ← real_inner_self_eq_norm_sq, NLCone.nrm, inner_cross3_cross3]
  obtain ⟨h1, h2, h3⟩ := C.frame θ
  rw [h1, h3, real_inner_comm (C.Gam θ) (C.Tan θ), h2]; ring

end ClampedCone
