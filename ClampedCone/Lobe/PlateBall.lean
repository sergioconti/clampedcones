/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Lobe.Plate
/-!
# The lobe functional for plates on a ball of gradients ([CC] Lemma 5.1(iii),(iv))

The field `bP b₀` is not bounded on `ℝ⁶`; [CC] Lemma 5.1 uses bounds on a closed convex set `K`
containing the gradients. Here `K` is a closed ball of radius `R` (in [CC] §7, `R² = 5`):
`sq_lobeN_le_K`, `abs_lobeN_sub_le_K`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace ClampedCone

/-- A cutoff of `b` outside a ball: `b' ∈ C¹_c`, `b' = b` on `B̄_R`. -/
theorem exists_cutoff_field {b : E6 → E6} (hb : ContDiff ℝ 1 b) (R : ℝ) :
    ∃ b' : E6 → E6, ContDiff ℝ 1 b' ∧ HasCompactSupport b' ∧ ∀ p, ‖p‖ ≤ R → b' p = b p := by
  let φ : ContDiffBump (0 : E6) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨fun p => φ p • b p, φ.contDiff.smul hb, φ.hasCompactSupport.smul_right, fun p hp => ?_⟩
  have h1 : φ p = 1 := φ.one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right]
    have : φ.rIn = |R| + 1 := rfl
    rw [this]; linarith [le_abs_self R])
  simp [h1]

theorem abs_e6_apply_le (v : E6) (ι : Idx) : |v ι| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v ι
  rwa [Real.norm_eq_abs] at this

/-- Bounds on `b'` and its partial derivatives for `b' ∈ C¹_c`. -/
theorem exists_bounds_field {b : E6 → E6} (hb : ContDiff ℝ 1 b) (hbc : HasCompactSupport b) :
    ∃ B B' : ℝ, (∀ ι p, |bc6 b ι p| ≤ B) ∧ ∀ κ ι p, |pd6 κ (bc6 b ι) p| ≤ B' := by
  obtain ⟨B, hB⟩ := hb.continuous.bounded_above_of_compact_support hbc
  obtain ⟨B', hB'⟩ := (hb.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hbc.fderiv (𝕜 := ℝ))
  refine ⟨B, B', fun ι p => (abs_e6_apply_le _ ι).trans (hB p), fun κ ι p => ?_⟩
  have hd := (hb.differentiable one_ne_zero) p
  have e : pd6 κ (bc6 b ι) p = fderiv ℝ b p (EuclideanSpace.single κ 1) ι := by
    unfold pd6
    have h := (EuclideanSpace.proj ι : E6 →L[ℝ] ℝ).hasFDerivAt.comp p hd.hasFDerivAt
    rw [show bc6 b ι = (EuclideanSpace.proj ι : E6 →L[ℝ] ℝ) ∘ b from rfl, h.fderiv]
    rfl
  rw [e]
  refine (abs_e6_apply_le _ ι).trans (((fderiv ℝ b p).le_opNorm _).trans ?_)
  simp only [PiLp.norm_single, norm_one, mul_one]
  exact hB' p

/-- [CC] Lemma 5.1(iii) on `K`: if `|∇η| ≤ L`, `∇η = 0` off `T`, and `|DU| ≤ R` on `T`, then
`Λ_η(U)² ≤ C_b L² |T| ∫_T |D²U|²`. -/
theorem sq_lobeN_le_K {b : E6 → E6} (hb : ContDiff ℝ 1 b) (R : ℝ) : ∃ Cb, 0 ≤ Cb ∧
    ∀ {η : E2 → ℝ} {L : ℝ} {T : Set E2} {U : Fin 3 → E2 → ℝ}, (∀ i x, |pd i η x| ≤ L) →
      IsCompact T → (∀ i x, x ∉ T → pd i η x = 0) → (∀ α, ContDiff ℝ 2 (U α)) →
      (∀ x ∈ T, ‖gradU U x‖ ≤ R) →
      lobeN b η U ^ 2 ≤ Cb * L ^ 2 * volume.real T * ∫ x in T, hessSqU U x := by
  obtain ⟨b', hb', hb'c, hbb⟩ := exists_cutoff_field hb R
  obtain ⟨B, -, hB, -⟩ := exists_bounds_field hb' hb'c
  refine ⟨12 * B ^ 2, by positivity, fun {η L T U} hL hT hηT hU hUR => ?_⟩
  have heq : lobeN b η U = lobeN b' η U := by
    unfold lobeN
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ T
    · simp only [bDotN, bc6, hbb _ (hUR x hx)]
    · simp [hηT 0 x hx, hηT 1 x hx]
  rw [heq]
  exact sq_lobeN_le hB hL hT hηT hU

/-- [CC] Lemma 5.1(iv) on `K`: if `|DU|, |DV| ≤ R` where `∇η ≠ 0`, then
`|Λ_η(U) - Λ_η(V)| ≤ C ∫ |∇η| |D(U-V)| (|D²U| + |D²V|)`. -/
theorem abs_lobeN_sub_le_K {b : E6 → E6} (hb : ContDiff ℝ 2 b) (R : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ {η : E2 → ℝ} {U V : Fin 3 → E2 → ℝ}, ContDiff ℝ 2 η → HasCompactSupport η →
      (∀ α, ContDiff ℝ 2 (U α)) → (∀ α, ContDiff ℝ 2 (V α)) →
      (∀ x, (pd 0 η x ≠ 0 ∨ pd 1 η x ≠ 0) → ‖gradU U x‖ ≤ R ∧ ‖gradU V x‖ ≤ R) →
      |lobeN b η U - lobeN b η V| ≤
        C * ∫ x, nGrad η x * nGradU (fun α y => U α y - V α y) x * (nHessU U x + nHessU V x) := by
  obtain ⟨b', hb', hb'c, hbb⟩ := exists_cutoff_field (hb.of_le (by norm_num)) R
  obtain ⟨B, B', hB, hB'⟩ := exists_bounds_field hb' hb'c
  have hB'0 : 0 ≤ B' := le_trans (abs_nonneg _) (hB' 0 0 0)
  refine ⟨2 * B', by positivity, fun {η U V} hη hηc hU hV hUV => ?_⟩
  have heq : ∀ W : Fin 3 → E2 → ℝ, (∀ x, (pd 0 η x ≠ 0 ∨ pd 1 η x ≠ 0) → ‖gradU W x‖ ≤ R) →
      lobeN b η W = lobeN b' η W := fun W hW => by
    unfold lobeN
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : pd 0 η x ≠ 0 ∨ pd 1 η x ≠ 0
    · simp only [bDotN, bc6, hbb _ (hW x hx)]
    · push Not at hx
      simp [hx.1, hx.2]
  rw [heq U fun x hx => (hUV x hx).1, heq V fun x hx => (hUV x hx).2]
  exact abs_lobeN_sub_le hb' hB hB' hη hηc hU hV

end ClampedCone
