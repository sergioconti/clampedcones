/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.FvK.Lower
import ClampedCone.Plate.Lower
import ClampedCone.Lobe.Radial
import ClampedCone.Lobe.NonNeutralFvK
/-!
# [CC], Theorems 2.1 and 3.1 for every non-flat cone

The lower bounds for plates and FvK for every non-flat cone (`C²` competitors, `h` below a
threshold): `fvk_lower_bound_of_not_isFlat`, `nl_lower_bound_of_not_isFlat`, derived from
`fvk_lower_bound_lobe` (`FvK/Lower`), `nl_lower_bound_lobe` (`Plate/Lower`) and
`lobe_nonNeutral`, `lobeN_nonNeutral` (`Lobe/Radial`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

/-- **[CC], Theorem 3.1** for every non-flat cone: `I_h(w,f) ≥ c h² log(1/h)` for all
admissible `C²` pairs. -/
theorem fvk_lower_bound_of_not_isFlat (C : FvKCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ), Admissible C w f →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy h w f := by
  obtain ⟨b, hb, hbc, lam, hlam0, hlam⟩ := lobe_nonNeutral C (nonNeutral_of_not_isFlat C hC)
  exact fvk_lower_bound_lobe C hb hbc hlam0 hlam

/-- **[CC], Theorem 2.1**: for a non-flat plate cone, `E_h(u) ≥ c h² log(1/h)`. -/
theorem nl_lower_bound_of_not_isFlat (C : NLCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ u : Fin 3 → E2 → ℝ, AdmissibleN C u →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyN h u := by
  obtain ⟨b₀, hb₀, hb₀c, hrad, lam, hlam0, hlam⟩ :=
    lobeN_nonNeutral C (C.nonNeutral_of_not_isFlat hC)
  exact nl_lower_bound_lobe C hb₀ hb₀c hrad hlam0 hlam

end ClampedCone
