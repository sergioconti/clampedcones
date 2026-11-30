/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Upper.Sharp
import ClampedCone.Lobe.NonNeutralPlate
import ClampedCone.LowerBounds
import ClampedCone.Lobe.PlateLoop
import ClampedCone.Sobolev.Lower
import ClampedCone.ThreeD.Lower
import ClampedCone.StatementBridge
import ClampedCone.AllH
import ClampedCone.ThreeD.Upper
/-!
# Main statements

The self-contained statements of `ClampedCone.Statement` (which imports only Mathlib), proved as
`ClampedConeStatement.*_proof` from the library theorems via `ClampedCone.StatementBridge`:
* lower and upper bounds for all `h ∈ (0, 1]` (`AllH`: `fvk_lower_bound_all`,
  `nl_lower_bound_all`, `threeD_lower_bound_all`, their Sobolev versions, `fvk_upper_bound_all`,
  `nl_upper_bound_all`; `ThreeD/Upper`: `threeD_upper_bound`);
* [CC] Lemma 5.2: `nonNeutral_of_not_isFlat` (`Lobe/NonNeutralFvK`) and
  `NLCone.nonNeutral_of_not_isFlat`, `NLCone.exists_radialCurl` (`Lobe/NonNeutralPlate`,
  `Lobe/RadialCurl`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

/-! ### The self-contained statements of `ClampedCone.Statement` -/

namespace ClampedConeStatement

/-- [CC], Theorem 3.1, `C²` competitors (`ClampedCone.fvk_lower_bound_all`). -/
theorem fvkLowerBound_proof : FvKLowerBound := by
  intro f_c w_c hf hw hfh hwh hs hflat
  set C := toFvKCone f_c w_c hf hw hfh hwh hs
  obtain ⟨c, hc, H⟩ := ClampedCone.fvk_lower_bound_all C (not_isFlat_fvk C hflat)
  exact ⟨c, hc, fun h hh h1 w f hf2 hw1 hfe hwe => H h hh h1 w f ⟨hf2, hw1, hfe, hwe⟩⟩

/-- [CC], Theorem 3.1, Sobolev competitors (`ClampedCone.fvk_lower_bound_sobolev_all`). -/
theorem fvkLowerBoundSobolev_proof : FvKLowerBoundSobolev := by
  intro f_c w_c hf hw hfh hwh hs hflat
  set C := toFvKCone f_c w_c hf hw hfh hwh hs
  obtain ⟨c, hc, H⟩ := ClampedCone.fvk_lower_bound_sobolev_all C (not_isFlat_fvk C hflat)
  exact ⟨c, hc, fun h hh h1 w Gw f Gf Hf hGw hGf hHf hw2 hGw2 hf2 hGf2 hHf2 hwe hfe =>
    H h hh h1 w Gw f Gf Hf
      ⟨hGw, ⟨hGf, hHf⟩, fun K hK => ⟨fun i => hw2 i K hK, fun i j => hGw2 i j K hK, hf2 K hK,
        fun i => hGf2 i K hK, fun i j => hHf2 i j K hK⟩, hwe, hfe⟩⟩

/-- [CC], Remark 3.2 (`ClampedCone.fvk_upper_bound_all`). -/
theorem fvkUpperBound_proof : FvKUpperBound := by
  intro f_c w_c hf hw hfh hwh hs
  obtain ⟨P, K, H⟩ := ClampedCone.fvk_upper_bound_all (toFvKCone f_c w_c hf hw hfh hwh hs)
  refine ⟨P, K, fun h hh h1 => ?_⟩
  obtain ⟨w, f, hadm, hP, hE⟩ := H h hh h1
  exact ⟨w, f, hadm.f_smooth, hadm.w_smooth, hadm.f_eq, hadm.w_eq, hP, hE⟩

/-- [CC], Lemma 5.2(i) (`ClampedCone.nonNeutral_of_not_isFlat`). -/
theorem fvkNonNeutral_proof : FvKNonNeutral := by
  intro f_c w_c hf hw hfh hwh hs hflat
  set C := toFvKCone f_c w_c hf hw hfh hwh hs
  exact ClampedCone.nonNeutral_of_not_isFlat C (not_isFlat_fvk C hflat)

/-- [CC], Theorem 2.1, `C²` competitors (`ClampedCone.nl_lower_bound_all`). -/
theorem plateLowerBound_proof : PlateLowerBound := by
  intro u_c hs hh hi hflat
  set C := toNLCone u_c hs hh hi
  obtain ⟨c, hc, H⟩ := ClampedCone.nl_lower_bound_all C (not_isFlat_nl C hflat)
  exact ⟨c, hc, fun h hp h1 u hu hue => H h hp h1 u ⟨hu, hue⟩⟩

/-- [CC], Theorem 2.1, `W^{2,2}` competitors (`ClampedCone.nl_lower_bound_sobolev_all`). -/
theorem plateLowerBoundSobolev_proof : PlateLowerBoundSobolev := by
  intro u_c hs hh hi hflat
  set C := toNLCone u_c hs hh hi
  obtain ⟨c, hc, H⟩ := ClampedCone.nl_lower_bound_sobolev_all C (not_isFlat_nl C hflat)
  exact ⟨c, hc, fun h hp h1 u G Hs hG hH hu2 hG2 hH2 hue => H h hp h1 u G Hs
    ⟨fun α => ⟨hG α, hH α⟩, fun α K hK => ⟨hu2 α K hK, fun i => hG2 α i K hK,
      fun i j => hH2 α i j K hK⟩, hue⟩⟩

/-- [CC], Proposition 2.3, plates (`ClampedCone.nl_upper_bound_all`). -/
theorem plateUpperBound_proof : PlateUpperBound := by
  intro u_c hs hh hi
  obtain ⟨K, H⟩ := ClampedCone.nl_upper_bound_all (toNLCone u_c hs hh hi)
  refine ⟨K, fun h hp h1 => ?_⟩
  obtain ⟨u, hadm, hE⟩ := H h hp h1
  exact ⟨u, hadm.u_smooth, hadm.u_eq, hE⟩

/-- [CC], Lemma 5.2(ii) (`NLCone.nonNeutral_of_not_isFlat`,
`ClampedCone.NLCone.exists_radialCurl`). -/
theorem plateNonNeutral_proof : PlateNonNeutral := by
  intro u_c hs hh hi hflat
  set C := toNLCone u_c hs hh hi
  obtain ⟨b, hb, hbc, hL, hrad⟩ :=
    C.exists_radialCurl ((C.nonNeutral_of_not_isFlat (not_isFlat_nl C hflat)))
  exact ⟨b, hb, hbc, hL, hrad⟩

/-- [CC], Theorem 2.2 (`ClampedCone.threeD_lower_bound_all`). -/
theorem threeDLowerBound_proof : ThreeDLowerBound := by
  intro u_c hs hh hi hflat
  set C := toNLCone u_c hs hh hi
  obtain ⟨c, hc, H⟩ := ClampedCone.threeD_lower_bound_all C (not_isFlat_nl C hflat)
  refine ⟨c, hc, fun h hp h1 y Dy hD hy hDy hye => ?_⟩
  rw [energy3_eq]
  refine H h hp h1 y Dy ⟨?_, fun α => ⟨?_, fun i => ?_⟩, fun α => ?_⟩
  · rw [← slab_eq]; exact hD
  · rw [← cyl_eq]; exact hy α
  · rw [← cyl_eq]; exact hDy α i
  · filter_upwards [hye α] with z hz hzs hz1
    rw [hz (by rwa [slab_eq]) (by rwa [horiz_eq]), cone3_eq u_c hs hh hi]

/-- [CC], Proposition 2.3, three dimensions (`ClampedCone.threeD_upper_bound`). -/
theorem threeDUpperBound_proof : ThreeDUpperBound := by
  intro u_c hs hh hi
  obtain ⟨K, H⟩ := ClampedCone.threeD_upper_bound (toNLCone u_c hs hh hi)
  refine ⟨K, fun h hp h1 => ?_⟩
  obtain ⟨y, Dy, hadm, hE⟩ := H h hp h1
  refine ⟨y, Dy, fun α i => ?_, fun α => ?_, fun α i => ?_, fun α => ?_, ?_⟩
  · rw [slab_eq]; exact hadm.grad α i
  · rw [cyl_eq]; exact (hadm.memLp α).1
  · rw [cyl_eq]; exact (hadm.memLp α).2 i
  · filter_upwards [hadm.eq_cone α] with z hz hzs hz1
    rw [hz (by rwa [← slab_eq]) (by rwa [← horiz_eq]), cone3_eq u_c hs hh hi]
  · rw [energy3_eq]; exact hE

end ClampedConeStatement

-- Axiom check: only `propext`, `Classical.choice` and `Quot.sound` may appear (no `sorryAx`).
#print axioms ClampedCone.fvk_lower_bound_all
#print axioms ClampedCone.fvk_lower_bound_sobolev_all
#print axioms ClampedCone.nl_lower_bound_all
#print axioms ClampedCone.nl_lower_bound_sobolev_all
#print axioms ClampedCone.threeD_lower_bound_all
#print axioms ClampedCone.fvk_upper_bound_all
#print axioms ClampedCone.nl_upper_bound_all
#print axioms ClampedCone.threeD_upper_bound

-- The self-contained statements of `ClampedCone.Statement`:
#print axioms ClampedConeStatement.fvkLowerBound_proof
#print axioms ClampedConeStatement.fvkLowerBoundSobolev_proof
#print axioms ClampedConeStatement.fvkUpperBound_proof
#print axioms ClampedConeStatement.fvkNonNeutral_proof
#print axioms ClampedConeStatement.plateLowerBound_proof
#print axioms ClampedConeStatement.plateLowerBoundSobolev_proof
#print axioms ClampedConeStatement.plateUpperBound_proof
#print axioms ClampedConeStatement.plateNonNeutral_proof
#print axioms ClampedConeStatement.threeDLowerBound_proof
#print axioms ClampedConeStatement.threeDUpperBound_proof
