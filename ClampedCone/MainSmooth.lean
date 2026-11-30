/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Smooth.FvK
import ClampedCone.Smooth.ThreeD
import ClampedCone.Smooth.Annulus

/-!
# Proofs of the statements of `ClampedCone/StatementSmooth.lean`

The statements for smooth data are derived from the general ones of `ClampedCone/Statement.lean`
(proved in `ClampedCone/Main.lean`) in `ClampedCone/Smooth/`:

* `Smooth/Polar`: the cones `x ↦ |x| G(arg x)` built from the rims, their derivatives;
* `Smooth/Glue`: a competitor clamped on `∂B₁` glued to the cone is a Sobolev competitor;
* `Smooth/Common`: derivatives of components, distances to `O(2,3)` and `SO(3)`;
* `Smooth/Annulus`: [CC] Theorem A.1 (`plateAnnulusScaling_proof`, in that file) from `Annulus/`;
* `Smooth/Plate`, `Smooth/FvK`, `Smooth/ThreeD`: the lower bounds from the Sobolev lower bounds,
  the upper bounds from the upper bounds of `ClampedCone/Statement.lean` (resp. from
  `ClampedCone.threeD_upper_bound_y3H`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

namespace ClampedConeSmooth

/-- [CC], Theorem 2.1 and Proposition 2.3 (plates), smooth data. -/
theorem plateScaling_proof : PlateScaling := fun _ hΓ hper hS hsp hgc =>
  ⟨plate_lower hΓ hper hS hsp hgc, plate_upper hΓ hper hS hsp⟩

/-- [CC], Theorem 3.1 and Remark 3.2 (Föppl–von Kármán), smooth data. -/
theorem fvkScaling_proof : FvKScaling := fun _ _ hφ hφp hβp hβ hnl =>
  ⟨fvk_lower hφ hφp hβp hβ hnl, fvk_upper hφ hφp hβp hβ⟩

/-- [CC], Theorem 2.2 and Proposition 2.3 (three dimensions), smooth data. -/
theorem threeDScaling_proof : ThreeDScaling := fun _ hΓ hper hS hsp hgc =>
  ⟨threeD_lower hΓ hper hS hsp hgc, threeD_upper hΓ hper hS hsp⟩

end ClampedConeSmooth

-- Axiom check: only `propext`, `Classical.choice` and `Quot.sound` may appear (no `sorryAx`).
#print axioms ClampedConeSmooth.plateScaling_proof
#print axioms ClampedConeSmooth.fvkScaling_proof
#print axioms ClampedConeSmooth.threeDScaling_proof
#print axioms ClampedConeSmooth.plateAnnulusScaling_proof
