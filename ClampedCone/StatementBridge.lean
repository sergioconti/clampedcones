/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Statement
import ClampedCone.Upper.Sharp
import ClampedCone.Lobe.NonNeutralPlate
import ClampedCone.Sobolev.Lower
import ClampedCone.ThreeD.Lower
/-!
# Bridge between `ClampedCone.Statement` and the library

The public definitions of `ClampedConeStatement` are copies of the internal ones of `ClampedCone`
(the same bodies, so they agree definitionally), with three exceptions handled here:

* the cones are given by functions and hypotheses instead of the structures `FvKCone`, `NLCone`
  (`toFvKCone`, `toNLCone`);
* non-flatness is stated as "some second partial derivative is nonzero at some `x ≠ 0`" instead
  of `¬ IsFlat` ("`|D²f_c|² = 0` on `ℝ² ∖ {0}`" is false); `not_isFlat_fvk`, `not_isFlat_nl`;
* the 3D slab and cylinders are written with `horiz z = (z₀, z₁)` instead of
  `Sobolev.projInit` and `Sobolev.cylinder` (`horiz_eq`, `slab_eq`, `cyl_eq`, `energy3_eq`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Metric Set
open scoped ENNReal ContDiff

noncomputable section

namespace ClampedConeStatement

/-- The FvK cone of the library built from functions and hypotheses. -/
def toFvKCone (f_c : E2 → ℝ) (w_c : Fin 2 → E2 → ℝ) (hf : ContDiffOn ℝ 2 f_c {0}ᶜ)
    (hw : ∀ j, ContDiffOn ℝ 1 (w_c j) {0}ᶜ) (hfh : IsOneHomogeneous f_c)
    (hwh : ∀ j, IsOneHomogeneous (w_c j))
    (hs : ∀ x : E2, x ≠ 0 → ∀ i j, strain w_c f_c i j x = 0) : ClampedCone.FvKCone :=
  ⟨f_c, w_c, hf, hw, hfh, hwh, hs⟩

/-- The plate cone of the library built from functions and hypotheses. -/
def toNLCone (u_c : Fin 3 → E2 → ℝ) (hs : ∀ α, ContDiffOn ℝ 2 (u_c α) {0}ᶜ)
    (hh : ∀ α, IsOneHomogeneous (u_c α))
    (hi : ∀ x : E2, x ≠ 0 → ∀ i j : Fin 2,
      ∑ α, pd i (u_c α) x * pd j (u_c α) x = if i = j then 1 else 0) : ClampedCone.NLCone :=
  ⟨u_c, hs, hh, hi⟩

/-- A nonzero second partial derivative makes `|D²g|²` nonzero. -/
theorem hessSq_ne_zero {g : E2 → ℝ} {x : E2} {i j : Fin 2} (h : pd i (pd j g) x ≠ 0) :
    ClampedCone.hessSq g x ≠ 0 := by
  intro h0
  unfold ClampedCone.hessSq at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 h0 i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h1 j
    (Finset.mem_univ _)
  exact h (pow_eq_zero_iff two_ne_zero |>.1 h2)

theorem not_isFlat_fvk (C : ClampedCone.FvKCone)
    (h : ∃ x : E2, x ≠ 0 ∧ ∃ i j, pd i (pd j C.f) x ≠ 0) : ¬ C.IsFlat := by
  obtain ⟨x, hx, i, j, hne⟩ := h
  exact fun hC => hessSq_ne_zero hne (hC x hx)

theorem not_isFlat_nl (C : ClampedCone.NLCone)
    (h : ∃ x : E2, x ≠ 0 ∧ ∃ α i j, pd i (pd j (C.y α)) x ≠ 0) : ¬ C.IsFlat := by
  obtain ⟨x, hx, α, i, j, hne⟩ := h
  exact fun hC => hessSq_ne_zero hne (hC x hx α)

theorem horiz_eq (z : E3) : horiz z = Sobolev.projInit z := by
  ext j; fin_cases j <;> rfl

theorem slab_eq (h : ℝ) : slab h = ClampedCone.slab h := by
  ext z; simp [slab, ClampedCone.slab, Sobolev.cylinder]

theorem cyl_eq (R h : ℝ) : cyl R h = ClampedCone.cylB R h := by
  ext z; simp only [cyl, ClampedCone.cylB, Sobolev.cylinder, horiz_eq]; rfl

theorem energy3_eq (h : ℝ) (Dy : Fin 3 → Fin 3 → E3 → ℝ) :
    energy3 h Dy = ClampedCone.energy3 h Dy := by
  unfold energy3 ClampedCone.energy3
  rw [cyl_eq]
  rfl

theorem cone3_eq (u_c : Fin 3 → E2 → ℝ) (hs : ∀ α, ContDiffOn ℝ 2 (u_c α) {0}ᶜ)
    (hh : ∀ α, IsOneHomogeneous (u_c α))
    (hi : ∀ x : E2, x ≠ 0 → ∀ i j : Fin 2,
      ∑ α, pd i (u_c α) x * pd j (u_c α) x = if i = j then 1 else 0) (α : Fin 3) (z : E3) :
    cone3 u_c α z = ClampedCone.cone3 (toNLCone u_c hs hh hi) α z := by
  unfold cone3
  rw [horiz_eq]
  rfl

end ClampedConeStatement
