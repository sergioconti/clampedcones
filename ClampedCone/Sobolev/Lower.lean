/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Sobolev.GlueRescale
import ClampedCone.LowerBounds
import Sobolev.SecondOrder
import ClampedCone.Sobolev.Density10
/-!
# The lower bounds for Sobolev competitors (density)

The clamped classes of [CC] §2.1 and §3 in glued form ([CC] §2.3, no traces): the competitor is
in `W^{2,2}_loc(ℝ²)` (resp. `w ∈ W^{1,2}_loc`) and equals the cone a.e. on `{|x| ≥ 1}`. Weak
derivatives are those of `rigidity` (`DeGiorgi.HasWeakPartialDeriv`, `Sobolev.HasWeakHessian`:
`G i = ∂ᵢu`, `H i j = ∂ⱼ∂ᵢu`). The energies are computed from the weak derivatives. The proofs
reduce to the `C²` theorems by mollification, `glue_rescale`, and continuity of the energies
(`Density1`–`Density10`); the `C²` classes are special cases (`admissibleNW_of_admissibleN`,
`admissibleW_of_admissible`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

/-- Sobolev competitors for plates (glued form of the clamped conditions). -/
structure AdmissibleNW (C : NLCone) (u : Fin 3 → E2 → ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ)
    (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ) : Prop where
  hess : ∀ α, Sobolev.HasWeakHessian (G α) (H α) (u α) univ
  memLp : ∀ α, ∀ K : Set E2, IsCompact K → MemLp (u α) 2 (volume.restrict K) ∧
    (∀ i, MemLp (G α i) 2 (volume.restrict K)) ∧ ∀ i j, MemLp (H α i j) 2 (volume.restrict K)
  eq_cone : ∀ α, ∀ᵐ x : E2, 1 ≤ ‖x‖ → u α x = C.y α x

/-- The plate energy from the weak derivatives. -/
def energyNW (h : ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal (dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 +
    h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2)

/-- Sobolev competitors for FvK (glued form). `Gw i j = ∂ⱼ wᵢ`. -/
structure AdmissibleW (C : FvKCone) (w : Fin 2 → E2 → ℝ) (Gw : Fin 2 → Fin 2 → E2 → ℝ)
    (f : E2 → ℝ) (Gf : Fin 2 → E2 → ℝ) (Hf : Fin 2 → Fin 2 → E2 → ℝ) : Prop where
  grad_w : ∀ i j, DeGiorgi.HasWeakPartialDeriv j (Gw i j) (w i) univ
  hess_f : Sobolev.HasWeakHessian Gf Hf f univ
  memLp : ∀ K : Set E2, IsCompact K → (∀ i, MemLp (w i) 2 (volume.restrict K)) ∧
    (∀ i j, MemLp (Gw i j) 2 (volume.restrict K)) ∧ MemLp f 2 (volume.restrict K) ∧
    (∀ i, MemLp (Gf i) 2 (volume.restrict K)) ∧ ∀ i j, MemLp (Hf i j) 2 (volume.restrict K)
  eq_cone_w : ∀ i, ∀ᵐ x : E2, 1 ≤ ‖x‖ → w i x = C.w i x
  eq_cone_f : ∀ᵐ x : E2, 1 ≤ ‖x‖ → f x = C.f x

/-- The FvK energy from the weak derivatives, `e = sym ∇w + ½ ∇f ⊗ ∇f`. -/
def energyW (h : ℝ) (Gw : Fin 2 → Fin 2 → E2 → ℝ) (Gf : Fin 2 → E2 → ℝ)
    (Hf : Fin 2 → Fin 2 → E2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal
    (∑ i, ∑ j, ((Gw i j x + Gw j i x) / 2 + Gf i x * Gf j x / 2) ^ 2 +
      h ^ 2 * ∑ i, ∑ j, Hf i j x ^ 2)

/-- The `C²` class is contained in the Sobolev class, with the same energy. -/
theorem admissibleNW_of_admissibleN {C : NLCone} {u : Fin 3 → E2 → ℝ} (hu : AdmissibleN C u) :
    AdmissibleNW C u (fun α i => pd i (u α)) (fun α i j => pd j (pd i (u α))) ∧
      ∀ h, energyNW h (fun α i => pd i (u α)) (fun α i j => pd j (pd i (u α))) = energyN h u := by
  refine ⟨⟨fun α => Sobolev.hasWeakHessian_of_contDiff (hu.u_smooth α) isOpen_univ,
    fun α K hK => ⟨Sobolev.memLp_restrict_of_continuous (hu.u_smooth α).continuous hK,
      fun i => Sobolev.memLp_restrict_of_continuous
        (continuous_pd_of_C1 ((hu.u_smooth α).of_le (by norm_num)) i) hK,
      fun i j => Sobolev.memLp_restrict_of_continuous
        (continuous_pd_of_C1 (contDiff_one_pd (hu.u_smooth α) i) j) hK⟩,
    fun α => Eventually.of_forall fun x hx => hu.u_eq α x hx⟩, fun h => ?_⟩
  unfold energyNW energyN
  refine lintegral_congr fun x => ?_
  congr 3
  unfold hessSqU hessSq
  exact Finset.sum_congr rfl fun α _ => Finset.sum_comm

theorem admissibleW_of_admissible {C : FvKCone} {w : Fin 2 → E2 → ℝ} {f : E2 → ℝ}
    (hwf : Admissible C w f) :
    AdmissibleW C w (fun i j => pd j (w i)) f (fun i => pd i f) (fun i j => pd j (pd i f)) ∧
      ∀ h, energyW h (fun i j => pd j (w i)) (fun i => pd i f) (fun i j => pd j (pd i f)) =
        energy h w f := by
  have hf2 := hwf.f_smooth
  refine ⟨⟨fun i j => DeGiorgi.HasWeakPartialDeriv.of_contDiff isOpen_univ (hwf.w_smooth i),
    Sobolev.hasWeakHessian_of_contDiff hf2 isOpen_univ,
    fun K hK => ⟨fun i => Sobolev.memLp_restrict_of_continuous (hwf.w_smooth i).continuous hK,
      fun i j => Sobolev.memLp_restrict_of_continuous (continuous_pd_of_C1 (hwf.w_smooth i) j) hK,
      Sobolev.memLp_restrict_of_continuous hf2.continuous hK,
      fun i => Sobolev.memLp_restrict_of_continuous
        (continuous_pd_of_C1 (hf2.of_le (by norm_num)) i) hK,
      fun i j => Sobolev.memLp_restrict_of_continuous
        (continuous_pd_of_C1 (contDiff_one_pd hf2 i) j) hK⟩,
    fun i => Eventually.of_forall fun x hx => hwf.w_eq i x hx,
    Eventually.of_forall fun x hx => hwf.f_eq x hx⟩, fun h => ?_⟩
  unfold energyW energy strainSq strain hessSq
  refine lintegral_congr fun x => ?_
  congr 2
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · congr 1
    exact Finset.sum_comm

/-- **[CC], Theorem 2.1** for `W^{2,2}` competitors. -/
theorem nl_lower_bound_sobolev (C : NLCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ u G H, AdmissibleNW C u G H →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyNW h G H := by
  obtain ⟨c, hc, h₀, hh₀, hmain⟩ := Density.nl_lower_bound_sobolev_aux C hC
  exact ⟨c, hc, h₀, hh₀, fun h hh hhh u G H hadm =>
    hmain h hh hhh u G H hadm.hess hadm.memLp hadm.eq_cone⟩

/-- **[CC], Theorem 3.1** for Sobolev competitors (`Density10`). -/
theorem fvk_lower_bound_sobolev (C : FvKCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ w Gw f Gf Hf, AdmissibleW C w Gw f Gf Hf →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyW h Gw Gf Hf := by
  obtain ⟨c, hc, h₀, hh₀, hmain⟩ := Density.fvk_lower_bound_sobolev_aux C hC
  exact ⟨c, hc, h₀, hh₀, fun h hh hhh w Gw f Gf Hf hadm =>
    hmain h hh hhh w Gw f Gf Hf hadm.grad_w hadm.hess_f hadm.memLp hadm.eq_cone_w
      hadm.eq_cone_f⟩

end ClampedCone
