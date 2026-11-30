/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Sobolev.Density8
/-!
# Density argument ([CC] §2.3), part 9: convergence of the mollified FvK pair

`fvk_tendsto_S`: `∇(ρₙ ⋆ w) → Gw`, `∇(ρₙ ⋆ f) → Gf`, `D²(ρₙ ⋆ f) → Hf` in `L²(B₂)`. The
theorem for Sobolev competitors is in `Density10`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone.Density

open DeGiorgi Sobolev

theorem fvk_tendsto_S {w : Fin 2 → E2 → ℝ} {Gw : Fin 2 → Fin 2 → E2 → ℝ}
    {f : E2 → ℝ} {Gf : Fin 2 → E2 → ℝ} {Hf : Fin 2 → Fin 2 → E2 → ℝ}
    (grad_w : ∀ i j, HasWeakPartialDeriv j (Gw i j) (w i) univ)
    (hess_f : HasWeakHessian Gf Hf f univ)
    (hloc : ∀ K : Set E2, IsCompact K → (∀ i, MemLp (w i) 2 (volume.restrict K)) ∧
      (∀ i j, MemLp (Gw i j) 2 (volume.restrict K)) ∧ MemLp f 2 (volume.restrict K) ∧
      (∀ i, MemLp (Gf i) 2 (volume.restrict K)) ∧ ∀ i j, MemLp (Hf i j) 2 (volume.restrict K)) :
    Tendsto (fun n : ℕ => (∑ i, ∑ j, ∫⁻ x in closedBall (0 : E2) 2,
            ENNReal.ofReal ((pd j (mol n (w i)) x - Gw i j x) ^ 2)) +
          (∑ i, ∫⁻ x in closedBall (0 : E2) 2, ENNReal.ofReal ((pd i (mol n f) x - Gf i x) ^ 2)) +
          ∑ i, ∑ j, ∫⁻ x in closedBall (0 : E2) 2,
            ENNReal.ofReal ((pd j (pd i (mol n f)) x - Hf i j x) ^ 2)) atTop (𝓝 0) := by
  have e2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hK : IsCompact (closedBall (0 : E2) 2) := isCompact_closedBall _ _
  have hliw : ∀ i, LocallyIntegrable (w i) volume := fun i =>
    locallyIntegrable_of_forall_isCompact_memLp h12 fun K hK => (hloc K hK).1 i
  have hlif : LocallyIntegrable f volume :=
    locallyIntegrable_of_forall_isCompact_memLp h12 fun K hK => (hloc K hK).2.2.1
  have hcf : ∀ n, ContDiff ℝ 2 (mol n f) := fun n => (contDiff_mol hlif n).of_le (by simp)
  have hlocf : ∀ K : Set E2, IsCompact K → MemLp f (ENNReal.ofReal 2) (volume.restrict K) ∧
      (∀ i, MemLp (Gf i) (ENNReal.ofReal 2) (volume.restrict K)) ∧
      ∀ i j, MemLp (Hf i j) (ENNReal.ofReal 2) (volume.restrict K) := by
    rw [e2]; exact fun K hK => ⟨(hloc K hK).2.2.1, (hloc K hK).2.2.2.1, (hloc K hK).2.2.2.2⟩
  have t1 : ∀ i j, Tendsto (fun n : ℕ => ∫⁻ x in closedBall (0 : E2) 2,
      ENNReal.ofReal ((pd j (mol n (w i)) x - Gw i j x) ^ 2)) atTop (𝓝 0) := by
    intro i j
    have := tendsto_eLpNorm_mollify_sub_restrict (d := 2) (by norm_num : (1 : ℝ) ≤ 2)
      (F := Gw i j) (by rw [e2]; exact fun K hK => (hloc K hK).2.1 i j) hK
    rw [e2] at this
    have h' := tendsto_lintegral_sq (f := fun n x => mol n (Gw i j) x - Gw i j x)
      (fun n => ((contDiff_mol (locallyIntegrable_of_forall_isCompact_memLp h12
        fun K hK => (hloc K hK).2.1 i j) n).continuous.aestronglyMeasurable.sub
        ((hloc _ hK).2.1 i j).aestronglyMeasurable)) this
    refine h'.congr fun n => ?_
    simp only [pd_mol_weak (hliw i) (grad_w i j) n]
  have t2 : ∀ i, Tendsto (fun n : ℕ => ∫⁻ x in closedBall (0 : E2) 2,
      ENNReal.ofReal ((pd i (mol n f) x - Gf i x) ^ 2)) atTop (𝓝 0) := by
    intro i
    have := (hess_f.tendsto_mollify_restrict (by norm_num : (1 : ℝ) ≤ 2) hlocf hK).2.1 i
    rw [e2] at this
    refine tendsto_lintegral_sq (f := fun n x => pd i (mol n f) x - Gf i x) (fun n => ?_) this
    exact (continuous_pd_of_C1 ((hcf n).of_le (by norm_num)) i).aestronglyMeasurable.sub
      ((hloc _ hK).2.2.2.1 i).aestronglyMeasurable
  have t3 : ∀ i j, Tendsto (fun n : ℕ => ∫⁻ x in closedBall (0 : E2) 2,
      ENNReal.ofReal ((pd j (pd i (mol n f)) x - Hf i j x) ^ 2)) atTop (𝓝 0) := by
    intro i j
    have := (hess_f.tendsto_mollify_restrict (by norm_num : (1 : ℝ) ≤ 2) hlocf hK).2.2 i j
    rw [e2] at this
    refine tendsto_lintegral_sq (f := fun n x => pd j (pd i (mol n f)) x - Hf i j x)
      (fun n => ?_) this
    exact (continuous_pd_of_C1 (contDiff_one_pd (hcf n) i) j).aestronglyMeasurable.sub
      ((hloc _ hK).2.2.2.2 i j).aestronglyMeasurable
  have := ((tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ
    fun j _ => t1 i j).add (tendsto_finsetSum Finset.univ fun i _ => t2 i)).add
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => t3 i j)
  simpa using this

end ClampedCone.Density
