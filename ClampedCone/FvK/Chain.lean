/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Mollifier
import ClampedCone.FvK.ChainReal
/-!
# The chain, as a statement about real numbers ([CC] §6, Step 6)

`chain_abstract`: `Λ k j` is the lobe functional on the `k`-th annulus along the chain `j ∈ J`;
its increments split into a part `Lo` which is small along each chain (refinement and membrane
terms) and a part `Gl` which is small only after averaging over the chains (created charge, and
for plates the Gauss-formula error). Instead of averaging `Λ k j` over `j` as in [CC], the proof
picks one chain on which the `Gl` terms are at most their average (`exists_le_avg`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

theorem chain_abstract {k₁ : ℕ} {J : Finset ℕ} (hJ : J.Nonempty) {lam B : ℝ} (hlam : 0 ≤ lam)
    (Λ Lo Gl : ℕ → ℕ → ℝ)
    (hstep : ∀ j ∈ J, ∀ k < k₁, Λ (k + 1) j - Λ k j = Lo k j + Gl k j)
    (htop : ∀ j ∈ J, 3 / 4 * lam ≤ Λ 0 j)
    (hLo : ∀ j ∈ J, ∑ k ∈ Finset.range k₁, |Lo k j| ≤ lam / 4)
    (hGl : ∑ j ∈ J, ∑ k ∈ Finset.range k₁, |Gl k j| ≤ J.card * (lam / 8))
    (hsq : ∀ j ∈ J, ∑ k ∈ Finset.range (k₁ + 1), Λ k j ^ 2 ≤ B) :
    9 / 64 * lam ^ 2 * (k₁ + 1) ≤ B := by
  have hc : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  obtain ⟨j, hj, hjle⟩ := exists_le_avg hJ (fun j => ∑ k ∈ Finset.range k₁, |Gl k j|) hGl
  rw [mul_div_cancel_left₀ _ hc.ne'] at hjle
  have hlow := chain_lower (k₁ := k₁) (lam := lam) (fun k => Λ k j)
    (fun k => |Lo k j| + |Gl k j|)
    (fun k hk => by
      rw [hstep j hj k hk]; exact abs_add_le _ _)
    (by linarith [htop j hj])
    (by rw [Finset.sum_add_distrib]; linarith [hLo j hj])
  have := sum_sq_ge hlam (fun k => Λ k j) hlow
  have hB := hsq j hj
  nlinarith

end ClampedCone
