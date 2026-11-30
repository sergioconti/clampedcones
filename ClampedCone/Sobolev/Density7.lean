/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Sobolev.Density6
/-!
# Density argument ([CC] §2.3), part 7: FvK near the cone

The FvK analogues of `plate_ext_ae` and `plate_close` (`fvk_ext_ae`, `fvk_close`). The Young
inequality for the FvK integrand is `fvk_young_pt4` (`Density10`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone.Density

open DeGiorgi Sobolev

/-- The weak derivatives of a glued Sobolev pair are those of the cone on `{|x| > 1}`. -/
theorem fvk_ext_ae (C : FvKCone) {w : Fin 2 → E2 → ℝ} {Gw : Fin 2 → Fin 2 → E2 → ℝ}
    {f : E2 → ℝ} {Gf : Fin 2 → E2 → ℝ} {Hf : Fin 2 → Fin 2 → E2 → ℝ}
    (grad_w : ∀ i j, HasWeakPartialDeriv j (Gw i j) (w i) univ)
    (hess_f : HasWeakHessian Gf Hf f univ)
    (hloc : ∀ K : Set E2, IsCompact K → (∀ i, MemLp (w i) 2 (volume.restrict K)) ∧
      (∀ i j, MemLp (Gw i j) 2 (volume.restrict K)) ∧ MemLp f 2 (volume.restrict K) ∧
      (∀ i, MemLp (Gf i) 2 (volume.restrict K)) ∧ ∀ i j, MemLp (Hf i j) 2 (volume.restrict K))
    (heqw : ∀ i, ∀ᵐ x : E2, 1 ≤ ‖x‖ → w i x = C.w i x)
    (heqf : ∀ᵐ x : E2, 1 ≤ ‖x‖ → f x = C.f x) :
    ∀ᵐ x : E2, 1 < ‖x‖ → (∀ i j, Gw i j x = pd j (gReg (C.w i)) x) ∧
      (∀ i, Gf i x = pd i (gReg C.f) x) ∧ ∀ i j, Hf i j x = pd j (pd i (gReg C.f)) x := by
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hft : ContDiff ℝ 2 (gReg C.f) := contDiff_gReg C.f_smooth
  have hf : ∀ᵐ x : E2, 1 < ‖x‖ → f x = gReg C.f x := by
    filter_upwards [heqf] with x hx h1
    rw [hx h1.le, (gReg_eventually _ (by linarith : 1 / 2 < ‖x‖)).eq_of_nhds]
  have hw : ∀ i, ∀ᵐ x : E2, 1 < ‖x‖ → w i x = gReg (C.w i) x := fun i => by
    filter_upwards [heqw i] with x hx h1
    rw [hx h1.le, (gReg_eventually _ (by linarith : 1 / 2 < ‖x‖)).eq_of_nhds]
  have hGw : ∀ i j, ∀ᵐ x : E2, 1 < ‖x‖ → Gw i j x = pd j (gReg (C.w i)) x := fun i j =>
    ae_weak_eq_pd (grad_w i j)
      (locallyIntegrable_of_forall_isCompact_memLp h12 fun K hK => (hloc K hK).2.1 i j)
      (contDiff_gReg (C.w_smooth i)) (hw i)
  have hGf : ∀ i, ∀ᵐ x : E2, 1 < ‖x‖ → Gf i x = pd i (gReg C.f) x := fun i =>
    ae_weak_eq_pd (hess_f.1 i)
      (locallyIntegrable_of_forall_isCompact_memLp h12 fun K hK => (hloc K hK).2.2.2.1 i)
      (hft.of_le (by norm_num)) hf
  have hHf : ∀ i j, ∀ᵐ x : E2, 1 < ‖x‖ → Hf i j x = pd j (pd i (gReg C.f)) x := fun i j =>
    ae_weak_eq_pd (hess_f.2 i j)
      (locallyIntegrable_of_forall_isCompact_memLp h12 fun K hK => (hloc K hK).2.2.2.2 i j)
      (contDiff_one_pd hft i) (hGf i)
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hGw i), ae_all_iff.2 hGf,
    ae_all_iff.2 fun i => ae_all_iff.2 (hHf i)] with x h1 h2 h3 hx
  exact ⟨fun i j => h1 i j hx, fun i => h2 i hx, fun i j => h3 i j hx⟩

/-- The mollified pair is `ε²`-close to the cone on `{1 + ε ≤ |x| ≤ 2}`. -/
theorem fvk_close (C : FvKCone) {w : Fin 2 → E2 → ℝ} {f : E2 → ℝ}
    (heqw : ∀ i, ∀ᵐ x : E2, 1 ≤ ‖x‖ → w i x = C.w i x)
    (heqf : ∀ᵐ x : E2, 1 ≤ ‖x‖ → f x = C.f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : E2, 1 + ε ≤ ‖x‖ → ‖x‖ ≤ 2 →
      (∀ j, |mol n (w j) x - C.w j x| ≤ 1 * ε ^ 2 ∧
        ∀ i, |pd i (mol n (w j)) x - pd i (C.w j) x| ≤ 1 * ε ^ 2) ∧
      |mol n f x - C.f x| ≤ 1 * ε ^ 2 ∧ (∀ i, |pd i (mol n f) x - pd i C.f x| ≤ 1 * ε ^ 2) ∧
      ∀ i j, |pd i (pd j (mol n f)) x - pd i (pd j C.f) x| ≤ 1 * ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hwt : ∀ j, ContDiff ℝ 1 (gReg (C.w j)) := fun j => contDiff_gReg (C.w_smooth j)
  have hft : ContDiff ℝ 2 (gReg C.f) := contDiff_gReg C.f_smooth
  have w0 := fun j => eventually_abs_mol_sub_le (hwt j).continuous hε2
  have w1 := fun j i => eventually_abs_mol_sub_le (continuous_pd_of_C1 (hwt j) i) hε2
  have f0 := eventually_abs_mol_sub_le hft.continuous hε2
  have f1 := fun i => eventually_abs_mol_sub_le
    (continuous_pd_of_C1 (hft.of_le (by norm_num)) i) hε2
  have f2 := fun i j => eventually_abs_mol_sub_le
    (continuous_pd_of_C1 (contDiff_one_pd hft j) i) hε2
  filter_upwards [eventually_rad_lt hε, eventually_all.2 w0,
    eventually_all.2 fun j => eventually_all.2 (w1 j), f0, eventually_all.2 f1,
    eventually_all.2 fun i => eventually_all.2 (f2 i)]
    with n hn W0 W1 F0 F1 F2 x hx1 hx2
  have hx' : 1 + rad n < ‖x‖ := by linarith
  have haew : ∀ j, ∀ᵐ y : E2, 1 ≤ ‖y‖ → w j y = gReg (C.w j) y := fun j => by
    filter_upwards [heqw j] with y hy h1
    rw [hy h1, (gReg_eventually _ (by linarith : 1 / 2 < ‖y‖)).eq_of_nhds]
  have haef : ∀ᵐ y : E2, 1 ≤ ‖y‖ → f y = gReg C.f y := by
    filter_upwards [heqf] with y hy h1
    rw [hy h1, (gReg_eventually _ (by linarith : 1 / 2 < ‖y‖)).eq_of_nhds]
  have hevw := fun j => mol_eventuallyEq (haew j) n hx'
  have hevf := mol_eventuallyEq haef n hx'
  have hyw : ∀ j, gReg (C.w j) =ᶠ[𝓝 x] C.w j := fun j => gReg_eventually _ (by linarith)
  have hyf : gReg C.f =ᶠ[𝓝 x] C.f := gReg_eventually _ (by linarith)
  have d1 : ∀ i, pd i (mol n (gReg C.f)) = mol n (pd i (gReg C.f)) := fun i =>
    pd_mol (hft.of_le (by norm_num)) n i
  refine ⟨fun j => ⟨?_, fun i => ?_⟩, ?_, fun i => ?_, fun i j => ?_⟩
  · rw [(hevw j).eq_of_nhds, ← (hyw j).eq_of_nhds, one_mul]; exact W0 j x hx2
  · rw [pd_congr (hevw j), ← pd_congr (hyw j), pd_mol (hwt j), one_mul]; exact W1 j i x hx2
  · rw [hevf.eq_of_nhds, ← hyf.eq_of_nhds, one_mul]; exact F0 x hx2
  · rw [pd_congr hevf, ← pd_congr hyf, d1, one_mul]; exact F1 i x hx2
  · rw [pd_pd_congr hevf, ← pd_pd_congr hyf, d1 j, pd_mol (contDiff_one_pd hft j), one_mul]
    exact F2 i j x hx2

theorem single_le_sum2 {g : Fin 2 → Fin 2 → ℝ} (hg : ∀ a b, 0 ≤ g a b) (a b : Fin 2) :
    g a b ≤ ∑ a, ∑ b, g a b :=
  (Finset.single_le_sum (f := fun b => g a b) (fun b _ => hg a b) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, g a b)
      (fun a _ => Finset.sum_nonneg fun b _ => hg a b) (Finset.mem_univ a))

end ClampedCone.Density
