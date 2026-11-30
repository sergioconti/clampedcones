/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Sobolev.Density7
/-!
# Density argument ([CC] §2.3), part 8: FvK energies on `B_{1+ε}`

The FvK integrand `fvkInt` and `fvk_J_le`, the FvK analogue of `plate_J_le`. The analogue of
`plate_young_integral` is `fvk_young_integral4` (`Density10`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone.Density

/-- The FvK integrand of `(Gw, Gf, Hf)`. -/
def fvkInt (h : ℝ) (Gw : Fin 2 → Fin 2 → E2 → ℝ) (Gf : Fin 2 → E2 → ℝ)
    (Hf : Fin 2 → Fin 2 → E2 → ℝ) (x : E2) : ℝ :=
  ∑ i, ∑ j, ((Gw i j x + Gw j i x) / 2 + Gf i x * Gf j x / 2) ^ 2 +
    h ^ 2 * ∑ i, ∑ j, Hf i j x ^ 2

theorem ofReal_sum_sq1 (g : Fin 2 → ℝ) :
    ENNReal.ofReal (∑ i, g i ^ 2) = ∑ i, ENNReal.ofReal (g i ^ 2) :=
  ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _

theorem ofReal_sum_sq2 (g : Fin 2 → Fin 2 → ℝ) :
    ENNReal.ofReal (∑ i, ∑ j, g i j ^ 2) = ∑ i, ∑ j, ENNReal.ofReal (g i j ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ => ofReal_sum_sq1 _

/-- The FvK energy of `(Gw, Gf, Hf)` on `B_{1+ε}`. -/
theorem fvk_J_le (C : FvKCone) {Kc : ℝ}
    (hKc : ∀ x ∈ annR, |C.f x| ≤ Kc ∧ (∀ a, |pd a C.f x| ≤ Kc) ∧
      (∀ a b, |pd a (pd b C.f) x| ≤ Kc) ∧ (∀ c, |C.w c x| ≤ Kc) ∧ (∀ a c, |pd a (C.w c) x| ≤ Kc))
    {Gw : Fin 2 → Fin 2 → E2 → ℝ} {Gf : Fin 2 → E2 → ℝ} {Hf : Fin 2 → Fin 2 → E2 → ℝ}
    (hext : ∀ᵐ x : E2, 1 < ‖x‖ → (∀ i j, Gw i j x = pd j (gReg (C.w i)) x) ∧
      (∀ i, Gf i x = pd i (gReg C.f) x) ∧ ∀ i j, Hf i j x = pd j (pd i (gReg C.f)) x)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (h : ℝ) :
    ∫⁻ x in ball (0 : E2) (1 + ε), ENNReal.ofReal (fvkInt h Gw Gf Hf x) ≤
      (∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal (fvkInt h Gw Gf Hf x)) +
      ENNReal.ofReal (12 * π * Kc ^ 2 * h ^ 2 * ε) := by
  set Φ : E2 → ℝ≥0∞ := fun x => ENNReal.ofReal (fvkInt h Gw Gf Hf x)
  set s := ball (0 : E2) (1 + ε) \ ball (0 : E2) 1
  have hs : MeasurableSet s := measurableSet_ball.diff measurableSet_ball
  have hsplit : ∫⁻ x in ball (0 : E2) (1 + ε), Φ x ≤
      (∫⁻ x in ball (0 : E2) 1, Φ x) + ∫⁻ x in s, Φ x := by
    calc _ = ∫⁻ x in ball (0 : E2) 1 ∪ s, Φ x := by
          rw [union_sdiff_cancel (ball_subset_ball (by linarith))]
      _ ≤ _ := lintegral_union_le _ _ _
  have hsph : ∀ᵐ x : E2, x ∉ sphere (0 : E2) 1 :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume (0 : E2) 1)
  have hbd : ∀ᵐ x ∂(volume.restrict s), Φ x ≤ ENNReal.ofReal (4 * Kc ^ 2 * h ^ 2) := by
    refine (ae_restrict_iff' hs).2 ?_
    filter_upwards [hext, hsph] with x hx hxs hxm
    simp only [s, Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hxm
    have hx1 : 1 < ‖x‖ := lt_of_le_of_ne hxm.2 (fun h => hxs (by simp [h]))
    have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx1; linarith
    obtain ⟨e1, e2, e3⟩ := hx hx1
    have hyw : ∀ j, gReg (C.w j) =ᶠ[𝓝 x] C.w j := fun j => gReg_eventually _ (by linarith)
    have hyf : gReg C.f =ᶠ[𝓝 x] C.f := gReg_eventually _ (by linarith)
    have hstr : ∑ i, ∑ j, ((Gw i j x + Gw j i x) / 2 + Gf i x * Gf j x / 2) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have := C.strain_free x hx0 i j
      simp only [strain] at this
      rw [e1, e1, e2, e2, pd_congr (hyw i), pd_congr (hyw j), pd_congr hyf, pd_congr hyf,
        add_comm (pd j (C.w i) x), this]
      simp
    have hH : ∑ i, ∑ j, Hf i j x ^ 2 ≤ 4 * Kc ^ 2 := by
      calc ∑ i, ∑ j, Hf i j x ^ 2 ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, Kc ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [e3 i j, pd_pd_congr hyf]
              exact sq_le_of_abs_le' ((hKc x ⟨hx1.le, by linarith⟩).2.2.1 j i)
        _ = 4 * Kc ^ 2 := by simp; ring
    simp only [Φ, fvkInt, hstr, zero_add]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg h]
  have hann : ∫⁻ x in s, Φ x ≤ ENNReal.ofReal (12 * π * Kc ^ 2 * h ^ 2 * ε) := by
    calc ∫⁻ x in s, Φ x ≤ ∫⁻ _x in s, ENNReal.ofReal (4 * Kc ^ 2 * h ^ 2) := lintegral_mono_ae hbd
      _ = ENNReal.ofReal (4 * Kc ^ 2 * h ^ 2) * ENNReal.ofReal (π * ((1 + ε) ^ 2 - 1 ^ 2)) := by
          rw [setLIntegral_const, volume_ball_diff zero_le_one (by linarith)]
      _ ≤ ENNReal.ofReal (4 * Kc ^ 2 * h ^ 2) * ENNReal.ofReal (3 * π * ε) := by
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          nlinarith [mul_nonneg (mul_nonneg pi_pos.le hε.le) (by linarith : (0 : ℝ) ≤ 1 - ε)]
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  exact hsplit.trans (add_le_add le_rfl hann)

end ClampedCone.Density
