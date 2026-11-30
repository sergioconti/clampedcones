/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Sobolev.Density4
/-!
# Density argument ([CC] §2.3), part 5: plate energies on `B_{1+ε}`

* `plate_young_integral`: the energy of smooth maps on `B_{1+ε}` is at most `(1+ε)` times the
  energy of `(G, H)` plus `C_ε` times the squared `L²(B₂)` distances;
* `plate_J_le`: the energy of `(G, H)` on `B_{1+ε}` exceeds the energy on `B₁` by `O(h² ε)`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone.Density

theorem aemeasurable_dO_toLp {μ : Measure E2} {G : Fin 3 → Fin 2 → E2 → ℝ}
    (hG : ∀ α i, AEMeasurable (G α i) μ) :
    AEMeasurable (fun x => dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x)) μ := by
  have hGM : AEMeasurable (fun x => WithLp.toLp 2 (fun ι : Idx => G ι.2 ι.1 x)) μ :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.2 fun ι => hG ι.2 ι.1)
  exact (continuous_infDist_pt O23).measurable.comp_aemeasurable hGM

/-- The energy of a smooth map on `B_{1+ε}`, compared with `(G, H)`. -/
theorem plate_young_integral {un : Fin 3 → E2 → ℝ} (hun : ∀ α, ContDiff ℝ 2 (un α))
    {G : Fin 3 → Fin 2 → E2 → ℝ} {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ}
    (hG : ∀ α i, AEMeasurable (G α i) (volume.restrict (closedBall (0 : E2) 2)))
    (hH : ∀ α i j, AEMeasurable (H α i j) (volume.restrict (closedBall (0 : E2) 2)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (h : ℝ) :
    ∫⁻ x in ball (0 : E2) (1 + ε), ENNReal.ofReal (dO (gradU un x) ^ 2 + h ^ 2 * hessSqU un x) ≤
      ENNReal.ofReal (1 + ε) * (∫⁻ x in ball (0 : E2) (1 + ε),
        ENNReal.ofReal (dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 +
          h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2)) +
      ENNReal.ofReal ((1 + 1 / ε) * (1 + h ^ 2)) *
        ((∑ ι : Idx, ∫⁻ x in closedBall (0 : E2) 2,
            ENNReal.ofReal ((pd ι.1 (un ι.2) x - G ι.2 ι.1 x) ^ 2)) +
          ∑ α, ∑ i, ∑ j, ∫⁻ x in closedBall (0 : E2) 2,
            ENNReal.ofReal ((pd j (pd i (un α)) x - H α i j x) ^ 2)) := by
  set μ2 := volume.restrict (closedBall (0 : E2) 2)
  have hsub : ball (0 : E2) (1 + ε) ⊆ closedBall (0 : E2) 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hle : volume.restrict (ball (0 : E2) (1 + ε)) ≤ μ2 := Measure.restrict_mono hsub le_rfl
  have c1 : ∀ ι : Idx, Continuous (pd ι.1 (un ι.2)) := fun ι =>
    continuous_pd_of_C1 ((hun ι.2).of_le (by norm_num)) ι.1
  have c2 : ∀ α i j, Continuous (pd j (pd i (un α))) := fun α i j =>
    continuous_pd_of_C1 (contDiff_one_pd (hun α) i) j
  set Φ : E2 → ℝ := fun x => dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 +
    h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2 with hΦ
  have mΦ : AEMeasurable (fun x => ENNReal.ofReal (Φ x)) μ2 := by
    refine (((aemeasurable_dO_toLp hG).pow_const 2).add
      (aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun α _ =>
        Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ =>
          (hH α i j).pow_const 2))).ennreal_ofReal
  set D1 : E2 → ℝ≥0∞ := fun x => ∑ ι : Idx, ENNReal.ofReal ((pd ι.1 (un ι.2) x - G ι.2 ι.1 x) ^ 2)
  set D2 : E2 → ℝ≥0∞ := fun x => ∑ α, ∑ i, ∑ j,
    ENNReal.ofReal ((pd j (pd i (un α)) x - H α i j x) ^ 2)
  have m1 : ∀ ι : Idx, AEMeasurable
      (fun x => ENNReal.ofReal ((pd ι.1 (un ι.2) x - G ι.2 ι.1 x) ^ 2)) μ2 := fun ι =>
    (((c1 ι).measurable.aemeasurable.sub (hG ι.2 ι.1)).pow_const 2).ennreal_ofReal
  have m2 : ∀ α i j, AEMeasurable
      (fun x => ENNReal.ofReal ((pd j (pd i (un α)) x - H α i j x) ^ 2)) μ2 := fun α i j =>
    (((c2 α i j).measurable.aemeasurable.sub (hH α i j)).pow_const 2).ennreal_ofReal
  have mD1 : AEMeasurable D1 μ2 := Finset.aemeasurable_fun_sum _ fun ι _ => m1 ι
  set c := (1 + 1 / ε) * (1 + h ^ 2)
  have hc : 0 ≤ c := by positivity
  -- pointwise
  have hpt : ∀ x, ENNReal.ofReal (dO (gradU un x) ^ 2 + h ^ 2 * hessSqU un x) ≤
      ENNReal.ofReal (1 + ε) * ENNReal.ofReal (Φ x) + ENNReal.ofReal c * (D1 x + D2 x) := by
    intro x
    have hhs : hessSqU un x = ∑ α, ∑ i, ∑ j, pd j (pd i (un α)) x ^ 2 := by
      unfold hessSqU hessSq
      exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
    have := plate_young_pt hε h (gradU un x) (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x)
      (fun α i j => pd j (pd i (un α)) x) (fun α i j => H α i j x)
    rw [hhs]
    refine (ENNReal.ofReal_le_ofReal this).trans (le_of_eq ?_)
    have s1 : ∀ ι : Idx, 0 ≤ (pd ι.1 (un ι.2) x - G ι.2 ι.1 x) ^ 2 := fun _ => sq_nonneg _
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul hc,
      ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _]
    simp only [gradU_apply, D1, D2]
    congr 3
    · exact Finset.sum_congr rfl fun α _ => by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
        exact Finset.sum_congr rfl fun i _ => by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  have hD : ∫⁻ x in closedBall (0 : E2) 2, (D1 x + D2 x) =
      (∑ ι : Idx, ∫⁻ x in closedBall (0 : E2) 2,
          ENNReal.ofReal ((pd ι.1 (un ι.2) x - G ι.2 ι.1 x) ^ 2)) +
        ∑ α, ∑ i, ∑ j, ∫⁻ x in closedBall (0 : E2) 2,
          ENNReal.ofReal ((pd j (pd i (un α)) x - H α i j x) ^ 2) := by
    rw [lintegral_add_left' mD1, lintegral_finsetSum' _ fun ι _ => m1 ι,
      lintegral_finsetSum' _ fun α _ => Finset.aemeasurable_fun_sum _ fun i _ =>
        Finset.aemeasurable_fun_sum _ fun j _ => m2 α i j]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [lintegral_finsetSum' _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => m2 α i j]
    exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum' _ fun j _ => m2 α i j
  calc ∫⁻ x in ball (0 : E2) (1 + ε), ENNReal.ofReal (dO (gradU un x) ^ 2 + h ^ 2 * hessSqU un x)
      ≤ ∫⁻ x in ball (0 : E2) (1 + ε), (ENNReal.ofReal (1 + ε) * ENNReal.ofReal (Φ x) +
          ENNReal.ofReal c * (D1 x + D2 x)) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 + ε) * (∫⁻ x in ball (0 : E2) (1 + ε), ENNReal.ofReal (Φ x)) +
        ENNReal.ofReal c * ∫⁻ x in ball (0 : E2) (1 + ε), (D1 x + D2 x) := by
        rw [lintegral_add_left' ((mΦ.mono_measure hle).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (1 + ε) * (∫⁻ x in ball (0 : E2) (1 + ε), ENNReal.ofReal (Φ x)) +
        ENNReal.ofReal c * ∫⁻ x in closedBall (0 : E2) 2, (D1 x + D2 x) := by
        gcongr
    _ = _ := by rw [hD]

/-- The energy of `(G, H)` on `B_{1+ε}`. -/
theorem plate_J_le (C : NLCone) {Ky : ℝ}
    (hKy : ∀ α, ∀ x ∈ annR, |C.y α x| ≤ Ky ∧ (∀ a, |pd a (C.y α) x| ≤ Ky) ∧
      (∀ a b, |pd a (pd b (C.y α)) x| ≤ Ky))
    {G : Fin 3 → Fin 2 → E2 → ℝ} {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ}
    (hext : ∀ᵐ x : E2, 1 < ‖x‖ → ∀ α, (∀ i, G α i x = pd i (gReg (C.y α)) x) ∧
      ∀ i j, H α i j x = pd j (pd i (gReg (C.y α))) x)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (h : ℝ) :
    ∫⁻ x in ball (0 : E2) (1 + ε),
        ENNReal.ofReal (dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 +
          h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2) ≤
      (∫⁻ x in ball (0 : E2) 1,
        ENNReal.ofReal (dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 +
          h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2)) +
      ENNReal.ofReal (36 * π * Ky ^ 2 * h ^ 2 * ε) := by
  set Φ : E2 → ℝ≥0∞ := fun x => ENNReal.ofReal (dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 +
    h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2)
  set s := ball (0 : E2) (1 + ε) \ ball (0 : E2) 1
  have hs : MeasurableSet s := measurableSet_ball.diff measurableSet_ball
  have hsplit : ∫⁻ x in ball (0 : E2) (1 + ε), Φ x ≤
      (∫⁻ x in ball (0 : E2) 1, Φ x) + ∫⁻ x in s, Φ x := by
    calc _ = ∫⁻ x in ball (0 : E2) 1 ∪ s, Φ x := by
          rw [union_sdiff_cancel (ball_subset_ball (by linarith))]
      _ ≤ _ := lintegral_union_le _ _ _
  have hsph : ∀ᵐ x : E2, x ∉ sphere (0 : E2) 1 :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume (0 : E2) 1)
  have hbd : ∀ᵐ x ∂(volume.restrict s), Φ x ≤ ENNReal.ofReal (12 * Ky ^ 2 * h ^ 2) := by
    refine (ae_restrict_iff' hs).2 ?_
    filter_upwards [hext, hsph] with x hx hxs hxm
    simp only [s, Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hxm
    have hx1 : 1 < ‖x‖ := lt_of_le_of_ne hxm.2 (fun h => hxs (by simp [h]))
    have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx1; linarith
    have hyev : ∀ α, gReg (C.y α) =ᶠ[𝓝 x] C.y α := fun α => gReg_eventually _ (by linarith)
    have hGM : (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) = gradU C.y x := by
      ext ι
      simp only [gradU_apply]
      rw [((hx hx1) ι.2).1 ι.1, pd_congr (hyev ι.2)]
    have hd0 : dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) = 0 := by
      rw [hGM]; exact infDist_zero_of_mem (gradU_cone_mem C hx0)
    have hH : ∑ α, ∑ i, ∑ j, H α i j x ^ 2 ≤ 12 * Ky ^ 2 := by
      calc ∑ α, ∑ i, ∑ j, H α i j x ^ 2 ≤ ∑ _α : Fin 3, ∑ _i : Fin 2, ∑ _j : Fin 2, Ky ^ 2 :=
            Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum fun j _ => by
                rw [((hx hx1) α).2 i j, pd_pd_congr (hyev α)]
                exact sq_le_of_abs_le' ((hKy α x ⟨hx1.le, by linarith⟩).2.2 j i)
        _ = 12 * Ky ^ 2 := by simp; ring
    simp only [Φ, hd0]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg h]
  have hann : ∫⁻ x in s, Φ x ≤ ENNReal.ofReal (36 * π * Ky ^ 2 * h ^ 2 * ε) := by
    calc ∫⁻ x in s, Φ x ≤ ∫⁻ _x in s, ENNReal.ofReal (12 * Ky ^ 2 * h ^ 2) := lintegral_mono_ae hbd
      _ = ENNReal.ofReal (12 * Ky ^ 2 * h ^ 2) * ENNReal.ofReal (π * ((1 + ε) ^ 2 - 1 ^ 2)) := by
          rw [setLIntegral_const, volume_ball_diff zero_le_one (by linarith)]
      _ ≤ ENNReal.ofReal (12 * Ky ^ 2 * h ^ 2) * ENNReal.ofReal (3 * π * ε) := by
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          nlinarith [mul_nonneg (mul_nonneg pi_pos.le hε.le) (by linarith : (0 : ℝ) ≤ 1 - ε)]
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  exact hsplit.trans (add_le_add le_rfl hann)

end ClampedCone.Density
