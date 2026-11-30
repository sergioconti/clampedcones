/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Sobolev.Density5
import ClampedCone.LowerBounds
/-!
# Density argument ([CC] §2.3), part 6: Theorem 2.1 for Sobolev competitors

`nl_lower_bound_sobolev_aux`: the statement of `nl_lower_bound_sobolev` with the hypotheses of
`AdmissibleNW` unpacked. Mollify (`ρₙ ⋆ u`), glue and rescale (`glue_rescale`), apply the `C²`
theorem at thickness `h/(1+2ε)`, let `n → ∞` and then `ε → 0`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone.Density

open DeGiorgi Sobolev

/-- `c h² log(1/h) ≤ r² c (h/r)² log(r/h)` for `r ≥ 1`. -/
theorem log_rescale {c h r : ℝ} (hc : 0 < c) (hh : 0 < h) (hr : 1 ≤ r) :
    c * h ^ 2 * log (1 / h) ≤ r ^ 2 * (c * (h / r) ^ 2 * log (1 / (h / r))) := by
  have hr0 : 0 < r := by linarith
  have e : r ^ 2 * (c * (h / r) ^ 2 * log (1 / (h / r))) = c * h ^ 2 * log (1 / (h / r)) := by
    field_simp
  rw [e]
  have : log (1 / h) ≤ log (1 / (h / r)) := by
    refine log_le_log (by positivity) ?_
    rw [one_div_div]
    exact div_le_div_of_nonneg_right hr hh.le
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- `L² (B₂)` convergence of the derivatives of `ρₙ ⋆ u`, in the form used below. -/
theorem plate_tendsto_S {u : Fin 3 → E2 → ℝ} {G : Fin 3 → Fin 2 → E2 → ℝ}
    {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ}
    (hess : ∀ α, HasWeakHessian (G α) (H α) (u α) univ)
    (hloc : ∀ α, ∀ K : Set E2, IsCompact K → MemLp (u α) 2 (volume.restrict K) ∧
      (∀ i, MemLp (G α i) 2 (volume.restrict K)) ∧ ∀ i j, MemLp (H α i j) 2 (volume.restrict K)) :
    Tendsto (fun n : ℕ => (∑ ι : Idx, ∫⁻ x in closedBall (0 : E2) 2,
            ENNReal.ofReal ((pd ι.1 (mol n (u ι.2)) x - G ι.2 ι.1 x) ^ 2)) +
          ∑ α, ∑ i, ∑ j, ∫⁻ x in closedBall (0 : E2) 2,
            ENNReal.ofReal ((pd j (pd i (mol n (u α))) x - H α i j x) ^ 2)) atTop (𝓝 0) := by
  have e2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hloc' : ∀ α, ∀ K : Set E2, IsCompact K →
      MemLp (u α) (ENNReal.ofReal 2) (volume.restrict K) ∧
      (∀ i, MemLp (G α i) (ENNReal.ofReal 2) (volume.restrict K)) ∧
      ∀ i j, MemLp (H α i j) (ENNReal.ofReal 2) (volume.restrict K) := by
    rw [e2]; exact hloc
  have hK : IsCompact (closedBall (0 : E2) 2) := isCompact_closedBall _ _
  have hli : ∀ α, LocallyIntegrable (u α) volume := fun α =>
    locallyIntegrable_of_forall_isCompact_memLp (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      fun K hK => (hloc α K hK).1
  have hcd : ∀ n α, ContDiff ℝ 2 (mol n (u α)) := fun n α =>
    (contDiff_mol (hli α) n).of_le (by simp)
  have t1 : ∀ ι : Idx, Tendsto (fun n : ℕ => ∫⁻ x in closedBall (0 : E2) 2,
      ENNReal.ofReal ((pd ι.1 (mol n (u ι.2)) x - G ι.2 ι.1 x) ^ 2)) atTop (𝓝 0) := by
    intro ι
    have := ((hess ι.2).tendsto_mollify_restrict (by norm_num : (1 : ℝ) ≤ 2) (hloc' ι.2) hK).2.1
      ι.1
    rw [e2] at this
    refine tendsto_lintegral_sq (f := fun n x => pd ι.1 (mol n (u ι.2)) x - G ι.2 ι.1 x)
      (fun n => ?_) this
    exact (continuous_pd_of_C1 ((hcd n ι.2).of_le (by norm_num)) ι.1).aestronglyMeasurable.sub
      ((hloc ι.2 _ hK).2.1 ι.1).aestronglyMeasurable
  have t2 : ∀ α i j, Tendsto (fun n : ℕ => ∫⁻ x in closedBall (0 : E2) 2,
      ENNReal.ofReal ((pd j (pd i (mol n (u α))) x - H α i j x) ^ 2)) atTop (𝓝 0) := by
    intro α i j
    have := ((hess α).tendsto_mollify_restrict (by norm_num : (1 : ℝ) ≤ 2) (hloc' α) hK).2.2 i j
    rw [e2] at this
    refine tendsto_lintegral_sq (f := fun n x => pd j (pd i (mol n (u α))) x - H α i j x)
      (fun n => ?_) this
    exact (continuous_pd_of_C1 (contDiff_one_pd (hcd n α) i) j).aestronglyMeasurable.sub
      ((hloc α _ hK).2.2 i j).aestronglyMeasurable
  have := (tendsto_finsetSum Finset.univ fun ι _ => t1 ι).add
    (tendsto_finsetSum Finset.univ fun α _ => tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => t2 α i j)
  simpa using this

/-- **[CC], Theorem 2.1** for glued `W^{2,2}_loc` competitors (hypotheses unpacked). -/
theorem nl_lower_bound_sobolev_aux (C : NLCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ (u : Fin 3 → E2 → ℝ) (G : Fin 3 → Fin 2 → E2 → ℝ) (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ),
      (∀ α, HasWeakHessian (G α) (H α) (u α) univ) →
      (∀ α, ∀ K : Set E2, IsCompact K → MemLp (u α) 2 (volume.restrict K) ∧
        (∀ i, MemLp (G α i) 2 (volume.restrict K)) ∧
        ∀ i j, MemLp (H α i j) 2 (volume.restrict K)) →
      (∀ α, ∀ᵐ x : E2, 1 ≤ ‖x‖ → u α x = C.y α x) →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤
        ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal (dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 +
          h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2) := by
  obtain ⟨c, hc, h₀, hh₀, hmain⟩ := nl_lower_bound_of_not_isFlat C hC
  obtain ⟨K, hK0, hglue⟩ := glue_rescale C 1
  obtain ⟨Ky, -, hKy⟩ := nlcone_bounds C
  refine ⟨c, hc, h₀, hh₀, fun h hh hhh u G H hess hloc heq => ?_⟩
  have hli : ∀ α, LocallyIntegrable (u α) volume := fun α =>
    locallyIntegrable_of_forall_isCompact_memLp (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      fun K hK => (hloc α K hK).1
  have hcd : ∀ n α, ContDiff ℝ 2 (mol n (u α)) := fun n α =>
    (contDiff_mol (hli α) n).of_le (by simp)
  have hK2 : IsCompact (closedBall (0 : E2) 2) := isCompact_closedBall _ _
  have hGm : ∀ α i, AEMeasurable (G α i) (volume.restrict (closedBall (0 : E2) 2)) :=
    fun α i => ((hloc α _ hK2).2.1 i).aestronglyMeasurable.aemeasurable
  have hHm : ∀ α i j, AEMeasurable (H α i j) (volume.restrict (closedBall (0 : E2) 2)) :=
    fun α i j => ((hloc α _ hK2).2.2 i j).aestronglyMeasurable.aemeasurable
  have hext := plate_ext_ae C hess hloc heq
  have hS := plate_tendsto_S hess hloc
  refine le_of_forall_eps_le (a := 36 * π * Ky ^ 2 * h ^ 2) (b := 4 * π * K * (1 + h ^ 2))
    (by positivity) (by positivity) fun ε hε hε8 => ?_
  have hε1 : ε ≤ 1 := by linarith
  set r := 1 + 2 * ε with hr
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  -- the step for fixed `n`
  have hstep : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤
      (∫⁻ x in ball (0 : E2) (1 + ε), ENNReal.ofReal (dO (gradU (fun α => mol n (u α)) x) ^ 2 +
        h ^ 2 * hessSqU (fun α => mol n (u α)) x)) +
      ENNReal.ofReal (4 * π * K * (1 + h ^ 2) * ε) := by
    filter_upwards [plate_close C heq hε] with n hn
    obtain ⟨v, hv, hvE⟩ := hglue ε hε hε8 (fun α => mol n (u α)) (hcd n) hn
    have hh' : h / r < h₀ := lt_of_le_of_lt (div_le_self hh.le hr1) hhh
    have hC2 := hmain (h / r) (by positivity) hh' v hv
    have hE := hvE h hh
    set I := ∫⁻ x in ball (0 : E2) (1 + ε), ENNReal.ofReal
        (dO (gradU (fun α => mol n (u α)) x) ^ 2 +
      h ^ 2 * hessSqU (fun α => mol n (u α)) x)
    set L := ENNReal.ofReal (K * ε * (1 + h ^ 2))
    have hvol : L * volume (ball (0 : E2) (1 + ε)) ≤
        ENNReal.ofReal (4 * π * K * (1 + h ^ 2) * ε) := by
      rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by linarith),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : (1 + ε) ^ 2 * π ≤ 4 * π :=
        mul_le_mul_of_nonneg_right (by nlinarith) pi_pos.le
      have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ K * ε * (1 + h ^ 2))
      nlinarith
    calc ENNReal.ofReal (c * h ^ 2 * log (1 / h))
        ≤ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (c * (h / r) ^ 2 * log (1 / (h / r))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (log_rescale hc hh hr1)
      _ ≤ ENNReal.ofReal (r ^ 2) * energyN (h / r) v := by gcongr
      _ ≤ ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal ((r ^ 2)⁻¹) * I + L) := by gcongr
      _ = I + ENNReal.ofReal (r ^ 2) * L := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr2 : r ^ 2 ≤ 4 * π := by
            have : r ≤ 5 / 4 := by rw [hr]; linarith
            nlinarith [pi_gt_three]
          have := mul_le_mul_of_nonneg_right hr2 (by positivity : 0 ≤ K * ε * (1 + h ^ 2))
          nlinarith
  -- the limit `n → ∞`
  have hJ := plate_J_le C hKy hext hε hε1 h
  set E := ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal
      (dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 +
    h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2)
  set J := ∫⁻ x in ball (0 : E2) (1 + ε),
    ENNReal.ofReal (dO (WithLp.toLp 2 fun ι : Idx => G ι.2 ι.1 x) ^ 2 +
      h ^ 2 * ∑ α, ∑ i, ∑ j, H α i j x ^ 2)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 + ε) * J +
      ENNReal.ofReal ((1 + 1 / ε) * (1 + h ^ 2)) *
        ((∑ ι : Idx, ∫⁻ x in closedBall (0 : E2) 2,
            ENNReal.ofReal ((pd ι.1 (mol n (u ι.2)) x - G ι.2 ι.1 x) ^ 2)) +
          ∑ α, ∑ i, ∑ j, ∫⁻ x in closedBall (0 : E2) 2,
            ENNReal.ofReal ((pd j (pd i (mol n (u α))) x - H α i j x) ^ 2)) +
      ENNReal.ofReal (4 * π * K * (1 + h ^ 2) * ε)) atTop
      (𝓝 (ENNReal.ofReal (1 + ε) * J + ENNReal.ofReal (4 * π * K * (1 + h ^ 2) * ε))) := by
    have h0 := ENNReal.Tendsto.const_mul hS
      (Or.inr (ENNReal.ofReal_ne_top (r := (1 + 1 / ε) * (1 + h ^ 2))))
    rw [mul_zero] at h0
    have := Tendsto.add (Tendsto.add (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => ENNReal.ofReal (1 + ε) * J) atTop (𝓝 (ENNReal.ofReal (1 + ε) * J))) h0)
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ENNReal.ofReal (4 * π * K * (1 + h ^ 2) * ε))
        atTop (𝓝 (ENNReal.ofReal (4 * π * K * (1 + h ^ 2) * ε))))
    rw [add_zero] at this
    exact this
  have hX : ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤
      ENNReal.ofReal (1 + ε) * J + ENNReal.ofReal (4 * π * K * (1 + h ^ 2) * ε) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hstep] with n hn
    exact hn.trans (add_le_add (plate_young_integral (hcd n) hGm hHm hε hε1 h) le_rfl)
  refine hX.trans ?_
  gcongr

end ClampedCone.Density
