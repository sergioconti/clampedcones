/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Moments
import ClampedCone.Tools.Localization
/-!
# Second moments of the local variance, localized ([CC] Lemma 4.6, Appendix A (iv))

[CC] Lemma 4.6 assumes the mean slope bound on all balls. In the proof it is used only in
Step 1, for the lowest band `Du_{m-a}`, through the variances `Var^B_{m-a}(Du)` on the ball
`B_{ε_m/2}(x)`. Here the choice of `a` is capped at `A ≤ m` (`varB_sq_le_loc`): if the
variances at the scales `m - A, …, m` are bounded by `M̃²` on `B_{ε_m/2}(x)`, then
`Var^B_m(Du)(x)² ≤ C M̃² (4^{-A} ⨍_{B(x)} |Du - Du(x)|² + G_m(x))`, where `G_m ≥ 0` collects
the bands and does not depend on `A` or `x`'s neighbourhood, and
`Σ_{m ≤ m_*} 4^m ∫ G_m ≤ C M̃² ‖D²u‖²` (`sum_bands_le`). The capped term is integrated
locally (`setIntegral_momB_le`: integrated Poincaré on balls, with a tent kernel).

In the proof of [CC] Theorem 2.1 the cap is `A = j - 3` on the annulus `T_k`, `m = k + j`, so that
the balls `B_{ε_n/2}(z)`, `n ≥ m - A = k + 3`, `z ∈ B_{ε_m/2}(x)`, `x ∈ T_k`, stay in `T_k'`.
This is what makes the proof work for the annular domains of [CC] Appendix A.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

namespace Moments

/-- `Var^B_m f(x) ≤ (ε_m/2)² L` if `Σ_i |∇f_i|² ≤ L` on `B_{ε_m/2}(x)`. -/
theorem varB_le_lip_loc {ι : Type*} [Fintype ι] (m : ℕ) {f : ι → E2 → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) {L : ℝ} (x : E2)
    (hL : ∀ z ∈ ball x (epsM m / 2), ∑ i, gsq (f i) z ≤ L) :
    varB m f x ≤ (epsM m / 2) ^ 2 * L := by
  set r := epsM m / 2
  have hr : 0 < r := epsM_half_pos m
  have hL0 : 0 ≤ L :=
    (Finset.sum_nonneg fun i _ => gsq_nonneg _ _).trans (hL x (mem_ball_self hr))
  refine (varB_le_moment m (fun i => (hf i).continuous) x fun i => f i x).trans ?_
  refine avg_le_of_le (continuous_finsetSum _ fun i _ =>
    ((hf i).continuous.sub continuous_const).pow 2) hr x fun y hy => ?_
  have hxy : ‖x - y‖ ^ 2 ≤ r ^ 2 := by
    rw [mem_ball, dist_eq_norm] at hy
    rw [norm_sub_rev]; exact pow_le_pow_left₀ (norm_nonneg _) hy.le 2
  have hline : ∀ i, (f i y - f i x) ^ 2 ≤
      ‖x - y‖ ^ 2 * ∫ τ in (0 : ℝ)..1, gsq (f i) (x - τ • (x - y)) := fun i => by
    have := sq_sub_le_line (hf i) x (x - y)
    rwa [sub_sub_cancel] at this
  have hcont : ∀ i, Continuous fun τ : ℝ => gsq (f i) (x - τ • (x - y)) := fun i =>
    (continuous_gsq (hf i)).comp (continuous_const.sub (continuous_id.smul continuous_const))
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, x - τ • (x - y) ∈ ball x r := fun τ hτ => by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hτ.1]
    rw [mem_ball, dist_eq_norm] at hy
    rw [norm_sub_rev] at hy
    calc τ * ‖x - y‖ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
      _ < r := by rw [one_mul]; exact hy
  calc ∑ i, (f i y - f i x) ^ 2
      ≤ ∑ i, ‖x - y‖ ^ 2 * ∫ τ in (0 : ℝ)..1, gsq (f i) (x - τ • (x - y)) :=
        Finset.sum_le_sum fun i _ => hline i
    _ = ‖x - y‖ ^ 2 * ∫ τ in (0 : ℝ)..1, ∑ i, gsq (f i) (x - τ • (x - y)) := by
        rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum fun i _ =>
          (hcont i).intervalIntegrable _ _]
    _ ≤ r ^ 2 * L := by
        apply mul_le_mul hxy _ (intervalIntegral.integral_nonneg zero_le_one fun τ _ =>
          Finset.sum_nonneg fun i _ => gsq_nonneg _ _) (sq_nonneg _)
        calc ∫ τ in (0 : ℝ)..1, ∑ i, gsq (f i) (x - τ • (x - y))
            ≤ ∫ _ in (0 : ℝ)..1, L :=
              intervalIntegral.integral_mono_on zero_le_one
                ((continuous_finsetSum _ fun i _ => hcont i).intervalIntegrable _ _)
                intervalIntegrable_const fun τ hτ => hL _ (hseg τ hτ)
          _ = L := by simp

section Pointwise

variable {d : ℕ} {u : Fin d → E2 → ℝ}

variable (hu : ∀ α, ContDiff ℝ 2 (u α))
include hu

/-- Steps 1 and 2 of [CC] Lemma 4.6, pointwise and localized: the choice of `a` is capped at
`A ≤ m`, and the variances are needed only at the scales `m - A, …, m` on `B_{ε_m/2}(x)`. -/
theorem varB_sq_le_loc {c₁ : ℝ}
    (hamp : ∀ {j N : ℕ}, j < N → ∀ x : E2, epsM j ^ 2 *
      (∑ i : Fin 2, ∑ k : Fin 2, ∑ α, pd i (pd k (Pm stdKernel j N (u α))) x ^ 2) ≤
        c₁ ^ 2 * varB j (gradF u) x)
    {Mt : ℝ} {N m A : ℕ} (hmN : m < N) (hAm : A ≤ m) (x : E2)
    (h1 : ∀ n, m - A ≤ n → n ≤ m → ∀ z ∈ ball x (epsM m / 2), varB n (gradF u) z ≤ Mt) :
    varB m (gradF u) x ^ 2 ≤ 8 * (2 * (c₁ ^ 2 / 2) + 1) * Mt *
      ((1 / 4) ^ A * momB m (gradF u) x +
        ∑ a ∈ Finset.range (A + 1), (1 / 4) ^ a * Sb N u m a x) := by
  have hcont : ∀ ι, Continuous (gradF u ι) := fun ι =>
    (contDiff_one_pd (hu ι.2) ι.1).continuous
  have hx : x ∈ ball x (epsM m / 2) := mem_ball_self (epsM_half_pos m)
  refine sq_le_of_bands (by positivity) (varB_nonneg m (gradF u) x)
    (h1 m (by omega) le_rfl x hx) (varB_le_momB m hcont x) (fun a => Sb_nonneg N u m a x) ?_
  intro a ha
  have ha' : a ≤ m := ha.trans hAm
  rw [gradF_telescope (N := N) (show m - a ≤ N by omega)]
  refine (varB_add_sum_le m (fun ι => (contDiff_gradF_uL hu _ ι).continuous)
    (Finset.Ico (m - a) N) (fun ℓ ι => (contDiff_band hu ℓ ι).continuous)
    (by norm_num : (0 : ℝ) < 1 / 2) (fun ℓ _ => wt_pos m a ℓ)
    (by linarith [sum_wt_le ha' N]) x).trans ?_
  apply add_le_add
  · -- the low band `Du_{m-a}`, by Lemma 4.1, on the ball only
    have hε := epsM_pos (m - a)
    have hL : ∀ z ∈ ball x (epsM m / 2), ∑ ι, gsq (gradF (uL N u (m - a)) ι) z ≤
        c₁ ^ 2 * Mt / epsM (m - a) ^ 2 := fun z hz => by
      rw [le_div_iff₀ (by positivity), sum_gsq_gradF_uL_eq, mul_comm]
      exact (hamp (by omega) z).trans
        (mul_le_mul_of_nonneg_left (h1 (m - a) (by omega) (by omega) z hz) (sq_nonneg _))
    have hlip := varB_le_lip_loc m (fun ι => contDiff_gradF_uL hu (m - a) ι) x hL
    have he : epsM m = epsM (m - a) * (1 / 2) ^ a := by
      unfold epsM; rw [← pow_add, Nat.sub_add_cancel ha']
    have hq : (1 / 4 : ℝ) ^ a = ((1 / 2) ^ a) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc varB m (gradF (uL N u (m - a))) x / (1 / 2)
        ≤ (epsM m / 2) ^ 2 * (c₁ ^ 2 * Mt / epsM (m - a) ^ 2) / (1 / 2) :=
          div_le_div_of_nonneg_right hlip (by norm_num)
      _ = c₁ ^ 2 / 2 * (1 / 4) ^ a * Mt := by
          rw [he, hq]; field_simp
  · -- the bands
    rw [← Finset.sum_Ico_consecutive _ (show m - a ≤ m + 1 by omega) (show m + 1 ≤ N by omega)]
    apply add_le_add
    · exact Finset.sum_le_sum fun ℓ _ => div_le_div_of_nonneg_right
        (varB_le_momB m (fun ι => (contDiff_band hu ℓ ι).continuous) x) (wt_pos m a ℓ).le
    · exact Finset.sum_le_sum fun ℓ _ => div_le_div_of_nonneg_right
        (varB_le_sqB m (fun ι => (contDiff_band hu ℓ ι).continuous) x) (wt_pos m a ℓ).le

end Pointwise

section Bands

variable {d : ℕ}

/-- The integrated band terms of one scale: `∫ Σ_{a ≤ m} 4^{-a} S_a ≤ …` (the band part of
Step 3 of [CC] Lemma 4.6). -/
theorem integral_bands_le {u : Fin d → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α))
    (huc : ∀ α, HasCompactSupport (u α)) (N m : ℕ) :
    IntLe (fun x => ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a * Sb N u m a x)
      (∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a *
        (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), (epsM m / 2) ^ 2 * bandB N u ℓ / wt m a ℓ +
          ∑ ℓ ∈ Finset.Ico (m + 1) N, bandG N u ℓ / wt m a ℓ)) := by
  refine IntLe.sum _ fun a _ => IntLe.const_mul ?_ (by positivity)
  exact IntLe.add (IntLe.sum _ fun ℓ _ => IntLe.div_const
    (integral_momB_le m (contDiff_band hu ℓ) (hasCompactSupport_band huc ℓ)) (wt_pos m a ℓ))
    (IntLe.sum _ fun ℓ _ => IntLe.div_const
      (integral_sqB_le m (fun ι => (contDiff_band hu ℓ ι).continuous)
        (hasCompactSupport_band huc ℓ)) (wt_pos m a ℓ))

/-- **The band sums** ([CC] Lemma 4.6, Step 3): with `N = m_* + 2`,
`Σ_{m ≤ m_*} 4^m ∫ Σ_{a ≤ m} 4^{-a} S_a ≤ C ‖D²u‖²`. -/
theorem sum_bands_le : ∃ C, 0 ≤ C ∧ ∀ {d : ℕ} (u : Fin d → E2 → ℝ),
    (∀ α, ContDiff ℝ 2 (u α)) → (∀ α, HasCompactSupport (u α)) → ∀ (mstar : ℕ),
    (∀ m, Integrable fun x =>
      ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a * Sb (mstar + 2) u m a x) ∧
    ∑ m ∈ Finset.range (mstar + 1), (4 : ℝ) ^ m *
      ∫ x, ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a * Sb (mstar + 2) u m a x ≤
      C * ∫ x, ∑ α, hessSq (u α) x := by
  obtain ⟨CF, hCF, hdef⟩ := defect_bounds stdKernel
  refine ⟨2 + 10 * CF, by positivity, ?_⟩
  intro d u hu huc mstar
  refine ⟨fun m => (integral_bands_le hu huc (mstar + 2) m).1, ?_⟩
  set N := mstar + 2 with hN
  set H := ∫ x, ∑ α, hessSq (u α) x with hHdef
  have hH0 : 0 ≤ H := integral_nonneg fun x => Finset.sum_nonneg fun α _ => hessSq_nonneg _ _
  have hH : bendH u = H := bendH_eq u
  -- one scale
  have hscale : ∀ m ∈ Finset.range (mstar + 1),
      (4 : ℝ) ^ m * ∫ x, ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a * Sb N u m a x ≤
        (1 / 4) ^ m * H / 4 + ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * bandB N u ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N,
              4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * bandG N u ℓ)) := by
    intro m _
    have hI := (integral_bands_le hu huc N m).2
    have h4 : (4 : ℝ) ^ m = (1 / epsM m) ^ 2 := by
      have := four_pow_mul_epsM_sq m
      have hε := epsM_pos m
      rw [one_div_pow, eq_div_iff (by positivity)]; exact this
    rw [← scale_bracket N m (bandB N u) (bandG N u) H, h4]
    refine mul_le_mul_of_nonneg_left (hI.trans ?_) (by positivity)
    have : 0 ≤ (1 / 4 : ℝ) ^ m * ((epsM m / 2) ^ 2 * H) := by positivity
    linarith
  -- the sums of the band norms (as in `second_moments`)
  have hB : ∑ ℓ ∈ Finset.range (mstar + 1), bandB N u ℓ ≤ CF * H := by
    calc ∑ ℓ ∈ Finset.range (mstar + 1), bandB N u ℓ
        ≤ ∑ ℓ ∈ Finset.range (mstar + 1), CF * Dsum N u (ℓ + 1) :=
          Finset.sum_le_sum fun ℓ hℓ => bandB_le hu huc
            (fun hF hFc _ _ hmN => (hdef hF hFc).2.1 hmN)
            (by rw [Finset.mem_range] at hℓ; omega)
      _ = CF * ∑ ℓ ∈ Finset.range (mstar + 1), Dsum N u (ℓ + 1) := by
          rw [Finset.mul_sum]
      _ ≤ CF * H := mul_le_mul_of_nonneg_left (sum_Dsum_le hu huc (by omega)) hCF
  have hG : ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * bandG N u ℓ ≤ CF * H + H / 4 := by
    rw [hN, Finset.sum_range_succ]
    apply add_le_add
    · calc ∑ ℓ ∈ Finset.range (mstar + 1), (4 : ℝ) ^ ℓ * bandG (mstar + 2) u ℓ
          ≤ ∑ ℓ ∈ Finset.range (mstar + 1), CF * Dsum (mstar + 2) u (ℓ + 1) :=
            Finset.sum_le_sum fun ℓ hℓ => by
              have := bandG_le hu huc (N := mstar + 2)
                (fun hF hFc _ _ hmN => (hdef hF hFc).2.2 hmN)
                (by rw [Finset.mem_range] at hℓ; omega : ℓ + 1 < mstar + 2)
              calc (4 : ℝ) ^ ℓ * bandG (mstar + 2) u ℓ
                  ≤ (4 : ℝ) ^ ℓ * (CF * epsM ℓ ^ 2 * Dsum (mstar + 2) u (ℓ + 1)) :=
                    mul_le_mul_of_nonneg_left this (by positivity)
                _ = CF * Dsum (mstar + 2) u (ℓ + 1) * ((4 : ℝ) ^ ℓ * epsM ℓ ^ 2) := by
                    ring
                _ = _ := by rw [four_pow_mul_epsM_sq, mul_one]
        _ = CF * ∑ ℓ ∈ Finset.range (mstar + 1), Dsum (mstar + 2) u (ℓ + 1) := by
            rw [Finset.mul_sum]
        _ ≤ CF * H := mul_le_mul_of_nonneg_left (sum_Dsum_le hu huc (by omega)) hCF
    · have := bandG_last hu huc (N := mstar + 2) (by omega)
      rw [show mstar + 2 - 1 = mstar + 1 by omega, hH] at this
      calc (4 : ℝ) ^ (mstar + 1) * bandG (mstar + 2) u (mstar + 1)
          ≤ (4 : ℝ) ^ (mstar + 1) * (epsM (mstar + 1) ^ 2 / 4 * H) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (4 : ℝ) ^ (mstar + 1) * epsM (mstar + 1) ^ 2 * H / 4 := by ring
        _ = H / 4 := by rw [four_pow_mul_epsM_sq, one_mul]
  calc ∑ m ∈ Finset.range (mstar + 1), (4 : ℝ) ^ m *
        ∫ x, ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a * Sb N u m a x
      ≤ ∑ m ∈ Finset.range (mstar + 1),
        ((1 / 4) ^ m * H / 4 + ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * bandB N u ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N,
              4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * bandG N u ℓ))) :=
        Finset.sum_le_sum hscale
    _ ≤ H / 3 + 4 * ∑ ℓ ∈ Finset.range (mstar + 1), bandB N u ℓ +
          16 / 3 * ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * bandG N u ℓ :=
        sum_scales_le _ _ (bandB_nonneg N u) (bandG_nonneg N u) hH0
    _ ≤ (2 + 10 * CF) * H := by
        have := mul_nonneg hCF hH0
        nlinarith

end Bands

section Tent

/-- The tent `max 0 (2r - |z|)`. -/
def tent (r : ℝ) (z : E2) : ℝ := max 0 (2 * r - ‖z‖)

theorem continuous_tent (r : ℝ) : Continuous (tent r) :=
  continuous_const.max (continuous_const.sub continuous_norm)

theorem tent_nonneg (r : ℝ) (z : E2) : 0 ≤ tent r z := le_max_left _ _

theorem tent_eq_zero {r : ℝ} {z : E2} (hz : 2 * r ≤ ‖z‖) : tent r z = 0 :=
  max_eq_left (by linarith)

theorem hasCompactSupport_tent (r : ℝ) : HasCompactSupport (tent r) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E2) (2 * r)) fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact tent_eq_zero hz.le

theorem integrable_tent (r : ℝ) : Integrable (tent r) :=
  (continuous_tent r).integrable_of_hasCompactSupport (hasCompactSupport_tent r)

theorem volume_ball_real (x : E2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = π * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal pi_pos.le]
  ring

/-- `π r³ ≤ ∫ tent ≤ 8π r³`. -/
theorem integral_tent_bounds {r : ℝ} (hr : 0 < r) :
    π * r ^ 3 ≤ ∫ z, tent r z ∧ ∫ z, tent r z ≤ 8 * π * r ^ 3 := by
  constructor
  · have h1 : ∫ z in ball (0 : E2) r, r ≤ ∫ z in ball (0 : E2) r, tent r z :=
      setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (integrable_tent r).integrableOn measurableSet_ball fun z hz => by
          rw [mem_ball_zero_iff] at hz
          exact le_max_of_le_right (by linarith)
    have h2 : ∫ z in ball (0 : E2) r, tent r z ≤ ∫ z, tent r z :=
      setIntegral_le_integral (integrable_tent r) (ae_of_all _ (tent_nonneg r))
    rw [setIntegral_const, smul_eq_mul, volume_ball_real 0 hr.le] at h1
    nlinarith
  · have h1 : ∫ z, tent r z = ∫ z in ball (0 : E2) (2 * r), tent r z := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro z hz
      rw [mem_ball_zero_iff, not_lt] at hz
      exact tent_eq_zero hz
    have h2 : ∫ z in ball (0 : E2) (2 * r), tent r z ≤ ∫ z in ball (0 : E2) (2 * r), 2 * r :=
      setIntegral_mono_on (integrable_tent r).integrableOn
        (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun z _ =>
          max_le (by linarith) (by linarith [norm_nonneg z])
    rw [setIntegral_const, smul_eq_mul, volume_ball_real 0 (by linarith)] at h2
    rw [h1]; nlinarith

/-- **Integrated Poincaré on balls, localized**:
`∫_Y ⨍_{B_{ε_m/2}(x)} |f(y) - f(x)|² dy dx ≤ 8 ε_m² ∫_{Y + B_{ε_m}} |∇f|²`. -/
theorem setIntegral_momB_le {ι : Type*} [Fintype ι] (m : ℕ) {f : ι → E2 → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hfc : ∀ i, HasCompactSupport (f i)) {Y : Set E2}
    (hY : MeasurableSet Y) :
    ∫ x in Y, momB m f x ≤ 8 * epsM m ^ 2 * ∫ x in thickening (epsM m) Y, ∑ i, gsq (f i) x := by
  set r := epsM m / 2 with hrdef
  have hr : 0 < r := epsM_half_pos m
  obtain ⟨hI1, hI2⟩ := integral_tent_bounds hr
  set I := ∫ z, tent r z
  have hI0 : 0 < I := lt_of_lt_of_le (by positivity) hI1
  set K : E2 → ℝ := fun z => tent r z / I
  have hK : Continuous K := (continuous_tent r).div_const I
  have hK0 : ∀ z, 0 ≤ K z := fun z => div_nonneg (tent_nonneg r z) hI0.le
  have hKr : ∀ z, epsM m ≤ ‖z‖ → K z = 0 := fun z hz => by
    simp only [K]; rw [tent_eq_zero (by linarith), zero_div]
  have hK1 : ∫ z, K z = 1 := by simp only [K]; rw [integral_div]; exact div_self hI0.ne'
  -- the pointwise bound
  have hpt : ∀ x, momB m f x ≤ 8 * ∑ i, ∫ y, K (x - y) * (f i y - f i x) ^ 2 := fun x => by
    have hKcs : HasCompactSupport fun y => K (x - y) :=
      (Conv.hasCompactSupport_of_eq_zero hKr).comp_homeomorph (Homeomorph.subLeft x)
    have hint : ∀ i, Integrable fun y => K (x - y) * (f i y - f i x) ^ 2 := fun i =>
      ((hK.comp (continuous_const.sub continuous_id)).mul
        (((hf i).continuous.sub continuous_const).pow 2)).integrable_of_hasCompactSupport
          hKcs.mul_right
    have hg : Continuous fun y => ∑ i, (f i y - f i x) ^ 2 :=
      continuous_finsetSum _ fun i _ => ((hf i).continuous.sub continuous_const).pow 2
    have hlow : ∀ y ∈ ball x r, (π * r ^ 2)⁻¹ / 8 ≤ K (x - y) := fun y hy => by
      rw [mem_ball, dist_comm, dist_eq_norm] at hy
      have ht : r ≤ tent r (x - y) := le_max_of_le_right (by linarith)
      simp only [K]
      rw [div_le_div_iff₀ (by positivity) hI0]
      calc (π * r ^ 2)⁻¹ * I ≤ (π * r ^ 2)⁻¹ * (8 * π * r ^ 3) :=
            mul_le_mul_of_nonneg_left hI2 (by positivity)
        _ = r * 8 := by field_simp
        _ ≤ tent r (x - y) * 8 := by linarith
    rw [momB, avg_eq, volume_ball_real x hr.le]
    calc (π * r ^ 2)⁻¹ * ∫ y in ball x r, ∑ i, (f i y - f i x) ^ 2
        = 8 * ∫ y in ball x r, (π * r ^ 2)⁻¹ / 8 * ∑ i, (f i y - f i x) ^ 2 := by
          rw [integral_const_mul]; ring
      _ ≤ 8 * ∫ y in ball x r, K (x - y) * ∑ i, (f i y - f i x) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
            ((integrableOn_ball hg x r).const_mul _) ?_ measurableSet_ball fun y hy =>
              mul_le_mul_of_nonneg_right (hlow y hy)
                (Finset.sum_nonneg fun i _ => sq_nonneg _)) (by norm_num)
          simp_rw [Finset.mul_sum]
          exact (integrable_finsetSum _ fun i _ => hint i).integrableOn
      _ ≤ 8 * ∫ y, K (x - y) * ∑ i, (f i y - f i x) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (setIntegral_le_integral ?_ (ae_of_all _ fun y =>
            mul_nonneg (hK0 _) (Finset.sum_nonneg fun i _ => sq_nonneg _))) (by norm_num)
          simp_rw [Finset.mul_sum]
          exact integrable_finsetSum _ fun i _ => hint i
      _ = 8 * ∑ i, ∫ y, K (x - y) * (f i y - f i x) ^ 2 := by
          simp_rw [Finset.mul_sum]
          rw [integral_finsetSum _ fun i _ => hint i, Finset.mul_sum]
  have hintY : ∀ i, Integrable (fun x => ∫ y, K (x - y) * (f i y - f i x) ^ 2)
      (volume.restrict Y) := fun i =>
    Conv.integrable_kernel_diff_sq hK hKr (hf i).continuous (hfc i) _ Measure.restrict_le_self
  have hmom := (integral_momB_le m hf hfc).1
  calc ∫ x in Y, momB m f x
      ≤ ∫ x in Y, 8 * ∑ i, ∫ y, K (x - y) * (f i y - f i x) ^ 2 :=
        setIntegral_mono_on hmom.integrableOn
          ((integrable_finsetSum _ fun i _ => hintY i).const_mul 8) hY fun x _ => hpt x
    _ = 8 * ∑ i, ∫ x in Y, ∫ y, K (x - y) * (f i y - f i x) ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hintY i]
    _ ≤ 8 * ∑ i, epsM m ^ 2 * ∫ x in thickening (epsM m) Y, Conv.gradSq (f i) x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          Conv.setIntegral_kernel_diff_sq_le hK hK0 hKr hK1 (hf i) (hfc i) hY) (by norm_num)
    _ = 8 * epsM m ^ 2 * ∫ x in thickening (epsM m) Y, ∑ i, gsq (f i) x := by
        rw [integral_finsetSum _ fun i _ => ((continuous_gsq (hf i)).integrable_of_hasCompactSupport
          (hasCompactSupport_gsq (hfc i))).integrableOn, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]; rfl

end Tent


end Moments

/-- **[CC] Lemma 4.6, localized** (Appendix A (iv)). There is `C` such that for `u ∈ C²_c`,
`m_*` and `M̃² ≥ 0` there are `G_m ≥ 0` with `Σ_{m ≤ m_*} 4^m ∫ G_m ≤ C M̃² ‖D²u‖²` and
`Var^B_m(Du)(x)² ≤ C M̃² 4^{-A} ⨍_{B_{ε_m/2}(x)} |Du - Du(x)|² + G_m(x)` for `A ≤ m ≤ m_*`,
whenever `Var^B_n(Du) ≤ M̃²` on `B_{ε_m/2}(x)` for `m - A ≤ n ≤ m`. -/
theorem second_moments_loc : ∃ C, 0 ≤ C ∧ ∀ {d : ℕ} (u : Fin d → E2 → ℝ),
    (∀ α, ContDiff ℝ 2 (u α)) → (∀ α, HasCompactSupport (u α)) → ∀ (mstar : ℕ) (Mt : ℝ),
    0 ≤ Mt → ∃ G : ℕ → E2 → ℝ, (∀ m x, 0 ≤ G m x) ∧ (∀ m, Integrable (G m)) ∧
      ∑ m ∈ Finset.range (mstar + 1), (4 : ℝ) ^ m * ∫ x, G m x ≤
        C * Mt * ∫ x, ∑ α, hessSq (u α) x ∧
      ∀ m ≤ mstar, ∀ A ≤ m, ∀ x : E2,
        (∀ n, m - A ≤ n → n ≤ m → ∀ z ∈ ball x (epsM m / 2), varB n (gradF u) z ≤ Mt) →
        varB m (gradF u) x ^ 2 ≤ C * Mt * ((1 / 4) ^ A * Moments.momB m (gradF u) x) + G m x := by
  obtain ⟨c₁, Cc, -, -, hamp⟩ := hess_cov_le_varB stdKernel
  obtain ⟨CB, hCB, hband⟩ := Moments.sum_bands_le
  set K := 8 * (2 * (c₁ ^ 2 / 2) + 1)
  have hK : 0 ≤ K := by positivity
  refine ⟨K * (1 + CB), by positivity, ?_⟩
  intro d u hu huc mstar Mt hMt
  obtain ⟨hint, hsum⟩ := hband u hu huc mstar
  set G : ℕ → E2 → ℝ := fun m x =>
    K * Mt * ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a * Moments.Sb (mstar + 2) u m a x
  have hS0 : ∀ m a x, 0 ≤ Moments.Sb (mstar + 2) u m a x := fun m a x => Moments.Sb_nonneg _ _ _ _ _
  refine ⟨G, fun m x => mul_nonneg (mul_nonneg hK hMt)
    (Finset.sum_nonneg fun a _ => mul_nonneg (by positivity) (hS0 m a x)),
    fun m => (hint m).const_mul _, ?_, ?_⟩
  · set H := ∫ x, ∑ α, hessSq (u α) x
    have hH0 : 0 ≤ H := integral_nonneg fun x => Finset.sum_nonneg fun α _ => hessSq_nonneg _ _
    calc ∑ m ∈ Finset.range (mstar + 1), (4 : ℝ) ^ m * ∫ x, G m x
        = K * Mt * ∑ m ∈ Finset.range (mstar + 1), (4 : ℝ) ^ m *
            ∫ x, ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a * Moments.Sb (mstar + 2) u m a x := by
          simp only [G]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by rw [integral_const_mul]; ring
      _ ≤ K * Mt * (CB * H) := mul_le_mul_of_nonneg_left hsum (mul_nonneg hK hMt)
      _ ≤ K * (1 + CB) * Mt * H := by
          have := mul_nonneg (mul_nonneg hK hMt) hH0
          nlinarith
  · intro m hm A hA x hloc
    have hamp' : ∀ {j N : ℕ}, j < N → ∀ x : E2, epsM j ^ 2 *
        (∑ i : Fin 2, ∑ k : Fin 2, ∑ α, pd i (pd k (Pm stdKernel j N (u α))) x ^ 2) ≤
          c₁ ^ 2 * varB j (gradF u) x := fun hj x =>
      (hamp u (fun α => (hu α).of_le (by norm_num)) hj x).1
    have h := Moments.varB_sq_le_loc hu hamp' (N := mstar + 2) (by omega) hA x hloc
    have hsub : ∑ a ∈ Finset.range (A + 1), (1 / 4 : ℝ) ^ a * Moments.Sb (mstar + 2) u m a x ≤
        ∑ a ∈ Finset.range (m + 1), (1 / 4 : ℝ) ^ a * Moments.Sb (mstar + 2) u m a x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun a _ _ => mul_nonneg (by positivity) (hS0 m a x)
    have hm0 : 0 ≤ (1 / 4 : ℝ) ^ A * Moments.momB m (gradF u) x :=
      mul_nonneg (by positivity) (Moments.momB_nonneg _ _ _)
    calc varB m (gradF u) x ^ 2
        ≤ K * Mt * ((1 / 4) ^ A * Moments.momB m (gradF u) x +
            ∑ a ∈ Finset.range (A + 1), (1 / 4) ^ a * Moments.Sb (mstar + 2) u m a x) := h
      _ ≤ K * Mt * ((1 / 4) ^ A * Moments.momB m (gradF u) x) + G m x := by
          simp only [G]
          have := mul_le_mul_of_nonneg_left hsub (mul_nonneg hK hMt)
          nlinarith
      _ ≤ K * (1 + CB) * Mt * ((1 / 4) ^ A * Moments.momB m (gradF u) x) + G m x := by
          have : K * Mt ≤ K * (1 + CB) * Mt := by nlinarith [mul_nonneg hK hMt, mul_nonneg hK hCB]
          nlinarith

end ClampedCone
