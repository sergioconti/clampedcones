/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Annulus.Extension
import ClampedCone.Plate.Lower
/-!
# [CC] Theorem A.1 (annuli), small holes: the chain

`nl_annulus_lobe`: for `h ≤ R`, `B_{2R}(x₀) ⊆ B₁` and `log(1/R) ≥ L₀`, every admissible `C²` map
`u` has energy at least `c h² log(1/R)` on `B₁ ∖ B̄_R(x₀)`. The constants depend only on the cone
(through the field `b₀` and `λ` of [CC] Lemma 5.2(ii)) and on the constant of the extension into
the hole (`FillHole`, [CC] Appendix A (i)).

The proof is that of [CC] §7.2 (`Plate/Lower`), with the changes of [CC] Appendix A:
(i) `u` is extended from the ring `B_{2R}(x₀) ∖ B̄_R(x₀)` into the hole (`v`, `FillHole`);
(ii) the annuli are centred at `x₀`: the chain is applied to `U_s(x) = s⁻¹ U(x₀ + s x)`, with a
fixed scale `s ≥ 8` and the inner radius `r₀ = 2R/s` (`Plate.Setup`, `setup_of_bounds`), and is
stopped at `k₁ = min(k₁(h), ⌊log₂(1/R)⌋)`;
(iii) at the top scale `U_s` is the translated cone `y_c(· + x₀/s)`, whose lobe functional is at
least `λ/2` if `s` is large (`lobeN_translate_le`);
(iv) the second moments are localized (`second_moments_loc`, used in `Plate.sum_errT_le`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

open Annulus

/-- The extension into the hole ([CC] Appendix A (i)): `v = u` on `{|x - x₀| > 7R/4}`, and the
bending of `v` on `B_{2R}(x₀)` is controlled by that of `u` on the ring. -/
def FillHole : Prop :=
  ∃ CP, 0 ≤ CP ∧ ∀ (u : Fin 3 → E2 → ℝ), (∀ α, ContDiff ℝ 2 (u α)) →
    ∀ (x₀ : E2) (R : ℝ), 0 < R →
    ∃ v : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (v α)) ∧
      (∀ α x, 7 / 4 * R < ‖x - x₀‖ → v α x = u α x) ∧
      ∫ x in Metric.ball x₀ (2 * R), hessSqU v x ≤
        CP * ∫ x in Metric.ball x₀ (2 * R) \ Metric.closedBall x₀ R, hessSqU u x

theorem log_le_log_one_div {h R : ℝ} (hh : 0 < h) (hR : h ≤ R) : log (1 / R) ≤ log (1 / h) :=
  log_le_log (div_pos one_pos (lt_of_lt_of_le hh hR)) (one_div_le_one_div_of_le hh hR)

/-- The final arithmetic of the chain for annuli. -/
theorem annulus_final {lamL LR B' CP Cext Iu Q σ : ℝ} (hlamL0 : 0 < lamL) (hB' : 0 < B')
    (hCP0 : 0 ≤ CP) (hσ0 : 0 < σ) (hCext : 0 ≤ Cext)
    (hLR : (Cext + 3) / σ + 256 * B' * Cext / (9 * lamL ^ 2) + 1 ≤ LR)
    (hfin : 9 / 64 * lamL ^ 2 * (LR / 2) ≤ B' * Q) (hQ : Q ≤ (1 + CP) * Iu + Cext) :
    9 * lamL ^ 2 / (256 * B' * (1 + CP)) * LR ≤ Iu := by
  have h2 : 256 * B' * Cext / (9 * lamL ^ 2) ≤ LR := by
    have : 0 ≤ (Cext + 3) / σ := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)] at h2
  have h1 : 9 / 128 * lamL ^ 2 * LR ≤ B' * ((1 + CP) * Iu + Cext) := by
    have := mul_le_mul_of_nonneg_left hQ hB'.le
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- `k₁ + 1 ≥ log(1/R)/2` for `k₁ = min(k₁(h), ⌊log₂(1/R)⌋)`, `R ≥ h`. -/
theorem k₁_lower {h R : ℝ} (hh : 0 < h) (hhR : h ≤ R) (hLR0 : 0 < log (1 / R))
    (hk1 : log (1 / h) ≤ ((kOne h + 1 : ℕ) : ℝ) * (2 * log 2)) :
    log (1 / R) / 2 ≤ ((min (kOne h) ⌊logb 2 (1 / R)⌋₊ : ℕ) : ℝ) + 1 := by
  have hlog2 := Real.log_two_lt_d9
  have hlog2' := Real.log_two_gt_d9
  have hLLR := log_le_log_one_div hh hhR
  rcases min_choice (kOne h) ⌊logb 2 (1 / R)⌋₊ with he | he
  · rw [he]
    push_cast at hk1
    have hk0 : (0 : ℝ) ≤ (kOne h : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left (show 2 * log 2 ≤ 2 by linarith) hk0
    linarith
  · rw [he]
    have h1 := Nat.lt_floor_add_one (logb 2 (1 / R))
    have h2 : log (1 / R) / 2 ≤ logb 2 (1 / R) := by
      rw [Real.logb, le_div_iff₀ (by positivity)]
      nlinarith
    linarith

set_option maxHeartbeats 4000000 in -- a long proof with many constants
open Plate in
theorem nl_annulus_lobe (C : NLCone) {b₀ : E3 → E3} (hb₀ : ContDiff ℝ ∞ b₀)
    (hb₀c : HasCompactSupport b₀)
    (hrad : ∀ e : E3, 1 / 2 ≤ ‖e‖ → ‖e‖ ≤ 3 → cross3 (curl3 b₀ e) e = 0)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : ∀ U : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (U α)) →
      (∀ α, ∀ x : E2, 1 / 2 < ‖x‖ → ‖x‖ < 3 → U α x = C.y α x) →
        lobeN (bP b₀) (etaR 0) U = lam)
    (hfill : FillHole) :
    ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∃ L₀ : ℝ, ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ (x₀ : E2) (R : ℝ), h ≤ R → L₀ ≤ log (1 / R) → ball x₀ (2 * R) ⊆ ball 0 1 →
      ∀ u : Fin 3 → E2 → ℝ, AdmissibleN C u →
        c * h ^ 2 * log (1 / R) ≤ (∫ x in ball 0 1 \ closedBall x₀ R, dO (gradU u x) ^ 2) +
          h ^ 2 * ∫ x in ball 0 1 \ closedBall x₀ R, hessSqU u x := by
  -- constants
  set ker := stdKernel
  obtain ⟨Zc, CG, CL, Cb, hF⟩ := exists_fieldC hb₀ hb₀c hrad
  obtain ⟨A₁, hA₁0, hA₁⟩ := lobeN_translate_le C hF
  obtain ⟨CP, hCP0, hCP⟩ := hfill
  set lamL := lam / 2 with hlamL
  have hlamL0 : 0 < lamL := by positivity
  set s := 8 + 2 * A₁ / lam with hs_def
  have hs8 : 8 ≤ s := by have : 0 ≤ 2 * A₁ / lam := by positivity
                         linarith
  have hs : 0 < s := by linarith
  have hsA : A₁ / s ≤ lamL := by
    rw [div_le_iff₀ hs]
    have e : lam / 2 * (2 * A₁ / lam) = A₁ := by field_simp
    have : lamL * s = 4 * lam + A₁ := by simp only [lamL, s]; rw [mul_add, e]; ring
    rw [this]; linarith
  -- the cone outside `B₁`
  set W := coneW C s hs
  have hW := contDiff_coneW C hs
  have hWc := hasCompactSupport_coneW C hs
  obtain ⟨Cd0, hCd0⟩ : ∃ Cd0, ∀ y, ‖gradU W y‖ ^ 2 ≤ Cd0 := by
    have hc : Continuous fun y => ‖gradU W y‖ ^ 2 :=
      (continuous_gradU fun α => (hW α).of_le (by norm_num)).norm.pow 2
    have hcs : HasCompactSupport fun y => ‖gradU W y‖ ^ 2 := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) (12 * s)) fun y hy => ?_
      rw [mem_closedBall_zero_iff, not_le] at hy
      have hz : ∀ α, W α =ᶠ[𝓝 y] fun _ => 0 := fun α => by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (Set.mem_ofPred.2 hy)] with z hz
        simp only [W, coneW]
        rw [(chiS s hs).zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hz), zero_mul]
      rw [gradU_congr hz]
      have h0 : gradU (fun _ _ => (0 : ℝ)) y = 0 := by
        ext ι; simp [gradU_apply, pd]
      simp [h0]
    obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hcs
    exact ⟨M, fun y => (le_abs_self _).trans (by simpa using hM y)⟩
  set Cd := max Cd0 0
  have hCd : 0 ≤ Cd := le_max_right _ _
  set Cext := ∫ y, hessSqU W y
  have hCext : 0 ≤ Cext := integral_nonneg fun y => hessSqU_nonneg W y
  set Bf := 4 + Cd
  have hBf : 0 ≤ Bf := by positivity
  set Mt := Bf + 1
  have hMt : 0 ≤ Mt := by positivity
  set P := 2 + CP
  have hP : 2 ≤ P := by linarith
  set cP := cPsi ker Zc
  have hcP : 0 ≤ cP := cPsi_nonneg (ker := ker) hF
  have hZc := hF.Zc_nn
  have hcar := (car_spec ker).1
  have hsm := cSM_nonneg
  have hA : 0 ≤ errA ker CG Mt := by
    unfold errA
    have h1 : 0 ≤ cAmp ker ^ 2 * Mt * (1 + cOm ker) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hMt) (by linarith [(om_spec ker).1])
    exact mul_nonneg hF.CG_nn (by nlinarith [sq_nonneg (cOm ker)])
  have hB : 0 ≤ errB ker CG Mt := by
    unfold errB
    have h1 : 0 ≤ cAmp ker ^ 4 * Mt := mul_nonneg (by positivity) hMt
    exact mul_nonneg hF.CG_nn (by nlinarith [sq_nonneg (cCov ker)])
  set KG := (P + 1) * (Zc * cCar ker) + 2 * errA ker CG Mt + P * (errB ker CG Mt * (cSM * Mt))
  have hKG : 0 ≤ KG := by positivity
  set σ := min 1 (lamL / (160 * (KG + 1)))
  have hσ0 : 0 < σ := lt_min one_pos (by positivity)
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσK : σ * KG ≤ lamL / 160 := by
    have h1 : σ ≤ lamL / (160 * (KG + 1)) := min_le_right _ _
    calc σ * KG ≤ lamL / (160 * (KG + 1)) * KG := mul_le_mul_of_nonneg_right h1 hKG
      _ ≤ lamL / (160 * (KG + 1)) * (KG + 1) := mul_le_mul_of_nonneg_left (by linarith)
          (by positivity)
      _ = lamL / 160 := by field_simp
  have hcE := eta_spec.1
  have hCL := hF.CL_nn
  set C₂ := 16 + 1000 * P * (CL * cEta) / lamL
  have hC₂ : 16 ≤ C₂ := by
    have : 0 ≤ 1000 * P * (CL * cEta) / lamL := by positivity
    linarith
  have hC₂l : 125 * (P * (CL * cEta)) ≤ lamL / 8 * C₂ := by
    have e1 : lamL / 8 * (1000 * P * (CL * cEta) / lamL) = 125 * (P * (CL * cEta)) := by
      field_simp; ring
    simp only [C₂]; rw [mul_add, e1]
    have : 0 ≤ lamL / 8 * 16 := by positivity
    linarith
  set B' := 39 * Cb * cEta ^ 2 + 1
  have hB' : 0 < B' := by have := hF.Cb_nn; positivity
  set c₀ := 9 * lamL ^ 2 / (256 * B' * (1 + CP))
  have hc₀ : 0 < c₀ := by positivity
  set c := min σ c₀
  have hc : 0 < c := lt_min hσ0 hc₀
  set η₀ := min (1 / (2 * cOm ker + 3)) (min 1 (lamL / (800 * (cH2 ker * cP + 1))))
  have hcΩ := (om_spec ker).1
  have hc2 := (h2_spec ker).1
  have hη₀ : 0 < η₀ := lt_min (by positivity) (lt_min one_pos (by positivity))
  set L₀ := (Cext + 3) / σ + 256 * B' * Cext / (9 * lamL ^ 2) + 1
  -- the conditions on `h`
  have hT : Tendsto (fun h : ℝ => log (1 / h)) (𝓝[>] 0) atTop := by
    have := tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
    refine this.congr fun h => ?_
    simp [one_div, Real.log_inv]
  have hlog := tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 4) (by norm_num)
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), (1 ≤ log (1 / h) ∧ jOne C₂ h ≤ jTwo h ∧
      log (1 / h) / 20 ≤ ((jTwo h - jOne C₂ h + 1 : ℕ) : ℝ) ∧
      (1 / 2 : ℝ) ^ jOne C₂ h ≤ 1 / (C₂ * log (1 / h)) ∧
      (4 : ℝ) ^ jTwo h ≤ h ^ (-(1 / 4 : ℝ)) ∧ (2 : ℝ) ^ kOne h ≤ h ^ (-(1 / 2 : ℝ)) ∧
      log (1 / h) ≤ ((kOne h + 1 : ℕ) : ℝ) * (2 * log 2) ∧
      (4 : ℝ) ^ (kOne h + jTwo h) ≤ h ^ (-(5 / 4 : ℝ)) ∧
      (1 / 2 : ℝ) ^ jOne C₂ h ≤ 1 / 8) ∧
      |log h * h ^ (1 / 4 : ℝ) - 0| < η₀ ∧ h ∈ Ioo (0 : ℝ) 1 :=
    (scales_eventually (by linarith : (1 : ℝ) ≤ C₂)).and
      (((Metric.tendsto_nhds.1 hlog) η₀ hη₀).and (Ioo_mem_nhdsGT one_pos))
  obtain ⟨h₀, hh₀, hP₀⟩ := exists_h0 hev
  refine ⟨c, hc, h₀, hh₀, L₀, fun h hh hhh₀ x₀ R hhR hLR hball u hadm => ?_⟩
  obtain ⟨⟨hL1, hj12, hNJ, hj1L, hr1, hr2, hk1, hr3, -⟩, ht, hh1⟩ := hP₀ h hh hhh₀
  have hR0 : 0 < R := lt_of_lt_of_le hh hhR
  set L := log (1 / h)
  set LR := log (1 / R)
  have hLLR : LR ≤ L := log_le_log_one_div hh hhR
  have hL₀σ : (Cext + 3) / σ ≤ LR := by
    have : 0 ≤ 256 * B' * Cext / (9 * lamL ^ 2) := by positivity
    linarith
  have hσLR : Cext + 3 ≤ σ * LR := by rwa [div_le_iff₀ hσ0, mul_comm] at hL₀σ
  have hLR0 : 0 < LR := by
    have : 0 < (Cext + 3) / σ := by positivity
    linarith
  set k₁ := min (kOne h) ⌊logb 2 (1 / R)⌋₊
  set j₁ := jOne C₂ h
  set j₂ := jTwo h
  set mstar := k₁ + j₂
  have hh1' : h ≤ 1 := hh1.2.le
  -- the energy on the annulus
  set A := ball (0 : E2) 1 \ closedBall x₀ R
  set Dd := ∫ x in A, dO (gradU u x) ^ 2
  set Iu := ∫ x in A, hessSqU u x
  have hDd0 : 0 ≤ Dd := setIntegral_nonneg (measurableSet_ball.diff measurableSet_closedBall)
    fun x _ => sq_nonneg _
  have hIu0 : 0 ≤ Iu := setIntegral_nonneg (measurableSet_ball.diff measurableSet_closedBall)
    fun x _ => hessSqU_nonneg u x
  have hh2 : 0 < h ^ 2 := by positivity
  by_cases hE : σ * h ^ 2 * LR ≤ Dd + h ^ 2 * Iu
  · refine le_trans ?_ hE
    have : c ≤ σ := min_le_left _ _
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hh2.le hLR0.le)
    linarith
  push Not at hE
  have hDdσ : Dd ≤ σ * h ^ 2 * L := by
    have := mul_nonneg hh2.le hIu0
    have : σ * h ^ 2 * LR ≤ σ * h ^ 2 * L :=
      mul_le_mul_of_nonneg_left hLLR (by positivity)
    linarith
  have hIuσ : Iu ≤ σ * LR := by
    have : h ^ 2 * Iu ≤ h ^ 2 * (σ * LR) := by have := hDd0; linarith
    exact le_of_mul_le_mul_left this hh2
  -- the extension into the hole, the cutoff, and the change of coordinates
  obtain ⟨v, hv2, hvu, hvI⟩ := hCP u hadm.u_smooth x₀ R hR0
  set U := extA v s hs
  have hU := contDiff_extA hv2 hs
  set Uc := chainMap U x₀ s
  have hUc2 : ∀ α, ContDiff ℝ 2 (Uc α) := fun α => contDiff_chainMap hU x₀ s α
  have hUcc : ∀ α, HasCompactSupport (Uc α) := fun α =>
    hasCompactSupport_chainMap (hasCompactSupport_extA v hs) x₀ hs.ne' α
  set e := eA v x₀ R s hs
  set r₀ := 2 * R / s
  set Δ := ∫ y, e y ^ 2
  have hΔ0 : 0 ≤ Δ := integral_nonneg fun y => sq_nonneg _
  have hΔ : Δ ≤ σ * h ^ 2 * L :=
    (integral_eA_sq_le hadm hv2 hvu hR0 hball hs (by linarith)).trans hDdσ
  -- `t = L h^{1/4}` is small
  set t := L * h ^ (1 / 4 : ℝ)
  have hht : t < η₀ := by
    have : t = -(log h * h ^ (1 / 4 : ℝ)) := by simp only [t, L, log_one_div_eq]; ring
    rw [sub_zero] at ht
    rw [this]; exact (neg_le_abs _).trans_lt ht
  have hη₁ : η₀ ≤ 1 / (2 * cOm ker + 3) := min_le_left _ _
  have hη₂ : η₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η₀ ≤ lamL / (800 * (cH2 ker * cP + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hL0 : 0 < L := by linarith
  have h34 := rpow_34_le_14 hh hh1'
  have h34' := rpow_34_le_one hh hh1'
  have h34p : 0 ≤ h ^ (3 / 4 : ℝ) := by positivity
  have hk₁le : k₁ ≤ kOne h := min_le_left _ _
  have hr3' : (4 : ℝ) ^ mstar ≤ h ^ (-(5 / 4 : ℝ)) :=
    (pow_le_pow_right₀ (by norm_num) (by simp only [mstar]; omega)).trans hr3
  have hpow : ∀ m ≤ mstar, (4 : ℝ) ^ m * Δ ≤ σ * (h ^ (3 / 4 : ℝ) * L) := fun m hm => by
    have := pow4_mul_sq_le hh hm hr3'
    have h4 : (0 : ℝ) ≤ 4 ^ m := by positivity
    calc (4 : ℝ) ^ m * Δ ≤ 4 ^ m * (σ * h ^ 2 * L) := mul_le_mul_of_nonneg_left hΔ h4
      _ = σ * L * (4 ^ m * h ^ 2) := by ring
      _ ≤ σ * L * h ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hpowt : ∀ m ≤ mstar, (4 : ℝ) ^ m * Δ ≤ t := fun m hm => by
    refine (hpow m hm).trans ?_
    have : h ^ (3 / 4 : ℝ) * L ≤ t := by
      simp only [t]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left h34 hL0.le
    have : σ * (h ^ (3 / 4 : ℝ) * L) ≤ 1 * (h ^ (3 / 4 : ℝ) * L) :=
      mul_le_mul_of_nonneg_right hσ1 (by positivity)
    linarith
  -- the finest index
  obtain ⟨N, hN, hrN⟩ : ∃ N, mstar < N ∧ ∀ α, finestRem ker N (Uc α) ≤ 1 := by
    have ev : ∀ α, ∀ᶠ N in atTop, finestRem ker N (Uc α) ≤ 1 := fun α =>
      (tendsto_finestRem ker (hUc2 α) (hUcc α)).eventually (ge_mem_nhds one_pos)
    obtain ⟨N, hN1, h0, h1, h2⟩ := ((eventually_gt_atTop mstar).and ((ev 0).and
      ((ev 1).and (ev 2)))).exists
    exact ⟨N, hN1, fun α => by fin_cases α <;> assumption⟩
  -- the standing hypotheses
  have hgradUc : ∀ z, gradU Uc z = gradU U (x₀ + s • z) := gradU_chainMap hU x₀ hs.ne'
  have hS : Setup ker Uc N mstar Mt e r₀ := by
    refine setup_of_bounds ker hUc2 hUcc hN (by positivity) (continuous_eA hv2 x₀ R hs)
      (hasCompactSupport_eA v x₀ R hs) (eA_nonneg v x₀ R hs) hBf ?_ ?_ ?_ ?_
    · intro z hz0 hz4
      rw [← normSq_gradU_eq_sum, eA_eq v x₀ hR0 hs hz0.le hz4.le]
      exact normSq_le_dO _
    · intro z hz0
      by_cases hz4 : ‖z‖ < 4
      · rw [← normSq_gradU_eq_sum, eA_eq v x₀ hR0 hs hz0.le hz4.le]
        have := normSq_le_dO (gradU Uc z)
        simp only [Bf]; linarith
      · push Not at hz4
        have hx₀ : ‖x₀‖ < 1 := mem_ball_zero_iff.1 (hball (mem_ball_self (by positivity)))
        have hy1 : 1 < ‖x₀ + s • z‖ := by
          have := norm_sub_norm_le (s • z) (-x₀)
          rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_of_nonneg hs.le] at this
          nlinarith
        rw [← normSq_gradU_eq_sum, hgradUc,
          gradU_congr fun α => extA_eventually_coneW hadm hvu hR0 hball hs hy1 α]
        have := hCd0 (x₀ + s • z)
        have := sq_nonneg (e z)
        simp only [Bf]
        have : Cd0 ≤ Cd := le_max_left _ _
        linarith
    · intro y hy0 hy4
      rw [eA_eq v x₀ hR0 hs hy0 hy4.le]
    · intro m hm
      have h1 := hpowt m hm
      have h4 : 3 * t ≤ 1 ∧ 2 * cOm ker * t ≤ 1 := by
        have : t ≤ 1 / (2 * cOm ker + 3) := (hht.le.trans hη₁)
        rw [le_div_iff₀ (by positivity)] at this
        have ht0 : 0 ≤ t := mul_nonneg hL0.le (by positivity)
        have := mul_nonneg hcΩ ht0
        constructor <;> linarith
      constructor
      · have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * cOm ker)
        linarith
      · linarith
  -- the bending of `U_s`
  set Q := ∫ x, hessSqU Uc x
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => hessSqU_nonneg Uc x
  have hQ : Q ≤ (1 + CP) * Iu + Cext := by
    have e1 : Q = ∫ y, hessSqU U y := integral_hessSqU_chainMap hU x₀ hs
    have h1 := integral_hessSqU_extA_le hadm hv2 hvu hR0 hball hs (by linarith)
    have hsub1 : ∫ y in ball 0 1 \ ball x₀ (2 * R), hessSqU u y ≤ Iu := by
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun y => hessSqU_nonneg u y)
        (Eventually.of_forall (sdiff_subset_sdiff_right (closedBall_subset_ball (by linarith))))
      exact ((continuous_hessSqU hadm.u_smooth).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : E2) 1)).mono_set (sdiff_subset.trans ball_subset_closedBall)
    have hsub2 : ∫ y in ball x₀ (2 * R) \ closedBall x₀ R, hessSqU u y ≤ Iu := by
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun y => hessSqU_nonneg u y)
        (Eventually.of_forall (sdiff_subset_sdiff_left fun y hy => hball hy))
      exact ((continuous_hessSqU hadm.u_smooth).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E2) 1)).mono_set (sdiff_subset.trans ball_subset_closedBall)
    have := mul_le_mul_of_nonneg_left hsub2 hCP0
    rw [e1]; linarith
  have hQσ : Q ≤ P * (σ * L) := by
    have : (1 + CP) * Iu ≤ (1 + CP) * (σ * L) :=
      mul_le_mul_of_nonneg_left (hIuσ.trans (mul_le_mul_of_nonneg_left hLLR hσ0.le))
        (by linarith)
    have : Cext ≤ σ * L := by
      have := mul_le_mul_of_nonneg_left hLLR hσ0.le; linarith
    simp only [P]; linarith
  have hQL : Q ≤ P * L := by
    have := mul_le_mul_of_nonneg_right hσ1 hL0.le
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ P)
    linarith
  have hQsum : ∑ α, ∫ x, hessSq (Uc α) x = Q := by
    rw [← integral_finsetSum _ fun α _ =>
      (continuous_hessSq (hUc2 α)).integrable_of_hasCompactSupport
        (hasCompactSupport_hessSq (hUcc α))]
    rfl
  -- the top scale
  set a : E2 := s⁻¹ • x₀
  have hx₀ : ‖x₀‖ < 1 := mem_ball_zero_iff.1 (hball (mem_ball_self (by positivity)))
  have ha : ‖a‖ ≤ 1 / 8 := by
    simp only [a]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_le_iff₀ hs]
    nlinarith
  set V : Fin 3 → E2 → ℝ := fun α x => C.yR α (x + a)
  have hV : ∀ α, ContDiff ℝ 2 (V α) := fun α =>
    (C.contDiff_yR α).comp (contDiff_id.add contDiff_const)
  have hVeq : ∀ x ∈ topT, (∀ ι, gradU Uc x ι = gradU V x ι) ∧
      ∀ i ι, d2U Uc i ι x = d2U V i ι x := by
    intro x hx
    have hev : ∀ α, Uc α =ᶠ[𝓝 x] V α := fun α => by
      have hO : IsOpen ({y : E2 | 7 / 8 < ‖y‖} ∩ {y : E2 | ‖y‖ < 17 / 8}) :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      filter_upwards [hO.mem_nhds ⟨(show (7 : ℝ) / 8 < ‖x‖ by linarith [hx.1]),
        (show ‖x‖ < (17 : ℝ) / 8 by linarith [hx.2])⟩] with y hy
      exact chainMap_eq_translate hadm hvu hR0 hball hs hs8 hy.1 hy.2 α
    exact ⟨fun ι => by rw [gradU_apply, gradU_apply, pd_congr (hev ι.2)],
      fun i ι => by unfold d2U; rw [pd_pd_congr (hev ι.2)]⟩
  set lam' := lobeN (bP b₀) (etaR 0) V
  have hlam' : lamL ≤ lam' := by
    have h1 := hA₁ a ha
    rw [cone_lam hlam] at h1
    have h2 : A₁ * ‖a‖ ≤ lamL := by
      have : ‖a‖ ≤ s⁻¹ := by
        simp only [a]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
        exact mul_le_of_le_one_right (by positivity) hx₀.le
      calc A₁ * ‖a‖ ≤ A₁ * s⁻¹ := mul_le_mul_of_nonneg_left this hA₁0
        _ = A₁ / s := by ring
        _ ≤ lamL := hsA
    have := (abs_le.1 h1).1
    simp only [lamL] at h2 ⊢; linarith
  have hlam'0 : 0 < lam' := lt_of_lt_of_le hlamL0 hlam'
  -- the scales
  have hj1s : epsM j₁ ≤ 1 / 16 := by
    have : 1 / (C₂ * L) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul hC₂ hL1 (by norm_num) (by linarith); linarith
    exact hj1L.trans this
  have hεj : ∀ j, j₁ ≤ j → epsM j ≤ 1 / (C₂ * L) := fun j hj => (epsM_anti hj).trans hj1L
  have hCLc : ∀ j, j₁ ≤ j → CL * cEta * epsM j * Q ≤ P * (CL * cEta) / C₂ := fun j hj => by
    have h1 := hεj j hj
    have hCLE : 0 ≤ CL * cEta := by positivity
    calc CL * cEta * epsM j * Q ≤ CL * cEta * (1 / (C₂ * L)) * (P * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hCLE) hQL hQ0 (by positivity)
      _ = P * (CL * cEta) / C₂ := by field_simp
  have hC₂8 : P * (CL * cEta) / C₂ * 60 ≤ lamL / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have : 0 ≤ P * (CL * cEta) := by positivity
    linarith
  have hk₁R : (2 : ℝ) ^ k₁ ≤ 1 / R := by
    calc (2 : ℝ) ^ k₁ ≤ 2 ^ ⌊logb 2 (1 / R)⌋₊ :=
          pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
      _ = 2 ^ ((⌊logb 2 (1 / R)⌋₊ : ℕ) : ℝ) := (rpow_natCast 2 _).symm
      _ ≤ 2 ^ logb 2 (1 / R) := by
          refine rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ?_)
          refine logb_nonneg (by norm_num) ?_
          by_contra hc; push Not at hc
          have := Real.log_nonpos (by positivity) hc.le
          linarith
      _ = 1 / R := rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hk₁r₀ : 4 * r₀ ≤ epsM k₁ := by
    have h1 : R ≤ epsM k₁ := by
      unfold epsM
      rw [one_div_pow, le_div_iff₀ (by positivity)]
      calc R * 2 ^ k₁ ≤ R * (1 / R) := mul_le_mul_of_nonneg_left hk₁R hR0.le
        _ = 1 := by field_simp
    have : 4 * r₀ ≤ R := by
      simp only [r₀]; rw [mul_div_assoc', div_le_iff₀ hs]; nlinarith
    linarith
  have hr2' : (2 : ℝ) ^ k₁ ≤ h ^ (-(1 / 2 : ℝ)) :=
    (pow_le_pow_right₀ (by norm_num) hk₁le).trans hr2
  -- the chain
  have hfin := chain_core hF hS hV hVeq (gradU_translate_le C ha) hlam'0 rfl
    (k₁ := k₁) (j₁ := j₁) (j₂ := j₂) hj12 hj1s le_rfl hk₁r₀
    (fun j hj1 hj2 => by
      have a1 := hCLc j hj1
      have hsq : √Δ ≤ h * L := by
        have : √Δ ≤ √(σ * h ^ 2 * L) := Real.sqrt_le_sqrt hΔ
        refine this.trans ?_
        rw [Real.sqrt_le_left (mul_nonneg hh.le hL0.le)]
        have p1 : σ * (h ^ 2 * L) ≤ 1 * (h ^ 2 * L) :=
          mul_le_mul_of_nonneg_right hσ1 (mul_nonneg hh2.le hL0.le)
        have p2 : h ^ 2 * L * 1 ≤ h ^ 2 * L * L :=
          mul_le_mul_of_nonneg_left hL1 (mul_nonneg hh2.le hL0.le)
        have e1 : (h * L) ^ 2 = h ^ 2 * L * L := by ring
        rw [e1]; linarith
      have a2 : (4 : ℝ) ^ j * 2 ^ k₁ * √Δ ≤ t := by
        have hj4 : (4 : ℝ) ^ j ≤ h ^ (-(1 / 4 : ℝ)) :=
          (pow_le_pow_right₀ (by norm_num) hj2).trans hr1
        have := pow_mul_le_quarter hh hj4 hr2'
        calc (4 : ℝ) ^ j * 2 ^ k₁ * √Δ ≤ 4 ^ j * 2 ^ k₁ * (h * L) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 4 ^ j * 2 ^ k₁ * h * L := by ring
          _ ≤ h ^ (1 / 4 : ℝ) * L := mul_le_mul_of_nonneg_right this hL0.le
          _ = t := by ring
      have a3 : (4 : ℝ) ^ (k₁ + j) * Δ ≤ t := hpowt _ (by simp only [mstar]; omega)
      have a4 : 6 * cH2 ker * cP * (12 * 4 ^ j * 2 ^ k₁ * √Δ + 4 ^ (k₁ + j) * Δ) ≤ lamL / 8 := by
        have : 12 * 4 ^ j * 2 ^ k₁ * √Δ + 4 ^ (k₁ + j) * Δ ≤ 13 * t := by
          have : 12 * 4 ^ j * 2 ^ k₁ * √Δ = 12 * ((4 : ℝ) ^ j * 2 ^ k₁ * √Δ) := by ring
          linarith
        have h5 : t ≤ lamL / (800 * (cH2 ker * cP + 1)) := hht.le.trans hη₃
        rw [le_div_iff₀ (by positivity)] at h5
        have h6 : 0 ≤ cH2 ker * cP := by positivity
        have h7 : 0 ≤ t := mul_nonneg hL0.le (by positivity)
        have h8 : 0 ≤ cH2 ker * cP * t := mul_nonneg h6 h7
        calc 6 * cH2 ker * cP * (12 * 4 ^ j * 2 ^ k₁ * √Δ + 4 ^ (k₁ + j) * Δ)
            ≤ 6 * cH2 ker * cP * (13 * t) := mul_le_mul_of_nonneg_left this (by positivity)
          _ ≤ lamL / 8 := by linarith
      linarith)
    (fun j hj1 _ => by have := hCLc j hj1; linarith)
    (by
      have hJ : L / 20 ≤ ((j₂ + 1 - j₁ : ℕ) : ℝ) := by
        rw [show j₂ + 1 - j₁ = j₂ - j₁ + 1 by omega]; exact hNJ
      have g1 : ∑ α, ((∫ x, hessSq (Uc α) x) + finestRem ker N (Uc α)) ≤ Q + 3 := by
        rw [Finset.sum_add_distrib, hQsum]
        have : ∑ α, finestRem ker N (Uc α) ≤ ∑ _α : Fin 3, (1 : ℝ) :=
          Finset.sum_le_sum fun α _ => hrN α
        simp at this; linarith
      have g2 : (4 : ℝ) ^ mstar * Δ ≤ σ * L := by
        have := hpow mstar le_rfl
        have : σ * (h ^ (3 / 4 : ℝ) * L) ≤ σ * (1 * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h34' hL0.le) hσ0.le
        linarith
      have g3 : (16 : ℝ) ^ mstar * Δ ^ 2 ≤ σ * L := by
        have e16 : (16 : ℝ) ^ mstar * Δ ^ 2 = (4 ^ mstar * Δ) ^ 2 := by
          have : (16 : ℝ) ^ mstar = 4 ^ mstar * 4 ^ mstar := by rw [← mul_pow]; norm_num
          rw [this]; ring
        rw [e16]
        have hp := hpow mstar le_rfl
        have hp0 : 0 ≤ (4 : ℝ) ^ mstar * Δ := mul_nonneg (by positivity) hΔ0
        have h1 : σ * (h ^ (3 / 4 : ℝ) * L) ≤ 1 := by
          have : h ^ (3 / 4 : ℝ) * L ≤ t := by
            simp only [t]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left h34 hL0.le
          have h9 := hht.le.trans hη₂
          have hX : 0 ≤ h ^ (3 / 4 : ℝ) * L := mul_nonneg h34p hL0.le
          have := mul_le_mul_of_nonneg_right hσ1 hX
          linarith
        calc (4 ^ mstar * Δ) ^ 2 ≤ (σ * L) * (σ * (h ^ (3 / 4 : ℝ) * L)) := by
              rw [sq]; exact mul_le_mul g2 hp hp0 (mul_nonneg hσ0.le hL0.le)
          _ ≤ σ * L * 1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hσ0.le hL0.le)
          _ = σ * L := mul_one _
      have h3σ : 3 ≤ σ * L := by
        have := mul_le_mul_of_nonneg_left hLLR hσ0.le; linarith
      have g4 : Zc * cCar ker * (∑ α, ((∫ x, hessSq (Uc α) x) + finestRem ker N (Uc α))) ≤
          (P + 1) * (Zc * cCar ker) * (σ * L) := by
        have : Q + 3 ≤ (P + 1) * (σ * L) := by linarith
        calc Zc * cCar ker * (∑ α, ((∫ x, hessSq (Uc α) x) + finestRem ker N (Uc α)))
            ≤ Zc * cCar ker * (Q + 3) := mul_le_mul_of_nonneg_left g1 (mul_nonneg hZc hcar)
          _ ≤ Zc * cCar ker * ((P + 1) * (σ * L)) :=
              mul_le_mul_of_nonneg_left this (mul_nonneg hZc hcar)
          _ = _ := by ring
      have g5 : errA ker CG Mt * (4 ^ mstar * Δ + 16 ^ mstar * Δ ^ 2) ≤
          2 * errA ker CG Mt * (σ * L) := by
        have := mul_le_mul_of_nonneg_left (add_le_add g2 g3) hA
        linarith
      have g6 : errB ker CG Mt * (cSM * Mt * Q) ≤
          P * (errB ker CG Mt * (cSM * Mt)) * (σ * L) := by
        have h0 : 0 ≤ errB ker CG Mt * (cSM * Mt) := mul_nonneg hB (mul_nonneg hsm hMt)
        have := mul_le_mul_of_nonneg_left hQσ h0
        linarith
      have g7 : KG * (σ * L) ≤ ((j₂ + 1 - j₁ : ℕ) : ℝ) * (lam' / 8) := by
        have : KG * (σ * L) = σ * KG * L := by ring
        rw [this]
        calc σ * KG * L ≤ lamL / 160 * L := mul_le_mul_of_nonneg_right hσK hL0.le
          _ = L / 20 * (lamL / 8) := by ring
          _ ≤ ((j₂ + 1 - j₁ : ℕ) : ℝ) * (lam' / 8) :=
              mul_le_mul hJ (by linarith) (by positivity) (by positivity)
      have : KG * (σ * L) = (P + 1) * (Zc * cCar ker) * (σ * L) +
          2 * errA ker CG Mt * (σ * L) + P * (errB ker CG Mt * (cSM * Mt)) * (σ * L) := by
        simp only [KG]; ring
      linarith)
  -- conclusion
  have hk1' : LR / 2 ≤ (k₁ : ℝ) + 1 := k₁_lower hh hhR hLR0 hk1
  have hfin' : 9 / 64 * lamL ^ 2 * (LR / 2) ≤ B' * Q := by
    have h1 : lamL ^ 2 ≤ lam' ^ 2 := pow_le_pow_left₀ hlamL0.le hlam' 2
    have h2 : 9 / 64 * lamL ^ 2 * (LR / 2) ≤ 9 / 64 * lam' ^ 2 * ((k₁ : ℝ) + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hk1' (by positivity)
        (by positivity)
    have : 39 * Cb * cEta ^ 2 * Q ≤ B' * Q :=
      mul_le_mul_of_nonneg_right (by simp only [B']; linarith) hQ0
    linarith
  have hc₀L : c₀ * LR ≤ Iu := annulus_final hlamL0 hB' hCP0 hσ0 hCext hLR hfin' hQ
  have hcc : c ≤ c₀ := min_le_right _ _
  calc c * h ^ 2 * LR ≤ c₀ * h ^ 2 * LR := by
        have := mul_le_mul_of_nonneg_right hcc (mul_nonneg hh2.le hLR0.le)
        linarith
    _ = h ^ 2 * (c₀ * LR) := by ring
    _ ≤ h ^ 2 * Iu := mul_le_mul_of_nonneg_left hc₀L hh2.le
    _ ≤ Dd + h ^ 2 * Iu := by linarith

end ClampedCone
