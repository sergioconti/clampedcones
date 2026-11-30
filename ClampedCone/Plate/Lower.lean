/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Carleson
import ClampedCone.Tools.Amplitude
import ClampedCone.Tools.Moments
import ClampedCone.FvK.Annuli
import ClampedCone.FvK.Scales
import ClampedCone.FvK.Chain
import ClampedCone.Plate.Gauss
import ClampedCone.Lobe.PlateBall
import ClampedCone.Plate.Extension
import ClampedCone.Plate.Part10
/-!
# Proof of [CC] Theorem 2.1 (nonlinear plates): conclusion

`nl_lower_bound_lobe`: let `b₀` have radial curl on the shell `{1/2 ≤ |e| ≤ 3}`, and let `λ > 0`
be the value of the lobe functional `Λ_{η₀}` (field `bP b₀`, weight `η₀ = etaR 0`) on every `C²`
map that agrees with the cone on `{1/2 < |x| < 3}`. Then `E_h(u) ≥ c h² log(1/h)` for all
admissible `C²` maps `u` and `0 < h < h₀`. Such `b₀` and `λ` are provided by [CC] Lemma 5.2(ii)
(`lobeN_nonNeutral`, used in `LowerBounds`).

The proof follows [CC] §7.2: Step 1 (extension `U = χ₈ u`, (U1)–(U4); `Plate/Extension`,
`Plate/Distance`; the splitting `g - Id = G₁ + G₂` is replaced by the pointwise bound
`|g - Id| ≤ 3e(3+e)`), Step 3 (automatic slope bound), Step 4 (refinement with
`abs_lobeN_sub_le_K`; membrane; created charge per component; Gauss-formula error with
`gauss_formula`, `hess_cov_le_varB` and `second_moments_loc`), Steps 5–6 (`chain_core`,
`sq_lobeN_le_K`).

Structure (namespace `ClampedCone.Plate`): `Part1`–`Part2` (tools for `P_{[m,N)}`, membrane
identity), `Part3` (constants, standing hypotheses `Setup`, octave splitting), `Part4`
(refinement and membrane terms), `Part5` (created charge), `Part6` (Gauss-formula error), `Part7`
(sums over the octaves), `Part8` (top scale, chain for an abstract map: `chain_core`), `Part9`
(the extension `U = χ₈ u` satisfies `Setup`), `Part10` (powers of `h`). Here: the choice of the
constants `σ`, `C₂`, `h₀`, of the finest index `N` with `r_N(U^α) ≤ 1` (see
`FORMALIZATION-NOTES.md`), and the conclusion.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

set_option maxHeartbeats 2000000 in -- a long proof with many constants
theorem nl_lower_bound_lobe (C : NLCone) {b₀ : E3 → E3} (hb₀ : ContDiff ℝ ∞ b₀)
    (hb₀c : HasCompactSupport b₀)
    (hrad : ∀ e : E3, 1 / 2 ≤ ‖e‖ → ‖e‖ ≤ 3 → cross3 (curl3 b₀ e) e = 0)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : ∀ U : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (U α)) →
      (∀ α, ∀ x : E2, 1 / 2 < ‖x‖ → ‖x‖ < 3 → U α x = C.y α x) →
        lobeN (bP b₀) (etaR 0) U = lam) :
    ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ u : Fin 3 → E2 → ℝ, AdmissibleN C u →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyN h u := by
  open Plate in
  -- constants
  set ker := stdKernel
  obtain ⟨Zc, CG, CL, Cb, hF⟩ := exists_fieldC hb₀ hb₀c hrad
  obtain ⟨Cext, hCext0, hCext⟩ := extU_hessSqU C
  obtain ⟨Cd, hCd0, hCd⟩ := dU_le_out C
  set Mt := 5 + 2 * Cd
  have hMt : 0 ≤ Mt := by positivity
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
  set KG := 5 * (Zc * cCar ker) + 2 * errA ker CG Mt + 2 * (errB ker CG Mt * (cSM * Mt))
  have hKG : 0 ≤ KG := by positivity
  set σ := min 1 (lam / (160 * (KG + 1)))
  have hσ0 : 0 < σ := lt_min one_pos (by positivity)
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσK : σ * KG ≤ lam / 160 := by
    have h1 : σ ≤ lam / (160 * (KG + 1)) := min_le_right _ _
    calc σ * KG ≤ lam / (160 * (KG + 1)) * KG := mul_le_mul_of_nonneg_right h1 hKG
      _ ≤ lam / (160 * (KG + 1)) * (KG + 1) := mul_le_mul_of_nonneg_left (by linarith)
          (by positivity)
      _ = lam / 160 := by field_simp
  have hcE := eta_spec.1
  have hCL := hF.CL_nn
  set C₂ := 16 + 1000 * CL * cEta / lam
  have hC₂ : 16 ≤ C₂ := by have : 0 ≤ 1000 * CL * cEta / lam := by positivity
                           linarith
  have hC₂l : 125 * (CL * cEta) ≤ lam / 8 * C₂ := by
    have e1 : lam / 8 * (1000 * CL * cEta) / lam = 125 * (CL * cEta) := by field_simp; ring
    simp only [C₂]; rw [mul_add, mul_div_assoc', e1]
    have : 0 ≤ lam / 8 * 16 := by positivity
    linarith
  set B' := 39 * Cb * cEta ^ 2 + 1
  have hB' : 0 < B' := by have := hF.Cb_nn; positivity
  set c₀ := 9 * lam ^ 2 / (128 * B')
  have hc₀ : 0 < c₀ := by positivity
  set c := min σ (c₀ / 2)
  have hc : 0 < c := lt_min hσ0 (by positivity)
  set η₀ := min (1 / (2 * cOm ker + 3)) (min 1 (lam / (800 * (cH2 ker * cP + 1))))
  have hcΩ := (om_spec ker).1
  have hc2 := (h2_spec ker).1
  have hη₀ : 0 < η₀ := lt_min (by positivity) (lt_min one_pos (by positivity))
  set L₀ := (Cext + 1) / σ + 2 * (Cext + 1) / c₀ + 1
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
      (1 / 2 : ℝ) ^ jOne C₂ h ≤ 1 / 8) ∧ L₀ ≤ log (1 / h) ∧
      |log h * h ^ (1 / 4 : ℝ) - 0| < η₀ ∧ h ∈ Ioo (0 : ℝ) 1 :=
    (scales_eventually (by linarith : (1 : ℝ) ≤ C₂)).and
        ((hT.eventually (eventually_ge_atTop L₀)).and
      (((Metric.tendsto_nhds.1 hlog) η₀ hη₀).and (Ioo_mem_nhdsGT one_pos)))
  obtain ⟨h₀, hh₀, hP⟩ := exists_h0 hev
  refine ⟨c, hc, h₀, hh₀, fun h hh hhh₀ u hadm => ?_⟩
  obtain ⟨⟨hL1, hj12, hNJ, hj1L, hr1, hr2, hk1, hr3, -⟩, hLL₀, ht, -, hh1⟩ := hP h hh hhh₀
  set L := log (1 / h)
  set k₁ := kOne h
  set j₁ := jOne C₂ h
  set j₂ := jTwo h
  set mstar := k₁ + j₂
  have hh1' : h ≤ 1 := hh1.le
  -- the energy
  rw [energyN_eq hadm.u_smooth]
  set Dd := ∫ x in ball 0 1, dO (gradU u x) ^ 2
  set Iu := ∫ x in ball 0 1, hessSqU u x
  have hDd0 : 0 ≤ Dd := setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _
  have hIu0 : 0 ≤ Iu := setIntegral_nonneg measurableSet_ball fun x _ => hessSqU_nonneg u x
  have hh2 : 0 < h ^ 2 := by positivity
  by_cases hE : σ * h ^ 2 * L ≤ Dd + h ^ 2 * Iu
  · refine ENNReal.ofReal_le_ofReal (le_trans ?_ hE)
    have : c ≤ σ := min_le_left _ _
    have hL0 : 0 ≤ L := by linarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hh2.le hL0); linarith
  push Not at hE
  have hDdσ : Dd ≤ σ * h ^ 2 * L := by have := mul_nonneg hh2.le hIu0; linarith
  have hIuσ : Iu ≤ σ * L := by
    have : h ^ 2 * Iu ≤ h ^ 2 * (σ * L) := by linarith
    exact le_of_mul_le_mul_left this hh2
  -- the extension
  set U := extU u
  set e := eExt u
  obtain ⟨he, hec, he0, heD⟩ := eExt_props hadm
  set Δ := ∫ y, e y ^ 2
  have hΔ0 : 0 ≤ Δ := integral_nonneg fun y => sq_nonneg _
  have hΔ : Δ ≤ σ * h ^ 2 * L := by
    have : Δ ≤ Dd := by rw [heD]; exact integral_D2_le hadm
    linarith
  have hU2 : ∀ α, ContDiff ℝ 2 (U α) := fun α => (contDiff_extU hadm.u_smooth α).1
  have hUc : ∀ α, HasCompactSupport (U α) := fun α => (contDiff_extU hadm.u_smooth α).2
  -- `t = L h^{1/4}` is small
  set t := L * h ^ (1 / 4 : ℝ)
  have hht : t < η₀ := by
    have : t = -(log h * h ^ (1 / 4 : ℝ)) := by simp only [t, L, log_one_div_eq]; ring
    rw [sub_zero] at ht
    rw [this]; exact (neg_le_abs _).trans_lt ht
  have hη₁ : η₀ ≤ 1 / (2 * cOm ker + 3) := min_le_left _ _
  have hη₂ : η₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η₀ ≤ lam / (800 * (cH2 ker * cP + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hL0 : 0 < L := by linarith
  have h34 := rpow_34_le_14 hh hh1'
  have h34' := rpow_34_le_one hh hh1'
  have h34p : 0 ≤ h ^ (3 / 4 : ℝ) := by positivity
  -- `4^m Δ ≤ σ h^{3/4} L` for `m ≤ m_*`
  have hpow : ∀ m ≤ mstar, (4 : ℝ) ^ m * Δ ≤ σ * (h ^ (3 / 4 : ℝ) * L) := fun m hm => by
    have := pow4_mul_sq_le hh hm hr3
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
  obtain ⟨N, hN, hrN⟩ : ∃ N, mstar < N ∧ ∀ α, finestRem ker N (U α) ≤ 1 := by
    have ev : ∀ α, ∀ᶠ N in atTop, finestRem ker N (U α) ≤ 1 := fun α =>
      (tendsto_finestRem ker (hU2 α) (hUc α)).eventually (ge_mem_nhds one_pos)
    obtain ⟨N, hN1, h0, h1, h2⟩ := ((eventually_gt_atTop mstar).and ((ev 0).and
      ((ev 1).and (ev 2)))).exists
    exact ⟨N, hN1, fun α => by fin_cases α <;> assumption⟩
  -- the standing hypotheses
  have hS : Setup ker U N mstar Mt e 0 := by
    refine ⟨hU2, hUc, hN, le_rfl, hMt, fun m hm x _ hx => ?_, fun m hm x _ => ?_, he, hec, he0,
      fun y _ hy a b => met_ext hadm (hCd hadm) hy a b⟩
    · have h1 := slope_ext ker hadm (hCd hadm) (hN.trans_le' hm) hx
      have h2 := hpowt m hm
      rw [← heD] at h1
      have h3 : 2 * (cOm ker * 4 ^ m) * Δ ≤ 2 * cOm ker * t := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * cOm ker)
        linarith
      have h4 : 2 * cOm ker * t ≤ 1 := by
        have : t ≤ 1 / (2 * cOm ker + 3) := (hht.le.trans hη₁)
        rw [le_div_iff₀ (by positivity)] at this
        have : 0 ≤ t := mul_nonneg hL0.le (by positivity)
        linarith
      linarith
    · have h1 := avg_ext hadm (hCd hadm) m x
      have h2 := hpowt m hm
      rw [← heD] at h1
      have h4 : 3 * t ≤ 1 := by
        have : t ≤ 1 / (2 * cOm ker + 3) := (hht.le.trans hη₁)
        rw [le_div_iff₀ (by positivity)] at this
        have ht0 : 0 ≤ t := mul_nonneg hL0.le (by positivity)
        have := mul_nonneg hcΩ ht0
        linarith
      simp only [Mt]; linarith
  -- the bending of `U`
  set Q := ∫ x, hessSqU U x
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => hessSqU_nonneg U x
  have hQ : Q ≤ Iu + Cext := hCext hadm
  have hσL : Cext + 1 ≤ σ * L := by
    have : (Cext + 1) / σ ≤ L := by
      have : 0 ≤ 2 * (Cext + 1) / c₀ := by positivity
      linarith
    rwa [div_le_iff₀ hσ0, mul_comm] at this
  have hQσ : Q ≤ 2 * (σ * L) := by linarith
  have hQL : Q ≤ 2 * L := by have := mul_le_mul_of_nonneg_right hσ1 hL0.le; linarith
  have hQsum : ∑ α, ∫ x, hessSq (U α) x = Q := by
    rw [← integral_finsetSum _ fun α _ =>
        (continuous_hessSq (hU2 α)).integrable_of_hasCompactSupport
      (hasCompactSupport_hessSq (hUc α))]
    rfl
  -- the scales
  have hj1s : epsM j₁ ≤ 1 / 16 := by
    have : 1 / (C₂ * L) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; have := mul_le_mul hC₂ hL1 (by norm_num)
          (by linarith); linarith
    exact hj1L.trans this
  have hεj : ∀ j, j₁ ≤ j → epsM j ≤ 1 / (C₂ * L) := fun j hj => (epsM_anti hj).trans hj1L
  have hCLc : ∀ j, j₁ ≤ j → CL * cEta * epsM j * Q ≤ 2 * (CL * cEta) / C₂ := fun j hj => by
    have h1 := hεj j hj
    have hCLE : 0 ≤ CL * cEta := by positivity
    calc CL * cEta * epsM j * Q ≤ CL * cEta * (1 / (C₂ * L)) * (2 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hCLE) hQL hQ0 (by positivity)
      _ = 2 * (CL * cEta) / C₂ := by field_simp
  have hC₂8 : 2 * (CL * cEta) / C₂ * 60 ≤ lam / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; have : 0 ≤ CL * cEta := by positivity
    linarith
  -- the chain
  have hfin := chain_core hF hS (V := C.yR) (fun α => C.contDiff_yR α) (cone_top hadm) cone_grad
    hlam0 (cone_lam hlam) (k₁ := k₁) (j₁ := j₁) (j₂ := j₂) hj12 hj1s le_rfl
    (by rw [mul_zero]; exact (epsM_pos k₁).le)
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
        have := pow_mul_le_quarter hh hj4 hr2
        calc (4 : ℝ) ^ j * 2 ^ k₁ * √Δ ≤ 4 ^ j * 2 ^ k₁ * (h * L) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 4 ^ j * 2 ^ k₁ * h * L := by ring
          _ ≤ h ^ (1 / 4 : ℝ) * L := mul_le_mul_of_nonneg_right this hL0.le
          _ = t := by ring
      have a3 : (4 : ℝ) ^ (k₁ + j) * Δ ≤ t := hpowt _ (by omega)
      have a4 : 6 * cH2 ker * cP * (12 * 4 ^ j * 2 ^ k₁ * √Δ + 4 ^ (k₁ + j) * Δ) ≤ lam / 8 := by
        have : 12 * 4 ^ j * 2 ^ k₁ * √Δ + 4 ^ (k₁ + j) * Δ ≤ 13 * t := by
          have : 12 * 4 ^ j * 2 ^ k₁ * √Δ = 12 * ((4 : ℝ) ^ j * 2 ^ k₁ * √Δ) := by ring
          linarith
        have h5 : t ≤ lam / (800 * (cH2 ker * cP + 1)) := hht.le.trans hη₃
        rw [le_div_iff₀ (by positivity)] at h5
        have h6 : 0 ≤ cH2 ker * cP := by positivity
        have h7 : 0 ≤ t := mul_nonneg hL0.le (by positivity)
        have h8 : 0 ≤ cH2 ker * cP * t := mul_nonneg h6 h7
        calc 6 * cH2 ker * cP * (12 * 4 ^ j * 2 ^ k₁ * √Δ + 4 ^ (k₁ + j) * Δ)
            ≤ 6 * cH2 ker * cP * (13 * t) := mul_le_mul_of_nonneg_left this (by positivity)
          _ ≤ lam / 8 := by linarith
      linarith)
    (fun j hj1 _ => by have := hCLc j hj1; linarith)
    (by
      have hJ : L / 20 ≤ ((j₂ + 1 - j₁ : ℕ) : ℝ) := by
        rw [show j₂ + 1 - j₁ = j₂ - j₁ + 1 by omega]; exact hNJ
      have g1 : ∑ α, ((∫ x, hessSq (U α) x) + finestRem ker N (U α)) ≤ Q + 3 := by
        rw [Finset.sum_add_distrib, hQsum]
        have : ∑ α, finestRem ker N (U α) ≤ ∑ _α : Fin 3, (1 : ℝ) :=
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
      have g4 : Zc * cCar ker *
          (∑ α, ((∫ x, hessSq (U α) x) + finestRem ker N (U α))) ≤
          5 * (Zc * cCar ker) * (σ * L) := by
        have : Q + 3 ≤ 5 * (σ * L) := by linarith
        calc Zc * cCar ker * (∑ α, ((∫ x, hessSq (U α) x) +
              finestRem ker N (U α))) ≤ Zc * cCar ker * (Q + 3) :=
              mul_le_mul_of_nonneg_left g1 (mul_nonneg hZc hcar)
          _ ≤ Zc * cCar ker * (5 * (σ * L)) := mul_le_mul_of_nonneg_left this (mul_nonneg hZc hcar)
          _ = _ := by ring
      have g5 : errA ker CG Mt * (4 ^ mstar * Δ + 16 ^ mstar * Δ ^ 2) ≤
          2 * errA ker CG Mt * (σ * L) := by
        have := mul_le_mul_of_nonneg_left (add_le_add g2 g3) hA
        linarith
      have g6 : errB ker CG Mt * (cSM * Mt * Q) ≤ 2 * (errB ker CG Mt * (cSM * Mt)) * (σ * L) := by
        have h0 : 0 ≤ errB ker CG Mt * (cSM * Mt) := mul_nonneg hB (mul_nonneg hsm hMt)
        have := mul_le_mul_of_nonneg_left hQσ h0
        linarith
      have g7 : KG * (σ * L) ≤ ((j₂ + 1 - j₁ : ℕ) : ℝ) * (lam / 8) := by
        have : KG * (σ * L) = σ * KG * L := by ring
        rw [this]
        calc σ * KG * L ≤ lam / 160 * L := mul_le_mul_of_nonneg_right hσK hL0.le
          _ = L / 20 * (lam / 8) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by positivity)
      have : KG * (σ * L) = 5 * (Zc * cCar ker) * (σ * L) + 2 * errA ker CG Mt * (σ * L) +
          2 * (errB ker CG Mt * (cSM * Mt)) * (σ * L) := by simp only [KG]; ring
      linarith)
  -- conclusion
  have hk1' : L / 2 ≤ (k₁ : ℝ) + 1 := by
    have hl2 := Real.log_two_lt_d9
    push_cast at hk1
    have hk0 : (0 : ℝ) ≤ (k₁ : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left (show 2 * log 2 ≤ 2 by linarith) hk0
    linarith
  have hfin' : 9 / 64 * lam ^ 2 * ((k₁ : ℝ) + 1) ≤ B' * Q := by
    have : 39 * Cb * cEta ^ 2 * Q ≤ B' * Q := mul_le_mul_of_nonneg_right
        (by simp only [B']; linarith) hQ0
    linarith
  have hc₀L : c₀ * L ≤ Iu + Cext := by
    have h1 : 9 / 128 * lam ^ 2 * L ≤ B' * Q := by
      have := mul_le_mul_of_nonneg_left hk1' (by positivity : (0 : ℝ) ≤ 9 / 64 * lam ^ 2)
      linarith
    have h2 : c₀ * L = 9 / 128 * lam ^ 2 * L / B' := by simp only [c₀]; field_simp
    rw [h2, div_le_iff₀ hB']
    have := mul_le_mul_of_nonneg_left hQ hB'.le
    linarith
  have hLc₀ : 2 * (Cext + 1) ≤ c₀ * L := by
    have : 2 * (Cext + 1) / c₀ ≤ L := by
      have : 0 ≤ (Cext + 1) / σ := by positivity
      linarith
    rw [div_le_iff₀ hc₀] at this; linarith
  have hIu : c₀ / 2 * L ≤ Iu := by linarith
  refine ENNReal.ofReal_le_ofReal ?_
  have hcc : c ≤ c₀ / 2 := min_le_right _ _
  calc c * h ^ 2 * L ≤ c₀ / 2 * h ^ 2 * L := by
        have := mul_le_mul_of_nonneg_right hcc (mul_nonneg hh2.le hL0.le)
        linarith
    _ = h ^ 2 * (c₀ / 2 * L) := by ring
    _ ≤ h ^ 2 * Iu := mul_le_mul_of_nonneg_left hIu hh2.le
    _ ≤ Dd + h ^ 2 * Iu := by linarith

end ClampedCone
