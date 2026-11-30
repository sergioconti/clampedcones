/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Carleson
import ClampedCone.Tools.Amplitude
import ClampedCone.FvK.Annuli
import ClampedCone.FvK.Scales
import ClampedCone.FvK.Chain
import ClampedCone.FvK.Extension
import ClampedCone.FvK.Part6
/-!
# Proof of [CC] Theorem 3.1 (FvK lower bound)

`fvk_lower_bound_lobe`: the lower bound for `h` below a threshold, for a cone whose lobe
functional with the weight `η_0 = etaR 0` is `λ ≠ 0`. The proof follows [CC] §6:
Step 1 (extension `U = χ₈ f`, `W = χ₈ w`: `FvK/Extension`, `FvK/Membrane`, `FvK/Part2`),
Step 2 (`FvK/Annuli`, `FvK/Scales`), Step 3 (no slope bound is used: the test functions
`ψ_{k,m} = μ_k ζ(∇U_m)` enter only through `|ψ_{k,m}| ≤ Z μ_k`), Step 4 (refinement:
`abs_refM_le`; membrane: `abs_memM_le`; created charge: `charge_sumM`, from the `L¹` form
`carleson_L1` of [CC] Theorem 4.5), Step 5 (top scale, `abs_topM_le`), Step 6 (`chain_abstract`,
`core_boundM`). The iterated mollification stops at a finest index `N`, which is sent to `∞` at
the end (`tendsto_finestRem`; see `FORMALIZATION-NOTES.md`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

theorem fvk_lower_bound_lobe (C : FvKCone) {b : E2 → E2} (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : ∀ u : E2 → ℝ, ContDiff ℝ 2 u → (∀ x : E2, 1 / 2 < ‖x‖ → ‖x‖ < 3 → u x = C.f x) →
      lobe b (etaR 0) u = lam) :
    ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ), Admissible C w f →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy h w f := by
  obtain ⟨B, B', Z, Z', hB, hB', hZ, hZ'⟩ := b_boundsM hb hbc
  obtain ⟨M, hM0, hM⟩ := abs_pd_etaR_le
  obtain ⟨c₂, hc₂0, hc₂⟩ := hess_Pm_bound stdKernel
  obtain ⟨c₁, hc₁0, hc₁⟩ := Charge.abs_pd_Pm_le stdKernel
  obtain ⟨K, hK0, hK⟩ := fcReg_hess_le C
  obtain ⟨Cext, hCext0, hCext⟩ := extF_hessSq C
  obtain ⟨Cch, hCch0, hcore⟩ := core_boundM stdKernel hb hB hB' hZ hM hc₁ hc₁0 hc₂ hc₂0
    (K := K)
  have hZ0 : 0 ≤ Z := le_trans (abs_nonneg _) (hZ 0)
  -- constants (opaque)
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 156 * B ^ 2 * M ^ 2 := ⟨_, rfl⟩
  have hQ : 0 ≤ Q := by rw [hQdef]; positivity
  obtain ⟨A3, hA3def⟩ : ∃ A3 : ℝ, A3 = 8 * c₂ * (2 * c₁ * Z) := ⟨_, rfl⟩
  have hA3 : 0 ≤ A3 := by rw [hA3def]; positivity
  obtain ⟨C₂, hC₂def⟩ : ∃ C₂ : ℝ, C₂ = max 1 (max (4 * (2 * M * Z) * (5 + 5 * Cext + 256 * K ^ 2) /
      lam) (8 * (18 * Z * M) * (1 + Cext) / lam)) := ⟨_, rfl⟩
  have hC₂1 : 1 ≤ C₂ := hC₂def ▸ le_max_left _ _
  have hC₂a : 4 * (2 * M * Z) * (5 + 5 * Cext + 256 * K ^ 2) / lam ≤ C₂ :=
    hC₂def ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hC₂b : 8 * (18 * Z * M) * (1 + Cext) / lam ≤ C₂ :=
    hC₂def ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min 1 (min (lam / (320 * (Cch + 1)))
      (9 * lam ^ 2 / (256 * (Q + 1)))) := ⟨_, rfl⟩
  have hc1 : c ≤ 1 := hcdef ▸ min_le_left _ _
  have hc2 : c ≤ lam / (320 * (Cch + 1)) := hcdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ 9 * lam ^ 2 / (256 * (Q + 1)) :=
    hcdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hc : 0 < c := hcdef ▸ lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨Lbig, hLbdef⟩ : ∃ Lbig : ℝ, Lbig = max 1 (max (320 * Cch * (Cext + 1) / lam)
      (256 * (Q * Cext + 1) / (9 * lam ^ 2))) := ⟨_, rfl⟩
  have hLb2 : 320 * Cch * (Cext + 1) / lam ≤ Lbig :=
    hLbdef ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hLb3 : 256 * (Q * Cext + 1) / (9 * lam ^ 2) ≤ Lbig :=
    hLbdef ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨δ₃, hδ₃def⟩ : ∃ δ₃ : ℝ, δ₃ = lam / (8 * (A3 * √c + 1)) := ⟨_, rfl⟩
  have hδ₃ : 0 < δ₃ := by rw [hδ₃def]; positivity
  -- the conditions for small `h`
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (1 ≤ log (1 / h) ∧ jOne C₂ h ≤ jTwo h ∧
        log (1 / h) / 20 ≤ ((jTwo h - jOne C₂ h + 1 : ℕ) : ℝ) ∧
        (1 / 2 : ℝ) ^ jOne C₂ h ≤ 1 / (C₂ * log (1 / h)) ∧
        (4 : ℝ) ^ jTwo h ≤ h ^ (-(1 / 4 : ℝ)) ∧ (2 : ℝ) ^ kOne h ≤ h ^ (-(1 / 2 : ℝ)) ∧
        log (1 / h) ≤ ((kOne h + 1 : ℕ) : ℝ) * (2 * log 2) ∧
        (4 : ℝ) ^ (kOne h + jTwo h) ≤ h ^ (-(5 / 4 : ℝ)) ∧
        (1 / 2 : ℝ) ^ jOne C₂ h ≤ 1 / 8) ∧
      log (1 / h) * h ^ (1 / 4 : ℝ) < δ₃ ∧ Lbig ≤ log (1 / h) :=
    (scales_eventually hC₂1).and (((tendsto_order.1 tendsto_log_mul_rpow_quarter).2 δ₃ hδ₃).and
      (tendsto_log_one_div.eventually (eventually_ge_atTop Lbig)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨h₀, hh₀, hev⟩ := hev
  refine ⟨c, hc, h₀, hh₀, fun h hh hhh₀ w f hadm => ?_⟩
  have hdist : dist h 0 < h₀ := by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact hhh₀
  obtain ⟨⟨hL1, hj, hcard, hj1, h4j, h2k, hLk, -, hj8⟩, hE2, hLbig⟩ := hev hdist hh
  generalize hLdef : log (1 / h) = L at hL1 hcard hj1 hLk hE2 hLbig
  generalize hk₁def : kOne h = k₁ at h2k hLk
  generalize hj₁def : jOne C₂ h = j₁ at hj hcard hj1 hj8
  generalize hj₂def : jTwo h = j₂ at hj hcard h4j
  have hL0 : 0 < L := by linarith
  by_contra hlt
  push Not at hlt
  rw [energy_eqM hadm.w_smooth hadm.f_smooth,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
  have hB1 : ∀ {u : E2 → ℝ}, Continuous u → IntegrableOn u (ball (0 : E2) 1) := fun hu =>
    (hu.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
      ball_subset_closedBall
  have hcS : Continuous (strainSq w f) :=
    continuous_strainSq hadm.w_smooth (hadm.f_smooth.of_le (by norm_num))
  have hcH : Continuous (hessSq f) := continuous_hessSq hadm.f_smooth
  rw [integral_add (hB1 hcS) ((hB1 hcH).const_mul _), integral_const_mul] at hlt
  generalize hSdef : ∫ x in ball 0 1, strainSq w f x = Sint at hlt
  generalize hHdef : ∫ x in ball 0 1, hessSq f x = Hint at hlt
  have hS0' : 0 ≤ Sint := hSdef ▸ setIntegral_nonneg measurableSet_ball
    fun x _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH0 : 0 ≤ Hint := hHdef ▸ setIntegral_nonneg measurableSet_ball fun x _ => hessSq_nonneg f x
  have hh2 : 0 < h ^ 2 := by positivity
  have hhH : 0 ≤ h ^ 2 * Hint := mul_nonneg hh2.le hH0
  have hSs : Sint ≤ c * h ^ 2 * L := by linarith
  have hHs : Hint ≤ c * L := by
    have e : h ^ 2 * (c * L) = c * h ^ 2 * L := by ring
    have : h ^ 2 * Hint ≤ h ^ 2 * (c * L) := by linarith
    exact le_of_mul_le_mul_left this hh2
  -- the data of the core estimate
  obtain ⟨hU, hUc⟩ := contDiff_extF hadm.f_smooth
  have hS : ∀ φ : E2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x : E2, 3 < ‖x‖ → φ x = 0) →
      |∫ x, φ x * hessDet (extF f) x| ≤ √Sint * √(∫ x in ball 0 1, hessSq φ x) :=
    fun φ hφ hφc h3 => hSdef ▸ abs_integral_mul_hessDet_ext_le stdKernel hadm hφ hφc h3
  have hH : ∫ x, hessSq (extF f) x ≤ Hint + Cext := hHdef ▸ hCext hadm
  have hHL : Hint + Cext ≤ c * L + Cext := by linarith
  have hlamũ : lobe b (etaR 0) (fcReg C) = lam :=
    hlam _ (contDiff_fcReg C) fun x h1 _ => (fcReg_eventually C h1).eq_of_nhds
  obtain ⟨N, hrN, hNN⟩ := (((tendsto_finestRem stdKernel hU hUc).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
    (eventually_ge_atTop (k₁ + j₂ + 2))).exists
  -- the numerical conditions
  have hj₁2 : 2 ≤ j₁ := by
    by_contra hlt2
    push Not at hlt2
    have : (1 / 2 : ℝ) ^ 1 ≤ (1 / 2) ^ j₁ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hqL : (1 / 2 : ℝ) ^ j₁ * L ≤ 1 / C₂ := by
    have := mul_le_mul_of_nonneg_right hj1 hL0.le
    have e : 1 / (C₂ * L) * L = 1 / C₂ := by field_simp
    linarith
  have hq0 : (0 : ℝ) ≤ (1 / 2) ^ j₁ := by positivity
  have c1 := arith_top (A1 := 2 * M * Z) (K := K) (by positivity) hCext0 hc1 hL1 hHL hq0 hqL
    hC₂a hC₂1 hlam0
  have c2 := arith_ref (A2 := 18 * Z * M) (by positivity) hCext0 hc1 hL1 hHL hq0 hqL hC₂b hC₂1
    hlam0
  have hSle : √Sint ≤ h * (√c * √L) := by
    rw [← Real.sqrt_mul hc.le, ← Real.sqrt_sq hh.le, ← Real.sqrt_mul (sq_nonneg h)]
    have e : h ^ 2 * (c * L) = c * h ^ 2 * L := by ring
    exact Real.sqrt_le_sqrt (by linarith)
  have c3 := arith_mem hA3 hc.le hh hL1 hSle (by positivity) (mul_pow_le_rpow hh h2k h4j) hE2
    hδ₃def hlam0
  rw [hA3def] at c3
  have c4 := arith_charge (card := ((j₂ - j₁ + 1 : ℕ) : ℝ)) hCch0 hlam0 hL0 hHL hc2
    (hLb2.trans hLbig) hcard
  have hfin := hcore hU hUc (contDiff_fcReg C)
    (fun x h1 h2 a => pd_extF_eq_fcReg hadm h1 h2 a) hK hlamũ hlam0 (Real.sqrt_nonneg _) hS hH hrN
    hj hj₁2 (by omega) (by linarith) (by linarith) c3 c4
  -- conclusion
  have hk1 : L ≤ 2 * ((k₁ : ℝ) + 1) := by
    have hlog : log 2 < 1 := by linarith [log_two_lt_d9]
    have : ((k₁ + 1 : ℕ) : ℝ) * (2 * log 2) ≤ ((k₁ + 1 : ℕ) : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    push_cast at this hLk
    linarith
  rw [← hQdef] at hfin
  exact arith_final hQ hlam0 hL0 hc3 (hLb3.trans hLbig) hk1 hfin hHL

end ClampedCone
