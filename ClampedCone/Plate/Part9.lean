/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Part8
/-!
# Proof of [CC] Theorem 2.1, part 9: the extension satisfies the standing hypotheses

[CC] §7.2, Steps 1 and 3 for `U = χ₈ u` (`extU`): (U2) `|DU|² ≤ 4 + 2d²`, the automatic slope
bound `|DU_m|² ≤ 4 + 2 ‖Ω_m‖_∞ ‖χ₂ d‖₂²` on `B̄₂` (`slope_ext`), the mean slope bound on all
balls (`avg_ext`), the metric bound `|g - Id| ≤ 3e(3+e)` on `B₄` with `e = χ₂ d` (`met_ext`), and
the comparison map `V = y_c` (regularized at the origin) for the top scale (`cone_top`,
`cone_grad`, `cone_lam`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Plate

variable {C : NLCone} {u : Fin 3 → E2 → ℝ}

theorem normSq_gradU_eq_sum (V : Fin 3 → E2 → ℝ) (y : E2) :
    ‖gradU V y‖ ^ 2 = ∑ ι, gradF V ι y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [gradU, gradF, sq_abs]

/-- (U2): `|DU|² ≤ 4 + 2 C_d + 2 D₂` on `ℝ²`, and `|DU|² ≤ 4 + 2 D₂` on `B₄`. -/
theorem gradF_ext_sq_le (h : AdmissibleN C u) {Cd : ℝ} (hCd : ∀ x : E2, 1 ≤ ‖x‖ → dU u x ^ 2 ≤ Cd)
    (y : E2) : ∑ ι, gradF (extU u) ι y ^ 2 ≤ 4 + 2 * Cd + 2 * D2 u y ∧
      (‖y‖ < 4 → ∑ ι, gradF (extU u) ι y ^ 2 ≤ 4 + 2 * D2 u y) := by
  have h1 := normSq_le_dO (gradU (extU u) y)
  rw [normSq_gradU_eq_sum] at h1
  have h2 := dU_sq_le h hCd y
  have hd : dU u y = dO (gradU (extU u) y) := rfl
  rw [← hd] at h1
  have hCd0 : 0 ≤ Cd := le_trans (sq_nonneg _) (hCd (EuclideanSpace.single 0 1) (by simp))
  have hind : {y : E2 | 4 ≤ ‖y‖}.indicator (1 : E2 → ℝ) y ≤ 1 := by
    by_cases hy : y ∈ {y : E2 | 4 ≤ ‖y‖} <;> simp [hy]
  refine ⟨?_, fun hy => ?_⟩
  · have := mul_le_mul_of_nonneg_left hind hCd0
    linarith
  · have : {y : E2 | 4 ≤ ‖y‖}.indicator (1 : E2 → ℝ) y = 0 := by
      rw [indicator_of_notMem]; simp only [mem_ofPred_eq, not_le]; exact hy
    rw [this, mul_zero, add_zero] at h2
    linarith

theorem isCc_D2' (h : AdmissibleN C u) : Continuous (D2 u) ∧ HasCompactSupport (D2 u) :=
  isCc_D2 h.u_smooth

/-- The automatic slope bound ([CC] §7.2, Step 3). -/
theorem slope_ext (ker : Kernel) (h : AdmissibleN C u) {Cd : ℝ}
    (hCd : ∀ x : E2, 1 ≤ ‖x‖ → dU u x ^ 2 ≤ Cd) {m N : ℕ} (hm : m < N) {x : E2} (hx : ‖x‖ ≤ 2) :
    ‖gradU (PmF ker m N (extU u)) x‖ ^ 2 ≤ 4 + 2 * (cOm ker * 4 ^ m) * ∫ y, D2 u y := by
  obtain ⟨hcΩ, hΩ⟩ := om_spec ker
  obtain ⟨hs, h0, -, hint1, -, hsup0, -⟩ := hΩ m N
  have hΩc := hasCompactSupport_OmK ker m N
  have hU : ∀ α, ContDiff ℝ 2 (extU u α) := fun α => (contDiff_extU h.u_smooth α).1
  have hg : ∀ ι : Fin 2 × Fin 3, Continuous (gradF (extU u) ι) := fun ι =>
    continuous_pd_of_C1 ((hU ι.2).of_le (by norm_num)) ι.1
  have e1 : ∀ ι : Fin 2 × Fin 3, gradF (PmF ker m N (extU u)) ι x =
      Pm ker m N (gradF (extU u) ι) x := fun ι => by
    simp only [gradF, PmF]; rw [pd_Pm ker m N ((hU ι.2).of_le (by norm_num)) ι.1]
  have hb : ∀ ι, (gradF (PmF ker m N (extU u)) ι x) ^ 2 ≤
      ∫ y, OmK ker m N y * gradF (extU u) ι (x - y) ^ 2 := fun ι => by
    rw [e1]
    have h1 := abs_Pm_le_integral ker hm (hg ι) x
    have h2 := sq_kernelInt_le hs.continuous hΩc h0 (hg ι).abs (fun _ => abs_nonneg _) x
    rw [hint1, one_mul] at h2
    simp only [sq_abs] at h2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h3
    exact h3.trans h2
  have hi : ∀ ι : Fin 2 × Fin 3, Integrable fun y => OmK ker m N y * gradF (extU u) ι (x - y) ^ 2 :=
    fun ι => Continuous.integrable_of_hasCompactSupport
      (hs.continuous.mul (((hg ι).comp (continuous_const.sub continuous_id)).pow 2)) hΩc.mul_right
  obtain ⟨hD2c, hD2s⟩ := isCc_D2' h
  have hiD : Integrable fun y => OmK ker m N y * (4 + 2 * D2 u (x - y)) :=
    (hs.continuous.mul (continuous_const.add (continuous_const.mul
      (hD2c.comp (continuous_const.sub continuous_id))))).integrable_of_hasCompactSupport
      hΩc.mul_right
  rw [normSq_gradU_eq_sum]
  calc ∑ ι, gradF (PmF ker m N (extU u)) ι x ^ 2
      ≤ ∑ ι, ∫ y, OmK ker m N y * gradF (extU u) ι (x - y) ^ 2 := Finset.sum_le_sum fun ι _ => hb ι
    _ = ∫ y, OmK ker m N y * ∑ ι, gradF (extU u) ι (x - y) ^ 2 := by
        rw [← integral_finsetSum _ fun ι _ => hi ι]
        congr 1; funext y; rw [Finset.mul_sum]
    _ ≤ ∫ y, OmK ker m N y * (4 + 2 * D2 u (x - y)) := by
        have hI : Integrable fun y => OmK ker m N y * ∑ ι, gradF (extU u) ι (x - y) ^ 2 := by
          have ef : (fun y => OmK ker m N y * ∑ ι, gradF (extU u) ι (x - y) ^ 2) =
              fun y => ∑ ι, OmK ker m N y * gradF (extU u) ι (x - y) ^ 2 := by
            funext y; rw [Finset.mul_sum]
          rw [ef]; exact integrable_finsetSum _ fun ι _ => hi ι
        refine integral_mono hI hiD fun y => ?_
        by_cases hy : OmK ker m N y = 0
        · simp [hy]
        · have hy' : ‖y‖ ≤ epsM m / 2 := by
            simpa using tsupport_OmK_subset ker m N (subset_tsupport _ hy)
          exact mul_le_mul_of_nonneg_left ((gradF_ext_sq_le h hCd (x - y)).2
            (norm_sub_lt_four hx hy')) (h0 y)
    _ = 4 + 2 * ∫ y, OmK ker m N y * D2 u (x - y) := by
        have e : (fun y => OmK ker m N y * (4 + 2 * D2 u (x - y))) =
            fun y => 4 * OmK ker m N y + 2 * (OmK ker m N y * D2 u (x - y)) := by
          funext y; ring
        have j1 : Integrable fun y => 4 * OmK ker m N y :=
          (hs.continuous.integrable_of_hasCompactSupport hΩc).const_mul 4
        have j2 : Integrable fun y => 2 * (OmK ker m N y * D2 u (x - y)) :=
          (Continuous.integrable_of_hasCompactSupport
            (hs.continuous.mul (hD2c.comp (continuous_const.sub continuous_id)))
            hΩc.mul_right).const_mul 2
        rw [e, integral_add j1 j2, integral_const_mul, integral_const_mul, hint1, mul_one]
    _ ≤ 4 + 2 * (cOm ker * 4 ^ m) * ∫ y, D2 u y := by
        have := kernelInt_le_sup hsup0 h0 hD2c hD2s (D2_nonneg u) x
        linarith

theorem measureReal_ball_eq_pi (x : E2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = π * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal pi_pos.le]
  ring

/-- The mean slope bound on all balls ([CC] §7.2, Step 3). -/
theorem avg_ext (h : AdmissibleN C u) {Cd : ℝ} (hCd : ∀ x : E2, 1 ≤ ‖x‖ → dU u x ^ 2 ≤ Cd)
    (m : ℕ) (x : E2) :
    ⨍ y in ball x (epsM m / 2), ∑ ι, gradF (extU u) ι y ^ 2 ≤
      4 + 2 * Cd + 3 * 4 ^ m * ∫ y, D2 u y := by
  have hε := epsM_pos m
  set r := epsM m / 2
  have hr : 0 < r := by positivity
  have hv : volume.real (ball x r) = π * r ^ 2 := measureReal_ball_eq_pi x hr.le
  have hvp : 0 < volume.real (ball x r) := by rw [hv]; positivity
  have hU : ∀ α, ContDiff ℝ 2 (extU u α) := fun α => (contDiff_extU h.u_smooth α).1
  have hf : Continuous fun y => ∑ ι, gradF (extU u) ι y ^ 2 :=
    continuous_finsetSum _ fun ι _ =>
      (continuous_pd_of_C1 ((hU ι.2).of_le (by norm_num)) ι.1).pow 2
  obtain ⟨hD2c, hD2s⟩ := isCc_D2' h
  have hD2i : Integrable (D2 u) := hD2c.integrable_of_hasCompactSupport hD2s
  have hB : ∀ {g : E2 → ℝ}, Continuous g → IntegrableOn g (ball x r) := fun hg =>
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hD : ∫ y in ball x r, D2 u y ≤ ∫ y, D2 u y :=
    setIntegral_le_integral hD2i (Eventually.of_forall (D2_nonneg u))
  have h1 : ∫ y in ball x r, ∑ ι, gradF (extU u) ι y ^ 2 ≤
      (4 + 2 * Cd) * volume.real (ball x r) + 2 * ∫ y, D2 u y := by
    have j1 : IntegrableOn (fun _ : E2 => 4 + 2 * Cd) (ball x r) :=
      integrableOn_const (volume_ball_ne_top x r)
    have j2 : IntegrableOn (fun y => 2 * D2 u y) (ball x r) := (hB hD2c).const_mul 2
    calc ∫ y in ball x r, ∑ ι, gradF (extU u) ι y ^ 2 ≤ ∫ y in ball x r,
        (4 + 2 * Cd + 2 * D2 u y) :=
          setIntegral_mono_on (hB hf) (j1.add j2) measurableSet_ball fun y _ =>
            (gradF_ext_sq_le h hCd y).1
      _ = (4 + 2 * Cd) * volume.real (ball x r) + 2 * ∫ y in ball x r, D2 u y := by
          rw [integral_add j1 j2, setIntegral_const, smul_eq_mul, integral_const_mul, mul_comm]
      _ ≤ _ := by linarith
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvp]
  have hpi := Real.pi_gt_three
  have hq : (1 / 4 : ℝ) ^ m * 4 ^ m = 1 := by rw [← mul_pow]; norm_num
  have hr2 : r ^ 2 = (1 / 4) ^ m / 4 := by
    simp only [r, epsM]; rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
  have hDn : 0 ≤ ∫ y, D2 u y := integral_nonneg (D2_nonneg u)
  have key : 2 * ∫ y, D2 u y ≤ volume.real (ball x r) * (3 * 4 ^ m * ∫ y, D2 u y) := by
    rw [hv, hr2]
    rw [show π * ((1 / 4) ^ m / 4) * (3 * 4 ^ m * ∫ y, D2 u y) =
      3 * π / 4 * ((1 / 4) ^ m * 4 ^ m) * ∫ y, D2 u y by ring, hq, mul_one]
    nlinarith
  nlinarith

/-- `e = χ₂ d`. -/
def eExt (u : Fin 3 → E2 → ℝ) (y : E2) : ℝ := chi2 y * dU u y

theorem eExt_props (h : AdmissibleN C u) : Continuous (eExt u) ∧ HasCompactSupport (eExt u) ∧
    (∀ y, 0 ≤ eExt u y) ∧ (∫ y, eExt u y ^ 2) = ∫ y, D2 u y := by
  refine ⟨chi2.continuous.mul (continuous_dU h.u_smooth), chi2.hasCompactSupport.mul_right,
    fun y => mul_nonneg (chi2.nonneg' y) (dU_nonneg u y), ?_⟩
  rfl

/-- The metric bound `|g - Id| ≤ 3e(3+e)` on `B₄` ([CC] §7.2, Step 1). -/
theorem met_ext (h : AdmissibleN C u) {Cd : ℝ} (hCd : ∀ x : E2, 1 ≤ ‖x‖ → dU u x ^ 2 ≤ Cd)
    {y : E2} (hy : ‖y‖ < 4) (a b : Fin 2) :
    |gmet (extU u) a b y - kron a b| ≤ 3 * eExt u y * (3 + eExt u y) := by
  rw [gmet_eq_gm]
  refine (abs_gm_sub_le _ a b).trans ?_
  have hd : dO (gradU (extU u) y) = dU u y := rfl
  rw [hd]
  have h2 := dU_sq_le h hCd y
  have : {y : E2 | 4 ≤ ‖y‖}.indicator (1 : E2 → ℝ) y = 0 := by
    rw [indicator_of_notMem]; simp only [mem_ofPred_eq, not_le]; exact hy
  rw [this, mul_zero, add_zero] at h2
  have he0 : 0 ≤ eExt u y := mul_nonneg (chi2.nonneg' y) (dU_nonneg u y)
  have hd0 := dU_nonneg u y
  have hle : dU u y ≤ eExt u y := by
    have : D2 u y = eExt u y ^ 2 := rfl
    rw [this] at h2
    exact (pow_le_pow_iff_left₀ hd0 he0 two_ne_zero).1 h2
  nlinarith

/-! ### The comparison map for the top scale -/

theorem eq_on_sphere {f g : E2 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : E2, 1 < ‖y‖ → ‖y‖ < 4 → f y = g y) {x : E2} (hx : ‖x‖ = 1) : f x = g x := by
  have ht : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 2)) • x) atTop (𝓝 x) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).const_add 1 |>.smul_const x
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_zero, one_smul] at this
    refine this.congr fun n => ?_
    congr 2; ring
  refine (isClosed_eq hf hg).mem_of_tendsto ht (Eventually.of_forall fun n => h _ ?_ ?_)
  · rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  · rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [n.cast_nonneg (α := ℝ)]
    linarith

theorem cone_top (h : AdmissibleN C u) : ∀ x ∈ topT,
    (∀ ι, gradU (extU u) x ι = gradU C.yR x ι) ∧ ∀ i ι, d2U (extU u) i ι x = d2U C.yR i ι x := by
  have hU : ∀ α, ContDiff ℝ 2 (extU u α) := fun α => (contDiff_extU h.u_smooth α).1
  have hV : ∀ α, ContDiff ℝ 2 (C.yR α) := fun α => C.contDiff_yR α
  have hout : ∀ y : E2, 1 < ‖y‖ → ‖y‖ < 4 → (∀ ι : Idx, gradU (extU u) y ι = gradU C.yR y ι) ∧
      ∀ i ι, d2U (extU u) i ι y = d2U C.yR i ι y := fun y h1 h4 => by
    have e1 : ∀ α, extU u α =ᶠ[𝓝 y] C.yR α := fun α =>
      (extU_eventually_cone h h1 h4 α).trans (gReg_eventually (C.y α) (by linarith)).symm
    exact ⟨fun ι => by rw [gradU_apply, gradU_apply, pd_congr (e1 ι.2)],
      fun i ι => by unfold d2U; rw [pd_pd_congr (e1 ι.2)]⟩
  intro x hx
  rcases hx.1.lt_or_eq with h1 | h1
  · exact hout x h1 (by linarith [hx.2])
  · have hx1 : ‖x‖ = 1 := h1.symm
    refine ⟨fun ι => ?_, fun i ι => ?_⟩
    · simp only [gradU_apply]
      exact eq_on_sphere (continuous_pd_of_C1 ((hU ι.2).of_le (by norm_num)) ι.1)
        (continuous_pd_of_C1 ((hV ι.2).of_le (by norm_num)) ι.1)
        (fun y h1 h4 => by have := (hout y h1 h4).1 ι; simpa [gradU_apply] using this) hx1
    · exact eq_on_sphere (continuous_pd_pd (hU ι.2) i ι.1) (continuous_pd_pd (hV ι.2) i ι.1)
        (fun y h1 h4 => (hout y h1 h4).2 i ι) hx1

theorem cone_grad : ∀ x ∈ topT, ‖gradU C.yR x‖ ≤ √5 := by
  intro x hx
  have hx0 : x ≠ 0 := fun h0 => by have := hx.1; rw [h0, norm_zero] at this; linarith
  have e1 : ∀ α, C.yR α =ᶠ[𝓝 x] C.y α := fun α => gReg_eventually (C.y α) (by linarith [hx.1])
  have hgm : ∀ a, gm (gradU C.yR x) a a = 1 := fun a => by
    simp only [gm, gradU_apply]
    rw [show (∑ α : Fin 3, pd a (C.yR α) x * pd a (C.yR α) x) =
      ∑ α, pd a (C.y α) x * pd a (C.y α) x from Finset.sum_congr rfl fun α _ => by
        rw [pd_congr (e1 α)], C.isom x hx0 a a]
    simp
  refine Real.le_sqrt_of_sq_le ?_
  rw [normSq_eq_sum, Fin.sum_univ_two, hgm, hgm]; norm_num

theorem cone_lam {b₀ : E3 → E3} {lam : ℝ}
    (hlam : ∀ U : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (U α)) →
      (∀ α, ∀ x : E2, 1 / 2 < ‖x‖ → ‖x‖ < 3 → U α x = C.y α x) →
        lobeN (bP b₀) (etaR 0) U = lam) :
    lobeN (bP b₀) (etaR 0) C.yR = lam :=
  hlam C.yR (fun α => C.contDiff_yR α) fun α _x h1 _ => (gReg_eventually (C.y α) h1).eq_of_nhds

end ClampedCone.Plate
