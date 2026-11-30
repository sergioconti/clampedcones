/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Part6
import ClampedCone.Tools.MomentsLocal
/-!
# Proof of [CC] Theorem 2.1, part 7: sums over the octaves

Summation of the one-octave bounds over `k` (and `j`): the overlap bound [CC] (6.2)
(`sum_annTp_le`), refinement and membrane terms along one chain (`sum_ref_le`, `sum_mem_le`),
and the Gauss-formula errors over all chains (`sum_errT_le`; the variance part by [CC]
Lemma 4.6 in the localized form `second_moments_loc`, with the cap `A = j - 3` on `T_k`
(`integral_muR_varB_sq_le`), after reindexing by `m = k + j`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Plate

/-- The constant of [CC] Lemma 4.6, localized (`second_moments_loc`). -/
def cSM0 : ℝ := second_moments_loc.choose

theorem sm0_spec : 0 ≤ cSM0 ∧ ∀ {d : ℕ} (u : Fin d → E2 → ℝ),
    (∀ α, ContDiff ℝ 2 (u α)) → (∀ α, HasCompactSupport (u α)) → ∀ (mstar : ℕ) (Mt : ℝ),
    0 ≤ Mt → ∃ G : ℕ → E2 → ℝ, (∀ m x, 0 ≤ G m x) ∧ (∀ m, Integrable (G m)) ∧
      ∑ m ∈ Finset.range (mstar + 1), (4 : ℝ) ^ m * ∫ x, G m x ≤
        cSM0 * Mt * ∫ x, ∑ α, hessSq (u α) x ∧
      ∀ m ≤ mstar, ∀ A ≤ m, ∀ x : E2,
        (∀ n, m - A ≤ n → n ≤ m → ∀ z ∈ ball x (epsM m / 2), varB n (gradF u) z ≤ Mt) →
        varB m (gradF u) x ^ 2 ≤ cSM0 * Mt * ((1 / 4) ^ A * Moments.momB m (gradF u) x) + G m x :=
  second_moments_loc.choose_spec

/-- The constant of the variance part of the Gauss-formula errors. -/
def cSM : ℝ := 2049 * cSM0

theorem cSM_nonneg : 0 ≤ cSM := by unfold cSM; have := sm0_spec.1; positivity

/-! ### Geometric sums -/

theorem geom_sum_le {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ k ≤ q ^ n / (q - 1) := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : 0 < q - 1 := by linarith
    have : q ^ n / (q - 1) + q ^ n = q ^ n * q / (q - 1) := by field_simp; ring
    have h0 : (0 : ℝ) ≤ q ^ n := by positivity
    linarith

theorem sum_sum_pow_le {q : ℝ} (hq : 4 ≤ q) {J : Finset ℕ} {k₁ j₂ : ℕ} (hJ : ∀ j ∈ J, j ≤ j₂) :
    ∑ j ∈ J, ∑ k ∈ Finset.range k₁, q ^ (k + j) ≤ q ^ (k₁ + j₂) := by
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hq1 : 1 ≤ q - 1 := by linarith
  have hJs : J ⊆ Finset.range (j₂ + 1) := fun j hj => Finset.mem_range.2 (by
    have := hJ j hj; omega)
  calc ∑ j ∈ J, ∑ k ∈ Finset.range k₁, q ^ (k + j)
      = (∑ j ∈ J, q ^ j) * ∑ k ∈ Finset.range k₁, q ^ k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [pow_add, mul_comm]
    _ ≤ (∑ j ∈ Finset.range (j₂ + 1), q ^ j) * ∑ k ∈ Finset.range k₁, q ^ k :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hJs
          fun _ _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    _ ≤ (q ^ (j₂ + 1) / (q - 1)) * (q ^ k₁ / (q - 1)) :=
        mul_le_mul (geom_sum_le (by linarith) _) (geom_sum_le (by linarith) _)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ q ^ (k₁ + j₂) := by
        rw [div_mul_div_comm, div_le_iff₀ (by nlinarith), pow_succ, pow_add]
        have h1 : 0 ≤ q ^ j₂ * q ^ k₁ := by positivity
        have h2 : q ≤ (q - 1) * (q - 1) := by nlinarith
        nlinarith

/-! ### Overlap -/

variable {ker : Kernel} {U : Fin 3 → E2 → ℝ} {N mstar : ℕ} {Mt : ℝ} {e : E2 → ℝ} {r₀ : ℝ}
variable {b₀ : E3 → E3} {Zc CG CL Cb : ℝ}

/-- [CC] (6.1), (6.2): `Σ_k ∫_{T_k'} |D²U|² ≤ 3 ∫|D²U|²`. -/
theorem sum_annTp_le (hS : Setup ker U N mstar Mt e r₀) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ x in annTp k, hessSqU U x ≤ 3 * ∫ x, hessSqU U x := by
  have hi := integrable_hessSqU hS.smooth hS.csupp
  have e1 : ∀ k, ∫ x in annTp k, hessSqU U x =
      ∫ x, (annTp k).indicator (fun _ => (1 : ℝ)) x * hessSqU U x := fun k => by
    rw [← integral_indicator (measurableSet_annTp k)]
    congr 1; funext x
    by_cases hx : x ∈ annTp k <;> simp [hx]
  simp only [e1]
  have hik : ∀ k, Integrable fun x => (annTp k).indicator (fun _ => (1 : ℝ)) x * hessSqU U x :=
    fun k => by
    have : (fun x => (annTp k).indicator (fun _ => (1 : ℝ)) x * hessSqU U x) =
        (annTp k).indicator (hessSqU U) := by
      funext x; by_cases hx : x ∈ annTp k <;> simp [hx]
    rw [this]; exact hi.indicator (measurableSet_annTp k)
  rw [← integral_finsetSum _ fun k _ => hik k, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun k _ => hik k) (hi.const_mul 3) fun x => ?_
  simp only
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_indicator_annTp_le n x) (hessSqU_nonneg U x)

/-! ### Sums of the one-octave bounds -/

/-- Refinement terms along one chain. -/
theorem sum_ref_le (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀)
    {k₁ j : ℕ} (hk₁ : 4 * r₀ ≤ epsM k₁) (hj : epsM j ≤ 1 / 16) (hm : k₁ + j ≤ mstar) :
    ∑ k ∈ Finset.range k₁, |lobeN (bP b₀) (etaR (k + 1)) (PmF ker (k + j + 1) N U) -
        lobeN (bP b₀) (etaR (k + 1)) (PmF ker (k + j) N U)| ≤
      60 * CL * cEta * epsM j * ∫ x, hessSqU U x := by
  have hc : 0 ≤ 20 * CL * cEta * epsM j := by
    have := hF.CL_nn; have := eta_spec.1; have := epsM_pos j; positivity
  calc _ ≤ ∑ k ∈ Finset.range k₁, 20 * CL * cEta * epsM j * ∫ x in annTp k, hessSqU U x :=
        Finset.sum_le_sum fun k hk => abs_ref_le hF hS
          (four_r₀_le_of_le hk₁ (Finset.mem_range.1 hk).le) hj (by
            have := Finset.mem_range.1 hk; omega)
    _ = 20 * CL * cEta * epsM j * ∑ k ∈ Finset.range k₁, ∫ x in annTp k, hessSqU U x := by
        rw [Finset.mul_sum]
    _ ≤ 20 * CL * cEta * epsM j * (3 * ∫ x, hessSqU U x) :=
        mul_le_mul_of_nonneg_left (sum_annTp_le hS k₁) hc
    _ = _ := by ring

theorem four_pow_mul_epsM (k j : ℕ) : 4 ^ (k + j) * epsM k = 4 ^ j * 2 ^ k := by
  unfold epsM
  rw [pow_add, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
  rw [show (2 : ℝ) ^ k * 2 ^ k * 4 ^ j * (1 / 2) ^ k = 4 ^ j * 2 ^ k * (2 ^ k * (1 / 2) ^ k) by
    ring, ← mul_pow]
  norm_num

/-- Membrane terms along one chain. -/
theorem sum_mem_le (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀)
    {k₁ j : ℕ} (hk₁ : 4 * r₀ ≤ epsM k₁) (hj : epsM j ≤ 1 / 16) (hm : k₁ + j ≤ mstar) :
    ∑ k ∈ Finset.range k₁, |memT ker b₀ U N k (k + j)| ≤
      6 * cH2 ker * cPsi ker Zc * (12 * 4 ^ j * 2 ^ k₁ * √(∫ y, e y ^ 2) +
        4 ^ (k₁ + j) * ∫ y, e y ^ 2) := by
  set Δ := ∫ y, e y ^ 2
  have hΔ : 0 ≤ Δ := integral_nonneg fun y => sq_nonneg _
  have hc : 0 ≤ 6 * cH2 ker * cPsi ker Zc := by
    have := (h2_spec ker).1; have := cPsi_nonneg (ker := ker) hF; positivity
  have h15 : √15 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hterm : ∀ k ∈ Finset.range k₁, |memT ker b₀ U N k (k + j)| ≤
      6 * cH2 ker * cPsi ker Zc * (12 * (4 ^ j * 2 ^ k) * √Δ + 4 ^ (k + j) * Δ) := by
    intro k hk
    have h := abs_memT_le hF hS (four_r₀_le_of_le hk₁ (Finset.mem_range.1 hk).le) hj (k := k)
      (by have := Finset.mem_range.1 hk; omega)
    have e : 6 * (cH2 ker * cPsi ker Zc / epsM (k + j) ^ 2) *
        (3 * √15 * epsM k * √Δ + Δ) = 6 * cH2 ker * cPsi ker Zc *
          (3 * √15 * (4 ^ (k + j) * epsM k) * √Δ + 4 ^ (k + j) * Δ) := by
      rw [← one_div_epsM_sq]; field_simp
    rw [e] at h
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hc)
    rw [four_pow_mul_epsM]
    have : 0 ≤ 4 ^ j * 2 ^ k * √Δ := by positivity
    nlinarith
  calc _ ≤ ∑ k ∈ Finset.range k₁, 6 * cH2 ker * cPsi ker Zc *
          (12 * (4 ^ j * 2 ^ k) * √Δ + 4 ^ (k + j) * Δ) := Finset.sum_le_sum hterm
    _ = 6 * cH2 ker * cPsi ker Zc * (12 * 4 ^ j * √Δ * (∑ k ∈ Finset.range k₁,
          (2 : ℝ) ^ k) + Δ * ∑ k ∈ Finset.range k₁, (4 : ℝ) ^ (k + j)) := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 6 * cH2 ker * cPsi ker Zc * (12 * 4 ^ j * 2 ^ k₁ * √Δ + 4 ^ (k₁ + j) * Δ) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc
        · have := geom_sum_le (le_refl (2 : ℝ)) k₁
          norm_num at this
          have h0 : 0 ≤ 12 * (4 : ℝ) ^ j * √Δ := by positivity
          have := mul_le_mul_of_nonneg_left this h0
          linarith
        · rw [mul_comm Δ]
          refine mul_le_mul_of_nonneg_right ?_ hΔ
          have := sum_sum_pow_le (q := 4) (by norm_num) (J := {j}) (k₁ := k₁) (j₂ := j)
            (fun j' hj' => by simp at hj'; omega)
          simpa using this

theorem four_le_of_epsM_le {j : ℕ} (hj : epsM j ≤ 1 / 16) : 4 ≤ j := by
  by_contra h
  have : epsM 3 ≤ epsM j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold epsM at this hj; norm_num at this; linarith

/-- The variance part of the Gauss-formula error of one octave, by [CC] Lemma 4.6 localized with
the cap `A = j - 3`: the balls used stay in `T_k'`, outside `B_{r₀}`. -/
theorem integral_muR_varB_sq_le (hS : Setup ker U N mstar Mt e r₀) {G : ℕ → E2 → ℝ}
    (hGi : ∀ m, Integrable (G m))
    (hpt : ∀ m ≤ mstar, ∀ A ≤ m, ∀ x : E2,
        (∀ n, m - A ≤ n → n ≤ m → ∀ z ∈ ball x (epsM m / 2), varB n (gradF U) z ≤ Mt) →
        varB m (gradF U) x ^ 2 ≤ cSM0 * Mt * ((1 / 4) ^ A * Moments.momB m (gradF U) x) + G m x)
    {k j : ℕ} (hk : 4 * r₀ ≤ epsM k) (hj : epsM j ≤ 1 / 16) (hm : k + j ≤ mstar) :
    4 ^ (k + j) * ∫ x, muR k x * varB (k + j) (gradF U) x ^ 2 ≤
      512 * cSM0 * Mt * (1 / 4) ^ j * (∫ x in annTp k, hessSqU U x) +
        4 ^ (k + j) * ∫ x, muR k x * G (k + j) x := by
  set m := k + j
  have hj4 := four_le_of_epsM_le hj
  have hc0 := sm0_spec.1
  have hMt := hS.Mt_nonneg
  have hr₀ := hS.r₀_nn
  have hεk := epsM_pos k
  have hmk : epsM m ≤ epsM k / 16 := epsM_le_div16 hj
  have hf1 : ∀ ι : Fin 2 × Fin 3, ContDiff ℝ 1 (gradF U ι) := fun ι =>
    contDiff_one_pd (hS.smooth ι.2) ι.1
  have hfc : ∀ ι : Fin 2 × Fin 3, HasCompactSupport (gradF U ι) := hasCompactSupport_gradF hS
  have hmomi : Integrable (Moments.momB m (gradF U)) := (Moments.integral_momB_le m hf1 hfc).1
  set V : E2 → ℝ := fun x => varB m (gradF U) x
  have hVc : Continuous V := continuous_varB_U hS m
  have hμc := (contDiff_muR k).continuous
  have hμs := hasCompactSupport_muR k
  set W : E2 → ℝ := fun x => cSM0 * Mt * ((1 / 4) ^ (j - 3) * Moments.momB m (gradF U) x)
  have hWi : Integrable W := (hmomi.const_mul _).const_mul _
  -- pointwise
  have hloc : ∀ x, muR k x * V x ^ 2 ≤ muR k x * W x + muR k x * G m x := fun x => by
    by_cases hx : x ∈ annT k
    · rw [← mul_add]
      refine mul_le_mul_of_nonneg_left (hpt m hm (j - 3) (by omega) x fun n hn1 hn2 z hz => ?_)
        (muR_nonneg k x)
      refine hS.varB_le (by omega) ?_
      have hn : epsM n ≤ epsM k / 8 := by
        have : epsM n ≤ epsM (k + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [epsM_add] at this; unfold epsM at this ⊢; norm_num at this ⊢; linarith
      have hz' : ‖x‖ - epsM m / 2 ≤ ‖z‖ := by
        rw [mem_ball, dist_eq_norm] at hz
        have := norm_sub_norm_le x z; rw [norm_sub_rev] at hz; linarith
      have := hx.1
      linarith
    · rw [(muR_eq_zero_of_notMem hx).1]; simp
  have hint1 : Integrable fun x => muR k x * V x ^ 2 :=
    (hμc.mul (hVc.pow 2)).integrable_of_hasCompactSupport hμs.mul_right
  have hbd : ∀ {f : E2 → ℝ}, Integrable f → Integrable fun x => muR k x * f x := fun {f} hf =>
    hf.bdd_mul (c := 1) hμc.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (muR_nonneg k x)]; exact muR_le_one k x)
  have hint2 : Integrable fun x => muR k x * W x := hbd hWi
  have hint3 : Integrable fun x => muR k x * G m x := hbd (hGi m)
  have hI : ∫ x, muR k x * V x ^ 2 ≤ (∫ x, muR k x * W x) + ∫ x, muR k x * G m x := by
    refine (integral_mono hint1 (hint2.add hint3) hloc).trans (le_of_eq ?_)
    exact integral_add hint2 hint3
  -- the capped term, localized
  have hW : ∫ x, muR k x * W x ≤ cSM0 * Mt * ((1 / 4) ^ (j - 3) *
      (8 * epsM m ^ 2 * ∫ x in annTp k, hessSqU U x)) := by
    have h1 : ∫ x, muR k x * W x ≤ ∫ x in annT k, W x := by
      rw [← integral_indicator (isCompact_annT k).measurableSet]
      refine integral_mono hint2 (hWi.indicator (isCompact_annT k).measurableSet) fun x => ?_
      have hW0 : 0 ≤ W x := mul_nonneg (mul_nonneg hc0 hMt)
        (mul_nonneg (by positivity) (Moments.momB_nonneg _ _ _))
      by_cases hx : x ∈ annT k
      · rw [indicator_of_mem hx]; exact mul_le_of_le_one_left hW0 (muR_le_one k x)
      · rw [indicator_of_notMem hx, (muR_eq_zero_of_notMem hx).1, zero_mul]
    have h2 := Moments.setIntegral_momB_le m hf1 hfc (isCompact_annT k).measurableSet
    have h3 : ∫ x in thickening (epsM m) (annT k), ∑ ι, Moments.gsq (gradF U ι) x ≤
        ∫ x in annTp k, hessSqU U x := by
      simp_rw [Moments.sum_gsq_gradF]
      exact setIntegral_hessSqU_mono hS.smooth hS.csupp (measurableSet_annTp k)
        (thickening_annT_subset (by linarith))
    refine h1.trans ?_
    simp only [W]
    rw [integral_const_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity))
      (mul_nonneg hc0 hMt)
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have e1 : (4 : ℝ) ^ m * ((1 / 4) ^ (j - 3) * (8 * epsM m ^ 2)) = 512 * (1 / 4) ^ j := by
    have h4 := Moments.four_pow_mul_epsM_sq m
    have hq : (1 / 4 : ℝ) ^ (j - 3) = 64 * (1 / 4) ^ j := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
      rw [Nat.add_sub_cancel, pow_add]; ring
    rw [hq]; linear_combination (512 * (1 / 4 : ℝ) ^ j) * h4
  have h4m : (0 : ℝ) ≤ 4 ^ m := by positivity
  calc 4 ^ m * ∫ x, muR k x * V x ^ 2
      ≤ 4 ^ m * ((∫ x, muR k x * W x) + ∫ x, muR k x * G m x) :=
        mul_le_mul_of_nonneg_left hI h4m
    _ ≤ 4 ^ m * (cSM0 * Mt * ((1 / 4) ^ (j - 3) * (8 * epsM m ^ 2 * ∫ x in annTp k,
          hessSqU U x)) + ∫ x, muR k x * G m x) :=
        mul_le_mul_of_nonneg_left (add_le_add hW le_rfl) h4m
    _ = cSM0 * Mt * (∫ x in annTp k, hessSqU U x) *
          ((4 : ℝ) ^ m * ((1 / 4) ^ (j - 3) * (8 * epsM m ^ 2))) +
          4 ^ m * ∫ x, muR k x * G m x := by ring
    _ = _ := by rw [e1]; ring

/-- Gauss-formula errors over all chains ([CC] §7.2, Step 4, with Lemma 4.6). -/
theorem sum_errT_le (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀)
    {J : Finset ℕ} {k₁ j₂ : ℕ} (hk₁ : 4 * r₀ ≤ epsM k₁) (hJ1 : ∀ j ∈ J, epsM j ≤ 1 / 16)
    (hJ2 : ∀ j ∈ J, j ≤ j₂) (hm : k₁ + j₂ ≤ mstar) :
    ∑ j ∈ J, ∑ k ∈ Finset.range k₁, |errT ker b₀ U N k (k + j)| ≤
      errA ker CG Mt * (4 ^ (k₁ + j₂) * (∫ y, e y ^ 2) + 16 ^ (k₁ + j₂) * (∫ y, e y ^ 2) ^ 2) +
        errB ker CG Mt * (cSM * Mt * ∫ x, hessSqU U x) := by
  set Δ := ∫ y, e y ^ 2
  have hΔ : 0 ≤ Δ := integral_nonneg fun y => sq_nonneg _
  have hMt := hS.Mt_nonneg
  have hc0 := sm0_spec.1
  have hA : 0 ≤ errA ker CG Mt := by
    unfold errA
    have h1 : 0 ≤ cAmp ker ^ 2 * Mt * (1 + cOm ker) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hMt) (by linarith [(om_spec ker).1])
    exact mul_nonneg hF.CG_nn (by nlinarith [sq_nonneg (cOm ker)])
  have hB : 0 ≤ errB ker CG Mt := by
    unfold errB
    have h1 : 0 ≤ cAmp ker ^ 4 * Mt := mul_nonneg (by positivity) hMt
    exact mul_nonneg hF.CG_nn (by nlinarith [sq_nonneg (cCov ker)])
  have hJ : ∀ j ∈ J, ∀ k < k₁, k + j ≤ mstar := fun j hj k hk => by
    have := hJ2 j hj; omega
  have hkk : ∀ k ∈ Finset.range k₁, 4 * r₀ ≤ epsM k := fun k hk =>
    four_r₀_le_of_le hk₁ (Finset.mem_range.1 hk).le
  obtain ⟨G, hG0, hGi, hGsum, hpt⟩ := sm0_spec.2 U hS.smooth hS.csupp mstar Mt hMt
  set H := ∫ x, hessSqU U x
  have hH0 : 0 ≤ H := integral_nonneg fun x => hessSqU_nonneg U x
  -- the capped terms
  have hcap : ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
      512 * cSM0 * Mt * (1 / 4) ^ j * (∫ x in annTp k, hessSqU U x) ≤ 2048 * cSM0 * Mt * H := by
    have hc : 0 ≤ 512 * cSM0 * Mt := by positivity
    calc ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
          512 * cSM0 * Mt * (1 / 4) ^ j * (∫ x in annTp k, hessSqU U x)
        = ∑ j ∈ J, 512 * cSM0 * Mt * (1 / 4) ^ j *
            ∑ k ∈ Finset.range k₁, ∫ x in annTp k, hessSqU U x := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ j ∈ J, 512 * cSM0 * Mt * (1 / 4) ^ j * (3 * H) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_annTp_le hS k₁)
            (by positivity)
      _ = 512 * cSM0 * Mt * (3 * H) * ∑ j ∈ J, (1 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 512 * cSM0 * Mt * (3 * H) * (4 / 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.sum_le_sum_of_subset_of_nonneg (s := J) (t := Finset.range (j₂ + 1))
            (fun j hj => Finset.mem_range.2 (by have := hJ2 j hj; omega))
            fun j _ _ => by positivity).trans (Moments.sum_quarter_pow_le _)
      _ = 2048 * cSM0 * Mt * H := by ring
  -- the terms `G`, reindexed by `m = k + j`
  have hGs : ∑ j ∈ J, ∑ k ∈ Finset.range k₁, 4 ^ (k + j) * ∫ x, muR k x * G (k + j) x ≤
      cSM0 * Mt * H := by
    rw [sum_reindex J k₁ mstar hJ]
    have hm1 : ∀ m ∈ Finset.range (mstar + 1), ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
        (if k + j = m then 4 ^ (k + j) * ∫ x, muR k x * G (k + j) x else 0) ≤
        4 ^ m * ∫ x, G m x := fun m _ => by
      have hint : ∀ j k, Integrable fun x => (if k + j = m then muR k x else 0) * G m x :=
        fun j k => by
        split_ifs
        · exact (hGi m).bdd_mul (c := 1) (contDiff_muR k).continuous.aestronglyMeasurable
            (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (muR_nonneg k x)]; exact muR_le_one k x)
        · simp
      have e1 : ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
          (if k + j = m then 4 ^ (k + j) * ∫ x, muR k x * G (k + j) x else 0) =
          4 ^ m * ∫ x, (∑ j ∈ J, ∑ k ∈ Finset.range k₁,
            (if k + j = m then muR k x else 0)) * G m x := by
        simp only [Finset.sum_mul]
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ fun k _ => hint j k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with h
        · rw [h]
        · simp
      rw [e1]
      have hI : Integrable fun x => (∑ j ∈ J, ∑ k ∈ Finset.range k₁,
          (if k + j = m then muR k x else 0)) * G m x := by
        have ef : (fun x => (∑ j ∈ J, ∑ k ∈ Finset.range k₁,
            (if k + j = m then muR k x else 0)) * G m x) = fun x => ∑ j ∈ J,
            ∑ k ∈ Finset.range k₁, (if k + j = m then muR k x else 0) * G m x := by
          funext x; simp only [Finset.sum_mul]
        rw [ef]
        exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k
      refine mul_le_mul_of_nonneg_left (integral_mono hI (hGi m) fun x => ?_) (by positivity)
      simp only
      have h1 := sum_ite_muR_le J k₁ m x
      have h0 : 0 ≤ ∑ j ∈ J, ∑ k ∈ Finset.range k₁, (if k + j = m then muR k x else 0) :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
          split_ifs
          · exact muR_nonneg k x
          · exact le_rfl
      have := hG0 m x
      nlinarith
    refine (Finset.sum_le_sum hm1).trans ?_
    have : ∫ x, ∑ α, hessSq (U α) x = H := rfl
    rw [← this]; exact hGsum
  calc ∑ j ∈ J, ∑ k ∈ Finset.range k₁, |errT ker b₀ U N k (k + j)|
      ≤ ∑ j ∈ J, ∑ k ∈ Finset.range k₁, (errA ker CG Mt * (4 ^ (k + j) * Δ + 16 ^ (k + j) * Δ ^ 2)
          + errB ker CG Mt * (4 ^ (k + j) * ∫ x, muR k x * varB (k + j) (gradF U) x ^ 2)) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => by
          have := abs_errT_le hF hS (hkk k hk) (by
            have := epsM_le_div16 (k := k) (hJ1 j hj); have := epsM_pos k; linarith)
            (hJ j hj k (Finset.mem_range.1 hk))
          linarith
    _ = errA ker CG Mt * (Δ * ∑ j ∈ J, ∑ k ∈ Finset.range k₁, (4 : ℝ) ^ (k + j) +
          Δ ^ 2 * ∑ j ∈ J, ∑ k ∈ Finset.range k₁, (16 : ℝ) ^ (k + j)) +
        errB ker CG Mt * ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
          (4 ^ (k + j) * ∫ x, muR k x * varB (k + j) (gradF U) x ^ 2) := by
        simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
        congr 1
        · congr 1 <;> exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ ≤ errA ker CG Mt * (Δ * 4 ^ (k₁ + j₂) + Δ ^ 2 * 16 ^ (k₁ + j₂)) +
        errB ker CG Mt * (cSM * Mt * H) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (sum_sum_pow_le (by norm_num) hJ2) hΔ)
          (mul_le_mul_of_nonneg_left (sum_sum_pow_le (by norm_num) hJ2) (sq_nonneg _))) hA)
          (mul_le_mul_of_nonneg_left ?_ hB)
        calc ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
              (4 ^ (k + j) * ∫ x, muR k x * varB (k + j) (gradF U) x ^ 2)
            ≤ ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
              (512 * cSM0 * Mt * (1 / 4) ^ j * (∫ x in annTp k, hessSqU U x) +
                4 ^ (k + j) * ∫ x, muR k x * G (k + j) x) :=
              Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
                integral_muR_varB_sq_le hS hGi hpt (hkk k hk) (hJ1 j hj)
                  (hJ j hj k (Finset.mem_range.1 hk))
          _ = (∑ j ∈ J, ∑ k ∈ Finset.range k₁,
                512 * cSM0 * Mt * (1 / 4) ^ j * (∫ x in annTp k, hessSqU U x)) +
              ∑ j ∈ J, ∑ k ∈ Finset.range k₁, 4 ^ (k + j) * ∫ x, muR k x * G (k + j) x := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
          _ ≤ 2048 * cSM0 * Mt * H + cSM0 * Mt * H := add_le_add hcap hGs
          _ = cSM * Mt * H := by unfold cSM; ring
    _ = _ := by ring

end ClampedCone.Plate
