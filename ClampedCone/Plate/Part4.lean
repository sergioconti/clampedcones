/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Part3
/-!
# Proof of [CC] Theorem 2.1, part 4: refinement and membrane terms

[CC] §7.2, Step 4: the refinement step `|Ref_{k,j}| ≤ C 2^{-j} ∫_{T_k'} |D²U|²` (`abs_ref_le`,
by Lemma 5.1(iv) on `K` and one mollification step, Lemma 4.2), and the membrane term
`|Mem_{k,j}| ≤ C ε_m⁻² (ρ_k ‖e‖₂ + ‖e‖₂²)` (`abs_memT_le`, by the symmetry of `P_m`, the
membrane identity (U3) and the Hessian bound `|D²P_mψ| ≤ C ε_m⁻²`, which uses only
`|ψ| ≤ Z_c`; see `FORMALIZATION-NOTES.md`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Plate

variable {ker : Kernel} {U : Fin 3 → E2 → ℝ} {N mstar : ℕ} {Mt : ℝ} {e : E2 → ℝ} {r₀ : ℝ}
variable {b₀ : E3 → E3} {Zc CG CL Cb : ℝ}

theorem nGradU_sq_le (Z : Fin 3 → E2 → ℝ) (x : E2) :
    nGradU Z x ^ 2 ≤ 6 * ∑ ι : Idx, gradU Z x ι ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Idx))
    (f := fun ι => |gradU Z x ι|)
  simp only [sq_abs, Finset.card_univ] at h
  have hc : (Fintype.card Idx : ℝ) = 6 := by simp [Idx]
  unfold nGradU
  rw [hc] at h
  exact h

theorem nHessU_sq_le (V : Fin 3 → E2 → ℝ) (x : E2) : nHessU V x ^ 2 ≤ 12 * hessSqU V x := by
  have h := nHessU_le V x
  have h0 : 0 ≤ nHessU V x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := pow_le_pow_left₀ h0 h 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (hessSqU_nonneg V x)] at this
  exact this

theorem sum_gradU_sq_eq (V : Fin 3 → E2 → ℝ) (x : E2) :
    ∑ ι : Idx, (pd 0 (pd ι.1 (V ι.2)) x ^ 2 + pd 1 (pd ι.1 (V ι.2)) x ^ 2) = hessSqU V x := by
  unfold hessSqU hessSq
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fin.sum_univ_two]
  ring

/-! ### The refinement step -/

/-- `∫_{T_k} |DU_{m+1} - DU_m|² ≤ ε_m²/16 ∫_{T_k'} |D²U|²`. -/
theorem setIntegral_gradU_step_le (hS : Setup ker U N mstar Mt e r₀) {k j : ℕ}
    (hj : epsM j ≤ 1 / 16) (hm : k + j + 1 < N) :
    ∫ x in annT k, ∑ ι : Idx, gradU (fun α y => PmF ker (k + j + 1) N U α y -
        PmF ker (k + j) N U α y) x ι ^ 2 ≤
      epsM (k + j) ^ 2 / 16 * ∫ x in annTp k, hessSqU U x := by
  set m := k + j
  have hm' : m < N := by omega
  have hV1 : ∀ α, ContDiff ℝ ∞ (PmF ker (m + 1) N U α) := fun α => hS.smooth_m hm α
  have hφ : ∀ ι : Idx, ContDiff ℝ 1 (pd ι.1 (PmF ker (m + 1) N U ι.2)) := fun ι =>
    contDiff_pd_smooth (hV1 ι.2) ι.1 |>.of_le (by simp)
  have hφc : ∀ ι : Idx, HasCompactSupport (pd ι.1 (PmF ker (m + 1) N U ι.2)) := fun ι =>
    hasCompactSupport_pd (hS.csupp_m (m + 1) ι.2) ι.1
  have hstep : ∀ ι : Idx, pd ι.1 (PmF ker m N U ι.2) =
      mollStep ker m (pd ι.1 (PmF ker (m + 1) N U ι.2)) := fun ι => by
    simp only [PmF]
    rw [pd_Pm ker m N ((hS.smooth ι.2).of_le (by norm_num)) ι.1, Pm_of_lt ker hm',
      pd_Pm ker (m + 1) N ((hS.smooth ι.2).of_le (by norm_num)) ι.1]
  have hpt : ∀ x, ∑ ι : Idx, gradU (fun α y => PmF ker (m + 1) N U α y -
      PmF ker m N U α y) x ι ^ 2 = ∑ ι : Idx, (pd ι.1 (PmF ker (m + 1) N U ι.2) x -
        mollStep ker m (pd ι.1 (PmF ker (m + 1) N U ι.2)) x) ^ 2 := fun x => by
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [gradU_apply]
    have hd1 : Differentiable ℝ (PmF ker (m + 1) N U ι.2) := (hV1 ι.2).differentiable (by simp)
    have hd0 : Differentiable ℝ (PmF ker m N U ι.2) :=
      (hS.smooth_m hm' ι.2).differentiable (by simp)
    rw [show (fun y => PmF ker (m + 1) N U ι.2 y - PmF ker m N U ι.2 y) =
      fun y => PmF ker (m + 1) N U ι.2 y - PmF ker m N U ι.2 y from rfl, pd_sub hd1 hd0, hstep ι]
  have hint : ∀ ι : Idx, IntegrableOn (fun x => (pd ι.1 (PmF ker (m + 1) N U ι.2) x -
      mollStep ker m (pd ι.1 (PmF ker (m + 1) N U ι.2)) x) ^ 2) (annT k) := fun ι => by
    have hc : Continuous fun x => (pd ι.1 (PmF ker (m + 1) N U ι.2) x -
        mollStep ker m (pd ι.1 (PmF ker (m + 1) N U ι.2)) x) ^ 2 := by
      have h1 := (hφ ι).continuous
      have h2 : Continuous (mollStep ker m (pd ι.1 (PmF ker (m + 1) N U ι.2))) := by
        rw [mollStep_eq_Pm]; exact continuous_Pm ker m (m + 1) h1
      exact (h1.sub h2).pow 2
    exact hc.continuousOn.integrableOn_compact (isCompact_annT k)
  simp only [hpt]
  rw [integral_finsetSum _ fun ι _ => hint ι]
  have hthick : thickening (epsM (m + 1) / 2) (thickening (epsM m / 4) (annT k)) ⊆ annTp k := by
    refine (thickening_thickening_subset _ _ _).trans (thickening_annT_subset ?_)
    rw [epsM_succ, show m = k + j from rfl, epsM_add]
    have := epsM_pos k
    nlinarith
  have hU2 : ∀ α, ContDiff ℝ 2 (PmF ker (m + 1) N U α) := fun α => (hV1 α).of_le (by simp)
  have hUc : ∀ α, HasCompactSupport (PmF ker (m + 1) N U α) := fun α => hS.csupp_m (m + 1) α
  have hmeas : MeasurableSet (thickening (epsM m / 4) (annT k)) := isOpen_thickening.measurableSet
  calc ∑ ι : Idx, ∫ x in annT k, (pd ι.1 (PmF ker (m + 1) N U ι.2) x -
        mollStep ker m (pd ι.1 (PmF ker (m + 1) N U ι.2)) x) ^ 2
      ≤ ∑ ι : Idx, epsM m ^ 2 / 16 * ∫ x in thickening (epsM m / 4) (annT k),
          (pd 0 (pd ι.1 (PmF ker (m + 1) N U ι.2)) x ^ 2 +
            pd 1 (pd ι.1 (PmF ker (m + 1) N U ι.2)) x ^ 2) := by
        refine Finset.sum_le_sum fun ι _ => ?_
        have := setIntegral_sq_sub_mollStep_le ker m (hφ ι) (hφc ι) (isCompact_annT k).measurableSet
        exact this
    _ = epsM m ^ 2 / 16 * ∫ x in thickening (epsM m / 4) (annT k),
          hessSqU (PmF ker (m + 1) N U) x := by
        rw [← Finset.mul_sum, ← integral_finsetSum]
        · congr 1; refine setIntegral_congr_fun hmeas fun x _ => ?_
          exact sum_gradU_sq_eq _ x
        · intro ι _
          have h0 := continuous_pd_of_C1 (hφ ι) 0
          have h1 := continuous_pd_of_C1 (hφ ι) 1
          have hc : Continuous fun x => pd 0 (pd ι.1 (PmF ker (m + 1) N U ι.2)) x ^ 2 +
              pd 1 (pd ι.1 (PmF ker (m + 1) N U ι.2)) x ^ 2 := (h0.pow 2).add (h1.pow 2)
          have hs : HasCompactSupport fun x => pd 0 (pd ι.1 (PmF ker (m + 1) N U ι.2)) x ^ 2 +
              pd 1 (pd ι.1 (PmF ker (m + 1) N U ι.2)) x ^ 2 := by
            have a := hasCompactSupport_pd (hφc ι) 0
            have b := hasCompactSupport_pd (hφc ι) 1
            exact (a.mul_right (f' := pd 0 (pd ι.1 (PmF ker (m + 1) N U ι.2)))).add
              (b.mul_right (f' := pd 1 (pd ι.1 (PmF ker (m + 1) N U ι.2)))) |>.mono' (by
                intro x hx; simp only [Function.mem_support] at hx ⊢
                exact subset_tsupport _ (by simpa [sq] using hx))
          exact (hc.integrable_of_hasCompactSupport hs).integrableOn
    _ ≤ epsM m ^ 2 / 16 * ∫ x in annTp k, hessSqU U x := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (setIntegral_hessSqU_Pm_le ker (m + 1) N hS.smooth hS.csupp hmeas).trans ?_
        exact setIntegral_hessSqU_mono hS.smooth hS.csupp (measurableSet_annTp k) hthick

theorem gradU_le_sqrt5 (hS : Setup ker U N mstar Mt e r₀) {m : ℕ} (hm : m ≤ mstar) {x : E2}
    (hx0 : r₀ + epsM m ≤ ‖x‖) (hx : ‖x‖ ≤ 2) : ‖gradU (PmF ker m N U) x‖ ≤ √5 :=
  Real.le_sqrt_of_sq_le (hS.slope m hm x hx0 hx)

theorem mem_annT_of_pd_etaR_succ {k : ℕ} {x : E2}
    (h : pd 0 (etaR (k + 1)) x ≠ 0 ∨ pd 1 (etaR (k + 1)) x ≠ 0) : x ∈ annT k := by
  by_contra hx
  have := (muR_eq_zero_of_notMem hx).2.2
  rcases h with h | h
  · exact h (this 0)
  · exact h (this 1)

theorem nGrad_etaR_succ_le (k : ℕ) (x : E2) : nGrad (etaR (k + 1)) x ≤ 4 * cEta / epsM k := by
  have h0 := eta_spec.2 (k + 1) 0 x
  have h1 := eta_spec.2 (k + 1) 1 x
  rw [epsM_succ] at h0 h1
  have hk := epsM_pos k
  unfold nGrad
  calc |pd 0 (etaR (k + 1)) x| + |pd 1 (etaR (k + 1)) x| ≤
      cEta / (epsM k / 2) + cEta / (epsM k / 2) := add_le_add h0 h1
    _ = 4 * cEta / epsM k := by field_simp; ring

/-- **The refinement step** ([CC] §7.2, Step 4): `|Ref_{k,j}| ≤ 20 C_L c_η ε_j ∫_{T_k'}|D²U|²`. -/
theorem abs_ref_le (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀) {k j : ℕ}
    (hk : 4 * r₀ ≤ epsM k) (hj : epsM j ≤ 1 / 16) (hm : k + j + 1 ≤ mstar) :
    |lobeN (bP b₀) (etaR (k + 1)) (PmF ker (k + j + 1) N U) -
        lobeN (bP b₀) (etaR (k + 1)) (PmF ker (k + j) N U)| ≤
      20 * CL * cEta * epsM j * ∫ x in annTp k, hessSqU U x := by
  set m := k + j
  have hmN : m + 1 < N := hS.lt_of_le hm
  have hV1 : ∀ α, ContDiff ℝ 2 (PmF ker (m + 1) N U α) := fun α => hS.smooth_m' hmN α
  have hV0 : ∀ α, ContDiff ℝ 2 (PmF ker m N U α) := fun α => hS.smooth_m' (by omega) α
  have hcη := eta_spec.1
  have hlip := hF.lip (η := etaR (k + 1)) (U := PmF ker (m + 1) N U) (V := PmF ker m N U)
    ((contDiff_etaR (k + 1)).of_le (by simp)) (hasCompactSupport_etaR _) hV1 hV0
    (fun x hx => by
      have h2 := norm_le_two_of_mem_annT (mem_annT_of_pd_etaR_succ hx)
      have hm16 : epsM m ≤ epsM k / 16 := by
        simp only [m]; rw [epsM_add]; have := epsM_pos k; nlinarith
      have hm1 : epsM (m + 1) ≤ epsM m := pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega)
      have hk0 := epsM_pos k
      exact ⟨gradU_le_sqrt5 hS hm (margin_of_mem_annT hk (by linarith)
        (mem_annT_of_pd_etaR_succ hx)) h2, gradU_le_sqrt5 hS (by omega)
          (margin_of_mem_annT hk (by linarith) (mem_annT_of_pd_etaR_succ hx)) h2⟩)
  refine hlip.trans ?_
  set Q := ∫ x in annTp k, hessSqU U x
  have hQ0 : 0 ≤ Q := setIntegral_nonneg (measurableSet_annTp k) fun x _ => hessSqU_nonneg U x
  set D : Fin 3 → E2 → ℝ := fun α y => PmF ker (m + 1) N U α y - PmF ker m N U α y
  have hD1 : ∀ α, ContDiff ℝ 1 (D α) := fun α =>
    ((hV1 α).sub (hV0 α)).of_le (by norm_num)
  set f := nGradU D
  set g := fun x => nHessU (PmF ker (m + 1) N U) x + nHessU (PmF ker m N U) x
  have hfc : Continuous f := continuous_nGradU hD1
  have hgc : Continuous g := (continuous_nHessU hV1).add (continuous_nHessU hV0)
  have hf0 : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hg0 : ∀ x, 0 ≤ g x := fun x => add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hT := isCompact_annT k
  -- pointwise bound
  have hpt : ∀ x, nGrad (etaR (k + 1)) x * f x * g x ≤
      (annT k).indicator (fun x => 4 * cEta / epsM k * (f x * g x)) x := fun x => by
    by_cases hx : x ∈ annT k
    · rw [indicator_of_mem hx, mul_assoc]
      exact mul_le_mul_of_nonneg_right (nGrad_etaR_succ_le k x) (mul_nonneg (hf0 x) (hg0 x))
    · rw [indicator_of_notMem hx]
      have h := (muR_eq_zero_of_notMem hx).2.2
      simp [nGrad, h 0, h 1]
  have hint1 : Integrable fun x => nGrad (etaR (k + 1)) x * f x * g x := by
    have hηc : Continuous (nGrad (etaR (k + 1))) := by
      unfold nGrad
      exact (continuous_pd_of_C1 ((contDiff_etaR _).of_le (by simp)) 0).abs.add
        (continuous_pd_of_C1 ((contDiff_etaR _).of_le (by simp)) 1).abs
    refine ((hηc.mul hfc).mul hgc).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro hT fun x hx => ?_
    have h := (muR_eq_zero_of_notMem hx).2.2
    simp [nGrad, h 0, h 1]
  have hint2 : Integrable ((annT k).indicator fun x => 4 * cEta / epsM k * (f x * g x)) := by
    rw [integrable_indicator_iff hT.measurableSet]
    exact (continuous_const.mul (hfc.mul hgc)).continuousOn.integrableOn_compact hT
  have hI : ∫ x, nGrad (etaR (k + 1)) x * f x * g x ≤
      4 * cEta / epsM k * ∫ x in annT k, f x * g x := by
    refine (integral_mono hint1 hint2 hpt).trans (le_of_eq ?_)
    rw [integral_indicator hT.measurableSet, integral_const_mul]
  have hCS := setIntegral_mul_le_sqrt hT hfc hgc hf0 hg0
  -- the two factors
  have hf2 : ∫ x in annT k, f x ^ 2 ≤ 6 * (epsM m ^ 2 / 16 * Q) := by
    have h1 := setIntegral_gradU_step_le hS hj (by omega : k + j + 1 < N)
    have hi : IntegrableOn (fun x => ∑ ι : Idx, gradU D x ι ^ 2) (annT k) := by
      have : Continuous fun x => ∑ ι : Idx, gradU D x ι ^ 2 :=
        continuous_finsetSum _ fun ι _ => ((continuous_gradU_apply hD1 ι)).pow 2
      exact this.continuousOn.integrableOn_compact hT
    have hf2i : IntegrableOn (fun x => f x ^ 2) (annT k) :=
      (hfc.pow 2).continuousOn.integrableOn_compact hT
    calc ∫ x in annT k, f x ^ 2 ≤ ∫ x in annT k, 6 * ∑ ι : Idx, gradU D x ι ^ 2 :=
          setIntegral_mono_on hf2i (hi.const_mul 6) hT.measurableSet fun x _ => nGradU_sq_le D x
      _ = 6 * ∫ x in annT k, ∑ ι : Idx, gradU D x ι ^ 2 := integral_const_mul _ _
      _ ≤ 6 * (epsM m ^ 2 / 16 * Q) := mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hg2 : ∫ x in annT k, g x ^ 2 ≤ 48 * Q := by
    have hb : ∀ x, g x ^ 2 ≤ 24 * hessSqU (PmF ker (m + 1) N U) x +
        24 * hessSqU (PmF ker m N U) x := fun x => by
      have h1 := nHessU_sq_le (PmF ker (m + 1) N U) x
      have h2 := nHessU_sq_le (PmF ker m N U) x
      simp only [g]
      nlinarith [sq_nonneg (nHessU (PmF ker (m + 1) N U) x - nHessU (PmF ker m N U) x)]
    have hc1 := continuous_hessSqU' hV1
    have hc0 := continuous_hessSqU' hV0
    have hmk' : epsM m ≤ epsM k / 16 := by
      rw [show m = k + j from rfl, epsM_add]; have := epsM_pos k; nlinarith
    have hs : ∀ (m' : ℕ), epsM m' ≤ epsM m → ∫ x in annT k, hessSqU (PmF ker m' N U) x ≤ Q :=
      fun m' hm' => by
      refine (setIntegral_hessSqU_Pm_le ker m' N hS.smooth hS.csupp hT.measurableSet).trans ?_
      refine setIntegral_hessSqU_mono hS.smooth hS.csupp (measurableSet_annTp k)
        (thickening_annT_subset ?_)
      have := epsM_pos m'; linarith
    have j1 : IntegrableOn (fun x => 24 * hessSqU (PmF ker (m + 1) N U) x) (annT k) :=
      (continuous_const.mul hc1).continuousOn.integrableOn_compact hT
    have j0 : IntegrableOn (fun x => 24 * hessSqU (PmF ker m N U) x) (annT k) :=
      (continuous_const.mul hc0).continuousOn.integrableOn_compact hT
    have j10 : IntegrableOn (fun x => 24 * hessSqU (PmF ker (m + 1) N U) x +
        24 * hessSqU (PmF ker m N U) x) (annT k) := j1.add j0
    have hg2i : IntegrableOn (fun x => g x ^ 2) (annT k) :=
      (hgc.pow 2).continuousOn.integrableOn_compact hT
    calc ∫ x in annT k, g x ^ 2 ≤ ∫ x in annT k, (24 * hessSqU (PmF ker (m + 1) N U) x +
          24 * hessSqU (PmF ker m N U) x) :=
          setIntegral_mono_on hg2i j10 hT.measurableSet fun x _ => hb x
      _ = 24 * (∫ x in annT k, hessSqU (PmF ker (m + 1) N U) x) +
          24 * ∫ x in annT k, hessSqU (PmF ker m N U) x := by
          rw [integral_add j1 j0, integral_const_mul, integral_const_mul]
      _ ≤ 24 * Q + 24 * Q := add_le_add (mul_le_mul_of_nonneg_left (hs (m + 1)
          (by rw [epsM_succ]; have := epsM_pos m; linarith)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hs m le_rfl) (by norm_num))
      _ = 48 * Q := by ring
  -- combine
  have hk := epsM_pos k
  have hjp := epsM_pos j
  have hmk : epsM m = epsM k * epsM j := epsM_add k j
  have hsq : √(∫ x in annT k, f x ^ 2) * √(∫ x in annT k, g x ^ 2) ≤ 5 * epsM m * Q := by
    calc √(∫ x in annT k, f x ^ 2) * √(∫ x in annT k, g x ^ 2)
        ≤ √(6 * (epsM m ^ 2 / 16 * Q)) * √(48 * Q) :=
          mul_le_mul (Real.sqrt_le_sqrt hf2) (Real.sqrt_le_sqrt hg2) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = √(18 * (epsM m * Q) ^ 2) := by
          rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hQ0))]
          congr 1; ring
      _ = √18 * (epsM m * Q) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg (epsM_pos m).le hQ0)]
      _ ≤ 5 * (epsM m * Q) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (epsM_pos m).le hQ0)
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
      _ = 5 * epsM m * Q := by ring
  calc CL * ∫ x, nGrad (etaR (k + 1)) x * nGradU D x *
        (nHessU (PmF ker (m + 1) N U) x + nHessU (PmF ker m N U) x)
      = CL * ∫ x, nGrad (etaR (k + 1)) x * f x * g x := rfl
    _ ≤ CL * (4 * cEta / epsM k * (5 * epsM m * Q)) := by
        refine mul_le_mul_of_nonneg_left (hI.trans ?_) hF.CL_nn
        exact mul_le_mul_of_nonneg_left (hCS.trans hsq) (by positivity)
    _ = 20 * CL * cEta * epsM j * Q := by
        rw [hmk]; field_simp; ring

/-! ### The membrane term -/

theorem epsM_le_div16 {k j : ℕ} (hj : epsM j ≤ 1 / 16) : epsM (k + j) ≤ epsM k / 16 := by
  rw [epsM_add]; have := epsM_pos k; nlinarith

/-- **The membrane term** ([CC] §7.2, Step 4):
`|Mem_{k,j}| ≤ 6 c₂ Cψ ε_m⁻² (3√15 ρ_k ‖e‖₂ + ‖e‖₂²)`, `Cψ = 2 c₁ Z_c`. Only `|ψ_{k,m}| ≤ Z_c` is
used: `P_{[m,N)} ψ = ω_m * P_{[m+1,N)} ψ`, the inner function has gradient `≤ c₁ Z_c/ε_{m+1}`
(the derivative falls on the kernel), and the Hessian bound of one step does the rest. -/
theorem abs_memT_le (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀) {k j : ℕ}
    (hk : 4 * r₀ ≤ epsM k) (hj : epsM j ≤ 1 / 16) (hm : k + j < mstar) :
    |memT ker b₀ U N k (k + j)| ≤ 6 * (cH2 ker * cPsi ker Zc / epsM (k + j) ^ 2) *
      (3 * √15 * epsM k * √(∫ y, e y ^ 2) + ∫ y, e y ^ 2) := by
  set m := k + j
  have hmN : m < N := hS.lt_of_le hm.le
  have hm1N : m + 1 < N := hS.lt_of_le hm
  have hψs := contDiff_psiT hF hS hmN k
  have hψ : Continuous (psiT ker b₀ U N k m) := hψs.continuous
  have hψc := hasCompactSupport_psiT (ker := ker) (b₀ := b₀) (U := U) (N := N) k m
  have hε := epsM_pos m
  have hmk := epsM_le_div16 (k := k) hj
  -- symmetry and summation
  have e1 : memT ker b₀ U N k m = -∫ x, Pm ker m N (psiT ker b₀ U N k m) x * DetU U x := by
    unfold memT
    have hi : ∀ α, Integrable fun x => Pm ker m N (psiT ker b₀ U N k m) x * hessDet (U α) x :=
      fun α => Continuous.integrable_of_hasCompactSupport
        ((continuous_Pm ker m N hψ).mul (continuous_hessDet (hS.smooth α)))
        (hasCompactSupport_Pm ker m N hψc).mul_right
    simp only [integral_mul_Pm_comm ker m N hψ hψc (continuous_hessDet (hS.smooth _))]
    rw [← integral_finsetSum _ fun α _ => hi α]
    congr 2; funext x; simp only [DetU, Finset.mul_sum]
  rw [e1, abs_neg]
  have hφ : ContDiff ℝ ∞ (Pm ker m N (psiT ker b₀ U N k m)) := contDiff_Pm ker hmN hψ
  have hφc := hasCompactSupport_Pm ker m N hψc
  have hφY : ∀ x ∉ annTp k, ∀ a b, pd a (pd b (Pm ker m N (psiT ker b₀ U N k m))) x = 0 :=
    fun x hx a b => by
    refine pd_pd_eq_zero_of_eventually ?_ a b
    have hk := epsM_pos k
    filter_upwards [ball_mem_nhds x (by positivity : 0 < epsM k / 16)] with y hy
    refine Pm_eq_zero_of_ball ker m N fun z hz => ?_
    exact psiT_eq_zero (ball_disjoint_annT (ε := epsM m / 2) (by linarith) hx hy z hz)
  -- one step `ω_m` on `g = P_{[m+1,N)} ψ`, whose gradient is bounded through the kernel
  set g := Pm ker (m + 1) N (psiT ker b₀ U N k m)
  have hg : ContDiff ℝ 1 g := (contDiff_Pm ker hm1N hψ).of_le (by simp)
  have hψb : ∀ x, |psiT ker b₀ U N k m x| ≤ Zc := fun x =>
    (abs_psiT_le hF hS hk (by have := epsM_pos k; linarith) hm.le x).trans
      (mul_le_of_le_one_right hF.Zc_nn (muR_le_one k x))
  set S := cPsi ker Zc / epsM m
  have hSd : ∀ a y, |pd a g y| ≤ S := fun a y => by
    have h := (gr_spec ker).2 hm1N hψ hψb a y
    have e : cGr ker * Zc / epsM (m + 1) = S := by
      simp only [S, cPsi, epsM_succ m]; field_simp
    rwa [e] at h
  have hφg : Pm ker m N (psiT ker b₀ U N k m) = Pm ker m (m + 1) g := by
    simp only [g]
    rw [Pm_of_lt ker hmN, Pm_of_lt ker (Nat.lt_succ_self m), Pm_of_le ker le_rfl]
  set H := cH2 ker * S / epsM m
  have hH : ∀ a b x, |pd a (pd b (Pm ker m N (psiT ker b₀ U N k m))) x| ≤ H := fun a b x => by
    rw [hφg]; exact (h2_spec ker).2 hg hSd (Nat.lt_succ_self m) a b x
  have hb := abs_integral_mul_DetU_le ker hS.smooth hS.csupp hφ hφc (isCompact_annTp k) hφY hH
    hS.e_cont hS.e_cs hS.e_nonneg fun y hy a b =>
      hS.met y (r₀_le_of_mem_annTp hS.r₀_nn hk hy) (norm_lt_four_of_mem_annTp hy) a b
  have hH' : H = cH2 ker * cPsi ker Zc / epsM m ^ 2 := by
    simp only [H, S]; field_simp
  rw [← hH']
  have hH0 : 0 ≤ H := le_trans (abs_nonneg _) (hH 0 0 0)
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hv : √(volume.real (annTp k)) ≤ √15 * epsM k := by
    rw [← Real.sqrt_sq (epsM_pos k).le, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (volume_annTp_le k)
  have := mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg (∫ y, e y ^ 2))
  linarith

end ClampedCone.Plate
