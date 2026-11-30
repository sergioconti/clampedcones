/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Part7
/-!
# Proof of [CC] Theorem 2.1, part 8: top scale and the chain

[CC] §7.2, Step 5 (top scale: `|Λ_{0,j} - λ_c| ≤ C ε_j ‖D²U‖²`, `abs_top_le`), Lemma 5.1(iii) on
`K` summed over the octaves (`sum_sq_lobe_le`), and Step 6 for an abstract map `U` satisfying
`Setup` outside `B_{r₀}`, with `4 r₀ ≤ ρ_{k₁}` (`chain_core`, via `chain_abstract` of
`FvK/Chain`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Plate

variable {ker : Kernel} {U : Fin 3 → E2 → ℝ} {N mstar : ℕ} {Mt : ℝ} {e : E2 → ℝ} {r₀ : ℝ}
variable {b₀ : E3 → E3} {Zc CG CL Cb : ℝ}

/-- The top annulus `T_* = {1 ≤ |x| ≤ 2}`. -/
def topT : Set E2 := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}

theorem isCompact_topT : IsCompact topT := by
  refine (ProperSpace.isCompact_closedBall (0 : E2) 2).of_isClosed_subset ?_
    fun x hx => by rw [mem_closedBall_zero_iff]; exact hx.2
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem pd_etaR_zero_eq_zero {x : E2} (hx : x ∉ topT) (i : Fin 2) : pd i (etaR 0) x = 0 := by
  have h0 : epsM 0 = 1 := by simp [epsM]
  refine pd_etaR_eq_zero ?_ i
  rw [h0]
  simp only [topT, mem_ofPred_eq, not_and_or, not_le] at hx
  rcases hx with h | h
  · left; exact h
  · right; linarith

theorem setIntegral_le_integral_hessSqU (hS : Setup ker U N mstar Mt e r₀) (Y : Set E2) :
    ∫ x in Y, hessSqU U x ≤ ∫ x, hessSqU U x :=
  setIntegral_le_integral (integrable_hessSqU hS.smooth hS.csupp)
    (Eventually.of_forall fun x => hessSqU_nonneg U x)

/-- **The top scale** ([CC] §7.2, Step 5): `|Λ_{η₀}(U_j) - Λ_{η₀}(V)| ≤ 18 C_L c_η ε_j ‖D²U‖²`
if `V` agrees with `U` to second order on `T_*`. -/
theorem abs_top_le (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀)
    {V : Fin 3 → E2 → ℝ} (hV : ∀ α, ContDiff ℝ 2 (V α))
    (hVeq : ∀ x ∈ topT, (∀ ι, gradU U x ι = gradU V x ι) ∧ ∀ i ι, d2U U i ι x = d2U V i ι x)
    (hVg : ∀ x ∈ topT, ‖gradU V x‖ ≤ √5) {j : ℕ} (hr₁ : r₀ + epsM j ≤ 1) (hj : j ≤ mstar) :
    |lobeN (bP b₀) (etaR 0) (PmF ker j N U) - lobeN (bP b₀) (etaR 0) V| ≤
      18 * CL * cEta * epsM j * ∫ x, hessSqU U x := by
  have hjN := hS.lt_of_le hj
  have hUj : ∀ α, ContDiff ℝ 2 (PmF ker j N U α) := fun α => hS.smooth_m' hjN α
  have hcη := eta_spec.1
  have hlip := hF.lip (η := etaR 0) (U := PmF ker j N U) (V := V)
    ((contDiff_etaR 0).of_le (by simp)) (hasCompactSupport_etaR _) hUj hV
    (fun x hx => by
      have hxT : x ∈ topT := by
        by_contra h
        rcases hx with hx | hx
        · exact hx (pd_etaR_zero_eq_zero h 0)
        · exact hx (pd_etaR_zero_eq_zero h 1)
      exact ⟨gradU_le_sqrt5 hS hj (hr₁.trans hxT.1) hxT.2, hVg x hxT⟩)
  refine hlip.trans ?_
  set Q := ∫ x, hessSqU U x
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => hessSqU_nonneg U x
  set D : Fin 3 → E2 → ℝ := fun α y => PmF ker j N U α y - U α y
  have hD1 : ∀ α, ContDiff ℝ 1 (D α) := fun α => ((hUj α).sub (hS.smooth α)).of_le (by norm_num)
  set f := nGradU D
  set g := fun x => nHessU (PmF ker j N U) x + nHessU U x
  have hfc : Continuous f := continuous_nGradU hD1
  have hgc : Continuous g := (continuous_nHessU hUj).add (continuous_nHessU hS.smooth)
  have hf0 : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hg0 : ∀ x, 0 ≤ g x := fun x => add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hT := isCompact_topT
  have hpt : ∀ x, nGrad (etaR 0) x * nGradU (fun α y => PmF ker j N U α y - V α y) x *
      (nHessU (PmF ker j N U) x + nHessU V x) ≤
      topT.indicator (fun x => 2 * cEta * (f x * g x)) x := fun x => by
    by_cases hx : x ∈ topT
    · rw [indicator_of_mem hx]
      obtain ⟨hg1, hg2⟩ := hVeq x hx
      have hn : nGrad (etaR 0) x ≤ 2 * cEta := by
        have h0 := eta_spec.2 0 0 x; have h1 := eta_spec.2 0 1 x
        simp only [epsM, pow_zero, div_one] at h0 h1
        unfold nGrad; linarith
      have hgr : nGradU (fun α y => PmF ker j N U α y - V α y) x = f x := by
        simp only [f, nGradU]
        refine Finset.sum_congr rfl fun ι _ => ?_
        rw [gradU_apply, gradU_apply]
        have d1 : Differentiable ℝ (PmF ker j N U ι.2) := (hUj ι.2).differentiable (by norm_num)
        rw [pd_sub d1 ((hV ι.2).differentiable (by norm_num)),
          pd_sub d1 ((hS.smooth ι.2).differentiable (by norm_num))]
        have := hg1 ι
        rw [gradU_apply, gradU_apply] at this
        rw [this]
      have hh : nHessU V x = nHessU U x := by
        unfold nHessU; simp only [hg2]
      rw [hgr, hh, mul_assoc]
      exact mul_le_mul_of_nonneg_right hn (mul_nonneg (hf0 x) (hg0 x))
    · rw [indicator_of_notMem hx]
      simp [nGrad, pd_etaR_zero_eq_zero hx 0, pd_etaR_zero_eq_zero hx 1]
  have hint1 : Integrable fun x => nGrad (etaR 0) x *
      nGradU (fun α y => PmF ker j N U α y - V α y) x *
        (nHessU (PmF ker j N U) x + nHessU V x) := by
    have hηc : Continuous (nGrad (etaR 0)) := by
      unfold nGrad
      exact (continuous_pd_of_C1 ((contDiff_etaR _).of_le (by simp)) 0).abs.add
        (continuous_pd_of_C1 ((contDiff_etaR _).of_le (by simp)) 1).abs
    refine ((hηc.mul (continuous_nGradU fun α => ((hUj α).sub (hV α)).of_le (by norm_num))).mul
      ((continuous_nHessU hUj).add (continuous_nHessU hV))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro hT fun x hx => ?_
    simp [nGrad, pd_etaR_zero_eq_zero hx 0, pd_etaR_zero_eq_zero hx 1]
  have hint2 : Integrable (topT.indicator fun x => 2 * cEta * (f x * g x)) := by
    rw [integrable_indicator_iff hT.measurableSet]
    exact (continuous_const.mul (hfc.mul hgc)).continuousOn.integrableOn_compact hT
  have hI := (integral_mono hint1 hint2 hpt).trans (le_of_eq (by
    rw [integral_indicator hT.measurableSet, integral_const_mul]))
  have hCS := setIntegral_mul_le_sqrt hT hfc hgc hf0 hg0
  have hf2 : ∫ x in topT, f x ^ 2 ≤ 6 * (epsM j ^ 2 / 4 * Q) := by
    have hφ : ∀ ι : Idx, ContDiff ℝ 1 (pd ι.1 (U ι.2)) := fun ι =>
      contDiff_one_pd (hS.smooth ι.2) ι.1
    have hφc : ∀ ι : Idx, HasCompactSupport (pd ι.1 (U ι.2)) := fun ι =>
      hasCompactSupport_pd (hS.csupp ι.2) ι.1
    have hpt2 : ∀ x, ∑ ι : Idx, gradU D x ι ^ 2 =
        ∑ ι : Idx, (Pm ker j N (pd ι.1 (U ι.2)) x - pd ι.1 (U ι.2) x) ^ 2 := fun x => by
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [gradU_apply]
      have d1 : Differentiable ℝ (PmF ker j N U ι.2) := (hUj ι.2).differentiable (by norm_num)
      change pd ι.1 (fun y => PmF ker j N U ι.2 y - U ι.2 y) x ^ 2 = _
      rw [pd_sub d1 ((hS.smooth ι.2).differentiable (by norm_num))]
      simp only [PmF]
      rw [pd_Pm ker j N ((hS.smooth ι.2).of_le (by norm_num)) ι.1]
    have hcont : ∀ ι : Idx, Continuous fun x =>
        (Pm ker j N (pd ι.1 (U ι.2)) x - pd ι.1 (U ι.2) x) ^ 2 := fun ι =>
      ((continuous_Pm ker j N (hφ ι).continuous).sub (hφ ι).continuous).pow 2
    have hint : ∀ ι : Idx, IntegrableOn (fun x =>
        (Pm ker j N (pd ι.1 (U ι.2)) x - pd ι.1 (U ι.2) x) ^ 2) topT := fun ι =>
      (hcont ι).continuousOn.integrableOn_compact hT
    have hsum : ∫ x in topT, ∑ ι : Idx, gradU D x ι ^ 2 ≤ epsM j ^ 2 / 4 * Q := by
      simp only [hpt2]
      rw [integral_finsetSum _ fun ι _ => hint ι]
      have hgr : ∀ ι : Idx, Integrable fun x => pd 0 (pd ι.1 (U ι.2)) x ^ 2 +
          pd 1 (pd ι.1 (U ι.2)) x ^ 2 := fun ι => by
        have c : Continuous fun x => pd 0 (pd ι.1 (U ι.2)) x ^ 2 + pd 1 (pd ι.1 (U ι.2)) x ^ 2 :=
          ((continuous_pd_pd (hS.smooth ι.2) 0 ι.1).pow 2).add
            ((continuous_pd_pd (hS.smooth ι.2) 1 ι.1).pow 2)
        have s0 := hasCompactSupport_pd_pd (hS.csupp ι.2) 0 ι.1
        have s1 := hasCompactSupport_pd_pd (hS.csupp ι.2) 1 ι.1
        have s : HasCompactSupport fun x => pd 0 (pd ι.1 (U ι.2)) x ^ 2 +
            pd 1 (pd ι.1 (U ι.2)) x ^ 2 := by
          refine HasCompactSupport.intro (s0.isCompact.union s1.isCompact) fun x hx => ?_
          simp only [mem_union, not_or] at hx
          simp [image_eq_zero_of_notMem_tsupport hx.1, image_eq_zero_of_notMem_tsupport hx.2]
        exact c.integrable_of_hasCompactSupport s
      calc ∑ ι : Idx, ∫ x in topT, (Pm ker j N (pd ι.1 (U ι.2)) x - pd ι.1 (U ι.2) x) ^ 2
          ≤ ∑ ι : Idx, epsM j ^ 2 / 4 * ∫ x, (pd 0 (pd ι.1 (U ι.2)) x ^ 2 +
              pd 1 (pd ι.1 (U ι.2)) x ^ 2) := Finset.sum_le_sum fun ι _ => by
            refine (setIntegral_sq_Pm_sub_le ker j N (hφ ι) (hφc ι) hT.measurableSet).trans ?_
            refine mul_le_mul_of_nonneg_left (setIntegral_le_integral (hgr ι)
              (Eventually.of_forall fun x => by positivity)) (by positivity)
        _ = epsM j ^ 2 / 4 * Q := by
            rw [← Finset.mul_sum, ← integral_finsetSum _ fun ι _ => hgr ι]
            congr 1; congr 1; funext x; exact sum_gradU_sq_eq U x
    have hi : IntegrableOn (fun x => ∑ ι : Idx, gradU D x ι ^ 2) topT := by
      have : Continuous fun x => ∑ ι : Idx, gradU D x ι ^ 2 :=
        continuous_finsetSum _ fun ι _ => ((continuous_gradU_apply hD1 ι)).pow 2
      exact this.continuousOn.integrableOn_compact hT
    have hf2i : IntegrableOn (fun x => f x ^ 2) topT :=
      (hfc.pow 2).continuousOn.integrableOn_compact hT
    calc ∫ x in topT, f x ^ 2 ≤ ∫ x in topT, 6 * ∑ ι : Idx, gradU D x ι ^ 2 :=
          setIntegral_mono_on hf2i (hi.const_mul 6) hT.measurableSet fun x _ => nGradU_sq_le D x
      _ = 6 * ∫ x in topT, ∑ ι : Idx, gradU D x ι ^ 2 := integral_const_mul _ _
      _ ≤ 6 * (epsM j ^ 2 / 4 * Q) := mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hg2 : ∫ x in topT, g x ^ 2 ≤ 48 * Q := by
    have hb : ∀ x, g x ^ 2 ≤ 24 * hessSqU (PmF ker j N U) x + 24 * hessSqU U x := fun x => by
      have h1 := nHessU_sq_le (PmF ker j N U) x
      have h2 := nHessU_sq_le U x
      simp only [g]
      nlinarith [sq_nonneg (nHessU (PmF ker j N U) x - nHessU U x)]
    have hc1 := continuous_hessSqU' hUj
    have hc0 := continuous_hessSqU' hS.smooth
    have j1 : IntegrableOn (fun x => 24 * hessSqU (PmF ker j N U) x) topT :=
      (continuous_const.mul hc1).continuousOn.integrableOn_compact hT
    have j0 : IntegrableOn (fun x => 24 * hessSqU U x) topT :=
      (continuous_const.mul hc0).continuousOn.integrableOn_compact hT
    have j10 : IntegrableOn (fun x => 24 * hessSqU (PmF ker j N U) x + 24 * hessSqU U x) topT :=
      j1.add j0
    have hs1 : ∫ x in topT, hessSqU (PmF ker j N U) x ≤ Q :=
      (setIntegral_hessSqU_Pm_le ker j N hS.smooth hS.csupp hT.measurableSet).trans
        (setIntegral_le_integral_hessSqU hS _)
    have hg2i : IntegrableOn (fun x => g x ^ 2) topT :=
      (hgc.pow 2).continuousOn.integrableOn_compact hT
    calc ∫ x in topT, g x ^ 2 ≤ ∫ x in topT, (24 * hessSqU (PmF ker j N U) x +
          24 * hessSqU U x) :=
          setIntegral_mono_on hg2i j10 hT.measurableSet fun x _ => hb x
      _ = 24 * (∫ x in topT, hessSqU (PmF ker j N U) x) + 24 * ∫ x in topT, hessSqU U x := by
          rw [integral_add j1 j0, integral_const_mul, integral_const_mul]
      _ ≤ 24 * Q + 24 * Q := add_le_add (mul_le_mul_of_nonneg_left hs1 (by norm_num))
          (mul_le_mul_of_nonneg_left (setIntegral_le_integral_hessSqU hS _) (by norm_num))
      _ = 48 * Q := by ring
  have hε := epsM_pos j
  have hsq : √(∫ x in topT, f x ^ 2) * √(∫ x in topT, g x ^ 2) ≤ 9 * epsM j * Q := by
    calc √(∫ x in topT, f x ^ 2) * √(∫ x in topT, g x ^ 2)
        ≤ √(6 * (epsM j ^ 2 / 4 * Q)) * √(48 * Q) :=
          mul_le_mul (Real.sqrt_le_sqrt hf2) (Real.sqrt_le_sqrt hg2) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = √(72 * (epsM j * Q) ^ 2) := by
          rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hQ0))]
          congr 1; ring
      _ = √72 * (epsM j * Q) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg hε.le hQ0)]
      _ ≤ 9 * (epsM j * Q) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hε.le hQ0)
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
      _ = 9 * epsM j * Q := by ring
  calc CL * ∫ x, nGrad (etaR 0) x * nGradU (fun α y => PmF ker j N U α y - V α y) x *
        (nHessU (PmF ker j N U) x + nHessU V x)
      ≤ CL * (2 * cEta * (9 * epsM j * Q)) := by
        refine mul_le_mul_of_nonneg_left (hI.trans ?_) hF.CL_nn
        exact mul_le_mul_of_nonneg_left (hCS.trans hsq) (by positivity)
    _ = 18 * CL * cEta * epsM j * Q := by ring

/-- [CC] Lemma 5.1(iii) on `K`, summed over the octaves of one chain. -/
theorem sum_sq_lobe_le (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀)
    {k₁ j : ℕ} (hk₁ : 4 * r₀ ≤ epsM k₁) (hj : epsM j ≤ 1 / 16) (hm : k₁ + j ≤ mstar) :
    ∑ k ∈ Finset.range (k₁ + 1), lobeN (bP b₀) (etaR k) (PmF ker (k + j) N U) ^ 2 ≤
      39 * Cb * cEta ^ 2 * ∫ x, hessSqU U x := by
  have hcη := eta_spec.1
  have hCb := hF.Cb_nn
  have hterm : ∀ k ∈ Finset.range (k₁ + 1), lobeN (bP b₀) (etaR k) (PmF ker (k + j) N U) ^ 2 ≤
      13 * Cb * cEta ^ 2 * ∫ x in annTp k, hessSqU U x := fun k hk => by
    have hkk₁ : k ≤ k₁ := by have := Finset.mem_range.1 hk; omega
    have hk : k + j ≤ mstar := by have := Finset.mem_range.1 hk; omega
    have hkN := hS.lt_of_le hk
    have hεk := epsM_pos k
    have h := hF.sq (η := etaR k) (L := cEta / epsM k) (T := annT k) (U := PmF ker (k + j) N U)
      (fun i x => eta_spec.2 k i x) (isCompact_annT k)
      (fun i x hx => (muR_eq_zero_of_notMem hx).2.1 i)
      (fun α => hS.smooth_m' hkN α) (fun x hx => gradU_le_sqrt5 hS hk
        (margin_of_mem_annT (four_r₀_le_of_le hk₁ hkk₁)
          (by have := epsM_le_div16 (k := k) hj; have := epsM_pos k; linarith) hx)
        (norm_le_two_of_mem_annT hx))
    have hloc : ∫ x in annT k, hessSqU (PmF ker (k + j) N U) x ≤ ∫ x in annTp k, hessSqU U x := by
      refine (setIntegral_hessSqU_Pm_le ker (k + j) N hS.smooth hS.csupp
        (isCompact_annT k).measurableSet).trans ?_
      refine setIntegral_hessSqU_mono hS.smooth hS.csupp (measurableSet_annTp k)
        (thickening_annT_subset ?_)
      have := epsM_le_div16 (k := k) hj
      have := epsM_pos (k + j); linarith
    have hloc0 : 0 ≤ ∫ x in annT k, hessSqU (PmF ker (k + j) N U) x :=
      setIntegral_nonneg (isCompact_annT k).measurableSet fun x _ => hessSqU_nonneg _ x
    have hv := volume_annT_le k
    have e1 : Cb * (cEta / epsM k) ^ 2 * (13 * epsM k ^ 2) = 13 * Cb * cEta ^ 2 := by
      field_simp
    calc lobeN (bP b₀) (etaR k) (PmF ker (k + j) N U) ^ 2
        ≤ Cb * (cEta / epsM k) ^ 2 * volume.real (annT k) *
            ∫ x in annT k, hessSqU (PmF ker (k + j) N U) x := h
      _ ≤ Cb * (cEta / epsM k) ^ 2 * (13 * epsM k ^ 2) *
            ∫ x in annT k, hessSqU (PmF ker (k + j) N U) x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hloc0
      _ ≤ 13 * Cb * cEta ^ 2 * ∫ x in annTp k, hessSqU U x := by
          rw [e1]; exact mul_le_mul_of_nonneg_left hloc (by positivity)
  calc _ ≤ ∑ k ∈ Finset.range (k₁ + 1), 13 * Cb * cEta ^ 2 * ∫ x in annTp k, hessSqU U x :=
        Finset.sum_le_sum hterm
    _ = 13 * Cb * cEta ^ 2 * ∑ k ∈ Finset.range (k₁ + 1), ∫ x in annTp k, hessSqU U x := by
        rw [Finset.mul_sum]
    _ ≤ 13 * Cb * cEta ^ 2 * (3 * ∫ x, hessSqU U x) :=
        mul_le_mul_of_nonneg_left (sum_annTp_le hS _) (by positivity)
    _ = _ := by ring

/-! ### The chain ([CC] §7.2, Step 6) -/

theorem epsM_anti {j j' : ℕ} (h : j ≤ j') : epsM j' ≤ epsM j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- **The chain for an abstract map** ([CC] §7.2, Steps 4–6): if the sums of the refinement and
membrane terms along each chain, the top-scale error, and the averaged charge and Gauss-formula
errors are small compared with `λ`, then `(9/64) λ² (k₁ + 1) ≤ 39 C_b c_η² ‖D²U‖²`. -/
theorem chain_core (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀)
    {V : Fin 3 → E2 → ℝ} (hV : ∀ α, ContDiff ℝ 2 (V α))
    (hVeq : ∀ x ∈ topT, (∀ ι, gradU U x ι = gradU V x ι) ∧ ∀ i ι, d2U U i ι x = d2U V i ι x)
    (hVg : ∀ x ∈ topT, ‖gradU V x‖ ≤ √5) {lam : ℝ} (hlam0 : 0 < lam)
    (hlamV : lobeN (bP b₀) (etaR 0) V = lam) {k₁ j₁ j₂ : ℕ} (hj12 : j₁ ≤ j₂)
    (hj1 : epsM j₁ ≤ 1 / 16) (hm : k₁ + j₂ ≤ mstar) (hk₁ : 4 * r₀ ≤ epsM k₁)
    (hRM : ∀ j, j₁ ≤ j → j ≤ j₂ → 60 * CL * cEta * epsM j * (∫ x, hessSqU U x) +
      6 * cH2 ker * cPsi ker Zc * (12 * 4 ^ j * 2 ^ k₁ * √(∫ y, e y ^ 2) +
        4 ^ (k₁ + j) * ∫ y, e y ^ 2) ≤ lam / 4)
    (hT : ∀ j, j₁ ≤ j → j ≤ j₂ → 18 * CL * cEta * epsM j * (∫ x, hessSqU U x) ≤ lam / 4)
    (hG : Zc * cCar ker *
        (∑ α, ((∫ x, hessSq (U α) x) + finestRem ker N (U α))) +
      (errA ker CG Mt * (4 ^ (k₁ + j₂) * (∫ y, e y ^ 2) + 16 ^ (k₁ + j₂) * (∫ y, e y ^ 2) ^ 2) +
        errB ker CG Mt * (cSM * Mt * ∫ x, hessSqU U x)) ≤ ((j₂ + 1 - j₁ : ℕ) : ℝ) * (lam / 8)) :
    9 / 64 * lam ^ 2 * (k₁ + 1) ≤ 39 * Cb * cEta ^ 2 * ∫ x, hessSqU U x := by
  set J := Finset.Icc j₁ j₂
  have hJne : J.Nonempty := Finset.nonempty_Icc.2 hj12
  have hJmem : ∀ j ∈ J, j₁ ≤ j ∧ j ≤ j₂ := fun j hj => Finset.mem_Icc.1 hj
  have hjs : ∀ j ∈ J, epsM j ≤ 1 / 16 := fun j hj => (epsM_anti (hJmem j hj).1).trans hj1
  have hjm : ∀ j ∈ J, k₁ + j ≤ mstar := fun j hj => by have := (hJmem j hj).2; omega
  set Λ : ℕ → ℕ → ℝ := fun k j => lobeN (bP b₀) (etaR k) (PmF ker (k + j) N U)
  set Lo : ℕ → ℕ → ℝ := fun k j =>
    (lobeN (bP b₀) (etaR (k + 1)) (PmF ker (k + j + 1) N U) -
      lobeN (bP b₀) (etaR (k + 1)) (PmF ker (k + j) N U)) + memT ker b₀ U N k (k + j)
  set Gl : ℕ → ℕ → ℝ := fun k j => chT ker b₀ U N k (k + j) + errT ker b₀ U N k (k + j)
  have hcard : (J.card : ℝ) = ((j₂ + 1 - j₁ : ℕ) : ℝ) := by
    simp only [J, Nat.card_Icc]
  refine chain_abstract (J := J) (k₁ := k₁) hJne hlam0.le Λ Lo Gl ?_ ?_ ?_ ?_ ?_
  · intro j hj k hk
    have hkN : k + j < N := hS.lt_of_le (by have := hjm j hj; omega)
    have hsplit := octave_split hF hS hkN k
    simp only [Λ, Lo, Gl]
    rw [show k + 1 + j = k + j + 1 by omega]
    linarith
  · intro j hj
    have hr₁ : r₀ + epsM j ≤ 1 := by
      have := epsM_le_one k₁; have := hS.r₀_nn; have := hjs j hj; linarith
    have h := abs_top_le hF hS hV hVeq hVg hr₁ (by have := hjm j hj; omega)
    rw [hlamV] at h
    have h2 := hT j (hJmem j hj).1 (hJmem j hj).2
    simp only [Λ, zero_add]
    have := (abs_le.1 h).1
    linarith
  · intro j hj
    have h1 := sum_ref_le hF hS hk₁ (hjs j hj) (hjm j hj)
    have h2 := sum_mem_le hF hS hk₁ (hjs j hj) (hjm j hj)
    have h3 := hRM j (hJmem j hj).1 (hJmem j hj).2
    calc ∑ k ∈ Finset.range k₁, |Lo k j| ≤ ∑ k ∈ Finset.range k₁,
          (|lobeN (bP b₀) (etaR (k + 1)) (PmF ker (k + j + 1) N U) -
            lobeN (bP b₀) (etaR (k + 1)) (PmF ker (k + j) N U)| +
            |memT ker b₀ U N k (k + j)|) := Finset.sum_le_sum fun k _ => abs_add_le _ _
      _ = _ := Finset.sum_add_distrib
      _ ≤ lam / 4 := by linarith
  · have hJ : ∀ j ∈ J, ∀ k < k₁, k + j ≤ mstar := fun j hj k hk => by
      have := hjm j hj; omega
    have h1 := sum_chT_le hF hS hk₁ hjs hJ
    have h2 := sum_errT_le hF hS (J := J) (k₁ := k₁) hk₁ hjs (fun j hj => (hJmem j hj).2) hm
    rw [hcard]
    calc ∑ j ∈ J, ∑ k ∈ Finset.range k₁, |Gl k j| ≤ ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
          (|chT ker b₀ U N k (k + j)| + |errT ker b₀ U N k (k + j)|) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => abs_add_le _ _
      _ = (∑ j ∈ J, ∑ k ∈ Finset.range k₁, |chT ker b₀ U N k (k + j)|) +
          ∑ j ∈ J, ∑ k ∈ Finset.range k₁, |errT ker b₀ U N k (k + j)| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
      _ ≤ _ := by linarith
  · intro j hj
    exact sum_sq_lobe_le hF hS hk₁ (hjs j hj) (hjm j hj)

end ClampedCone.Plate
