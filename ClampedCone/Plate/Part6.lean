/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Part5
/-!
# Proof of [CC] Theorem 2.1, part 6: the Gauss-formula error

[CC] §7.2, Step 4, Gauss-formula error. The metric of the mollified map is
`g_m = P_m g - Cov_m` (not `P_m g`), so by [CC] Lemma 4.1
`|Dg_m| ≤ |DP_m(g - Id)| + C ε_m⁻¹ Var^B_m`, `|g_m - Id| ≤ |P_m(g - Id)| + c₁ Var^B_m`; where
`|n(DU_m)| < ½`, `|g_m - Id| ≳ 1`. The metric terms are estimated through the kernel
(`|g - Id| ≤ 3e(3+e)`, the derivative falls on `Ω_m`); the variance term
`ε_m⁻² ∫ μ_k (Var^B_m)²` is left in `abs_errT_le` and summed in `Part7` by [CC] Lemma 4.6.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Plate

/-! ### Algebra of the metric -/

/-- Lagrange's identity: `|p × q|² = g₀₀g₁₁ - g₀₁²`. -/
theorem normSq_NP_gradU (V : Fin 3 → E2 → ℝ) (x : E2) :
    ‖NP (gradU V x)‖ ^ 2 = gmet V 0 0 x * gmet V 1 1 x - gmet V 0 1 x ^ 2 := by
  rw [normSq_e3]
  obtain ⟨h0, h1, h2⟩ := NP_apply (gradU V x)
  rw [Fin.sum_univ_three, h0, h1, h2]
  simp only [gmet, gradU_apply, Fin.sum_univ_three]
  ring

/-- Where `|n| < ½`, `1 ≤ 16 |g - Id|²`. -/
theorem one_le_of_NP_small {V : Fin 3 → E2 → ℝ} {x : E2} (hN : ‖NP (gradU V x)‖ < 1 / 2) :
    1 ≤ 16 * ((gmet V 0 0 x - 1) ^ 2 + 2 * gmet V 0 1 x ^ 2 + (gmet V 1 1 x - 1) ^ 2) := by
  have hdet : gmet V 0 0 x * gmet V 1 1 x - gmet V 0 1 x ^ 2 < 1 / 4 := by
    rw [← normSq_NP_gradU]
    have := norm_nonneg (NP (gradU V x))
    nlinarith
  by_contra hF; push Not at hF
  set e0 := gmet V 0 0 x - 1
  set e1 := gmet V 1 1 x - 1
  set c := gmet V 0 1 x
  have h0 : e0 ^ 2 < 1 / 16 := by nlinarith [sq_nonneg c, sq_nonneg e1]
  have h1 : e1 ^ 2 < 1 / 16 := by nlinarith [sq_nonneg c, sq_nonneg e0]
  have hc : c ^ 2 < 1 / 32 := by nlinarith [sq_nonneg e0, sq_nonneg e1]
  have ha0 : |e0| < 1 / 4 := by
    rw [← Real.sqrt_sq_eq_abs]; rw [show (1 / 4 : ℝ) = √(1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h0
  have ha1 : |e1| < 1 / 4 := by
    rw [← Real.sqrt_sq_eq_abs]; rw [show (1 / 4 : ℝ) = √(1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  have hdet' : (1 + e0) * (1 + e1) - c ^ 2 < 1 / 4 := by
    simp only [e0, e1]; ring_nf; ring_nf at hdet; linarith
  have := abs_lt.1 ha0; have := abs_lt.1 ha1
  nlinarith

theorem gmet_symm (V : Fin 3 → E2 → ℝ) (y : E2) : gmet V 1 0 y = gmet V 0 1 y := by
  unfold gmet; exact Finset.sum_congr rfl fun α _ => mul_comm _ _

/-! ### The metric of the mollified map -/

variable {ker : Kernel} {U : Fin 3 → E2 → ℝ} {N mstar : ℕ} {Mt : ℝ} {e : E2 → ℝ} {r₀ : ℝ}
variable {b₀ : E3 → E3} {Zc CG CL Cb : ℝ}

/-- `g - Id`. -/
def metA (U : Fin 3 → E2 → ℝ) (a b : Fin 2) (y : E2) : ℝ := gmet U a b y - kron a b

theorem continuous_gmet {V : Fin 3 → E2 → ℝ} (hV : ∀ α, ContDiff ℝ 1 (V α)) (a b : Fin 2) :
    Continuous (gmet V a b) :=
  continuous_finsetSum _ fun α _ => (continuous_pd_of_C1 (hV α) a).mul
    (continuous_pd_of_C1 (hV α) b)

theorem continuous_metA (hS : Setup ker U N mstar Mt e r₀) (a b : Fin 2) :
    Continuous (metA U a b) :=
  (continuous_gmet (fun α => (hS.smooth α).of_le (by norm_num)) a b).sub continuous_const

/-- `g_m = P_m(g - Id) + Id - Cov_m`. -/
theorem gmet_Pm_eq (hS : Setup ker U N mstar Mt e r₀) (m : ℕ) (a b : Fin 2) (x : E2) :
    gmet (PmF ker m N U) a b x = Pm ker m N (metA U a b) x + kron a b - covM ker m N U a b x := by
  have e1 : (fun y => ∑ α, pd a (U α) y * pd b (U α) y) = fun y => metA U a b y + kron a b := by
    funext y; simp only [metA, gmet]; ring
  have e2 : Pm ker m N (fun y => metA U a b y + kron a b) x = Pm ker m N (metA U a b) x +
      kron a b := by
    rw [Pm_add ker m N (continuous_metA hS a b) continuous_const, Pm_const]
  unfold covM gmet PmF
  rw [e1, e2]
  ring

theorem pd_gmet_Pm_eq (hS : Setup ker U N mstar Mt e r₀) {m : ℕ} (hm : m < N) (a b k : Fin 2)
    (x : E2) : pd k (gmet (PmF ker m N U) a b) x =
      pd k (Pm ker m N (metA U a b)) x - pd k (covM ker m N U a b) x := by
  have hP : Differentiable ℝ (Pm ker m N (metA U a b)) :=
    (contDiff_Pm ker hm (continuous_metA hS a b)).differentiable (by simp)
  have hC : Differentiable ℝ (covM ker m N U a b) := by
    have h1c : ContDiff ℝ ∞ (Pm ker m N fun y => ∑ α, pd a (U α) y * pd b (U α) y) :=
      contDiff_Pm ker hm (continuous_gmet (fun α => (hS.smooth α).of_le (by norm_num)) a b)
    have h1 : Differentiable ℝ (Pm ker m N fun y => ∑ α, pd a (U α) y * pd b (U α) y) :=
      h1c.differentiable (by simp)
    have h2 : ∀ α (c : Fin 2), Differentiable ℝ (pd c (Pm ker m N (U α))) := fun α c =>
      (contDiff_pd_smooth (hS.smooth_m hm α) c).differentiable (by simp)
    unfold covM
    exact h1.sub (Differentiable.fun_sum fun α _ => (h2 α a).mul (h2 α b))
  have e : gmet (PmF ker m N U) a b = fun y => (Pm ker m N (metA U a b) y + kron a b) -
      covM ker m N U a b y := funext (gmet_Pm_eq hS m a b)
  rw [e, pd_sub (hP.add_const _) hC, pd_add hP (differentiable_const _), pd_const_fun]
  simp

/-! ### Pointwise bound of the error -/

/-- `Σ_{ab} (P_m(g - Id)_{ab})²`. -/
def metP0 (ker : Kernel) (U : Fin 3 → E2 → ℝ) (m N : ℕ) (x : E2) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, Pm ker m N (metA U a b) x ^ 2

/-- `Σ_{k,ab} (∂ₖP_m(g - Id)_{ab})²`. -/
def metP1 (ker : Kernel) (U : Fin 3 → E2 → ℝ) (m N : ℕ) (x : E2) : ℝ :=
  ∑ k : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, pd k (Pm ker m N (metA U a b)) x ^ 2

/-- **The Gauss-formula error, pointwise** (on `B̄₂`, `m ≤ m_*`). -/
theorem abs_err_pt_le (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀) {m : ℕ}
    (hm : m ≤ mstar) {x : E2} (hx0 : r₀ + epsM m ≤ ‖x‖) (hx : ‖x‖ ≤ 2) :
    |curlN (bP b₀) (PmF ker m N U) x -
        ZP b₀ (gradU (PmF ker m N U) x) * DetU (PmF ker m N U) x| ≤
      CG * (2 * metP1 ker U m N x + 32 * cAmp ker ^ 2 * Mt / epsM m ^ 2 * metP0 ker U m N x +
        (16 * cCov ker ^ 2 + 128 * cAmp ker ^ 4 * Mt) / epsM m ^ 2 *
          varB m (gradF U) x ^ 2) := by
  have hmN := hS.lt_of_le hm
  have hU3 : ∀ α, ContDiff ℝ 3 (PmF ker m N U α) := fun α => hS.smooth_m' hmN α
  refine (hF.gauss hU3 x (hS.slope m hm x hx0 hx)).trans (mul_le_mul_of_nonneg_left ?_ hF.CG_nn)
  obtain ⟨hc1, hcc, hamp⟩ := amp_spec ker
  have hU1 : ∀ α, ContDiff ℝ 1 (U α) := fun α => (hS.smooth α).of_le (by norm_num)
  obtain ⟨-, hcov, hdcov⟩ := hamp (d := 3) U hU1 hmN x
  set V := varB m (gradF U) x
  have hV0 : 0 ≤ V := varB_nonneg' m _ x
  have hε := epsM_pos m
  have hMt := hS.Mt_nonneg
  have hP0 : 0 ≤ metP0 ker U m N x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP1 : 0 ≤ metP1 ker U m N x := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the derivative of the metric
  have hdg : dgSq (PmF ker m N U) x ≤ 2 * metP1 ker U m N x + 16 * cCov ker ^ 2 * V ^ 2 /
      epsM m ^ 2 := by
    have hb : ∀ k a b, pd k (gmet (PmF ker m N U) a b) x ^ 2 ≤
        2 * pd k (Pm ker m N (metA U a b)) x ^ 2 + 2 * (cCov ker / epsM m * V) ^ 2 := by
      intro k a b
      rw [pd_gmet_Pm_eq hS hmN a b k x]
      have h := hdcov a b k
      have hsq : pd k (covM ker m N U a b) x ^ 2 ≤ (cCov ker / epsM m * V) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h 2
        rwa [sq_abs] at this
      nlinarith [sq_nonneg (pd k (Pm ker m N (metA U a b)) x + pd k (covM ker m N U a b) x)]
    have e : (cCov ker / epsM m * V) ^ 2 = cCov ker ^ 2 * V ^ 2 / epsM m ^ 2 := by
      field_simp
    unfold dgSq metP1
    simp only [Fin.sum_univ_two] at *
    have := hb 0 0 0; have := hb 0 0 1; have := hb 0 1 0; have := hb 0 1 1
    have := hb 1 0 0; have := hb 1 0 1; have := hb 1 1 0; have := hb 1 1 1
    rw [e] at *
    have : 16 * cCov ker ^ 2 * V ^ 2 / epsM m ^ 2 = 8 * (2 * (cCov ker ^ 2 * V ^ 2 / epsM m ^ 2)) :=
      by ring
    linarith
  -- the degenerate set
  have hnd : (if ‖NP (gradU (PmF ker m N U) x)‖ < 1 / 2 then hessSqU (PmF ker m N U) x else 0) ≤
      32 * cAmp ker ^ 2 * Mt / epsM m ^ 2 * metP0 ker U m N x +
        128 * cAmp ker ^ 4 * Mt / epsM m ^ 2 * V ^ 2 := by
    split_ifs with hN
    · have h1 := one_le_of_NP_small hN
      have hg : ∀ a b, (gmet (PmF ker m N U) a b x - kron a b) ^ 2 ≤
          2 * Pm ker m N (metA U a b) x ^ 2 + 2 * (cAmp ker * V) ^ 2 := by
        intro a b
        rw [gmet_Pm_eq hS m a b x]
        have h := hcov a b
        have hsq : covM ker m N U a b x ^ 2 ≤ (cAmp ker * V) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) h 2
          rwa [sq_abs] at this
        nlinarith [sq_nonneg (Pm ker m N (metA U a b) x + covM ker m N U a b x)]
      have hsym : gmet (PmF ker m N U) 1 0 x = gmet (PmF ker m N U) 0 1 x := gmet_symm _ x
      have k00 := hg 0 0; have k01 := hg 0 1; have k10 := hg 1 0; have k11 := hg 1 1
      simp only [kron, ite_true, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, sub_zero, hsym] at k00 k01 k10 k11
      have h2 : 1 ≤ 16 * (2 * metP0 ker U m N x + 8 * (cAmp ker * V) ^ 2) := by
        unfold metP0; simp only [Fin.sum_univ_two]; nlinarith
      have hH := hS.hess_le hm hx0
      have hH' : hessSqU (PmF ker m N U) x ≤ cAmp ker ^ 2 * Mt / epsM m ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc hessSqU (PmF ker m N U) x ≤ cAmp ker ^ 2 * Mt / epsM m ^ 2 * 1 := by
            rw [mul_one]; exact hH'
        _ ≤ cAmp ker ^ 2 * Mt / epsM m ^ 2 *
            (16 * (2 * metP0 ker U m N x + 8 * (cAmp ker * V) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    · positivity
  have e3 : (16 * cCov ker ^ 2 + 128 * cAmp ker ^ 4 * Mt) / epsM m ^ 2 * V ^ 2 =
      16 * cCov ker ^ 2 * V ^ 2 / epsM m ^ 2 + 128 * cAmp ker ^ 4 * Mt / epsM m ^ 2 * V ^ 2 := by
    ring
  rw [e3]
  linarith

/-! ### Kernel majorants of the metric terms -/

/-- `(∫ K(y) F(x-y))² ≤ (162 ∫K + 18 S ‖e‖₂²) ∫ K(y) e(x-y)²` for `F = 9e + 3e²`. -/
theorem kernel_F_sq_le {K : E2 → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (hK0 : ∀ y, 0 ≤ K y) {S : ℝ} (hKS : ∀ y, K y ≤ S) (he : Continuous e)
    (hec : HasCompactSupport e) (he0 : ∀ y, 0 ≤ e y) (x : E2) :
    (∫ y, K y * (9 * e (x - y) + 3 * e (x - y) ^ 2)) ^ 2 ≤
      (162 * (∫ y, K y) + 18 * S * ∫ y, e y ^ 2) * ∫ y, K y * e (x - y) ^ 2 := by
  have hc1 : Continuous fun y => e (x - y) := he.comp (continuous_const.sub continuous_id)
  have i1 : Integrable fun y => K y * e (x - y) :=
    (hK.mul hc1).integrable_of_hasCompactSupport hKc.mul_right
  have i2 : Integrable fun y => K y * e (x - y) ^ 2 :=
    (hK.mul (hc1.pow 2)).integrable_of_hasCompactSupport hKc.mul_right
  have e1 : ∫ y, K y * (9 * e (x - y) + 3 * e (x - y) ^ 2) =
      9 * (∫ y, K y * e (x - y)) + 3 * ∫ y, K y * e (x - y) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 9)
      (i2.const_mul 3)]
    congr 1; funext y; ring
  rw [e1]
  set a1 := ∫ y, K y * e (x - y)
  set a2 := ∫ y, K y * e (x - y) ^ 2
  have ha2 : 0 ≤ a2 := integral_nonneg fun y => mul_nonneg (hK0 y) (sq_nonneg _)
  have hcs : a1 ^ 2 ≤ (∫ y, K y) * a2 := sq_kernelInt_le hK hKc hK0 he he0 x
  have he2 : Continuous fun y => e y ^ 2 := he.pow 2
  have he2s : HasCompactSupport fun y => e y ^ 2 :=
    hec.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hsup : a2 ≤ S * ∫ y, e y ^ 2 :=
    kernelInt_le_sup (f := fun y => e y ^ 2) hKS hK0 he2 he2s (fun y => sq_nonneg _) x
  nlinarith [sq_nonneg (3 * a1 - a2), mul_le_mul_of_nonneg_right hsup ha2]

theorem tsupport_OmK_subset (ker : Kernel) (m N : ℕ) :
    tsupport (OmK ker m N) ⊆ closedBall 0 (epsM m / 2) := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨-, -, -, -, h0, -⟩ := hΩ m N
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hy (h0 y (le_of_lt (not_le.1 h)))

theorem abs_metA_le (hS : Setup ker U N mstar Mt e r₀) {z : E2} (hz0 : r₀ ≤ ‖z‖) (hz : ‖z‖ < 4)
    (a b : Fin 2) : |metA U a b z| ≤ 9 * e z + 3 * e z ^ 2 := by
  have := hS.met z hz0 hz a b
  unfold metA; linarith

theorem r₀_le_norm_sub {r₀ : ℝ} {x y : E2} {m : ℕ} (hx0 : r₀ + epsM m ≤ ‖x‖)
    (hy : ‖y‖ ≤ epsM m / 2) : r₀ ≤ ‖x - y‖ := by
  have := norm_sub_norm_le x y; have := epsM_pos m; linarith

theorem norm_sub_lt_four {x y : E2} (hx : ‖x‖ ≤ 2) {m : ℕ} (hy : ‖y‖ ≤ epsM m / 2) :
    ‖x - y‖ < 4 := by
  have := norm_sub_le x y; have := epsM_le_one m; linarith

/-- `|P_m(g - Id)| ≤ ∫ Ω_m(y) F(x - y)` on `B̄₂`. -/
theorem abs_Pm_metA_le (hS : Setup ker U N mstar Mt e r₀) {m : ℕ} (hm : m < N) {x : E2}
    (hx0 : r₀ + epsM m ≤ ‖x‖) (hx : ‖x‖ ≤ 2) (a b : Fin 2) :
    |Pm ker m N (metA U a b) x| ≤
      ∫ y, OmK ker m N y * (9 * e (x - y) + 3 * e (x - y) ^ 2) := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨hs, h0, -⟩ := hΩ m N
  refine (abs_Pm_le_integral ker hm (continuous_metA hS a b) x).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (h0 y) (abs_nonneg _)) ?_
      (Eventually.of_forall fun y => ?_))
  · have hc1 : Continuous fun y => e (x - y) := hS.e_cont.comp (continuous_const.sub continuous_id)
    exact Continuous.integrable_of_hasCompactSupport
      (hs.continuous.mul ((continuous_const.mul hc1).add (continuous_const.mul (hc1.pow 2))))
      (hasCompactSupport_OmK ker m N).mul_right
  · by_cases hy : OmK ker m N y = 0
    · simp [hy]
    · have hy' : ‖y‖ ≤ epsM m / 2 := by
        simpa using tsupport_OmK_subset ker m N (subset_tsupport _ hy)
      exact mul_le_mul_of_nonneg_left (abs_metA_le hS (r₀_le_norm_sub hx0 hy')
        (norm_sub_lt_four hx hy') a b) (h0 y)

/-- `|∂ₖP_m(g - Id)| ≤ ∫ |∇Ω_m(y)| F(x - y)` on `B̄₂`. -/
theorem abs_pd_Pm_metA_le (hS : Setup ker U N mstar Mt e r₀) {m : ℕ} (hm : m < N) {x : E2}
    (hx0 : r₀ + epsM m ≤ ‖x‖) (hx : ‖x‖ ≤ 2) (a b k : Fin 2) :
    |pd k (Pm ker m N (metA U a b)) x| ≤
      ∫ y, ‖fderiv ℝ (OmK ker m N) y‖ * (9 * e (x - y) + 3 * e (x - y) ^ 2) := by
  obtain ⟨-, hΩ⟩ := om_spec ker
  obtain ⟨hs, -⟩ := hΩ m N
  refine (abs_pd_Pm_le ker hm (continuous_metA hS a b) k x).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (norm_nonneg _)
      (abs_nonneg _)) ?_ (Eventually.of_forall fun y => ?_))
  · have hc1 : Continuous fun y => e (x - y) := hS.e_cont.comp (continuous_const.sub continuous_id)
    exact (((hs.continuous_fderiv (by simp)).norm).mul ((continuous_const.mul hc1).add
      (continuous_const.mul (hc1.pow 2)))).integrable_of_hasCompactSupport
      ((hasCompactSupport_OmK ker m N).fderiv (𝕜 := ℝ)).norm.mul_right
  · by_cases hy : fderiv ℝ (OmK ker m N) y = 0
    · simp [hy]
    · have hy' : ‖y‖ ≤ epsM m / 2 := by
        simpa using tsupport_OmK_subset ker m N (support_fderiv_subset ℝ hy)
      exact mul_le_mul_of_nonneg_left (abs_metA_le hS (r₀_le_norm_sub hx0 hy')
        (norm_sub_lt_four hx hy') a b) (norm_nonneg _)

/-! ### The integrated error -/

theorem one_div_epsM_sq (m : ℕ) : 1 / epsM m ^ 2 = 4 ^ m := by
  unfold epsM; rw [← pow_mul, mul_comm, pow_mul, one_div, ← inv_pow]; norm_num

theorem continuous_gradF (hS : Setup ker U N mstar Mt e r₀) (ι : Fin 2 × Fin 3) :
    Continuous (gradF U ι) := continuous_pd_of_C1 ((hS.smooth ι.2).of_le (by norm_num)) ι.1

theorem hasCompactSupport_gradF (hS : Setup ker U N mstar Mt e r₀) (ι : Fin 2 × Fin 3) :
    HasCompactSupport (gradF U ι) := hasCompactSupport_pd (hS.csupp ι.2) ι.1

theorem continuous_varB_U (hS : Setup ker U N mstar Mt e r₀) (m : ℕ) :
    Continuous (varB m (gradF U)) :=
  continuous_varB m (continuous_gradF hS) (hasCompactSupport_gradF hS)

/-- The constants of the Gauss-formula error. -/
def errA (ker : Kernel) (CG Mt : ℝ) : ℝ :=
  CG * (2880 * cOm ker ^ 2 + 20736 * cAmp ker ^ 2 * Mt * (1 + cOm ker))

def errB (ker : Kernel) (CG Mt : ℝ) : ℝ := CG * (16 * cCov ker ^ 2 + 128 * cAmp ker ^ 4 * Mt)

/-- **The Gauss-formula error of one octave** ([CC] §7.2, Step 4). -/
theorem abs_errT_le (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀) {k m : ℕ}
    (hk : 4 * r₀ ≤ epsM k) (hkm : epsM m ≤ epsM k / 4) (hm : m ≤ mstar) :
    |errT ker b₀ U N k m| ≤ errA ker CG Mt * (4 ^ m * (∫ y, e y ^ 2) + 16 ^ m * (∫ y, e y ^ 2) ^ 2)
      + errB ker CG Mt * 4 ^ m * ∫ x, muR k x * varB m (gradF U) x ^ 2 := by
  have hmN := hS.lt_of_le hm
  obtain ⟨hcΩ, hΩ⟩ := om_spec ker
  obtain ⟨hs, h0, -, hint1, -, hsup0, hsup1, hI1⟩ := hΩ m N
  have hc1 := (amp_spec ker).1
  have hcc := (amp_spec ker).2.1
  have hMt := hS.Mt_nonneg
  have hCG := hF.CG_nn
  set Δ := ∫ y, e y ^ 2
  have hΔ : 0 ≤ Δ := integral_nonneg fun y => sq_nonneg _
  set Ω := OmK ker m N
  set K1 : E2 → ℝ := fun y => ‖fderiv ℝ Ω y‖
  have hK1c : Continuous K1 := (hs.continuous_fderiv (by simp)).norm
  have hK1s : HasCompactSupport K1 := ((hasCompactSupport_OmK ker m N).fderiv (𝕜 := ℝ)).norm
  have hΩc := hasCompactSupport_OmK ker m N
  set I1 := ∫ y, K1 y
  have hI10 : 0 ≤ I1 := integral_nonneg fun y => norm_nonneg _
  set S0 := cOm ker * 4 ^ m
  set S1 := cOm ker * 8 ^ m
  set a2 : E2 → ℝ := fun x => ∫ y, Ω y * e (x - y) ^ 2
  set b2 : E2 → ℝ := fun x => ∫ y, K1 y * e (x - y) ^ 2
  have he2 : Continuous fun y => e y ^ 2 := hS.e_cont.pow 2
  have he2s : HasCompactSupport fun y => e y ^ 2 :=
    hS.e_cs.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have ha2c : Continuous a2 := continuous_kernelInt (f := fun y => e y ^ 2) hs.continuous hΩc he2
  have hb2c : Continuous b2 := continuous_kernelInt (f := fun y => e y ^ 2) hK1c hK1s he2
  have ha2i : Integrable a2 :=
    integrable_kernelInt (f := fun y => e y ^ 2) hs.continuous hΩc he2 he2s
  have hb2i : Integrable b2 := integrable_kernelInt (f := fun y => e y ^ 2) hK1c hK1s he2 he2s
  have ha20 : ∀ x, 0 ≤ a2 x := fun x => integral_nonneg fun y => mul_nonneg (h0 y) (sq_nonneg _)
  have hb20 : ∀ x, 0 ≤ b2 x := fun x => integral_nonneg fun y => mul_nonneg (norm_nonneg _)
    (sq_nonneg _)
  have ha2I : ∫ x, a2 x = Δ := by
    simp only [a2]; rw [integral_kernelInt hs.continuous hΩc he2 he2s, hint1, one_mul]
  have hb2I : ∫ x, b2 x = I1 * Δ :=
    integral_kernelInt (f := fun y => e y ^ 2) hK1c hK1s he2 he2s
  -- pointwise majorants of the metric terms on `B̄₂`
  have hP0 : ∀ x, r₀ + epsM m ≤ ‖x‖ → ‖x‖ ≤ 2 →
      metP0 ker U m N x ≤ 4 * (162 + 18 * S0 * Δ) * a2 x := fun x hx0 hx => by
    have hb : ∀ a b, Pm ker m N (metA U a b) x ^ 2 ≤ (162 + 18 * S0 * Δ) * a2 x := fun a b => by
      have h1 := abs_Pm_metA_le hS hmN hx0 hx a b
      have h2 := kernel_F_sq_le hs.continuous hΩc h0 (S := S0) hsup0 hS.e_cont hS.e_cs
        hS.e_nonneg x
      rw [hint1, mul_one] at h2
      exact (sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2).trans h2
    unfold metP0; simp only [Fin.sum_univ_two]
    linarith [hb 0 0, hb 0 1, hb 1 0, hb 1 1]
  have hP1 : ∀ x, r₀ + epsM m ≤ ‖x‖ → ‖x‖ ≤ 2 →
      metP1 ker U m N x ≤ 8 * (162 * I1 + 18 * S1 * Δ) * b2 x :=
    fun x hx0 hx => by
    have hb : ∀ a b k, pd k (Pm ker m N (metA U a b)) x ^ 2 ≤ (162 * I1 + 18 * S1 * Δ) * b2 x :=
      fun a b k => by
      have h1 := abs_pd_Pm_metA_le hS hmN hx0 hx a b k
      have h2 := kernel_F_sq_le hK1c hK1s (fun y => norm_nonneg _) (S := S1) hsup1 hS.e_cont
        hS.e_cs hS.e_nonneg x
      exact (sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2).trans h2
    unfold metP1; simp only [Fin.sum_univ_two]
    linarith [hb 0 0 0, hb 0 1 0, hb 1 0 0, hb 1 1 0, hb 0 0 1, hb 0 1 1, hb 1 0 1, hb 1 1 1]
  -- the majorant
  set V : E2 → ℝ := fun x => varB m (gradF U) x
  have hVc : Continuous V := continuous_varB_U hS m
  set c0 := 32 * cAmp ker ^ 2 * Mt / epsM m ^ 2
  set cv := (16 * cCov ker ^ 2 + 128 * cAmp ker ^ 4 * Mt) / epsM m ^ 2
  have hc0 : 0 ≤ c0 := div_nonneg (mul_nonneg (by positivity) hMt) (by positivity)
  have hcv : 0 ≤ cv := div_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) hMt))
    (by positivity)
  set G : E2 → ℝ := fun x => CG * (2 * (8 * (162 * I1 + 18 * S1 * Δ) * b2 x) +
    c0 * (4 * (162 + 18 * S0 * Δ) * a2 x) + cv * V x ^ 2)
  have hGc : Continuous G := continuous_const.mul (((continuous_const.mul
    (continuous_const.mul hb2c)).add (continuous_const.mul (continuous_const.mul ha2c))).add
    (continuous_const.mul (hVc.pow 2)))
  have hS00 : 0 ≤ S0 := mul_nonneg hcΩ (by positivity)
  have hS10 : 0 ≤ S1 := mul_nonneg hcΩ (by positivity)
  have hB1 : 0 ≤ 162 * I1 + 18 * S1 * Δ := by
    have := mul_nonneg hS10 hΔ; linarith
  have hB0 : 0 ≤ 162 + 18 * S0 * Δ := by
    have := mul_nonneg hS00 hΔ; linarith
  have hpt : ∀ x, |muR k x * (curlN (bP b₀) (PmF ker m N U) x -
      ZP b₀ (gradU (PmF ker m N U) x) * DetU (PmF ker m N U) x)| ≤ muR k x * G x := fun x => by
    rw [abs_mul, abs_of_nonneg (muR_nonneg k x)]
    by_cases hx : x ∈ annT k
    · refine mul_le_mul_of_nonneg_left ?_ (muR_nonneg k x)
      have hx2 := norm_le_two_of_mem_annT hx
      have hx0 : r₀ + epsM m ≤ ‖x‖ := by have := hx.1; linarith
      refine (abs_err_pt_le hF hS hm hx0 hx2).trans (mul_le_mul_of_nonneg_left ?_ hCG)
      have q0 := hP0 x hx0 hx2
      have q1 := hP1 x hx0 hx2
      have := mul_le_mul_of_nonneg_left q0 hc0
      have hcv' : (16 * cCov ker ^ 2 + 128 * cAmp ker ^ 4 * Mt) / epsM m ^ 2 *
          varB m (gradF U) x ^ 2 = cv * V x ^ 2 := rfl
      rw [hcv']
      linarith
    · rw [(muR_eq_zero_of_notMem hx).1]; simp
  have hμG : Integrable fun x => muR k x * G x :=
    ((contDiff_muR k).continuous.mul hGc).integrable_of_hasCompactSupport
      (hasCompactSupport_muR k).mul_right
  have hμb : ∫ x, muR k x * b2 x ≤ I1 * Δ := by
    rw [← hb2I]
    exact integral_mono (((contDiff_muR k).continuous.mul hb2c).integrable_of_hasCompactSupport
      (hasCompactSupport_muR k).mul_right) hb2i fun x => by
        have := muR_le_one k x; have := muR_nonneg k x; have := hb20 x; nlinarith
  have hμa : ∫ x, muR k x * a2 x ≤ Δ := by
    rw [← ha2I]
    exact integral_mono (((contDiff_muR k).continuous.mul ha2c).integrable_of_hasCompactSupport
      (hasCompactSupport_muR k).mul_right) ha2i fun x => by
        have := muR_le_one k x; have := muR_nonneg k x; have := ha20 x; nlinarith
  have iμb : Integrable fun x => muR k x * b2 x :=
    ((contDiff_muR k).continuous.mul hb2c).integrable_of_hasCompactSupport
      (hasCompactSupport_muR k).mul_right
  have iμa : Integrable fun x => muR k x * a2 x :=
    ((contDiff_muR k).continuous.mul ha2c).integrable_of_hasCompactSupport
      (hasCompactSupport_muR k).mul_right
  have iμV : Integrable fun x => muR k x * V x ^ 2 :=
    ((contDiff_muR k).continuous.mul (hVc.pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_muR k).mul_right
  have hGint : ∫ x, muR k x * G x = CG * (16 * (162 * I1 + 18 * S1 * Δ) * ∫ x, muR k x * b2 x) +
      CG * (c0 * (4 * (162 + 18 * S0 * Δ)) * ∫ x, muR k x * a2 x) +
      CG * cv * ∫ x, muR k x * V x ^ 2 := by
    have e : (fun x => muR k x * G x) = fun x =>
        CG * (16 * (162 * I1 + 18 * S1 * Δ)) * (muR k x * b2 x) +
        CG * (c0 * (4 * (162 + 18 * S0 * Δ))) * (muR k x * a2 x) +
        CG * cv * (muR k x * V x ^ 2) := by
      funext x; simp only [G]; ring
    have j1 : Integrable fun x => CG * (16 * (162 * I1 + 18 * S1 * Δ)) * (muR k x * b2 x) :=
      iμb.const_mul _
    have j2 : Integrable fun x => CG * (c0 * (4 * (162 + 18 * S0 * Δ))) * (muR k x * a2 x) :=
      iμa.const_mul _
    have j3 : Integrable fun x => CG * cv * (muR k x * V x ^ 2) := iμV.const_mul _
    have j12 : Integrable fun x => CG * (16 * (162 * I1 + 18 * S1 * Δ)) * (muR k x * b2 x) +
        CG * (c0 * (4 * (162 + 18 * S0 * Δ))) * (muR k x * a2 x) := j1.add j2
    rw [e, integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_const_mul]
    ring
  have hbound : |errT ker b₀ U N k m| ≤ ∫ x, muR k x * G x := by
    unfold errT
    rw [abs_neg]
    exact (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun x => abs_nonneg _) hμG (Eventually.of_forall hpt))
  refine hbound.trans ?_
  rw [hGint]
  -- arithmetic
  have hε2 : 1 / epsM m ^ 2 = 4 ^ m := one_div_epsM_sq m
  have hc0' : c0 = 32 * cAmp ker ^ 2 * Mt * 4 ^ m := by
    simp only [c0]; rw [← hε2]; ring
  have hcv' : cv = (16 * cCov ker ^ 2 + 128 * cAmp ker ^ 4 * Mt) * 4 ^ m := by
    simp only [cv]; rw [← hε2]; ring
  have hI1' : I1 ≤ cOm ker * 2 ^ m := hI1
  have p1 : (2 : ℝ) ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
  have p2 : (8 : ℝ) ^ m * 2 ^ m = 16 ^ m := by rw [← mul_pow]; norm_num
  have p3 : (4 : ℝ) ^ m * 4 ^ m = 16 ^ m := by rw [← mul_pow]; norm_num
  have h4 : (0 : ℝ) ≤ 4 ^ m := by positivity
  have h16 : (0 : ℝ) ≤ 16 ^ m := by positivity
  have hJ1 : 16 * (162 * I1 + 18 * S1 * Δ) * ∫ x, muR k x * b2 x ≤
      2592 * cOm ker ^ 2 * 4 ^ m * Δ + 288 * cOm ker ^ 2 * 16 ^ m * Δ ^ 2 := by
    have t1 : 16 * (162 * I1 + 18 * S1 * Δ) * ∫ x, muR k x * b2 x ≤
        16 * (162 * I1 + 18 * S1 * Δ) * (I1 * Δ) :=
      mul_le_mul_of_nonneg_left hμb (by linarith)
    have t2 : (162 * I1 + 18 * S1 * Δ) * I1 ≤
        (162 * (cOm ker * 2 ^ m) + 18 * S1 * Δ) * (cOm ker * 2 ^ m) :=
      mul_le_mul (by linarith) hI1' hI10 (by
        have := mul_nonneg hcΩ (by positivity : (0 : ℝ) ≤ 2 ^ m); have := mul_nonneg hS10 hΔ
        linarith)
    have t3 : (162 * (cOm ker * 2 ^ m) + 18 * S1 * Δ) * (cOm ker * 2 ^ m) =
        162 * cOm ker ^ 2 * 4 ^ m + 18 * cOm ker ^ 2 * 16 ^ m * Δ := by
      simp only [S1]; rw [← p1, ← p2]; ring
    have t4 := mul_le_mul_of_nonneg_right t2 hΔ
    rw [t3] at t4
    nlinarith
  have hJ2 : c0 * (4 * (162 + 18 * S0 * Δ)) * ∫ x, muR k x * a2 x ≤
      20736 * cAmp ker ^ 2 * Mt * 4 ^ m * Δ +
        2304 * cAmp ker ^ 2 * Mt * cOm ker * 16 ^ m * Δ ^ 2 := by
    have t1 : c0 * (4 * (162 + 18 * S0 * Δ)) * ∫ x, muR k x * a2 x ≤
        c0 * (4 * (162 + 18 * S0 * Δ)) * Δ :=
      mul_le_mul_of_nonneg_left hμa (mul_nonneg hc0 (by linarith))
    have t2 : c0 * (4 * (162 + 18 * S0 * Δ)) * Δ = 20736 * cAmp ker ^ 2 * Mt * 4 ^ m * Δ +
        2304 * cAmp ker ^ 2 * Mt * cOm ker * 16 ^ m * Δ ^ 2 := by
      rw [hc0']; simp only [S0]; rw [← p3]; ring
    linarith
  have hA : CG * (2592 * cOm ker ^ 2 * 4 ^ m * Δ + 288 * cOm ker ^ 2 * 16 ^ m * Δ ^ 2) +
      CG * (20736 * cAmp ker ^ 2 * Mt * 4 ^ m * Δ +
        2304 * cAmp ker ^ 2 * Mt * cOm ker * 16 ^ m * Δ ^ 2) ≤
      errA ker CG Mt * (4 ^ m * Δ + 16 ^ m * Δ ^ 2) := by
    unfold errA
    have hc2 : 0 ≤ CG * cOm ker ^ 2 := mul_nonneg hCG (sq_nonneg _)
    have hm2 : 0 ≤ CG * cAmp ker ^ 2 * Mt := mul_nonneg (mul_nonneg hCG (sq_nonneg _)) hMt
    have hΔ2 : 0 ≤ Δ ^ 2 := sq_nonneg _
    have n1 : 0 ≤ CG * cOm ker ^ 2 * 4 ^ m * Δ := mul_nonneg (mul_nonneg hc2 h4) hΔ
    have n2 : 0 ≤ CG * cAmp ker ^ 2 * Mt * cOm ker * 4 ^ m * Δ :=
      mul_nonneg (mul_nonneg (mul_nonneg hm2 hcΩ) h4) hΔ
    have n3 : 0 ≤ CG * cOm ker ^ 2 * 16 ^ m * Δ ^ 2 := mul_nonneg (mul_nonneg hc2 h16) hΔ2
    have n4 : 0 ≤ CG * cAmp ker ^ 2 * Mt * 16 ^ m * Δ ^ 2 := mul_nonneg (mul_nonneg hm2 h16) hΔ2
    have n5 : 0 ≤ CG * cAmp ker ^ 2 * Mt * cOm ker * 16 ^ m * Δ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hm2 hcΩ) h16) hΔ2
    linarith
  have hB : CG * cv * ∫ x, muR k x * V x ^ 2 =
      errB ker CG Mt * 4 ^ m * ∫ x, muR k x * varB m (gradF U) x ^ 2 := by
    rw [hcv']; unfold errB; ring
  have := mul_le_mul_of_nonneg_left hJ1 hCG
  have := mul_le_mul_of_nonneg_left hJ2 hCG
  linarith

end ClampedCone.Plate
