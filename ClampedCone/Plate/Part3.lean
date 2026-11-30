/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Part2
/-!
# Proof of [CC] Theorem 2.1, part 3: the standing hypotheses, one octave

The constants of the kernel (`cAmp`, `cCov`, `cOm`, `cH2`) and of the weights (`cEta`) are fixed
by choice; the constants of the field `b = bP b₀` are collected in `FieldC`. The standing
hypotheses on the extended map `U` ([CC] §7.2, Steps 1 and 3: `U ∈ C²_c`, and, outside a disk
`B_{r₀}`, the automatic slope bound `|DU_m|² ≤ 5` on `B̄₂` for `m ≤ m_*`, the mean slope bound on
the balls `B_{ε_m/2}(x)`, `|g - Id| ≤ 3e(3+e)` on `B₄`) are collected in `Setup`. For [CC]
Theorem 2.1 `r₀ = 0`; for the annuli of [CC] Appendix A, `r₀ > 0` and the chain stops at an
annulus `T_{k₁}` with `4 r₀ ≤ ρ_{k₁}`.

Then: the geometry of the annuli, the test functions `ψ_{k,m} = μ_k Z(DU_m)` with
`|ψ_{k,m}| ≤ Z_c μ_k`, the symmetry of `P_m`, local `L²` bounds for maps into `ℝ³`, and the
splitting of one octave into membrane, charge and Gauss-formula error (`octave_split`, [CC] §7.2,
Step 4).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Plate

/-! ### Constants -/

/-- `c₁` of [CC] Lemma 4.1. -/
def cAmp (ker : Kernel) : ℝ := (hess_cov_le_varB ker).choose

/-- The constant of the derivative of the covariance in [CC] Lemma 4.1(iii). -/
def cCov (ker : Kernel) : ℝ := (hess_cov_le_varB ker).choose_spec.choose

theorem amp_spec (ker : Kernel) : 0 ≤ cAmp ker ∧ 0 ≤ cCov ker ∧
    ∀ {d : ℕ} (u : Fin d → E2 → ℝ), (∀ α, ContDiff ℝ 1 (u α)) → ∀ {m N : ℕ}, m < N → ∀ x : E2,
      epsM m ^ 2 * (∑ i : Fin 2, ∑ j : Fin 2, ∑ α, pd i (pd j (Pm ker m N (u α))) x ^ 2) ≤
          cAmp ker ^ 2 * varB m (gradF u) x ∧
      (∀ a b : Fin 2, |covM ker m N u a b x| ≤ cAmp ker * varB m (gradF u) x) ∧
      (∀ a b k : Fin 2, |pd k (covM ker m N u a b) x| ≤ cCov ker / epsM m * varB m (gradF u) x) :=
  (hess_cov_le_varB ker).choose_spec.choose_spec

/-- The constant of (K2), (K3) for `Ω_m`. -/
def cOm (ker : Kernel) : ℝ := (OmK_props ker).choose

theorem om_spec (ker : Kernel) : 0 ≤ cOm ker ∧ ∀ m N : ℕ,
    ContDiff ℝ ∞ (OmK ker m N) ∧ (∀ x, 0 ≤ OmK ker m N x) ∧
    (∀ x, OmK ker m N (-x) = OmK ker m N x) ∧ (∫ x, OmK ker m N x = 1) ∧
    (∀ x, epsM m / 2 ≤ ‖x‖ → OmK ker m N x = 0) ∧
    (∀ x, OmK ker m N x ≤ cOm ker * 4 ^ m) ∧
    (∀ x, ‖fderiv ℝ (OmK ker m N) x‖ ≤ cOm ker * 8 ^ m) ∧
    (∫ x, ‖fderiv ℝ (OmK ker m N) x‖) ≤ cOm ker * 2 ^ m :=
  (OmK_props ker).choose_spec

/-- `c₂` of the Hessian bound `|D²P_m g| ≤ c₂ ε_m⁻¹ sup|∇g|`. -/
def cH2 (ker : Kernel) : ℝ := (hess_Pm_bound ker).choose

theorem h2_spec (ker : Kernel) : 0 ≤ cH2 ker ∧ ∀ {g : E2 → ℝ}, ContDiff ℝ 1 g →
    ∀ {S : ℝ}, (∀ a y, |pd a g y| ≤ S) → ∀ {m N : ℕ}, m < N → ∀ i j x,
      |pd i (pd j (Pm ker m N g)) x| ≤ cH2 ker * S / epsM m :=
  (hess_Pm_bound ker).choose_spec

/-- `|∇η_k| ≤ cEta/ρ_k`. -/
def cEta : ℝ := abs_pd_etaR_le.choose

theorem eta_spec : 0 ≤ cEta ∧ ∀ (k : ℕ) (i : Fin 2) (x : E2), |pd i (etaR k) x| ≤ cEta / epsM k :=
  abs_pd_etaR_le.choose_spec

/-- The constants of the field `b = bP b₀`: the bound of `Z` on `K = {|P|² ≤ 5}`, the
Gauss formula (`CG`, [CC] Lemma 7.1), [CC] Lemma 5.1(iv) (`CL`) and Lemma 5.1(iii) (`Cb`) on `K`. -/
structure FieldC (b₀ : E3 → E3) (Zc CG CL Cb : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b₀
  Zc_nn : 0 ≤ Zc
  CG_nn : 0 ≤ CG
  CL_nn : 0 ≤ CL
  Cb_nn : 0 ≤ Cb
  Z : ∀ P : E6, ‖P‖ ^ 2 ≤ 5 → |ZP b₀ P| ≤ Zc
  gauss : ∀ {U : Fin 3 → E2 → ℝ}, (∀ α, ContDiff ℝ 3 (U α)) → ∀ x : E2,
      ‖gradU U x‖ ^ 2 ≤ 5 →
      |curlN (bP b₀) U x - ZP b₀ (gradU U x) * DetU U x| ≤
        CG * (dgSq U x + (if ‖NP (gradU U x)‖ < 1 / 2 then hessSqU U x else 0))
  lip : ∀ {η : E2 → ℝ} {U V : Fin 3 → E2 → ℝ}, ContDiff ℝ 2 η → HasCompactSupport η →
      (∀ α, ContDiff ℝ 2 (U α)) → (∀ α, ContDiff ℝ 2 (V α)) →
      (∀ x, (pd 0 η x ≠ 0 ∨ pd 1 η x ≠ 0) → ‖gradU U x‖ ≤ √5 ∧ ‖gradU V x‖ ≤ √5) →
      |lobeN (bP b₀) η U - lobeN (bP b₀) η V| ≤
        CL * ∫ x, nGrad η x * nGradU (fun α y => U α y - V α y) x * (nHessU U x + nHessU V x)
  sq : ∀ {η : E2 → ℝ} {L : ℝ} {T : Set E2} {U : Fin 3 → E2 → ℝ}, (∀ i x, |pd i η x| ≤ L) →
      IsCompact T → (∀ i x, x ∉ T → pd i η x = 0) → (∀ α, ContDiff ℝ 2 (U α)) →
      (∀ x ∈ T, ‖gradU U x‖ ≤ √5) →
      lobeN (bP b₀) η U ^ 2 ≤ Cb * L ^ 2 * volume.real T * ∫ x in T, hessSqU U x

/-- The field constants exist. -/
theorem exists_fieldC {b₀ : E3 → E3} (hb₀ : ContDiff ℝ ∞ b₀) (hb₀c : HasCompactSupport b₀)
    (hrad : ∀ e : E3, 1 / 2 ≤ ‖e‖ → ‖e‖ ≤ 3 → cross3 (curl3 b₀ e) e = 0) :
    ∃ Zc CG CL Cb, FieldC b₀ Zc CG CL Cb := by
  have hZ := contDiff_ZP hb₀
  have hK : IsCompact (closedBall (0 : E6) √5) := isCompact_closedBall _ _
  obtain ⟨Zc, hZc⟩ := hK.exists_bound_of_continuousOn hZ.continuous.continuousOn
  obtain ⟨CG, hCG0, hCG⟩ := gauss_formula hb₀ hb₀c hrad
  obtain ⟨CL, hCL0, hCL⟩ := abs_lobeN_sub_le_K (contDiff_bP hb₀ |>.of_le (by simp)) √5
  obtain ⟨Cb, hCb0, hCb⟩ := sq_lobeN_le_K (contDiff_bP hb₀ |>.of_le (by simp)) √5
  have hball : ∀ P : E6, ‖P‖ ^ 2 ≤ 5 → P ∈ closedBall (0 : E6) √5 := fun P hP => by
    rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le hP
  refine ⟨|Zc|, CG, CL, Cb, ⟨hb₀, abs_nonneg _, hCG0, hCL0, hCb0,
    fun P hP => ?_, fun hU x hx => hCG hU x hx, hCL, hCb⟩⟩
  have := hZc P (hball P hP)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_abs_self _)

/-! ### The standing hypotheses -/

/-- The standing hypotheses of [CC] §7.2 on the extended map `U` (Steps 1 and 3), outside the disk
`B_{r₀}` (`r₀ = 0` for [CC] Theorem 2.1, `r₀ > 0` for the annuli of [CC] Appendix A): the slope
bound for the mollified maps, the mean slope bound on the balls `B_{ε_m/2}(x)` with
`r₀ + ε_m ≤ |x|`, and the bound of the metric by `e`. -/
structure Setup (ker : Kernel) (U : Fin 3 → E2 → ℝ) (N mstar : ℕ) (Mt : ℝ) (e : E2 → ℝ)
    (r₀ : ℝ) : Prop where
  smooth : ∀ α, ContDiff ℝ 2 (U α)
  csupp : ∀ α, HasCompactSupport (U α)
  lt : mstar < N
  r₀_nn : 0 ≤ r₀
  Mt_nn : 0 ≤ Mt
  slope : ∀ m ≤ mstar, ∀ x : E2, r₀ + epsM m ≤ ‖x‖ → ‖x‖ ≤ 2 →
    ‖gradU (PmF ker m N U) x‖ ^ 2 ≤ 5
  avg : ∀ m ≤ mstar, ∀ x : E2, r₀ + epsM m ≤ ‖x‖ →
    ⨍ y in ball x (epsM m / 2), ∑ ι, gradF U ι y ^ 2 ≤ Mt
  e_cont : Continuous e
  e_cs : HasCompactSupport e
  e_nonneg : ∀ y, 0 ≤ e y
  met : ∀ y : E2, r₀ ≤ ‖y‖ → ‖y‖ < 4 → ∀ a b, |gmet U a b y - kron a b| ≤ 3 * e y * (3 + e y)

theorem varB_nonneg' {ι : Type*} [Fintype ι] (m : ℕ) (φ : ι → E2 → ℝ) (x : E2) :
    0 ≤ varB m φ x := by
  rw [varB, setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
    (setIntegral_nonneg measurableSet_ball fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable {ker : Kernel} {U : Fin 3 → E2 → ℝ} {N mstar : ℕ} {Mt : ℝ} {e : E2 → ℝ} {r₀ : ℝ}

namespace Setup

variable (hS : Setup ker U N mstar Mt e r₀)
include hS

theorem varB_le {m : ℕ} (hm : m ≤ mstar) {x : E2} (hx : r₀ + epsM m ≤ ‖x‖) :
    varB m (gradF U) x ≤ Mt := by
  have h1 := Moments.varB_le_sqB m (f := gradF U)
    (fun ι : Fin 2 × Fin 3 => (contDiff_one_pd (hS.smooth ι.2) ι.1).continuous) x
  unfold Moments.sqB at h1
  exact h1.trans (hS.avg m hm x hx)

theorem Mt_nonneg : 0 ≤ Mt := hS.Mt_nn

theorem lt_of_le {m : ℕ} (hm : m ≤ mstar) : m < N := lt_of_le_of_lt hm hS.lt

theorem smooth_m {m : ℕ} (hm : m < N) (α : Fin 3) : ContDiff ℝ ∞ (Pm ker m N (U α)) :=
  contDiff_Pm ker hm (hS.smooth α).continuous

theorem smooth_m' {m : ℕ} (hm : m < N) {n : ℕ} (α : Fin 3) : ContDiff ℝ n (PmF ker m N U α) :=
  (hS.smooth_m hm α).of_le (by exact_mod_cast le_top)

theorem csupp_m (m : ℕ) (α : Fin 3) : HasCompactSupport (Pm ker m N (U α)) :=
  hasCompactSupport_Pm ker m N (hS.csupp α)

/-- `ε_m² |D²U_m|² ≤ c₁² M̃` (from [CC] Lemma 4.1(i) and the mean slope bound). -/
theorem hess_le {m : ℕ} (hm : m ≤ mstar) {x : E2} (hx : r₀ + epsM m ≤ ‖x‖) :
    epsM m ^ 2 * hessSqU (PmF ker m N U) x ≤ cAmp ker ^ 2 * Mt := by
  obtain ⟨h0, -, h⟩ := amp_spec ker
  have h1 := (h U (fun α => (hS.smooth α).of_le (by norm_num)) (hS.lt_of_le hm) x).1
  have e : hessSqU (PmF ker m N U) x =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ α, pd i (pd j (Pm ker m N (U α))) x ^ 2 := by
    unfold hessSqU hessSq PmF
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [e]
  exact h1.trans (mul_le_mul_of_nonneg_left (hS.varB_le hm hx) (sq_nonneg _))

end Setup

/-! ### Geometry of the annuli -/

theorem epsM_le_one (k : ℕ) : epsM k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem epsM_add (k j : ℕ) : epsM (k + j) = epsM k * epsM j := by
  unfold epsM; rw [pow_add]

theorem norm_le_two_of_mem_annT {k : ℕ} {x : E2} (hx : x ∈ annT k) : ‖x‖ ≤ 2 := by
  have := hx.2; have := epsM_le_one k; linarith

theorem isCompact_annTp (k : ℕ) : IsCompact (annTp k) := by
  refine (ProperSpace.isCompact_closedBall (0 : E2) (17 / 8 * epsM k)).of_isClosed_subset ?_
    fun x hx => by rw [mem_closedBall_zero_iff]; exact hx.2
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem volume_annTp_le (k : ℕ) : volume.real (annTp k) ≤ 15 * epsM k ^ 2 := by
  have hs : annTp k ⊆ closedBall (0 : E2) (17 / 8 * epsM k) := fun x hx => by
    rw [mem_closedBall_zero_iff]; exact hx.2
  have h1 : volume.real (annTp k) ≤ volume.real (closedBall (0 : E2) (17 / 8 * epsM k)) :=
    measureReal_mono hs (measure_closedBall_lt_top).ne
  rw [volume_closedBall_real _ (by have := epsM_pos k; positivity)] at h1
  have hπ := Real.pi_lt_d2
  have := epsM_pos k
  nlinarith

/-- Points of `T_k'` lie outside `B_{r₀}` if `4 r₀ ≤ ρ_k`. -/
theorem r₀_le_of_mem_annTp {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {k : ℕ} (hk : 4 * r₀ ≤ epsM k) {x : E2}
    (hx : x ∈ annTp k) : r₀ ≤ ‖x‖ := by
  have := hx.1; linarith

/-- The balls `B_{ε_m}(x)`, `x ∈ T_k`, stay outside `B_{r₀}` if `4 r₀ ≤ ρ_k` and `4 ε_m ≤ ρ_k`. -/
theorem margin_of_mem_annT {r₀ : ℝ} {k m : ℕ} (hk : 4 * r₀ ≤ epsM k) (hkm : epsM m ≤ epsM k / 4)
    {x : E2} (hx : x ∈ annT k) : r₀ + epsM m ≤ ‖x‖ := by
  have := hx.1; linarith

theorem four_r₀_le_of_le {r₀ : ℝ} {k k₁ : ℕ} (hk₁ : 4 * r₀ ≤ epsM k₁) (hk : k ≤ k₁) :
    4 * r₀ ≤ epsM k :=
  hk₁.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)

theorem norm_lt_four_of_mem_annTp {k : ℕ} {x : E2} (hx : x ∈ annTp k) : ‖x‖ < 4 := by
  have := hx.2; have := epsM_le_one k; linarith

/-- If `ε ≤ ρ_k/16` and `x ∉ T_k'`, then the ball `B_ε(y)` misses `T_k` for `y` near `x`. -/
theorem ball_disjoint_annT {k : ℕ} {ε : ℝ} (hε : ε ≤ epsM k / 16) {x : E2} (hx : x ∉ annTp k)
    {y : E2} (hy : y ∈ ball x (epsM k / 16)) : ∀ z ∈ ball y ε, z ∉ annT k := by
  intro z hz hzT
  apply hx
  apply thickening_annT_subset (ε := epsM k / 8) le_rfl
  rw [mem_thickening_iff]
  refine ⟨z, hzT, ?_⟩
  rw [mem_ball] at hy hz
  calc dist x z ≤ dist x y + dist y z := dist_triangle _ _ _
    _ < epsM k / 16 + ε := by rw [dist_comm x y, dist_comm y z]; linarith
    _ ≤ epsM k / 8 := by linarith

/-! ### The test functions `ψ_{k,m} = μ_k Z(DU_m)` -/

/-- `ψ_{k,m} = μ_k Z(DU_m)`. -/
def psiT (ker : Kernel) (b₀ : E3 → E3) (U : Fin 3 → E2 → ℝ) (N k m : ℕ) (x : E2) : ℝ :=
  muR k x * ZP b₀ (gradU (PmF ker m N U) x)

variable {b₀ : E3 → E3} {Zc CG CL Cb : ℝ}

theorem contDiff_psiT (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀)
    {m : ℕ} (hm : m < N) (k : ℕ) : ContDiff ℝ ∞ (psiT ker b₀ U N k m) := by
  have hg : ContDiff ℝ ∞ (gradU (PmF ker m N U)) := by
    have : ∀ n : ℕ, ContDiff ℝ n (gradU (PmF ker m N U)) := fun n =>
      contDiff_gradU (n := n) fun α => hS.smooth_m' hm α
    exact contDiff_infty.2 this
  exact (contDiff_muR k).mul ((contDiff_ZP hF.smooth).comp hg)

theorem psiT_eq_zero {k m : ℕ} {x : E2} (hx : x ∉ annT k) : psiT ker b₀ U N k m x = 0 := by
  simp [psiT, (muR_eq_zero_of_notMem hx).1]

theorem hasCompactSupport_psiT (k m : ℕ) : HasCompactSupport (psiT ker b₀ U N k m) :=
  HasCompactSupport.intro (isCompact_annT k) fun _x hx => psiT_eq_zero hx

theorem abs_psiT_le (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀) {k m : ℕ}
    (hk : 4 * r₀ ≤ epsM k) (hkm : epsM m ≤ epsM k / 4) (hm : m ≤ mstar) (x : E2) :
    |psiT ker b₀ U N k m x| ≤ Zc * muR k x := by
  by_cases hx : x ∈ annT k
  · rw [psiT, abs_mul, abs_of_nonneg (muR_nonneg k x), mul_comm]
    exact mul_le_mul_of_nonneg_right (hF.Z _ (hS.slope m hm x (margin_of_mem_annT hk hkm hx)
      (norm_le_two_of_mem_annT hx)))
      (muR_nonneg k x)
  · rw [psiT_eq_zero hx, (muR_eq_zero_of_notMem hx).1]; simp

/-- The constant `c₁` of `|∇P_{[m,n)} ψ| ≤ c₁ sup|ψ| / ε_m` (`Charge.abs_pd_Pm_le`,
`Tools/Carleson`). -/
def cGr (ker : Kernel) : ℝ := (Charge.abs_pd_Pm_le ker).choose

theorem gr_spec (ker : Kernel) : 0 ≤ cGr ker ∧ ∀ {m n : ℕ}, m < n → ∀ {ψ : E2 → ℝ} {A : ℝ},
    Continuous ψ → (∀ x, |ψ x| ≤ A) → ∀ (i : Fin 2) (x : E2),
      |pd i (Pm ker m n ψ) x| ≤ cGr ker * A / epsM m :=
  (Charge.abs_pd_Pm_le ker).choose_spec

/-- The constant of the membrane estimate: `|∇P_{[m+1,N)} ψ_{k,m}| ≤ cPsi/ε_m`. -/
def cPsi (ker : Kernel) (Zc : ℝ) : ℝ := 2 * cGr ker * Zc

theorem cPsi_nonneg (hF : FieldC b₀ Zc CG CL Cb) : 0 ≤ cPsi ker Zc := by
  have := (gr_spec ker).1; have := hF.Zc_nn
  unfold cPsi; positivity

/-! ### Symmetry of `P_m` and local `L²` bounds for maps into `ℝ³` -/

theorem continuous_hessSqU' {V : Fin 3 → E2 → ℝ} (hV : ∀ α, ContDiff ℝ 2 (V α)) :
    Continuous (hessSqU V) :=
  continuous_finsetSum _ fun α _ => continuous_hessSq (hV α)

theorem hasCompactSupport_hessSqU {V : Fin 3 → E2 → ℝ} (hV : ∀ α, HasCompactSupport (V α)) :
    HasCompactSupport (hessSqU V) := by
  have h : ∀ α, HasCompactSupport (hessSq (V α)) := fun α => hasCompactSupport_hessSq (hV α)
  unfold hessSqU
  exact HasCompactSupport.intro' ((h 0).isCompact.union ((h 1).isCompact.union (h 2).isCompact))
    (((h 0).isCompact.union ((h 1).isCompact.union (h 2).isCompact)).isClosed) fun y hy => by
      simp only [mem_union, not_or] at hy
      simp [Fin.sum_univ_three, image_eq_zero_of_notMem_tsupport hy.1,
        image_eq_zero_of_notMem_tsupport hy.2.1, image_eq_zero_of_notMem_tsupport hy.2.2]

theorem integrable_hessSqU {V : Fin 3 → E2 → ℝ} (hV : ∀ α, ContDiff ℝ 2 (V α))
    (hVc : ∀ α, HasCompactSupport (V α)) : Integrable (hessSqU V) :=
  (continuous_hessSqU' hV).integrable_of_hasCompactSupport (hasCompactSupport_hessSqU hVc)

/-- `∫_Y |D²U_m|² ≤ ∫_{Y + B_{ε_m/2}} |D²U|²` for maps into `ℝ³`. -/
theorem setIntegral_hessSqU_Pm_le (ker : Kernel) (m N : ℕ) {V : Fin 3 → E2 → ℝ}
    (hV : ∀ α, ContDiff ℝ 2 (V α)) (hVc : ∀ α, HasCompactSupport (V α)) {Y : Set E2}
    (hY : MeasurableSet Y) :
    ∫ x in Y, hessSqU (PmF ker m N V) x ≤ ∫ x in thickening (epsM m / 2) Y, hessSqU V x := by
  have hc : ∀ α, ContDiff ℝ 2 (PmF ker m N V α) := fun α => by
    rcases lt_or_ge m N with h | h
    · exact (contDiff_Pm ker h (hV α).continuous).of_le (by simp)
    · simp only [PmF]; rw [Pm_of_le ker h]; exact hV α
  have i1 : ∀ α, IntegrableOn (hessSq (PmF ker m N V α)) Y := fun α =>
    ((continuous_hessSq (hc α)).integrable_of_hasCompactSupport
      (hasCompactSupport_hessSq (hasCompactSupport_Pm ker m N (hVc α)))).integrableOn
  have i2 : ∀ α, IntegrableOn (hessSq (V α)) (thickening (epsM m / 2) Y) := fun α =>
    ((continuous_hessSq (hV α)).integrable_of_hasCompactSupport
      (hasCompactSupport_hessSq (hVc α))).integrableOn
  unfold hessSqU
  rw [integral_finsetSum _ fun α _ => i1 α, integral_finsetSum _ fun α _ => i2 α]
  exact Finset.sum_le_sum fun α _ => setIntegral_hessSq_Pm_le ker m N (hV α) (hVc α) hY

theorem setIntegral_hessSqU_mono {V : Fin 3 → E2 → ℝ} (hV : ∀ α, ContDiff ℝ 2 (V α))
    (hVc : ∀ α, HasCompactSupport (V α)) {Y Y' : Set E2} (_hY' : MeasurableSet Y') (h : Y ⊆ Y') :
    ∫ x in Y, hessSqU V x ≤ ∫ x in Y', hessSqU V x :=
  setIntegral_mono_set (integrable_hessSqU hV hVc).integrableOn
    (Eventually.of_forall fun x => hessSqU_nonneg V x) (Eventually.of_forall h)

/-! ### One octave: the splitting -/

/-- The membrane term `-Σ_α ∫ ψ_{k,m} P_m det D²U^α`. -/
def memT (ker : Kernel) (b₀ : E3 → E3) (U : Fin 3 → E2 → ℝ) (N k m : ℕ) : ℝ :=
  -∑ α, ∫ x, psiT ker b₀ U N k m x * Pm ker m N (hessDet (U α)) x

/-- The charge term `-Σ_α ∫ ψ_{k,m} Q_m(U^α)`. -/
def chT (ker : Kernel) (b₀ : E3 → E3) (U : Fin 3 → E2 → ℝ) (N k m : ℕ) : ℝ :=
  -∑ α, ∫ x, psiT ker b₀ U N k m x * charge ker m N (U α) x

/-- The Gauss-formula error `-∫ μ_k 𝓡(U_m)`. -/
def errT (ker : Kernel) (b₀ : E3 → E3) (U : Fin 3 → E2 → ℝ) (N k m : ℕ) : ℝ :=
  -∫ x, muR k x * (curlN (bP b₀) (PmF ker m N U) x -
    ZP b₀ (gradU (PmF ker m N U) x) * DetU (PmF ker m N U) x)

theorem continuous_curlN {b : E6 → E6} (hb : ContDiff ℝ 1 b) {V : Fin 3 → E2 → ℝ}
    (hV : ∀ α, ContDiff ℝ 3 (V α)) : Continuous (curlN b V) := by
  have hA := contDiff_bDotN hb hV
  unfold curlN
  exact (continuous_pd_of_C1 (hA 1) 0).sub (continuous_pd_of_C1 (hA 0) 1)

theorem continuous_DetU {V : Fin 3 → E2 → ℝ} (hV : ∀ α, ContDiff ℝ 2 (V α)) :
    Continuous (DetU V) :=
  continuous_finsetSum _ fun α _ => continuous_hessDet (hV α)

/-- **[CC] §7.2, Step 4**: `Λ_{η_{k+1}}(U_m) - Λ_{η_k}(U_m) = Mem + Ch + Err`. -/
theorem octave_split (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀) {m : ℕ}
    (hm : m < N) (k : ℕ) :
    lobeN (bP b₀) (etaR (k + 1)) (PmF ker m N U) - lobeN (bP b₀) (etaR k) (PmF ker m N U) =
      memT ker b₀ U N k m + chT ker b₀ U N k m + errT ker b₀ U N k m := by
  have hb : ContDiff ℝ 1 (bP b₀) := (contDiff_bP hF.smooth).of_le (by simp)
  have hU3 : ∀ α, ContDiff ℝ 3 (PmF ker m N U α) := fun α => hS.smooth_m' hm α
  have hU2 : ∀ α, ContDiff ℝ 2 (PmF ker m N U α) := fun α => hS.smooth_m' hm α
  have hη : ∀ k, ContDiff ℝ 1 (etaR k) := fun k => (contDiff_etaR k).of_le (by simp)
  rw [lobeN_eq hb hU3 (hη (k + 1)) (hasCompactSupport_etaR _),
    lobeN_eq hb hU3 (hη k) (hasCompactSupport_etaR _)]
  have hcurl := continuous_curlN hb hU3
  have hψ := (contDiff_psiT hF hS hm k).continuous
  have hψc := hasCompactSupport_psiT (ker := ker) (b₀ := b₀) (U := U) (N := N) k m
  have hZc : Continuous fun x => ZP b₀ (gradU (PmF ker m N U) x) :=
    (contDiff_ZP hF.smooth).continuous.comp (continuous_gradU fun α => (hU2 α).of_le (by simp))
  have hDet := continuous_DetU hU2
  have i1 : ∀ k, Integrable fun x => etaR k x * curlN (bP b₀) (PmF ker m N U) x := fun k =>
    ((contDiff_etaR k).continuous.mul hcurl).integrable_of_hasCompactSupport
      (hasCompactSupport_etaR k).mul_right
  have ia : ∀ α, Integrable fun x => psiT ker b₀ U N k m x * Pm ker m N (hessDet (U α)) x :=
    fun α => Continuous.integrable_of_hasCompactSupport
      (hψ.mul (continuous_Pm ker m N (continuous_hessDet (hS.smooth α)))) hψc.mul_right
  have hQ : ∀ α, Continuous (charge ker m N (U α)) := fun α => by
    unfold charge
    exact (continuous_hessDet (hU2 α)).sub
      (continuous_Pm ker m N (continuous_hessDet (hS.smooth α)))
  have ib : ∀ α, Integrable fun x => psiT ker b₀ U N k m x * charge ker m N (U α) x :=
    fun α => (hψ.mul (hQ α)).integrable_of_hasCompactSupport hψc.mul_right
  have ic : Integrable fun x => muR k x * (curlN (bP b₀) (PmF ker m N U) x -
      ZP b₀ (gradU (PmF ker m N U) x) * DetU (PmF ker m N U) x) :=
    ((contDiff_muR k).continuous.mul (hcurl.sub (hZc.mul hDet))).integrable_of_hasCompactSupport
      (hasCompactSupport_muR k).mul_right
  have hpt : ∀ x, etaR (k + 1) x * curlN (bP b₀) (PmF ker m N U) x -
      etaR k x * curlN (bP b₀) (PmF ker m N U) x =
      -(∑ α, psiT ker b₀ U N k m x * Pm ker m N (hessDet (U α)) x) +
      -(∑ α, psiT ker b₀ U N k m x * charge ker m N (U α) x) +
      -(muR k x * (curlN (bP b₀) (PmF ker m N U) x -
        ZP b₀ (gradU (PmF ker m N U) x) * DetU (PmF ker m N U) x)) := by
    intro x
    have hD : DetU (PmF ker m N U) x =
        ∑ α, (Pm ker m N (hessDet (U α)) x + charge ker m N (U α) x) := by
      unfold DetU charge PmF
      exact Finset.sum_congr rfl fun α _ => by ring
    have h2 : (∑ α, psiT ker b₀ U N k m x * Pm ker m N (hessDet (U α)) x) +
        (∑ α, psiT ker b₀ U N k m x * charge ker m N (U α) x) =
        psiT ker b₀ U N k m x * DetU (PmF ker m N U) x := by
      rw [hD, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by ring
    simp only [psiT, muR] at h2 ⊢
    linear_combination h2
  rw [← integral_sub (i1 (k + 1)) (i1 k)]
  simp only [hpt]
  have I1 : Integrable fun x => -∑ α, psiT ker b₀ U N k m x * Pm ker m N (hessDet (U α)) x :=
    (integrable_finsetSum _ fun α _ => ia α).neg
  have I2 : Integrable fun x => -∑ α, psiT ker b₀ U N k m x * charge ker m N (U α) x :=
    (integrable_finsetSum _ fun α _ => ib α).neg
  have I3 : Integrable fun x => -(muR k x * (curlN (bP b₀) (PmF ker m N U) x -
      ZP b₀ (gradU (PmF ker m N U) x) * DetU (PmF ker m N U) x)) := ic.neg
  have I12 : Integrable fun x => (-∑ α, psiT ker b₀ U N k m x * Pm ker m N (hessDet (U α)) x) +
      -∑ α, psiT ker b₀ U N k m x * charge ker m N (U α) x := I1.add I2
  rw [integral_add I12 I3, integral_add I1 I2, integral_neg, integral_neg, integral_neg,
    integral_finsetSum _ fun α _ => ia α, integral_finsetSum _ fun α _ => ib α]
  rfl

end ClampedCone.Plate
