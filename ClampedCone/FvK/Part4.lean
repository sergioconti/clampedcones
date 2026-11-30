/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.FvK.Part3
/-!
# Proof of [CC] Theorem 3.1, part 4: the membrane term, the top scale ([CC] §6, Steps 4–6)

- `HessBound ker c₂`: the bound `|D²P_m g| ≤ c₂ ε_m⁻¹ sup|∇g|` of `hess_Pm_bound`;
- `GradBound ker c₁`: the bound `|∇P_{[m,n)} ψ| ≤ c₁ ε_m⁻¹ sup|ψ|` of `abs_pd_Pm_le`;
- `abs_memM_le`: `|∫ ψ P_m det D²U| ≤ 8 c₂ C_ψ S 2^k 4^j`, `C_ψ = 2c₁Z`; as in [CC], both
  derivatives fall on the kernels, and only `|ψ_{k,m}| ≤ Z` is used ([CC] (6.3));
- `sq_lobeM_le`, `sum_annTp_le`: `Λ_{k,j}² ≤ 52 B²M² ∫_{T_k'} |D²U|²`, `Σ_k ∫_{T_k'} ≤ 3 ∫`;
- `abs_topM_le`: `|Λ_{η_0}(U_j) - Λ_{η_0}(ũ)| ≤ 2MZ ε_j (5‖D²U‖² + 256K²)` if `∇U = ∇ũ` and
  `|D²ũ| ≤ K` on `{1 ≤ |x| ≤ 2}`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- The conclusion of `hess_Pm_bound`. -/
def HessBound (ker : Kernel) (c₂ : ℝ) : Prop :=
  ∀ {g : E2 → ℝ}, ContDiff ℝ 1 g → ∀ {S : ℝ}, (∀ a y, |pd a g y| ≤ S) → ∀ {m N : ℕ}, m < N →
    ∀ i j x, |pd i (pd j (Pm ker m N g)) x| ≤ c₂ * S / epsM m

/-- The bound `|∇P_{[m,n)} ψ| ≤ c₁ A ε_m⁻¹` for continuous `ψ` with `|ψ| ≤ A` (`abs_pd_Pm_le`):
no regularity of `ψ` is used. -/
def GradBound (ker : Kernel) (c₁ : ℝ) : Prop :=
  ∀ {m n : ℕ}, m < n → ∀ {ψ : E2 → ℝ} {A : ℝ}, Continuous ψ → (∀ x, |ψ x| ≤ A) →
    ∀ (i : Fin 2) (x : E2), |pd i (Pm ker m n ψ) x| ≤ c₁ * A / epsM m

theorem contDiff_rotB' {b : E2 → E2} (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (rotB b) := by
  have h : ∀ a, ContDiff ℝ ∞ (bc b a) := fun a =>
    (EuclideanSpace.proj a : E2 →L[ℝ] ℝ).contDiff.comp hb
  exact (contDiff_pd_smooth (h 1) 0).sub (contDiff_pd_smooth (h 0) 1)

theorem contDiff_gradV_smooth {u : E2 → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (gradV u) :=
  ((contDiff_pd_smooth hu 0).smul contDiff_const).add
      ((contDiff_pd_smooth hu 1).smul contDiff_const)

theorem contDiff_rotB_gradV {b : E2 → E2} (hb : ContDiff ℝ ∞ b) {u : E2 → ℝ}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ fun x => rotB b (gradV u x) :=
  (contDiff_rotB' hb).comp (contDiff_gradV_smooth hu)

theorem contDiff_psiM (ker : Kernel) {b : E2 → E2} (hb : ContDiff ℝ ∞ b) {N : ℕ} {U : E2 → ℝ}
    (hU : ContDiff ℝ 2 U) (k : ℕ) {m : ℕ} (hm : m < N) : ContDiff ℝ ∞ (psiM ker b N U k m) :=
  (contDiff_muR k).mul (contDiff_rotB_gradV hb (contDiff_Pm ker hm hU.continuous))

theorem epsM_mono {m n : ℕ} (h : m ≤ n) : epsM n ≤ epsM m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-! ### The membrane term -/

theorem psiM_eq_zero (ker : Kernel) (b : E2 → E2) (N : ℕ) (U : E2 → ℝ) {k m : ℕ} {x : E2}
    (hx : x ∉ annT k) : psiM ker b N U k m x = 0 := by
  simp [psiM, (muR_eq_zero_of_notMem hx).1]

/-- `P_m ψ_{k,m}` vanishes for `|x| > 2ρ_k + ε_m/2`. -/
theorem Pm_psiM_eq_zero (ker : Kernel) (b : E2 → E2) (N : ℕ) (U : E2 → ℝ) {k m : ℕ} {x : E2}
    (hx : 2 * epsM k + epsM m / 2 < ‖x‖) : Pm ker m N (psiM ker b N U k m) x = 0 := by
  refine Pm_eq_zero_of_ball ker m N fun y hy => psiM_eq_zero ker b N U fun hyT => ?_
  rw [mem_ball, dist_eq_norm] at hy
  have := norm_sub_norm_le x y
  rw [norm_sub_rev] at this
  have := hyT.2
  linarith

/-- **Membrane term** ([CC] §6, Step 4): if `|∫ φ det D²U| ≤ S ‖D²φ‖_{L²(B₁)}` for test functions
vanishing off `B₃`, then `|∫ ψ_{k,m} P_m det D²U| ≤ 8 c₂ C_ψ S 2^k 4^j`, `m = k + j`,
`C_ψ = 2 c₁ Z`. No bound on the slope of `U` is used: `P_{[m,N)} ψ = ω_m * P_{[m+1,N)} ψ`, the
inner function has `|∇P_{[m+1,N)} ψ| ≤ c₁ Z/ε_{m+1}` by `GradBound` (only `|ψ| ≤ Z` enters),
and `HessBound` for the outer step gives `|D²P_{[m,N)} ψ| ≤ c₂ C_ψ/ε_m²`. -/
theorem abs_memM_le (ker : Kernel) {b : E2 → E2} (hb : ContDiff ℝ ∞ b) {Z c₁ c₂ S : ℝ}
    (hZ : ∀ p, |rotB b p| ≤ Z) (hc₁ : GradBound ker c₁) (hc₁0 : 0 ≤ c₁)
    (hc₂ : HessBound ker c₂) (hc₂0 : 0 ≤ c₂) {U : E2 → ℝ} (hU : ContDiff ℝ 2 U) (hS0 : 0 ≤ S)
    (hS : ∀ φ : E2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x : E2, 3 < ‖x‖ → φ x = 0) →
      |∫ x, φ x * hessDet U x| ≤ S * √(∫ x in ball 0 1, hessSq φ x))
    {N k j : ℕ} (hj : 2 ≤ j) (hN : k + j + 1 < N) :
    |∫ x, psiM ker b N U k (k + j) x * Pm ker (k + j) N (hessDet U) x| ≤
      8 * c₂ * (2 * c₁ * Z) * S * (2 ^ k * 4 ^ j) := by
  set m := k + j
  set ψ := psiM ker b N U k m
  set Cψ := 2 * c₁ * Z
  have hZ0 : 0 ≤ Z := le_trans (abs_nonneg _) (hZ 0)
  have hCψ : 0 ≤ Cψ := by positivity
  have hmN : m < N := by omega
  have hψs : ContDiff ℝ ∞ ψ := contDiff_psiM ker hb hU k hmN
  have hψc : HasCompactSupport ψ := hasCompactSupport_psiM ker b N U k m
  have hρ := epsM_pos k
  have hε := epsM_pos m
  have hερ : epsM m = epsM k * (1 / 2) ^ j := epsM_add k j
  have hε4 : epsM m ≤ epsM k / 4 := by
    rw [hερ]
    have : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    nlinarith
  rw [integral_mul_Pm_comm ker m N hψs.continuous hψc (continuous_hessDet hU)]
  set φ := Pm ker m N ψ
  have hφs : ContDiff ℝ ∞ φ := contDiff_Pm ker hmN hψs.continuous
  have hφc : HasCompactSupport φ := hasCompactSupport_Pm ker m N hψc
  have hR : 2 * epsM k + epsM m / 2 ≤ 9 / 4 * epsM k := by linarith
  have hφ0 : ∀ x : E2, 9 / 4 * epsM k < ‖x‖ → φ x = 0 := fun x hx =>
    Pm_psiM_eq_zero ker b N U (by linarith)
  have hφ3 : ∀ x : E2, 3 < ‖x‖ → φ x = 0 := fun x hx =>
    hφ0 x (by have := epsM_le_one k; linarith)
  refine (hS φ hφs hφc hφ3).trans ?_
  -- the Hessian of `φ`: one step `ω_m` on `g = P_{[m+1,N)} ψ`
  have hψb : ∀ x, |ψ x| ≤ Z := fun x => by
    simp only [ψ, psiM, abs_mul]
    have hμ : |muR k x| ≤ 1 := abs_le.2 ⟨by linarith [muR_nonneg k x], muR_le_one k x⟩
    simpa using mul_le_mul hμ (hZ (gradV (Pm ker m N U) x)) (abs_nonneg _) zero_le_one
  set g := Pm ker (m + 1) N ψ
  have hg1 : ContDiff ℝ 1 g := (contDiff_Pm ker hN hψs.continuous).of_le (by simp)
  have hgg : ∀ a y, |pd a g y| ≤ c₁ * Z / epsM (m + 1) := fun a y =>
    hc₁ hN hψs.continuous hψb a y
  have hφg : φ = Pm ker m (m + 1) g := by
    simp only [φ, g]
    rw [Pm_of_lt ker hmN, Pm_of_lt ker (Nat.lt_succ_self m), Pm_of_le ker le_rfl]
  have hhess : ∀ i l x, |pd i (pd l φ) x| ≤ c₂ * Cψ / epsM m ^ 2 := fun i l x => by
    have := hc₂ hg1 hgg (Nat.lt_succ_self m) i l x
    rw [← hφg] at this
    have e : c₂ * (c₁ * Z / epsM (m + 1)) / epsM m = c₂ * Cψ / epsM m ^ 2 := by
      rw [epsM_succ]; simp only [Cψ]; field_simp
    rwa [e] at this
  set Hb := c₂ * Cψ / epsM m ^ 2
  have hHb : 0 ≤ Hb := by positivity
  have hsq : ∀ x, hessSq φ x ≤ 4 * Hb ^ 2 := fun x => by
    simp only [hessSq, Fin.sum_univ_two]
    have h := fun i l => sq_le_sq' (abs_le.1 (hhess i l x)).1 (abs_le.1 (hhess i l x)).2
    linarith [h 0 0, h 0 1, h 1 0, h 1 1]
  set R := 9 / 4 * epsM k
  have hR0 : 0 ≤ R := by positivity
  have hint : ∫ x in ball 0 1, hessSq φ x ≤ 4 * Hb ^ 2 * (R ^ 2 * π) := by
    have hφ2 : ContDiff ℝ 2 φ := hφs.of_le (by simp)
    refine (setIntegral_le_integral ((continuous_hessSq hφ2).integrable_of_hasCompactSupport
      (hasCompactSupport_hessSq hφc)) (Eventually.of_forall fun x => hessSq_nonneg φ x)).trans ?_
    have := abs_integral_le_of_compact (f := hessSq φ) (isCompact_closedBall (0 : E2) R)
      (c := 4 * Hb ^ 2) (fun x hx => ?_) (fun x _ => by
        rw [abs_of_nonneg (hessSq_nonneg φ x)]; exact hsq x)
    · rw [volume_closedBall_real R hR0] at this
      exact (le_abs_self _).trans this
    · have hx' : R < ‖x‖ := by simpa using hx
      have hev : φ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx'] with y hy
        exact hφ0 y hy
      simp [hessSq, pd_pd_eq_zero_of_eventually hev]
  have hpi : π ≤ 3.15 := pi_lt_d2.le
  have hfin : 4 * Hb ^ 2 * (R ^ 2 * π) ≤ (8 * c₂ * Cψ * (2 ^ k * 4 ^ j)) ^ 2 := by
    have e : Hb * R = 9 / 4 * (c₂ * Cψ * (2 ^ k * 4 ^ j)) := by
      have hk : epsM k * 2 ^ k = 1 := by unfold epsM; rw [← mul_pow]; norm_num
      have hj' : (1 / 2 : ℝ) ^ j * (1 / 2) ^ j * 4 ^ j = 1 := by
        rw [← mul_pow, ← mul_pow]; norm_num
      have hX : epsM k * (1 / 2) ^ j * (1 / 2) ^ j * (2 ^ k * 4 ^ j) = 1 := by
        calc _ = (epsM k * 2 ^ k) * ((1 / 2 : ℝ) ^ j * (1 / 2) ^ j * 4 ^ j) := by ring
          _ = 1 := by rw [hk, hj']; ring
      have hL : Hb * R * (epsM k * (1 / 2) ^ j * (1 / 2) ^ j) = 9 / 4 * (c₂ * Cψ) := by
        simp only [Hb, R]; rw [hερ]; field_simp
      calc Hb * R = Hb * R * (epsM k * (1 / 2) ^ j * (1 / 2) ^ j * (2 ^ k * 4 ^ j)) := by
            rw [hX, mul_one]
        _ = (Hb * R * (epsM k * (1 / 2) ^ j * (1 / 2) ^ j)) * (2 ^ k * 4 ^ j) := by ring
        _ = _ := by rw [hL]; ring
    have : 4 * Hb ^ 2 * (R ^ 2 * π) = 4 * π * (Hb * R) ^ 2 := by ring
    rw [this, e]
    have h0 : 0 ≤ (c₂ * Cψ * (2 ^ k * 4 ^ j)) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hpi h0]
  calc S * √(∫ x in ball 0 1, hessSq φ x) ≤ S * √((8 * c₂ * Cψ * (2 ^ k * 4 ^ j)) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hint.trans hfin)) hS0
    _ = _ := by rw [Real.sqrt_sq (by positivity)]; ring

/-! ### Sizes of the lobe functional ([CC] §6, Step 6) -/

/-- `Λ_{η_k}(U_m)² ≤ 52 B²M² ∫_{T_k'} |D²U|²` for `ε_m ≤ ρ_k/4`. -/
theorem sq_lobeM_le (ker : Kernel) {b : E2 → E2} {B M : ℝ} (hB : ∀ a p, |bc b a p| ≤ B)
    (hM : ∀ (k : ℕ) (i : Fin 2) (x : E2), |pd i (etaR k) x| ≤ M / epsM k) {U : E2 → ℝ}
    (hU : ContDiff ℝ 2 U) (hUc : HasCompactSupport U) (N k m : ℕ) (hkm : epsM m ≤ epsM k / 4) :
    lobe b (etaR k) (Pm ker m N U) ^ 2 ≤ 52 * B ^ 2 * M ^ 2 * ∫ x in annTp k, hessSq U x := by
  have hρ := epsM_pos k
  have h := sq_lobe_le hB (hM k) (isCompact_annT k) (fun i x hx => (muR_eq_zero_of_notMem hx).2.1 i)
    (contDiff_Pm_two ker m N hU)
  have h1 : ∫ x in annT k, hessSq (Pm ker m N U) x ≤ ∫ x in annTp k, hessSq U x :=
    (setIntegral_hessSq_Pm_le ker m N hU hUc (isCompact_annT k).measurableSet).trans
      (setIntegral_hessSq_mono hU hUc (thickening_annT_subset' (by linarith)))
  have h2 := volume_annT_le k
  have hI0 : 0 ≤ ∫ x in annT k, hessSq (Pm ker m N U) x :=
    setIntegral_nonneg (isCompact_annT k).measurableSet fun x _ => hessSq_nonneg _ x
  refine h.trans ?_
  have e : 4 * B ^ 2 * (M / epsM k) ^ 2 * (13 * epsM k ^ 2) = 52 * B ^ 2 * M ^ 2 := by
    field_simp; ring
  calc 4 * B ^ 2 * (M / epsM k) ^ 2 * volume.real (annT k) *
        ∫ x in annT k, hessSq (Pm ker m N U) x
      ≤ 4 * B ^ 2 * (M / epsM k) ^ 2 * (13 * epsM k ^ 2) *
        ∫ x in annT k, hessSq (Pm ker m N U) x := by gcongr
    _ ≤ 4 * B ^ 2 * (M / epsM k) ^ 2 * (13 * epsM k ^ 2) * ∫ x in annTp k, hessSq U x := by
        gcongr
    _ = _ := by rw [e]

/-- [CC] (6.2): `Σ_{k<n} ∫_{T_k'} H ≤ 3 ∫ H`. -/
theorem sum_annTp_le {H : E2 → ℝ} (hH : Integrable H) (hH0 : ∀ x, 0 ≤ H x) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ x in annTp k, H x ≤ 3 * ∫ x, H x := by
  have hi : ∀ k, Integrable ((annTp k).indicator H) := fun k =>
    hH.indicator (measurableSet_annTp k)
  simp_rw [← integral_indicator (measurableSet_annTp _)]
  rw [← integral_finsetSum _ fun k _ => hi k, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun k _ => hi k) (hH.const_mul 3) fun x => ?_
  have e : ∀ k, (annTp k).indicator H x = (annTp k).indicator (fun _ => (1 : ℝ)) x * H x :=
    fun k => by by_cases hx : x ∈ annTp k <;> simp [hx]
  simp only [e, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_indicator_annTp_le n x) (hH0 x)

/-! ### The top scale ([CC] §6, Step 5) -/

/-- `T_* = {1 ≤ |x| ≤ 2}`. -/
def annTop : Set E2 := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}

theorem isCompact_annTop : IsCompact annTop := by
  refine (isCompact_closedBall (0 : E2) 2).of_isClosed_subset ?_ fun x hx => by
    simpa using hx.2
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

/-- **Top scale** ([CC] §6, Step 5). -/
theorem abs_topM_le (ker : Kernel) {b : E2 → E2} (hb : ContDiff ℝ 1 b) {B B' Z M K : ℝ}
    (hB : ∀ a p, |bc b a p| ≤ B) (hB' : ∀ c a p, |pd c (bc b a) p| ≤ B')
    (hZ : ∀ p, |rotB b p| ≤ Z) (hM : ∀ (k : ℕ) (i : Fin 2) (x : E2), |pd i (etaR k) x| ≤ M / epsM k)
    {U ũ : E2 → ℝ} (hU : ContDiff ℝ 2 U) (hUc : HasCompactSupport U) (hũ : ContDiff ℝ 2 ũ)
    (hag : ∀ x : E2, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 → ∀ a, pd a U x = pd a ũ x)
    (hK : ∀ x : E2, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 → ∀ a c, |pd a (pd c ũ) x| ≤ K) (N j : ℕ) :
    |lobe b (etaR 0) (Pm ker j N U) - lobe b (etaR 0) ũ| ≤
      2 * M * Z * epsM j * (5 * (∫ x, hessSq U x) + 256 * K ^ 2) := by
  set u := Pm ker j N U
  have hu2 : ContDiff ℝ 2 u := contDiff_Pm_two ker j N hU
  have hZ0 : 0 ≤ Z := le_trans (abs_nonneg _) (hZ 0)
  have hM0 : 0 ≤ M := by
    have := le_trans (abs_nonneg _) (hM 0 0 0); unfold epsM at this; simpa using this
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK (EuclideanSpace.single 0 1)
    (by simp [PiLp.norm_single]) (by simp [PiLp.norm_single]) 0 0)
  have hε := epsM_pos j
  set ε := epsM j
  set α := 1 / ε
  have hα : 0 < α := by positivity
  set H := ∫ x, hessSq U x
  have hH0 : 0 ≤ H := integral_nonneg fun x => hessSq_nonneg U x
  have habs := abs_lobe_sub_le hb hB hB' hZ ((contDiff_etaR 0).of_le (m := 2) (by simp))
    (hasCompactSupport_etaR 0) hu2 hũ
  have hpU : ∀ a, pd a u = Pm ker j N (pd a U) := fun a => pd_Pm ker j N (hU.of_le (by norm_num)) a
  have hcU : ∀ a, Continuous (pd a U) := fun a => continuous_pd_of_C1 (hU.of_le (by norm_num)) a
  set G : E2 → ℝ := fun x => 2 * M * (α * ((pd 0 u x - pd 0 U x) ^ 2 + (pd 1 u x - pd 1 U x) ^ 2) +
    4 / α * (hessSq u x + hessSq ũ x))
  have hcu : ∀ a, Continuous (pd a u) := fun a => continuous_pd_of_C1 (hu2.of_le (by norm_num)) a
  have hcD : ∀ a, Continuous fun x => (pd a u x - pd a U x) ^ 2 := fun a =>
    ((hcu a).sub (hcU a)).pow 2
  have hG : Continuous G := continuous_const.mul ((continuous_const.mul ((hcD 0).add (hcD 1))).add
    (continuous_const.mul ((continuous_hessSq hu2).add (continuous_hessSq hũ))))
  have hint : ∫ x, nGrad (etaR 0) x * nGrad (fun y => u y - ũ y) x * (nHess u x + nHess ũ x) ≤
      ∫ x in annTop, G x := by
    refine integral_le_setIntegral_of_le isCompact_annTop hG (fun x => by
      have := nGrad_nonneg (etaR 0) x; have := nGrad_nonneg (fun y => u y - ũ y) x
      have := nHess_nonneg u x; have := nHess_nonneg ũ x; positivity) (fun x hx => ?_)
      (fun x hx => ?_)
    · have hx' : ‖x‖ < epsM 0 ∨ 2 * epsM 0 < ‖x‖ := by
        simp only [annTop, mem_ofPred_eq, not_and_or, not_le] at hx
        simp only [epsM, pow_zero, mul_one]; exact hx
      simp [nGrad, pd_etaR_eq_zero hx']
    · have hη1 : nGrad (etaR 0) x ≤ 2 * M := by
        have h0 := hM 0 0 x; have h1 := hM 0 1 x
        simp only [epsM, pow_zero, div_one] at h0 h1
        unfold nGrad; linarith
      have hp := nGrad_sub_mul_le (hu2.differentiable (by norm_num))
        (hũ.differentiable (by norm_num)) hα x
      rw [← hag x hx.1 hx.2 0, ← hag x hx.1 hx.2 1] at hp
      have hr : 0 ≤ nGrad (fun y => u y - ũ y) x * (nHess u x + nHess ũ x) :=
        mul_nonneg (nGrad_nonneg _ x) (add_nonneg (nHess_nonneg u x) (nHess_nonneg ũ x))
      calc nGrad (etaR 0) x * nGrad (fun y => u y - ũ y) x * (nHess u x + nHess ũ x)
          = nGrad (etaR 0) x * (nGrad (fun y => u y - ũ y) x * (nHess u x + nHess ũ x)) := by ring
        _ ≤ 2 * M * (nGrad (fun y => u y - ũ y) x * (nHess u x + nHess ũ x)) :=
            mul_le_mul_of_nonneg_right hη1 hr
        _ ≤ G x := mul_le_mul_of_nonneg_left hp (by positivity)
  have hT := isCompact_annTop
  have iT : ∀ {g : E2 → ℝ}, Continuous g → IntegrableOn g annTop := fun hg =>
    hg.continuousOn.integrableOn_compact hT
  have hD : ∀ a, ∫ x in annTop, (pd a u x - pd a U x) ^ 2 ≤
      ε ^ 2 / 4 * ∫ x in thickening (ε / 2) annTop, (pd 0 (pd a U) x ^ 2 + pd 1 (pd a U) x ^ 2) :=
    fun a => by
    simp only [hpU]
    exact setIntegral_sq_Pm_sub_le ker j N (contDiff_one_pd hU a) (hasCompactSupport_pd hUc a)
      hT.measurableSet
  have iA : ∀ a, Integrable fun x => pd 0 (pd a U) x ^ 2 + pd 1 (pd a U) x ^ 2 := fun a =>
    (((continuous_pd_pd hU 0 a).pow 2).add
        ((continuous_pd_pd hU 1 a).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hUc fun x hx => by simp [pd_pd_eq_zero_of_notMem_tsupport hx])
  have hsumA : (∫ x in thickening (ε / 2) annTop, (pd 0 (pd 0 U) x ^ 2 + pd 1 (pd 0 U) x ^ 2)) +
      ∫ x in thickening (ε / 2) annTop, (pd 0 (pd 1 U) x ^ 2 + pd 1 (pd 1 U) x ^ 2) ≤ H := by
    rw [← integral_add (iA 0).integrableOn (iA 1).integrableOn]
    refine le_of_eq_of_le ?_ (setIntegral_hessSq_le hU hUc (thickening (ε / 2) annTop))
    congr 1; funext x; rw [hessSq_eq_sum_grad]
  have hTu : ∫ x in annTop, hessSq u x ≤ H :=
    (setIntegral_hessSq_Pm_le ker j N hU hUc hT.measurableSet).trans
        (setIntegral_hessSq_le hU hUc _)
  have hTũ : ∫ x in annTop, hessSq ũ x ≤ 64 * K ^ 2 := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := annTop) (f := hessSq ũ)
      (C := 4 * K ^ 2) hT.measure_lt_top fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hessSq_nonneg ũ x)]
        simp only [hessSq, Fin.sum_univ_two]
        have h := fun a c => sq_le_sq' (abs_le.1 (hK x hx.1 hx.2 a c)).1
            (abs_le.1 (hK x hx.1 hx.2 a c)).2
        linarith [h 0 0, h 0 1, h 1 0, h 1 1]
    have hv : volume.real annTop ≤ 16 := by
      have hsub : annTop ⊆ closedBall (0 : E2) 2 := fun x hx => by simpa using hx.2
      calc volume.real annTop ≤ volume.real (closedBall (0 : E2) 2) :=
            measureReal_mono hsub measure_closedBall_lt_top.ne
        _ = 2 ^ 2 * π := volume_closedBall_real 2 (by norm_num)
        _ ≤ 16 := by nlinarith [pi_lt_d2]
    rw [Real.norm_eq_abs] at h1
    have := (le_abs_self _).trans h1
    nlinarith [sq_nonneg K]
  have hGint : ∫ x in annTop, G x = 2 * M * (α * ((∫ x in annTop, (pd 0 u x - pd 0 U x) ^ 2) +
      ∫ x in annTop, (pd 1 u x - pd 1 U x) ^ 2) + 4 / α * ((∫ x in annTop, hessSq u x) +
      ∫ x in annTop, hessSq ũ x)) := by
    simp only [G]
    rw [integral_const_mul]
    congr 1
    rw [integral_add (f := fun x => α * ((pd 0 u x - pd 0 U x) ^ 2 + (pd 1 u x - pd 1 U x) ^ 2))
      (g := fun x => 4 / α * (hessSq u x + hessSq ũ x))
      ((iT ((hcD 0).add (hcD 1))).const_mul _)
      ((iT ((continuous_hessSq hu2).add (continuous_hessSq hũ))).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add (f := fun x => (pd 0 u x - pd 0 U x) ^ 2)
        (g := fun x => (pd 1 u x - pd 1 U x) ^ 2) (iT (hcD 0)) (iT (hcD 1)),
      integral_add (f := fun x => hessSq u x) (g := fun x => hessSq ũ x)
        (iT (continuous_hessSq hu2)) (iT (continuous_hessSq hũ))]
  have hfin : ∫ x in annTop, G x ≤ 2 * M * ε * (5 * H + 256 * K ^ 2) := by
    rw [hGint]
    have h1 : (∫ x in annTop, (pd 0 u x - pd 0 U x) ^ 2) + ∫ x in annTop, (pd 1 u x - pd 1 U x) ^ 2
        ≤ ε ^ 2 / 4 * H := by
      have := hD 0; have := hD 1
      have : ε ^ 2 / 4 * ((∫ x in thickening (ε / 2) annTop,
          (pd 0 (pd 0 U) x ^ 2 + pd 1 (pd 0 U) x ^ 2)) + ∫ x in thickening (ε / 2) annTop,
          (pd 0 (pd 1 U) x ^ 2 + pd 1 (pd 1 U) x ^ 2)) ≤ ε ^ 2 / 4 * H :=
        mul_le_mul_of_nonneg_left hsumA (by positivity)
      nlinarith
    have h2 : (∫ x in annTop, hessSq u x) + ∫ x in annTop, hessSq ũ x ≤ H + 64 * K ^ 2 := by
      linarith
    have h3 : α * (ε ^ 2 / 4 * H) + 4 / α * (H + 64 * K ^ 2) = ε * (17 / 4 * H + 256 * K ^ 2) := by
      simp only [α]; field_simp; ring
    calc 2 * M * (α * ((∫ x in annTop, (pd 0 u x - pd 0 U x) ^ 2) +
          ∫ x in annTop, (pd 1 u x - pd 1 U x) ^ 2) + 4 / α * ((∫ x in annTop, hessSq u x) +
          ∫ x in annTop, hessSq ũ x))
        ≤ 2 * M * (α * (ε ^ 2 / 4 * H) + 4 / α * (H + 64 * K ^ 2)) := by gcongr
      _ = 2 * M * (ε * (17 / 4 * H + 256 * K ^ 2)) := by rw [h3]
      _ ≤ 2 * M * ε * (5 * H + 256 * K ^ 2) := by
          have : 0 ≤ 2 * M * ε * H := by positivity
          nlinarith
  calc _ ≤ Z * ∫ x, nGrad (etaR 0) x * nGrad (fun y => u y - ũ y) x * (nHess u x + nHess ũ x) :=
        habs
    _ ≤ Z * (2 * M * ε * (5 * H + 256 * K ^ 2)) := mul_le_mul_of_nonneg_left (hint.trans hfin) hZ0
    _ = _ := by ring

end ClampedCone
