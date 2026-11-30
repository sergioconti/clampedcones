/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.FvK.Part2
/-!
# Proof of [CC] Theorem 3.1, part 3: the octave identity and the refinement step ([CC] §6, Step 4)

Notation: `U_m = P_{[m,N)} U`, `Λ_{k,j} = Λ_{η_k}(U_{k+j})`,
`ψ_{k,m} = μ_k ζ(∇U_m)` (`psiM`), `T_k' = annTp k`.
- `octave_identityM`: `Λ_{η_{k+1}}(U_{m+1}) - Λ_{η_k}(U_m) = Ref - ∫ ψ P_m det D²U - ∫ ψ Q_m(U)`;
- `abs_refM_le`: `|Ref_{k,j}| ≤ 6ZM 2^{-j} ∫_{T_k'} |D²U|²`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- The test function `ψ_{k,m} = μ_k ζ(∇U_m)`. -/
def psiM (ker : Kernel) (b : E2 → E2) (N : ℕ) (U : E2 → ℝ) (k m : ℕ) (x : E2) : ℝ :=
  muR k x * rotB b (gradV (Pm ker m N U) x)

theorem epsM_add (k j : ℕ) : epsM (k + j) = epsM k * (1 / 2) ^ j := by
  unfold epsM; rw [pow_add]

theorem epsM_le_one (k : ℕ) : epsM k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem contDiff_muR (k : ℕ) : ContDiff ℝ ∞ (muR k) := (contDiff_etaR k).sub (contDiff_etaR (k + 1))

theorem hasCompactSupport_muR (k : ℕ) : HasCompactSupport (muR k) :=
  (hasCompactSupport_etaR k).sub (hasCompactSupport_etaR (k + 1))

theorem muR_le_one (k : ℕ) (x : E2) : muR k x ≤ 1 := by
  unfold muR; linarith [(etaR_mem_Icc k x).2, (etaR_mem_Icc (k + 1) x).1]

theorem hasCompactSupport_hessSq {U : E2 → ℝ} (hUc : HasCompactSupport U) :
    HasCompactSupport (hessSq U) :=
  HasCompactSupport.intro hUc fun x hx => by
    simp [hessSq, pd_pd_eq_zero_of_notMem_tsupport hx]

theorem setIntegral_hessSq_mono {U : E2 → ℝ} (hU : ContDiff ℝ 2 U) (hUc : HasCompactSupport U)
    {s t : Set E2} (hst : s ⊆ t) : ∫ x in s, hessSq U x ≤ ∫ x in t, hessSq U x :=
  setIntegral_mono_set (integrable_hessSq hU hUc).integrableOn
    (Eventually.of_forall fun x => hessSq_nonneg U x) hst.eventuallySubset

theorem setIntegral_hessSq_le {U : E2 → ℝ} (hU : ContDiff ℝ 2 U) (hUc : HasCompactSupport U)
    (s : Set E2) : ∫ x in s, hessSq U x ≤ ∫ x, hessSq U x :=
  setIntegral_le_integral (integrable_hessSq hU hUc) (Eventually.of_forall fun x =>
    hessSq_nonneg U x)

/-- A nonnegative function bounded by `G` on the compact `T` and vanishing off `T`. -/
theorem integral_le_setIntegral_of_le {F G : E2 → ℝ} {T : Set E2} (hT : IsCompact T)
    (hG : Continuous G) (hF0 : ∀ x, 0 ≤ F x) (hFT : ∀ x ∉ T, F x = 0)
    (hFG : ∀ x ∈ T, F x ≤ G x) : ∫ x, F x ≤ ∫ x in T, G x := by
  rw [← integral_indicator hT.measurableSet]
  refine integral_mono_of_nonneg (Eventually.of_forall hF0)
    ((hG.continuousOn.integrableOn_compact hT).integrable_indicator hT.measurableSet)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ T
  · rw [indicator_of_mem hx]; exact hFG x hx
  · rw [indicator_of_notMem hx, hFT x hx]

theorem nHess_sq_le (u : E2 → ℝ) (x : E2) : nHess u x ^ 2 ≤ 4 * hessSq u x := by
  simp only [nHess, hessSq, Fin.sum_univ_two]
  set a := pd 0 (pd 0 u) x
  set b := pd 0 (pd 1 u) x
  set c := pd 1 (pd 0 u) x
  set d := pd 1 (pd 1 u) x
  nlinarith [sq_abs a, sq_abs b, sq_abs c, sq_abs d, sq_nonneg (|a| - |b|),
    sq_nonneg (|a| - |c|), sq_nonneg (|a| - |d|), sq_nonneg (|b| - |c|), sq_nonneg (|b| - |d|),
    sq_nonneg (|c| - |d|)]

theorem nHess_nonneg (u : E2 → ℝ) (x : E2) : 0 ≤ nHess u x := by unfold nHess; positivity

theorem nGrad_nonneg (u : E2 → ℝ) (x : E2) : 0 ≤ nGrad u x := by unfold nGrad; positivity

/-- AM–GM for the integrand of [CC] Lemma 5.1(iv). -/
theorem nGrad_sub_mul_le {u v : E2 → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    {α : ℝ} (hα : 0 < α) (x : E2) :
    nGrad (fun y => u y - v y) x * (nHess u x + nHess v x) ≤
      α * ((pd 0 u x - pd 0 v x) ^ 2 + (pd 1 u x - pd 1 v x) ^ 2) +
        4 / α * (hessSq u x + hessSq v x) := by
  have e : nGrad (fun y => u y - v y) x = |pd 0 u x - pd 0 v x| + |pd 1 u x - pd 1 v x| := by
    unfold nGrad; rw [pd_sub hu hv, pd_sub hu hv]
  rw [e]
  set f := |pd 0 u x - pd 0 v x| + |pd 1 u x - pd 1 v x|
  set g := nHess u x + nHess v x
  have hf : f ^ 2 ≤ 2 * ((pd 0 u x - pd 0 v x) ^ 2 + (pd 1 u x - pd 1 v x) ^ 2) := by
    simp only [f]
    nlinarith [sq_abs (pd 0 u x - pd 0 v x), sq_abs (pd 1 u x - pd 1 v x),
      sq_nonneg (|pd 0 u x - pd 0 v x| - |pd 1 u x - pd 1 v x|)]
  have hg : g ^ 2 ≤ 8 * (hessSq u x + hessSq v x) := by
    simp only [g]
    nlinarith [nHess_sq_le u x, nHess_sq_le v x, sq_nonneg (nHess u x - nHess v x)]
  have key : 2 * (f * g) ≤ α * f ^ 2 + g ^ 2 / α := by
    have e2 : α * f ^ 2 + g ^ 2 / α - 2 * (f * g) = (α * f - g) ^ 2 / α := by
      field_simp; ring
    have : 0 ≤ (α * f - g) ^ 2 / α := by positivity
    linarith
  have h1 : α * f ^ 2 ≤ α * (2 * ((pd 0 u x - pd 0 v x) ^ 2 + (pd 1 u x - pd 1 v x) ^ 2)) :=
    mul_le_mul_of_nonneg_left hf hα.le
  have h2 : g ^ 2 / α ≤ 8 * (hessSq u x + hessSq v x) / α := div_le_div_of_nonneg_right hg hα.le
  have h3 : 8 * (hessSq u x + hessSq v x) / α = 2 * (4 / α * (hessSq u x + hessSq v x)) := by
    ring
  linarith

/-! ### The octave identity -/

theorem lobe_sub_etaM {b : E2 → E2} (hb : ContDiff ℝ 1 b) {u : E2 → ℝ} (hu : ContDiff ℝ 3 u)
    (k : ℕ) : lobe b (etaR (k + 1)) u - lobe b (etaR k) u =
      -∫ x, muR k x * (rotB b (gradV u x) * hessDet u x) := by
  have h1 := lobe_eq hb hu ((contDiff_etaR (k + 1)).of_le (by simp))
      (hasCompactSupport_etaR (k + 1))
  have h0 := lobe_eq hb hu ((contDiff_etaR k).of_le (by simp)) (hasCompactSupport_etaR k)
  have hc : Continuous fun x => rotB b (gradV u x) * hessDet u x := by
    have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
    have hr : Continuous (rotB b) := by
      unfold rotB
      have hbc : ∀ a, ContDiff ℝ 1 (bc b a) := fun a =>
        (EuclideanSpace.proj a : E2 →L[ℝ] ℝ).contDiff.comp hb
      exact (continuous_pd_of_C1 (hbc 1) 0).sub (continuous_pd_of_C1 (hbc 0) 1)
    have hg : Continuous (gradV u) := by
      unfold gradV
      exact ((continuous_pd_of_C1 (hu2.of_le (by norm_num)) 0).smul continuous_const).add
        ((continuous_pd_of_C1 (hu2.of_le (by norm_num)) 1).smul continuous_const)
    exact (hr.comp hg).mul (by
      unfold hessDet
      exact ((continuous_pd_pd hu2 0 0).mul (continuous_pd_pd hu2 1 1)).sub
        ((continuous_pd_pd hu2 0 1).mul (continuous_pd_pd hu2 1 0)))
  have i1 : Integrable fun x => etaR (k + 1) x * (rotB b (gradV u x) * hessDet u x) :=
    ((contDiff_etaR (k + 1)).continuous.mul hc).integrable_of_hasCompactSupport
      (hasCompactSupport_etaR (k + 1)).mul_right
  have i0 : Integrable fun x => etaR k x * (rotB b (gradV u x) * hessDet u x) :=
    ((contDiff_etaR k).continuous.mul hc).integrable_of_hasCompactSupport
      (hasCompactSupport_etaR k).mul_right
  rw [h1, h0, ← integral_sub i1 i0, ← integral_neg]
  congr 1; funext x; unfold muR; ring

theorem continuous_rotB {b : E2 → E2} (hb : ContDiff ℝ 1 b) : Continuous (rotB b) := by
  unfold rotB
  have hbc : ∀ a, ContDiff ℝ 1 (bc b a) := fun a =>
    (EuclideanSpace.proj a : E2 →L[ℝ] ℝ).contDiff.comp hb
  exact (continuous_pd_of_C1 (hbc 1) 0).sub (continuous_pd_of_C1 (hbc 0) 1)

theorem continuous_gradV' {u : E2 → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (gradV u) := by
  unfold gradV
  exact ((continuous_pd_of_C1 hu 0).smul continuous_const).add
    ((continuous_pd_of_C1 hu 1).smul continuous_const)

theorem continuous_psiM (ker : Kernel) {b : E2 → E2} (hb : ContDiff ℝ 1 b) (N : ℕ)
    {U : E2 → ℝ} (hU : ContDiff ℝ 2 U) (k m : ℕ) : Continuous (psiM ker b N U k m) :=
  (contDiff_muR k).continuous.mul ((continuous_rotB hb).comp
    (continuous_gradV' ((contDiff_Pm_two ker m N hU).of_le (by norm_num))))

theorem hasCompactSupport_psiM (ker : Kernel) (b : E2 → E2) (N : ℕ) (U : E2 → ℝ) (k m : ℕ) :
    HasCompactSupport (psiM ker b N U k m) := (hasCompactSupport_muR k).mul_right

/-- **Octave identity** ([CC] §6, Step 4). -/
theorem octave_identityM (ker : Kernel) {b : E2 → E2} (hb : ContDiff ℝ 1 b) {U : E2 → ℝ}
    (hU : ContDiff ℝ 2 U) {N k m : ℕ} (hm : m < N) :
    lobe b (etaR (k + 1)) (Pm ker (m + 1) N U) - lobe b (etaR k) (Pm ker m N U) =
      (lobe b (etaR (k + 1)) (Pm ker (m + 1) N U) - lobe b (etaR (k + 1)) (Pm ker m N U)) -
        (∫ x, psiM ker b N U k m x * Pm ker m N (hessDet U) x) -
        ∫ x, psiM ker b N U k m x * charge ker m N U x := by
  have hu3 : ContDiff ℝ 3 (Pm ker m N U) := (contDiff_Pm ker hm hU.continuous).of_le (by simp)
  have h := lobe_sub_etaM hb hu3 k
  have hψ := continuous_psiM ker hb N hU k m
  have hψc := hasCompactSupport_psiM ker b N U k m
  have hc1 : Continuous (Pm ker m N (hessDet U)) := continuous_Pm ker m N (continuous_hessDet hU)
  have hc2 : Continuous (charge ker m N U) :=
    (continuous_hessDet (hu3.of_le (by norm_num))).sub hc1
  have i1 : Integrable fun x => psiM ker b N U k m x * Pm ker m N (hessDet U) x :=
    (hψ.mul hc1).integrable_of_hasCompactSupport hψc.mul_right
  have i2 : Integrable fun x => psiM ker b N U k m x * charge ker m N U x :=
    (hψ.mul hc2).integrable_of_hasCompactSupport hψc.mul_right
  have e : (∫ x, muR k x * (rotB b (gradV (Pm ker m N U) x) * hessDet (Pm ker m N U) x)) =
      (∫ x, psiM ker b N U k m x * Pm ker m N (hessDet U) x) +
        ∫ x, psiM ker b N U k m x * charge ker m N U x := by
    rw [← integral_add i1 i2]
    congr 1; funext x; simp only [psiM, charge]; ring
  linarith

/-! ### The refinement step -/

theorem hessSq_eq_sum_grad (u : E2 → ℝ) (x : E2) :
    hessSq u x = (pd 0 (pd 0 u) x ^ 2 + pd 1 (pd 0 u) x ^ 2) +
      (pd 0 (pd 1 u) x ^ 2 + pd 1 (pd 1 u) x ^ 2) := by
  simp only [hessSq, Fin.sum_univ_two]; ring

theorem thickening_thickening_annT_subset {k : ℕ} {a b : ℝ} (hab : a + b ≤ epsM k / 8) :
    thickening a (thickening b (annT k)) ⊆ annTp k :=
  (thickening_thickening_subset a b _).trans (thickening_annT_subset hab)

theorem thickening_annT_subset' {k : ℕ} {a : ℝ} (ha : a ≤ epsM k / 8) :
    thickening a (annT k) ⊆ annTp k := thickening_annT_subset ha

/-- **Refinement step** ([CC] §6, Step 4): `|Ref_{k,j}| ≤ 6ZM 2^{-j} ∫_{T_k'} |D²U|²`. -/
theorem abs_refM_le (ker : Kernel) {b : E2 → E2} (hb : ContDiff ℝ 1 b) {B B' Z M : ℝ}
    (hB : ∀ a p, |bc b a p| ≤ B) (hB' : ∀ c a p, |pd c (bc b a) p| ≤ B')
    (hZ : ∀ p, |rotB b p| ≤ Z) (hM : ∀ (k : ℕ) (i : Fin 2) (x : E2), |pd i (etaR k) x| ≤ M / epsM k)
    {U : E2 → ℝ} (hU : ContDiff ℝ 2 U) (hUc : HasCompactSupport U) {N k j : ℕ} (hj : 2 ≤ j)
    (hN : k + j + 1 < N) :
    |lobe b (etaR (k + 1)) (Pm ker (k + j + 1) N U) - lobe b (etaR (k + 1)) (Pm ker (k + j) N U)| ≤
      6 * Z * M * (1 / 2) ^ j * ∫ x in annTp k, hessSq U x := by
  set m := k + j
  set u := Pm ker (m + 1) N U
  set v := Pm ker m N U
  have hZ0 : 0 ≤ Z := le_trans (abs_nonneg _) (hZ 0)
  have hM0 : 0 ≤ M := by
    have := le_trans (abs_nonneg _) (hM 0 0 0); unfold epsM at this; simpa using this
  have hu2 : ContDiff ℝ 2 u := contDiff_Pm_two ker _ N hU
  have hv2 : ContDiff ℝ 2 v := contDiff_Pm_two ker _ N hU
  have huc : HasCompactSupport u := hasCompactSupport_Pm ker _ N hUc
  have hvu : v = mollStep ker m u := Pm_of_lt ker (by omega : m < N) U
  have hpv : ∀ a, pd a v = mollStep ker m (pd a u) := fun a => by
    rw [hvu]; exact pd_mollStep ker m (hu2.of_le (by norm_num)) a
  have hρ := epsM_pos k
  set ρ := epsM k
  set ε := epsM m
  have hε : 0 < ε := epsM_pos m
  have hερ : ε = ρ * (1 / 2) ^ j := epsM_add k j
  have hε4 : ε ≤ ρ / 4 := by
    rw [hερ]
    have : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    nlinarith
  set α := 8 / ε
  have hα : 0 < α := by positivity
  set I' := ∫ x in annTp k, hessSq U x
  -- the pointwise bound
  set G : E2 → ℝ := fun x => 4 * M / ρ * (α * ((pd 0 u x - mollStep ker m (pd 0 u) x) ^ 2 +
    (pd 1 u x - mollStep ker m (pd 1 u) x) ^ 2) + 4 / α * (hessSq u x + hessSq v x))
  have hd1 : ∀ a, Continuous (pd a u) := fun a => continuous_pd_of_C1 (hu2.of_le (by norm_num)) a
  have hdm : ∀ a, Continuous (mollStep ker m (pd a u)) := fun a => by
    rw [mollStep_eq_Pm]; exact continuous_Pm ker _ _ (hd1 a)
  have hG : Continuous G :=
    continuous_const.mul ((continuous_const.mul ((((hd1 0).sub (hdm 0)).pow 2).add
      (((hd1 1).sub (hdm 1)).pow 2))).add (continuous_const.mul
        ((continuous_hessSq hu2).add (continuous_hessSq hv2))))
  have hη := (contDiff_etaR (k + 1)).of_le (m := 2) (by simp)
  have habs := abs_lobe_sub_le hb hB hB' hZ hη (hasCompactSupport_etaR (k + 1)) hu2 hv2
  have hint : ∫ x, nGrad (etaR (k + 1)) x * nGrad (fun y => u y - v y) x *
      (nHess u x + nHess v x) ≤ ∫ x in annT k, G x := by
    refine integral_le_setIntegral_of_le (isCompact_annT k) hG (fun x => by
      have := nGrad_nonneg (etaR (k + 1)) x; have := nGrad_nonneg (fun y => u y - v y) x
      have := nHess_nonneg u x; have := nHess_nonneg v x; positivity) (fun x hx => ?_)
      (fun x _ => ?_)
    · have h0 := (muR_eq_zero_of_notMem hx).2.2
      simp [nGrad, h0]
    · have hη1 : nGrad (etaR (k + 1)) x ≤ 4 * M / ρ := by
        have e : M / epsM (k + 1) = 2 * M / ρ := by
          change M / epsM (k + 1) = 2 * M / epsM k
          rw [epsM_succ, div_div_eq_mul_div]; ring
        have h0 := hM (k + 1) 0 x; have h1 := hM (k + 1) 1 x
        rw [e] at h0 h1
        have e2 : 4 * M / ρ = 2 * M / ρ + 2 * M / ρ := by ring
        unfold nGrad; linarith
      have hp := nGrad_sub_mul_le (hu2.differentiable (by norm_num))
        (hv2.differentiable (by norm_num)) hα x
      rw [hpv 0, hpv 1] at hp
      have hn := nGrad_nonneg (etaR (k + 1)) x
      have hr : 0 ≤ nGrad (fun y => u y - v y) x * (nHess u x + nHess v x) :=
        mul_nonneg (nGrad_nonneg _ x) (add_nonneg (nHess_nonneg u x) (nHess_nonneg v x))
      calc nGrad (etaR (k + 1)) x * nGrad (fun y => u y - v y) x * (nHess u x + nHess v x)
          = nGrad (etaR (k + 1)) x * (nGrad (fun y => u y - v y) x * (nHess u x + nHess v x)) :=
            by ring
        _ ≤ 4 * M / ρ * (nGrad (fun y => u y - v y) x * (nHess u x + nHess v x)) :=
            mul_le_mul_of_nonneg_right hη1 hr
        _ ≤ G x := mul_le_mul_of_nonneg_left hp (by positivity)
  -- the integral of `G`
  have hT := isCompact_annT k
  have hTm := hT.measurableSet
  have iT : ∀ {g : E2 → ℝ}, Continuous g → IntegrableOn g (annT k) := fun hg =>
    hg.continuousOn.integrableOn_compact hT
  have hD : ∀ a, ∫ x in annT k, (pd a u x - mollStep ker m (pd a u) x) ^ 2 ≤
      ε ^ 2 / 16 * ∫ x in thickening (ε / 4) (annT k),
        (pd 0 (pd a u) x ^ 2 + pd 1 (pd a u) x ^ 2) := fun a =>
    setIntegral_sq_sub_mollStep_le ker m (contDiff_one_pd hu2 a) (hasCompactSupport_pd huc a) hTm
  have iA : ∀ a, Integrable fun x => pd 0 (pd a u) x ^ 2 + pd 1 (pd a u) x ^ 2 := fun a =>
    (((continuous_pd_pd hu2 0 a).pow 2).add
        ((continuous_pd_pd hu2 1 a).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro huc fun x hx => by simp [pd_pd_eq_zero_of_notMem_tsupport hx])
  have hsumA : (∫ x in thickening (ε / 4) (annT k), (pd 0 (pd 0 u) x ^ 2 + pd 1 (pd 0 u) x ^ 2)) +
      ∫ x in thickening (ε / 4) (annT k), (pd 0 (pd 1 u) x ^ 2 + pd 1 (pd 1 u) x ^ 2) =
      ∫ x in thickening (ε / 4) (annT k), hessSq u x := by
    rw [← integral_add (iA 0).integrableOn (iA 1).integrableOn]
    congr 1; funext x; rw [hessSq_eq_sum_grad]
  have hthu : ∫ x in thickening (ε / 4) (annT k), hessSq u x ≤ I' := by
    refine (setIntegral_hessSq_Pm_le ker (m + 1) N hU hUc isOpen_thickening.measurableSet).trans
      (setIntegral_hessSq_mono hU hUc (thickening_thickening_annT_subset ?_))
    rw [epsM_succ]; linarith
  have hTu : ∫ x in annT k, hessSq u x ≤ I' := by
    refine (setIntegral_hessSq_Pm_le ker (m + 1) N hU hUc hTm).trans
      (setIntegral_hessSq_mono hU hUc (thickening_annT_subset' ?_))
    rw [epsM_succ]; linarith
  have hTv : ∫ x in annT k, hessSq v x ≤ I' :=
    (setIntegral_hessSq_Pm_le ker m N hU hUc hTm).trans
      (setIntegral_hessSq_mono hU hUc (thickening_annT_subset' (by linarith)))
  have hcD : ∀ a, Continuous fun x => (pd a u x - mollStep ker m (pd a u) x) ^ 2 := fun a =>
    ((hd1 a).sub (hdm a)).pow 2
  have hGint : ∫ x in annT k, G x = 4 * M / ρ * (α * ((∫ x in annT k,
      (pd 0 u x - mollStep ker m (pd 0 u) x) ^ 2) + ∫ x in annT k,
      (pd 1 u x - mollStep ker m (pd 1 u) x) ^ 2) + 4 / α * ((∫ x in annT k, hessSq u x) +
      ∫ x in annT k, hessSq v x)) := by
    simp only [G]
    rw [integral_const_mul]
    congr 1
    rw [integral_add (f := fun x => α * ((pd 0 u x - mollStep ker m (pd 0 u) x) ^ 2 +
        (pd 1 u x - mollStep ker m (pd 1 u) x) ^ 2))
      (g := fun x => 4 / α * (hessSq u x + hessSq v x))
      ((iT ((hcD 0).add (hcD 1))).const_mul _)
      ((iT ((continuous_hessSq hu2).add (continuous_hessSq hv2))).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add (f := fun x => (pd 0 u x - mollStep ker m (pd 0 u) x) ^ 2)
        (g := fun x => (pd 1 u x - mollStep ker m (pd 1 u) x) ^ 2) (iT (hcD 0)) (iT (hcD 1)),
      integral_add (f := fun x => hessSq u x) (g := fun x => hessSq v x)
        (iT (continuous_hessSq hu2)) (iT (continuous_hessSq hv2))]
  have hI'0 : 0 ≤ I' := setIntegral_nonneg (measurableSet_annTp k) fun x _ => hessSq_nonneg U x
  have hfin : ∫ x in annT k, G x ≤ 6 * M * (1 / 2) ^ j * I' := by
    rw [hGint]
    have h1 : (∫ x in annT k, (pd 0 u x - mollStep ker m (pd 0 u) x) ^ 2) +
        ∫ x in annT k, (pd 1 u x - mollStep ker m (pd 1 u) x) ^ 2 ≤ ε ^ 2 / 16 * I' := by
      have := hD 0; have := hD 1
      have : ε ^ 2 / 16 * ((∫ x in thickening (ε / 4) (annT k),
          (pd 0 (pd 0 u) x ^ 2 + pd 1 (pd 0 u) x ^ 2)) + ∫ x in thickening (ε / 4) (annT k),
          (pd 0 (pd 1 u) x ^ 2 + pd 1 (pd 1 u) x ^ 2)) ≤ ε ^ 2 / 16 * I' := by
        rw [hsumA]; exact mul_le_mul_of_nonneg_left hthu (by positivity)
      nlinarith
    have h2 : (∫ x in annT k, hessSq u x) + ∫ x in annT k, hessSq v x ≤ 2 * I' := by linarith
    have h3 : α * (ε ^ 2 / 16 * I') + 4 / α * (2 * I') = 3 / 2 * ε * I' := by
      simp only [α]; field_simp; ring
    calc 4 * M / ρ * (α * ((∫ x in annT k, (pd 0 u x - mollStep ker m (pd 0 u) x) ^ 2) +
          ∫ x in annT k, (pd 1 u x - mollStep ker m (pd 1 u) x) ^ 2) +
          4 / α * ((∫ x in annT k, hessSq u x) + ∫ x in annT k, hessSq v x))
        ≤ 4 * M / ρ * (α * (ε ^ 2 / 16 * I') + 4 / α * (2 * I')) := by
          gcongr
      _ = 6 * M * (1 / 2) ^ j * I' := by
          rw [h3, hερ]; field_simp; ring
  calc _ ≤ Z * ∫ x, nGrad (etaR (k + 1)) x * nGrad (fun y => u y - v y) x *
        (nHess u x + nHess v x) := habs
    _ ≤ Z * (6 * M * (1 / 2) ^ j * I') :=
        mul_le_mul_of_nonneg_left (hint.trans hfin) hZ0
    _ = _ := by ring

end ClampedCone
