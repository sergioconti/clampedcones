/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.FvK.Part4
import ClampedCone.FvK.Chain
/-!
# Proof of [CC] Theorem 3.1, part 5: the created charge and the core estimate ([CC] §6)

- `charge_sumM`: `|ψ_{k,m}| ≤ Z μ_k`, the `μ_k` with the same scale `m = k + j` add up to at
  most `1`, and `carleson_L1` gives
  `Σ_{j ∈ J} Σ_{k < k₁} |∫ ψ_{k,k+j} Q_{k+j}(U)| ≤ C (‖D²U‖² + r_N(U))` ([CC] (6.4)), with the
  remainder `r_N(U)` of the finest index `N`;
- `core_boundM`: Steps 4–6 (`chain_abstract`) under explicit numerical conditions on
  the scales: `(9/64) λ² (k₁ + 1) ≤ 156 B²M² H` with `H ≥ ‖D²U‖²`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-! ### The combined test functions -/

/-- `Θ_m = Σ_{k + j = m} s_{k,j} μ_k`. -/
def thetaSumM (s : ℕ → ℕ → ℝ) (J : Finset ℕ) (k₁ m : ℕ) (x : E2) : ℝ :=
  ∑ j ∈ J, ∑ k ∈ Finset.range k₁, if k + j = m then s k j * muR k x else 0

theorem sum_ite_add_eq_le' (J : Finset ℕ) (k m : ℕ) :
    ∑ j ∈ J, (if k + j = m then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (J.filter fun j => k + j = m) ⊆ {m - k} := fun j hj => by
    rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton]; omega
  exact_mod_cast (Finset.card_le_card this).trans (by simp)

theorem abs_thetaSumM_le {s : ℕ → ℕ → ℝ} (hs : ∀ k j, |s k j| ≤ 1) (J : Finset ℕ) (k₁ m : ℕ)
    (x : E2) : |thetaSumM s J k₁ m x| ≤ 1 := by
  unfold thetaSumM
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range k₁, |∑ j ∈ J, if k + j = m then s k j * muR k x else 0|
      ≤ ∑ k ∈ Finset.range k₁, muR k x * ∑ j ∈ J, (if k + j = m then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · rw [abs_mul, abs_of_nonneg (muR_nonneg k x), mul_one, mul_comm]
          exact mul_le_of_le_one_right (muR_nonneg k x) (hs k j)
        · simp
    _ ≤ ∑ k ∈ Finset.range k₁, muR k x * 1 :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (sum_ite_add_eq_le' J k m) (muR_nonneg k x)
    _ ≤ 1 := by simp only [mul_one]; exact sum_muR_le_one k₁ x

/-- **The charge sum** ([CC] (6.4)), from the `L¹` form of [CC] Theorem 4.5 (`carleson_L1`):
`|ψ_{k,m}| ≤ Z μ_k`, the `μ_k` with `k + j = m` add up to at most `1`, so
`Σ_{j ∈ J} Σ_{k < k₁} |∫ ψ_{k,k+j} Q_{k+j}(U)| ≤ Z Σ_{m<N} ‖Q_m(U)‖₁`. -/
theorem charge_sumM (ker : Kernel) {b : E2 → E2} {Z : ℝ} (hZ : ∀ p, |rotB b p| ≤ Z) :
    ∃ Cch, 0 ≤ Cch ∧ ∀ {U : E2 → ℝ}, ContDiff ℝ 2 U → HasCompactSupport U →
      ∀ (N : ℕ) (J : Finset ℕ) (k₁ : ℕ), (∀ j ∈ J, k₁ + j ≤ N) →
        ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
            |∫ x, psiM ker b N U k (k + j) x * charge ker (k + j) N U x| ≤
          Cch * ((∫ x, hessSq U x) + finestRem ker N U) := by
  obtain ⟨Cc, hCc0, hCc⟩ := carleson_L1 ker
  have hZ0 : 0 ≤ Z := le_trans (abs_nonneg _) (hZ 0)
  refine ⟨Z * Cc, by positivity, fun {U} hU hUc N J k₁ hJN => ?_⟩
  set A : ℕ → E2 → ℝ := fun m x => |charge ker m N U x|
  have hA : ∀ m, Continuous (A m) := fun m => (Charge.continuous_charge' ker m N hU).abs
  have hAc : ∀ m, HasCompactSupport (A m) := fun m =>
      (Charge.hasCompactSupport_charge' ker m N hUc).abs
  have hA0 : ∀ m x, 0 ≤ A m x := fun m x => abs_nonneg _
  set θ : ℕ → E2 → ℝ := fun m x => thetaSumM (fun _ _ => 1) J k₁ m x
  have hθ : ∀ m x, θ m x ≤ 1 := fun m x =>
    (le_abs_self _).trans (abs_thetaSumM_le (fun _ _ => by simp) J k₁ m x)
  -- one term
  have hone : ∀ j k, |∫ x, psiM ker b N U k (k + j) x * charge ker (k + j) N U x| ≤
      Z * ∫ x, muR k x * A (k + j) x := by
    intro j k
    have hi : Integrable fun x => muR k x * A (k + j) x :=
      ((contDiff_muR k).continuous.mul (hA _)).integrable_of_hasCompactSupport
        (hasCompactSupport_muR k).mul_right
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun x => abs_nonneg _) (hi.const_mul Z)
      (Eventually.of_forall fun x => ?_))
    change |psiM ker b N U k (k + j) x * charge ker (k + j) N U x| ≤ Z * (muR k x * A (k + j) x)
    simp only [psiM, A, abs_mul, abs_of_nonneg (muR_nonneg k x)]
    have h1 := hZ (gradV (Pm ker (k + j) N U) x)
    have h2 := muR_nonneg k x
    have h3 := abs_nonneg (charge ker (k + j) N U x)
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg h2 h3)
    linarith
  -- reindexing by `m = k + j`
  have hterm : ∀ m j k, Integrable fun x =>
      (if k + j = m then (1 : ℝ) * muR k x else 0) * A m x := fun m j k => by
    split_ifs
    · exact ((continuous_const.mul (contDiff_muR k).continuous).mul
        (hA m)).integrable_of_hasCompactSupport (hasCompactSupport_muR k).mul_left.mul_right
    · simp
  have hint : ∀ m, ∫ x, θ m x * A m x =
      ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
        (if k + j = m then ∫ x, muR k x * A m x else 0) := by
    intro m
    have e : (fun x => θ m x * A m x) = fun x => ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
        (if k + j = m then (1 : ℝ) * muR k x else 0) * A m x := by
      funext x
      simp only [θ, thetaSumM, Finset.sum_mul]
    rw [e, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hterm m j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hterm m j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · congr 1; funext x; ring
    · simp
  have hkey : ∑ j ∈ J, ∑ k ∈ Finset.range k₁, ∫ x, muR k x * A (k + j) x =
      ∑ m ∈ Finset.range N, ∫ x, θ m x * A m x := by
    simp_rw [hint]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_ite_eq, ite_eq_left]
    · rw [Finset.mem_range]
      have := hJN j hj
      have := Finset.mem_range.1 hk
      omega
  have hθA : ∀ m, ∫ x, θ m x * A m x ≤ ∫ x, A m x := fun m => by
    have hiA : Integrable (A m) := (hA m).integrable_of_hasCompactSupport (hAc m)
    have hiθ : Integrable fun x => θ m x * A m x := by
      have := hint m
      refine ((continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        ?_).mul (hA m)).integrable_of_hasCompactSupport (hAc m).mul_left
      split_ifs
      · exact continuous_const.mul (contDiff_muR k).continuous
      · exact continuous_const
    exact integral_mono hiθ hiA fun x => by
      have := mul_le_mul_of_nonneg_right (hθ m x) (hA0 m x)
      linarith
  calc ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
        |∫ x, psiM ker b N U k (k + j) x * charge ker (k + j) N U x|
      ≤ ∑ j ∈ J, ∑ k ∈ Finset.range k₁, Z * ∫ x, muR k x * A (k + j) x :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hone j k
    _ = Z * ∑ m ∈ Finset.range N, ∫ x, θ m x * A m x := by
        rw [← hkey, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    _ ≤ Z * ∑ m ∈ Finset.range N, ∫ x, |charge ker m N U x| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hθA m) hZ0
    _ ≤ Z * (Cc * ((∫ x, hessSq U x) + finestRem ker N U)) :=
        mul_le_mul_of_nonneg_left (hCc hU hUc N) hZ0
    _ = _ := by ring

/-! ### The core estimate -/

theorem epsM_le_of_le {j₁ j : ℕ} (h : j₁ ≤ j) : epsM j ≤ (1 / 2) ^ j₁ := epsM_mono h

/-- **The core estimate** ([CC] §6, Steps 2–6, for fixed `h` and `N`). -/
theorem core_boundM (ker : Kernel) {b : E2 → E2} (hb : ContDiff ℝ ∞ b) {B B' Z M c₁ c₂ K : ℝ}
    (hB : ∀ a p, |bc b a p| ≤ B) (hB' : ∀ c a p, |pd c (bc b a) p| ≤ B')
    (hZ : ∀ p, |rotB b p| ≤ Z)
    (hM : ∀ (k : ℕ) (i : Fin 2) (x : E2), |pd i (etaR k) x| ≤ M / epsM k)
    (hc₁ : GradBound ker c₁) (hc₁0 : 0 ≤ c₁) (hc₂ : HessBound ker c₂) (hc₂0 : 0 ≤ c₂) :
    ∃ Cch, 0 ≤ Cch ∧ ∀ {U ũ : E2 → ℝ} {N k₁ j₁ j₂ : ℕ} {lam S H : ℝ},
      ContDiff ℝ 2 U → HasCompactSupport U → ContDiff ℝ 2 ũ →
      (∀ x : E2, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 → ∀ a, pd a U x = pd a ũ x) →
      (∀ x : E2, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 → ∀ a c, |pd a (pd c ũ) x| ≤ K) →
      lobe b (etaR 0) ũ = lam → 0 < lam → 0 ≤ S →
      (∀ φ : E2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x : E2, 3 < ‖x‖ → φ x = 0) →
        |∫ x, φ x * hessDet U x| ≤ S * √(∫ x in ball 0 1, hessSq φ x)) →
      ∫ x, hessSq U x ≤ H → finestRem ker N U ≤ 1 → j₁ ≤ j₂ → 2 ≤ j₁ → k₁ + j₂ + 1 < N →
      2 * M * Z * (1 / 2) ^ j₁ * (5 * H + 256 * K ^ 2) ≤ lam / 4 →
      18 * Z * M * (1 / 2) ^ j₁ * H ≤ lam / 8 →
      8 * c₂ * (2 * c₁ * Z) * S * (2 ^ k₁ * 4 ^ j₂) ≤ lam / 8 →
      Cch * (H + 1) ≤ ((j₂ - j₁ + 1 : ℕ) : ℝ) * (lam / 8) →
      9 / 64 * lam ^ 2 * (k₁ + 1) ≤ 156 * B ^ 2 * M ^ 2 * H := by
  obtain ⟨Cch, hCch0, hCch⟩ := charge_sumM ker (b := b) hZ
  refine ⟨Cch, hCch0, fun {U ũ N k₁ j₁ j₂ lam S H} hU hUc hũ hag hK hlam hlam0 hS0 hS hH hr
    hj hj₁ hN c1 c2 c3 c4 => ?_⟩
  have hb1 : ContDiff ℝ 1 b := hb.of_le (by simp)
  have hZ0 : 0 ≤ Z := le_trans (abs_nonneg _) (hZ 0)
  have hM0 : 0 ≤ M := by
    have := le_trans (abs_nonneg _) (hM 0 0 0); unfold epsM at this; simpa using this
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK (EuclideanSpace.single 0 1)
    (by simp [PiLp.norm_single]) (by simp [PiLp.norm_single]) 0 0)
  set J := Finset.Icc j₁ j₂
  have hJ : J.Nonempty := ⟨j₁, Finset.mem_Icc.2 ⟨le_rfl, hj⟩⟩
  set H' := ∫ x, hessSq U x
  have hH'0 : 0 ≤ H' := integral_nonneg fun x => hessSq_nonneg U x
  have hI := integrable_hessSq hU hUc
  set Λ : ℕ → ℕ → ℝ := fun k j => lobe b (etaR k) (Pm ker (k + j) N U)
  set Lo : ℕ → ℕ → ℝ := fun k j =>
    (lobe b (etaR (k + 1)) (Pm ker (k + j + 1) N U) - lobe b (etaR (k + 1)) (Pm ker (k + j) N U)) -
      ∫ x, psiM ker b N U k (k + j) x * Pm ker (k + j) N (hessDet U) x
  set Gl : ℕ → ℕ → ℝ := fun k j => -∫ x, psiM ker b N U k (k + j) x * charge ker (k + j) N U x
  have hstep : ∀ j ∈ J, ∀ k < k₁, Λ (k + 1) j - Λ k j = Lo k j + Gl k j := by
    intro j hj k hk
    have hjJ := Finset.mem_Icc.1 hj
    have h := octave_identityM ker hb1 hU (N := N) (k := k) (m := k + j) (by omega)
    simp only [Λ, Lo, Gl]
    rw [show k + 1 + j = k + j + 1 by ring]
    linarith
  have htop : ∀ j ∈ J, 3 / 4 * lam ≤ Λ 0 j := by
    intro j hj
    have hjJ := Finset.mem_Icc.1 hj
    have h := abs_topM_le ker hb1 hB hB' hZ hM hU hUc hũ hag hK N j
    rw [hlam] at h
    have hε : epsM j ≤ (1 / 2) ^ j₁ := epsM_le_of_le hjJ.1
    have h2 : 2 * M * Z * epsM j * (5 * H' + 256 * K ^ 2) ≤
        2 * M * Z * (1 / 2) ^ j₁ * (5 * H + 256 * K ^ 2) := by
      have := epsM_pos j
      gcongr
    have h3 := (abs_le.1 (h.trans (h2.trans c1))).1
    simp only [Λ, zero_add]
    linarith
  have hLo : ∀ j ∈ J, ∑ k ∈ Finset.range k₁, |Lo k j| ≤ lam / 4 := by
    intro j hj
    have hjJ := Finset.mem_Icc.1 hj
    have hRef : ∑ k ∈ Finset.range k₁, |lobe b (etaR (k + 1)) (Pm ker (k + j + 1) N U) -
        lobe b (etaR (k + 1)) (Pm ker (k + j) N U)| ≤ lam / 8 := by
      calc _ ≤ ∑ k ∈ Finset.range k₁, 6 * Z * M * (1 / 2) ^ j * ∫ x in annTp k, hessSq U x :=
            Finset.sum_le_sum fun k hk => abs_refM_le ker hb1 hB hB' hZ hM hU hUc (by omega)
              (by have := Finset.mem_range.1 hk; omega)
        _ = 6 * Z * M * (1 / 2) ^ j * ∑ k ∈ Finset.range k₁, ∫ x in annTp k, hessSq U x := by
            rw [Finset.mul_sum]
        _ ≤ 6 * Z * M * (1 / 2) ^ j * (3 * H') :=
            mul_le_mul_of_nonneg_left (sum_annTp_le hI (hessSq_nonneg U) k₁) (by positivity)
        _ ≤ 6 * Z * M * (1 / 2) ^ j₁ * (3 * H) := by
            have : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ j₁ :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hjJ.1
            gcongr
        _ ≤ lam / 8 := by linarith
    have hMem : ∑ k ∈ Finset.range k₁,
        |∫ x, psiM ker b N U k (k + j) x * Pm ker (k + j) N (hessDet U) x| ≤ lam / 8 := by
      set A := 8 * c₂ * (2 * c₁ * Z) * S
      have hA : 0 ≤ A := by positivity
      calc _ ≤ ∑ k ∈ Finset.range k₁, A * (2 ^ k * 4 ^ j) :=
            Finset.sum_le_sum fun k hk => abs_memM_le ker hb hZ hc₁ hc₁0 hc₂ hc₂0 hU hS0 hS
              (by omega) (by have := Finset.mem_range.1 hk; omega)
        _ = A * 4 ^ j * ∑ k ∈ Finset.range k₁, (2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ A * 4 ^ j₂ * 2 ^ k₁ := by
            have hg : ∑ k ∈ Finset.range k₁, (2 : ℝ) ^ k ≤ 2 ^ k₁ := by
              rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
            have h4 : (4 : ℝ) ^ j ≤ 4 ^ j₂ := pow_le_pow_right₀ (by norm_num) hjJ.2
            gcongr
        _ ≤ lam / 8 := by
            have : A * 4 ^ j₂ * 2 ^ k₁ = A * (2 ^ k₁ * 4 ^ j₂) := by ring
            rw [this]; exact c3
    calc ∑ k ∈ Finset.range k₁, |Lo k j|
        ≤ ∑ k ∈ Finset.range k₁, (|lobe b (etaR (k + 1)) (Pm ker (k + j + 1) N U) -
            lobe b (etaR (k + 1)) (Pm ker (k + j) N U)| +
            |∫ x, psiM ker b N U k (k + j) x * Pm ker (k + j) N (hessDet U) x|) :=
          Finset.sum_le_sum fun k _ => abs_sub _ _
      _ = _ := Finset.sum_add_distrib
      _ ≤ lam / 8 + lam / 8 := add_le_add hRef hMem
      _ = lam / 4 := by ring
  have hGl : ∑ j ∈ J, ∑ k ∈ Finset.range k₁, |Gl k j| ≤ J.card * (lam / 8) := by
    have hcard : (J.card : ℝ) = ((j₂ - j₁ + 1 : ℕ) : ℝ) := by
      simp only [J, Nat.card_Icc]; congr 1; omega
    rw [hcard]
    refine le_trans ?_ c4
    simp only [Gl, abs_neg]
    refine (hCch hU hUc N J k₁ fun j hj => by
      have := (Finset.mem_Icc.1 hj).2; omega).trans ?_
    gcongr
  have hsq : ∀ j ∈ J, ∑ k ∈ Finset.range (k₁ + 1), Λ k j ^ 2 ≤ 156 * B ^ 2 * M ^ 2 * H := by
    intro j hj
    have hjJ := Finset.mem_Icc.1 hj
    calc ∑ k ∈ Finset.range (k₁ + 1), Λ k j ^ 2
        ≤ ∑ k ∈ Finset.range (k₁ + 1), 52 * B ^ 2 * M ^ 2 * ∫ x in annTp k, hessSq U x :=
          Finset.sum_le_sum fun k _ => sq_lobeM_le ker hB hM hU hUc N k (k + j) (by
            rw [epsM_add]
            have := epsM_pos k
            have : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            nlinarith)
      _ = 52 * B ^ 2 * M ^ 2 * ∑ k ∈ Finset.range (k₁ + 1), ∫ x in annTp k, hessSq U x := by
          rw [Finset.mul_sum]
      _ ≤ 52 * B ^ 2 * M ^ 2 * (3 * H') :=
          mul_le_mul_of_nonneg_left (sum_annTp_le hI (hessSq_nonneg U) (k₁ + 1)) (by positivity)
      _ ≤ 52 * B ^ 2 * M ^ 2 * (3 * H) := by gcongr
      _ = _ := by ring
  exact chain_abstract hJ hlam0.le Λ Lo Gl hstep htop hLo hGl hsq

end ClampedCone
