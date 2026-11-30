/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Part4
/-!
# Proof of [CC] Theorem 2.1, part 5: the created charge

[CC] §7.2, Step 4, created charge: `|ψ_{k,m}| ≤ Z_c μ_k`, the terms with the same mollification
scale `m = k + j` are reindexed, and the `L¹` form of [CC] Theorem 4.5 (`carleson_L1`) is applied
to each component `U^α` (`sum_chT_le`):
`Σ_{j,k} |Ch_{k,j}| ≤ C Σ_α (‖D²U^α‖² + r_N(U^α))`, with the remainder `r_N` of the finest
index `N` (see `FORMALIZATION-NOTES.md`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Plate

/-- The constant of [CC] Theorem 4.5 (`L¹` form, `carleson_L1`). -/
def cCar (ker : Kernel) : ℝ := (carleson_L1 ker).choose

theorem car_spec (ker : Kernel) : 0 ≤ cCar ker ∧ ∀ {F : E2 → ℝ}, ContDiff ℝ 2 F →
    HasCompactSupport F → ∀ N : ℕ, ∑ m ∈ Finset.range N, ∫ x, |charge ker m N F x| ≤
      cCar ker * ((∫ x, hessSq F x) + finestRem ker N F) :=
  (carleson_L1 ker).choose_spec

/-! ### Reindexing by the mollification scale `m = k + j` -/

theorem sum_ite_add_eq_le (J : Finset ℕ) (k m : ℕ) {f : ℝ} (hf : 0 ≤ f) :
    ∑ j ∈ J, (if k + j = m then f else 0) ≤ f := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : (J.filter fun j => k + j = m).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter] at ha hb; omega
  calc ((J.filter fun j => k + j = m).card : ℝ) * f ≤ 1 * f :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast this) hf
    _ = f := one_mul f

theorem sum_reindex (J : Finset ℕ) (k₁ mstar : ℕ) (hJ : ∀ j ∈ J, ∀ k < k₁, k + j ≤ mstar)
    (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ J, ∑ k ∈ Finset.range k₁, f k j = ∑ m ∈ Finset.range (mstar + 1),
      ∑ j ∈ J, ∑ k ∈ Finset.range k₁, (if k + j = m then f k j else 0) := by
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := hJ j hj k (Finset.mem_range.1 hk)
  have hmem : k + j ∈ Finset.range (mstar + 1) := Finset.mem_range.2 (by omega)
  rw [Finset.sum_ite_eq]
  simp only [hmem, ite_true]

/-- `Σ_{j,k} [k+j = m] μ_k ≤ 1`. -/
theorem sum_ite_muR_le (J : Finset ℕ) (k₁ m : ℕ) (x : E2) :
    ∑ j ∈ J, ∑ k ∈ Finset.range k₁, (if k + j = m then muR k x else 0) ≤ 1 := by
  rw [Finset.sum_comm]
  calc ∑ k ∈ Finset.range k₁, ∑ j ∈ J, (if k + j = m then muR k x else 0)
      ≤ ∑ k ∈ Finset.range k₁, muR k x :=
        Finset.sum_le_sum fun k _ => sum_ite_add_eq_le J k m (muR_nonneg k x)
    _ ≤ 1 := sum_muR_le_one k₁ x

/-! ### The charge sum -/

variable {ker : Kernel} {U : Fin 3 → E2 → ℝ} {N mstar : ℕ} {Mt : ℝ} {e : E2 → ℝ} {r₀ : ℝ}
variable {b₀ : E3 → E3} {Zc CG CL Cb : ℝ}

/-- **The charge** ([CC] §7.2, Step 4): `|ψ_{k,m}| ≤ Z_c μ_k`, the `μ_k` with the same
`m = k + j` add up to at most `1`, and the `L¹` form of [CC] Theorem 4.5 is applied to each
component `U^α`. -/
theorem sum_chT_le (hF : FieldC b₀ Zc CG CL Cb) (hS : Setup ker U N mstar Mt e r₀)
    {J : Finset ℕ} {k₁ : ℕ} (hk₁ : 4 * r₀ ≤ epsM k₁) (hJ1 : ∀ j ∈ J, epsM j ≤ 1 / 16)
    (hJ : ∀ j ∈ J, ∀ k < k₁, k + j ≤ mstar) :
    ∑ j ∈ J, ∑ k ∈ Finset.range k₁, |chT ker b₀ U N k (k + j)| ≤
      Zc * cCar ker * ∑ α, ((∫ x, hessSq (U α) x) + finestRem ker N (U α)) := by
  have hZ := hF.Zc_nn
  have hcar := car_spec ker
  set A : Fin 3 → ℕ → E2 → ℝ := fun α m x => |charge ker m N (U α) x|
  have hAc : ∀ α m, Continuous (A α m) := fun α m =>
    (Charge.continuous_charge' ker m N (hS.smooth α)).abs
  have hAs : ∀ α m, HasCompactSupport (A α m) := fun α m =>
    (Charge.hasCompactSupport_charge' ker m N (hS.csupp α)).abs
  have hA0 : ∀ α m x, 0 ≤ A α m x := fun α m x => abs_nonneg _
  have hAi : ∀ α m, Integrable (A α m) := fun α m =>
    (hAc α m).integrable_of_hasCompactSupport (hAs α m)
  have hμA : ∀ α k m, Integrable fun x => muR k x * A α m x := fun α k m =>
    ((contDiff_muR k).continuous.mul (hAc α m)).integrable_of_hasCompactSupport
      (hasCompactSupport_muR k).mul_right
  -- one term
  have hone : ∀ k m, k < k₁ → epsM m ≤ epsM k / 4 → m ≤ mstar →
      |chT ker b₀ U N k m| ≤ Zc * ∑ α, ∫ x, muR k x * A α m x := by
    intro k m hk hkm hm
    have hmN := hS.lt_of_le hm
    unfold chT
    rw [abs_neg, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    have hψc := (contDiff_psiT hF hS hmN k).continuous
    have hi : Integrable fun x => psiT ker b₀ U N k m x * charge ker m N (U α) x :=
      (hψc.mul (Charge.continuous_charge' ker m N (hS.smooth α))).integrable_of_hasCompactSupport
        (hasCompactSupport_psiT k m).mul_right
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono hi.abs ((hμA α k m).const_mul Zc)
      fun x => ?_)
    change |psiT ker b₀ U N k m x * charge ker m N (U α) x| ≤ Zc * (muR k x * A α m x)
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right
      (abs_psiT_le hF hS (k := k) (four_r₀_le_of_le hk₁ hk.le) hkm hm x) (hA0 α m x)
    simp only [A] at this ⊢
    linarith
  -- reindexing by `m = k + j`
  have hcomp : ∀ α, ∑ j ∈ J, ∑ k ∈ Finset.range k₁, ∫ x, muR k x * A α (k + j) x ≤
      ∑ m ∈ Finset.range (mstar + 1), ∫ x, A α m x := by
    intro α
    rw [sum_reindex J k₁ mstar hJ (fun k j => ∫ x, muR k x * A α (k + j) x)]
    refine Finset.sum_le_sum fun m _ => ?_
    have hite : ∀ j k, (if k + j = m then ∫ x, muR k x * A α (k + j) x else 0) =
        ∫ x, (if k + j = m then muR k x else 0) * A α m x := fun j k => by
      split_ifs with h
      · rw [h]
      · simp
    have hint : ∀ j k, Integrable fun x => (if k + j = m then muR k x else 0) * A α m x :=
      fun j k => by split_ifs; exacts [hμA α k m, by simp]
    simp_rw [hite]
    have hsum : ∑ j ∈ J, ∑ k ∈ Finset.range k₁,
        ∫ x, (if k + j = m then muR k x else 0) * A α m x =
        ∫ x, ∑ j ∈ J, ∑ k ∈ Finset.range k₁, (if k + j = m then muR k x else 0) * A α m x := by
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
      exact Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun k _ => hint j k).symm
    rw [hsum]
    refine integral_mono (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      hint j k) (hAi α m) fun x => ?_
    change ∑ j ∈ J, ∑ k ∈ Finset.range k₁, (if k + j = m then muR k x else 0) * A α m x ≤ A α m x
    simp_rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (hA0 α m x) (sum_ite_muR_le J k₁ m x)
  calc ∑ j ∈ J, ∑ k ∈ Finset.range k₁, |chT ker b₀ U N k (k + j)|
      ≤ ∑ j ∈ J, ∑ k ∈ Finset.range k₁, Zc * ∑ α, ∫ x, muR k x * A α (k + j) x :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
          hone k (k + j) (Finset.mem_range.1 hk)
            (by have := epsM_le_div16 (k := k) (hJ1 j hj); have := epsM_pos k; linarith)
            (hJ j hj k (Finset.mem_range.1 hk))
    _ = Zc * ∑ α, ∑ j ∈ J, ∑ k ∈ Finset.range k₁, ∫ x, muR k x * A α (k + j) x := by
        have hc : ∑ α, ∑ j ∈ J, ∑ k ∈ Finset.range k₁, ∫ x, muR k x * A α (k + j) x =
            ∑ j ∈ J, ∑ k ∈ Finset.range k₁, ∑ α, ∫ x, muR k x * A α (k + j) x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        rw [hc]
        simp_rw [Finset.mul_sum]
    _ ≤ Zc * ∑ α, ∑ m ∈ Finset.range N, ∫ x, A α m x := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => (hcomp α).trans ?_) hZ
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (by have := hS.lt; omega))
          fun m _ _ => integral_nonneg fun x => hA0 α m x
    _ ≤ Zc * ∑ α, cCar ker * ((∫ x, hessSq (U α) x) + finestRem ker N (U α)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ =>
          hcar.2 (hS.smooth α) (hS.csupp α) N) hZ
    _ = Zc * cCar ker * ∑ α, ((∫ x, hessSq (U α) x) + finestRem ker N (U α)) := by
        rw [← Finset.mul_sum, mul_assoc]

end ClampedCone.Plate
