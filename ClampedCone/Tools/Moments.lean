/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.MomentsBalls
import ClampedCone.Tools.MomentsSums
/-!
# Second moments of the local variance ([CC] Lemma 4.6)

`second_moments`: [CC] Lemma 4.6 for `u ∈ C²_c`, with `M̃²` written `Mt`. The statement involves
no mollification; the proof uses the bands `Du_{ℓ+1} - Du_ℓ` of `u_ℓ = P_{[ℓ,N)} u` (kernel
`stdKernel`) with the finest index `N = m_* + 2`, so that
`Du = Du_{m-a} + Σ_{m-a ≤ ℓ < N} (Du_{ℓ+1} - Du_ℓ)` exactly (`u_N = u`). Scales are
`0 ≤ m ≤ m_*`, so `a ≤ m` (`Moments.sq_le_of_bands` covers the case that the right choice of `a`
would exceed `m`, by the term `4^{-m} ∫ Var^B_m(Du) ≲ 4^{-m} ε_m² ‖D²u‖²`).
The finest band `ℓ = N - 1` is not controlled by a defect; it only occurs as a fine band
(`ℓ > m`), and `‖Du - Du_{N-1}‖² ≤ ε_{N-1}²/4 ‖D²u‖²` (`setIntegral_sq_Pm_sub_le`) suffices:
its contribution is `≤ Σ_{m ≤ m_*} 2^{m-N+1} ‖D²u‖² ≤ 2 ‖D²u‖²`. No limit `N → ∞` is needed.

* Step 1: weighted convexity (`Moments.varB_add_sum_le`), low band by [CC] Lemma 4.1
  (`hess_cov_le_varB`) and the Lipschitz bound (`Moments.varB_le_lip`);
* Step 2: the choice of `a` (`Moments.sq_le_of_bands`);
* Step 3: integration (`Moments.integral_momB_le`, `Moments.integral_sqB_le`: integrated Poincaré
  on balls) and the defects (`defect_bounds`, `sum_defect_le`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

namespace Moments

section Bands

variable {d : ℕ} {N : ℕ} {u : Fin d → E2 → ℝ}

/-- `u_ℓ = P_{[ℓ,N)} u` (kernel `stdKernel`). -/
def uL (N : ℕ) (u : Fin d → E2 → ℝ) (ℓ : ℕ) : Fin d → E2 → ℝ := PmF stdKernel ℓ N u

/-- The band `Du_{ℓ+1} - Du_ℓ`. -/
def band (N : ℕ) (u : Fin d → E2 → ℝ) (ℓ : ℕ) : Fin 2 × Fin d → E2 → ℝ :=
  fun ι y => gradF (uL N u (ℓ + 1)) ι y - gradF (uL N u ℓ) ι y

theorem uL_self : uL N u N = u := by
  funext α; simp only [uL, PmF]; rw [Pm_of_le stdKernel le_rfl]

theorem uL_apply (ℓ : ℕ) (α : Fin d) : uL N u ℓ α = Pm stdKernel ℓ N (u α) := rfl

/-- Telescoping: `Du = Du_j + Σ_{j ≤ ℓ < N} (Du_{ℓ+1} - Du_ℓ)`. -/
theorem gradF_telescope {j : ℕ} (hj : j ≤ N) :
    gradF u = fun ι y => gradF (uL N u j) ι y + ∑ ℓ ∈ Finset.Ico j N, band N u ℓ ι y := by
  funext ι y
  simp only [band]
  rw [Finset.sum_Ico_sub (fun ℓ => gradF (uL N u ℓ) ι y) hj, uL_self]
  ring

/-- `Σ_ι |∇(Du)_ι|² = Σ_α |D²u_α|²`. -/
theorem sum_gsq_gradF (F : Fin d → E2 → ℝ) (x : E2) :
    ∑ ι, gsq (gradF F ι) x = ∑ α, hessSq (F α) x := by
  simp only [gsq, gradF, hessSq, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by ring

variable (hu : ∀ α, ContDiff ℝ 2 (u α)) (huc : ∀ α, HasCompactSupport (u α))
include hu

theorem contDiff_uL (ℓ : ℕ) (α : Fin d) : ContDiff ℝ 2 (uL N u ℓ α) := by
  by_cases h : ℓ < N
  · exact (contDiff_Pm stdKernel h (hu α).continuous).of_le (by norm_cast)
  · rw [uL_apply, Pm_of_le stdKernel (not_lt.1 h)]; exact hu α

theorem contDiff_gradF_uL (ℓ : ℕ) (ι : Fin 2 × Fin d) : ContDiff ℝ 1 (gradF (uL N u ℓ) ι) :=
  contDiff_one_pd (contDiff_uL hu ℓ ι.2) ι.1

theorem contDiff_band (ℓ : ℕ) (ι : Fin 2 × Fin d) : ContDiff ℝ 1 (band N u ℓ ι) :=
  (contDiff_gradF_uL hu (ℓ + 1) ι).sub (contDiff_gradF_uL hu ℓ ι)

/-- `Σ_k |∇(Du_{ℓ+1} - Du_ℓ)_{k,α}|² = |D²u_{ℓ+1,α} - D²u_{ℓ,α}|²`. -/
theorem sum_gsq_band (ℓ : ℕ) (α : Fin d) (x : E2) :
    ∑ k : Fin 2, gsq (band N u ℓ (k, α)) x = ∑ ι : Fin 2 × Fin 2,
      (hessF (Pm stdKernel (ℓ + 1) N (u α)) ι x - hessF (Pm stdKernel ℓ N (u α)) ι x) ^ 2 := by
  have hp : ∀ (j k : Fin 2), pd j (band N u ℓ (k, α)) x =
      pd j (pd k (Pm stdKernel (ℓ + 1) N (u α))) x - pd j (pd k (Pm stdKernel ℓ N (u α))) x :=
    fun j k => pd_sub ((contDiff_gradF_uL hu (ℓ + 1) (k, α)).differentiable one_ne_zero)
      ((contDiff_gradF_uL hu ℓ (k, α)).differentiable one_ne_zero) j x
  simp only [gsq, hp, hessF, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

omit hu in
theorem sum_gsq_gradF_uL_eq (j : ℕ) (z : E2) :
    ∑ ι, gsq (gradF (uL N u j) ι) z =
      ∑ i : Fin 2, ∑ k : Fin 2, ∑ α, pd i (pd k (Pm stdKernel j N (u α))) z ^ 2 := by
  simp only [gsq, gradF, uL_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by ring

include huc

omit hu in
theorem hasCompactSupport_gradF_uL (ℓ : ℕ) (ι : Fin 2 × Fin d) :
    HasCompactSupport (gradF (uL N u ℓ) ι) :=
  hasCompactSupport_pd (hasCompactSupport_Pm stdKernel ℓ N (huc ι.2)) ι.1

omit hu in
theorem hasCompactSupport_band (ℓ : ℕ) (ι : Fin 2 × Fin d) : HasCompactSupport (band N u ℓ ι) :=
  (hasCompactSupport_gradF_uL huc (ℓ + 1) ι).sub (hasCompactSupport_gradF_uL huc ℓ ι)

end Bands

section Pointwise

variable {d : ℕ} {u : Fin d → E2 → ℝ}

/-- The band part `S_a` of [CC] (4.2), with the variances of the bands replaced by their
majorants: second moments about the center (coarse bands `m - a ≤ ℓ ≤ m`) and mean squares
(fine bands `m < ℓ < N`). -/
def Sb (N : ℕ) (u : Fin d → E2 → ℝ) (m a : ℕ) (x : E2) : ℝ :=
  ∑ ℓ ∈ Finset.Ico (m - a) (m + 1), momB m (band N u ℓ) x / wt m a ℓ +
    ∑ ℓ ∈ Finset.Ico (m + 1) N, sqB m (band N u ℓ) x / wt m a ℓ

theorem Sb_nonneg (N : ℕ) (u : Fin d → E2 → ℝ) (m a : ℕ) (x : E2) : 0 ≤ Sb N u m a x :=
  add_nonneg (Finset.sum_nonneg fun ℓ _ => div_nonneg (momB_nonneg _ _ _) (wt_pos m a ℓ).le)
    (Finset.sum_nonneg fun ℓ _ => div_nonneg (sqB_nonneg _ _ _) (wt_pos m a ℓ).le)

variable (hu : ∀ α, ContDiff ℝ 2 (u α))
include hu

/-- Steps 1 and 2 of [CC] Lemma 4.6, pointwise:
`Var^B_m(Du)² ≤ C M̃² (4^{-m} momB_m(Du) + Σ_{a ≤ m} 4^{-a} S_a)`. -/
theorem varB_sq_le {c₁ : ℝ}
    (hamp : ∀ {j N : ℕ}, j < N → ∀ x : E2, epsM j ^ 2 *
      (∑ i : Fin 2, ∑ k : Fin 2, ∑ α, pd i (pd k (Pm stdKernel j N (u α))) x ^ 2) ≤
        c₁ ^ 2 * varB j (gradF u) x)
    {Mt : ℝ} {N m : ℕ} (hmN : m < N) (h1 : ∀ j ≤ m, ∀ x, varB j (gradF u) x ≤ Mt) (x : E2) :
    varB m (gradF u) x ^ 2 ≤ 8 * (2 * (c₁ ^ 2 / 2) + 1) * Mt *
      ((1 / 4) ^ m * momB m (gradF u) x +
        ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a * Sb N u m a x) := by
  have hcont : ∀ ι, Continuous (gradF u ι) := fun ι =>
    (contDiff_one_pd (hu ι.2) ι.1).continuous
  refine sq_le_of_bands (by positivity) (varB_nonneg m (gradF u) x) (h1 m le_rfl x)
    (varB_le_momB m hcont x) (fun a => Sb_nonneg N u m a x) ?_
  intro a ha
  rw [gradF_telescope (N := N) (show m - a ≤ N by omega)]
  refine (varB_add_sum_le m (fun ι => (contDiff_gradF_uL hu _ ι).continuous)
    (Finset.Ico (m - a) N) (fun ℓ ι => (contDiff_band hu ℓ ι).continuous)
    (by norm_num : (0 : ℝ) < 1 / 2) (fun ℓ _ => wt_pos m a ℓ)
    (by linarith [sum_wt_le ha N]) x).trans ?_
  apply add_le_add
  · -- the low band `Du_{m-a}`, by Lemma 4.1
    have hε := epsM_pos (m - a)
    have hL : ∀ z, ∑ ι, gsq (gradF (uL N u (m - a)) ι) z ≤
        c₁ ^ 2 * Mt / epsM (m - a) ^ 2 := fun z => by
      rw [le_div_iff₀ (by positivity), sum_gsq_gradF_uL_eq, mul_comm]
      exact (hamp (by omega) z).trans
        (mul_le_mul_of_nonneg_left (h1 (m - a) (by omega) z) (sq_nonneg _))
    have hlip := varB_le_lip m (fun ι => contDiff_gradF_uL hu (m - a) ι) hL x
    have he : epsM m = epsM (m - a) * (1 / 2) ^ a := by
      unfold epsM; rw [← pow_add, Nat.sub_add_cancel ha]
    have hq : (1 / 4 : ℝ) ^ a = ((1 / 2) ^ a) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc varB m (gradF (uL N u (m - a))) x / (1 / 2)
        ≤ (epsM m / 2) ^ 2 * (c₁ ^ 2 * Mt / epsM (m - a) ^ 2) / (1 / 2) :=
          div_le_div_of_nonneg_right hlip (by norm_num)
      _ = c₁ ^ 2 / 2 * (1 / 4) ^ a * Mt := by
          rw [he, hq]; field_simp
  · -- the bands
    rw [← Finset.sum_Ico_consecutive _ (show m - a ≤ m + 1 by omega) (show m + 1 ≤ N by omega)]
    apply add_le_add
    · exact Finset.sum_le_sum fun ℓ _ => div_le_div_of_nonneg_right
        (varB_le_momB m (fun ι => (contDiff_band hu ℓ ι).continuous) x) (wt_pos m a ℓ).le
    · exact Finset.sum_le_sum fun ℓ _ => div_le_div_of_nonneg_right
        (varB_le_sqB m (fun ι => (contDiff_band hu ℓ ι).continuous) x) (wt_pos m a ℓ).le

end Pointwise

section Integrated

/-- `f` is integrable with `∫ f ≤ b`. -/
def IntLe (f : E2 → ℝ) (b : ℝ) : Prop := Integrable f ∧ ∫ x, f x ≤ b

theorem IntLe.add {f g : E2 → ℝ} {b c : ℝ} (hf : IntLe f b) (hg : IntLe g c) :
    IntLe (fun x => f x + g x) (b + c) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1]; exact add_le_add hf.2 hg.2⟩

theorem IntLe.const_mul {f : E2 → ℝ} {b : ℝ} (hf : IntLe f b) {c : ℝ} (hc : 0 ≤ c) :
    IntLe (fun x => c * f x) (c * b) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hf.2 hc⟩

theorem IntLe.div_const {f : E2 → ℝ} {b : ℝ} (hf : IntLe f b) {c : ℝ} (hc : 0 < c) :
    IntLe (fun x => f x / c) (b / c) :=
  ⟨hf.1.div_const c, by rw [integral_div]; exact div_le_div_of_nonneg_right hf.2 hc.le⟩

theorem IntLe.sum {κ : Type*} (s : Finset κ) {f : κ → E2 → ℝ} {b : κ → ℝ}
    (h : ∀ k ∈ s, IntLe (f k) (b k)) : IntLe (fun x => ∑ k ∈ s, f k x) (∑ k ∈ s, b k) :=
  ⟨integrable_finsetSum s fun k hk => (h k hk).1, by
    rw [integral_finsetSum s fun k hk => (h k hk).1]
    exact Finset.sum_le_sum fun k hk => (h k hk).2⟩

variable {d : ℕ}

/-- `‖D(Du_{ℓ+1} - Du_ℓ)‖²`. -/
def bandB (N : ℕ) (u : Fin d → E2 → ℝ) (ℓ : ℕ) : ℝ := ∫ x, ∑ ι, gsq (band N u ℓ ι) x

/-- `‖Du_{ℓ+1} - Du_ℓ‖²`. -/
def bandG (N : ℕ) (u : Fin d → E2 → ℝ) (ℓ : ℕ) : ℝ := ∫ x, ∑ ι, band N u ℓ ι x ^ 2

/-- `‖D²u‖²`, written as `‖D(Du)‖²`. -/
def bendH (u : Fin d → E2 → ℝ) : ℝ := ∫ x, ∑ ι, gsq (gradF u ι) x

variable {u : Fin d → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α))
  (huc : ∀ α, HasCompactSupport (u α))
include hu huc

/-- Step 3 of [CC] Lemma 4.6 for one scale: integration of the pointwise bound. -/
theorem integral_varB_sq_le {c₁ : ℝ}
    (hamp : ∀ {j N : ℕ}, j < N → ∀ x : E2, epsM j ^ 2 *
      (∑ i : Fin 2, ∑ k : Fin 2, ∑ α, pd i (pd k (Pm stdKernel j N (u α))) x ^ 2) ≤
        c₁ ^ 2 * varB j (gradF u) x)
    {Mt : ℝ} (hMt : 0 ≤ Mt) {N m : ℕ} (hmN : m < N)
    (h1 : ∀ j ≤ m, ∀ x, varB j (gradF u) x ≤ Mt) :
    ∫ x, varB m (gradF u) x ^ 2 ≤ 8 * (2 * (c₁ ^ 2 / 2) + 1) * Mt *
      ((1 / 4) ^ m * ((epsM m / 2) ^ 2 * bendH u) +
        ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), (epsM m / 2) ^ 2 * bandB N u ℓ / wt m a ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N, bandG N u ℓ / wt m a ℓ)) := by
  have hR : IntLe (fun x => 8 * (2 * (c₁ ^ 2 / 2) + 1) * Mt *
      ((1 / 4) ^ m * momB m (gradF u) x +
        ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a * Sb N u m a x))
      (8 * (2 * (c₁ ^ 2 / 2) + 1) * Mt *
        ((1 / 4) ^ m * ((epsM m / 2) ^ 2 * bendH u) +
          ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a *
            (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), (epsM m / 2) ^ 2 * bandB N u ℓ / wt m a ℓ +
              ∑ ℓ ∈ Finset.Ico (m + 1) N, bandG N u ℓ / wt m a ℓ))) := by
    refine IntLe.const_mul ?_ (by positivity)
    refine IntLe.add (IntLe.const_mul ?_ (by positivity))
      (IntLe.sum _ fun a _ => IntLe.const_mul ?_ (by positivity))
    · exact integral_momB_le m (fun ι => contDiff_one_pd (hu ι.2) ι.1)
        (fun ι => hasCompactSupport_pd (huc ι.2) ι.1)
    · exact IntLe.add (IntLe.sum _ fun ℓ _ => IntLe.div_const
        (integral_momB_le m (contDiff_band hu ℓ) (hasCompactSupport_band huc ℓ))
          (wt_pos m a ℓ))
        (IntLe.sum _ fun ℓ _ => IntLe.div_const
          (integral_sqB_le m (fun ι => (contDiff_band hu ℓ ι).continuous)
            (hasCompactSupport_band huc ℓ)) (wt_pos m a ℓ))
  exact (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hR.1
    (ae_of_all _ (varB_sq_le hu hamp hmN h1))).trans hR.2

end Integrated

section Defects

variable {d : ℕ}

/-- `D_j = Σ_α δ_j(u_α)`. -/
def Dsum (N : ℕ) (u : Fin d → E2 → ℝ) (j : ℕ) : ℝ := ∑ α, defect stdKernel j N (u α)

theorem integrable_sq_of {g : E2 → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable fun x => g x ^ 2 := by
  have hc : HasCompactSupport fun x => g x ^ 2 := hgc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  exact (hg.pow 2).integrable_of_hasCompactSupport hc

theorem bandB_nonneg (N : ℕ) (u : Fin d → E2 → ℝ) (ℓ : ℕ) : 0 ≤ bandB N u ℓ :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => gsq_nonneg _ _

theorem bandG_nonneg (N : ℕ) (u : Fin d → E2 → ℝ) (ℓ : ℕ) : 0 ≤ bandG N u ℓ :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem bendH_eq (u : Fin d → E2 → ℝ) : bendH u = ∫ x, ∑ α, hessSq (u α) x := by
  unfold bendH; congr 1; funext x; exact sum_gsq_gradF u x

/-- `4^ℓ ε_ℓ² = 1`. -/
theorem four_pow_mul_epsM_sq (ℓ : ℕ) : (4 : ℝ) ^ ℓ * epsM ℓ ^ 2 = 1 := by
  unfold epsM
  rw [← pow_mul, mul_comm ℓ 2, pow_mul, ← mul_pow]; norm_num

/-- The factors of one scale, after multiplication by `ε_m⁻²`. -/
theorem scale_bracket (N m : ℕ) (B G : ℕ → ℝ) (H : ℝ) :
    (1 / epsM m) ^ 2 * ((1 / 4) ^ m * ((epsM m / 2) ^ 2 * H) +
        ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), (epsM m / 2) ^ 2 * B ℓ / wt m a ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N, G ℓ / wt m a ℓ)) =
      (1 / 4) ^ m * H / 4 + ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * B ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N, 4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ)) := by
  have hε := epsM_pos m
  have e2 : ∀ a ℓ, ℓ ∈ Finset.Ico (m - a) (m + 1) →
      (1 / epsM m) ^ 2 * ((epsM m / 2) ^ 2 * B ℓ / wt m a ℓ) = ((a : ℝ) + 1) * B ℓ := by
    intro a ℓ hℓ
    rw [Finset.mem_Ico] at hℓ
    have : wt m a ℓ = 1 / (4 * ((a : ℝ) + 1)) := by
      unfold wt; simp only [show ℓ ≤ m by omega, ↓reduceIte]
    rw [this]; field_simp; ring
  have e3 : ∀ a ℓ, ℓ ∈ Finset.Ico (m + 1) N → (1 / epsM m) ^ 2 * (G ℓ / wt m a ℓ) =
      4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * G ℓ) := by
    intro a ℓ hℓ
    rw [Finset.mem_Ico] at hℓ
    have : wt m a ℓ = (1 / 2) ^ (ℓ - m) / 4 := by
      unfold wt; simp only [show ¬ (ℓ ≤ m) by omega, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = m + k := ⟨ℓ - m, by omega⟩
    rw [this, Nat.add_sub_cancel_left]
    unfold epsM
    have h4 : (4 : ℝ) ^ (m + k) = (2 ^ m) ^ 2 * (2 ^ k) ^ 2 := by
      rw [pow_add, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm k 2, pow_mul, pow_mul]
      norm_num
    rw [h4]
    simp only [one_div, inv_pow]
    field_simp
  rw [mul_add, Finset.mul_sum]
  congr 1
  · field_simp; ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 2
    · exact Finset.sum_congr rfl fun ℓ hℓ => e2 a ℓ hℓ
    · exact Finset.sum_congr rfl fun ℓ hℓ => e3 a ℓ hℓ

variable {N : ℕ} {u : Fin d → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α))
  (huc : ∀ α, HasCompactSupport (u α))
include hu huc

theorem bandB_eq (ℓ : ℕ) : bandB N u ℓ = ∑ α, ∫ x, ∑ ι : Fin 2 × Fin 2,
    (hessF (Pm stdKernel (ℓ + 1) N (u α)) ι x - hessF (Pm stdKernel ℓ N (u α)) ι x) ^ 2 := by
  unfold bandB
  have hI : ∀ ι, Integrable (gsq (band N u ℓ ι)) := fun ι =>
    integrable_gsq (contDiff_band hu ℓ ι) (hasCompactSupport_band huc ℓ ι)
  rw [integral_finsetSum _ fun ι _ => hI ι, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← integral_finsetSum _ fun k _ => hI (k, α)]
  congr 1; funext x; exact sum_gsq_band hu ℓ α x

theorem bandG_eq (ℓ : ℕ) : bandG N u ℓ = ∑ α, ∫ x, ∑ k : Fin 2,
    (pd k (Pm stdKernel (ℓ + 1) N (u α)) x - pd k (Pm stdKernel ℓ N (u α)) x) ^ 2 := by
  unfold bandG
  have hI : ∀ ι, Integrable fun x => band N u ℓ ι x ^ 2 := fun ι =>
    integrable_sq_of (contDiff_band hu ℓ ι).continuous (hasCompactSupport_band huc ℓ ι)
  rw [integral_finsetSum _ fun ι _ => hI ι, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← integral_finsetSum _ fun k _ => hI (k, α)]
  rfl

/-- The coarse bands: `‖D²u_{ℓ+1} - D²u_ℓ‖² ≤ C_F D_{ℓ+1}` ([CC] Lemma 4.4(iii)). -/
theorem bandB_le {CF : ℝ} (hdef : ∀ {F : E2 → ℝ}, ContDiff ℝ 2 F → HasCompactSupport F →
      ∀ {m N : ℕ}, m + 1 < N → ∫ x, ∑ ι, (hessF (Pm stdKernel (m + 1) N F) ι x -
        hessF (Pm stdKernel m N F) ι x) ^ 2 ≤ CF * defect stdKernel (m + 1) N F)
    {ℓ : ℕ} (hℓ : ℓ + 1 < N) : bandB N u ℓ ≤ CF * Dsum N u (ℓ + 1) := by
  rw [bandB_eq hu huc, Dsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => hdef (hu α) (huc α) hℓ

/-- The fine bands: `‖Du_{ℓ+1} - Du_ℓ‖² ≤ C_F ε_ℓ² D_{ℓ+1}` ([CC] Lemma 4.4(iv)). -/
theorem bandG_le {CF : ℝ} (hdef : ∀ {F : E2 → ℝ}, ContDiff ℝ 2 F → HasCompactSupport F →
      ∀ {m N : ℕ}, m + 1 < N → ∫ x, ∑ i : Fin 2, (pd i (Pm stdKernel (m + 1) N F) x -
        pd i (Pm stdKernel m N F) x) ^ 2 ≤ CF * epsM m ^ 2 * defect stdKernel (m + 1) N F)
    {ℓ : ℕ} (hℓ : ℓ + 1 < N) : bandG N u ℓ ≤ CF * epsM ℓ ^ 2 * Dsum N u (ℓ + 1) := by
  rw [bandG_eq hu huc, Dsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => hdef (hu α) (huc α) hℓ

/-- The finest band: `‖Du - Du_{N-1}‖² ≤ ε_{N-1}²/4 ‖D²u‖²` ([CC] Lemma 4.2(ii) with `Ω_m`). -/
theorem bandG_last (hN : 0 < N) : bandG N u (N - 1) ≤ epsM (N - 1) ^ 2 / 4 * bendH u := by
  have hI : ∀ ι, Integrable fun x => band N u (N - 1) ι x ^ 2 := fun ι =>
    integrable_sq_of (contDiff_band hu (N - 1) ι).continuous (hasCompactSupport_band huc _ ι)
  have hIg : ∀ ι, Integrable (gsq (gradF u ι)) := fun ι =>
    integrable_gsq (contDiff_one_pd (hu ι.2) ι.1) (hasCompactSupport_pd (huc ι.2) ι.1)
  have hthick : thickening (epsM (N - 1) / 2) (univ : Set E2) = univ :=
    eq_univ_of_univ_subset (self_subset_thickening (epsM_half_pos _) _)
  have hι : ∀ ι, ∫ x, band N u (N - 1) ι x ^ 2 ≤
      epsM (N - 1) ^ 2 / 4 * ∫ x, gsq (gradF u ι) x := fun ι => by
    have e : ∀ x, band N u (N - 1) ι x =
        gradF u ι x - Pm stdKernel (N - 1) N (gradF u ι) x := fun x => by
      simp only [band, Nat.sub_add_cancel hN, uL_self]
      simp only [gradF, uL_apply]
      rw [pd_Pm stdKernel (N - 1) N ((hu ι.2).of_le (by norm_num)) ι.1]
    have h := setIntegral_sq_Pm_sub_le stdKernel (N - 1) N (φ := gradF u ι)
      (contDiff_one_pd (hu ι.2) ι.1) (hasCompactSupport_pd (huc ι.2) ι.1) MeasurableSet.univ
    rw [hthick, setIntegral_univ, setIntegral_univ] at h
    calc ∫ x, band N u (N - 1) ι x ^ 2
        = ∫ x, (Pm stdKernel (N - 1) N (gradF u ι) x - gradF u ι x) ^ 2 :=
          integral_congr_ae (ae_of_all _ fun x => by simp only [e]; ring)
      _ ≤ _ := h
  unfold bandG bendH
  rw [integral_finsetSum _ fun ι _ => hI ι, integral_finsetSum _ fun ι _ => hIg ι,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun ι _ => hι ι

/-- `Σ_{ℓ < n} D_{ℓ+1} ≤ ‖D²u‖²` for `n < N` ([CC] Lemma 4.4(i)). -/
theorem sum_Dsum_le {n : ℕ} (hn : n + 1 ≤ N) :
    ∑ ℓ ∈ Finset.range n, Dsum N u (ℓ + 1) ≤ ∫ x, ∑ α, hessSq (u α) x := by
  have hIh : ∀ α, Integrable (hessSq (u α)) := fun α => by
    have e : hessSq (u α) = fun x => ∑ j : Fin 2, gsq (pd j (u α)) x := by
      funext x; simp only [hessSq, gsq, Fin.sum_univ_two]; ring
    rw [e]
    exact integrable_finsetSum _ fun j _ =>
      integrable_gsq (contDiff_one_pd (hu α) j) (hasCompactSupport_pd (huc α) j)
  calc ∑ ℓ ∈ Finset.range n, Dsum N u (ℓ + 1)
      = ∑ α, ∑ ℓ ∈ Finset.range n, defect stdKernel (ℓ + 1) N (u α) := by
        unfold Dsum; rw [Finset.sum_comm]
    _ ≤ ∑ α, ∫ x, hessSq (u α) x := Finset.sum_le_sum fun α _ => by
        calc ∑ ℓ ∈ Finset.range n, defect stdKernel (ℓ + 1) N (u α)
            = ∑ j ∈ Finset.Ico 1 (n + 1), defect stdKernel j N (u α) := by
              rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
              exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
          _ ≤ ∑ j ∈ Finset.Ico 1 N, defect stdKernel j N (u α) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hn)
                fun j _ _ => defect_nonneg stdKernel j N (hu α) (huc α)
          _ ≤ _ := sum_defect_le stdKernel 1 N (hu α) (huc α)
    _ = ∫ x, ∑ α, hessSq (u α) x := (integral_finsetSum _ fun α _ => hIh α).symm

end Defects

end Moments

/-- [CC] Lemma 4.6: if `⨍_{B_{ε_m/2}(x)} |Du|² ≤ M̃²` for all `x` and `m ≤ m_*`, then
`Var^B_m(Du) ≤ M̃²` and `Σ_{m ≤ m_*} ε_m⁻² ∫ (Var^B_m Du)² ≤ C M̃² ‖D²u‖²`. -/
theorem second_moments : ∃ C, 0 ≤ C ∧ ∀ {d : ℕ} (u : Fin d → E2 → ℝ),
    (∀ α, ContDiff ℝ 2 (u α)) → (∀ α, HasCompactSupport (u α)) → ∀ (mstar : ℕ) (Mt : ℝ),
    (∀ m ≤ mstar, ∀ x, ⨍ y in ball x (epsM m / 2), ∑ ι, gradF u ι y ^ 2 ≤ Mt) →
    (∀ m ≤ mstar, ∀ x, varB m (gradF u) x ≤ Mt) ∧
    ∑ m ∈ Finset.range (mstar + 1), (1 / epsM m) ^ 2 * ∫ x, varB m (gradF u) x ^ 2 ≤
      C * Mt * ∫ x, ∑ α, hessSq (u α) x := by
  obtain ⟨c₁, Cc, -, -, hamp⟩ := hess_cov_le_varB stdKernel
  obtain ⟨CF, hCF, hdef⟩ := defect_bounds stdKernel
  refine ⟨8 * (2 * (c₁ ^ 2 / 2) + 1) * (2 + 10 * CF), by positivity, ?_⟩
  intro d u hu huc mstar Mt hM
  have hcont : ∀ ι, Continuous (gradF u ι) := fun ι =>
    (contDiff_one_pd (hu ι.2) ι.1).continuous
  -- the first claim: the variance is at most the mean square
  have h1 : ∀ m ≤ mstar, ∀ x, varB m (gradF u) x ≤ Mt := fun m hm x =>
    (Moments.varB_le_sqB m hcont x).trans (hM m hm x)
  refine ⟨h1, ?_⟩
  have hMt : 0 ≤ Mt := (Moments.varB_nonneg 0 (gradF u) 0).trans (h1 0 (Nat.zero_le _) 0)
  have hamp' : ∀ {j N : ℕ}, j < N → ∀ x : E2, epsM j ^ 2 *
      (∑ i : Fin 2, ∑ k : Fin 2, ∑ α, pd i (pd k (Pm stdKernel j N (u α))) x ^ 2) ≤
        c₁ ^ 2 * varB j (gradF u) x := fun hj x =>
    (hamp u (fun α => (hu α).of_le (by norm_num)) hj x).1
  -- the finest index
  set N := mstar + 2 with hN
  set K := 8 * (2 * (c₁ ^ 2 / 2) + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  set H := ∫ x, ∑ α, hessSq (u α) x with hHdef
  have hH0 : 0 ≤ H := integral_nonneg fun x => Finset.sum_nonneg fun α _ => hessSq_nonneg _ _
  have hH : Moments.bendH u = H := Moments.bendH_eq u
  -- one scale
  have hscale : ∀ m ∈ Finset.range (mstar + 1),
      (1 / epsM m) ^ 2 * ∫ x, varB m (gradF u) x ^ 2 ≤ K * Mt *
        ((1 / 4) ^ m * H / 4 + ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * Moments.bandB N u ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N,
              4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * Moments.bandG N u ℓ))) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hI := Moments.integral_varB_sq_le hu huc hamp' hMt (N := N) (m := m) (by omega)
      (fun j hj x => h1 j (by omega) x)
    rw [← hH, ← Moments.scale_bracket]
    calc (1 / epsM m) ^ 2 * ∫ x, varB m (gradF u) x ^ 2
        ≤ (1 / epsM m) ^ 2 * (K * Mt * _) := mul_le_mul_of_nonneg_left hI (by positivity)
      _ = _ := by ring
  -- the sums of the band norms
  have hB : ∑ ℓ ∈ Finset.range (mstar + 1), Moments.bandB N u ℓ ≤ CF * H := by
    calc ∑ ℓ ∈ Finset.range (mstar + 1), Moments.bandB N u ℓ
        ≤ ∑ ℓ ∈ Finset.range (mstar + 1), CF * Moments.Dsum N u (ℓ + 1) :=
          Finset.sum_le_sum fun ℓ hℓ => Moments.bandB_le hu huc
            (fun hF hFc _ _ hmN => (hdef hF hFc).2.1 hmN)
            (by rw [Finset.mem_range] at hℓ; omega)
      _ = CF * ∑ ℓ ∈ Finset.range (mstar + 1), Moments.Dsum N u (ℓ + 1) := by
          rw [Finset.mul_sum]
      _ ≤ CF * H := mul_le_mul_of_nonneg_left (Moments.sum_Dsum_le hu huc (by omega)) hCF
  have hG : ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * Moments.bandG N u ℓ ≤ CF * H + H / 4 := by
    rw [hN, Finset.sum_range_succ]
    apply add_le_add
    · calc ∑ ℓ ∈ Finset.range (mstar + 1), (4 : ℝ) ^ ℓ * Moments.bandG (mstar + 2) u ℓ
          ≤ ∑ ℓ ∈ Finset.range (mstar + 1), CF * Moments.Dsum (mstar + 2) u (ℓ + 1) :=
            Finset.sum_le_sum fun ℓ hℓ => by
              have := Moments.bandG_le hu huc (N := mstar + 2)
                (fun hF hFc _ _ hmN => (hdef hF hFc).2.2 hmN)
                (by rw [Finset.mem_range] at hℓ; omega : ℓ + 1 < mstar + 2)
              calc (4 : ℝ) ^ ℓ * Moments.bandG (mstar + 2) u ℓ
                  ≤ (4 : ℝ) ^ ℓ * (CF * epsM ℓ ^ 2 * Moments.Dsum (mstar + 2) u (ℓ + 1)) :=
                    mul_le_mul_of_nonneg_left this (by positivity)
                _ = CF * Moments.Dsum (mstar + 2) u (ℓ + 1) * ((4 : ℝ) ^ ℓ * epsM ℓ ^ 2) := by
                    ring
                _ = _ := by rw [Moments.four_pow_mul_epsM_sq, mul_one]
        _ = CF * ∑ ℓ ∈ Finset.range (mstar + 1), Moments.Dsum (mstar + 2) u (ℓ + 1) := by
            rw [Finset.mul_sum]
        _ ≤ CF * H := mul_le_mul_of_nonneg_left (Moments.sum_Dsum_le hu huc (by omega)) hCF
    · have := Moments.bandG_last hu huc (N := mstar + 2) (by omega)
      rw [show mstar + 2 - 1 = mstar + 1 by omega, hH] at this
      calc (4 : ℝ) ^ (mstar + 1) * Moments.bandG (mstar + 2) u (mstar + 1)
          ≤ (4 : ℝ) ^ (mstar + 1) * (epsM (mstar + 1) ^ 2 / 4 * H) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (4 : ℝ) ^ (mstar + 1) * epsM (mstar + 1) ^ 2 * H / 4 := by ring
        _ = H / 4 := by rw [Moments.four_pow_mul_epsM_sq, one_mul]
  -- the sum over the scales
  calc ∑ m ∈ Finset.range (mstar + 1), (1 / epsM m) ^ 2 * ∫ x, varB m (gradF u) x ^ 2
      ≤ ∑ m ∈ Finset.range (mstar + 1), K * Mt *
        ((1 / 4) ^ m * H / 4 + ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * Moments.bandB N u ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N,
              4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * Moments.bandG N u ℓ))) :=
        Finset.sum_le_sum hscale
    _ = K * Mt * ∑ m ∈ Finset.range (mstar + 1),
        ((1 / 4) ^ m * H / 4 + ∑ a ∈ Finset.range (m + 1), (1 / 4) ^ a *
          (∑ ℓ ∈ Finset.Ico (m - a) (m + 1), ((a : ℝ) + 1) * Moments.bandB N u ℓ +
            ∑ ℓ ∈ Finset.Ico (m + 1) N,
              4 * ((4 : ℝ) ^ ℓ * (1 / 2) ^ (ℓ - m) * Moments.bandG N u ℓ))) := by
        rw [Finset.mul_sum]
    _ ≤ K * Mt * (H / 3 + 4 * ∑ ℓ ∈ Finset.range (mstar + 1), Moments.bandB N u ℓ +
          16 / 3 * ∑ ℓ ∈ Finset.range N, (4 : ℝ) ^ ℓ * Moments.bandG N u ℓ) :=
        mul_le_mul_of_nonneg_left (Moments.sum_scales_le _ _ (Moments.bandB_nonneg N u)
          (Moments.bandG_nonneg N u) hH0) (mul_nonneg hK0 hMt)
    _ ≤ K * Mt * ((2 + 10 * CF) * H) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK0 hMt)
        have := mul_nonneg hCF hH0
        nlinarith
    _ = K * (2 + 10 * CF) * Mt * H := by ring

end ClampedCone
