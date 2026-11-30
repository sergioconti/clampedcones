/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.GaussTools
/-!
# The distance to `O(2,3)` ([CC] §7.2, Step 1)

`P ∈ E6` is a `3 × 2` matrix with columns `P (a, ·)`; `O(2,3) = {PᵀP = Id}` (`O23`). With
`d = dist(P, O(2,3))` (`dO`): `|P|² ≤ 4 + 2d²` (`normSq_le_dO`, as in (U2)) and
`|PᵀP - Id| ≤ 3d(3 + d)` entrywise (`abs_gm_sub_le`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- The metric `PᵀP`. -/
def gm (P : E6) (a b : Fin 2) : ℝ := ∑ α : Fin 3, P (a, α) * P (b, α)

/-- `O(2,3) = {P : PᵀP = Id}`. -/
def O23 : Set E6 := {P | ∀ a b, gm P a b = kron a b}

/-- `dist(P, O(2,3))`. -/
def dO (P : E6) : ℝ := infDist P O23

theorem gmet_eq_gm (U : Fin 3 → E2 → ℝ) (a b : Fin 2) (x : E2) :
    gmet U a b x = gm (gradU U x) a b := by
  simp only [gmet, gm, gradU_apply]

theorem dO_nonneg (P : E6) : 0 ≤ dO P := infDist_nonneg

theorem continuous_coord (ι : Idx) : Continuous fun P : E6 => P ι := by
  have := (EuclideanSpace.proj (𝕜 := ℝ) ι).continuous
  simpa using this

theorem continuous_gm (a b : Fin 2) : Continuous fun P : E6 => gm P a b :=
  continuous_finsetSum _ fun α _ => (continuous_coord (a, α)).mul (continuous_coord (b, α))

theorem continuous_dO : Continuous dO := continuous_infDist_pt _

theorem isClosed_O23 : IsClosed O23 := by
  have : O23 = ⋂ a, ⋂ b, {P : E6 | gm P a b = kron a b} := by
    ext P; simp [O23]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_eq (continuous_gm a b) continuous_const

/-- The standard embedding `e₁, e₂`. -/
def R0 : E6 := WithLp.toLp 2 fun ι => if (ι.1 : ℕ) = (ι.2 : ℕ) then 1 else 0

theorem R0_mem : R0 ∈ O23 := fun a b => by
  fin_cases a <;> fin_cases b <;> simp [gm, R0, kron, Fin.sum_univ_three]

theorem O23_nonempty : O23.Nonempty := ⟨R0, R0_mem⟩

theorem normSq_eq_sum (P : E6) : ‖P‖ ^ 2 = ∑ a : Fin 2, gm P a a := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [gm, Real.norm_eq_abs, sq_abs]; simp only [sq]

theorem norm_of_mem {R : E6} (hR : R ∈ O23) : ‖R‖ = √2 := by
  have h : ‖R‖ ^ 2 = 2 := by
    rw [normSq_eq_sum, Fin.sum_univ_two, hR 0 0, hR 1 1]; simp [kron]; norm_num
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem dO_eq_dist (P : E6) : ∃ R ∈ O23, dO P = dist P R :=
  isClosed_O23.exists_infDist_eq_dist O23_nonempty P

theorem dO_eq_zero {P : E6} (hP : P ∈ O23) : dO P = 0 := infDist_zero_of_mem hP

theorem norm_le_dO (P : E6) : ‖P‖ ≤ √2 + dO P := by
  obtain ⟨R, hR, hd⟩ := dO_eq_dist P
  have := norm_sub_norm_le P R
  rw [hd, dist_eq_norm]; rw [norm_of_mem hR] at this; linarith

/-- `|P|² ≤ 4 + 2 dist²(P, O(2,3))`. -/
theorem normSq_le_dO (P : E6) : ‖P‖ ^ 2 ≤ 4 + 2 * dO P ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg P) (norm_le_dO P) 2
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (√2 - dO P)]

theorem sqrt_two_lt_three_halves : √2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `|(PᵀP)_{ab} - δ_{ab}| ≤ 3 d (3 + d)`. -/
theorem abs_gm_sub_le (P : E6) (a b : Fin 2) : |gm P a b - kron a b| ≤ 3 * dO P * (3 + dO P) := by
  obtain ⟨R, hR, hd⟩ := dO_eq_dist P
  set e := dO P
  have he : ‖P - R‖ = e := by rw [hd, dist_eq_norm]
  have hP : ‖P‖ ≤ √2 + e := norm_le_dO P
  have hRn : ‖R‖ = √2 := norm_of_mem hR
  have hs := sqrt_two_lt_three_halves
  have hc : ∀ ι, |P ι - R ι| ≤ e := fun ι => by
    rw [← he]; simpa using PiLp.norm_apply_le (P - R) ι
  have hPc : ∀ ι, |P ι| ≤ √2 + e := fun ι =>
    (show |P ι| ≤ ‖P‖ by simpa using PiLp.norm_apply_le P ι).trans hP
  have hRc : ∀ ι, |R ι| ≤ √2 := fun ι =>
    (show |R ι| ≤ ‖R‖ by simpa using PiLp.norm_apply_le R ι).trans hRn.le
  have e0 : 0 ≤ e := dO_nonneg P
  rw [← hR a b]
  have hsum : gm P a b - gm R a b =
      ∑ α : Fin 3, ((P (a, α) - R (a, α)) * P (b, α) + R (a, α) * (P (b, α) - R (b, α))) := by
    simp only [gm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ α : Fin 3, |(P (a, α) - R (a, α)) * P (b, α) + R (a, α) * (P (b, α) - R (b, α))|
      ≤ e * (3 + e) := fun α => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hc (a, α)) (hPc (b, α)) (abs_nonneg _) e0
    have h2 := mul_le_mul (hRc (a, α)) (hc (b, α)) (abs_nonneg _) (Real.sqrt_nonneg 2)
    nlinarith
  calc _ ≤ ∑ _α : Fin 3, e * (3 + e) := Finset.sum_le_sum fun α _ => hterm α
    _ = _ := by simp; ring

end ClampedCone
