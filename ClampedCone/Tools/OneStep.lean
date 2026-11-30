/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Piola
/-!
# One mollification step ([CC] Lemma 4.3)

The charge of one step as a covariance (`charge1_eq`, `abs_charge1_le`), its divergence form
tested against `C¹` functions (`integral_mul_charge1`, `abs_integral_mul_charge1_le`), and the
finite telescoping sum for the created charge (`charge_eq_sum`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

namespace Charge

/-- The coefficients of `½ cof X : Y` in the entries of `X`, `Y`. -/
def cofC (ι κ : Fin 2 × Fin 2) : ℝ :=
  if ι = (0, 0) ∧ κ = (1, 1) then 1 / 2 else
  if ι = (1, 1) ∧ κ = (0, 0) then 1 / 2 else
  if ι = (0, 1) ∧ κ = (1, 0) then -(1 / 2) else
  if ι = (1, 0) ∧ κ = (0, 1) then -(1 / 2) else 0

theorem sum_cofC (Y Z : Fin 2 × Fin 2 → ℝ) :
    ∑ ι, ∑ κ, cofC ι κ * (Y ι * Z κ) =
      (Y (0, 0) * Z (1, 1) + Y (1, 1) * Z (0, 0) - Y (0, 1) * Z (1, 0) -
        Y (1, 0) * Z (0, 1)) / 2 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, cofC]
  ring

theorem cofForm_eq_sum (u v : E2 → ℝ) (x : E2) :
    cofForm u v x = ∑ ι, ∑ κ, cofC ι κ * (hessF u ι x * hessF v κ x) := by
  rw [sum_cofC (fun ι => hessF u ι x) (fun κ => hessF v κ x)]
  rfl

/-- The coefficients of `p (cof X z)₀ + q (cof X z)₁` in the entries of `X`, `z`. -/
def dC (p q : ℝ) (ι : Fin 2 × Fin 2) (k : Fin 2) : ℝ :=
  if ι = (1, 1) ∧ k = 0 then p else
  if ι = (0, 1) ∧ k = 1 then -p else
  if ι = (0, 1) ∧ k = 0 then -q else
  if ι = (0, 0) ∧ k = 1 then q else 0

theorem sum_dC (p q : ℝ) (Y : Fin 2 × Fin 2 → ℝ) (Z : Fin 2 → ℝ) :
    ∑ ι, ∑ k, dC p q ι k * (Y ι * Z k) =
      p * (Y (1, 1) * Z 0 - Y (0, 1) * Z 1) + q * (-(Y (0, 1) * Z 0) + Y (0, 0) * Z 1) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, dC]
  ring

theorem abs_le_sqrt_mul_sqrt {s A B : ℝ} (hA : 0 ≤ A) (h : s ^ 2 ≤ A * B) :
    |s| ≤ √A * √B := by
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

theorem sum_sq_fin22 (Y : Fin 2 × Fin 2 → ℝ) :
    ∑ ι, Y ι ^ 2 = Y (0, 0) ^ 2 + Y (0, 1) ^ 2 + Y (1, 0) ^ 2 + Y (1, 1) ^ 2 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem abs_sum_cofC_le (Y Z : Fin 2 × Fin 2 → ℝ) :
    |∑ ι, ∑ κ, cofC ι κ * (Y ι * Z κ)| ≤ 1 / 2 * (√(∑ ι, Y ι ^ 2) * √(∑ κ, Z κ ^ 2)) := by
  rw [sum_cofC, sum_sq_fin22, sum_sq_fin22, abs_div, abs_two]
  have := abs_le_sqrt_mul_sqrt (s := Y (0, 0) * Z (1, 1) + Y (1, 1) * Z (0, 0) -
    Y (0, 1) * Z (1, 0) - Y (1, 0) * Z (0, 1))
    (A := Y (0, 0) ^ 2 + Y (0, 1) ^ 2 + Y (1, 0) ^ 2 + Y (1, 1) ^ 2)
    (B := Z (0, 0) ^ 2 + Z (0, 1) ^ 2 + Z (1, 0) ^ 2 + Z (1, 1) ^ 2) (by positivity) (by
      nlinarith [sq_nonneg (Y (0, 0) * Z (0, 0) - Y (1, 1) * Z (1, 1)),
        sq_nonneg (Y (0, 0) * Z (1, 0) + Y (0, 1) * Z (1, 1)),
        sq_nonneg (Y (0, 0) * Z (0, 1) + Y (1, 0) * Z (1, 1)),
        sq_nonneg (Y (1, 1) * Z (1, 0) + Y (0, 1) * Z (0, 0)),
        sq_nonneg (Y (1, 1) * Z (0, 1) + Y (1, 0) * Z (0, 0)),
        sq_nonneg (Y (0, 1) * Z (0, 1) - Y (1, 0) * Z (1, 0))])
  linarith

theorem abs_sum_dC_le {p q L : ℝ} (hL : 0 ≤ L) (hpq : p ^ 2 + q ^ 2 ≤ L ^ 2)
    (Y : Fin 2 × Fin 2 → ℝ) (Z : Fin 2 → ℝ) (hY : Y (0, 1) = Y (1, 0)) :
    |∑ ι, ∑ k, dC p q ι k * (Y ι * Z k)| ≤ L * (√(∑ ι, Y ι ^ 2) * √(∑ k, Z k ^ 2)) := by
  rw [sum_dC, sum_sq_fin22]
  have hZ : ∑ k, Z k ^ 2 = Z 0 ^ 2 + Z 1 ^ 2 := Fin.sum_univ_two _
  rw [hZ]
  set u := Y (1, 1) * Z 0 - Y (0, 1) * Z 1
  set v := -(Y (0, 1) * Z 0) + Y (0, 0) * Z 1
  set A := Y (0, 0) ^ 2 + Y (0, 1) ^ 2 + Y (1, 0) ^ 2 + Y (1, 1) ^ 2
  set B := Z 0 ^ 2 + Z 1 ^ 2
  have h1 : (p * u + q * v) ^ 2 ≤ (p ^ 2 + q ^ 2) * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (p * v - q * u)]
  have h2 : u ^ 2 + v ^ 2 ≤ A * B := by
    simp only [u, v, A, B]
    rw [← hY]
    nlinarith [sq_nonneg (Y (1, 1) * Z 1 + Y (0, 1) * Z 0),
      sq_nonneg (Y (0, 1) * Z 1 + Y (0, 0) * Z 0)]
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have h3 : (p * u + q * v) ^ 2 ≤ (L ^ 2 * A) * B := by
    have : (p ^ 2 + q ^ 2) * (u ^ 2 + v ^ 2) ≤ L ^ 2 * (A * B) :=
      mul_le_mul hpq h2 (by positivity) (by positivity)
    nlinarith
  have := abs_le_sqrt_mul_sqrt (by positivity) h3
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL] at this
  linarith

theorem hessF_mollStep (ker : Kernel) (n : ℕ) {G : E2 → ℝ} (hG : ContDiff ℝ 2 G)
    (ι : Fin 2 × Fin 2) : hessF (mollStep ker n G) ι = mollStep ker n (hessF G ι) :=
  pd_pd_mollStep ker n hG ι.1 ι.2

theorem continuous_hessF {G : E2 → ℝ} (hG : ContDiff ℝ 2 G) (ι : Fin 2 × Fin 2) :
    Continuous (hessF G ι) := continuous_pd_pd hG ι.1 ι.2

/-- [CC] Lemma 4.3(i), the identity: `Q'_n(G,H)(x) = -∫ ω_n(x-y) ½ cof(Y) : Y'`. -/
theorem charge1_eq (ker : Kernel) (n : ℕ) {G H : E2 → ℝ} (hG : ContDiff ℝ 2 G)
    (hH : ContDiff ℝ 2 H) (x : E2) :
    charge1 ker n G H x = -∫ y, ker.scaled n (x - y) * ∑ ι, ∑ κ, cofC ι κ *
      ((hessF G ι y - mollStep ker n (hessF G ι) x) *
        (hessF H κ y - mollStep ker n (hessF H κ) x)) := by
  have h := integral_cov_family (ker.continuous_scaled n) (ker.hasCompactSupport_scaled n)
    (ker.integral_scaled n) x (hessF G) (hessF H) (continuous_hessF hG) (continuous_hessF hH) cofC
  have e1 : charge1 ker n G H x = ∑ ι, ∑ κ, cofC ι κ *
      (mollStep ker n (hessF G ι) x * mollStep ker n (hessF H κ) x) -
      ∫ y, ker.scaled n (x - y) * ∑ ι, ∑ κ, cofC ι κ * (hessF G ι y * hessF H κ y) := by
    unfold charge1
    rw [cofForm_eq_sum, mollStep_eq]
    simp_rw [hessF_mollStep ker n hG, hessF_mollStep ker n hH, cofForm_eq_sum]
  rw [e1]
  unfold mollStep at *
  rw [h]
  ring

/-- [CC] Lemma 4.3(ii), pointwise: `∇Ψ(x) · W_n(G,H)(x)`, with
`W_n = cof D²G^{(n)} ∇H^{(n)} - ω_n * (cof D²G ∇H)`, is bounded by
`|∇Ψ(x)| (Var^ω_n D²G)^{1/2} (Var^ω_n ∇H)^{1/2}`. -/
theorem abs_W_le (ker : Kernel) (n : ℕ) {G H : E2 → ℝ} (hG : ContDiff ℝ 2 G)
    (hH : ContDiff ℝ 2 H) {p q L : ℝ} (hL : 0 ≤ L) (hpq : p ^ 2 + q ^ 2 ≤ L ^ 2) (x : E2) :
    |p * (cW0 (mollStep ker n G) (mollStep ker n H) x - mollStep ker n (cW0 G H) x) +
        q * (cW1 (mollStep ker n G) (mollStep ker n H) x - mollStep ker n (cW1 G H) x)| ≤
      L * (√(varW ker n (hessF G) x) * √(varW ker n (fun i : Fin 2 => pd i H) x)) := by
  have hH1 : ContDiff ℝ 1 H := hH.of_le (by norm_num)
  have cH : ∀ k : Fin 2, Continuous (pd k H) := fun k => continuous_pd_of_C1 hH1 k
  have h := integral_cov_family (ker.continuous_scaled n) (ker.hasCompactSupport_scaled n)
    (ker.integral_scaled n) x (hessF G) (fun k : Fin 2 => pd k H) (continuous_hessF hG) cH
    (dC p q)
  have cW0c : Continuous (cW0 G H) := continuous_cW0 hG hH1
  have cW1c : Continuous (cW1 G H) := continuous_cW1 hG hH1
  have e1 : p * (cW0 (mollStep ker n G) (mollStep ker n H) x - mollStep ker n (cW0 G H) x) +
      q * (cW1 (mollStep ker n G) (mollStep ker n H) x - mollStep ker n (cW1 G H) x) =
      ∑ ι, ∑ k, dC p q ι k * (mollStep ker n (hessF G ι) x * mollStep ker n (pd k H) x) -
      ∫ y, ker.scaled n (x - y) * ∑ ι, ∑ k, dC p q ι k * (hessF G ι y * pd k H y) := by
    have e2 : (∫ y, ker.scaled n (x - y) * ∑ ι, ∑ k, dC p q ι k * (hessF G ι y * pd k H y)) =
        mollStep ker n (fun y => p * cW0 G H y + q * cW1 G H y) x := by
      rw [mollStep_eq]
      congr 1; funext y
      rw [sum_dC (Y := fun ι => hessF G ι y) (Z := fun k => pd k H y)]; rfl
    rw [e2, mollStep_add ker n (f := fun y => p * cW0 G H y) (g := fun y => q * cW1 G H y)
      (continuous_const.mul cW0c) (continuous_const.mul cW1c),
      mollStep_const_mul ker n p (cW0 G H), mollStep_const_mul ker n q (cW1 G H),
      sum_dC (Y := fun ι => mollStep ker n (hessF G ι) x)
        (Z := fun k => mollStep ker n (pd k H) x)]
    simp only [← hessF_mollStep ker n hG, ← pd_mollStep ker n hH1]
    unfold cW0 cW1 hessF
    ring
  rw [e1]
  unfold mollStep at *
  rw [abs_sub_comm, ← h]
  have hs : hessF G (0, 1) = hessF G (1, 0) := pd_comm hG 0 1
  have := abs_integral_kernel_le (ker.continuous_scaled n) (ker.hasCompactSupport_scaled n)
    (ker.scaled_nonneg n) x
    (f := fun y => ∑ ι, ∑ k, dC p q ι k * ((hessF G ι y - conv (ker.scaled n) (hessF G ι) x) *
        (pd k H y - conv (ker.scaled n) (pd k H) x)))
    (Y := fun ι y => hessF G ι y - conv (ker.scaled n) (hessF G ι) x)
    (Z := fun k y => pd k H y - conv (ker.scaled n) (pd k H) x)
    (fun ι => (continuous_hessF hG ι).sub continuous_const)
    (fun k => (cH k).sub continuous_const) hL
    (fun y => abs_sum_dC_le hL hpq _ _ (by simp only [hs]))
  unfold varW mollStep
  exact this

theorem integrable_mul_of_cs {f g : E2 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : Integrable fun x => f x * g x :=
  (hf.mul hg).integrable_of_hasCompactSupport hgc.mul_left

/-- [CC] Lemma 4.3(ii), the divergence form tested against `Ψ ∈ C¹`:
`∫ Ψ Q'_n(G,H) = -½ ∫ ∇Ψ · W_n(G,H)`. -/
theorem integral_mul_charge1 (ker : Kernel) (n : ℕ) {G H : E2 → ℝ} (hG : ContDiff ℝ 2 G)
    (hGc : HasCompactSupport G) (hH : ContDiff ℝ 2 H) (hHc : HasCompactSupport H)
    {Ψ : E2 → ℝ} (hΨ : ContDiff ℝ 1 Ψ) :
    ∫ x, Ψ x * charge1 ker n G H x = -(1 / 2) * ∫ x,
      (pd 0 Ψ x * (cW0 (mollStep ker n G) (mollStep ker n H) x - mollStep ker n (cW0 G H) x) +
        pd 1 Ψ x * (cW1 (mollStep ker n G) (mollStep ker n H) x - mollStep ker n (cW1 G H) x)) := by
  set G' := mollStep ker n G
  set H' := mollStep ker n H
  have hG' : ContDiff ℝ 2 G' := (contDiff_mollStep ker n hG.continuous).of_le (by simp)
  have hH' : ContDiff ℝ 2 H' := (contDiff_mollStep ker n hH.continuous).of_le (by simp)
  have hG'c : HasCompactSupport G' := hasCompactSupport_mollStep ker n hGc
  have hH'c : HasCompactSupport H' := hasCompactSupport_mollStep ker n hHc
  have hH1 : ContDiff ℝ 1 H := hH.of_le (by norm_num)
  have hH'1 : ContDiff ℝ 1 H' := hH'.of_le (by norm_num)
  have cΨ := hΨ.continuous
  have cΨk : ∀ k, Continuous (pd k Ψ) := continuous_pd_of_C1 hΨ
  set Φ := mollStep ker n Ψ
  have hΦ : ContDiff ℝ 1 Φ := (contDiff_mollStep ker n cΨ).of_le (by simp)
  have hΦk : ∀ k, pd k Φ = mollStep ker n (pd k Ψ) := pd_mollStep ker n hΨ
  have cC := continuous_cofForm hG hH
  have cC' := continuous_cofForm hG' hH'
  have sC := hasCompactSupport_cofForm (u := G) hHc
  have sC' := hasCompactSupport_cofForm (u := G') hH'c
  have c0 := continuous_cW0 hG hH1
  have c1 := continuous_cW1 hG hH1
  have c0' := continuous_cW0 hG' hH'1
  have c1' := continuous_cW1 hG' hH'1
  have s0 := hasCompactSupport_cW0 (u := G) hHc
  have s1 := hasCompactSupport_cW1 (u := G) hHc
  have s0' := hasCompactSupport_cW0 (u := G') hH'c
  have s1' := hasCompactSupport_cW1 (u := G') hH'c
  have eA : ∫ x, Ψ x * charge1 ker n G H x =
      (∫ x, Ψ x * cofForm G' H' x) - ∫ x, Ψ x * mollStep ker n (cofForm G H) x := by
    unfold charge1
    simp_rw [mul_sub]
    exact integral_sub (integrable_mul_of_cs cΨ cC' sC')
      (integrable_mul_of_cs cΨ (continuous_mollStep ker n cC) (hasCompactSupport_mollStep ker n sC))
  have eB : ∫ x, Ψ x * cofForm G' H' x =
      -(1 / 2) * ∫ x, (pd 0 Ψ x * cW0 G' H' x + pd 1 Ψ x * cW1 G' H' x) := by
    have h := integral_mul_cofForm hΨ hG' hG'c hH' hH'c
    have e : ∫ x, Ψ x * (2 * cofForm G' H' x) = 2 * ∫ x, Ψ x * cofForm G' H' x := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    linarith
  have eC : ∫ x, Ψ x * mollStep ker n (cofForm G H) x = -(1 / 2) *
      ((∫ x, pd 0 Ψ x * mollStep ker n (cW0 G H) x) +
        ∫ x, pd 1 Ψ x * mollStep ker n (cW1 G H) x) := by
    rw [integral_mul_mollStep ker n cC sC cΨ, integral_mul_mollStep ker n c0 s0 (cΨk 0),
      integral_mul_mollStep ker n c1 s1 (cΨk 1)]
    have h := integral_mul_cofForm hΦ hG hGc hH hHc
    rw [hΦk 0, hΦk 1, integral_add
      (integrable_mul_of_cs (continuous_mollStep ker n (cΨk 0)) c0 s0)
      (integrable_mul_of_cs (continuous_mollStep ker n (cΨk 1)) c1 s1)] at h
    have e : ∫ x, Φ x * (2 * cofForm G H x) = 2 * ∫ x, Φ x * cofForm G H x := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    linarith
  have i01 : Integrable fun x => pd 0 Ψ x * cW0 G' H' x + pd 1 Ψ x * cW1 G' H' x :=
    (integrable_mul_of_cs (cΨk 0) c0' s0').add (integrable_mul_of_cs (cΨk 1) c1' s1')
  have j0 : Integrable fun x => pd 0 Ψ x * mollStep ker n (cW0 G H) x :=
    integrable_mul_of_cs (cΨk 0) (continuous_mollStep ker n c0)
        (hasCompactSupport_mollStep ker n s0)
  have j1 : Integrable fun x => pd 1 Ψ x * mollStep ker n (cW1 G H) x :=
    integrable_mul_of_cs (cΨk 1) (continuous_mollStep ker n c1)
        (hasCompactSupport_mollStep ker n s1)
  have i2 : Integrable fun x => pd 0 Ψ x * cW0 G' H' x + pd 1 Ψ x * cW1 G' H' x -
      pd 0 Ψ x * mollStep ker n (cW0 G H) x := i01.sub j0
  have eD : ∫ x, (pd 0 Ψ x * (cW0 G' H' x - mollStep ker n (cW0 G H) x) +
        pd 1 Ψ x * (cW1 G' H' x - mollStep ker n (cW1 G H) x)) =
      (∫ x, (pd 0 Ψ x * cW0 G' H' x + pd 1 Ψ x * cW1 G' H' x)) -
        (∫ x, pd 0 Ψ x * mollStep ker n (cW0 G H) x) -
        ∫ x, pd 1 Ψ x * mollStep ker n (cW1 G H) x := by
    rw [← integral_sub i01 j0, ← integral_sub i2 j1]
    congr 1; funext x; ring
  rw [eA, eB, eC, eD]
  ring

/-- [CC] Lemma 4.3(ii) for `L ≥ 0`. -/
theorem abs_integral_mul_charge1_le (ker : Kernel) (n : ℕ) {G H : E2 → ℝ}
    (hG : ContDiff ℝ 2 G) (hGc : HasCompactSupport G) (hH : ContDiff ℝ 2 H)
    (hHc : HasCompactSupport H) {Ψ : E2 → ℝ} (hΨ : ContDiff ℝ 1 Ψ) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x, pd 0 Ψ x ^ 2 + pd 1 Ψ x ^ 2 ≤ L ^ 2) :
    |∫ x, Ψ x * charge1 ker n G H x| ≤
      L / 2 * ∫ x, √(varW ker n (hessF G) x) * √(varW ker n (fun i : Fin 2 => pd i H) x) := by
  rw [integral_mul_charge1 ker n hG hGc hH hHc hΨ, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have cH : ∀ k : Fin 2, Continuous (pd k H) := fun k =>
    continuous_pd_of_C1 (hH.of_le (by norm_num)) k
  have v1 := continuous_varW ker n (continuous_hessF hG)
  have v2 := continuous_varW ker n cH
  have w1 := hasCompactSupport_varW ker n (continuous_hessF hG)
    (fun ι => hasCompactSupport_pd_pd hGc ι.1 ι.2)
  have w2 := hasCompactSupport_varW ker n cH (fun k => hasCompactSupport_pd hHc k)
  have hint : Integrable fun x =>
      L * (√(varW ker n (hessF G) x) * √(varW ker n (fun i : Fin 2 => pd i H) x)) := by
    refine ((v1.sqrt.mul v2.sqrt).const_smul L).integrable_of_hasCompactSupport ?_
    have h1 : HasCompactSupport fun x => √(varW ker n (hessF G) x) :=
      w1.comp_left (g := Real.sqrt) Real.sqrt_zero
    exact (HasCompactSupport.mul_right (f' := fun x => √(varW ker n (fun i : Fin 2 => pd i H) x))
      h1).mul_left
  calc 1 / 2 * |∫ x, (pd 0 Ψ x * (cW0 (mollStep ker n G) (mollStep ker n H) x -
          mollStep ker n (cW0 G H) x) + pd 1 Ψ x * (cW1 (mollStep ker n G) (mollStep ker n H) x -
          mollStep ker n (cW1 G H) x))|
      ≤ 1 / 2 * ∫ x, |pd 0 Ψ x * (cW0 (mollStep ker n G) (mollStep ker n H) x -
          mollStep ker n (cW0 G H) x) + pd 1 Ψ x * (cW1 (mollStep ker n G) (mollStep ker n H) x -
          mollStep ker n (cW1 G H) x)| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
    _ ≤ 1 / 2 * ∫ x, L * (√(varW ker n (hessF G) x) *
          √(varW ker n (fun i : Fin 2 => pd i H) x)) := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Eventually.of_forall fun x => abs_nonneg _) hint
          (Eventually.of_forall fun x => abs_W_le ker n hG hH hL0 (hL x) x)) (by norm_num)
    _ = _ := by rw [integral_const_mul]; ring

theorem contDiff_two_Pm (ker : Kernel) (k N : ℕ) {F : E2 → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (Pm ker k N F) := by
  rcases lt_or_ge k N with h | h
  · exact (contDiff_Pm ker h hF.continuous).of_le (by simp)
  · rw [Pm_of_le ker h]; exact hF

theorem hessDet_eq_cofForm (u : E2 → ℝ) : hessDet u = cofForm u u := by
  funext x; unfold hessDet cofForm; ring

theorem continuous_charge1 (ker : Kernel) (n : ℕ) {G H : E2 → ℝ} (hG : ContDiff ℝ 2 G)
    (hH : ContDiff ℝ 2 H) : Continuous (charge1 ker n G H) := by
  unfold charge1
  exact (continuous_cofForm ((contDiff_mollStep ker n hG.continuous).of_le (by simp))
    ((contDiff_mollStep ker n hH.continuous).of_le (by simp))).sub
    (continuous_mollStep ker n (continuous_cofForm hG hH))

theorem hasCompactSupport_charge1 (ker : Kernel) (n : ℕ) {G H : E2 → ℝ}
    (hHc : HasCompactSupport H) : HasCompactSupport (charge1 ker n G H) := by
  unfold charge1
  exact (hasCompactSupport_cofForm (hasCompactSupport_mollStep ker n hHc)).sub
    (hasCompactSupport_mollStep ker n (hasCompactSupport_cofForm hHc))

theorem charge_eq_sum_aux (ker : Kernel) {F : E2 → ℝ} (hF : ContDiff ℝ 2 F) (N : ℕ) :
    ∀ d m : ℕ, m + d = N → charge ker m N F = fun x => ∑ n ∈ Finset.Ico m N,
      Pm ker m n (charge1 ker n (Pm ker (n + 1) N F) (Pm ker (n + 1) N F)) x := by
  intro d
  induction d with
  | zero =>
    intro m hm
    simp only [add_zero] at hm
    subst hm
    funext x
    simp [charge, Pm_of_le ker le_rfl]
  | succ d ih =>
    intro m hm
    have hmN : m < N := by omega
    have IH := ih (m + 1) (by omega)
    funext x
    set F1 := Pm ker (m + 1) N F
    have hF1 : ContDiff ℝ 2 F1 := contDiff_two_Pm ker _ _ hF
    have cQ : Continuous (charge ker (m + 1) N F) :=
      (continuous_hessDet hF1).sub (continuous_Pm ker _ _ (continuous_hessDet hF))
    have e1 : hessDet (Pm ker m N F) x = charge1 ker m F1 F1 x +
        mollStep ker m (charge ker (m + 1) N F) x + Pm ker m N (hessDet F) x := by
      have e2 : charge ker (m + 1) N F = fun y => hessDet F1 y - Pm ker (m + 1) N (hessDet F) y :=
        rfl
      rw [Pm_of_lt ker hmN, hessDet_eq_cofForm, e2,
        mollStep_sub ker m (continuous_hessDet hF1) (continuous_Pm ker _ _ (continuous_hessDet hF)),
        ← Pm_of_lt ker hmN (hessDet F)]
      unfold charge1
      rw [hessDet_eq_cofForm]
      ring
    have e3 : mollStep ker m (charge ker (m + 1) N F) x = ∑ n ∈ Finset.Ico (m + 1) N,
        Pm ker m n (charge1 ker n (Pm ker (n + 1) N F) (Pm ker (n + 1) N F)) x := by
      rw [IH, mollStep_sum ker m _ (fun n => continuous_Pm ker _ _ (continuous_charge1 ker n
        (contDiff_two_Pm ker _ _ hF) (contDiff_two_Pm ker _ _ hF)))]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Pm_of_lt ker (by simp at hn; omega : m < n)]
    unfold charge
    rw [e1, e3, Finset.sum_eq_sum_Ico_succ_bot hmN, Pm_of_le ker le_rfl]
    ring

end Charge

open Charge

/-- [CC] Lemma 4.3(i): the charge of one step is a covariance,
`|Q'_n(G,H)| ≤ ½ (Var^ω_n D²G)^{1/2} (Var^ω_n D²H)^{1/2}`. -/
theorem abs_charge1_le (ker : Kernel) (n : ℕ) {G H : E2 → ℝ} (hG : ContDiff ℝ 2 G)
    (hH : ContDiff ℝ 2 H) (x : E2) :
    |charge1 ker n G H x| ≤ √(varW ker n (hessF G) x) * √(varW ker n (hessF H) x) / 2 := by
  rw [charge1_eq ker n hG hH, abs_neg]
  have := abs_integral_kernel_le (ker.continuous_scaled n) (ker.hasCompactSupport_scaled n)
    (ker.scaled_nonneg n) x
    (f := fun y => ∑ ι, ∑ κ, cofC ι κ * ((hessF G ι y - mollStep ker n (hessF G ι) x) *
        (hessF H κ y - mollStep ker n (hessF H κ) x)))
    (Y := fun ι y => hessF G ι y - mollStep ker n (hessF G ι) x)
    (Z := fun κ y => hessF H κ y - mollStep ker n (hessF H κ) x)
    (fun ι => (continuous_hessF hG ι).sub continuous_const)
    (fun κ => (continuous_hessF hH κ).sub continuous_const) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun y => abs_sum_cofC_le _ _)
  unfold varW
  linarith

/-- [CC] Lemma 4.3(iii), finite version (exact telescoping):
`Q_m(F) = Σ_{m ≤ n < N} P_{[m,n)} Q'_n(F_{n+1}, F_{n+1})`, `F_n = P_{[n,N)} F`. -/
theorem charge_eq_sum (ker : Kernel) {m N : ℕ} (hmN : m ≤ N) {F : E2 → ℝ} (hF : ContDiff ℝ 2 F)
    (_hFc : HasCompactSupport F) :
    charge ker m N F = fun x => ∑ n ∈ Finset.Ico m N,
      Pm ker m n (charge1 ker n (Pm ker (n + 1) N F) (Pm ker (n + 1) N F)) x :=
  charge_eq_sum_aux ker hF N (N - m) m (by omega)

end ClampedCone
