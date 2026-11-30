/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Sobolev.Density9
import Sobolev.GagliardoNirenberg

/-!
# Density argument ([CC] §2.3), part 10: Theorem 3.1 for Sobolev competitors

The nonlinear term `½ ∇f ⊗ ∇f` of the strain is controlled in `L⁴`, by the embedding
`W^{1,2}(ℝ²) ⊂ L⁴(ℝ²)` ([CC] §2.3):
- `memLp_four_grad`: for `f ∈ W^{2,2}_loc(ℝ²)`, `∇f ∈ L⁴_loc`; the Gagliardo–Nirenberg
  (Ladyzhenskaya) inequality of `rigidity` (`Sobolev.GagliardoNirenberg`, `d = 2`, `p = r = 2`,
  `q = 4`, `θ = 1/2`) applied to the cut-off `η ∂ᵢf ∈ W^{1,2}(ℝ²)`;
- `fvk_tendsto_E4`: `∂ᵢ(ρₙ ⋆ f) → ∂ᵢf` in `L⁴(B₂)`;
- `fvk_young_pt4`, `fvk_young_integral4`: with `e = ∇(ρₙ ⋆ f) - ∇f`,
  `pᵢpⱼ - qᵢqⱼ = eᵢeⱼ + eᵢqⱼ + qᵢeⱼ` and `eᵢ²qⱼ² ≤ eᵢ⁴/(2δ) + δqⱼ⁴/2`, `δ = ε²`; the term
  `δ (1 + 1/ε) ∫_{B₂} |∇f|⁴ ≤ 2ε ∫_{B₂} |∇f|⁴` disappears as `ε → 0`;
- `fvk_lower_bound_sobolev_aux`: the theorem, from the `C²` theorem
  (`fvk_lower_bound_of_not_isFlat`); `glue_rescale_fvk` is applied with the slope of the
  smooth `ρₙ ⋆ f` on `B_{1+ε}` (finite, but not uniform in `n`), and its slope bound for the glued
  map is not used.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone.Density

open DeGiorgi Sobolev

/-- `W^{2,2}_loc(ℝ²)`: the weak gradient lies in `L⁴_loc` (Gagliardo–Nirenberg, `d = 2`,
`p = r = 2`, `q = 4`, `θ = 1/2`, from `rigidity`, applied to a cut-off of `∂ᵢf`). -/
theorem memLp_four_grad {f : E2 → ℝ} {Gf : Fin 2 → E2 → ℝ} {Hf : Fin 2 → Fin 2 → E2 → ℝ}
    (hess_f : HasWeakHessian Gf Hf f univ)
    (hloc : ∀ K : Set E2, IsCompact K → MemLp f 2 (volume.restrict K) ∧
      (∀ i, MemLp (Gf i) 2 (volume.restrict K)) ∧ ∀ i j, MemLp (Hf i j) 2 (volume.restrict K))
    (i : Fin 2) {K : Set E2} (hK : IsCompact K) : MemLp (Gf i) 4 (volume.restrict K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E2)
  let χ : ContDiffBump (0 : E2) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  set η : E2 → ℝ := ⇑χ
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := χ.contDiff
  have hηc : HasCompactSupport η := χ.hasCompactSupport
  have hKb : ∀ x ∈ K, x ∈ ball (0 : E2) (|R| + 1) := fun x hx => by
    have := hR hx
    rw [mem_closedBall] at this; rw [mem_ball]; linarith [le_abs_self R]
  have hη1 : ∀ x ∈ ball (0 : E2) (|R| + 1), η =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  obtain ⟨h1, h2, h3, h4⟩ := hess_f.mul_smooth_compactSupport (p := 2) (by norm_num) hloc hη hηc
  set u : E2 → ℝ := fun x => η x * Gf i x + pdC i η x * f x
  set Gv : E2 → E2 := fun x => WithLp.toLp 2 (fun j => η x * Hf i j x + pdC j η x * Gf i x +
    (pdC i η x * Gf j x + pdC j (pdC i η) x * f x))
  have hGv : HasWeakGrad Gv u univ := fun j => by
    simpa [Gv, u] using h1.2 i j
  have hGvL : MemLp Gv (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    exact MemLp.of_eval_piLp fun j => by simpa [Gv] using h4 i j
  have huL : MemLp u (ENNReal.ofReal 2) volume := by rw [ENNReal.ofReal_ofNat]; exact h3 i
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_gagliardoNirenberg_of_hasWeakGrad (d := 2) le_rfl
    (p := 2) (q := 4) (r := 2) (θ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hb := hC u Gv hGv hGvL huL huL
  have hlt : eLpNorm u 4 volume < ⊤ := by
    have e4 : ((4 : ℝ≥0∞)) = ENNReal.ofReal 4 := by norm_num
    rw [e4]
    refine hb.trans_lt ?_
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_) ?_
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) huL.eLpNorm_lt_top.ne
    · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hGvL.eLpNorm_lt_top.ne
  have hu4 : MemLp u 4 volume := hlt
  refine (hu4.restrict K).ae_eq ?_
  refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
  have hev := hη1 x (hKb x hx)
  have hd : pdC i η x = 0 := by
    rw [pdC_apply, hev.fderiv_eq]; simp
  simp only [u, hd, hev.eq_of_nhds, zero_mul, add_zero, one_mul]


/-- `∫ f⁴ = ‖f‖₄⁴`. -/
theorem lintegral_ofReal_pow_four_eq {f : E2 → ℝ} {μ : Measure E2}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 4) ∂μ = eLpNorm f 4 μ ^ 4 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  have e : ∀ x, ‖f x‖ₑ ^ (ENNReal.toReal 4) = ENNReal.ofReal (f x ^ 4) := fun x => by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    have : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast, pow_abs, abs_of_nonneg (by positivity)]
  simp_rw [e]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- If `‖fₙ‖_{L⁴(μ)} → 0`, then `∫ fₙ⁴ dμ → 0`. -/
theorem tendsto_lintegral_four {f : ℕ → E2 → ℝ} {μ : Measure E2}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : Tendsto (fun n => eLpNorm (f n) 4 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f n x ^ 4) ∂μ) atTop (𝓝 0) := by
  simp_rw [lintegral_ofReal_pow_four_eq (hf _)]
  have := (ENNReal.continuous_pow 4).tendsto 0 |>.comp h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  exact this

theorem sq_add5_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d),
    sq_nonneg (c - e), sq_nonneg (d - e)]

theorem sq_mul_sq_le {a b δ : ℝ} (hδ : 0 < δ) :
    a ^ 2 * b ^ 2 ≤ a ^ 4 / (2 * δ) + δ * b ^ 4 / 2 := by
  have e : a ^ 4 / (2 * δ) + δ * b ^ 4 / 2 - a ^ 2 * b ^ 2 = (a ^ 2 - δ * b ^ 2) ^ 2 / (2 * δ) := by
    field_simp; ring
  have : 0 ≤ (a ^ 2 - δ * b ^ 2) ^ 2 / (2 * δ) := by positivity
  linarith

/-- Pointwise estimate for the approximation of the FvK energy, without a slope bound:
with `e = p - q`, `p_i p_j - q_i q_j = e_i e_j + e_i q_j + q_i e_j` and
`e_i² q_j² ≤ e_i⁴/(2δ) + δ q_j⁴/2`. -/
theorem fvk_young_pt4 {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (h : ℝ) (A B : Fin 2 → Fin 2 → ℝ)
    (p q : Fin 2 → ℝ) (a b : Fin 2 → Fin 2 → ℝ) :
    (∑ i, ∑ j, ((A i j + A j i) / 2 + p i * p j / 2) ^ 2) + h ^ 2 * ∑ i, ∑ j, a i j ^ 2 ≤
      (1 + ε) * ((∑ i, ∑ j, ((B i j + B j i) / 2 + q i * q j / 2) ^ 2) +
        h ^ 2 * ∑ i, ∑ j, b i j ^ 2) +
      (1 + 1 / ε) * (1 + h ^ 2) * (15 + 5 / δ) *
        ((∑ i, ∑ j, (A i j - B i j) ^ 2) + (∑ i, (p i - q i) ^ 4) +
          ∑ i, ∑ j, (a i j - b i j) ^ 2) +
      5 * (1 + 1 / ε) * δ * ∑ i, q i ^ 4 := by
  set T := ∑ i, ∑ j, (A i j - B i j) ^ 2 with hT
  set E4 := ∑ i, (p i - q i) ^ 4 with hE4
  set Q4 := ∑ i, q i ^ 4 with hQ4
  set Hd := ∑ i, ∑ j, (a i j - b i j) ^ 2 with hHd
  have hT1 : ∀ i j, (A i j - B i j) ^ 2 ≤ T := fun i j =>
    single_le_sum2 (g := fun i j => (A i j - B i j) ^ 2) (fun _ _ => sq_nonneg _) i j
  have hE1 : ∀ i, (p i - q i) ^ 4 ≤ E4 := fun i =>
    Finset.single_le_sum (f := fun i => (p i - q i) ^ 4) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  have hQ1 : ∀ i, q i ^ 4 ≤ Q4 := fun i =>
    Finset.single_le_sum (f := fun i => q i ^ 4) (fun _ _ => by positivity) (Finset.mem_univ i)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE0 : 0 ≤ E4 := Finset.sum_nonneg fun _ _ => by positivity
  have hQ0 : 0 ≤ Q4 := Finset.sum_nonneg fun _ _ => by positivity
  have hH0 : 0 ≤ Hd := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set R := (5 / 4) * (2 * T + E4 + E4 / δ + δ * Q4) with hR
  have entry : ∀ i j, ((A i j + A j i) / 2 + p i * p j / 2) ^ 2 ≤
      (1 + ε) * ((B i j + B j i) / 2 + q i * q j / 2) ^ 2 + (1 + 1 / ε) * R := fun i j => by
    refine (young hε _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    set d1 := A i j - B i j
    set d2 := A j i - B j i
    set e1 := p i - q i
    set e2 := p j - q j
    have e : (A i j + A j i) / 2 + p i * p j / 2 - ((B i j + B j i) / 2 + q i * q j / 2) =
        d1 / 2 + d2 / 2 + e1 * e2 / 2 + e1 * q j / 2 + q i * e2 / 2 := by
      simp only [d1, d2, e1, e2]; ring
    rw [e]
    refine (sq_add5_le _ _ _ _ _).trans ?_
    have k1 : d1 ^ 2 ≤ T := hT1 i j
    have k2 : d2 ^ 2 ≤ T := hT1 j i
    have k3 : e1 ^ 2 * e2 ^ 2 ≤ E4 := by
      have a1 : e1 ^ 4 ≤ E4 := hE1 i
      have a2 : e2 ^ 4 ≤ E4 := hE1 j
      nlinarith [sq_nonneg (e1 ^ 2 - e2 ^ 2)]
    have k4 : e1 ^ 2 * q j ^ 2 ≤ E4 / (2 * δ) + δ * Q4 / 2 := by
      refine (sq_mul_sq_le hδ).trans ?_
      have := hE1 i; have := hQ1 j
      have : e1 ^ 4 / (2 * δ) ≤ E4 / (2 * δ) := div_le_div_of_nonneg_right (hE1 i) (by positivity)
      nlinarith
    have k5 : e2 ^ 2 * q i ^ 2 ≤ E4 / (2 * δ) + δ * Q4 / 2 := by
      refine (sq_mul_sq_le hδ).trans ?_
      have : e2 ^ 4 / (2 * δ) ≤ E4 / (2 * δ) := div_le_div_of_nonneg_right (hE1 j) (by positivity)
      have := hQ1 i
      nlinarith
    have e' : 5 * ((d1 / 2) ^ 2 + (d2 / 2) ^ 2 + (e1 * e2 / 2) ^ 2 + (e1 * q j / 2) ^ 2 +
        (q i * e2 / 2) ^ 2) = (5 / 4) * (d1 ^ 2 + d2 ^ 2 + e1 ^ 2 * e2 ^ 2 + e1 ^ 2 * q j ^ 2 +
          e2 ^ 2 * q i ^ 2) := by ring
    rw [e', hR]
    have : E4 / (2 * δ) + E4 / (2 * δ) = E4 / δ := by field_simp; ring
    nlinarith
  have hsum : (∑ i, ∑ j, ((A i j + A j i) / 2 + p i * p j / 2) ^ 2) ≤
      ∑ i, ∑ j, ((1 + ε) * ((B i j + B j i) / 2 + q i * q j / 2) ^ 2 + (1 + 1 / ε) * R) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entry i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have h2 : ∑ i, ∑ j, a i j ^ 2 ≤ ∑ i, ∑ j,
      ((1 + ε) * b i j ^ 2 + (1 + 1 / ε) * (a i j - b i j) ^ 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => young hε _ _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  set k := 1 + 1 / ε with hkdef
  set u := 1 / δ with hudef
  have hk : 0 ≤ k := by positivity
  have hh : 0 ≤ h ^ 2 := sq_nonneg h
  have hu : 0 ≤ u := by positivity
  have k1 : h ^ 2 * ∑ i, ∑ j, a i j ^ 2 ≤
      (1 + ε) * (h ^ 2 * ∑ i, ∑ j, b i j ^ 2) + k * (h ^ 2 * Hd) := by
    have := mul_le_mul_of_nonneg_left h2 hh
    have e : h ^ 2 * ((1 + ε) * ∑ i, ∑ j, b i j ^ 2 + k * Hd) =
        (1 + ε) * (h ^ 2 * ∑ i, ∑ j, b i j ^ 2) + k * (h ^ 2 * Hd) := by ring
    linarith
  have h4R : 2 * (2 * (k * R)) = k * (10 * T + 5 * E4 + 5 * (E4 * u)) + 5 * k * δ * Q4 := by
    rw [hR, hudef]; field_simp; ring
  have hfin : k * (10 * T + 5 * E4 + 5 * (E4 * u)) + k * (h ^ 2 * Hd) ≤
      k * (1 + h ^ 2) * (15 + 5 / δ) * (T + E4 + Hd) := by
    have e5 : (5 : ℝ) / δ = 5 * u := by rw [hudef]; ring
    rw [e5]
    have key : k * (1 + h ^ 2) * (15 + 5 * u) * (T + E4 + Hd) -
        (k * (10 * T + 5 * E4 + 5 * (E4 * u)) + k * (h ^ 2 * Hd)) =
        k * (5 + 15 * h ^ 2 + 5 * u * h ^ 2 + 5 * u) * T +
        k * (10 + 15 * h ^ 2 + 5 * u * h ^ 2) * E4 +
          k * (15 + 14 * h ^ 2 + 5 * u + 5 * u * h ^ 2) * Hd := by
      ring
    have : 0 ≤ k * (5 + 15 * h ^ 2 + 5 * u * h ^ 2 + 5 * u) * T +
        k * (10 + 15 * h ^ 2 + 5 * u * h ^ 2) * E4 +
          k * (15 + 14 * h ^ 2 + 5 * u + 5 * u * h ^ 2) * Hd := by positivity
    linarith
  have e1 : (1 + ε) * ((∑ i, ∑ j, ((B i j + B j i) / 2 + q i * q j / 2) ^ 2) +
      h ^ 2 * ∑ i, ∑ j, b i j ^ 2) =
      (1 + ε) * (∑ i, ∑ j, ((B i j + B j i) / 2 + q i * q j / 2) ^ 2) +
      (1 + ε) * (h ^ 2 * ∑ i, ∑ j, b i j ^ 2) := by ring
  rw [e1]
  linarith

/-- The integrated form of `fvk_young_pt4`: the FvK energy of a `C²` pair on `B_{1+ε}` is at most
`(1+ε)` times the energy of `(Gw, Gf, Hf)`, plus `c` times the `L²` distances and the `L⁴`
distance of the gradients on `B₂`, plus `c₀ ∫_{B₂} |Gf|⁴`, `c₀ = 5(1 + 1/ε) δ`. -/
theorem fvk_young_integral4 {wn : Fin 2 → E2 → ℝ} {fn : E2 → ℝ}
    (hwn : ∀ j, ContDiff ℝ 1 (wn j)) (hfn : ContDiff ℝ 2 fn) {Gw : Fin 2 → Fin 2 → E2 → ℝ}
    {Gf : Fin 2 → E2 → ℝ} {Hf : Fin 2 → Fin 2 → E2 → ℝ}
    (hGw : ∀ i j, AEMeasurable (Gw i j) (volume.restrict (closedBall (0 : E2) 2)))
    (hGf : ∀ i, AEMeasurable (Gf i) (volume.restrict (closedBall (0 : E2) 2)))
    (hHf : ∀ i j, AEMeasurable (Hf i j) (volume.restrict (closedBall (0 : E2) 2)))
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (h : ℝ) :
    ∫⁻ x in ball (0 : E2) (1 + ε), ENNReal.ofReal (strainSq wn fn x + h ^ 2 * hessSq fn x) ≤
      ENNReal.ofReal (1 + ε) * (∫⁻ x in ball (0 : E2) (1 + ε),
        ENNReal.ofReal (fvkInt h Gw Gf Hf x)) +
      ENNReal.ofReal ((1 + 1 / ε) * (1 + h ^ 2) * (15 + 5 / δ)) *
        (((∑ i, ∑ j, ∫⁻ x in closedBall (0 : E2) 2,
            ENNReal.ofReal ((pd j (wn i) x - Gw i j x) ^ 2)) +
          (∑ i, ∫⁻ x in closedBall (0 : E2) 2, ENNReal.ofReal ((pd i fn x - Gf i x) ^ 2)) +
          ∑ i, ∑ j, ∫⁻ x in closedBall (0 : E2) 2,
            ENNReal.ofReal ((pd j (pd i fn) x - Hf i j x) ^ 2)) +
          ∑ i, ∫⁻ x in closedBall (0 : E2) 2, ENNReal.ofReal ((pd i fn x - Gf i x) ^ 4)) +
      ENNReal.ofReal (5 * (1 + 1 / ε) * δ) *
        ∑ i, ∫⁻ x in closedBall (0 : E2) 2, ENNReal.ofReal (Gf i x ^ 4) := by
  set μ2 := volume.restrict (closedBall (0 : E2) 2)
  have hsub : ball (0 : E2) (1 + ε) ⊆ closedBall (0 : E2) 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hle : volume.restrict (ball (0 : E2) (1 + ε)) ≤ μ2 := Measure.restrict_mono hsub le_rfl
  have cw : ∀ i j, Continuous (pd j (wn i)) := fun i j => continuous_pd_of_C1 (hwn i) j
  have cf : ∀ i, Continuous (pd i fn) := fun i => continuous_pd_of_C1 (hfn.of_le (by norm_num)) i
  have cH : ∀ i j, Continuous (pd j (pd i fn)) := fun i j =>
    continuous_pd_of_C1 (contDiff_one_pd hfn i) j
  have mΦ : AEMeasurable (fun x => ENNReal.ofReal (fvkInt h Gw Gf Hf x)) μ2 := by
    unfold fvkInt
    refine ((Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ =>
      ((((hGw i j).add (hGw j i)).div_const 2).add
        (((hGf i).mul (hGf j)).div_const 2)).pow_const 2).add
      (aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun i _ =>
        Finset.aemeasurable_fun_sum _ fun j _ => (hHf i j).pow_const 2))).ennreal_ofReal
  have m1 : ∀ i j, AEMeasurable (fun x => ENNReal.ofReal ((pd j (wn i) x - Gw i j x) ^ 2)) μ2 :=
    fun i j => (((cw i j).measurable.aemeasurable.sub (hGw i j)).pow_const 2).ennreal_ofReal
  have m2 : ∀ i, AEMeasurable (fun x => ENNReal.ofReal ((pd i fn x - Gf i x) ^ 2)) μ2 :=
    fun i => (((cf i).measurable.aemeasurable.sub (hGf i)).pow_const 2).ennreal_ofReal
  have m3 : ∀ i j, AEMeasurable
      (fun x => ENNReal.ofReal ((pd j (pd i fn) x - Hf i j x) ^ 2)) μ2 :=
    fun i j => (((cH i j).measurable.aemeasurable.sub (hHf i j)).pow_const 2).ennreal_ofReal
  have m4 : ∀ i, AEMeasurable (fun x => ENNReal.ofReal ((pd i fn x - Gf i x) ^ 4)) μ2 :=
    fun i => (((cf i).measurable.aemeasurable.sub (hGf i)).pow_const 4).ennreal_ofReal
  have m5 : ∀ i, AEMeasurable (fun x => ENNReal.ofReal (Gf i x ^ 4)) μ2 :=
    fun i => ((hGf i).pow_const 4).ennreal_ofReal
  set D1 : E2 → ℝ≥0∞ := fun x => ∑ i, ∑ j, ENNReal.ofReal ((pd j (wn i) x - Gw i j x) ^ 2)
  set D2 : E2 → ℝ≥0∞ := fun x => ∑ i, ENNReal.ofReal ((pd i fn x - Gf i x) ^ 2)
  set D3 : E2 → ℝ≥0∞ := fun x => ∑ i, ∑ j, ENNReal.ofReal ((pd j (pd i fn) x - Hf i j x) ^ 2)
  set D4 : E2 → ℝ≥0∞ := fun x => ∑ i, ENNReal.ofReal ((pd i fn x - Gf i x) ^ 4)
  set D5 : E2 → ℝ≥0∞ := fun x => ∑ i, ENNReal.ofReal (Gf i x ^ 4)
  have mD1 : AEMeasurable D1 μ2 := Finset.aemeasurable_fun_sum _ fun i _ =>
    Finset.aemeasurable_fun_sum _ fun j _ => m1 i j
  have mD2 : AEMeasurable D2 μ2 := Finset.aemeasurable_fun_sum _ fun i _ => m2 i
  have mD3 : AEMeasurable D3 μ2 := Finset.aemeasurable_fun_sum _ fun i _ =>
    Finset.aemeasurable_fun_sum _ fun j _ => m3 i j
  have mD4 : AEMeasurable D4 μ2 := Finset.aemeasurable_fun_sum _ fun i _ => m4 i
  have mD5 : AEMeasurable D5 μ2 := Finset.aemeasurable_fun_sum _ fun i _ => m5 i
  set c := (1 + 1 / ε) * (1 + h ^ 2) * (15 + 5 / δ)
  set c₀ := 5 * (1 + 1 / ε) * δ
  have hc : 0 ≤ c := by positivity
  have hc₀ : 0 ≤ c₀ := by positivity
  have hpt : ∀ x, ENNReal.ofReal (strainSq wn fn x + h ^ 2 * hessSq fn x) ≤
      ENNReal.ofReal (1 + ε) * ENNReal.ofReal (fvkInt h Gw Gf Hf x) +
        ENNReal.ofReal c * (D1 x + D2 x + D3 x + D4 x) + ENNReal.ofReal c₀ * D5 x := by
    intro x
    have := fvk_young_pt4 hε hδ h (fun i j => pd j (wn i) x) (fun i j => Gw i j x)
      (fun i => pd i fn x) (fun i => Gf i x) (fun i j => pd j (pd i fn) x) (fun i j => Hf i j x)
    have hst : strainSq wn fn x =
        ∑ i, ∑ j, ((pd j (wn i) x + pd i (wn j) x) / 2 + pd i fn x * pd j fn x / 2) ^ 2 := by
      unfold strainSq strain
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hhs : hessSq fn x = ∑ i, ∑ j, pd j (pd i fn) x ^ 2 := by
      unfold hessSq; exact Finset.sum_comm
    rw [hst, hhs]
    set t1 := ∑ i, ∑ j, (pd j (wn i) x - Gw i j x) ^ 2
    set t2 := ∑ i, (pd i fn x - Gf i x) ^ 2
    set t3 := ∑ i, ∑ j, (pd j (pd i fn) x - Hf i j x) ^ 2
    set t4 := ∑ i, (pd i fn x - Gf i x) ^ 4
    set t5 := ∑ i, Gf i x ^ 4
    have n1 : 0 ≤ t1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have n2 : 0 ≤ t2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have n3 : 0 ≤ t3 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have n4 : 0 ≤ t4 := Finset.sum_nonneg fun _ _ => by positivity
    have n5 : 0 ≤ t5 := Finset.sum_nonneg fun _ _ => by positivity
    have this' : (∑ i, ∑ j, ((pd j (wn i) x + pd i (wn j) x) / 2 + pd i fn x * pd j fn x / 2) ^ 2) +
        h ^ 2 * ∑ i, ∑ j, pd j (pd i fn) x ^ 2 ≤
        (1 + ε) * fvkInt h Gw Gf Hf x + c * (t1 + t2 + t3 + t4) + c₀ * t5 := by
      refine this.trans ?_
      have hfv : (∑ i, ∑ j, ((Gw i j x + Gw j i x) / 2 + Gf i x * Gf j x / 2) ^ 2) +
          h ^ 2 * ∑ i, ∑ j, Hf i j x ^ 2 = fvkInt h Gw Gf Hf x := rfl
      rw [hfv]
      have : c * (t1 + t4 + t3) ≤ c * (t1 + t2 + t3 + t4) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      linarith
    have hΦ0 : 0 ≤ fvkInt h Gw Gf Hf x := by
      unfold fvkInt
      exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have n123 : 0 ≤ t1 + t2 + t3 := add_nonneg (add_nonneg n1 n2) n3
    have n1234 : 0 ≤ t1 + t2 + t3 + t4 := add_nonneg n123 n4
    have hε0 : 0 ≤ 1 + ε := by linarith
    refine (ENNReal.ofReal_le_ofReal this').trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hε0 hΦ0) (mul_nonneg hc n1234))
        (mul_nonneg hc₀ n5),
      ENNReal.ofReal_add (mul_nonneg hε0 hΦ0) (mul_nonneg hc n1234),
      ENNReal.ofReal_mul hε0, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hc₀,
      ENNReal.ofReal_add n123 n4, ENNReal.ofReal_add (add_nonneg n1 n2) n3,
      ENNReal.ofReal_add n1 n2]
    have e1 : ENNReal.ofReal t1 = D1 x := ofReal_sum_sq2 _
    have e2 : ENNReal.ofReal t2 = D2 x := ofReal_sum_sq1 _
    have e3 : ENNReal.ofReal t3 = D3 x := ofReal_sum_sq2 _
    have e4 : ENNReal.ofReal t4 = D4 x :=
      ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity
    have e5 : ENNReal.ofReal t5 = D5 x :=
      ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity
    rw [e1, e2, e3, e4, e5]
  have hD : ∫⁻ x in closedBall (0 : E2) 2, (D1 x + D2 x + D3 x + D4 x) =
      ((∑ i, ∑ j, ∫⁻ x in closedBall (0 : E2) 2,
          ENNReal.ofReal ((pd j (wn i) x - Gw i j x) ^ 2)) +
        (∑ i, ∫⁻ x in closedBall (0 : E2) 2, ENNReal.ofReal ((pd i fn x - Gf i x) ^ 2)) +
        ∑ i, ∑ j, ∫⁻ x in closedBall (0 : E2) 2,
          ENNReal.ofReal ((pd j (pd i fn) x - Hf i j x) ^ 2)) +
        ∑ i, ∫⁻ x in closedBall (0 : E2) 2, ENNReal.ofReal ((pd i fn x - Gf i x) ^ 4) := by
    rw [lintegral_add_left' (f := fun x => D1 x + D2 x + D3 x) ((mD1.add mD2).add mD3),
      lintegral_add_left' (f := fun x => D1 x + D2 x) (mD1.add mD2),
      lintegral_add_left' mD1,
      lintegral_finsetSum' _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => m1 i j,
      lintegral_finsetSum' _ fun i _ => m2 i,
      lintegral_finsetSum' _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => m3 i j,
      lintegral_finsetSum' _ fun i _ => m4 i]
    have a1 : ∀ i, ∫⁻ x, (∑ j, ENNReal.ofReal ((pd j (wn i) x - Gw i j x) ^ 2)) ∂μ2 =
        ∑ j, ∫⁻ x, ENNReal.ofReal ((pd j (wn i) x - Gw i j x) ^ 2) ∂μ2 := fun i =>
      lintegral_finsetSum' _ fun j _ => m1 i j
    have a3 : ∀ i, ∫⁻ x, (∑ j, ENNReal.ofReal ((pd j (pd i fn) x - Hf i j x) ^ 2)) ∂μ2 =
        ∑ j, ∫⁻ x, ENNReal.ofReal ((pd j (pd i fn) x - Hf i j x) ^ 2) ∂μ2 := fun i =>
      lintegral_finsetSum' _ fun j _ => m3 i j
    simp only [a1, a3]
    rfl
  have hD5 : ∫⁻ x in closedBall (0 : E2) 2, D5 x =
      ∑ i, ∫⁻ x in closedBall (0 : E2) 2, ENNReal.ofReal (Gf i x ^ 4) :=
    lintegral_finsetSum' _ fun i _ => m5 i
  have mD : AEMeasurable (fun x => D1 x + D2 x + D3 x + D4 x) μ2 :=
    ((mD1.add mD2).add mD3).add mD4
  calc ∫⁻ x in ball (0 : E2) (1 + ε), ENNReal.ofReal (strainSq wn fn x + h ^ 2 * hessSq fn x)
      ≤ ∫⁻ x in ball (0 : E2) (1 + ε), (ENNReal.ofReal (1 + ε) *
          ENNReal.ofReal (fvkInt h Gw Gf Hf x) + ENNReal.ofReal c * (D1 x + D2 x + D3 x + D4 x) +
          ENNReal.ofReal c₀ * D5 x) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 + ε) * (∫⁻ x in ball (0 : E2) (1 + ε),
          ENNReal.ofReal (fvkInt h Gw Gf Hf x)) +
        ENNReal.ofReal c * (∫⁻ x in ball (0 : E2) (1 + ε), (D1 x + D2 x + D3 x + D4 x)) +
        ENNReal.ofReal c₀ * ∫⁻ x in ball (0 : E2) (1 + ε), D5 x := by
        have mA : AEMeasurable (fun x => ENNReal.ofReal (1 + ε) *
            ENNReal.ofReal (fvkInt h Gw Gf Hf x) + ENNReal.ofReal c * (D1 x + D2 x + D3 x + D4 x))
            (volume.restrict (ball (0 : E2) (1 + ε))) :=
          ((mΦ.mono_measure hle).const_mul _).add ((mD.mono_measure hle).const_mul _)
        rw [lintegral_add_left' mA,
          lintegral_add_left' ((mΦ.mono_measure hle).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (1 + ε) * (∫⁻ x in ball (0 : E2) (1 + ε),
          ENNReal.ofReal (fvkInt h Gw Gf Hf x)) +
        ENNReal.ofReal c * (∫⁻ x in closedBall (0 : E2) 2, (D1 x + D2 x + D3 x + D4 x)) +
        ENNReal.ofReal c₀ * ∫⁻ x in closedBall (0 : E2) 2, D5 x := by
        gcongr
    _ = _ := by rw [hD, hD5]

/-- A `C¹` function has bounded partial derivatives on every ball. -/
theorem exists_abs_pd_le {g : E2 → ℝ} (hg : ContDiff ℝ 1 g) (R : ℝ) :
    ∃ S, 0 ≤ S ∧ ∀ x : E2, ‖x‖ < R → ∀ i, |pd i g x| ≤ S := by
  have hK := isCompact_closedBall (0 : E2) R
  obtain ⟨S0, hS0⟩ := hK.exists_bound_of_continuousOn (continuous_pd_of_C1 hg 0).continuousOn
  obtain ⟨S1, hS1⟩ := hK.exists_bound_of_continuousOn (continuous_pd_of_C1 hg 1).continuousOn
  refine ⟨max (max S0 S1) 0, le_max_right _ _, fun x hx i => ?_⟩
  have hxK : x ∈ closedBall (0 : E2) R := by rw [mem_closedBall, dist_zero_right]; linarith
  have a0 := hS0 x hxK
  have a1 := hS1 x hxK
  rw [Real.norm_eq_abs] at a0 a1
  fin_cases i
  · exact a0.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact a1.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- `∂ᵢ(ρₙ ⋆ f) → ∂ᵢf` in `L⁴(B₂)`. -/
theorem fvk_tendsto_E4 {f : E2 → ℝ} {Gf : Fin 2 → E2 → ℝ} {Hf : Fin 2 → Fin 2 → E2 → ℝ}
    (hess_f : HasWeakHessian Gf Hf f univ)
    (hloc : ∀ K : Set E2, IsCompact K → MemLp f 2 (volume.restrict K) ∧
      (∀ i, MemLp (Gf i) 2 (volume.restrict K)) ∧ ∀ i j, MemLp (Hf i j) 2 (volume.restrict K)) :
    Tendsto (fun n : ℕ => ∑ i, ∫⁻ x in closedBall (0 : E2) 2,
      ENNReal.ofReal ((pd i (mol n f) x - Gf i x) ^ 4)) atTop (𝓝 0) := by
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hK : IsCompact (closedBall (0 : E2) 2) := isCompact_closedBall _ _
  have hlif : LocallyIntegrable f volume :=
    locallyIntegrable_of_forall_isCompact_memLp h12 fun K hK => (hloc K hK).1
  have e4 : ENNReal.ofReal 4 = 4 := by norm_num
  have t : ∀ i, Tendsto (fun n : ℕ => ∫⁻ x in closedBall (0 : E2) 2,
      ENNReal.ofReal ((pd i (mol n f) x - Gf i x) ^ 4)) atTop (𝓝 0) := by
    intro i
    have hGi : LocallyIntegrable (Gf i) volume :=
      locallyIntegrable_of_forall_isCompact_memLp h12 fun K hK => (hloc K hK).2.1 i
    have := tendsto_eLpNorm_mollify_sub_restrict (d := 2) (by norm_num : (1 : ℝ) ≤ 4)
      (F := Gf i) (by rw [e4]; exact fun K hK => memLp_four_grad hess_f hloc i hK) hK
    rw [e4] at this
    have h' := tendsto_lintegral_four (f := fun n x => mol n (Gf i) x - Gf i x)
      (fun n => (contDiff_mol hGi n).continuous.aestronglyMeasurable.sub
        ((hloc _ hK).2.1 i).aestronglyMeasurable) this
    refine h'.congr fun n => ?_
    simp only [pd_mol_weak hlif (hess_f.1 i) n]
  simpa using tendsto_finsetSum Finset.univ fun i _ => t i

/-- **[CC], Theorem 3.1** for glued Sobolev competitors (hypotheses unpacked). Mollify, glue and
rescale (`glue_rescale_fvk`), apply the `C²` theorem; the nonlinear term of the strain is
controlled by the `L⁴` convergence of the mollified gradients (`fvk_young_integral4`,
`fvk_tendsto_E4`). -/
theorem fvk_lower_bound_sobolev_aux (C : FvKCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ (w : Fin 2 → E2 → ℝ) (Gw : Fin 2 → Fin 2 → E2 → ℝ) (f : E2 → ℝ) (Gf : Fin 2 → E2 → ℝ)
        (Hf : Fin 2 → Fin 2 → E2 → ℝ),
      (∀ i j, HasWeakPartialDeriv j (Gw i j) (w i) univ) →
      HasWeakHessian Gf Hf f univ →
      (∀ K : Set E2, IsCompact K → (∀ i, MemLp (w i) 2 (volume.restrict K)) ∧
        (∀ i j, MemLp (Gw i j) 2 (volume.restrict K)) ∧ MemLp f 2 (volume.restrict K) ∧
        (∀ i, MemLp (Gf i) 2 (volume.restrict K)) ∧ ∀ i j, MemLp (Hf i j) 2 (volume.restrict K)) →
      (∀ i, ∀ᵐ x : E2, 1 ≤ ‖x‖ → w i x = C.w i x) →
      (∀ᵐ x : E2, 1 ≤ ‖x‖ → f x = C.f x) →
      ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤
        ∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal (fvkInt h Gw Gf Hf x) := by
  obtain ⟨K, hK0, hglue⟩ := glue_rescale_fvk C 1
  obtain ⟨Kc, hKc0, hKc⟩ := cone_bounds C
  obtain ⟨c, hc, h₀, hh₀, hmain⟩ := fvk_lower_bound_of_not_isFlat C hC
  refine ⟨c, hc, h₀, hh₀, fun h hh hhh w Gw f Gf Hf grad_w hess_f hloc heqw heqf => ?_⟩
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hK2 : IsCompact (closedBall (0 : E2) 2) := isCompact_closedBall _ _
  have hliw : ∀ i, LocallyIntegrable (w i) volume := fun i =>
    locallyIntegrable_of_forall_isCompact_memLp h12 fun K hK => (hloc K hK).1 i
  have hlif : LocallyIntegrable f volume :=
    locallyIntegrable_of_forall_isCompact_memLp h12 fun K hK => (hloc K hK).2.2.1
  have hcw : ∀ n j, ContDiff ℝ 1 (mol n (w j)) := fun n j =>
    (contDiff_mol (hliw j) n).of_le (by simp)
  have hcf : ∀ n, ContDiff ℝ 2 (mol n f) := fun n => (contDiff_mol hlif n).of_le (by simp)
  have hGwm : ∀ i j, AEMeasurable (Gw i j) (volume.restrict (closedBall (0 : E2) 2)) :=
    fun i j => ((hloc _ hK2).2.1 i j).aestronglyMeasurable.aemeasurable
  have hGfm : ∀ i, AEMeasurable (Gf i) (volume.restrict (closedBall (0 : E2) 2)) :=
    fun i => ((hloc _ hK2).2.2.2.1 i).aestronglyMeasurable.aemeasurable
  have hHfm : ∀ i j, AEMeasurable (Hf i j) (volume.restrict (closedBall (0 : E2) 2)) :=
    fun i j => ((hloc _ hK2).2.2.2.2 i j).aestronglyMeasurable.aemeasurable
  have hlocf : ∀ K : Set E2, IsCompact K → MemLp f 2 (volume.restrict K) ∧
      (∀ i, MemLp (Gf i) 2 (volume.restrict K)) ∧ ∀ i j, MemLp (Hf i j) 2 (volume.restrict K) :=
    fun K hK => ⟨(hloc K hK).2.2.1, (hloc K hK).2.2.2.1, (hloc K hK).2.2.2.2⟩
  have hext := fvk_ext_ae C grad_w hess_f hloc heqw heqf
  have hS := fvk_tendsto_S grad_w hess_f hloc
  have hE4 := fvk_tendsto_E4 hess_f hlocf
  -- `∫_{B₂} |Gf|⁴ < ∞`
  set Q4 : ℝ≥0∞ := ∑ i, ∫⁻ x in closedBall (0 : E2) 2, ENNReal.ofReal (Gf i x ^ 4)
  have hQ4 : Q4 ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun i _ => ?_).ne
    rw [lintegral_ofReal_pow_four_eq ((hloc _ hK2).2.2.2.1 i).aestronglyMeasurable]
    exact ENNReal.pow_lt_top (memLp_four_grad hess_f hlocf i hK2)
  set Q4r := Q4.toReal
  have hQ4r : Q4 = ENNReal.ofReal Q4r := (ENNReal.ofReal_toReal hQ4).symm
  have hQ4r0 : 0 ≤ Q4r := ENNReal.toReal_nonneg
  refine le_of_forall_eps_le (a := 12 * π * Kc ^ 2 * h ^ 2) (b := 2 * K * (1 + h ^ 2) + 10 * Q4r)
    (by positivity) (by positivity) fun ε hε hε8 => ?_
  have hε1 : ε ≤ 1 := by linarith
  set r := 1 + 2 * ε with hr
  have hr1 : 1 ≤ r := by linarith
  set J := ∫⁻ x in ball (0 : E2) (1 + ε), ENNReal.ofReal (fvkInt h Gw Gf Hf x)
  set c' := (1 + 1 / ε) * (1 + h ^ 2) * (15 + 5 / ε ^ 2)
  set c₀ := 5 * (1 + 1 / ε) * ε ^ 2
  set Sn : ℕ → ℝ≥0∞ := fun n => ((∑ i, ∑ j, ∫⁻ x in closedBall (0 : E2) 2,
            ENNReal.ofReal ((pd j (mol n (w i)) x - Gw i j x) ^ 2)) +
          (∑ i, ∫⁻ x in closedBall (0 : E2) 2, ENNReal.ofReal ((pd i (mol n f) x - Gf i x) ^ 2)) +
          ∑ i, ∑ j, ∫⁻ x in closedBall (0 : E2) 2,
            ENNReal.ofReal ((pd j (pd i (mol n f)) x - Hf i j x) ^ 2)) +
          ∑ i, ∫⁻ x in closedBall (0 : E2) 2, ENNReal.ofReal ((pd i (mol n f) x - Gf i x) ^ 4)
  have hstep : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤
      ENNReal.ofReal (1 + ε) * J + ENNReal.ofReal c' * Sn n + ENNReal.ofReal c₀ * Q4 +
        ENNReal.ofReal (2 * K * (1 + h ^ 2) * ε) := by
    filter_upwards [fvk_close C heqw heqf hε] with n hn
    obtain ⟨S, hS0, hpn⟩ := exists_abs_pd_le ((hcf n).of_le (by norm_num)) (1 + ε)
    obtain ⟨vw, vf, hadm, -, hE⟩ :=
      hglue ε hε hε8 (fun j => mol n (w j)) (mol n f) (hcw n) (hcf n) hn S hS0 hpn
    have hh' : h / r < h₀ := lt_of_le_of_lt (div_le_self hh.le hr1) hhh
    have hC2 := hmain (h / r) (by positivity) hh' vw vf hadm
    have hY := fvk_young_integral4 (hcw n) (hcf n) hGwm hGfm hHfm hε hε1
      (δ := ε ^ 2) (by positivity) h
    set I := ∫⁻ x in ball (0 : E2) (1 + ε),
      ENNReal.ofReal (strainSq (fun j => mol n (w j)) (mol n f) x + h ^ 2 * hessSq (mol n f) x)
    have hL : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (K * ε * (1 + h ^ 2)) ≤
        ENNReal.ofReal (2 * K * (1 + h ^ 2) * ε) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hr2 : r ^ 2 ≤ 2 := by rw [hr]; nlinarith
      have := mul_le_mul_of_nonneg_right hr2 (by positivity : 0 ≤ K * ε * (1 + h ^ 2))
      nlinarith
    calc ENNReal.ofReal (c * h ^ 2 * log (1 / h))
        ≤ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (c * (h / r) ^ 2 * log (1 / (h / r))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (log_rescale hc hh hr1)
      _ ≤ ENNReal.ofReal (r ^ 2) * energy (h / r) vw vf := by gcongr
      _ ≤ ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal ((r ^ 2)⁻¹) * I +
          ENNReal.ofReal (K * ε * (1 + h ^ 2))) := by gcongr; exact hE h hh
      _ = I + ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (K * ε * (1 + h ^ 2)) := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
      _ ≤ _ := add_le_add hY hL
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 + ε) * J + ENNReal.ofReal c' * Sn n +
      ENNReal.ofReal c₀ * Q4 + ENNReal.ofReal (2 * K * (1 + h ^ 2) * ε)) atTop
      (𝓝 (ENNReal.ofReal (1 + ε) * J + ENNReal.ofReal c₀ * Q4 +
        ENNReal.ofReal (2 * K * (1 + h ^ 2) * ε))) := by
    have hSn : Tendsto Sn atTop (𝓝 0) := by
      have := hS.add hE4
      rw [add_zero] at this
      exact this
    have h0 := ENNReal.Tendsto.const_mul hSn (Or.inr (ENNReal.ofReal_ne_top (r := c')))
    rw [mul_zero] at h0
    have := ((tendsto_const_nhds (x := ENNReal.ofReal (1 + ε) * J)).add h0).add
      (tendsto_const_nhds (x := ENNReal.ofReal c₀ * Q4))
    have := this.add (tendsto_const_nhds (x := ENNReal.ofReal (2 * K * (1 + h ^ 2) * ε)))
    simpa only [add_zero] using this
  have hX := ge_of_tendsto hlim hstep
  refine hX.trans ?_
  have hJ := fvk_J_le C hKc hext hε hε1 h
  have hc₀ : ENNReal.ofReal c₀ * Q4 ≤ ENNReal.ofReal (10 * Q4r * ε) := by
    rw [hQ4r, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : c₀ = 5 * (ε + ε ^ 2) := by simp only [c₀]; field_simp; ring
    rw [e]
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith
  calc ENNReal.ofReal (1 + ε) * J + ENNReal.ofReal c₀ * Q4 +
        ENNReal.ofReal (2 * K * (1 + h ^ 2) * ε)
      ≤ ENNReal.ofReal (1 + ε) * ((∫⁻ x in ball (0 : E2) 1, ENNReal.ofReal (fvkInt h Gw Gf Hf x)) +
          ENNReal.ofReal (12 * π * Kc ^ 2 * h ^ 2 * ε)) + ENNReal.ofReal (10 * Q4r * ε) +
        ENNReal.ofReal (2 * K * (1 + h ^ 2) * ε) := by gcongr
    _ = _ := by
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 3; ring

end ClampedCone.Density
