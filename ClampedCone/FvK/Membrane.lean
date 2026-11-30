/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Lobe.Basic
/-!
# The membrane identity ([CC] §6, Step 4)

For smooth compactly supported `W = (W₀, W₁)` and `G`, the strain `S = sym∇W + ½∇G⊗∇G`
satisfies `curl curl S = -det D²G` (`curlcurl_strain`), hence `∫ φ det D²G = -∫ S : cof D²φ` for
every `φ ∈ C²` (`membrane_identity`); this gives the membrane part of the octave step. Also the
pointwise bound `abs_cofDotS_le` and a Cauchy–Schwarz inequality.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- `S : cof D²φ = S₀₀ ∂₁₁φ - 2 S₀₁ ∂₀₁φ + S₁₁ ∂₀₀φ` for a symmetric field `S`. -/
def cofDotS (S₀₀ S₀₁ S₁₁ φ : E2 → ℝ) (x : E2) : ℝ :=
  S₀₀ x * pd 1 (pd 1 φ) x - 2 * S₀₁ x * pd 0 (pd 1 φ) x + S₁₁ x * pd 0 (pd 0 φ) x

/-- `curl curl S = ∂₁₁S₀₀ + ∂₀₀S₁₁ - 2∂₀₁S₀₁`. -/
def curlcurl (S₀₀ S₀₁ S₁₁ : E2 → ℝ) (x : E2) : ℝ :=
  pd 1 (pd 1 S₀₀) x + pd 0 (pd 0 S₁₁) x - 2 * pd 0 (pd 1 S₀₁) x

/-- `∫ S ∂ₐ∂_bφ = ∫ ∂_b∂ₐS φ` for `S ∈ C²_c`, `φ ∈ C²`. -/
theorem integral_mul_pd_pd {S φ : E2 → ℝ} (hS : ContDiff ℝ 2 S) (hSc : HasCompactSupport S)
    (hφ : ContDiff ℝ 2 φ) (a c : Fin 2) :
    ∫ x, S x * pd a (pd c φ) x = ∫ x, pd c (pd a S) x * φ x := by
  rw [integral_mul_pd_eq_neg (hS.of_le (by norm_num)) hSc (contDiff_one_pd hφ c) a]
  have h := integral_mul_pd_eq_neg (contDiff_one_pd hS a) (hasCompactSupport_pd hSc a)
    (hφ.of_le (by norm_num)) c
  rw [h]; ring

theorem integral_cofDotS {S₀₀ S₀₁ S₁₁ φ : E2 → ℝ} (h₀₀ : ContDiff ℝ 2 S₀₀)
    (h₀₁ : ContDiff ℝ 2 S₀₁) (h₁₁ : ContDiff ℝ 2 S₁₁) (c₀₀ : HasCompactSupport S₀₀)
    (c₀₁ : HasCompactSupport S₀₁) (c₁₁ : HasCompactSupport S₁₁) (hφ : ContDiff ℝ 2 φ) :
    ∫ x, cofDotS S₀₀ S₀₁ S₁₁ φ x = ∫ x, curlcurl S₀₀ S₀₁ S₁₁ x * φ x := by
  have hq : ∀ a c, Continuous (pd a (pd c φ)) := fun a c =>
    continuous_pd_of_C1 (contDiff_one_pd hφ c) a
  have hq' : ∀ (S : E2 → ℝ), ContDiff ℝ 2 S → ∀ a c, Continuous (pd a (pd c S)) := fun S hS a c =>
    continuous_pd_of_C1 (contDiff_one_pd hS c) a
  have i1 : Integrable fun x => S₀₀ x * pd 1 (pd 1 φ) x :=
    (h₀₀.continuous.mul (hq 1 1)).integrable_of_hasCompactSupport c₀₀.mul_right
  have i2 : Integrable fun x => 2 * S₀₁ x * pd 0 (pd 1 φ) x :=
    ((continuous_const.mul h₀₁.continuous).mul (hq 0 1)).integrable_of_hasCompactSupport
      c₀₁.mul_left.mul_right
  have i3 : Integrable fun x => S₁₁ x * pd 0 (pd 0 φ) x :=
    (h₁₁.continuous.mul (hq 0 0)).integrable_of_hasCompactSupport c₁₁.mul_right
  have j1 : Integrable fun x => pd 1 (pd 1 S₀₀) x * φ x :=
    ((hq' _ h₀₀ 1 1).mul hφ.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_pd (hasCompactSupport_pd c₀₀ 1) 1).mul_right)
  have j2 : Integrable fun x => 2 * pd 0 (pd 1 S₀₁) x * φ x :=
    ((continuous_const.mul (hq' _ h₀₁ 0 1)).mul hφ.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_pd (hasCompactSupport_pd c₀₁ 1) 0).mul_left.mul_right)
  have j3 : Integrable fun x => pd 0 (pd 0 S₁₁) x * φ x :=
    ((hq' _ h₁₁ 0 0).mul hφ.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_pd (hasCompactSupport_pd c₁₁ 0) 0).mul_right)
  have e1 := integral_mul_pd_pd h₀₀ c₀₀ hφ 1 1
  have e2 := integral_mul_pd_pd h₀₁ c₀₁ hφ 0 1
  have e3 := integral_mul_pd_pd h₁₁ c₁₁ hφ 0 0
  unfold cofDotS curlcurl
  rw [integral_add (f := fun x => S₀₀ x * pd 1 (pd 1 φ) x - 2 * S₀₁ x * pd 0 (pd 1 φ) x)
    (i1.sub i2) i3, integral_sub i1 i2]
  have e : (fun x => (pd 1 (pd 1 S₀₀) x + pd 0 (pd 0 S₁₁) x - 2 * pd 0 (pd 1 S₀₁) x) * φ x) =
      fun x => (pd 1 (pd 1 S₀₀) x * φ x - 2 * pd 0 (pd 1 S₀₁) x * φ x) +
        pd 0 (pd 0 S₁₁) x * φ x := by funext x; ring
  rw [e, integral_add (f := fun x => pd 1 (pd 1 S₀₀) x * φ x - 2 * pd 0 (pd 1 S₀₁) x * φ x)
    (j1.sub j2) j3, integral_sub j1 j2, e1, e3]
  have e2' : ∫ x, 2 * S₀₁ x * pd 0 (pd 1 φ) x = ∫ x, 2 * pd 0 (pd 1 S₀₁) x * φ x := by
    have a1 : (fun x => 2 * S₀₁ x * pd 0 (pd 1 φ) x) = fun x => 2 * (S₀₁ x * pd 0 (pd 1 φ) x) :=
      funext fun x => by ring
    have a2 : (fun x => 2 * pd 0 (pd 1 S₀₁) x * φ x) = fun x => 2 * (pd 0 (pd 1 S₀₁) x * φ x) :=
      funext fun x => by ring
    rw [a1, a2, integral_const_mul, integral_const_mul, e2, pd_comm h₀₁ 1 0]
  rw [e2']

theorem pd_pd_mul {u v : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i j : Fin 2)
    (x : E2) : pd i (pd j (fun y => u y * v y)) x = pd i (pd j u) x * v x + pd j u x * pd i v x +
      (pd i u x * pd j v x + u x * pd i (pd j v) x) := by
  have hu1 := hu.differentiable (by norm_num)
  have hv1 := hv.differentiable (by norm_num)
  have hu' := (contDiff_one_pd hu j).differentiable one_ne_zero
  have hv' := (contDiff_one_pd hv j).differentiable one_ne_zero
  have e : pd j (fun y => u y * v y) = fun y => pd j u y * v y + u y * pd j v y :=
    funext (pd_mul hu1 hv1 j)
  rw [e, pd_add (f := fun y => pd j u y * v y) (g := fun y => u y * pd j v y)
    (hu'.mul hv1) (hu1.mul hv'), pd_mul hu' hv1, pd_mul hu1 hv']

theorem pd_pd_add {u v : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i j : Fin 2)
    (x : E2) : pd i (pd j (fun y => u y + v y)) x = pd i (pd j u) x + pd i (pd j v) x := by
  have e : pd j (fun y => u y + v y) = fun y => pd j u y + pd j v y :=
    funext (pd_add (hu.differentiable (by norm_num)) (hv.differentiable (by norm_num)) j)
  rw [e, pd_add ((contDiff_one_pd hu j).differentiable one_ne_zero)
    ((contDiff_one_pd hv j).differentiable one_ne_zero)]

theorem pd_pd_const_mul {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (c : ℝ) (i j : Fin 2) (x : E2) :
    pd i (pd j (fun y => c * u y)) x = c * pd i (pd j u) x := by
  have e : pd j (fun y => c * u y) = fun y => c * pd j u y :=
    funext (pd_const_mul c (hu.differentiable (by norm_num)) j)
  rw [e, pd_const_mul c ((contDiff_one_pd hu j).differentiable one_ne_zero)]

/-- The FvK strain written as a sum of its linear and quadratic parts. -/
theorem strain_eq (W : Fin 2 → E2 → ℝ) (G : E2 → ℝ) (a c : Fin 2) :
    strain W G a c = fun x => (1 / 2 : ℝ) * pd a (W c) x + ((1 / 2 : ℝ) * pd c (W a) x +
      (1 / 2 : ℝ) * (pd a G x * pd c G x)) := by
  funext x; unfold strain; ring

/-- **`curl curl e(W,G) = -det D²G`** for `W, G ∈ C³`. -/
theorem curlcurl_strain {W : Fin 2 → E2 → ℝ} (hW : ∀ c, ContDiff ℝ 3 (W c)) {G : E2 → ℝ}
    (hG : ContDiff ℝ 3 G) (x : E2) :
    curlcurl (strain W G 0 0) (strain W G 0 1) (strain W G 1 1) x = -hessDet G x := by
  have hW2 : ∀ a c, ContDiff ℝ 2 (pd a (W c)) := fun a c =>
    contDiff_pd (n := 2) ((hW c).of_le (by norm_num)) a
  have hG2 : ∀ a, ContDiff ℝ 2 (pd a G) := fun a => contDiff_pd (n := 2) (hG.of_le (by norm_num)) a
  have hlin : ∀ a c, ContDiff ℝ 2 fun y => (1 / 2 : ℝ) * pd a (W c) y := fun a c =>
    contDiff_const.mul (hW2 a c)
  have hquad : ∀ a c, ContDiff ℝ 2 fun y => (1 / 2 : ℝ) * (pd a G y * pd c G y) := fun a c =>
    contDiff_const.mul ((hG2 a).mul (hG2 c))
  have hS : ∀ a c i j, pd i (pd j (strain W G a c)) x =
      (1 / 2 : ℝ) * pd i (pd j (pd a (W c))) x + ((1 / 2 : ℝ) * pd i (pd j (pd c (W a))) x +
      (1 / 2 : ℝ) * (pd i (pd j (pd a G)) x * pd c G x + pd j (pd a G) x * pd i (pd c G) x +
        (pd i (pd a G) x * pd j (pd c G) x + pd a G x * pd i (pd j (pd c G)) x))) :=
    fun a c i j => by
    rw [strain_eq, pd_pd_add (hlin a c) ((hlin c a).add (hquad a c)),
      pd_pd_add (hlin c a) (hquad a c), pd_pd_const_mul (hW2 a c), pd_pd_const_mul (hW2 c a),
      pd_pd_const_mul ((hG2 a).mul (hG2 c)), pd_pd_mul (hG2 a) (hG2 c)]
  unfold curlcurl hessDet
  rw [hS, hS, hS]
  -- symmetry of mixed partials
  have c3 : ∀ (f : E2 → ℝ), ContDiff ℝ 3 f → pd 1 (pd 1 (pd 0 f)) x = pd 0 (pd 1 (pd 1 f)) x ∧
      pd 0 (pd 0 (pd 1 f)) x = pd 0 (pd 1 (pd 0 f)) x := fun f hf => by
    have h2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
    have hp : ∀ a, ContDiff ℝ 2 (pd a f) := fun a => contDiff_pd (n := 2) (hf.of_le (by norm_num)) a
    constructor
    · rw [pd_comm h2 1 0, pd_comm (hp 1) 1 0]
    · rw [pd_comm h2 0 1]
  obtain ⟨a1, -⟩ := c3 (W 0) (hW 0)
  obtain ⟨-, b2⟩ := c3 (W 1) (hW 1)
  obtain ⟨g1, g2⟩ := c3 G hG
  have s1 : pd 1 (pd 0 G) x = pd 0 (pd 1 G) x := by rw [pd_comm (hG.of_le (by norm_num)) 1 0]
  simp only [a1, b2, g1, g2, s1]
  ring

/-- Cauchy–Schwarz: `∫ fg ≤ √(∫f²) √(∫g²)` for nonnegative `f, g`. -/
theorem integral_mul_le_sqrt {μ : Measure E2} {f g : E2 → ℝ} (_hf0 : ∀ x, 0 ≤ f x)
    (_hg0 : ∀ x, 0 ≤ g x) (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ 2) μ) (hfg : Integrable (fun x => f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, g x ^ 2 ∂μ
  set c := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  have key : ∀ t > (0 : ℝ), 2 * t * c ≤ t ^ 2 * A + B := fun t ht => by
    have hpt : ∀ x, 2 * t * (f x * g x) ≤ t ^ 2 * f x ^ 2 + g x ^ 2 := fun x => by
      nlinarith [sq_nonneg (t * f x - g x)]
    have hi : Integrable (fun x => t ^ 2 * f x ^ 2 + g x ^ 2) μ := (hf.const_mul (t ^ 2)).add hg
    have := integral_mono (hfg.const_mul (2 * t)) hi hpt
    rw [integral_const_mul, integral_add (f := fun x => t ^ 2 * f x ^ 2) (hf.const_mul _) hg,
      integral_const_mul] at this
    exact this
  by_cases hc : c ≤ 0
  · exact hc.trans (by positivity)
  push Not at hc
  rcases hA.lt_or_eq with hA' | hA'
  · rcases hB.lt_or_eq with hB' | hB'
    · have hsA := Real.sqrt_pos.2 hA'
      have hsB := Real.sqrt_pos.2 hB'
      have h := key (√B / √A) (by positivity)
      have e1 : (√B / √A) ^ 2 * A = B := by
        rw [div_pow, Real.sq_sqrt hB, Real.sq_sqrt hA, div_mul_cancel₀ _ hA'.ne']
      rw [e1] at h
      have h2 : √B / √A * c ≤ B := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hsA] at h2
      have h3 : √B * c ≤ √B * (√A * √B) := by
        have := Real.mul_self_sqrt hB
        nlinarith
      exact le_of_mul_le_mul_left h3 hsB
    · exfalso
      have h := key (c / (A + 1)) (by positivity)
      rw [← hB'] at h
      have : c / (A + 1) * (2 * c) ≤ c / (A + 1) * (c / (A + 1) * A) := by nlinarith
      have h2 := le_of_mul_le_mul_left this (by positivity)
      have h3 : c / (A + 1) * A < c := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      linarith
  · exfalso
    have h := key ((B + 1) / c) (by positivity)
    rw [← hA', mul_zero, zero_add] at h
    have : 2 * ((B + 1) / c) * c = 2 * (B + 1) := by field_simp
    linarith

theorem contDiff_strain {W : Fin 2 → E2 → ℝ} (hW : ∀ c, IsSmoothCc (W c)) {G : E2 → ℝ}
    (hG : IsSmoothCc G) (a c : Fin 2) :
    ContDiff ℝ ∞ (strain W G a c) ∧ HasCompactSupport (strain W G a c) := by
  rw [strain_eq]
  refine ⟨(contDiff_const.mul ((hW c).pd a).1).add ((contDiff_const.mul ((hW a).pd c).1).add
    (contDiff_const.mul ((hG.pd a).1.mul (hG.pd c).1))), ?_⟩
  exact ((hW c).pd a).2.mul_left.add (((hW a).pd c).2.mul_left.add (hG.pd a).2.mul_right.mul_left)

/-- **Membrane identity**: `∫ φ det D²G = -∫ e(W,G) : cof D²φ` for smooth compactly supported
`W, G` and `φ ∈ C²`. -/
theorem membrane_identity {W : Fin 2 → E2 → ℝ} (hW : ∀ c, IsSmoothCc (W c)) {G : E2 → ℝ}
    (hG : IsSmoothCc G) {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∫ x, φ x * hessDet G x =
      -∫ x, cofDotS (strain W G 0 0) (strain W G 0 1) (strain W G 1 1) φ x := by
  have h := fun a c => contDiff_strain hW hG a c
  rw [integral_cofDotS ((h 0 0).1.of_le (by simp)) ((h 0 1).1.of_le (by simp))
    ((h 1 1).1.of_le (by simp)) (h 0 0).2 (h 0 1).2 (h 1 1).2 hφ, ← integral_neg]
  congr 1; funext x
  rw [curlcurl_strain (fun c => (hW c).1.of_le (by simp)) (hG.1.of_le (by simp))]; ring

/-- `|S : cof D²φ| ≤ |S| |D²φ|` (Cauchy–Schwarz in the entries). -/
theorem abs_cofDotS_le {S₀₀ S₀₁ S₁₁ φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) (x : E2) :
    |cofDotS S₀₀ S₀₁ S₁₁ φ x| ≤
      √(S₀₀ x ^ 2 + 2 * S₀₁ x ^ 2 + S₁₁ x ^ 2) * √(hessSq φ x) := by
  have hs : pd 1 (pd 0 φ) x = pd 0 (pd 1 φ) x := by rw [pd_comm hφ 1 0]
  have hH : hessSq φ x = pd 1 (pd 1 φ) x ^ 2 + 2 * pd 0 (pd 1 φ) x ^ 2 + pd 0 (pd 0 φ) x ^ 2 := by
    simp only [hessSq, Fin.sum_univ_two]; rw [hs]; ring
  rw [hH, ← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt ?_
  unfold cofDotS
  nlinarith [sq_nonneg (S₀₀ x * pd 0 (pd 1 φ) x + S₀₁ x * pd 1 (pd 1 φ) x),
    sq_nonneg (S₀₀ x * pd 0 (pd 0 φ) x - S₁₁ x * pd 1 (pd 1 φ) x),
    sq_nonneg (S₀₁ x * pd 0 (pd 0 φ) x + S₁₁ x * pd 0 (pd 1 φ) x)]

end ClampedCone
