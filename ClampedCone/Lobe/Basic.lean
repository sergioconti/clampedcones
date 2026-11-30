/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Basic.Calculus
/-!
# The lobe functional, FvK form ([CC] §5, Lemma 5.1)

For a vector field `b` on the space of gradients, `ζ = rot b = ∂₀b₁ - ∂₁b₀`, and
`Λ_η(u) = -∫ (∂₀η b(∇u)·∂₁∇u - ∂₁η b(∇u)·∂₀∇u)` (the integrated form of [CC] Lemma 5.1(ii),
taken as the definition: it needs only `u ∈ C²`). For `u ∈ C³`, `Λ_η(u) = ∫ η ζ(∇u) det D²u`
(`lobe_eq`). For radial `η` it is an average of the loop integrals of `b` along `∇u(∂B_r)`
(`lobe_etaW_eq` in `Lobe/Radial`, for functions equal to the cone near the annulus). Also the
bound by the bending (`sq_lobe_le`, [CC] Lemma 5.1(iii)) and the variation along segments
(`abs_lobe_sub_le`, [CC] Lemma 5.1(iv)).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace ClampedCone

/-- The unit vectors. -/
abbrev ev (i : Fin 2) : E2 := EuclideanSpace.single i 1

/-- `∇u = (∂₀u, ∂₁u)`. -/
def gradV (u : E2 → ℝ) (x : E2) : E2 := pd 0 u x • ev 0 + pd 1 u x • ev 1

/-- The components `b₀, b₁` of a vector field. -/
def bc (b : E2 → E2) (a : Fin 2) (p : E2) : ℝ := b p a

/-- `ζ = rot b = ∂₀b₁ - ∂₁b₀`. -/
def rotB (b : E2 → E2) (p : E2) : ℝ := pd 0 (bc b 1) p - pd 1 (bc b 0) p

/-- `b(∇u) · ∂ᵢ∇u`. -/
def bDot (b : E2 → E2) (u : E2 → ℝ) (i : Fin 2) (x : E2) : ℝ :=
  bc b 0 (gradV u x) * pd i (pd 0 u) x + bc b 1 (gradV u x) * pd i (pd 1 u) x

/-- **The lobe functional** `Λ_η(u) = -∫ (∂₀η b(∇u)·∂₁∇u - ∂₁η b(∇u)·∂₀∇u)`. -/
def lobe (b : E2 → E2) (η u : E2 → ℝ) : ℝ :=
  -∫ x, (pd 0 η x * bDot b u 1 x - pd 1 η x * bDot b u 0 x)

theorem gradV_apply (u : E2 → ℝ) (x : E2) (a : Fin 2) : gradV u x a = pd a u x := by
  fin_cases a <;> simp [gradV]

theorem hasFDerivAt_gradV {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (x : E2) :
    HasFDerivAt (gradV u)
      ((fderiv ℝ (pd 0 u) x).smulRight (ev 0) + (fderiv ℝ (pd 1 u) x).smulRight (ev 1)) x := by
  have h : ∀ a, HasFDerivAt (pd a u) (fderiv ℝ (pd a u) x) x := fun a =>
    (((contDiff_one_pd hu a).differentiable one_ne_zero) x).hasFDerivAt
  exact ((h 0).smul_const (ev 0)).add ((h 1).smul_const (ev 1))

/-- Chain rule through `∇u`: `∂ᵢ g(∇u) = ∂₀g(∇u) ∂ᵢ∂₀u + ∂₁g(∇u) ∂ᵢ∂₁u`. -/
theorem pd_comp_gradV {g : E2 → ℝ} (hg : Differentiable ℝ g) {u : E2 → ℝ} (hu : ContDiff ℝ 2 u)
    (i : Fin 2) (x : E2) :
    pd i (fun y => g (gradV u y)) x =
      pd 0 g (gradV u x) * pd i (pd 0 u) x + pd 1 g (gradV u x) * pd i (pd 1 u) x := by
  have h := ((hg (gradV u x)).hasFDerivAt).comp x (hasFDerivAt_gradV hu x)
  unfold pd
  rw [show (fun y => g (gradV u y)) = g ∘ gradV u from rfl, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
  unfold pd
  ring

theorem differentiable_bc {b : E2 → E2} (hb : ContDiff ℝ 1 b) (a : Fin 2) :
    Differentiable ℝ (bc b a) :=
  ((EuclideanSpace.proj a : E2 →L[ℝ] ℝ).differentiable).comp (hb.differentiable one_ne_zero)

/-- **[CC] Lemma 5.1(ii), pointwise** (FvK): `∂₀(b(∇u)·∂₁∇u) - ∂₁(b(∇u)·∂₀∇u) = ζ(∇u) det D²u`. -/
theorem pd_bDot_sub {b : E2 → E2} (hb : ContDiff ℝ 1 b) {u : E2 → ℝ} (hu : ContDiff ℝ 3 u)
    (x : E2) :
    pd 0 (bDot b u 1) x - pd 1 (bDot b u 0) x = rotB b (gradV u x) * hessDet u x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hd : ∀ a, Differentiable ℝ (fun y => bc b a (gradV u y)) := fun a y =>
    ((differentiable_bc hb a) (gradV u y)).comp y (hasFDerivAt_gradV hu2 y).differentiableAt
  have hp2 : ∀ j, ContDiff ℝ 2 (pd j u) := fun j => contDiff_pd (n := 2) (hu.of_le (by norm_num)) j
  have hpp : ∀ i j, Differentiable ℝ (pd i (pd j u)) := fun i j =>
    (contDiff_one_pd (hp2 j) i).differentiable one_ne_zero
  have e : ∀ i, pd i (bDot b u (1 - i)) x =
      pd i (fun y => bc b 0 (gradV u y)) x * pd (1 - i) (pd 0 u) x +
        bc b 0 (gradV u x) * pd i (pd (1 - i) (pd 0 u)) x +
      (pd i (fun y => bc b 1 (gradV u y)) x * pd (1 - i) (pd 1 u) x +
        bc b 1 (gradV u x) * pd i (pd (1 - i) (pd 1 u)) x) := fun i => by
    unfold bDot
    rw [pd_add (f := fun y => bc b 0 (gradV u y) * pd (1 - i) (pd 0 u) y)
      (g := fun y => bc b 1 (gradV u y) * pd (1 - i) (pd 1 u) y)
      ((hd 0).mul (hpp _ _)) ((hd 1).mul (hpp _ _)), pd_mul (hd 0) (hpp _ _),
      pd_mul (hd 1) (hpp _ _)]
  have e0 := e 0
  have e1 := e 1
  simp only [show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl] at e0 e1
  rw [e0, e1, pd_comp_gradV (differentiable_bc hb 0) hu2,
    pd_comp_gradV (differentiable_bc hb 0) hu2,
    pd_comp_gradV (differentiable_bc hb 1) hu2, pd_comp_gradV (differentiable_bc hb 1) hu2]
  have c1 : pd 0 (pd 1 (pd 0 u)) x = pd 1 (pd 0 (pd 0 u)) x := by rw [pd_comm (hp2 0) 0 1]
  have c2 : pd 0 (pd 1 (pd 1 u)) x = pd 1 (pd 0 (pd 1 u)) x := by rw [pd_comm (hp2 1) 0 1]
  have c3 : pd 0 (pd 1 u) x = pd 1 (pd 0 u) x := by rw [pd_comm hu2 0 1]
  rw [c1, c2]
  unfold rotB hessDet
  rw [c3]
  ring

/-- Integration by parts against `η ∈ C¹_c`: `∫ η ∂ᵢA = -∫ ∂ᵢη A`. -/
theorem integral_mul_pd_eq_neg {η A : E2 → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hA : ContDiff ℝ 1 A) (i : Fin 2) :
    ∫ x, η x * pd i A x = -∫ x, pd i η x * A x := by
  have hηd := hη.differentiable one_ne_zero
  have hAd := hA.differentiable one_ne_zero
  have h1 : Integrable (fun y => fderiv ℝ η y (ev i) * A y) :=
    ((continuous_pd_of_C1 hη i).mul hA.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hηc i).mul_right
  have h2 : Integrable (fun y => η y * fderiv ℝ A y (ev i)) :=
    (hη.continuous.mul (continuous_pd_of_C1 hA i)).integrable_of_hasCompactSupport hηc.mul_right
  have h3 : Integrable (fun y => η y * A y) :=
    (hη.continuous.mul hA.continuous).integrable_of_hasCompactSupport hηc.mul_right
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun y _ => hηd y) (fun y _ => hAd y)

theorem contDiff_gradV {u : E2 → ℝ} {n : ℕ} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (gradV u) := by
  have h : ∀ a, ContDiff ℝ n (pd a u) := fun a => contDiff_pd (n := n) (by exact_mod_cast hu) a
  exact ((h 0).smul contDiff_const).add ((h 1).smul contDiff_const)

theorem contDiff_bc {b : E2 → E2} {n : ℕ} (hb : ContDiff ℝ n b) (a : Fin 2) :
    ContDiff ℝ n (bc b a) :=
  (EuclideanSpace.proj a : E2 →L[ℝ] ℝ).contDiff.comp hb

theorem contDiff_bDot {b : E2 → E2} (hb : ContDiff ℝ 1 b) {u : E2 → ℝ} (hu : ContDiff ℝ 3 u)
    (i : Fin 2) : ContDiff ℝ 1 (bDot b u i) := by
  have hg : ContDiff ℝ 1 (gradV u) := contDiff_gradV (n := 1) (hu.of_le (by norm_num))
  have hp : ∀ j, ContDiff ℝ 1 (pd i (pd j u)) := fun j =>
    contDiff_one_pd (contDiff_pd (n := 2) (hu.of_le (by norm_num)) j) i
  exact (((contDiff_bc hb 0).comp hg).mul (hp 0)).add (((contDiff_bc hb 1).comp hg).mul (hp 1))

/-- **[CC] Lemma 5.1(ii)** (FvK): `Λ_η(u) = ∫ η ζ(∇u) det D²u` for `u ∈ C³`, `η ∈ C¹_c`. -/
theorem lobe_eq {b : E2 → E2} (hb : ContDiff ℝ 1 b) {u : E2 → ℝ} (hu : ContDiff ℝ 3 u)
    {η : E2 → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    lobe b η u = ∫ x, η x * (rotB b (gradV u x) * hessDet u x) := by
  have hA := contDiff_bDot hb hu
  have i0 : Integrable fun x => η x * pd 0 (bDot b u 1) x :=
    (hη.continuous.mul (continuous_pd_of_C1 (hA 1) 0)).integrable_of_hasCompactSupport
      hηc.mul_right
  have i1 : Integrable fun x => η x * pd 1 (bDot b u 0) x :=
    (hη.continuous.mul (continuous_pd_of_C1 (hA 0) 1)).integrable_of_hasCompactSupport
      hηc.mul_right
  have j0 : Integrable fun x => pd 0 η x * bDot b u 1 x :=
    ((continuous_pd_of_C1 hη 0).mul (hA 1).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hηc 0).mul_right
  have j1 : Integrable fun x => pd 1 η x * bDot b u 0 x :=
    ((continuous_pd_of_C1 hη 1).mul (hA 0).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hηc 1).mul_right
  have e : (fun x => η x * (rotB b (gradV u x) * hessDet u x)) =
      fun x => η x * pd 0 (bDot b u 1) x - η x * pd 1 (bDot b u 0) x := by
    funext x; rw [← pd_bDot_sub hb hu x]; ring
  rw [e, integral_sub i0 i1, integral_mul_pd_eq_neg hη hηc (hA 1),
    integral_mul_pd_eq_neg hη hηc (hA 0), lobe, integral_sub j0 j1]
  ring

/-- Cauchy–Schwarz on a compact set: `(∫_T f)² ≤ |T| ∫_T f²`. -/
theorem sq_setIntegral_le {f : E2 → ℝ} {T : Set E2} (hT : IsCompact T) (hf : Continuous f) :
    (∫ x in T, f x) ^ 2 ≤ volume.real T * ∫ x in T, f x ^ 2 := by
  have i1 : IntegrableOn f T := hf.continuousOn.integrableOn_compact hT
  have i2 : IntegrableOn (fun x => f x ^ 2) T := (hf.pow 2).continuousOn.integrableOn_compact hT
  set V := volume.real T
  have hV0 : 0 ≤ V := measureReal_nonneg
  rcases hV0.lt_or_eq with hV | hV
  · set c := (∫ x in T, f x) / V
    have h0 : 0 ≤ ∫ x in T, (f x - c) ^ 2 := setIntegral_nonneg_of_ae_restrict
      (Eventually.of_forall fun x => sq_nonneg _)
    have e : ∫ x in T, (f x - c) ^ 2 =
        (∫ x in T, f x ^ 2) - 2 * c * (∫ x in T, f x) + c ^ 2 * V := by
      have : (fun x => (f x - c) ^ 2) = fun x => f x ^ 2 - 2 * c * f x + c ^ 2 := by
        funext x; ring
      have j1 : IntegrableOn (fun x => f x ^ 2 - 2 * c * f x) T := i2.sub (i1.const_mul _)
      have j2 : IntegrableOn (fun _ : E2 => c ^ 2) T :=
        integrableOn_const (C := c ^ 2) hT.measure_lt_top.ne
      have j3 : IntegrableOn (fun x => 2 * c * f x) T := i1.const_mul _
      rw [this, integral_add j1 j2, integral_sub i2 j3, integral_const_mul,
        setIntegral_const, smul_eq_mul]
      ring
    rw [e] at h0
    have hc : c * V = ∫ x in T, f x := by simp only [c]; field_simp
    nlinarith [hc]
  · have hT0 : volume T = 0 :=
      (measureReal_eq_zero_iff hT.measure_lt_top.ne).1 hV.symm
    simp [Measure.restrict_eq_zero.2 hT0]

theorem abs_bDot_le {b : E2 → E2} {B : ℝ} (hB : ∀ a p, |bc b a p| ≤ B) (u : E2 → ℝ) (i : Fin 2)
    (x : E2) : |bDot b u i x| ≤ B * (|pd i (pd 0 u) x| + |pd i (pd 1 u) x|) := by
  unfold bDot
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hB 0 _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hB 1 _) (abs_nonneg _))

/-- `|a| + |b| + |c| + |d| ≤ 2 √(a² + b² + c² + d²)`, i.e. `∑ᵢⱼ |∂ᵢ∂ⱼu| ≤ 2|D²u|`. -/
theorem sum_abs_pd_pd_le (u : E2 → ℝ) (x : E2) :
    |pd 1 (pd 0 u) x| + |pd 1 (pd 1 u) x| + (|pd 0 (pd 0 u) x| + |pd 0 (pd 1 u) x|) ≤
      2 * √(hessSq u x) := by
  have hs : hessSq u x = pd 0 (pd 0 u) x ^ 2 + pd 0 (pd 1 u) x ^ 2 +
      (pd 1 (pd 0 u) x ^ 2 + pd 1 (pd 1 u) x ^ 2) := by
    simp [hessSq, Fin.sum_univ_two]
  rw [hs]
  set a := |pd 1 (pd 0 u) x|
  set b := |pd 1 (pd 1 u) x|
  set c := |pd 0 (pd 0 u) x|
  set d := |pd 0 (pd 1 u) x|
  have e : pd 0 (pd 0 u) x ^ 2 + pd 0 (pd 1 u) x ^ 2 + (pd 1 (pd 0 u) x ^ 2 + pd 1 (pd 1 u) x ^ 2)
      = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by simp only [a, b, c, d, sq_abs]; ring
  rw [e]
  have h0 : 0 ≤ a + b + (c + d) := by positivity
  rw [show 2 * √(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = √(4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

/-- **[CC] Lemma 5.1(iii)**: if `|bₐ| ≤ B`, `|∂ᵢη| ≤ L`, and `∇η = 0` off the compact `T`, then
`Λ_η(u)² ≤ 4B²L²|T| ∫_T |D²u|²`. -/
theorem sq_lobe_le {b : E2 → E2} {B : ℝ} (hB : ∀ a p, |bc b a p| ≤ B) {η : E2 → ℝ} {L : ℝ}
    (hL : ∀ i x, |pd i η x| ≤ L) {T : Set E2} (hT : IsCompact T)
    (hηT : ∀ i x, x ∉ T → pd i η x = 0) {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) :
    lobe b η u ^ 2 ≤ 4 * B ^ 2 * L ^ 2 * volume.real T * ∫ x in T, hessSq u x := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 0)
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL 0 0)
  have hcs : Continuous fun x => √(hessSq u x) := by
    refine Real.continuous_sqrt.comp ?_
    unfold hessSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (continuous_pd_of_C1 (contDiff_one_pd hu j) i).pow 2
  have hpt : ∀ x, |pd 0 η x * bDot b u 1 x - pd 1 η x * bDot b u 0 x| ≤
      T.indicator (fun x => 2 * B * L * √(hessSq u x)) x := by
    intro x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      have h1 := abs_bDot_le hB u 1 x
      have h0 := abs_bDot_le hB u 0 x
      calc _ ≤ |pd 0 η x * bDot b u 1 x| + |pd 1 η x * bDot b u 0 x| := abs_sub _ _
        _ ≤ L * (B * (|pd 1 (pd 0 u) x| + |pd 1 (pd 1 u) x|)) +
            L * (B * (|pd 0 (pd 0 u) x| + |pd 0 (pd 1 u) x|)) := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul (hL 0 x) h1 (abs_nonneg _) hL0)
            (mul_le_mul (hL 1 x) h0 (abs_nonneg _) hL0)
        _ = L * B * (|pd 1 (pd 0 u) x| + |pd 1 (pd 1 u) x| +
            (|pd 0 (pd 0 u) x| + |pd 0 (pd 1 u) x|)) := by ring
        _ ≤ L * B * (2 * √(hessSq u x)) :=
          mul_le_mul_of_nonneg_left (sum_abs_pd_pd_le u x) (by positivity)
        _ = 2 * B * L * √(hessSq u x) := by ring
    · rw [indicator_of_notMem hx, hηT 0 x hx, hηT 1 x hx]; simp
  have hint : Integrable (T.indicator fun x => 2 * B * L * √(hessSq u x)) :=
    (integrable_indicator_iff hT.measurableSet).2
      ((continuous_const.mul hcs).continuousOn.integrableOn_compact hT)
  have habs : |lobe b η u| ≤ 2 * B * L * ∫ x in T, √(hessSq u x) := by
    unfold lobe
    rw [abs_neg]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) hint
      (Eventually.of_forall hpt)).trans (le_of_eq ?_)
    rw [integral_indicator hT.measurableSet, integral_const_mul]
  have hI0 : 0 ≤ ∫ x in T, √(hessSq u x) :=
    setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun x => Real.sqrt_nonneg _)
  have hcsq := sq_setIntegral_le hT hcs
  have hsq : ∀ x, √(hessSq u x) ^ 2 = hessSq u x := fun x =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [hsq] at hcsq
  calc lobe b η u ^ 2 = |lobe b η u| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * B * L * ∫ x in T, √(hessSq u x)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = 4 * B ^ 2 * L ^ 2 * (∫ x in T, √(hessSq u x)) ^ 2 := by ring
    _ ≤ 4 * B ^ 2 * L ^ 2 * (volume.real T * ∫ x in T, hessSq u x) :=
        mul_le_mul_of_nonneg_left hcsq (by positivity)
    _ = _ := by ring

/-! ### Variation of `Λ_η` ([CC] Lemma 5.1(iv)) -/

/-- `|∂₀f| + |∂₁f|`. -/
def nGrad (f : E2 → ℝ) (x : E2) : ℝ := |pd 0 f x| + |pd 1 f x|

/-- `∑ᵢⱼ |∂ᵢ∂ⱼf|`. -/
def nHess (f : E2 → ℝ) (x : E2) : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, |pd i (pd j f) x|

/-- The point `∇v + ε∇z` on the segment. -/
def segP (v z : E2 → ℝ) (ε : ℝ) (x : E2) : E2 := gradV v x + ε • gradV z x

/-- `b(∇w_ε)·∂ᵢ∇w_ε` for `w_ε = v + εz`, written through `v` and `z`. -/
def segDot (b : E2 → E2) (v z : E2 → ℝ) (ε : ℝ) (i : Fin 2) (x : E2) : ℝ :=
  bc b 0 (segP v z ε x) * (pd i (pd 0 v) x + ε * pd i (pd 0 z) x) +
    bc b 1 (segP v z ε x) * (pd i (pd 1 v) x + ε * pd i (pd 1 z) x)

/-- `Db_a(p)[∇z]`. -/
def dbz (b : E2 → E2) (z : E2 → ℝ) (a : Fin 2) (p : E2) (x : E2) : ℝ :=
  pd 0 (bc b a) p * pd 0 z x + pd 1 (bc b a) p * pd 1 z x

/-- `∂_ε segDot`. -/
def segDot' (b : E2 → E2) (v z : E2 → ℝ) (ε : ℝ) (i : Fin 2) (x : E2) : ℝ :=
  dbz b z 0 (segP v z ε x) x * (pd i (pd 0 v) x + ε * pd i (pd 0 z) x) +
    bc b 0 (segP v z ε x) * pd i (pd 0 z) x +
  (dbz b z 1 (segP v z ε x) x * (pd i (pd 1 v) x + ε * pd i (pd 1 z) x) +
    bc b 1 (segP v z ε x) * pd i (pd 1 z) x)

theorem pd_lin {v z : E2 → ℝ} (hv : Differentiable ℝ v) (hz : Differentiable ℝ z) (ε : ℝ)
    (a : Fin 2) : pd a (fun y => v y + ε * z y) = fun x => pd a v x + ε * pd a z x := by
  funext x
  rw [pd_add hv (hz.const_mul ε), pd_const_mul ε hz]

theorem lobe_seg {b : E2 → E2} (η : E2 → ℝ) {v z : E2 → ℝ} (hv : ContDiff ℝ 2 v)
    (hz : ContDiff ℝ 2 z) (ε : ℝ) :
    lobe b η (fun y => v y + ε * z y) =
      -∫ x, (pd 0 η x * segDot b v z ε 1 x - pd 1 η x * segDot b v z ε 0 x) := by
  have hv1 := hv.differentiable (by norm_num)
  have hz1 := hz.differentiable (by norm_num)
  have hpv : ∀ a, Differentiable ℝ (pd a v) := fun a =>
    (contDiff_one_pd hv a).differentiable one_ne_zero
  have hpz : ∀ a, Differentiable ℝ (pd a z) := fun a =>
    (contDiff_one_pd hz a).differentiable one_ne_zero
  have hg : ∀ x, gradV (fun y => v y + ε * z y) x = segP v z ε x := fun x => by
    simp only [gradV, segP, pd_lin hv1 hz1, add_smul, smul_add, mul_smul]; abel
  have hb : ∀ i x, bDot b (fun y => v y + ε * z y) i x = segDot b v z ε i x := fun i x => by
    simp only [bDot, segDot, hg, pd_lin hv1 hz1, pd_lin (hpv _) (hpz _)]
  simp only [lobe, hb]

theorem fderiv_apply_gradV (L : E2 →L[ℝ] ℝ) (z : E2 → ℝ) (x : E2) :
    L (gradV z x) = L (ev 0) * pd 0 z x + L (ev 1) * pd 1 z x := by
  simp only [gradV, map_add, map_smul, smul_eq_mul]; ring

theorem hasDerivAt_segDot {b : E2 → E2} (hb : ContDiff ℝ 1 b) (v z : E2 → ℝ) (i : Fin 2)
    (x : E2) (ε : ℝ) :
    HasDerivAt (fun ε => segDot b v z ε i x) (segDot' b v z ε i x) ε := by
  have hp : HasDerivAt (fun ε => segP v z ε x) (gradV z x) ε := by
    have := ((hasDerivAt_id ε).smul_const (gradV z x)).const_add (gradV v x)
    simpa [segP] using this
  have hba : ∀ a, HasDerivAt (fun ε => bc b a (segP v z ε x))
      (dbz b z a (segP v z ε x) x) ε := fun a => by
    have h := ((differentiable_bc hb a) (segP v z ε x)).hasFDerivAt.comp_hasDerivAt ε hp
    exact h.congr_deriv (by rw [fderiv_apply_gradV]; unfold dbz pd; ring)
  have hl : ∀ c d : ℝ, HasDerivAt (fun ε => c + ε * d) d ε := fun c d => by
    simpa using ((hasDerivAt_id ε).mul_const d).const_add c
  have := ((hba 0).mul (hl (pd i (pd 0 v) x) (pd i (pd 0 z) x))).add
    ((hba 1).mul (hl (pd i (pd 1 v) x) (pd i (pd 1 z) x)))
  exact this.congr_deriv (by unfold segDot'; ring)

theorem gradV_seg {v z : E2 → ℝ} (hv : Differentiable ℝ v) (hz : Differentiable ℝ z) (ε : ℝ) :
    gradV (fun y => v y + ε * z y) = segP v z ε := by
  funext x
  simp only [gradV, segP, pd_lin hv hz, add_smul, smul_add, mul_smul]; abel

/-- The potential `A = b(∇w_ε)·∇z`. -/
def segA (b : E2 → E2) (v z : E2 → ℝ) (ε : ℝ) (x : E2) : ℝ :=
  bc b 0 (segP v z ε x) * pd 0 z x + bc b 1 (segP v z ε x) * pd 1 z x

/-- `∂_ε(b(∇w)·∂ᵢ∇w) = ∂ᵢ(b(∇w)·∇z) + ζ(∇w) (∂₀z ∂ᵢ∂₁w - ∂₁z ∂ᵢ∂₀w)`. -/
theorem segDot'_eq {b : E2 → E2} (hb : ContDiff ℝ 1 b) {v z : E2 → ℝ} (hv : ContDiff ℝ 2 v)
    (hz : ContDiff ℝ 2 z) (ε : ℝ) (i : Fin 2) (x : E2) :
    segDot' b v z ε i x = pd i (segA b v z ε) x + rotB b (segP v z ε x) *
      (pd 0 z x * (pd i (pd 1 v) x + ε * pd i (pd 1 z) x) -
        pd 1 z x * (pd i (pd 0 v) x + ε * pd i (pd 0 z) x)) := by
  have hv1 := hv.differentiable (by norm_num)
  have hz1 := hz.differentiable (by norm_num)
  have hpv : ∀ a, Differentiable ℝ (pd a v) := fun a =>
    (contDiff_one_pd hv a).differentiable one_ne_zero
  have hpz : ∀ a, Differentiable ℝ (pd a z) := fun a =>
    (contDiff_one_pd hz a).differentiable one_ne_zero
  have hw : ContDiff ℝ 2 (fun y => v y + ε * z y) := hv.add (contDiff_const.mul hz)
  have hd : ∀ a, Differentiable ℝ (fun y => bc b a (segP v z ε y)) := fun a => by
    rw [← gradV_seg hv1 hz1 ε]
    exact fun y => ((differentiable_bc hb a) _).comp y
      (hasFDerivAt_gradV hw y).differentiableAt
  have hA : pd i (segA b v z ε) x =
      pd i (fun y => bc b 0 (segP v z ε y)) x * pd 0 z x + bc b 0 (segP v z ε x) * pd i (pd 0 z) x +
      (pd i (fun y => bc b 1 (segP v z ε y)) x * pd 1 z x +
        bc b 1 (segP v z ε x) * pd i (pd 1 z) x) := by
    unfold segA
    rw [pd_add (f := fun y => bc b 0 (segP v z ε y) * pd 0 z y)
      (g := fun y => bc b 1 (segP v z ε y) * pd 1 z y) ((hd 0).mul (hpz 0)) ((hd 1).mul (hpz 1)),
      pd_mul (hd 0) (hpz 0), pd_mul (hd 1) (hpz 1)]
  have hc : ∀ a, pd i (fun y => bc b a (segP v z ε y)) x =
      pd 0 (bc b a) (segP v z ε x) * (pd i (pd 0 v) x + ε * pd i (pd 0 z) x) +
        pd 1 (bc b a) (segP v z ε x) * (pd i (pd 1 v) x + ε * pd i (pd 1 z) x) := fun a => by
    have := pd_comp_gradV (differentiable_bc hb a) hw i x
    rw [gradV_seg hv1 hz1 ε] at this
    rw [this, pd_lin hv1 hz1, pd_lin hv1 hz1, pd_lin (hpv 0) (hpz 0), pd_lin (hpv 1) (hpz 1)]
  rw [hA, hc, hc]
  unfold segDot' dbz rotB
  ring

/-- `∫ (∂₀η ∂₁A - ∂₁η ∂₀A) = 0` for `η ∈ C²_c`, `A ∈ C¹`. -/
theorem integral_curl_pd {η A : E2 → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hA : ContDiff ℝ 1 A) :
    ∫ x, (pd 0 η x * pd 1 A x - pd 1 η x * pd 0 A x) = 0 := by
  have h0 := integral_mul_pd_eq_neg (contDiff_one_pd hη 0) (hasCompactSupport_pd hηc 0) hA 1
  have h1 := integral_mul_pd_eq_neg (contDiff_one_pd hη 1) (hasCompactSupport_pd hηc 1) hA 0
  have i0 : Integrable fun x => pd 0 η x * pd 1 A x :=
    ((continuous_pd_of_C1 (hη.of_le (by norm_num)) 0).mul
      (continuous_pd_of_C1 hA 1)).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hηc 0).mul_right
  have i1 : Integrable fun x => pd 1 η x * pd 0 A x :=
    ((continuous_pd_of_C1 (hη.of_le (by norm_num)) 1).mul
      (continuous_pd_of_C1 hA 0)).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hηc 1).mul_right
  rw [integral_sub i0 i1, h0, h1, pd_comm hη 1 0]
  ring

theorem contDiff_segA {b : E2 → E2} (hb : ContDiff ℝ 1 b) {v z : E2 → ℝ} (hv : ContDiff ℝ 2 v)
    (hz : ContDiff ℝ 2 z) (ε : ℝ) : ContDiff ℝ 1 (segA b v z ε) := by
  have hw : ContDiff ℝ 2 (fun y => v y + ε * z y) := hv.add (contDiff_const.mul hz)
  have hg : ContDiff ℝ 1 (segP v z ε) := by
    rw [← gradV_seg (hv.differentiable (by norm_num)) (hz.differentiable (by norm_num)) ε]
    exact contDiff_gradV (n := 1) (hw.of_le (by norm_num))
  unfold segA
  exact (((contDiff_bc hb 0).comp hg).mul (contDiff_one_pd hz 0)).add
    (((contDiff_bc hb 1).comp hg).mul (contDiff_one_pd hz 1))

theorem abs_dbz_le {b : E2 → E2} {B' : ℝ} (hB' : ∀ c a p, |pd c (bc b a) p| ≤ B') (z : E2 → ℝ)
    (a : Fin 2) (p x : E2) : |dbz b z a p x| ≤ B' * nGrad z x := by
  unfold dbz nGrad
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hB' 0 a p) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hB' 1 a p) (abs_nonneg _))

/-- The dominating function for `∂_ε` of the integrand, for `|ε| ≤ E`. -/
def segBound (B B' E : ℝ) (v z : E2 → ℝ) (x : E2) : ℝ :=
  ∑ i : Fin 2, ∑ a : Fin 2, (B' * nGrad z x * (|pd i (pd a v) x| + E * |pd i (pd a z) x|) +
    B * |pd i (pd a z) x|)

theorem abs_segDot'_le {b : E2 → E2} {B B' : ℝ} (hB : ∀ a p, |bc b a p| ≤ B)
    (hB' : ∀ c a p, |pd c (bc b a) p| ≤ B') (v z : E2 → ℝ) {ε E : ℝ} (hε : |ε| ≤ E) (i : Fin 2)
    (x : E2) : |segDot' b v z ε i x| ≤ segBound B B' E v z x := by
  have hB'0 : 0 ≤ B' := le_trans (abs_nonneg _) (hB' 0 0 0)
  have hn : 0 ≤ nGrad z x := by unfold nGrad; positivity
  have term : ∀ a, |dbz b z a (segP v z ε x) x * (pd i (pd a v) x + ε * pd i (pd a z) x) +
      bc b a (segP v z ε x) * pd i (pd a z) x| ≤
      B' * nGrad z x * (|pd i (pd a v) x| + E * |pd i (pd a z) x|) + B * |pd i (pd a z) x| :=
    fun a => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine mul_le_mul (abs_dbz_le hB' z a _ x) ?_ (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hε (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB a _) (abs_nonneg _)
  have hnn : ∀ j a, 0 ≤ B' * nGrad z x * (|pd j (pd a v) x| + E * |pd j (pd a z) x|) +
      B * |pd j (pd a z) x| := fun j a => by
    have hE : 0 ≤ E := le_trans (abs_nonneg _) hε
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 0)
    positivity
  unfold segDot' segBound
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ∑ a : Fin 2, (B' * nGrad z x * (|pd i (pd a v) x| + E * |pd i (pd a z) x|) +
          B * |pd i (pd a z) x|) := by
        rw [Fin.sum_univ_two]; exact add_le_add (term 0) (term 1)
    _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ a : Fin 2, (B' * nGrad z x *
          (|pd j (pd a v) x| + E * |pd j (pd a z) x|) + B * |pd j (pd a z) x|))
          (fun j _ => Finset.sum_nonneg fun a _ => hnn j a) (Finset.mem_univ i)

theorem continuous_gradV {v : E2 → ℝ} (hv : ContDiff ℝ 1 v) : Continuous (gradV v) :=
  ((continuous_pd_of_C1 hv 0).smul continuous_const).add
    ((continuous_pd_of_C1 hv 1).smul continuous_const)

theorem continuous_segP {v z : E2 → ℝ} (hv : ContDiff ℝ 1 v) (hz : ContDiff ℝ 1 z) (ε : ℝ) :
    Continuous (segP v z ε) :=
  (continuous_gradV hv).add ((continuous_gradV hz).const_smul ε)

theorem continuous_segDot {b : E2 → E2} (hb : ContDiff ℝ 1 b) {v z : E2 → ℝ}
    (hv : ContDiff ℝ 2 v) (hz : ContDiff ℝ 2 z) (ε : ℝ) (i : Fin 2) :
    Continuous (segDot b v z ε i) := by
  have hp := continuous_segP (hv.of_le (by norm_num)) (hz.of_le (by norm_num)) ε
  have hq : ∀ a (f : E2 → ℝ), ContDiff ℝ 2 f → Continuous (pd i (pd a f)) := fun a f hf =>
    continuous_pd_of_C1 (contDiff_one_pd hf a) i
  unfold segDot
  exact (((contDiff_bc hb 0).continuous.comp hp).mul ((hq 0 v hv).add
    (continuous_const.mul (hq 0 z hz)))).add (((contDiff_bc hb 1).continuous.comp hp).mul
    ((hq 1 v hv).add (continuous_const.mul (hq 1 z hz))))

theorem continuous_segDot' {b : E2 → E2} (hb : ContDiff ℝ 1 b) {v z : E2 → ℝ}
    (hv : ContDiff ℝ 2 v) (hz : ContDiff ℝ 2 z) (ε : ℝ) (i : Fin 2) :
    Continuous (segDot' b v z ε i) := by
  have hp := continuous_segP (hv.of_le (by norm_num)) (hz.of_le (by norm_num)) ε
  have hq : ∀ a (f : E2 → ℝ), ContDiff ℝ 2 f → Continuous (pd i (pd a f)) := fun a f hf =>
    continuous_pd_of_C1 (contDiff_one_pd hf a) i
  have hz1 : ∀ c, Continuous (pd c z) := fun c => continuous_pd_of_C1 (hz.of_le (by norm_num)) c
  have hdb : ∀ a, Continuous fun x => dbz b z a (segP v z ε x) x := fun a => by
    unfold dbz
    exact (((continuous_pd_of_C1 (contDiff_bc hb a) 0).comp hp).mul (hz1 0)).add
      (((continuous_pd_of_C1 (contDiff_bc hb a) 1).comp hp).mul (hz1 1))
  unfold segDot'
  exact (((hdb 0).mul ((hq 0 v hv).add (continuous_const.mul (hq 0 z hz)))).add
    (((contDiff_bc hb 0).continuous.comp hp).mul (hq 0 z hz))).add
    (((hdb 1).mul ((hq 1 v hv).add (continuous_const.mul (hq 1 z hz)))).add
    (((contDiff_bc hb 1).continuous.comp hp).mul (hq 1 z hz)))

theorem hasCompactSupport_nGrad {η : E2 → ℝ} (hηc : HasCompactSupport η) :
    HasCompactSupport (nGrad η) :=
  (hasCompactSupport_pd hηc 0).abs.add (hasCompactSupport_pd hηc 1).abs

/-- **[CC] Lemma 5.1(iv)** (FvK, integrated along the segment from `v` to `u`):
`|Λ_η(u) - Λ_η(v)| ≤ ‖ζ‖_∞ ∫ |∇η| |∇(u - v)| (|D²u| + |D²v|)`. -/
theorem abs_lobe_sub_le {b : E2 → E2} (hb : ContDiff ℝ 1 b) {B B' Z : ℝ}
    (hB : ∀ a p, |bc b a p| ≤ B) (hB' : ∀ c a p, |pd c (bc b a) p| ≤ B')
    (hZ : ∀ p, |rotB b p| ≤ Z) {η : E2 → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    {u v : E2 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    |lobe b η u - lobe b η v| ≤
      Z * ∫ x, nGrad η x * nGrad (fun y => u y - v y) x * (nHess u x + nHess v x) := by
  set z : E2 → ℝ := fun y => u y - v y with hzdef
  have hz : ContDiff ℝ 2 z := hu.sub hv
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have cη : ∀ i, Continuous (pd i η) := fun i => continuous_pd_of_C1 hη1 i
  set F : ℝ → E2 → ℝ := fun ε x =>
    pd 0 η x * segDot b v z ε 1 x - pd 1 η x * segDot b v z ε 0 x with hF
  set F' : ℝ → E2 → ℝ := fun ε x =>
    pd 0 η x * segDot' b v z ε 1 x - pd 1 η x * segDot' b v z ε 0 x with hF'
  have cF : ∀ ε, Continuous (F ε) := fun ε =>
    ((cη 0).mul (continuous_segDot hb hv hz ε 1)).sub ((cη 1).mul (continuous_segDot hb hv hz ε 0))
  have cF' : ∀ ε, Continuous (F' ε) := fun ε =>
    ((cη 0).mul (continuous_segDot' hb hv hz ε 1)).sub
      ((cη 1).mul (continuous_segDot' hb hv hz ε 0))
  have sF : ∀ ε, HasCompactSupport (F ε) := fun ε =>
    (hasCompactSupport_pd hηc 0).mul_right.sub (hasCompactSupport_pd hηc 1).mul_right
  set g : ℝ → ℝ := fun ε => ∫ x, F ε x with hg
  have hlu : lobe b η u = -g 1 := by
    have := lobe_seg (b := b) η hv hz 1
    rwa [show (fun y => v y + 1 * z y) = u by funext y; simp [hzdef]] at this
  have hlv : lobe b η v = -g 0 := by
    have := lobe_seg (b := b) η hv hz 0
    rwa [show (fun y => v y + 0 * z y) = v by funext y; simp] at this
  -- differentiation under the integral sign
  have hderiv : ∀ ε₀, HasDerivAt g (∫ x, F' ε₀ x) ε₀ := fun ε₀ => by
    set E := |ε₀| + 1
    have hbd : Continuous fun x => nGrad η x * segBound B B' E v z x := by
      have hq : ∀ i a (f : E2 → ℝ), ContDiff ℝ 2 f → Continuous (pd i (pd a f)) :=
        fun i a f hf => continuous_pd_of_C1 (contDiff_one_pd hf a) i
      have hnz : Continuous (nGrad z) := by
        unfold nGrad
        exact (continuous_pd_of_C1 (hz.of_le (by norm_num)) 0).abs.add
          (continuous_pd_of_C1 (hz.of_le (by norm_num)) 1).abs
      refine (((cη 0).abs.add (cη 1).abs)).mul ?_
      unfold segBound
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => ?_
      exact ((continuous_const.mul hnz).mul ((hq i a v hv).abs.add
        (continuous_const.mul (hq i a z hz).abs))).add (continuous_const.mul (hq i a z hz).abs)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x =>
      nGrad η x * segBound B B' E v z x) (Metric.ball_mem_nhds ε₀ one_pos)
      (Eventually.of_forall fun ε => (cF ε).aestronglyMeasurable)
      ((cF ε₀).integrable_of_hasCompactSupport (sF ε₀)) (cF' ε₀).aestronglyMeasurable
      (Eventually.of_forall fun x ε hε => ?_)
      (hbd.integrable_of_hasCompactSupport (hasCompactSupport_nGrad hηc).mul_right)
      (Eventually.of_forall fun x ε _ => ?_)).2
    · have hεE : |ε| ≤ E := by
        have := abs_sub_abs_le_abs_sub ε ε₀
        rw [Metric.mem_ball, Real.dist_eq] at hε; simp only [E]; linarith
      have h1 := abs_segDot'_le hB hB' v z hεE 1 x
      have h0 := abs_segDot'_le hB hB' v z hεE 0 x
      simp only [hF', Real.norm_eq_abs, nGrad]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h0 (abs_nonneg _))
    · exact ((hasDerivAt_segDot hb v z 1 x ε).const_mul (pd 0 η x)).sub
        ((hasDerivAt_segDot hb v z 0 x ε).const_mul (pd 1 η x))
  -- mean value theorem
  obtain ⟨c, hc, hcg⟩ := exists_hasDerivAt_eq_slope g (fun ε => ∫ x, F' ε x) zero_lt_one
    (fun ε _ => (hderiv ε).continuousAt.continuousWithinAt) (fun ε _ => hderiv ε)
  have hdiff : lobe b η u - lobe b η v = -∫ x, F' c x := by
    rw [hlu, hlv, hcg]; ring
  -- integration by parts removes the gradient part
  have hc01 : 0 ≤ c ∧ c ≤ 1 := ⟨hc.1.le, hc.2.le⟩
  set W : Fin 2 → Fin 2 → E2 → ℝ := fun i a x => pd i (pd a v) x + c * pd i (pd a z) x with hW
  set R : Fin 2 → E2 → ℝ := fun i x => rotB b (segP v z c x) *
    (pd 0 z x * W i 1 x - pd 1 z x * W i 0 x) with hR
  have hA := contDiff_segA hb hv hz c
  have cR : ∀ i, Continuous (R i) := fun i => by
    have hp := continuous_segP (hv.of_le (by norm_num)) (hz.of_le (by norm_num)) c
    have hrot : Continuous (rotB b) := (continuous_pd_of_C1 (contDiff_bc hb 1) 0).sub
      (continuous_pd_of_C1 (contDiff_bc hb 0) 1)
    have hq : ∀ a (f : E2 → ℝ), ContDiff ℝ 2 f → Continuous (pd i (pd a f)) := fun a f hf =>
      continuous_pd_of_C1 (contDiff_one_pd hf a) i
    have hz1 : ∀ a, Continuous (pd a z) := fun a =>
      continuous_pd_of_C1 (hz.of_le (by norm_num)) a
    exact (hrot.comp hp).mul (((hz1 0).mul ((hq 1 v hv).add (continuous_const.mul (hq 1 z hz)))).sub
      ((hz1 1).mul ((hq 0 v hv).add (continuous_const.mul (hq 0 z hz)))))
  have i1 : Integrable fun x => pd 0 η x * pd 1 (segA b v z c) x -
      pd 1 η x * pd 0 (segA b v z c) x :=
    (((cη 0).mul (continuous_pd_of_C1 hA 1)).sub ((cη 1).mul (continuous_pd_of_C1 hA 0))
      ).integrable_of_hasCompactSupport
      ((hasCompactSupport_pd hηc 0).mul_right.sub (hasCompactSupport_pd hηc 1).mul_right)
  have i2 : Integrable fun x => pd 0 η x * R 1 x - pd 1 η x * R 0 x :=
    (((cη 0).mul (cR 1)).sub ((cη 1).mul (cR 0))).integrable_of_hasCompactSupport
      ((hasCompactSupport_pd hηc 0).mul_right.sub (hasCompactSupport_pd hηc 1).mul_right)
  have hsplit : ∫ x, F' c x = ∫ x, (pd 0 η x * R 1 x - pd 1 η x * R 0 x) := by
    have e : F' c = fun x => (pd 0 η x * pd 1 (segA b v z c) x -
        pd 1 η x * pd 0 (segA b v z c) x) + (pd 0 η x * R 1 x - pd 1 η x * R 0 x) := by
      funext x
      simp only [hF', segDot'_eq hb hv hz, hR, hW]
      ring
    rw [e, integral_add i1 i2, integral_curl_pd hη hηc hA, zero_add]
  -- the bound
  have hu1 := hu.differentiable (by norm_num)
  have hv1 := hv.differentiable (by norm_num)
  have hpz : ∀ a, pd a z = fun x => pd a u x - pd a v x := fun a =>
    funext fun x => pd_sub hu1 hv1 a x
  have hW_le : ∀ i a x, |W i a x| ≤ |pd i (pd a u) x| + |pd i (pd a v) x| := fun i a x => by
    have hdu := (contDiff_one_pd hu a).differentiable one_ne_zero
    have hdv := (contDiff_one_pd hv a).differentiable one_ne_zero
    have e : W i a x = (1 - c) * pd i (pd a v) x + c * pd i (pd a u) x := by
      simp only [hW, hpz, pd_sub hdu hdv]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - c), abs_of_nonneg hc01.1]
    nlinarith [abs_nonneg (pd i (pd a v) x), abs_nonneg (pd i (pd a u) x)]
  have hZ0 : 0 ≤ Z := le_trans (abs_nonneg _) (hZ 0)
  have hR_le : ∀ i x, |R i x| ≤ Z * nGrad z x * (nHess u x + nHess v x) := fun i x => by
    have hs : |W i 0 x| + |W i 1 x| ≤ nHess u x + nHess v x := by
      have h0 := hW_le i 0 x
      have h1 := hW_le i 1 x
      have hu' : |pd i (pd 0 u) x| + |pd i (pd 1 u) x| ≤ nHess u x := by
        have := Finset.single_le_sum (f := fun j => ∑ a : Fin 2, |pd j (pd a u) x|)
          (fun j _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ i)
        simpa [nHess, Fin.sum_univ_two] using this
      have hv' : |pd i (pd 0 v) x| + |pd i (pd 1 v) x| ≤ nHess v x := by
        have := Finset.single_le_sum (f := fun j => ∑ a : Fin 2, |pd j (pd a v) x|)
          (fun j _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ i)
        simpa [nHess, Fin.sum_univ_two] using this
      linarith
    have hW0 : |W i 0 x| ≤ nHess u x + nHess v x := by linarith [abs_nonneg (W i 1 x)]
    have hW1 : |W i 1 x| ≤ nHess u x + nHess v x := by linarith [abs_nonneg (W i 0 x)]
    have hinner : |pd 0 z x * W i 1 x - pd 1 z x * W i 0 x| ≤
        nGrad z x * (nHess u x + nHess v x) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, show nGrad z x = |pd 0 z x| + |pd 1 z x| from rfl]
      nlinarith [mul_le_mul_of_nonneg_left hW1 (abs_nonneg (pd 0 z x)),
        mul_le_mul_of_nonneg_left hW0 (abs_nonneg (pd 1 z x))]
    calc |R i x| = |rotB b (segP v z c x)| * |pd 0 z x * W i 1 x - pd 1 z x * W i 0 x| :=
          abs_mul _ _
      _ ≤ Z * (nGrad z x * (nHess u x + nHess v x)) :=
          mul_le_mul (hZ _) hinner (abs_nonneg _) hZ0
      _ = Z * nGrad z x * (nHess u x + nHess v x) := by ring
  have hpt : ∀ x, |pd 0 η x * R 1 x - pd 1 η x * R 0 x| ≤
      Z * (nGrad η x * nGrad z x * (nHess u x + nHess v x)) := fun x => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (pd 0 η x), abs_mul (pd 1 η x)]
    have h1 := hR_le 1 x
    have h0 := hR_le 0 x
    rw [show nGrad η x = |pd 0 η x| + |pd 1 η x| from rfl]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (pd 0 η x)),
      mul_le_mul_of_nonneg_left h0 (abs_nonneg (pd 1 η x))]
  have hint : Integrable fun x => nGrad η x * nGrad z x * (nHess u x + nHess v x) := by
    have hq : ∀ i a (f : E2 → ℝ), ContDiff ℝ 2 f → Continuous (pd i (pd a f)) :=
      fun i a f hf => continuous_pd_of_C1 (contDiff_one_pd hf a) i
    have cH : ∀ f : E2 → ℝ, ContDiff ℝ 2 f → Continuous (nHess f) := fun f hf => by
      unfold nHess
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => (hq i a f hf).abs
    have cz : Continuous (nGrad z) := by
      unfold nGrad
      exact (continuous_pd_of_C1 (hz.of_le (by norm_num)) 0).abs.add
        (continuous_pd_of_C1 (hz.of_le (by norm_num)) 1).abs
    exact ((((cη 0).abs.add (cη 1).abs).mul cz).mul ((cH u hu).add (cH v hv))
      ).integrable_of_hasCompactSupport (hasCompactSupport_nGrad hηc).mul_right.mul_right
  rw [hdiff, abs_neg, hsplit, ← integral_const_mul]
  exact (abs_integral_le_integral_abs).trans (integral_mono i2.abs (hint.const_mul Z) hpt)

end ClampedCone
