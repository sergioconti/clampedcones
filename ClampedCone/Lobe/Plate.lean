/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Lobe.Basic
/-!
# The lobe functional for maps `ℝ² → ℝ³` ([CC] §5, Lemma 5.1, `d = 3`)

`U : Fin 3 → E2 → ℝ`, `Φ = DU ∈ ℝ⁶ = E6` (index `(a, α)`: `∂ₐU^α`), `b : E6 → E6`, and
`Λ_η(U) = -∫ (∂₀η b(Φ)·∂₁Φ - ∂₁η b(Φ)·∂₀Φ)`. As in `Lobe/Basic`: the strong form (`lobeN_eq`),
the bound by the bending in the annulus (`sq_lobeN_le`), and the variation along segments
(`abs_lobeN_sub_le`), with `Ω(p)[X,Y] = Σ (∂_ι b_κ - ∂_κ b_ι) X_ι Y_κ` (`S(p)[X,Y]` in [CC]).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace ClampedCone

/-- Indices `(a, α)` of `DU`: `∂ₐU^α`. -/
abbrev Idx := Fin 2 × Fin 3

/-- `ℝ⁶ ≅ ℝ^{3×2}`. -/
abbrev E6 := EuclideanSpace ℝ Idx

/-- `DU`. -/
def gradU (U : Fin 3 → E2 → ℝ) (x : E2) : E6 := WithLp.toLp 2 fun ι => pd ι.1 (U ι.2) x

/-- Partial derivatives on `E6`. -/
def pd6 (κ : Idx) (g : E6 → ℝ) (p : E6) : ℝ := fderiv ℝ g p (EuclideanSpace.single κ 1)

/-- The components of a vector field on `E6`. -/
def bc6 (b : E6 → E6) (ι : Idx) (p : E6) : ℝ := b p ι

theorem continuous_pd_of_C1' {g : E6 → ℝ} (hg : ContDiff ℝ 1 g) (κ : Idx) :
    Continuous (pd6 κ g) :=
  (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- `∂ᵢ∂ₐU^α`. -/
def d2U (U : Fin 3 → E2 → ℝ) (i : Fin 2) (ι : Idx) (x : E2) : ℝ := pd i (pd ι.1 (U ι.2)) x

/-- `b(DU)·∂ᵢDU`. -/
def bDotN (b : E6 → E6) (U : Fin 3 → E2 → ℝ) (i : Fin 2) (x : E2) : ℝ :=
  ∑ ι : Idx, bc6 b ι (gradU U x) * d2U U i ι x

/-- **The lobe functional** for maps into `ℝ³`. -/
def lobeN (b : E6 → E6) (η : E2 → ℝ) (U : Fin 3 → E2 → ℝ) : ℝ :=
  -∫ x, (pd 0 η x * bDotN b U 1 x - pd 1 η x * bDotN b U 0 x)

/-- The strong-form integrand `∂₀(b(Φ)·∂₁Φ) - ∂₁(b(Φ)·∂₀Φ) = Ω(Φ)[∂₀Φ, ∂₁Φ]`. -/
def curlN (b : E6 → E6) (U : Fin 3 → E2 → ℝ) (x : E2) : ℝ :=
  pd 0 (bDotN b U 1) x - pd 1 (bDotN b U 0) x

/-- `|D²U|² = Σ_α |D²U^α|²`. -/
def hessSqU (U : Fin 3 → E2 → ℝ) (x : E2) : ℝ := ∑ α, hessSq (U α) x

theorem hessSqU_nonneg (U : Fin 3 → E2 → ℝ) (x : E2) : 0 ≤ hessSqU U x :=
  Finset.sum_nonneg fun _ _ => hessSq_nonneg _ _

theorem gradU_apply (U : Fin 3 → E2 → ℝ) (x : E2) (ι : Idx) : gradU U x ι = pd ι.1 (U ι.2) x :=
  rfl

/-- Calculus of `pd` on finite sums. -/
theorem pd_finsum {κ : Type*} (s : Finset κ) {f : κ → E2 → ℝ}
    (hf : ∀ k ∈ s, Differentiable ℝ (f k)) (i : Fin 2) (x : E2) :
    pd i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, pd i (f k) x := by
  unfold pd
  have h : HasFDerivAt (fun y => ∑ k ∈ s, f k y) (∑ k ∈ s, fderiv ℝ (f k) x) x :=
    HasFDerivAt.fun_sum fun k hk => ((hf k hk) x).hasFDerivAt
  rw [h.fderiv]
  simp

theorem hasFDerivAt_gradU {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) (x : E2) :
    HasFDerivAt (gradU U)
      (∑ ι : Idx, (fderiv ℝ (pd ι.1 (U ι.2)) x).smulRight (EuclideanSpace.single ι 1)) x := by
  have h : ∀ ι : Idx, HasFDerivAt (pd ι.1 (U ι.2)) (fderiv ℝ (pd ι.1 (U ι.2)) x) x := fun ι =>
    (((contDiff_one_pd (hU ι.2) ι.1).differentiable one_ne_zero) x).hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun ι _ =>
    (h ι).smul_const (EuclideanSpace.single ι (1 : ℝ))
  refine hs.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  ext κ
  simp [gradU, Finset.sum_apply, Pi.single_apply]

/-- Chain rule through `DU`. -/
theorem pd_comp_gradU {g : E6 → ℝ} (hg : Differentiable ℝ g) {U : Fin 3 → E2 → ℝ}
    (hU : ∀ α, ContDiff ℝ 2 (U α)) (i : Fin 2) (x : E2) :
    pd i (fun y => g (gradU U y)) x = ∑ ι : Idx, pd6 ι g (gradU U x) * d2U U i ι x := by
  have h := ((hg (gradU U x)).hasFDerivAt).comp x (hasFDerivAt_gradU hU x)
  unfold pd
  rw [show (fun y => g (gradU U y)) = g ∘ gradU U from rfl, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, map_sum, map_smul, smul_eq_mul]
  unfold pd6 d2U pd
  exact Finset.sum_congr rfl fun ι _ => by ring

theorem contDiff_gradU {U : Fin 3 → E2 → ℝ} {n : ℕ} (hU : ∀ α, ContDiff ℝ (n + 1) (U α)) :
    ContDiff ℝ n (gradU U) := by
  have h : ∀ ι : Idx, ContDiff ℝ n (pd ι.1 (U ι.2)) := fun ι =>
    contDiff_pd (n := n) (by exact_mod_cast hU ι.2) ι.1
  have : gradU U = fun x => ∑ ι : Idx, pd ι.1 (U ι.2) x • EuclideanSpace.single ι (1 : ℝ) := by
    funext x; ext κ; simp [gradU, Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact ContDiff.sum fun ι _ => (h ι).smul contDiff_const

theorem contDiff_bc6 {b : E6 → E6} {n : ℕ} (hb : ContDiff ℝ n b) (ι : Idx) :
    ContDiff ℝ n (bc6 b ι) :=
  (EuclideanSpace.proj ι : E6 →L[ℝ] ℝ).contDiff.comp hb

theorem differentiable_bc6 {b : E6 → E6} (hb : ContDiff ℝ 1 b) (ι : Idx) :
    Differentiable ℝ (bc6 b ι) :=
  (contDiff_bc6 hb ι).differentiable one_ne_zero

theorem contDiff_d2U {U : Fin 3 → E2 → ℝ} {n : ℕ} (hU : ∀ α, ContDiff ℝ (n + 2) (U α))
    (i : Fin 2) (ι : Idx) : ContDiff ℝ n (d2U U i ι) := by
  unfold d2U
  exact contDiff_pd (n := n) (contDiff_pd (n := n + 1) (by exact_mod_cast hU ι.2) ι.1) i

theorem contDiff_bDotN {b : E6 → E6} (hb : ContDiff ℝ 1 b) {U : Fin 3 → E2 → ℝ}
    (hU : ∀ α, ContDiff ℝ 3 (U α)) (i : Fin 2) : ContDiff ℝ 1 (bDotN b U i) := by
  have hg : ContDiff ℝ 1 (gradU U) := contDiff_gradU (n := 1) fun α => (hU α).of_le (by norm_num)
  unfold bDotN
  exact ContDiff.sum fun ι _ => ((contDiff_bc6 hb ι).comp hg).mul
    (contDiff_d2U (n := 1) (fun α => by exact_mod_cast hU α) i ι)

/-- **[CC] Lemma 5.1(ii)** (strong form): `Λ_η(U) = ∫ η (∂₀(b(Φ)·∂₁Φ) - ∂₁(b(Φ)·∂₀Φ))`. -/
theorem lobeN_eq {b : E6 → E6} (hb : ContDiff ℝ 1 b) {U : Fin 3 → E2 → ℝ}
    (hU : ∀ α, ContDiff ℝ 3 (U α)) {η : E2 → ℝ} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) : lobeN b η U = ∫ x, η x * curlN b U x := by
  have hA := contDiff_bDotN hb hU
  have i0 : Integrable fun x => η x * pd 0 (bDotN b U 1) x :=
    (hη.continuous.mul (continuous_pd_of_C1 (hA 1) 0)).integrable_of_hasCompactSupport
      hηc.mul_right
  have i1 : Integrable fun x => η x * pd 1 (bDotN b U 0) x :=
    (hη.continuous.mul (continuous_pd_of_C1 (hA 0) 1)).integrable_of_hasCompactSupport
      hηc.mul_right
  have j0 : Integrable fun x => pd 0 η x * bDotN b U 1 x :=
    ((continuous_pd_of_C1 hη 0).mul (hA 1).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hηc 0).mul_right
  have j1 : Integrable fun x => pd 1 η x * bDotN b U 0 x :=
    ((continuous_pd_of_C1 hη 1).mul (hA 0).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pd hηc 1).mul_right
  have e : (fun x => η x * curlN b U x) =
      fun x => η x * pd 0 (bDotN b U 1) x - η x * pd 1 (bDotN b U 0) x := by
    funext x; unfold curlN; ring
  rw [e, integral_sub i0 i1, integral_mul_pd_eq_neg hη hηc (hA 1),
    integral_mul_pd_eq_neg hη hηc (hA 0), lobeN, integral_sub j0 j1]
  ring

/-- `Σ_{i,ι} |∂ᵢ∂ₐU^α|`. -/
def nHessU (U : Fin 3 → E2 → ℝ) (x : E2) : ℝ := ∑ i : Fin 2, ∑ ι : Idx, |d2U U i ι x|

theorem hessSqU_eq (U : Fin 3 → E2 → ℝ) (x : E2) :
    hessSqU U x = ∑ i : Fin 2, ∑ ι : Idx, d2U U i ι x ^ 2 := by
  unfold hessSqU hessSq d2U
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]

theorem nHessU_le (U : Fin 3 → E2 → ℝ) (x : E2) : nHessU U x ≤ √12 * √(hessSqU U x) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 2 × Idx)))
    (f := fun p => |d2U U p.1 p.2 x|)
  have e1 : ∑ p ∈ (Finset.univ : Finset (Fin 2 × Idx)), |d2U U p.1 p.2 x| = nHessU U x := by
    rw [nHessU, ← Finset.sum_product']; rfl
  have e2 : ∑ p ∈ (Finset.univ : Finset (Fin 2 × Idx)), |d2U U p.1 p.2 x| ^ 2 = hessSqU U x := by
    rw [hessSqU_eq, ← Finset.sum_product']; simp
  rw [e1, e2] at h
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  rw [← Real.sqrt_mul (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  have : (0 : ℝ) ≤ nHessU U x := by unfold nHessU; positivity
  push_cast at h
  linarith

theorem abs_bDotN_le {b : E6 → E6} {B : ℝ} (hB : ∀ ι p, |bc6 b ι p| ≤ B) (U : Fin 3 → E2 → ℝ)
    (i : Fin 2) (x : E2) : |bDotN b U i x| ≤ B * ∑ ι : Idx, |d2U U i ι x| := by
  unfold bDotN
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun ι _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB ι _) (abs_nonneg _)

theorem continuous_d2U {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) (i : Fin 2)
    (ι : Idx) : Continuous (d2U U i ι) :=
  continuous_pd_of_C1 (contDiff_one_pd (hU ι.2) ι.1) i

theorem continuous_hessSqU {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) :
    Continuous (hessSqU U) := by
  have : hessSqU U = fun x => ∑ i : Fin 2, ∑ ι : Idx, d2U U i ι x ^ 2 := funext (hessSqU_eq U)
  rw [this]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun ι _ =>
    (continuous_d2U hU i ι).pow 2

/-- **[CC] Lemma 5.1(iii)**: `Λ_η(U)² ≤ 12B²L²|T| ∫_T |D²U|²`. -/
theorem sq_lobeN_le {b : E6 → E6} {B : ℝ} (hB : ∀ ι p, |bc6 b ι p| ≤ B) {η : E2 → ℝ} {L : ℝ}
    (hL : ∀ i x, |pd i η x| ≤ L) {T : Set E2} (hT : IsCompact T)
    (hηT : ∀ i x, x ∉ T → pd i η x = 0) {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) :
    lobeN b η U ^ 2 ≤ 12 * B ^ 2 * L ^ 2 * volume.real T * ∫ x in T, hessSqU U x := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 0)
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL 0 0)
  have hcs : Continuous fun x => √(hessSqU U x) := Real.continuous_sqrt.comp (continuous_hessSqU hU)
  have hpt : ∀ x, |pd 0 η x * bDotN b U 1 x - pd 1 η x * bDotN b U 0 x| ≤
      T.indicator (fun x => √12 * B * L * √(hessSqU U x)) x := by
    intro x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      have h1 := abs_bDotN_le hB U 1 x
      have h0 := abs_bDotN_le hB U 0 x
      have hn := nHessU_le U x
      have hsum : ∑ ι : Idx, |d2U U 1 ι x| + ∑ ι : Idx, |d2U U 0 ι x| = nHessU U x := by
        simp [nHessU, Fin.sum_univ_two, add_comm]
      calc _ ≤ |pd 0 η x * bDotN b U 1 x| + |pd 1 η x * bDotN b U 0 x| := abs_sub _ _
        _ ≤ L * (B * ∑ ι : Idx, |d2U U 1 ι x|) + L * (B * ∑ ι : Idx, |d2U U 0 ι x|) := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul (hL 0 x) h1 (abs_nonneg _) hL0)
            (mul_le_mul (hL 1 x) h0 (abs_nonneg _) hL0)
        _ = L * B * nHessU U x := by rw [← hsum]; ring
        _ ≤ L * B * (√12 * √(hessSqU U x)) := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = _ := by ring
    · rw [indicator_of_notMem hx, hηT 0 x hx, hηT 1 x hx]; simp
  have hint : Integrable (T.indicator fun x => √12 * B * L * √(hessSqU U x)) :=
    (integrable_indicator_iff hT.measurableSet).2
      ((continuous_const.mul hcs).continuousOn.integrableOn_compact hT)
  have habs : |lobeN b η U| ≤ √12 * B * L * ∫ x in T, √(hessSqU U x) := by
    unfold lobeN
    rw [abs_neg]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) hint
      (Eventually.of_forall hpt)).trans (le_of_eq ?_)
    rw [integral_indicator hT.measurableSet, integral_const_mul]
  have hcsq := sq_setIntegral_le hT hcs
  have hsq : ∀ x, √(hessSqU U x) ^ 2 = hessSqU U x := fun x => Real.sq_sqrt (hessSqU_nonneg U x)
  simp only [hsq] at hcsq
  have h12 : (√12 : ℝ) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  calc lobeN b η U ^ 2 = |lobeN b η U| ^ 2 := (sq_abs _).symm
    _ ≤ (√12 * B * L * ∫ x in T, √(hessSqU U x)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = 12 * B ^ 2 * L ^ 2 * (∫ x in T, √(hessSqU U x)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, h12]
    _ ≤ 12 * B ^ 2 * L ^ 2 * (volume.real T * ∫ x in T, hessSqU U x) :=
        mul_le_mul_of_nonneg_left hcsq (by positivity)
    _ = _ := by ring


/-! ### Variation of `Λ_η` ([CC] Lemma 5.1(iv)) -/

theorem clm_apply_E6 (L : E6 →L[ℝ] ℝ) (v : E6) :
    L v = ∑ κ : Idx, L (EuclideanSpace.single κ 1) * v κ := by
  conv_lhs => rw [← (EuclideanSpace.basisFun Idx ℝ).sum_repr v]
  simp [map_sum, mul_comm]

/-- `DV + εDZ`. -/
def segPN (V Z : Fin 3 → E2 → ℝ) (ε : ℝ) (x : E2) : E6 := gradU V x + ε • gradU Z x

/-- `∂ᵢ∂ₐ(V + εZ)^α`. -/
def segW (V Z : Fin 3 → E2 → ℝ) (ε : ℝ) (i : Fin 2) (ι : Idx) (x : E2) : ℝ :=
  d2U V i ι x + ε * d2U Z i ι x

/-- `b(DW_ε)·∂ᵢDW_ε` for `W_ε = V + εZ`. -/
def segDotN (b : E6 → E6) (V Z : Fin 3 → E2 → ℝ) (ε : ℝ) (i : Fin 2) (x : E2) : ℝ :=
  ∑ ι : Idx, bc6 b ι (segPN V Z ε x) * segW V Z ε i ι x

/-- `Db_ι(p)[DZ]`. -/
def dbzN (b : E6 → E6) (Z : Fin 3 → E2 → ℝ) (ι : Idx) (p : E6) (x : E2) : ℝ :=
  ∑ κ : Idx, pd6 κ (bc6 b ι) p * gradU Z x κ

/-- `∂_ε segDotN`. -/
def segDotN' (b : E6 → E6) (V Z : Fin 3 → E2 → ℝ) (ε : ℝ) (i : Fin 2) (x : E2) : ℝ :=
  ∑ ι : Idx, (dbzN b Z ι (segPN V Z ε x) x * segW V Z ε i ι x +
    bc6 b ι (segPN V Z ε x) * d2U Z i ι x)

/-- `b(DW_ε)·DZ`. -/
def segAN (b : E6 → E6) (V Z : Fin 3 → E2 → ℝ) (ε : ℝ) (x : E2) : ℝ :=
  ∑ ι : Idx, bc6 b ι (segPN V Z ε x) * gradU Z x ι

/-- `Ω(p)[X, Y] = Σ (∂_ι b_κ - ∂_κ b_ι)(p) X_ι Y_κ`. -/
def omegaN (b : E6 → E6) (p : E6) (X Y : Idx → ℝ) : ℝ :=
  ∑ ι : Idx, ∑ κ : Idx, (pd6 ι (bc6 b κ) p - pd6 κ (bc6 b ι) p) * X ι * Y κ

theorem gradU_seg {V Z : Fin 3 → E2 → ℝ} (hV : ∀ α, Differentiable ℝ (V α))
    (hZ : ∀ α, Differentiable ℝ (Z α)) (ε : ℝ) :
    gradU (fun α y => V α y + ε * Z α y) = segPN V Z ε := by
  funext x; ext ι
  simp only [segPN, gradU, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
  rw [pd_add (hV _) ((hZ _).const_mul ε), pd_const_mul ε (hZ _)]

theorem d2U_seg {V Z : Fin 3 → E2 → ℝ} (hV : ∀ α, ContDiff ℝ 2 (V α))
    (hZ : ∀ α, ContDiff ℝ 2 (Z α)) (ε : ℝ) (i : Fin 2) (ι : Idx) (x : E2) :
    d2U (fun α y => V α y + ε * Z α y) i ι x = segW V Z ε i ι x := by
  have hv1 := fun α => (hV α).differentiable (by norm_num)
  have hz1 := fun α => (hZ α).differentiable (by norm_num)
  have hpv := (contDiff_one_pd (hV ι.2) ι.1).differentiable one_ne_zero
  have hpz := (contDiff_one_pd (hZ ι.2) ι.1).differentiable one_ne_zero
  unfold d2U segW
  rw [pd_lin (hv1 ι.2) (hz1 ι.2), pd_lin hpv hpz]; rfl

theorem lobeN_seg {b : E6 → E6} (η : E2 → ℝ) {V Z : Fin 3 → E2 → ℝ}
    (hV : ∀ α, ContDiff ℝ 2 (V α)) (hZ : ∀ α, ContDiff ℝ 2 (Z α)) (ε : ℝ) :
    lobeN b η (fun α y => V α y + ε * Z α y) =
      -∫ x, (pd 0 η x * segDotN b V Z ε 1 x - pd 1 η x * segDotN b V Z ε 0 x) := by
  have hb : ∀ i x, bDotN b (fun α y => V α y + ε * Z α y) i x = segDotN b V Z ε i x := by
    intro i x
    simp only [bDotN, segDotN, gradU_seg (fun α => (hV α).differentiable (by norm_num))
      (fun α => (hZ α).differentiable (by norm_num)), d2U_seg hV hZ]
  simp only [lobeN, hb]

theorem hasDerivAt_segDotN {b : E6 → E6} (hb : ContDiff ℝ 1 b) (V Z : Fin 3 → E2 → ℝ)
    (i : Fin 2) (x : E2) (ε : ℝ) :
    HasDerivAt (fun ε => segDotN b V Z ε i x) (segDotN' b V Z ε i x) ε := by
  have hp : HasDerivAt (fun ε => segPN V Z ε x) (gradU Z x) ε := by
    have := ((hasDerivAt_id ε).smul_const (gradU Z x)).const_add (gradU V x)
    simpa [segPN] using this
  have hba : ∀ ι, HasDerivAt (fun ε => bc6 b ι (segPN V Z ε x))
      (dbzN b Z ι (segPN V Z ε x) x) ε := fun ι => by
    have h := ((differentiable_bc6 hb ι) (segPN V Z ε x)).hasFDerivAt.comp_hasDerivAt ε hp
    exact h.congr_deriv (by rw [clm_apply_E6]; rfl)
  have hl : ∀ ι, HasDerivAt (fun ε => segW V Z ε i ι x) (d2U Z i ι x) ε := fun ι => by
    simpa [segW] using ((hasDerivAt_id ε).mul_const (d2U Z i ι x)).const_add (d2U V i ι x)
  have := HasDerivAt.fun_sum (u := Finset.univ) fun ι _ => (hba ι).mul (hl ι)
  exact this.congr_deriv rfl

/-- `∂_ε(b(Φ_ε)·∂ᵢΦ_ε) = ∂ᵢ(b(Φ_ε)·DZ) + Ω(Φ_ε)[DZ, ∂ᵢΦ_ε]`. -/
theorem segDotN'_eq {b : E6 → E6} (hb : ContDiff ℝ 1 b) {V Z : Fin 3 → E2 → ℝ}
    (hV : ∀ α, ContDiff ℝ 2 (V α)) (hZ : ∀ α, ContDiff ℝ 2 (Z α)) (ε : ℝ) (i : Fin 2) (x : E2) :
    segDotN' b V Z ε i x = pd i (segAN b V Z ε) x +
      omegaN b (segPN V Z ε x) (fun ι => gradU Z x ι) (fun κ => segW V Z ε i κ x) := by
  have hv1 := fun α => (hV α).differentiable (by norm_num)
  have hz1 := fun α => (hZ α).differentiable (by norm_num)
  have hW : ∀ α, ContDiff ℝ 2 (fun y => V α y + ε * Z α y) := fun α =>
    (hV α).add (contDiff_const.mul (hZ α))
  have hd : ∀ ι, Differentiable ℝ (fun y => bc6 b ι (segPN V Z ε y)) := fun ι => by
    rw [← gradU_seg hv1 hz1 ε]
    exact fun y => ((differentiable_bc6 hb ι) _).comp y (hasFDerivAt_gradU hW y).differentiableAt
  have hpz : ∀ ι : Idx, Differentiable ℝ (fun y => gradU Z y ι) := fun ι =>
    (contDiff_one_pd (hZ ι.2) ι.1).differentiable one_ne_zero
  have hc : ∀ ι, pd i (fun y => bc6 b ι (segPN V Z ε y)) x =
      ∑ κ : Idx, pd6 κ (bc6 b ι) (segPN V Z ε x) * segW V Z ε i κ x := fun ι => by
    have := pd_comp_gradU (differentiable_bc6 hb ι) hW i x
    rw [gradU_seg hv1 hz1 ε] at this
    rw [this]
    exact Finset.sum_congr rfl fun κ _ => by rw [d2U_seg hV hZ]
  have hA : pd i (segAN b V Z ε) x = ∑ ι : Idx,
      (pd i (fun y => bc6 b ι (segPN V Z ε y)) x * gradU Z x ι +
        bc6 b ι (segPN V Z ε x) * d2U Z i ι x) := by
    unfold segAN
    rw [pd_finsum (f := fun ι y => bc6 b ι (segPN V Z ε y) * gradU Z y ι) Finset.univ
      (fun ι _ => (hd ι).mul (hpz ι))]
    exact Finset.sum_congr rfl fun ι _ => by rw [pd_mul (hd ι) (hpz ι)]; rfl
  rw [hA]
  set p := segPN V Z ε x
  set W : Idx → ℝ := fun κ => segW V Z ε i κ x
  set DZ : Idx → ℝ := fun ι => gradU Z x ι
  set A := ∑ ι : Idx, ∑ κ : Idx, pd6 ι (bc6 b κ) p * DZ ι * W κ
  set C := ∑ ι : Idx, ∑ κ : Idx, pd6 κ (bc6 b ι) p * DZ ι * W κ
  have h1 : ∑ ι : Idx, dbzN b Z ι p x * W ι = A := by
    simp only [dbzN, Finset.sum_mul, A]
    rw [Finset.sum_comm]
  have h2 : ∑ ι : Idx, (∑ κ : Idx, pd6 κ (bc6 b ι) p * W κ) * DZ ι = C := by
    simp only [Finset.sum_mul, C]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h3 : omegaN b p DZ W = A - C := by
    simp only [omegaN, sub_mul, Finset.sum_sub_distrib, A, C]
  simp only [segDotN', hc, Finset.sum_add_distrib]
  change ∑ ι : Idx, dbzN b Z ι p x * W ι + _ =
    ∑ ι : Idx, (∑ κ : Idx, pd6 κ (bc6 b ι) p * W κ) * DZ ι
    + _ + omegaN b p DZ W
  rw [h1, h2, h3]; ring



/-- `Σ_ι |∂ₐZ^α|`. -/
def nGradU (Z : Fin 3 → E2 → ℝ) (x : E2) : ℝ := ∑ ι : Idx, |gradU Z x ι|

theorem abs_omegaN_le {b : E6 → E6} {B' : ℝ} (hB' : ∀ κ ι p, |pd6 κ (bc6 b ι) p| ≤ B')
    (p : E6) (X Y : Idx → ℝ) :
    |omegaN b p X Y| ≤ 2 * B' * (∑ ι : Idx, |X ι|) * ∑ κ : Idx, |Y κ| := by
  have e : 2 * B' * (∑ ι : Idx, |X ι|) * ∑ κ : Idx, |Y κ| =
      ∑ ι : Idx, ∑ κ : Idx, 2 * B' * |X ι| * |Y κ| := by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; ring_nf
  rw [e]
  unfold omegaN
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ι _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun κ _ => ?_))
  rw [abs_mul, abs_mul]
  have h : |pd6 ι (bc6 b κ) p - pd6 κ (bc6 b ι) p| ≤ 2 * B' := by
    have := hB' ι κ p; have := hB' κ ι p
    refine (abs_sub _ _).trans ?_; linarith
  have := mul_le_mul_of_nonneg_right h (abs_nonneg (X ι))
  nlinarith [mul_le_mul_of_nonneg_right this (abs_nonneg (Y κ)), abs_nonneg (X ι),
    abs_nonneg (Y κ)]

theorem abs_dbzN_le {b : E6 → E6} {B' : ℝ} (hB' : ∀ κ ι p, |pd6 κ (bc6 b ι) p| ≤ B')
    (Z : Fin 3 → E2 → ℝ) (ι : Idx) (p : E6) (x : E2) : |dbzN b Z ι p x| ≤ B' * nGradU Z x := by
  unfold dbzN nGradU
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun κ _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB' κ ι p) (abs_nonneg _)

/-- The dominating function for `∂_ε` of the integrand, for `|ε| ≤ E`. -/
def segBoundN (B B' E : ℝ) (V Z : Fin 3 → E2 → ℝ) (x : E2) : ℝ :=
  ∑ i : Fin 2, ∑ ι : Idx, (B' * nGradU Z x * (|d2U V i ι x| + E * |d2U Z i ι x|) +
    B * |d2U Z i ι x|)

theorem abs_segDotN'_le {b : E6 → E6} {B B' : ℝ} (hB : ∀ ι p, |bc6 b ι p| ≤ B)
    (hB' : ∀ κ ι p, |pd6 κ (bc6 b ι) p| ≤ B') (V Z : Fin 3 → E2 → ℝ) {ε E : ℝ} (hε : |ε| ≤ E)
    (i : Fin 2) (x : E2) : |segDotN' b V Z ε i x| ≤ segBoundN B B' E V Z x := by
  have hB'0 : 0 ≤ B' := le_trans (abs_nonneg _) (hB' 0 0 0)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 0)
  have hE : 0 ≤ E := le_trans (abs_nonneg _) hε
  have hn : 0 ≤ nGradU Z x := by unfold nGradU; positivity
  have term : ∀ ι, |dbzN b Z ι (segPN V Z ε x) x * segW V Z ε i ι x +
      bc6 b ι (segPN V Z ε x) * d2U Z i ι x| ≤
      B' * nGradU Z x * (|d2U V i ι x| + E * |d2U Z i ι x|) + B * |d2U Z i ι x| := fun ι => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine mul_le_mul (abs_dbzN_le hB' Z ι _ x) ?_ (abs_nonneg _) (by positivity)
      unfold segW
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hε (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB ι _) (abs_nonneg _)
  have hnn : ∀ j ι, 0 ≤ B' * nGradU Z x * (|d2U V j ι x| + E * |d2U Z j ι x|) +
      B * |d2U Z j ι x| := fun j ι => by positivity
  unfold segDotN'
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ι : Idx, (B' * nGradU Z x * (|d2U V i ι x| + E * |d2U Z i ι x|) +
          B * |d2U Z i ι x|) := Finset.sum_le_sum fun ι _ => term ι
    _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ ι : Idx, (B' * nGradU Z x *
          (|d2U V j ι x| + E * |d2U Z j ι x|) + B * |d2U Z j ι x|))
          (fun j _ => Finset.sum_nonneg fun ι _ => hnn j ι) (Finset.mem_univ i)

theorem continuous_gradU_apply {Z : Fin 3 → E2 → ℝ} (hZ : ∀ α, ContDiff ℝ 1 (Z α)) (ι : Idx) :
    Continuous fun x => gradU Z x ι :=
  continuous_pd_of_C1 (hZ ι.2) ι.1

theorem continuous_gradU {Z : Fin 3 → E2 → ℝ} (hZ : ∀ α, ContDiff ℝ 1 (Z α)) :
    Continuous (gradU Z) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ι => continuous_gradU_apply hZ ι)

theorem continuous_segPN {V Z : Fin 3 → E2 → ℝ} (hV : ∀ α, ContDiff ℝ 1 (V α))
    (hZ : ∀ α, ContDiff ℝ 1 (Z α)) (ε : ℝ) : Continuous (segPN V Z ε) :=
  (continuous_gradU hV).add ((continuous_gradU hZ).const_smul ε)

theorem continuous_nGradU {Z : Fin 3 → E2 → ℝ} (hZ : ∀ α, ContDiff ℝ 1 (Z α)) :
    Continuous (nGradU Z) :=
  continuous_finsetSum _ fun ι _ => (continuous_gradU_apply hZ ι).abs

theorem continuous_nHessU {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) :
    Continuous (nHessU U) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun ι _ => (continuous_d2U hU i ι).abs

theorem continuous_segW {V Z : Fin 3 → E2 → ℝ} (hV : ∀ α, ContDiff ℝ 2 (V α))
    (hZ : ∀ α, ContDiff ℝ 2 (Z α)) (ε : ℝ) (i : Fin 2) (ι : Idx) :
    Continuous fun x => segW V Z ε i ι x :=
  (continuous_d2U hV i ι).add (continuous_const.mul (continuous_d2U hZ i ι))

theorem continuous_segDotN {b : E6 → E6} (hb : ContDiff ℝ 1 b) {V Z : Fin 3 → E2 → ℝ}
    (hV : ∀ α, ContDiff ℝ 2 (V α)) (hZ : ∀ α, ContDiff ℝ 2 (Z α)) (ε : ℝ) (i : Fin 2) :
    Continuous (segDotN b V Z ε i) := by
  have hp := continuous_segPN (fun α => (hV α).of_le (by norm_num))
    (fun α => (hZ α).of_le (by norm_num)) ε
  exact continuous_finsetSum _ fun ι _ =>
    ((contDiff_bc6 hb ι).continuous.comp hp).mul (continuous_segW hV hZ ε i ι)

theorem continuous_segDotN' {b : E6 → E6} (hb : ContDiff ℝ 1 b) {V Z : Fin 3 → E2 → ℝ}
    (hV : ∀ α, ContDiff ℝ 2 (V α)) (hZ : ∀ α, ContDiff ℝ 2 (Z α)) (ε : ℝ) (i : Fin 2) :
    Continuous (segDotN' b V Z ε i) := by
  have hp := continuous_segPN (fun α => (hV α).of_le (by norm_num))
    (fun α => (hZ α).of_le (by norm_num)) ε
  have hdb : ∀ ι, Continuous fun x => dbzN b Z ι (segPN V Z ε x) x := fun ι =>
    continuous_finsetSum _ fun κ _ =>
      ((continuous_pd_of_C1' (contDiff_bc6 hb ι) κ).comp hp).mul
        (continuous_gradU_apply (fun α => (hZ α).of_le (by norm_num)) κ)
  exact continuous_finsetSum _ fun ι _ => ((hdb ι).mul (continuous_segW hV hZ ε i ι)).add
    (((contDiff_bc6 hb ι).continuous.comp hp).mul (continuous_d2U hZ i ι))

theorem contDiff_segAN {b : E6 → E6} (hb : ContDiff ℝ 1 b) {V Z : Fin 3 → E2 → ℝ}
    (hV : ∀ α, ContDiff ℝ 2 (V α)) (hZ : ∀ α, ContDiff ℝ 2 (Z α)) (ε : ℝ) :
    ContDiff ℝ 1 (segAN b V Z ε) := by
  have hW : ∀ α, ContDiff ℝ 2 (fun y => V α y + ε * Z α y) := fun α =>
    (hV α).add (contDiff_const.mul (hZ α))
  have hg : ContDiff ℝ 1 (segPN V Z ε) := by
    rw [← gradU_seg (fun α => (hV α).differentiable (by norm_num))
      (fun α => (hZ α).differentiable (by norm_num)) ε]
    exact contDiff_gradU (n := 1) fun α => hW α
  unfold segAN
  exact ContDiff.sum fun ι _ => ((contDiff_bc6 hb ι).comp hg).mul (contDiff_one_pd (hZ ι.2) ι.1)

/-- **[CC] Lemma 5.1(iv)** (integrated along the segment from `V` to `U`):
`|Λ_η(U) - Λ_η(V)| ≤ 2‖Db‖ ∫ |∇η| |D(U - V)| (|D²U| + |D²V|)`. -/
theorem abs_lobeN_sub_le {b : E6 → E6} (hb : ContDiff ℝ 1 b) {B B' : ℝ}
    (hB : ∀ ι p, |bc6 b ι p| ≤ B) (hB' : ∀ κ ι p, |pd6 κ (bc6 b ι) p| ≤ B') {η : E2 → ℝ}
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) {U V : Fin 3 → E2 → ℝ}
    (hU : ∀ α, ContDiff ℝ 2 (U α)) (hV : ∀ α, ContDiff ℝ 2 (V α)) :
    |lobeN b η U - lobeN b η V| ≤ 2 * B' *
      ∫ x, nGrad η x * nGradU (fun α y => U α y - V α y) x * (nHessU U x + nHessU V x) := by
  set Z : Fin 3 → E2 → ℝ := fun α y => U α y - V α y with hZdef
  have hZ : ∀ α, ContDiff ℝ 2 (Z α) := fun α => (hU α).sub (hV α)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have cη : ∀ i, Continuous (pd i η) := fun i => continuous_pd_of_C1 hη1 i
  set F : ℝ → E2 → ℝ := fun ε x =>
    pd 0 η x * segDotN b V Z ε 1 x - pd 1 η x * segDotN b V Z ε 0 x with hF
  set F' : ℝ → E2 → ℝ := fun ε x =>
    pd 0 η x * segDotN' b V Z ε 1 x - pd 1 η x * segDotN' b V Z ε 0 x with hF'
  have cF : ∀ ε, Continuous (F ε) := fun ε =>
    ((cη 0).mul (continuous_segDotN hb hV hZ ε 1)).sub
      ((cη 1).mul (continuous_segDotN hb hV hZ ε 0))
  have cF' : ∀ ε, Continuous (F' ε) := fun ε =>
    ((cη 0).mul (continuous_segDotN' hb hV hZ ε 1)).sub
      ((cη 1).mul (continuous_segDotN' hb hV hZ ε 0))
  have sF : ∀ ε, HasCompactSupport (F ε) := fun ε =>
    (hasCompactSupport_pd hηc 0).mul_right.sub (hasCompactSupport_pd hηc 1).mul_right
  set g : ℝ → ℝ := fun ε => ∫ x, F ε x with hg
  have hlu : lobeN b η U = -g 1 := by
    have := lobeN_seg (b := b) η hV hZ 1
    rwa [show (fun α y => V α y + 1 * Z α y) = U by funext α y; simp [hZdef]] at this
  have hlv : lobeN b η V = -g 0 := by
    have := lobeN_seg (b := b) η hV hZ 0
    rwa [show (fun α y => V α y + 0 * Z α y) = V by funext α y; simp] at this
  have hderiv : ∀ ε₀, HasDerivAt g (∫ x, F' ε₀ x) ε₀ := fun ε₀ => by
    set E := |ε₀| + 1
    have hbd : Continuous fun x => nGrad η x * segBoundN B B' E V Z x := by
      have hnz := continuous_nGradU (fun α => (hZ α).of_le (by norm_num))
      refine ((cη 0).abs.add (cη 1).abs).mul ?_
      unfold segBoundN
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun ι _ => ?_
      exact ((continuous_const.mul hnz).mul ((continuous_d2U hV i ι).abs.add
        (continuous_const.mul (continuous_d2U hZ i ι).abs))).add
        (continuous_const.mul (continuous_d2U hZ i ι).abs)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x =>
      nGrad η x * segBoundN B B' E V Z x) (Metric.ball_mem_nhds ε₀ one_pos)
      (Eventually.of_forall fun ε => (cF ε).aestronglyMeasurable)
      ((cF ε₀).integrable_of_hasCompactSupport (sF ε₀)) (cF' ε₀).aestronglyMeasurable
      (Eventually.of_forall fun x ε hε => ?_)
      (hbd.integrable_of_hasCompactSupport (hasCompactSupport_nGrad hηc).mul_right)
      (Eventually.of_forall fun x ε _ => ?_)).2
    · have hεE : |ε| ≤ E := by
        have := abs_sub_abs_le_abs_sub ε ε₀
        rw [Metric.mem_ball, Real.dist_eq] at hε; simp only [E]; linarith
      have h1 := abs_segDotN'_le hB hB' V Z hεE 1 x
      have h0 := abs_segDotN'_le hB hB' V Z hεE 0 x
      simp only [hF', Real.norm_eq_abs, nGrad]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h0 (abs_nonneg _))
    · exact ((hasDerivAt_segDotN hb V Z 1 x ε).const_mul (pd 0 η x)).sub
        ((hasDerivAt_segDotN hb V Z 0 x ε).const_mul (pd 1 η x))
  obtain ⟨c, hc, hcg⟩ := exists_hasDerivAt_eq_slope g (fun ε => ∫ x, F' ε x) zero_lt_one
    (fun ε _ => (hderiv ε).continuousAt.continuousWithinAt) (fun ε _ => hderiv ε)
  have hdiff : lobeN b η U - lobeN b η V = -∫ x, F' c x := by
    rw [hlu, hlv, hcg]; ring
  have hc01 : 0 ≤ c ∧ c ≤ 1 := ⟨hc.1.le, hc.2.le⟩
  set R : Fin 2 → E2 → ℝ := fun i x =>
    omegaN b (segPN V Z c x) (fun ι => gradU Z x ι) (fun κ => segW V Z c i κ x) with hR
  have hA := contDiff_segAN hb hV hZ c
  have cR : ∀ i, Continuous (R i) := fun i => by
    have hp := continuous_segPN (fun α => (hV α).of_le (by norm_num))
      (fun α => (hZ α).of_le (by norm_num)) c
    have hz1 := continuous_gradU_apply (fun α => (hZ α).of_le (by norm_num))
    simp only [hR, omegaN]
    refine continuous_finsetSum _ fun ι _ => continuous_finsetSum _ fun κ _ => ?_
    exact ((((continuous_pd_of_C1' (contDiff_bc6 hb κ) ι).comp hp).sub
      ((continuous_pd_of_C1' (contDiff_bc6 hb ι) κ).comp hp)).mul (hz1 ι)).mul
      (continuous_segW hV hZ c i κ)
  have i1 : Integrable fun x => pd 0 η x * pd 1 (segAN b V Z c) x -
      pd 1 η x * pd 0 (segAN b V Z c) x :=
    (((cη 0).mul (continuous_pd_of_C1 hA 1)).sub ((cη 1).mul (continuous_pd_of_C1 hA 0))
      ).integrable_of_hasCompactSupport
      ((hasCompactSupport_pd hηc 0).mul_right.sub (hasCompactSupport_pd hηc 1).mul_right)
  have i2 : Integrable fun x => pd 0 η x * R 1 x - pd 1 η x * R 0 x :=
    (((cη 0).mul (cR 1)).sub ((cη 1).mul (cR 0))).integrable_of_hasCompactSupport
      ((hasCompactSupport_pd hηc 0).mul_right.sub (hasCompactSupport_pd hηc 1).mul_right)
  have hsplit : ∫ x, F' c x = ∫ x, (pd 0 η x * R 1 x - pd 1 η x * R 0 x) := by
    have e : F' c = fun x => (pd 0 η x * pd 1 (segAN b V Z c) x -
        pd 1 η x * pd 0 (segAN b V Z c) x) + (pd 0 η x * R 1 x - pd 1 η x * R 0 x) := by
      funext x
      simp only [hF', segDotN'_eq hb hV hZ, hR]
      ring
    rw [e, integral_add i1 i2, integral_curl_pd hη hηc hA, zero_add]
  -- the bound
  have hW_le : ∀ i κ x, |segW V Z c i κ x| ≤ |d2U U i κ x| + |d2U V i κ x| := fun i κ x => by
    have hdu := (contDiff_one_pd (hU κ.2) κ.1).differentiable one_ne_zero
    have hdv := (contDiff_one_pd (hV κ.2) κ.1).differentiable one_ne_zero
    have hu1 := (hU κ.2).differentiable (by norm_num)
    have hv1 := (hV κ.2).differentiable (by norm_num)
    have hz : d2U Z i κ x = d2U U i κ x - d2U V i κ x := by
      unfold d2U
      rw [show pd κ.1 (Z κ.2) = fun y => pd κ.1 (U κ.2) y - pd κ.1 (V κ.2) y from
        funext fun y => pd_sub hu1 hv1 κ.1 y, pd_sub hdu hdv]
    have e : segW V Z c i κ x = (1 - c) * d2U V i κ x + c * d2U U i κ x := by
      simp only [segW, hz]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - c), abs_of_nonneg hc01.1]
    nlinarith [abs_nonneg (d2U V i κ x), abs_nonneg (d2U U i κ x)]
  have hB'0 : 0 ≤ B' := le_trans (abs_nonneg _) (hB' 0 0 0)
  have hrow : ∀ (W : Fin 3 → E2 → ℝ) (i : Fin 2) x,
      ∑ κ : Idx, |d2U W i κ x| ≤ nHessU W x := fun W i x => by
    have := Finset.single_le_sum (f := fun j => ∑ κ : Idx, |d2U W j κ x|)
      (fun j _ => Finset.sum_nonneg fun κ _ => abs_nonneg _) (Finset.mem_univ i)
    simpa [nHessU] using this
  have hR_le : ∀ i x, |R i x| ≤ 2 * B' * nGradU Z x * (nHessU U x + nHessU V x) := fun i x => by
    have hs : ∑ κ : Idx, |segW V Z c i κ x| ≤ nHessU U x + nHessU V x := by
      calc _ ≤ ∑ κ : Idx, (|d2U U i κ x| + |d2U V i κ x|) :=
            Finset.sum_le_sum fun κ _ => hW_le i κ x
        _ = _ + _ := Finset.sum_add_distrib
        _ ≤ _ := add_le_add (hrow U i x) (hrow V i x)
    have h := abs_omegaN_le hB' (segPN V Z c x) (fun ι => gradU Z x ι)
      (fun κ => segW V Z c i κ x)
    have hn : 0 ≤ nGradU Z x := by unfold nGradU; positivity
    calc |R i x| ≤ 2 * B' * nGradU Z x * ∑ κ : Idx, |segW V Z c i κ x| := h
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hpt : ∀ x, |pd 0 η x * R 1 x - pd 1 η x * R 0 x| ≤
      2 * B' * (nGrad η x * nGradU Z x * (nHessU U x + nHessU V x)) := fun x => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (pd 0 η x), abs_mul (pd 1 η x)]
    have h1 := hR_le 1 x
    have h0 := hR_le 0 x
    rw [show nGrad η x = |pd 0 η x| + |pd 1 η x| from rfl]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (pd 0 η x)),
      mul_le_mul_of_nonneg_left h0 (abs_nonneg (pd 1 η x))]
  have hint : Integrable fun x => nGrad η x * nGradU Z x * (nHessU U x + nHessU V x) := by
    have cz := continuous_nGradU (fun α => (hZ α).of_le (by norm_num))
    exact ((((cη 0).abs.add (cη 1).abs).mul cz).mul ((continuous_nHessU hU).add
      (continuous_nHessU hV))).integrable_of_hasCompactSupport
      (hasCompactSupport_nGrad hηc).mul_right.mul_right
  rw [hdiff, abs_neg, hsplit, ← integral_const_mul]
  exact (abs_integral_le_integral_abs).trans (integral_mono i2.abs (hint.const_mul _) hpt)

end ClampedCone
