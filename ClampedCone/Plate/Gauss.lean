/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Lobe.RadialCurl
/-!
# The vector field for plates and Gauss' formula ([CC] §7.1, Lemma 7.1)

The field `b = Dnᵀ b₀(n)` (`bP`) with the unnormalized normal `n(p,q) = p × q` (`NP`), and
`Z(p,q) = curl b₀(p×q) · (p×q)` (`ZP`), on `K = {|p|² + |q|² ≤ 5}`. `lineIntegral_bP` is [CC]
(7.1) on the cone, `curlN_bP` computes `S(Φ)[∂₁Φ, ∂₂Φ]`, and `gauss_formula` is [CC] Lemma 7.1
for `b₀` with radial curl on the shell `{1/2 ≤ |e| ≤ 3}`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace ClampedCone

/-- `b(P) = Dn(P)ᵀ b₀(n(P))`. -/
def bP (b₀ : E3 → E3) : E6 → E6 := pullback NP b₀

/-- `Z(P) = curl b₀(n(P)) · n(P)`. -/
def ZP (b₀ : E3 → E3) (P : E6) : ℝ := ⟪curl3 b₀ (NP P), NP P⟫

theorem contDiff_curl3 {b₀ : E3 → E3} (hb₀ : ContDiff ℝ ∞ b₀) : ContDiff ℝ ∞ (curl3 b₀) := by
  have hpd : ∀ d c, ContDiff ℝ ∞ (pd3 d (bc3 b₀ c)) := fun d c =>
    ((((EuclideanSpace.proj c : E3 →L[ℝ] ℝ).contDiff.comp hb₀).fderiv_right (m := ∞)
      (by simp))).clm_apply contDiff_const
  unfold curl3
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
    (contDiff_pi.2 fun i => ?_)
  fin_cases i <;> simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      exact (hpd _ _).sub (hpd _ _)

theorem contDiff_bP {b₀ : E3 → E3} (hb₀ : ContDiff ℝ ∞ b₀) : ContDiff ℝ ∞ (bP b₀) :=
  contDiff_pullback (contDiff_NP (n := ∞)) hb₀ (by simp)

theorem contDiff_ZP {b₀ : E3 → E3} (hb₀ : ContDiff ℝ ∞ b₀) : ContDiff ℝ ∞ (ZP b₀) :=
  ((contDiff_curl3 hb₀).comp contDiff_NP).inner ℝ contDiff_NP

/-- [CC] (7.1): `b(Φ) · ∂ᵢΦ = b₀(n) · ∂ᵢn` along `Φ = DU`; on the cone, the line integral of
`bP b₀` along the gradient loop is that of `b₀` along the loop of normals. -/
theorem lineIntegral_bP (C : NLCone) (b₀ : E3 → E3) :
    lineIntegral (bP b₀) (fun θ => gradU C.y (circ θ)) = lineIntegral b₀ (normalLoop C) := by
  unfold lineIntegral
  refine intervalIntegral.integral_congr fun θ _ => ?_
  obtain ⟨V, hV⟩ := hasDerivAt_yLoop C θ
  have hn : HasDerivAt (fun t => NP (yLoop C t)) (fderiv ℝ NP (yLoop C θ) V) θ :=
    (((contDiff_NP (n := 1)).differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt θ hV
  have he : (fun t => NP (yLoop C t)) = normalLoop C := funext (NP_yLoop C)
  rw [he] at hn
  change ⟪bP b₀ (yLoop C θ), deriv (yLoop C) θ⟫ = _
  rw [hV.deriv, hn.deriv, bP, inner_pullback, NP_yLoop]

/-! ### The curl of the plate field -/

/-- `n_c = N(DU)_c`. -/
def NcU (U : Fin 3 → E2 → ℝ) (c : Fin 3) (y : E2) : ℝ := NP (gradU U y) c

/-- `b₀(n)·∂ᵢn`. -/
def betaP (b₀ : E3 → E3) (U : Fin 3 → E2 → ℝ) (i : Fin 2) (y : E2) : ℝ :=
  ∑ c, bc3 b₀ c (NP (gradU U y)) * pd i (NcU U c) y

theorem NP_apply_fderiv (P : E6) (κ : Idx) (c : Fin 3) :
    pd6 κ (fun Q => NP Q c) P = fderiv ℝ NP P (EuclideanSpace.single κ 1) c := by
  unfold pd6
  have h := (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).hasFDerivAt.comp P
    (((contDiff_NP (n := 1)).differentiable one_ne_zero) P).hasFDerivAt
  rw [show (fun Q => NP Q c) = (EuclideanSpace.proj c : E3 →L[ℝ] ℝ) ∘ NP from rfl, h.fderiv]
  rfl

theorem differentiable_NP_comp (c : Fin 3) : Differentiable ℝ (fun Q : E6 => NP Q c) :=
  ((EuclideanSpace.proj c : E3 →L[ℝ] ℝ).contDiff.comp (contDiff_NP (n := 1))).differentiable
    one_ne_zero

/-- [CC] (7.1): `b(Φ)·∂ᵢΦ = b₀(n)·∂ᵢn`. -/
theorem bDotN_bP (b₀ : E3 → E3) {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) (i : Fin 2)
    (y : E2) : bDotN (bP b₀) U i y = betaP b₀ U i y := by
  have hν : ∀ c, pd i (NcU U c) y =
      ∑ κ : Idx, pd6 κ (fun Q => NP Q c) (gradU U y) * d2U U i κ y := fun c =>
    pd_comp_gradU (differentiable_NP_comp c) hU i y
  have hb : ∀ κ, bc6 (bP b₀) κ (gradU U y) =
      ∑ c, bc3 b₀ c (NP (gradU U y)) * pd6 κ (fun Q => NP Q c) (gradU U y) := fun κ => by
    simp only [bc6, bP, pullback, PiLp.toLp_apply, NP_apply_fderiv, bc3, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [bDotN, hb, betaP, hν, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun κ _ => by ring

theorem contDiff_NcU {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 3 (U α)) (c : Fin 3) :
    ContDiff ℝ 2 (NcU U c) :=
  ((EuclideanSpace.proj c : E3 →L[ℝ] ℝ).contDiff.comp contDiff_NP).comp
    (contDiff_gradU (n := 2) fun α => hU α)

theorem NP_gradU_eq' (U : Fin 3 → E2 → ℝ) (y : E2) :
    NP (gradU U y) = WithLp.toLp 2 fun d => NcU U d y := rfl

/-- `∂₀(b₀(n)·∂₁n) - ∂₁(b₀(n)·∂₀n)`, in components. -/
theorem pd_betaP_sub {b₀ : E3 → E3} (hb₀ : ContDiff ℝ ∞ b₀) {U : Fin 3 → E2 → ℝ}
    (hU : ∀ α, ContDiff ℝ 3 (U α)) (x : E2) :
    pd 0 (betaP b₀ U 1) x - pd 1 (betaP b₀ U 0) x =
      ∑ c, ∑ d, (pd3 d (bc3 b₀ c) (NP (gradU U x)) - pd3 c (bc3 b₀ d) (NP (gradU U x))) *
        pd 0 (NcU U d) x * pd 1 (NcU U c) x := by
  have hν := contDiff_NcU hU
  have hνd : ∀ d, Differentiable ℝ (NcU U d) := fun d => (hν d).differentiable (by norm_num)
  have hbc : ∀ c, Differentiable ℝ (bc3 b₀ c) := fun c =>
    (((EuclideanSpace.proj c : E3 →L[ℝ] ℝ).contDiff.comp hb₀).differentiable (by simp))
  have hbf : ∀ c, Differentiable ℝ fun y => bc3 b₀ c (NP (gradU U y)) := fun c => by
    simp only [NP_gradU_eq']
    exact (hbc c).comp (((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 3 => ℝ)).symm.differentiable).comp
      (differentiable_pi.2 hνd))
  have hpp : ∀ i c, Differentiable ℝ (pd i (NcU U c)) := fun i c =>
    (contDiff_one_pd (hν c) i).differentiable one_ne_zero
  have hch : ∀ j c, pd j (fun y => bc3 b₀ c (NP (gradU U y))) x =
      ∑ d, pd3 d (bc3 b₀ c) (NP (gradU U x)) * pd j (NcU U d) x := fun j c => by
    simp only [NP_gradU_eq']
    exact pd_comp_e3 (hbc c) hνd j x
  have e : ∀ j i, pd j (betaP b₀ U i) x = ∑ c, (pd j (fun y => bc3 b₀ c (NP (gradU U y))) x *
      pd i (NcU U c) x + bc3 b₀ c (NP (gradU U x)) * pd j (pd i (NcU U c)) x) := fun j i => by
    unfold betaP
    rw [pd_finsum (f := fun c y => bc3 b₀ c (NP (gradU U y)) * pd i (NcU U c) y) Finset.univ
      (fun c _ => (hbf c).mul (hpp i c))]
    exact Finset.sum_congr rfl fun c _ => pd_mul (hbf c) (hpp i c) j x
  have hsym : ∀ c, pd 0 (pd 1 (NcU U c)) x = pd 1 (pd 0 (NcU U c)) x := fun c => by
    rw [pd_comm (hν c) 0 1]
  set A : Fin 3 → Fin 3 → ℝ := fun c d => pd3 d (bc3 b₀ c) (NP (gradU U x))
  set X : Fin 3 → ℝ := fun d => pd 0 (NcU U d) x
  set Y : Fin 3 → ℝ := fun d => pd 1 (NcU U d) x
  rw [e, e, ← Finset.sum_sub_distrib]
  have L : ∀ c, (pd 0 (fun y => bc3 b₀ c (NP (gradU U y))) x * pd 1 (NcU U c) x +
      bc3 b₀ c (NP (gradU U x)) * pd 0 (pd 1 (NcU U c)) x) -
      (pd 1 (fun y => bc3 b₀ c (NP (gradU U y))) x * pd 0 (NcU U c) x +
      bc3 b₀ c (NP (gradU U x)) * pd 1 (pd 0 (NcU U c)) x) =
      ∑ d, A c d * (X d * Y c - Y d * X c) := fun c => by
    rw [hch 0 c, hch 1 c, hsym c, add_sub_add_right_eq_sub, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by simp only [A, X, Y]; ring
  rw [Finset.sum_congr rfl fun c _ => L c]
  calc ∑ c, ∑ d, A c d * (X d * Y c - Y d * X c)
      = ∑ c, ∑ d, A c d * X d * Y c - ∑ c, ∑ d, A c d * X c * Y d := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ c, ∑ d, A c d * X d * Y c - ∑ c, ∑ d, A d c * X d * Y c := by
        rw [Finset.sum_comm (f := fun c d => A d c * X d * Y c)]
    _ = _ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun d _ => by ring

/-- `S(Φ)[∂₀Φ, ∂₁Φ] = curl b₀(n)·(∂₀n × ∂₁n)` for `b = Dnᵀ b₀(n)`. -/
theorem curlN_bP {b₀ : E3 → E3} (hb₀ : ContDiff ℝ ∞ b₀) {U : Fin 3 → E2 → ℝ}
    (hU : ∀ α, ContDiff ℝ 3 (U α)) (x : E2) :
    curlN (bP b₀) U x = ⟪curl3 b₀ (NP (gradU U x)), cross3 (dN U 0 x) (dN U 1 x)⟫ := by
  have hU2 : ∀ α, ContDiff ℝ 2 (U α) := fun α => (hU α).of_le (by norm_num)
  have e : ∀ i, bDotN (bP b₀) U i = betaP b₀ U i := fun i =>
    funext fun y => bDotN_bP b₀ hU2 i y
  have hn : ∀ i c, pd i (NcU U c) x = dN U i x c := fun i c => pd_NcU hU2 i c x
  unfold curlN
  rw [e, e, pd_betaP_sub hb₀ hU x]
  simp only [hn]
  exact curl_eq b₀ _ (dN U 0 x) (dN U 1 x)

/-! ### Bounds -/

theorem norm_cross3_le (a b : E3) : ‖cross3 a b‖ ≤ ‖a‖ * ‖b‖ := by
  have h : ‖cross3 a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_cross3_cross3, mul_pow, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, real_inner_comm b a]
    nlinarith [sq_nonneg ⟪a, b⟫]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

theorem normSq_sv_le (U : Fin 3 → E2 → ℝ) (a i : Fin 2) (x : E2) :
    ‖sv U a i x‖ ^ 2 ≤ hessSqU U x := by
  rw [normSq_e3, hessSqU_eq]
  simp only [sv, PiLp.toLp_apply]
  have h1 : ∑ α, d2U U i (a, α) x ^ 2 ≤ ∑ ι : Idx, d2U U i ι x ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun a' => ∑ α, d2U U i (a', α) x ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact h1.trans (Finset.single_le_sum (f := fun j => ∑ ι : Idx, d2U U j ι x ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem normSq_gradU_eq (U : Fin 3 → E2 → ℝ) (x : E2) :
    ‖uC U 0 x‖ ^ 2 + ‖uC U 1 x‖ ^ 2 = ‖gradU U x‖ ^ 2 := by
  rw [normSq_e3, normSq_e3, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [Real.norm_eq_abs, sq_abs, uC, gradU, Fin.sum_univ_two]

/-- [CC] Lemma 7.1 (Gauss formula): where `|DU|² ≤ 5`,
`S(DU)[∂₁DU, ∂₂DU] = Z(DU) Det(U) + R` with `|R| ≤ C (|Dg|² + |D²U|² 1_{|n|<1/2})`. -/
theorem gauss_formula {b₀ : E3 → E3} (hb₀ : ContDiff ℝ ∞ b₀) (_hb₀c : HasCompactSupport b₀)
    (hrad : ∀ e : E3, 1 / 2 ≤ ‖e‖ → ‖e‖ ≤ 3 → cross3 (curl3 b₀ e) e = 0) :
    ∃ C, 0 ≤ C ∧ ∀ {U : Fin 3 → E2 → ℝ}, (∀ α, ContDiff ℝ 3 (U α)) → ∀ x : E2,
      ‖gradU U x‖ ^ 2 ≤ 5 →
      |curlN (bP b₀) U x - ZP b₀ (gradU U x) * DetU U x| ≤
        C * (dgSq U x + (if ‖NP (gradU U x)‖ < 1 / 2 then hessSqU U x else 0)) := by
  have hcc : Continuous (curl3 b₀) := (contDiff_curl3 hb₀).continuous
  obtain ⟨Cc, hCc⟩ := (isCompact_closedBall (0 : E3) 3).exists_bound_of_continuousOn
    hcc.continuousOn
  set Cc' := max Cc 0
  have hCc0 : 0 ≤ Cc' := le_max_right _ _
  refine ⟨2000 * Cc', by positivity, fun {U} hU x hx => ?_⟩
  have hU2 : ∀ α, ContDiff ℝ 2 (U α) := fun α => (hU α).of_le (by norm_num)
  set Φ := gradU U x with hΦdef
  set u0 := uC U 0 x
  set u1 := uC U 1 x
  set p := sv U 0 0 x
  set q := sv U 0 1 x
  set w := sv U 1 1 x
  set N := cross3 u0 u1 with hNdef
  have hN : NP Φ = N := rfl
  set c := curl3 b₀ N
  have hd0 : dN U 0 x = cross3 p u1 + cross3 u0 q := by rw [dN, sv_symm hU2]
  have hd1 : dN U 1 x = cross3 q u1 + cross3 u0 w := rfl
  have hDet : DetU U x = ⟪p, w⟫ - ⟪q, q⟫ := DetU_eq hU2 x
  have hZ : ZP b₀ Φ = ⟪c, N⟫ := rfl
  rw [curlN_bP hb₀ hU x, ← hΦdef, hN, hd0, hd1, hDet, hZ]
  -- norms
  have hΦn : ‖u0‖ ^ 2 + ‖u1‖ ^ 2 = ‖Φ‖ ^ 2 := normSq_gradU_eq U x
  have hu0 : ‖u0‖ ≤ ‖Φ‖ := norm_uC_le U 0 x
  have hu1 : ‖u1‖ ≤ ‖Φ‖ := norm_uC_le U 1 x
  have hΦ3 : ‖Φ‖ ≤ 3 := by nlinarith [norm_nonneg Φ]
  have hNle : ‖N‖ ≤ 5 / 2 := by
    have := norm_cross3_le u0 u1
    nlinarith [sq_nonneg (‖u0‖ - ‖u1‖), norm_nonneg u0, norm_nonneg u1]
  have hc : ‖c‖ ≤ Cc' := by
    have := hCc N (mem_closedBall_zero_iff.2 (by linarith))
    exact this.trans (le_max_left _ _)
  have hZb : |⟪c, N⟫| ≤ Cc' * (5 / 2) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hc hNle (norm_nonneg _) hCc0)
  have hdg : 0 ≤ dgSq U x := by unfold dgSq; positivity
  have hH : 0 ≤ hessSqU U x := hessSqU_nonneg U x
  by_cases hsmall : ‖N‖ < 1 / 2
  · rw [ite_eq_left hsmall]
    set s := √(hessSqU U x)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = hessSqU U x := Real.sq_sqrt hH
    have hsv : ∀ a i, ‖sv U a i x‖ ≤ s := fun a i =>
      (pow_le_pow_iff_left₀ (norm_nonneg _) hs0 two_ne_zero).1
          (by rw [hs2]; exact normSq_sv_le U a i x)
    have hp := hsv 0 0
    have hq := hsv 0 1
    have hw := hsv 1 1
    have hd : ∀ a b a' b' : E3, ‖a‖ ≤ s → ‖b'‖ ≤ s → ‖b‖ ≤ 3 → ‖a'‖ ≤ 3 →
        ‖cross3 a b + cross3 a' b'‖ ≤ 6 * s := fun a b a' b' ha hb' hb ha' => by
      refine (norm_add_le _ _).trans ?_
      have h1 := norm_cross3_le a b
      have h2 := norm_cross3_le a' b'
      nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg a', norm_nonneg b']
    have hD0 := hd p u1 u0 q hp hq (hu1.trans hΦ3) (hu0.trans hΦ3)
    have hD1 := hd q u1 u0 w hq hw (hu1.trans hΦ3) (hu0.trans hΦ3)
    have h1 : |⟪c, cross3 (cross3 p u1 + cross3 u0 q) (cross3 q u1 + cross3 u0 w)⟫| ≤
        Cc' * (36 * hessSqU U x) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      refine mul_le_mul hc ((norm_cross3_le _ _).trans ?_) (norm_nonneg _) hCc0
      rw [← hs2]; nlinarith [norm_nonneg (cross3 p u1 + cross3 u0 q),
        norm_nonneg (cross3 q u1 + cross3 u0 w)]
    have h2 : |⟪p, w⟫ - ⟪q, q⟫| ≤ 2 * hessSqU U x := by
      refine (abs_sub _ _).trans ?_
      have a1 := abs_real_inner_le_norm p w
      have a2 := abs_real_inner_le_norm q q
      rw [← hs2]
      nlinarith [norm_nonneg p, norm_nonneg q, norm_nonneg w]
    have h3 : |⟪c, N⟫ * (⟪p, w⟫ - ⟪q, q⟫)| ≤ Cc' * (5 / 2) * (2 * hessSqU U x) := by
      rw [abs_mul]; exact mul_le_mul hZb h2 (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    have hp := mul_nonneg hCc0 hdg
    have hq := mul_nonneg hCc0 hH
    clear * - h1 h3 hp hq
    linarith
  · rw [ite_eq_right hsmall, add_zero]
    have hN1 : 1 / 2 ≤ ‖N‖ := le_of_not_gt hsmall
    have hcN : cross3 c N = 0 := hrad N hN1 (by linarith)
    have hpar : ⟪N, N⟫ • c = ⟪N, c⟫ • N := by
      have h := cross3_cross3 N c N
      rw [hcN, cross3_zero] at h
      exact (sub_eq_zero.1 h.symm)
    have hkey : ∀ X, ⟪N, N⟫ * ⟪c, X⟫ = ⟪N, c⟫ * ⟪N, X⟫ := fun X => by
      have := congrArg (fun v => ⟪v, X⟫) hpar
      simpa only [inner_smul_left, conj_trivial] using this
    have hNN : 1 / 4 ≤ ⟪N, N⟫ := by
      rw [real_inner_self_eq_norm_sq]
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ ‖N‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hN1 2
    have hnc := inner_N_cross u0 u1 p q w
    have hdet := normSq_det u0 u1 p q w
    rw [← hNdef] at hnc hdet
    have hDeq : ⟪N, N⟫ * (⟪c, cross3 (cross3 p u1 + cross3 u0 q) (cross3 q u1 + cross3 u0 w)⟫ -
        ⟪c, N⟫ * (⟪p, w⟫ - ⟪q, q⟫)) = -(⟪c, N⟫ * (Bf u0 u1 p w - Bf u0 u1 q q)) := by
      rw [mul_sub, hkey, hnc, real_inner_comm c N]
      linear_combination (-⟪c, N⟫) * hdet
    -- the metric terms
    have hM : ∀ a b, |⟪uC U a x, uC U b x⟫| ≤ 9 := fun a b => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have := mul_le_mul ((norm_uC_le U a x).trans hΦ3) ((norm_uC_le U b x).trans hΦ3)
        (norm_nonneg _) (by norm_num)
      linarith
    have hG : ∀ i j a, |⟪sv U i j x, uC U a x⟫| ≤ 3 / 2 * √(dgSq U x) := fun i j a => by
      have hc := christoffel hU2 i j a x
      have := abs_pd_gmet_le U j i a x
      have := abs_pd_gmet_le U i j a x
      have := abs_pd_gmet_le U a i j x
      have e : ⟪sv U i j x, uC U a x⟫ =
          (pd j (gmet U i a) x + pd i (gmet U j a) x - pd a (gmet U i j) x) / 2 := by
        rw [← hc]; ring
      rw [e, abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      refine (abs_sub _ _).trans ?_
      linarith [abs_add_le (pd j (gmet U i a) x) (pd i (gmet U j a) x)]
    have hB1 := abs_Bf_le (hM 0 0) (hM 0 1) (hM 1 1) (hG 0 0 0) (hG 0 0 1) (hG 1 1 0) (hG 1 1 1)
    have hB2 := abs_Bf_le (hM 0 0) (hM 0 1) (hM 1 1) (hG 0 1 0) (hG 0 1 1) (hG 0 1 0) (hG 0 1 1)
    have hsq : (3 / 2 * √(dgSq U x)) ^ 2 = 9 / 4 * dgSq U x := by
      rw [mul_pow, Real.sq_sqrt hdg]; norm_num
    rw [hsq] at hB1 hB2
    have hBB : |Bf u0 u1 p w - Bf u0 u1 q q| ≤ 162 * dgSq U x := by
      refine (abs_sub _ _).trans ?_; linarith
    have hNN0 : (0 : ℝ) < ⟪N, N⟫ := by linarith
    have hDa := congrArg abs hDeq
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos hNN0] at hDa
    have hZB := mul_le_mul hZb hBB (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right hNN (abs_nonneg (⟪c, cross3 (cross3 p u1 + cross3 u0 q)
      (cross3 q u1 + cross3 u0 w)⟫ - ⟪c, N⟫ * (⟪p, w⟫ - ⟪q, q⟫)))
    have hp := mul_nonneg hCc0 hdg
    rw [hDa] at h4
    clear * - h4 hZB hp
    linarith

end ClampedCone
