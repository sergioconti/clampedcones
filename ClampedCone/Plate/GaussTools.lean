/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Lobe.Plate
import ClampedCone.Lobe.NonNeutralPlate
/-!
# Tools for the Gauss formula ([CC] §7.1)

Algebra and calculus for [CC] Lemma 7.1: for `P = (p, q) ∈ E6` (the columns of a `3 × 2` matrix)
the unnormalized normal `N(P) = p × q` (`NP`); the curl `curl3` of a field on `ℝ³`;
`Det U = Σ_α det D²U^α` (`DetU`); the metric `g = DUᵀDU` (`gmet`), `|Dg|²` (`dgSq`), Christoffel
symbols, Lagrange and Binet–Cauchy identities; the smooth function `ρ(t) = t^{-1/2}` for
`t ≥ 1/32` (`rhoF`, used for the radial projection in `Lobe/RadialCurl`). The field and the
formula itself are in `Gauss`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace ClampedCone

/-! ### Columns and the normal -/

/-- The column `P(a, ·)`. -/
def colP (a : Fin 2) (P : E6) : E3 := WithLp.toLp 2 fun α => P (a, α)

/-- `N(P) = p × q`. -/
def NP (P : E6) : E3 := cross3 (colP 0 P) (colP 1 P)

theorem contDiff_apply6 {n : WithTop ℕ∞} (ι : Idx) : ContDiff ℝ n (fun P : E6 => P ι) :=
  (EuclideanSpace.proj ι : E6 →L[ℝ] ℝ).contDiff

theorem contDiff_e3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {f : Fin 3 → X → ℝ} (h : ∀ c, ContDiff ℝ n (f c)) :
    ContDiff ℝ n (fun x => (WithLp.toLp 2 fun c => f c x : E3)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp (contDiff_pi.2 h)

theorem NP_apply (P : E6) :
    NP P 0 = P (0, 1) * P (1, 2) - P (0, 2) * P (1, 1) ∧
    NP P 1 = P (0, 2) * P (1, 0) - P (0, 0) * P (1, 2) ∧
    NP P 2 = P (0, 0) * P (1, 1) - P (0, 1) * P (1, 0) := by
  simp [NP, cross3, colP]

theorem contDiff_NP {n : WithTop ℕ∞} : ContDiff ℝ n NP := by
  have h : ∀ c : Fin 3, ContDiff ℝ n (fun P : E6 => NP P c) := by
    intro c
    fin_cases c
    · simp only [Fin.zero_eta, (NP_apply _).1]
      exact ((contDiff_apply6 _).mul (contDiff_apply6 _)).sub
        ((contDiff_apply6 _).mul (contDiff_apply6 _))
    · simp only [Fin.mk_one, (NP_apply _).2.1]
      exact ((contDiff_apply6 _).mul (contDiff_apply6 _)).sub
        ((contDiff_apply6 _).mul (contDiff_apply6 _))
    · simp only [Fin.reduceFinMk, (NP_apply _).2.2]
      exact ((contDiff_apply6 _).mul (contDiff_apply6 _)).sub
        ((contDiff_apply6 _).mul (contDiff_apply6 _))
  exact contDiff_e3 h

/-! ### The normalization `ρ(t) = t^{-1/2}` for `t ≥ 1/32` -/

/-- `t` for `t ≥ 1/32`, `1/64` for `t ≤ 1/64`, and `≥ 1/64` everywhere. -/
def tauF (t : ℝ) : ℝ :=
  smoothTransition (64 * t - 1) * t + (1 - smoothTransition (64 * t - 1)) / 64

theorem tauF_ge (t : ℝ) : 1 / 64 ≤ tauF t := by
  unfold tauF
  have h0 := smoothTransition.nonneg (64 * t - 1)
  have h1 := smoothTransition.le_one (64 * t - 1)
  rcases le_or_gt t (1 / 64) with ht | ht
  · rw [smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · nlinarith

theorem tauF_eq {t : ℝ} (ht : 1 / 32 ≤ t) : tauF t = t := by
  unfold tauF
  rw [smoothTransition.one_of_one_le (by linarith)]; ring

theorem contDiff_tauF : ContDiff ℝ ∞ tauF := by
  unfold tauF
  have h : ContDiff ℝ ∞ fun t : ℝ => smoothTransition (64 * t - 1) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (h.mul contDiff_id).add ((contDiff_const.sub h).div_const _)

/-- `ρ = τ^{-1/2}`. -/
def rhoF (t : ℝ) : ℝ := (√(tauF t))⁻¹

theorem tauF_pos (t : ℝ) : 0 < tauF t := lt_of_lt_of_le (by norm_num) (tauF_ge t)

theorem contDiff_rhoF : ContDiff ℝ ∞ rhoF := by
  unfold rhoF
  exact (contDiff_tauF.sqrt fun t => (tauF_pos t).ne').inv fun t =>
    (Real.sqrt_pos.2 (tauF_pos t)).ne'

theorem rhoF_eq {t : ℝ} (ht : 1 / 32 ≤ t) : rhoF t = (√t)⁻¹ := by
  unfold rhoF; rw [tauF_eq ht]

/-! ### The Gauss formula: algebra at a point -/

/-- `Bf(w, z) = g₁₁w₀z₀ - g₀₁(w₀z₁ + w₁z₀) + g₀₀w₁z₁`, `w_a = w·u_a`, `g_ab = u_a·u_b`. -/
def Bf (u0 u1 w z : E3) : ℝ :=
  ⟪u1, u1⟫ * ⟪w, u0⟫ * ⟪z, u0⟫ - ⟪u0, u1⟫ * (⟪w, u0⟫ * ⟪z, u1⟫ + ⟪w, u1⟫ * ⟪z, u0⟫) +
    ⟪u0, u0⟫ * ⟪w, u1⟫ * ⟪z, u1⟫

theorem cross3_apply' (p q : E3) :
    cross3 p q = WithLp.toLp 2 ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2,
      p 0 * q 1 - p 1 * q 0] := rfl

/-- `N·(∂₀N × ∂₁N) = (u₀₀·N)(u₁₁·N) - (u₀₁·N)²`. -/
theorem inner_N_cross (u0 u1 p q w : E3) :
    ⟪cross3 u0 u1, cross3 (cross3 p u1 + cross3 u0 q) (cross3 q u1 + cross3 u0 w)⟫ =
      ⟪p, cross3 u0 u1⟫ * ⟪w, cross3 u0 u1⟫ - ⟪q, cross3 u0 u1⟫ ^ 2 := by
  simp only [inner_e3, cross3_apply', PiLp.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- `|N|² (w·z) - (w·N)(z·N) = Bf(w, z)`, applied to `Det = u₀₀·u₁₁ - u₀₁·u₀₁`. -/
theorem normSq_det (u0 u1 p q w : E3) :
    ⟪cross3 u0 u1, cross3 u0 u1⟫ * (⟪p, w⟫ - ⟪q, q⟫) -
      (⟪p, cross3 u0 u1⟫ * ⟪w, cross3 u0 u1⟫ - ⟪q, cross3 u0 u1⟫ ^ 2) =
      Bf u0 u1 p w - Bf u0 u1 q q := by
  simp only [Bf, inner_e3, cross3_apply', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-! ### The Gauss formula: calculus -/

/-- Partial derivatives on `E3`. -/
def pd3 (d : Fin 3) (g : E3 → ℝ) (v : E3) : ℝ := fderiv ℝ g v (EuclideanSpace.single d 1)

/-- The components of a vector field on `E3`. -/
def bc3 (b₀ : E3 → E3) (c : Fin 3) (v : E3) : ℝ := b₀ v c

/-- `curl b₀`. -/
def curl3 (b₀ : E3 → E3) (v : E3) : E3 :=
  WithLp.toLp 2 ![pd3 1 (bc3 b₀ 2) v - pd3 2 (bc3 b₀ 1) v, pd3 2 (bc3 b₀ 0) v - pd3 0 (bc3 b₀ 2) v,
    pd3 0 (bc3 b₀ 1) v - pd3 1 (bc3 b₀ 0) v]

/-- `Det U = Σ_α det D²U^α`. -/
def DetU (U : Fin 3 → E2 → ℝ) (x : E2) : ℝ := ∑ α, hessDet (U α) x

/-- Chain rule through a map into `E3` given by components. -/
theorem pd_comp_e3 {g : E3 → ℝ} (hg : Differentiable ℝ g) {V : Fin 3 → E2 → ℝ}
    (hV : ∀ d, Differentiable ℝ (V d)) (j : Fin 2) (x : E2) :
    pd j (fun y => g (WithLp.toLp 2 fun d => V d y)) x =
      ∑ d, pd3 d g (WithLp.toLp 2 fun d => V d x) * pd j (V d) x := by
  have hv : HasFDerivAt (fun y => (WithLp.toLp 2 fun d => V d y : E3))
      (∑ d : Fin 3, (fderiv ℝ (V d) x).smulRight (EuclideanSpace.single d (1 : ℝ))) x := by
    have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun d _ =>
      ((hV d x).hasFDerivAt).smul_const (EuclideanSpace.single d (1 : ℝ))
    refine hs.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    ext c
    simp [Finset.sum_apply, Pi.single_apply]
  have h := ((hg _).hasFDerivAt).comp x hv
  unfold pd
  rw [show (fun y => g (WithLp.toLp 2 fun d => V d y)) =
    g ∘ (fun y => (WithLp.toLp 2 fun d => V d y : E3)) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, map_sum, map_smul, smul_eq_mul]
  unfold pd3
  exact Finset.sum_congr rfl fun d _ => by ring

theorem curl_eq (b₀ : E3 → E3) (v X Y : E3) :
    ∑ c, ∑ d, (pd3 d (bc3 b₀ c) v - pd3 c (bc3 b₀ d) v) * X d * Y c =
      ⟪curl3 b₀ v, cross3 X Y⟫ := by
  simp only [Fin.sum_univ_three, inner_e3, curl3, cross3_apply',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- The column `∂ₐU(x)`. -/
def uC (U : Fin 3 → E2 → ℝ) (a : Fin 2) (x : E2) : E3 := WithLp.toLp 2 fun α => pd a (U α) x

/-- `∂ᵢ∂ₐU(x)`. -/
def sv (U : Fin 3 → E2 → ℝ) (a i : Fin 2) (x : E2) : E3 :=
  WithLp.toLp 2 fun α => d2U U i (a, α) x

/-- `∂ᵢN = ∂ᵢ∂₀U × ∂₁U + ∂₀U × ∂ᵢ∂₁U`. -/
def dN (U : Fin 3 → E2 → ℝ) (i : Fin 2) (x : E2) : E3 :=
  cross3 (sv U 0 i x) (uC U 1 x) + cross3 (uC U 0 x) (sv U 1 i x)

theorem pd_NcU {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) (i : Fin 2) (c : Fin 3)
    (x : E2) : pd i (fun y => NP (gradU U y) c) x = dN U i x c := by
  have hd : ∀ a α, Differentiable ℝ (pd a (U α)) := fun a α =>
    (contDiff_one_pd (hU α) a).differentiable one_ne_zero
  have m : ∀ a α b β, pd i (fun y => pd a (U α) y * pd b (U β) y) x =
      d2U U i (a, α) x * pd b (U β) x + pd a (U α) x * d2U U i (b, β) x := fun a α b β =>
    pd_mul (hd a α) (hd b β) i x
  have s : ∀ a α b β a' α' b' β', pd i (fun y => pd a (U α) y * pd b (U β) y -
      pd a' (U α') y * pd b' (U β') y) x =
      pd i (fun y => pd a (U α) y * pd b (U β) y) x -
        pd i (fun y => pd a' (U α') y * pd b' (U β') y) x := fun a α b β a' α' b' β' =>
    pd_sub ((hd a α).mul (hd b β)) ((hd a' α').mul (hd b' β')) i x
  fin_cases c
  · simp only [Fin.zero_eta]
    rw [show (fun y => NP (gradU U y) 0) = fun y => pd 0 (U 1) y * pd 1 (U 2) y -
      pd 0 (U 2) y * pd 1 (U 1) y from funext fun y => (NP_apply _).1, s, m, m]
    simp [dN, cross3_apply', sv, uC]; ring
  · simp only [Fin.mk_one]
    rw [show (fun y => NP (gradU U y) 1) = fun y => pd 0 (U 2) y * pd 1 (U 0) y -
      pd 0 (U 0) y * pd 1 (U 2) y from funext fun y => (NP_apply _).2.1, s, m, m]
    simp [dN, cross3_apply', sv, uC]; ring
  · simp only [Fin.reduceFinMk]
    rw [show (fun y => NP (gradU U y) 2) = fun y => pd 0 (U 0) y * pd 1 (U 1) y -
      pd 0 (U 1) y * pd 1 (U 0) y from funext fun y => (NP_apply _).2.2, s, m, m]
    simp [dN, cross3_apply', sv, uC]; ring

theorem normSq_e3 (v : E3) : ‖v‖ ^ 2 = ∑ c, v c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs]

theorem sv_symm {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) (x : E2) :
    sv U 1 0 x = sv U 0 1 x := by
  ext α; simp only [sv, PiLp.toLp_apply, d2U]; rw [pd_comm (hU α) 0 1]

theorem DetU_eq {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) (x : E2) :
    DetU U x = ⟪sv U 0 0 x, sv U 1 1 x⟫ - ⟪sv U 0 1 x, sv U 0 1 x⟫ := by
  have hs : ∀ α, pd 0 (pd 1 (U α)) x = pd 1 (pd 0 (U α)) x := fun α => by
    rw [pd_comm (hU α) 0 1]
  simp only [DetU, hessDet, PiLp.inner_apply, sv, d2U, RCLike.inner_apply,
    conj_trivial, ← Finset.sum_sub_distrib, hs]
  exact Finset.sum_congr rfl fun α _ => by ring

/-! ### The Gauss formula: bounds -/

/-- The metric `g_ab = ∂ₐU·∂_bU`. -/
def gmet (U : Fin 3 → E2 → ℝ) (a b : Fin 2) (y : E2) : ℝ := ∑ α, pd a (U α) y * pd b (U α) y

/-- `|Dg|²`. -/
def dgSq (U : Fin 3 → E2 → ℝ) (x : E2) : ℝ :=
  ∑ k : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, pd k (gmet U a b) x ^ 2

theorem abs_pd_gmet_le (U : Fin 3 → E2 → ℝ) (k a b : Fin 2) (x : E2) :
    |pd k (gmet U a b) x| ≤ √(dgSq U x) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold dgSq
  have h1 := Finset.single_le_sum (f := fun b' => pd k (gmet U a b') x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  have h2 := Finset.single_le_sum (f := fun a' => ∑ b' : Fin 2, pd k (gmet U a' b') x ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have h3 := Finset.single_le_sum (f := fun k' => ∑ a' : Fin 2, ∑ b' : Fin 2,
    pd k' (gmet U a' b') x ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)
  linarith

/-- The Christoffel identity: `2 ∂ᵢ∂ⱼU·∂ₐU = ∂ⱼg_{ia} + ∂ᵢg_{ja} - ∂ₐg_{ij}`. -/
theorem christoffel {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) (i j a : Fin 2) (x : E2) :
    2 * ⟪sv U i j x, uC U a x⟫ =
      pd j (gmet U i a) x + pd i (gmet U j a) x - pd a (gmet U i j) x := by
  have hd : ∀ a α, Differentiable ℝ (pd a (U α)) := fun a α =>
    (contDiff_one_pd (hU α) a).differentiable one_ne_zero
  set S : Fin 2 → Fin 2 → Fin 2 → ℝ := fun k a b => ∑ α, d2U U k (a, α) x * pd b (U α) x
  have hpg : ∀ k a b, pd k (gmet U a b) x = S k a b + S k b a := fun k a b => by
    unfold gmet
    rw [pd_finsum (f := fun α y => pd a (U α) y * pd b (U α) y) Finset.univ
      (fun α _ => (hd a α).mul (hd b α))]
    simp only [S, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [pd_mul (hd a α) (hd b α)]; unfold d2U; ring
  have hsym : ∀ k a b, S k a b = S a k b := fun k a b => by
    simp only [S, d2U]
    exact Finset.sum_congr rfl fun α _ => by rw [pd_comm (hU α) k a]
  have hl : ⟪sv U i j x, uC U a x⟫ = S j i a := by
    simp only [sv, uC, S, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [hl, hpg, hpg, hpg, hsym j i a, hsym j a i, hsym i a j]
  ring

theorem abs_Bf_le {u0 u1 w z : E3} {M G : ℝ} (h00 : |⟪u0, u0⟫| ≤ M) (h01 : |⟪u0, u1⟫| ≤ M)
    (h11 : |⟪u1, u1⟫| ≤ M) (hw0 : |⟪w, u0⟫| ≤ G) (hw1 : |⟪w, u1⟫| ≤ G) (hz0 : |⟪z, u0⟫| ≤ G)
    (hz1 : |⟪z, u1⟫| ≤ G) : |Bf u0 u1 w z| ≤ 4 * M * G ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans h00
  have hG : 0 ≤ G := (abs_nonneg _).trans hw0
  have p3 : ∀ a b c : ℝ, |a| ≤ M → |b| ≤ G → |c| ≤ G → |a * b * c| ≤ M * G ^ 2 := by
    intro a b c ha hb hc
    rw [abs_mul, abs_mul, sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hM) hc (abs_nonneg _) (by positivity)
  unfold Bf
  have e : ⟪u0, u1⟫ * (⟪w, u0⟫ * ⟪z, u1⟫ + ⟪w, u1⟫ * ⟪z, u0⟫) =
      ⟪u0, u1⟫ * ⟪w, u0⟫ * ⟪z, u1⟫ + ⟪u0, u1⟫ * ⟪w, u1⟫ * ⟪z, u0⟫ := by ring
  rw [e]
  have := p3 _ _ _ h11 hw0 hz0
  have := p3 _ _ _ h01 hw0 hz1
  have := p3 _ _ _ h01 hw1 hz0
  have := p3 _ _ _ h00 hw1 hz1
  calc _ ≤ |⟪u1, u1⟫ * ⟪w, u0⟫ * ⟪z, u0⟫ - (⟪u0, u1⟫ * ⟪w, u0⟫ * ⟪z, u1⟫ +
        ⟪u0, u1⟫ * ⟪w, u1⟫ * ⟪z, u0⟫)| + |⟪u0, u0⟫ * ⟪w, u1⟫ * ⟪z, u1⟫| := abs_add_le _ _
    _ ≤ |⟪u1, u1⟫ * ⟪w, u0⟫ * ⟪z, u0⟫| + (|⟪u0, u1⟫ * ⟪w, u0⟫ * ⟪z, u1⟫| +
        |⟪u0, u1⟫ * ⟪w, u1⟫ * ⟪z, u0⟫|) + |⟪u0, u0⟫ * ⟪w, u1⟫ * ⟪z, u1⟫| :=
        add_le_add ((abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))) le_rfl
    _ ≤ _ := by linarith

theorem norm_uC_le (U : Fin 3 → E2 → ℝ) (a : Fin 2) (x : E2) : ‖uC U a x‖ ≤ ‖gradU U x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (uC U a x)), ← Real.sqrt_sq (norm_nonneg (gradU U x))]
  refine Real.sqrt_le_sqrt ?_
  rw [normSq_e3, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs, uC, gradU, PiLp.toLp_apply]
  exact Finset.single_le_sum (f := fun a' => ∑ α : Fin 3, pd a' (U α) x ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)

end ClampedCone
