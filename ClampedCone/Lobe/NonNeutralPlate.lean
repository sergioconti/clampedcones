/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Lobe.Loop
/-!
# Non-flat plate cones are not neutral ([CC] Lemma 5.2(ii))

The cone is an abstract `1`-homogeneous isometric immersion `y_c : ℝ² ∖ {0} → ℝ³` (`NLCone`). On
the unit circle, `Γ(θ) = y_c(e^{iθ})` and `T = Γ'` are orthonormal, `n = Γ × T` is the normal loop,
`A = Γ'' = -Γ + D²y_c[e_θ, e_θ]`, and `n' = Γ × A ∥ T`. A double point of `n` with parallel
nonzero velocities has `T(θ') = sT(θ)`, `Γ(θ') = sΓ(θ)` (`s = ±1`); if it is not an isolated zero of
`(Γ(t') - sΓ(t), T(t') - sT(t))`, then `A(θ') = sA(θ)` and the velocities agree. Hence the
exceptional parameters are countable and `Lobe/Loop` applies.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace ClampedCone

/-! ### `1`-homogeneous scalar functions -/

section Homog

variable {g : E2 → ℝ} (hs : ContDiffOn ℝ 2 g {0}ᶜ)
  (hh : ∀ t : ℝ, 0 < t → ∀ x : E2, g (t • x) = t * g x)
include hs hh

/-- `∇g` is `0`-homogeneous. -/
theorem pd_homog {t : ℝ} (ht : 0 < t) {x : E2} (hx : x ≠ 0) (a : Fin 2) :
    pd a g (t • x) = pd a g x := by
  have hd : ∀ y : E2, y ≠ 0 → DifferentiableAt ℝ g y := fun y hy =>
    (hs.differentiableOn (by norm_num)).differentiableAt (isOpen_compl_singleton.mem_nhds hy)
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  have e : (fun y => g (t • y)) = fun y => t * g y := funext fun y => hh t ht y
  have h1 : HasFDerivAt (fun y => g (t • y))
      ((fderiv ℝ g (t • x)).comp (t • ContinuousLinearMap.id ℝ E2)) x :=
    (hd _ htx).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
  have h2 : HasFDerivAt (fun y => t * g y) (t • fderiv ℝ g x) x :=
    (hd x hx).hasFDerivAt.const_mul t
  rw [e] at h1
  have := congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at this
  unfold pd
  exact mul_left_cancel₀ ht.ne' this

/-- `D²g` is `-1`-homogeneous. -/
theorem pd_pd_homog {t : ℝ} (ht : 0 < t) {x : E2} (hx : x ≠ 0) (i a : Fin 2) :
    pd i (pd a g) (t • x) = t⁻¹ * pd i (pd a g) x := by
  have hd : ∀ y : E2, y ≠ 0 → DifferentiableAt ℝ (pd a g) y := fun y hy =>
    ((contDiffOn_pd hs a).differentiableOn one_ne_zero).differentiableAt
      (isOpen_compl_singleton.mem_nhds hy)
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  have e : (fun y => pd a g (t • y)) =ᶠ[𝓝 x] pd a g := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact pd_homog hs hh ht hy a
  have h1 : HasFDerivAt (fun y => pd a g (t • y))
      ((fderiv ℝ (pd a g) (t • x)).comp (t • ContinuousLinearMap.id ℝ E2)) x :=
    (hd _ htx).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
  have h2 := h1.congr_of_eventuallyEq e.symm
  have := congrArg (fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
    (h2.unique (hd x hx).hasFDerivAt)
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at this
  change fderiv ℝ (pd a g) (t • x) (EuclideanSpace.single i 1) =
    t⁻¹ * fderiv ℝ (pd a g) x (EuclideanSpace.single i 1)
  rw [← this]; field_simp

end Homog

theorem gReg_circ (g : E2 → ℝ) (θ : ℝ) : gReg g (circ θ) = g (circ θ) :=
  (gReg_eventually g (by rw [norm_circ]; norm_num)).eq_of_nhds

/-- The derivative of `θ ↦ u(e^{iθ})`. -/
theorem hasDerivAt_comp_circ {u : E2 → ℝ} (hu : Differentiable ℝ u) (θ : ℝ) :
    HasDerivAt (fun θ => u (circ θ)) (-sin θ * pd 0 u (circ θ) + cos θ * pd 1 u (circ θ)) θ := by
  have hc := hasDerivAt_r_circ 1 θ
  simp only [one_smul] at hc
  have h := (hu (circ θ)).hasFDerivAt.comp_hasDerivAt θ hc
  refine h.congr_deriv ?_
  simp [pd, map_add, map_smul]

section HomogReg

variable {g : E2 → ℝ} (hs : ContDiffOn ℝ 2 g {0}ᶜ)
  (hh : ∀ t : ℝ, 0 < t → ∀ x : E2, g (t • x) = t * g x)
include hs hh

/-- Euler's relation on the unit circle: `∇g(e^{iθ}) · e^{iθ} = g(e^{iθ})`. -/
theorem euler_circ (θ : ℝ) :
    cos θ * pd 0 (gReg g) (circ θ) + sin θ * pd 1 (gReg g) (circ θ) = gReg g (circ θ) := by
  set u := gReg g
  have hu := contDiff_gReg hs
  set k : ℝ → ℝ := fun t => u (t • circ θ)
  have hlin : k =ᶠ[𝓝 1] fun t => t * u (circ θ) := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    have ht0 : 0 < t := by simp at ht; linarith
    have hn : 1 / 2 < ‖t • circ θ‖ := by rw [norm_smul_circ ht0.le]; exact ht
    simp only [k, u]
    rw [(gReg_eventually g hn).eq_of_nhds, gReg_circ, hh t ht0]
  have hd : HasDerivAt k (fderiv ℝ u (circ θ) (circ θ)) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => t • circ θ) (circ θ) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (circ θ)
    have h2 := ((hu.differentiable (by norm_num)) ((1 : ℝ) • circ θ)).hasFDerivAt.comp_hasDerivAt
      1 h1
    rw [one_smul] at h2
    exact h2
  have h0 : fderiv ℝ u (circ θ) (circ θ) = u (circ θ) := by
    rw [← hd.deriv, hlin.deriv_eq]; simp
  have e := congrArg (fderiv ℝ u (circ θ)) (circ_eq θ)
  rw [e, map_add, map_smul, map_smul] at h0
  simpa [pd] using h0

/-- `D²g(e^{iθ}) e_ρ = 0`. -/
theorem hess_radial (θ : ℝ) (a : Fin 2) :
    cos θ * pd 0 (pd a (gReg g)) (circ θ) + sin θ * pd 1 (pd a (gReg g)) (circ θ) = 0 := by
  set u := gReg g
  have hu := contDiff_gReg hs
  set k : ℝ → ℝ := fun t => pd a u (t • circ θ)
  have hconst : k =ᶠ[𝓝 1] fun _ => pd a u (circ θ) := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    have ht0 : 0 < t := by simp at ht; linarith
    have hn : 1 / 2 < ‖t • circ θ‖ := by rw [norm_smul_circ ht0.le]; exact ht
    have hn1 : 1 / 2 < ‖circ θ‖ := by rw [norm_circ]; norm_num
    simp only [k]
    rw [pd_congr (gReg_eventually g hn), pd_congr (gReg_eventually g hn1),
      pd_homog hs hh ht0 (circ_ne_zero θ)]
  have hd : HasDerivAt k (fderiv ℝ (pd a u) (circ θ) (circ θ)) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => t • circ θ) (circ θ) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (circ θ)
    have h2 := (((contDiff_one_pd hu a).differentiable one_ne_zero)
      ((1 : ℝ) • circ θ)).hasFDerivAt.comp_hasDerivAt 1 h1
    rw [one_smul] at h2
    exact h2
  have h0 : fderiv ℝ (pd a u) (circ θ) (circ θ) = 0 := by
    rw [← hd.deriv, hconst.deriv_eq]; simp
  have e := congrArg (fderiv ℝ (pd a u) (circ θ)) (circ_eq θ)
  rw [e, map_add, map_smul, map_smul] at h0
  simpa [pd] using h0

end HomogReg

/-! ### Vectors in `ℝ³` -/

/-- `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cross product. -/
def cross3 (p q : E3) : E3 :=
  WithLp.toLp 2 ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]

theorem inner_e3 (p q : E3) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem cross3_apply (p q : E3) :
    cross3 p q 0 = p 1 * q 2 - p 2 * q 1 ∧ cross3 p q 1 = p 2 * q 0 - p 0 * q 2 ∧
      cross3 p q 2 = p 0 * q 1 - p 1 * q 0 := by
  simp [cross3]

theorem e3_ext {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i; fin_cases i <;> assumption

/-- `a × (b × c) = (a·c) b - (a·b) c`. -/
theorem cross3_cross3 (a b c : E3) : cross3 a (cross3 b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  obtain ⟨e0, e1, e2⟩ := cross3_apply a (cross3 b c)
  obtain ⟨f0, f1, f2⟩ := cross3_apply b c
  refine e3_ext ?_ ?_ ?_ <;> simp only [e0, e1, e2, f0, f1, f2, inner_e3, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul] <;> ring

theorem cross3_self (a : E3) : cross3 a a = 0 := by
  obtain ⟨e0, e1, e2⟩ := cross3_apply a a
  refine e3_ext ?_ ?_ ?_ <;> simp only [e0, e1, e2, PiLp.zero_apply] <;> ring

theorem cross3_comm (a b : E3) : cross3 b a = -cross3 a b := by
  obtain ⟨e0, e1, e2⟩ := cross3_apply a b
  obtain ⟨f0, f1, f2⟩ := cross3_apply b a
  refine e3_ext ?_ ?_ ?_ <;> simp only [e0, e1, e2, f0, f1, f2, PiLp.neg_apply] <;> ring

theorem cross3_smul_left (s : ℝ) (a b : E3) : cross3 (s • a) b = s • cross3 a b := by
  obtain ⟨e0, e1, e2⟩ := cross3_apply (s • a) b
  obtain ⟨f0, f1, f2⟩ := cross3_apply a b
  refine e3_ext ?_ ?_ ?_ <;> simp only [e0, e1, e2, f0, f1, f2, PiLp.smul_apply, smul_eq_mul] <;>
    ring

theorem cross3_smul_right (s : ℝ) (a b : E3) : cross3 a (s • b) = s • cross3 a b := by
  rw [← neg_neg (cross3 a (s • b)), ← cross3_comm, cross3_smul_left, cross3_comm, smul_neg,
    neg_neg]

theorem inner_cross3_left (a b : E3) : ⟪a, cross3 a b⟫ = 0 := by
  obtain ⟨e0, e1, e2⟩ := cross3_apply a b
  rw [inner_e3, e0, e1, e2]; ring

/-- `(a × b)·(c × d) = (a·c)(b·d) - (a·d)(b·c)`. -/
theorem inner_cross3_cross3 (a b c d : E3) :
    ⟪cross3 a b, cross3 c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  obtain ⟨e0, e1, e2⟩ := cross3_apply a b
  obtain ⟨f0, f1, f2⟩ := cross3_apply c d
  simp only [inner_e3, e0, e1, e2, f0, f1, f2]; ring

theorem continuous_cross3 {X : Type*} [TopologicalSpace X] {f g : X → E3} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => cross3 (f x) (g x) := by
  have hc : ∀ i, Continuous fun x => f x i := fun i => (PiLp.continuous_apply 2 _ i).comp hf
  have hd : ∀ i, Continuous fun x => g x i := fun i => (PiLp.continuous_apply 2 _ i).comp hg
  unfold cross3
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      fun_prop

/-- Derivatives of `ℝ³`-valued curves, by components. -/
theorem hasDerivAt_e3 {f : ℝ → E3} {v : E3} {θ : ℝ}
    (h : ∀ i, HasDerivAt (fun t => f t i) (v i) θ) : HasDerivAt f v θ := by
  have hp : HasDerivAt (fun t => WithLp.ofLp (f t)) (WithLp.ofLp v) θ := hasDerivAt_pi.2 h
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    θ hp

theorem hasDerivAt_e3_apply {f : ℝ → E3} {v : E3} {θ : ℝ} (h : HasDerivAt f v θ) (i : Fin 3) :
    HasDerivAt (fun t => f t i) (v i) θ :=
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i)).hasFDerivAt.comp_hasDerivAt θ h

theorem hasDerivAt_cross3 {f g : ℝ → E3} {v w : E3} {θ : ℝ} (hf : HasDerivAt f v θ)
    (hg : HasDerivAt g w θ) :
    HasDerivAt (fun t => cross3 (f t) (g t)) (cross3 v (g θ) + cross3 (f θ) w) θ := by
  refine hasDerivAt_e3 fun i => ?_
  have a := fun j => hasDerivAt_e3_apply hf j
  have b := fun j => hasDerivAt_e3_apply hg j
  fin_cases i
  · have := ((a 1).mul (b 2)).sub ((a 2).mul (b 1))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [cross3]
    · simp [cross3]; ring
  · have := ((a 2).mul (b 0)).sub ((a 0).mul (b 2))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [cross3]
    · simp [cross3]; ring
  · have := ((a 0).mul (b 1)).sub ((a 1).mul (b 0))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [cross3]
    · simp [cross3]; ring

theorem cross3_zero (a : E3) : cross3 a 0 = 0 := by
  obtain ⟨e0, e1, e2⟩ := cross3_apply a 0
  refine e3_ext ?_ ?_ ?_ <;> simp only [e0, e1, e2, PiLp.zero_apply] <;> ring

theorem continuous_circ' : Continuous circ := by
  unfold circ
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        fun_prop)

/-! ### Plate cones -/

/-- A plate cone with apex `0`: a `1`-homogeneous isometric immersion `y_c` of `ℝ² ∖ {0}` into
`ℝ³`, `C²` away from `0`. Example: `y_c = ρ Γ(θ)` with `Γ` a unit-speed curve on `S²`. -/
structure NLCone where
  /-- the components of `y_c` -/
  y : Fin 3 → E2 → ℝ
  y_smooth : ∀ α, ContDiffOn ℝ 2 (y α) {0}ᶜ
  y_homog : ∀ α, ∀ t : ℝ, 0 < t → ∀ x : E2, y α (t • x) = t * y α x
  isom : ∀ x : E2, x ≠ 0 → ∀ i j : Fin 2,
    ∑ α, pd i (y α) x * pd j (y α) x = if i = j then 1 else 0

/-- The column `∂ᵢy_c(x)`. -/
def NLCone.col (C : NLCone) (i : Fin 2) (x : E2) : E3 := WithLp.toLp 2 fun α => pd i (C.y α) x

/-- The loop of normals `n_c(θ) = ∂₁y_c × ∂₂y_c (e^{iθ})`. -/
def normalLoop (C : NLCone) (θ : ℝ) : E3 := cross3 (C.col 0 (circ θ)) (C.col 1 (circ θ))

/-- The cone is flat: `D²y_c = 0` away from the apex. -/
def NLCone.IsFlat (C : NLCone) : Prop := ∀ x : E2, x ≠ 0 → ∀ α, hessSq (C.y α) x = 0

/-- The loop of normals is not a null current. -/
def NLCone.NonNeutral (C : NLCone) : Prop :=
  ∃ b : E3 → E3, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ lineIntegral b (normalLoop C) ≠ 0

namespace NLCone

variable (C : NLCone)

/-- The regularized components. -/
def yR (α : Fin 3) : E2 → ℝ := gReg (C.y α)

/-- `∂ᵢy(e^{iθ})`. -/
def cR (i : Fin 2) (α : Fin 3) (θ : ℝ) : ℝ := pd i (C.yR α) (circ θ)

/-- `∂ᵢ∂_b y(e^{iθ})`. -/
def hR (i b : Fin 2) (α : Fin 3) (θ : ℝ) : ℝ := pd i (pd b (C.yR α)) (circ θ)

/-- `Γ'`. -/
def tC (α : Fin 3) (θ : ℝ) : ℝ := -sin θ * C.cR 0 α θ + cos θ * C.cR 1 α θ

/-- `Γ''`. -/
def aC (α : Fin 3) (θ : ℝ) : ℝ :=
  -cos θ * C.cR 0 α θ - sin θ * C.cR 1 α θ +
    (-sin θ * (-sin θ * C.hR 0 0 α θ + cos θ * C.hR 1 0 α θ) +
      cos θ * (-sin θ * C.hR 0 1 α θ + cos θ * C.hR 1 1 α θ))

/-- `Γ(θ) = y_c(e^{iθ})`. -/
def Gam (θ : ℝ) : E3 := WithLp.toLp 2 fun α => C.yR α (circ θ)

/-- `T = Γ'`. -/
def Tan (θ : ℝ) : E3 := WithLp.toLp 2 fun α => C.tC α θ

/-- `A = Γ''`. -/
def Acc (θ : ℝ) : E3 := WithLp.toLp 2 fun α => C.aC α θ

/-- `n = Γ × T`. -/
def nrm (θ : ℝ) : E3 := cross3 (C.Gam θ) (C.Tan θ)

/-- `n' = Γ × A`. -/
def vel (θ : ℝ) : E3 := cross3 (C.Gam θ) (C.Acc θ)

theorem contDiff_yR (α : Fin 3) : ContDiff ℝ 2 (C.yR α) := contDiff_gReg (C.y_smooth α)

theorem hasDerivAt_cR (i : Fin 2) (α : Fin 3) (θ : ℝ) :
    HasDerivAt (C.cR i α) (-sin θ * C.hR 0 i α θ + cos θ * C.hR 1 i α θ) θ :=
  hasDerivAt_comp_circ (((contDiff_one_pd (C.contDiff_yR α) i).differentiable one_ne_zero)) θ

theorem hasDerivAt_Gam (θ : ℝ) : HasDerivAt C.Gam (C.Tan θ) θ :=
  hasDerivAt_e3 fun α =>
    hasDerivAt_comp_circ ((C.contDiff_yR α).differentiable (by norm_num)) θ

theorem hasDerivAt_Tan (θ : ℝ) : HasDerivAt C.Tan (C.Acc θ) θ := by
  refine hasDerivAt_e3 fun α => ?_
  have h := ((hasDerivAt_sin θ).neg.mul (C.hasDerivAt_cR 0 α θ)).add
    ((hasDerivAt_cos θ).mul (C.hasDerivAt_cR 1 α θ))
  refine h.congr_deriv ?_
  simp only [Acc, aC, PiLp.toLp_apply, Pi.neg_apply]; ring

theorem hasDerivAt_nrm (θ : ℝ) : HasDerivAt C.nrm (C.vel θ) θ := by
  have h := hasDerivAt_cross3 (C.hasDerivAt_Gam θ) (C.hasDerivAt_Tan θ)
  rw [cross3_self, zero_add] at h
  exact h

theorem cR_eq (i : Fin 2) (α : Fin 3) (θ : ℝ) : C.cR i α θ = pd i (C.y α) (circ θ) :=
  pd_congr (gReg_eventually (C.y α) (by rw [norm_circ]; norm_num)) i

theorem orth (θ : ℝ) (i j : Fin 2) :
    ∑ α, C.cR i α θ * C.cR j α θ = if i = j then 1 else 0 := by
  simp only [cR_eq]; exact C.isom _ (circ_ne_zero θ) i j

theorem euler (α : Fin 3) (θ : ℝ) :
    C.yR α (circ θ) = cos θ * C.cR 0 α θ + sin θ * C.cR 1 α θ :=
  (euler_circ (C.y_smooth α) (C.y_homog α) θ).symm

theorem frame (θ : ℝ) :
    ⟪C.Gam θ, C.Gam θ⟫ = 1 ∧ ⟪C.Gam θ, C.Tan θ⟫ = 0 ∧ ⟪C.Tan θ, C.Tan θ⟫ = 1 := by
  have o00 := C.orth θ 0 0
  have o01 := C.orth θ 0 1
  have o11 := C.orth θ 1 1
  simp only [Fin.sum_univ_three, ite_true, show (0 : Fin 2) ≠ 1 by decide, ite_false] at o00 o01 o11
  have hc := sin_sq_add_cos_sq θ
  simp only [inner_e3, Gam, Tan, tC, euler]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination cos θ ^ 2 * o00 + 2 * cos θ * sin θ * o01 + sin θ ^ 2 * o11 + hc
  · linear_combination -(cos θ * sin θ) * o00 + (cos θ ^ 2 - sin θ ^ 2) * o01 +
      cos θ * sin θ * o11
  · linear_combination sin θ ^ 2 * o00 - 2 * cos θ * sin θ * o01 + cos θ ^ 2 * o11 + hc

theorem frame_acc (θ : ℝ) : ⟪C.Tan θ, C.Acc θ⟫ = 0 ∧ ⟪C.Gam θ, C.Acc θ⟫ = -1 := by
  have hT := C.hasDerivAt_Tan θ
  have hG := C.hasDerivAt_Gam θ
  have h1 := hT.inner ℝ hT
  have e1 : (fun t => ⟪C.Tan t, C.Tan t⟫) = fun _ => (1 : ℝ) := funext fun t => (C.frame t).2.2
  rw [e1] at h1
  have u1 := h1.unique (hasDerivAt_const θ (1 : ℝ))
  have h2 := hG.inner ℝ hT
  have e2 : (fun t => ⟪C.Gam t, C.Tan t⟫) = fun _ => (0 : ℝ) := funext fun t => (C.frame t).2.1
  rw [e2] at h2
  have u2 := h2.unique (hasDerivAt_const θ (0 : ℝ))
  rw [real_inner_comm (C.Tan θ) (C.Acc θ)] at u1
  have := (C.frame θ).2.2
  constructor <;> linarith

theorem nrm_eq : C.nrm = normalLoop C := by
  funext θ
  have hc := sin_sq_add_cos_sq θ
  obtain ⟨e0, e1, e2⟩ := cross3_apply (C.Gam θ) (C.Tan θ)
  obtain ⟨f0, f1, f2⟩ := cross3_apply (C.col 0 (circ θ)) (C.col 1 (circ θ))
  simp only [nrm, normalLoop]
  refine e3_ext ?_ ?_ ?_
  · rw [e0, f0]; simp only [Gam, Tan, tC, col, PiLp.toLp_apply, euler, ← cR_eq]
    linear_combination (C.cR 0 1 θ * C.cR 1 2 θ - C.cR 0 2 θ * C.cR 1 1 θ) * hc
  · rw [e1, f1]; simp only [Gam, Tan, tC, col, PiLp.toLp_apply, euler, ← cR_eq]
    linear_combination (C.cR 0 2 θ * C.cR 1 0 θ - C.cR 0 0 θ * C.cR 1 2 θ) * hc
  · rw [e2, f2]; simp only [Gam, Tan, tC, col, PiLp.toLp_apply, euler, ← cR_eq]
    linear_combination (C.cR 0 0 θ * C.cR 1 1 θ - C.cR 0 1 θ * C.cR 1 0 θ) * hc

theorem Gam_eq (θ : ℝ) : C.Gam θ = cross3 (C.Tan θ) (C.nrm θ) := by
  obtain ⟨h1, h2, h3⟩ := C.frame θ
  rw [nrm, cross3_cross3, h3, real_inner_comm, h2]; simp

theorem vel_par (θ : ℝ) : C.vel θ = ⟪C.Tan θ, C.vel θ⟫ • C.Tan θ := by
  obtain ⟨h1, h2, h3⟩ := C.frame θ
  obtain ⟨a1, a2⟩ := C.frame_acc θ
  have hGv : ⟪C.vel θ, C.Gam θ⟫ = 0 := by rw [real_inner_comm]; exact inner_cross3_left _ _
  have hnv : ⟪C.vel θ, C.nrm θ⟫ = 0 := by
    rw [real_inner_comm, nrm, vel, inner_cross3_cross3, h1, a1, a2, real_inner_comm, h2]; ring
  have hGn : cross3 (C.Gam θ) (C.nrm θ) = -C.Tan θ := by
    rw [nrm, cross3_cross3, h2, h1]; simp
  have k1 : cross3 (C.Tan θ) (C.vel θ) = 0 := by
    have k0 : cross3 (C.vel θ) (cross3 (C.Gam θ) (C.nrm θ)) = 0 := by
      rw [cross3_cross3, hnv, hGv]; simp
    rw [hGn, show -C.Tan θ = (-1 : ℝ) • C.Tan θ by simp, cross3_smul_right] at k0
    rw [cross3_comm]
    have h := congrArg (fun v => (-1 : ℝ) • v) k0
    simpa using h
  have k2 := cross3_cross3 (C.Tan θ) (C.Tan θ) (C.vel θ)
  rw [k1, cross3_zero, h3, one_smul] at k2
  exact (sub_eq_zero.1 k2.symm).symm

theorem Tan_ne_zero (θ : ℝ) : C.Tan θ ≠ 0 := fun h => by
  have := (C.frame θ).2.2; rw [h, inner_zero_left] at this; exact zero_ne_one this

theorem continuous_Gam : Continuous C.Gam :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α =>
    (C.contDiff_yR α).continuous.comp continuous_circ')

theorem continuous_cR (i : Fin 2) (α : Fin 3) : Continuous (C.cR i α) :=
  (continuous_pd_of_C1 ((C.contDiff_yR α).of_le (by norm_num)) i).comp continuous_circ'

theorem continuous_hR (i b : Fin 2) (α : Fin 3) : Continuous (C.hR i b α) :=
  (continuous_pd_of_C1 (contDiff_one_pd (C.contDiff_yR α) b) i).comp continuous_circ'

theorem continuous_vel : Continuous C.vel := by
  refine continuous_cross3 C.continuous_Gam ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun α => ?_))
  simp only [aC]
  have := C.continuous_cR; have := C.continuous_hR
  fun_prop

theorem Gam_periodic : Function.Periodic C.Gam (2 * π) := fun θ => by
  simp only [Gam, circ_periodic θ]

theorem Tan_periodic : Function.Periodic C.Tan (2 * π) := fun θ => by
  simp only [Tan, tC, cR, circ_periodic θ, sin_add_two_pi, cos_add_two_pi]

theorem Acc_periodic : Function.Periodic C.Acc (2 * π) := fun θ => by
  simp only [Acc, aC, cR, hR, circ_periodic θ, sin_add_two_pi, cos_add_two_pi]

theorem nrm_periodic : Function.Periodic C.nrm (2 * π) := fun θ => by
  simp only [nrm, C.Gam_periodic θ, C.Tan_periodic θ]

theorem vel_periodic : Function.Periodic C.vel (2 * π) := fun θ => by
  simp only [vel, C.Gam_periodic θ, C.Acc_periodic θ]

/-- **Non-flat ⇒ the normal loop moves**. -/
theorem exists_vel_ne_zero (hC : ¬ C.IsFlat) : ∃ θ, C.vel θ ≠ 0 := by
  by_contra h
  push Not at h
  apply hC
  intro x hx α
  obtain ⟨θ, hθ⟩ := exists_polar hx
  obtain ⟨h1, -, -⟩ := C.frame θ
  obtain ⟨-, a2⟩ := C.frame_acc θ
  have hA : C.Acc θ = -C.Gam θ := by
    have k := cross3_cross3 (C.Gam θ) (C.Gam θ) (C.Acc θ)
    rw [show cross3 (C.Gam θ) (C.Acc θ) = 0 from h θ, cross3_zero, a2, h1, one_smul] at k
    rw [eq_sub_iff_add_eq, zero_add] at k
    rw [k]; simp
  have hQ : C.aC α θ = -C.yR α (circ θ) := by
    have := congrArg (fun v : E3 => v α) hA
    simpa [Acc, Gam] using this
  have R0 := hess_radial (C.y_smooth α) (C.y_homog α) θ 0
  have R1 := hess_radial (C.y_smooth α) (C.y_homog α) θ 1
  have hS : C.hR 1 0 α θ = C.hR 0 1 α θ := by
    simp only [hR, pd_comm (C.contDiff_yR α) 1 0]
  change cos θ * C.hR 0 0 α θ + sin θ * C.hR 1 0 α θ = 0 at R0
  change cos θ * C.hR 0 1 α θ + sin θ * C.hR 1 1 α θ = 0 at R1
  rw [hS] at R0
  simp only [aC, euler] at hQ
  rw [hS] at hQ
  have hc := sin_sq_add_cos_sq θ
  set c := cos θ; set s := sin θ
  set u := C.hR 0 0 α θ; set v := C.hR 0 1 α θ; set w := C.hR 1 1 α θ
  have hq : s ^ 2 * u - 2 * s * c * v + c ^ 2 * w = 0 := by linear_combination hQ
  have hu : u = 0 := by
    linear_combination s ^ 2 * hq + (2 * s ^ 2 * c + c ^ 3) * R0 - s * c ^ 2 * R1 -
      u * (s ^ 2 + c ^ 2 + 1) * hc
  have hv : v = 0 := by
    linear_combination -(s * c) * hq + s ^ 3 * R0 + c ^ 3 * R1 - v * (s ^ 2 + c ^ 2 + 1) * hc
  have hw : w = 0 := by
    linear_combination c ^ 2 * hq - c * s ^ 2 * R0 + s * (s ^ 2 + 2 * c ^ 2) * R1 -
      w * (s ^ 2 + c ^ 2 + 1) * hc
  have hH : ∀ i b, C.hR i b α θ = 0 := by
    intro i b; fin_cases i <;> fin_cases b
    · exact hu
    · exact hv
    · simp only [Fin.mk_one, Fin.zero_eta]; rw [hS]; exact hv
    · exact hw
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hcone : ∀ i b, pd i (pd b (C.y α)) x = 0 := fun i b => by
    rw [hθ, pd_pd_homog (C.y_smooth α) (C.y_homog α) hr (circ_ne_zero θ)]
    have := hH i b
    simp only [hR, yR] at this
    rw [pd_pd_congr (gReg_eventually (C.y α) (x := circ θ) (by rw [norm_circ]; norm_num))] at this
    rw [this, mul_zero]
  simp [hessSq, hcone]

/-- A non-transversal double point with `T(θ') = sT(θ)` is either an isolated zero of
`(Γ(t') - sΓ(t), T(t') - sT(t))` or has the same velocity. -/
theorem double_point {θ θ' s : ℝ} (hs : s ≠ 0) (hn : C.nrm θ' = C.nrm θ)
    (hT : C.Tan θ' = s • C.Tan θ) (hne : C.vel θ' ≠ C.vel θ) (hs2 : s * s = 1) :
    θ ∈ Prod.fst '' isoPts {p : ℝ × ℝ | C.Gam p.2 = s • C.Gam p.1 ∧ C.Tan p.2 = s • C.Tan p.1} := by
  have hG : C.Gam θ' = s • C.Gam θ := by
    rw [Gam_eq, Gam_eq, hT, hn, cross3_smul_left]
  have hA : C.Acc θ' ≠ s • C.Acc θ := fun hA => hne (by
    rw [vel, vel, hG, hA, cross3_smul_left, cross3_smul_right, smul_smul, hs2, one_smul])
  set p : ℝ × ℝ := (θ, θ')
  have hF1 := ((C.hasDerivAt_Gam θ').hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).sub
    (((C.hasDerivAt_Gam θ).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).const_smul s)
  have hF2 := ((C.hasDerivAt_Tan θ').hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).sub
    (((C.hasDerivAt_Tan θ).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).const_smul s)
  obtain ⟨L, hF, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] E3 × E3, HasFDerivAt (fun q : ℝ × ℝ =>
      (C.Gam q.2 - s • C.Gam q.1, C.Tan q.2 - s • C.Tan q.1)) L p ∧
      ∀ h : ℝ × ℝ, L h = (h.2 • C.Tan θ' - s • h.1 • C.Tan θ,
        h.2 • C.Acc θ' - s • h.1 • C.Acc θ) :=
    ⟨_, hF1.prodMk hF2, fun h => by simp⟩
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    rw [hL, Prod.mk_eq_zero] at hh
    obtain ⟨h1, h2⟩ := hh
    rw [hT, smul_smul, smul_smul, ← sub_smul, smul_eq_zero] at h1
    have e12 : h.2 = h.1 := by
      rcases h1 with h1 | h1
      · have : s * (h.2 - h.1) = 0 := by linear_combination h1
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hs
        · linarith
      · exact absurd h1 (C.Tan_ne_zero θ)
    rw [e12, smul_smul, mul_comm s, ← smul_smul, ← smul_sub, smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact Prod.ext h2 (e12.trans h2)
    · exact absurd (sub_eq_zero.1 h2) hA
  obtain ⟨U, hU, hUz⟩ := isolated_zero_inj hF (by simp [p, hG, hT]) hinj
  refine ⟨p, ⟨⟨hG, hT⟩, U, hU, fun q hq hqZ => hUz q hq ?_⟩, rfl⟩
  simp only [mem_ofPred_eq] at hqZ
  simp [hqZ.1, hqZ.2]

/-- **Step 1**: the exceptional parameters are countable. -/
theorem exc_countable :
    {θ | ∃ θ', C.nrm θ' = C.nrm θ ∧ C.vel θ ≠ 0 ∧ C.vel θ' ≠ 0 ∧ C.vel θ' ≠ C.vel θ}.Countable := by
  set Q : Set (ℝ × ℝ) := {p | C.nrm p.1 = C.nrm p.2}
  set Z : ℝ → Set (ℝ × ℝ) := fun s => {p | C.Gam p.2 = s • C.Gam p.1 ∧ C.Tan p.2 = s • C.Tan p.1}
  refine (((isoPts_countable Q).image Prod.fst).union
    (((isoPts_countable (Z 1)).image Prod.fst).union
      ((isoPts_countable (Z (-1))).image Prod.fst))).mono ?_
  rintro θ ⟨θ', hn, hV, hV', hne⟩
  set p : ℝ × ℝ := (θ, θ')
  have hF := ((C.hasDerivAt_nrm θ).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).sub
    ((C.hasDerivAt_nrm θ').hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  obtain ⟨L, hF, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] E3, HasFDerivAt (fun q : ℝ × ℝ =>
      C.nrm q.1 - C.nrm q.2) L p ∧ ∀ h : ℝ × ℝ, L h = h.1 • C.vel θ - h.2 • C.vel θ' :=
    ⟨_, hF, fun h => by simp⟩
  by_cases hinj : Function.Injective L
  · left
    obtain ⟨U, hU, hUz⟩ := isolated_zero_inj hF (by simp [p, hn]) hinj
    refine ⟨p, ⟨hn.symm, U, hU, fun q hq hqQ => hUz q hq ?_⟩, rfl⟩
    simp only [Q, mem_ofPred_eq] at hqQ
    simp [hqQ]
  · right
    rw [injective_iff_map_eq_zero] at hinj
    push Not at hinj
    obtain ⟨h, hLh, hh0⟩ := hinj
    rw [hL, sub_eq_zero] at hLh
    set κ := ⟪C.Tan θ, C.vel θ⟫
    set κ' := ⟪C.Tan θ', C.vel θ'⟫
    have hκ : κ ≠ 0 := fun h0 => hV (by rw [C.vel_par θ]; simp [κ] at h0 ⊢; simp [h0])
    have hκ' : κ' ≠ 0 := fun h0 => hV' (by rw [C.vel_par θ']; simp [κ'] at h0 ⊢; simp [h0])
    have h1 : h.1 ≠ 0 := fun h1 => hh0 (by
      rw [h1, zero_smul, eq_comm, smul_eq_zero] at hLh
      exact Prod.ext h1 (hLh.resolve_right hV'))
    have h2 : h.2 ≠ 0 := fun h2 => hh0 (by
      rw [h2, zero_smul, smul_eq_zero] at hLh
      exact Prod.ext (hLh.resolve_right hV) h2)
    rw [C.vel_par θ, C.vel_par θ', smul_smul, smul_smul] at hLh
    set μ := h.1 * κ / (h.2 * κ')
    have hT : C.Tan θ' = μ • C.Tan θ := by
      have := congrArg (fun v => (h.2 * κ')⁻¹ • v) hLh
      simp only [smul_smul] at this
      rw [inv_mul_cancel₀ (mul_ne_zero h2 hκ'), one_smul] at this
      rw [← this]; congr 1; simp only [μ, κ]; field_simp
    have hμ0 : μ ≠ 0 := by simp only [μ]; exact div_ne_zero (mul_ne_zero h1 hκ) (mul_ne_zero h2 hκ')
    have hμ2 : μ * μ = 1 := by
      have := (C.frame θ').2.2
      rw [hT, inner_smul_left, inner_smul_right, (C.frame θ).2.2] at this
      simpa using this
    have hμ : μ = 1 ∨ μ = -1 := by
      have : (μ - 1) * (μ + 1) = 0 := by linear_combination hμ2
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases hμ with e | e
    · left
      have := C.double_point hμ0 hn hT hne hμ2
      rw [e] at this; exact this
    · right
      have := C.double_point hμ0 hn hT hne hμ2
      rw [e] at this; exact this

/-- **[CC] Lemma 5.2(ii)**: non-flat plate cones are not neutral. -/
theorem nonNeutral_of_not_isFlat (hC : ¬ C.IsFlat) : C.NonNeutral := by
  obtain ⟨θ₀, hθ₀⟩ := C.exists_vel_ne_zero hC
  obtain ⟨b, hb, hbc, hne⟩ := nonNeutral_of_loop C.hasDerivAt_nrm C.continuous_vel
    C.nrm_periodic C.vel_periodic hθ₀ C.exc_countable
  exact ⟨b, hb, hbc, by rw [← C.nrm_eq]; exact hne⟩

end NLCone

end ClampedCone
