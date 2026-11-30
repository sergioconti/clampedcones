/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Statement
import ClampedCone.StatementSmooth
import ClampedCone.Smooth.Polar
import ClampedCone.Smooth.Glue

/-!
# Common tools for `ClampedCone.StatementSmooth`

* derivatives of components (`fderiv_component`, `pd_component`, `pd_pd_component`);
* the infimum over `O(2,3)`, resp. `SO(3)`, written with matrices, is the squared distance used
  in `ClampedCone.Statement` (`sInf_O23`, `sInf_SO3`);
* derivative identities on the unit circle: two linear maps which agree on `e_r` and `e_θ` agree
  (`clm_eq_of_er_eθ`), and a map which agrees with another one outside the unit disk has the same
  derivative on the unit circle (`fderiv_eq_of_eqOn_outside`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Real MeasureTheory Metric Set Filter Topology
open scoped Matrix

noncomputable section

namespace ClampedConeSmooth

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Components -/

theorem fderiv_component {ι : Type*} [Finite ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → EuclideanSpace ℝ ι} {x : E} (hu : DifferentiableAt ℝ u x)
    (α : ι) (v : E) : fderiv ℝ (fun y => u y α) x v = fderiv ℝ u x v α := by
  have := Fintype.ofFinite ι
  have h := ((EuclideanSpace.proj α : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp x
    hu.hasFDerivAt).fderiv
  rw [show (fun y => u y α) = (EuclideanSpace.proj α : EuclideanSpace ℝ ι →L[ℝ] ℝ) ∘ u from rfl,
    h]
  rfl

theorem differentiableAt_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {U : Set E} {n : WithTop ℕ∞}
    (hU : IsOpen U) (hu : ContDiffOn ℝ n u U) (hn : n ≠ 0) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ u x :=
  (hu.differentiableOn hn).differentiableAt (hU.mem_nhds hx)

theorem differentiableAt_fderiv_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {U : Set E}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ (fderiv ℝ u) x :=
  differentiableAt_of_contDiffOn hU (hu.fderiv_of_isOpen hU (m := 1) (by norm_num))
    one_ne_zero hx

theorem contDiffOn_component {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → EuclideanSpace ℝ ι} {U : Set E} {n : WithTop ℕ∞}
    (hu : ContDiffOn ℝ n u U) (α : ι) : ContDiffOn ℝ n (fun y => u y α) U :=
  (EuclideanSpace.proj α : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.comp_contDiffOn hu

/-- `∂ᵢu^α = (Du eᵢ)^α`. -/
theorem pd_component {ι : Type*} [Finite ι] {u : ℝ² → EuclideanSpace ℝ ι} {x : ℝ²}
    (hu : DifferentiableAt ℝ u x) (α : ι) (i : Fin 2) :
    ClampedConeStatement.pd i (fun y => u y α) x = fderiv ℝ u x (e i) α :=
  fderiv_component hu α _

/-- `∂ᵢ∂ⱼu^α = (D²u (eᵢ, eⱼ))^α`. -/
theorem pd_pd_component {ι : Type*} [Fintype ι] {u : ℝ² → EuclideanSpace ℝ ι} {U : Set ℝ²}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {x : ℝ²} (hx : x ∈ U) (α : ι) (i j : Fin 2) :
    ClampedConeStatement.pd i (ClampedConeStatement.pd j (fun y => u y α)) x =
      fderiv ℝ (fderiv ℝ u) x (e i) (e j) α := by
  have hev : ClampedConeStatement.pd j (fun y => u y α) =ᶠ[𝓝 x]
      fun y => fderiv ℝ u y (e j) α :=
    Filter.mem_of_superset (hU.mem_nhds hx) fun y hy =>
      pd_component (differentiableAt_of_contDiffOn hU hu two_ne_zero hy) α j
  change fderiv ℝ (ClampedConeStatement.pd j (fun y => u y α)) x (EuclideanSpace.single i 1) = _
  rw [hev.fderiv_eq]
  set L : (ℝ² →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    (EuclideanSpace.proj α : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (e j))
  have h := (L.hasFDerivAt.comp x
    (differentiableAt_fderiv_of_contDiffOn hU hu hx).hasFDerivAt).fderiv
  rw [show (fun y => fderiv ℝ u y (e j) α) = L ∘ fderiv ℝ u from rfl, h]
  rfl

/-! ### Distances to `O(2,3)` and `SO(3)` -/

theorem infDist_sq_eq_sInf {X : Type*} [PseudoMetricSpace X] (x : X) {S : Set X}
    (hS : S.Nonempty) : Metric.infDist x S ^ 2 = sInf ((fun y => dist x y ^ 2) '' S) := by
  set g : ℝ → ℝ := fun t => max t 0 ^ 2
  have hg : Monotone g := fun a b hab => by
    simp only [g]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max hab le_rfl) 2
  have hgc : Continuous g := (continuous_id.max continuous_const).pow 2
  have hne : (dist x '' S).Nonempty := hS.image _
  have hbdd : BddBelow (dist x '' S) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact dist_nonneg⟩
  have h := hg.map_csInf_of_continuousAt hgc.continuousAt hne hbdd
  have e1 : Metric.infDist x S = sInf (dist x '' S) := by
    rw [Metric.infDist_eq_iInf, sInf_image']
  have e2 : g '' (dist x '' S) = (fun y => dist x y ^ 2) '' S := by
    rw [image_image]; congr 1; funext y; simp [g]
  have h0 : 0 ≤ sInf (dist x '' S) :=
    Real.sInf_nonneg fun _ ⟨y, _, hy⟩ => hy ▸ dist_nonneg
  rw [e1, ← e2, ← h]
  simp only [g, max_eq_left h0]

theorem dist_sq_toLp {ι : Type*} [Fintype ι] (P Q : ι → ℝ) :
    dist (WithLp.toLp 2 P : EuclideanSpace ℝ ι) (WithLp.toLp 2 Q) ^ 2 = ∑ k, (P k - Q k) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.dist_eq, sq_abs]

/-- The infimum over `O(2,3)` in `StatementSmooth` is `distO23²` of `ClampedCone.Statement`. -/
theorem sInf_O23 (F : Matrix (Fin 3) (Fin 2) ℝ) :
    sInf {d | ∃ R : Matrix (Fin 3) (Fin 2) ℝ, Rᵀ * R = 1 ∧
      d = ∑ α, ∑ i, (F α i - R α i) ^ 2} =
    ClampedConeStatement.distO23 (WithLp.toLp 2 fun ι : Fin 2 × Fin 3 => F ι.2 ι.1) ^ 2 := by
  have hmem : ∀ R : Matrix (Fin 3) (Fin 2) ℝ, (WithLp.toLp 2 fun ι : Fin 2 × Fin 3 => R ι.2 ι.1) ∈
      ClampedConeStatement.O23 ↔ Rᵀ * R = 1 := fun R => by
    simp only [ClampedConeStatement.O23, mem_ofPred_eq]
    constructor
    · intro h; ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using h i j
    · intro h i j; have := congrFun (congrFun h i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hd : ∀ R : Matrix (Fin 3) (Fin 2) ℝ,
      dist (WithLp.toLp 2 fun ι : Fin 2 × Fin 3 => F ι.2 ι.1)
        (WithLp.toLp 2 fun ι : Fin 2 × Fin 3 => R ι.2 ι.1) ^ 2 =
      ∑ α, ∑ i, (F α i - R α i) ^ 2 := fun R => by
    rw [dist_sq_toLp, Fintype.sum_prod_type, Finset.sum_comm]
  have hne : ClampedConeStatement.O23.Nonempty := by
    set R0 : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    refine ⟨_, (hmem R0).2 ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R0, Matrix.mul_apply, Fin.sum_univ_three]
  unfold ClampedConeStatement.distO23
  rw [infDist_sq_eq_sInf _ hne]
  congr 1
  ext d
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨_, (hmem R).2 hR, hd R⟩
  · rintro ⟨P, hP, rfl⟩
    have hPe : (WithLp.toLp 2 fun ι : Fin 2 × Fin 3 => (Matrix.of fun α i => P (i, α)) ι.2 ι.1) =
        P := rfl
    refine ⟨Matrix.of fun α i => P (i, α), (hmem _).1 (by rw [hPe]; exact hP), ?_⟩
    rw [← hd, hPe]

/-- The infimum over `SO(3)` in `StatementSmooth` is `dist²(·, SO3)` of
`ClampedCone.Statement`. -/
theorem sInf_SO3 (F : Matrix (Fin 3) (Fin 3) ℝ) :
    sInf {d | ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧
      d = ∑ α, ∑ k, (F α k - R α k) ^ 2} =
    ClampedConeStatement.distSO3 (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => F ι.1 ι.2) ^ 2 := by
  have hmem : ∀ R : Matrix (Fin 3) (Fin 3) ℝ, (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => R ι.1 ι.2) ∈
      ClampedConeStatement.SO3 ↔ Rᵀ * R = 1 ∧ R.det = 1 := fun R => by
    simp only [ClampedConeStatement.SO3, mem_ofPred_eq]
    have hR : (Matrix.of fun α i => R α i) = R := rfl
    rw [show (Matrix.of fun α i => (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => R ι.1 ι.2) (α, i)) = R
      from rfl]
    constructor
    · rintro ⟨h, hdet⟩
      refine ⟨?_, hdet⟩
      ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using h i j
    · rintro ⟨h, hdet⟩
      refine ⟨fun i j => ?_, hdet⟩
      have := congrFun (congrFun h i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hd : ∀ R : Matrix (Fin 3) (Fin 3) ℝ,
      dist (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => F ι.1 ι.2)
        (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => R ι.1 ι.2) ^ 2 =
      ∑ α, ∑ k, (F α k - R α k) ^ 2 := fun R => by
    rw [dist_sq_toLp, Fintype.sum_prod_type]
  have hne : ClampedConeStatement.SO3.Nonempty :=
    ⟨_, (hmem 1).2 ⟨by simp, by simp⟩⟩
  unfold ClampedConeStatement.distSO3
  rw [infDist_sq_eq_sInf _ hne]
  congr 1
  ext d
  constructor
  · rintro ⟨R, hR, hdet, rfl⟩
    exact ⟨_, (hmem R).2 ⟨hR, hdet⟩, hd R⟩
  · rintro ⟨P, hP, rfl⟩
    have hPe : (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => (Matrix.of fun α k => P (α, k)) ι.1 ι.2) =
        P := rfl
    obtain ⟨h1, h2⟩ := (hmem (Matrix.of fun α k => P (α, k))).1 (by rw [hPe]; exact hP)
    exact ⟨Matrix.of fun α k => P (α, k), h1, h2, by rw [← hd, hPe]⟩

/-! ### The unit circle -/

/-- Two linear maps on `ℝ²` which agree on `e_r(θ)` and `e_θ(θ)` are equal. -/
theorem clm_eq_of_er_eθ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : ℝ² →L[ℝ] F} {θ : ℝ} (hr : A (er θ) = B (er θ)) (hθ : A (eθ θ) = B (eθ θ)) : A = B := by
  ext1 v
  rw [eq_er_add_eθ v θ]
  simp only [map_add, map_smul, hr, hθ]

theorem circ_eq_er (θ : ℝ) : ClampedConeStatement.circ θ = er θ := (er_eq θ).symm

/-- A point of the unit circle is `e_r(arg x)`. -/
theorem eq_er_of_norm_eq_one {x : ℝ²} (hx : ‖x‖ = 1) : x = er (Complex.arg (toC x)) := by
  conv_lhs => rw [eq_norm_smul_er x, hx, one_smul]

/-- If `u = v` on `{|y| ≥ 1}` and both are differentiable at `x ∈ ∂B₁`, then
`Du(x) = Dv(x)`: the half plane `{y · x ≥ 1}` lies in `{|y| ≥ 1}`. -/
theorem fderiv_eq_of_eqOn_outside {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : ℝ² → F} {x : ℝ²} (hx : ‖x‖ = 1) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (h : ∀ y : ℝ², 1 ≤ ‖y‖ → u y = v y) :
    fderiv ℝ u x = fderiv ℝ v x := by
  set f : ℝ² →L[ℝ] ℝ := innerSL ℝ x
  set H : Set ℝ² := f ⁻¹' Ici 1
  have hHc : Convex ℝ H := (convex_Ici (1 : ℝ)).linear_preimage f.toLinearMap
  have hfx : f x = 1 := by
    simp only [f, innerSL_apply_apply, real_inner_self_eq_norm_sq, hx, one_pow]
  have hint : (interior H).Nonempty := by
    have hsub : {y : ℝ² | 1 < f y} ⊆ H := fun y (hy : 1 < f y) => le_of_lt hy
    refine ⟨(2 : ℝ) • x, interior_mono hsub ?_⟩
    rw [(isOpen_lt continuous_const f.continuous).interior_eq]
    change 1 < f ((2 : ℝ) • x)
    rw [map_smul, hfx]; norm_num
  have hxH : x ∈ H := by change 1 ≤ f x; rw [hfx]
  have hU : UniqueDiffWithinAt ℝ H x := uniqueDiffWithinAt_convex hHc hint (subset_closure hxH)
  have hHout : ∀ y ∈ H, 1 ≤ ‖y‖ := fun y (hy : 1 ≤ f y) => by
    have h1 : f y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    rw [hx, one_mul] at h1
    exact hy.trans h1
  have h1 : HasFDerivWithinAt u (fderiv ℝ v x) H x :=
    hv.hasFDerivAt.hasFDerivWithinAt.congr (fun y hy => h y (hHout y hy)) (h x (hHout x hxH))
  exact hU.eq hu.hasFDerivAt.hasFDerivWithinAt h1

/-! ### Partial derivatives and integrals -/

theorem contDiffOn_pd {g : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)
    (i : Fin 2) : ContDiffOn ℝ 1 (ClampedConeStatement.pd i g) U :=
  (hg.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const

theorem continuousOn_pd {g : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U)
    (i : Fin 2) : ContinuousOn (ClampedConeStatement.pd i g) U :=
  (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

/-- The integral over `B₁` of a nonnegative function continuous near `B̄₁`, as a lower
integral. -/
theorem ofReal_integral_ball {g : ℝ² → ℝ} {U : Set ℝ²} (hBU : closedBall 0 1 ⊆ U)
    (hg : ContinuousOn g U) (hg0 : ∀ x ∈ ball (0 : ℝ²) 1, 0 ≤ g x) :
    ENNReal.ofReal (∫ x in ball (0 : ℝ²) 1, g x) = ∫⁻ x in ball (0 : ℝ²) 1, ENNReal.ofReal (g x) :=
  ofReal_integral_eq_lintegral_ofReal
    (((hg.mono hBU).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall)
    (ae_restrict_of_forall_mem measurableSet_ball hg0)

/-- The norm on `ℝ²`, the function `ρ` along whose level set `{ρ = 1} = ∂B₁` we glue. -/
theorem convex_norm_le_one : Convex ℝ {x : ℝ² | ‖x‖ ≤ 1} := by
  have : {x : ℝ² | ‖x‖ ≤ 1} = closedBall 0 1 := by ext; simp
  rw [this]; exact convex_closedBall 0 1

theorem volume_norm_eq_one : volume {x : ℝ² | ‖x‖ = 1} = 0 :=
  volume_levelSet_eq_zero convex_norm_le_one fun t ht x => by
    rw [norm_smul, Real.norm_of_nonneg ht.le]

/-- `∂ᵢ∂ⱼg = D²g (eᵢ, eⱼ)` for a scalar `g` which is `C²` near `x`. -/
theorem pd_pd_scalar {g : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)
    {x : ℝ²} (hx : x ∈ U) (i j : Fin 2) :
    ClampedConeStatement.pd i (ClampedConeStatement.pd j g) x =
      fderiv ℝ (fderiv ℝ g) x (e i) (e j) := by
  set L : (ℝ² →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e j)
  have h := (L.hasFDerivAt.comp x
    (differentiableAt_fderiv_of_contDiffOn hU hg hx).hasFDerivAt).fderiv
  change fderiv ℝ (L ∘ fderiv ℝ g) x (EuclideanSpace.single i 1) = _
  rw [h]
  rfl

/-! ### Cones on the unit circle -/

section ConeCircle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G G' : ℝ → F}

theorem cone_er (hper : ∀ θ, G (θ + 2 * π) = G θ) (θ : ℝ) : cone G (er θ) = G θ := by
  rw [show er θ = (1 : ℝ) • er θ by rw [one_smul], cone_smul_er hper zero_le_one, one_smul]

theorem fderiv_cone_er_er (hG : ContDiff ℝ 1 G) (hper : ∀ θ, G (θ + 2 * π) = G θ)
    (hG' : ∀ θ, HasDerivAt G (G' θ) θ) (θ : ℝ) : fderiv ℝ (cone G) (er θ) (er θ) = G θ := by
  have h := fderiv_cone hG hper hG' one_pos θ (er θ)
  rw [one_smul] at h
  rw [h]
  simp only [er_apply_zero, er_apply_one]
  rw [show cos θ * cos θ + sin θ * sin θ = 1 by nlinarith [sin_sq_add_cos_sq θ],
    show -cos θ * sin θ + sin θ * cos θ = 0 by ring, one_smul, zero_smul, add_zero]

theorem fderiv_cone_er_eθ (hG : ContDiff ℝ 1 G) (hper : ∀ θ, G (θ + 2 * π) = G θ)
    (hG' : ∀ θ, HasDerivAt G (G' θ) θ) (θ : ℝ) : fderiv ℝ (cone G) (er θ) (eθ θ) = G' θ := by
  have h := fderiv_cone hG hper hG' one_pos θ (eθ θ)
  rw [one_smul] at h
  rw [h]
  simp only [eθ_apply_zero, eθ_apply_one]
  rw [show -sin θ * cos θ + cos θ * sin θ = 0 by ring,
    show -(-sin θ) * sin θ + cos θ * cos θ = 1 by nlinarith [sin_sq_add_cos_sq θ], one_smul,
    zero_smul, zero_add]

end ConeCircle

theorem er_ne_zero' (θ : ℝ) : er θ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_er]; exact one_ne_zero

theorem exists_polar {x : ℝ²} (hx : x ≠ 0) : ∃ r θ : ℝ, 0 < r ∧ x = r • er θ :=
  ⟨‖x‖, _, norm_pos_iff.2 hx, eq_norm_smul_er x⟩

end ClampedConeSmooth
