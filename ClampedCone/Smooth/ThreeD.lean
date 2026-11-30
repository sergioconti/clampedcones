/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Smooth.Plate

/-!
# `ThreeDScaling` from `ThreeDLowerBound` and `threeD_upper_bound_y3H`

The Kirchhoff–Love extension `y_c(x, t) = u_c(x) + t ν_c(x)` of the plate cone `u_c = cone Γ`
has `ν_c(e_r(θ)) = ∂₁u_c × ∂₂u_c = (cos θ Γ − sin θ Γ') × (sin θ Γ + cos θ Γ') = Γ × Γ'`, so on
the lateral boundary it is `Γ(θ) + t Γ(θ) × Γ'(θ)` (`cone3_lateral`).

* Lower bound: a clamped competitor is glued to `y_c` across the lateral boundary
  `{|(z₀, z₁)| = 1}` inside the slab `ℝ² × (-h/2, h/2)`; `hasWeakPartialDeriv_glue` with
  `ρ(z) = |(z₀, z₁)|` gives its weak derivatives on the slab.
* Upper bound: the competitor `y3H` of `ClampedCone/ThreeD/Upper` is `C¹` on `ℝ³` and equals `y_c`
  for `|(z₀, z₁)| > h/2`, in particular on the lateral boundary.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open Real MeasureTheory Metric Set Filter Topology
open scoped Matrix ENNReal

noncomputable section

namespace ClampedConeSmooth

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open ClampedConeStatement (horiz cone3 normal pdVec)

/-! ### The horizontal projection -/

/-- The horizontal projection `z ↦ (z₀, z₁)` as a continuous linear map. -/
def hz : ℝ³ →L[ℝ] ℝ² := Sobolev.projInit (m := 2)

theorem horiz_eq_hz (z : ℝ³) : horiz z = hz z := ClampedConeStatement.horiz_eq z

theorem horiz_apply_zero (z : ℝ³) : horiz z 0 = z 0 := rfl
theorem horiz_apply_one (z : ℝ³) : horiz z 1 = z 1 := rfl

theorem norm_horiz_sq (z : ℝ³) : ‖horiz z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem continuous_normHoriz : Continuous fun z : ℝ³ => ‖horiz z‖ := by
  simp only [horiz_eq_hz]; exact hz.continuous.norm

theorem convex_normHoriz_le : Convex ℝ {z : ℝ³ | ‖horiz z‖ ≤ 1} := by
  have : {z : ℝ³ | ‖horiz z‖ ≤ 1} = hz.toLinearMap ⁻¹' closedBall 0 1 := by
    ext z; simp [horiz_eq_hz]
  rw [this]; exact (convex_closedBall 0 1).linear_preimage _

theorem volume_normHoriz_eq_one : volume {z : ℝ³ | ‖horiz z‖ = 1} = 0 :=
  volume_levelSet_eq_zero convex_normHoriz_le fun t ht z => by
    simp only [horiz_eq_hz, map_smul, norm_smul, Real.norm_of_nonneg ht.le]

theorem isOpen_slab (h : ℝ) : IsOpen (ClampedConeStatement.slab h) :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).continuous

theorem convex_slab (h : ℝ) : Convex ℝ (ClampedConeStatement.slab h) :=
  (convex_Ioo _ _).linear_preimage (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).toLinearMap

/-- A point with `(z₀, z₁) = e_r(θ)` is `(cos θ, sin θ, z₂)`. -/
theorem eq_of_horiz_eq_er {z : ℝ³} {θ : ℝ} (hz : horiz z = er θ) :
    z = !₂[cos θ, sin θ, z 2] := by
  have h0 := congrArg (fun x : ℝ² => x 0) hz
  have h1 := congrArg (fun x : ℝ² => x 1) hz
  simp only [horiz_apply_zero, horiz_apply_one, er_apply_zero, er_apply_one] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

theorem horiz_lateral (θ t : ℝ) : horiz !₂[cos θ, sin θ, t] = er θ := by
  rw [er_eq]; rfl

/-! ### The Kirchhoff–Love extension of the cone -/

section Cone

variable {Γ : ℝ → ℝ³} (hΓ : ContDiff ℝ 2 Γ) (hper : ∀ θ, Γ (θ + 2 * π) = Γ θ)
include hΓ hper

/-- The columns of `Du_c` on the unit circle. -/
theorem pdVec_ucC (θ : ℝ) (i : Fin 2) :
    pdVec (ucC Γ) i (er θ) = fderiv ℝ (cone Γ) (er θ) (e i) := by
  ext α
  exact pd_component (differentiableAt_cone (contDiff_one_of_two hΓ) hper (er_ne_zero' θ)) α i

/-- The normal of the cone on the unit circle is `Γ × Γ'`. -/
theorem normal_ucC (θ : ℝ) : normal (ucC Γ) (er θ) = cross (Γ θ) (deriv Γ θ) := by
  have h := fun i => fderiv_ucone hΓ hper one_pos θ (e i)
  simp only [one_smul] at h
  unfold normal
  rw [pdVec_ucC hΓ hper, pdVec_ucC hΓ hper, h, h]
  have hsc := sin_sq_add_cos_sq θ
  ext α; fin_cases α
  · simp [ClampedConeStatement.cross, cross, e]
    linear_combination (Γ θ 1 * deriv Γ θ 2 - Γ θ 2 * deriv Γ θ 1) * hsc
  · simp [ClampedConeStatement.cross, cross, e]
    linear_combination (Γ θ 2 * deriv Γ θ 0 - Γ θ 0 * deriv Γ θ 2) * hsc
  · simp [ClampedConeStatement.cross, cross, e]
    linear_combination (Γ θ 0 * deriv Γ θ 1 - Γ θ 1 * deriv Γ θ 0) * hsc

/-- On the lateral boundary, `y_c(e_r(θ), t) = Γ(θ) + t Γ(θ) × Γ'(θ)`. -/
theorem cone3_lateral {z : ℝ³} {θ : ℝ} (hz : horiz z = er θ) (α : Fin 3) :
    cone3 (ucC Γ) α z = (Γ θ + z 2 • cross (Γ θ) (deriv Γ θ)) α := by
  unfold cone3
  rw [hz, normal_ucC hΓ hper, ucC_eq]
  simp only [cone_er hper, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem contDiffOn_normal (α : Fin 3) :
    ContDiffOn ℝ 1 (fun x => normal (ucC Γ) x α) {0}ᶜ := by
  have hp : ∀ i β, ContDiffOn ℝ 1 (ClampedConeStatement.pd i (ucC Γ β)) {0}ᶜ := fun i β =>
    contDiffOn_pd isOpen_compl_singleton (ucC_smooth hΓ hper β) i
  fin_cases α
  · exact ((hp 0 1).mul (hp 1 2)).sub ((hp 0 2).mul (hp 1 1))
  · exact ((hp 0 2).mul (hp 1 0)).sub ((hp 0 0).mul (hp 1 2))
  · exact ((hp 0 0).mul (hp 1 1)).sub ((hp 0 1).mul (hp 1 0))

theorem contDiffOn_cone3 (α : Fin 3) :
    ContDiffOn ℝ 1 (cone3 (ucC Γ) α) {z | horiz z ≠ 0} := by
  have hmaps : MapsTo (fun z : ℝ³ => horiz z) {z | horiz z ≠ 0} {0}ᶜ := fun z hz => hz
  have hh : ContDiff ℝ 1 (fun z : ℝ³ => horiz z) := by
    rw [show (fun z : ℝ³ => horiz z) = hz from funext horiz_eq_hz]; exact hz.contDiff
  have h1 : ContDiffOn ℝ 1 (fun z => ucC Γ α (horiz z)) {z | horiz z ≠ 0} :=
    ((ucC_smooth hΓ hper α).of_le (by norm_num)).comp hh.contDiffOn hmaps
  have h2 : ContDiffOn ℝ 1 (fun z => normal (ucC Γ) (horiz z) α) {z | horiz z ≠ 0} :=
    (contDiffOn_normal hΓ hper α).comp hh.contDiffOn hmaps
  have h3 : ContDiff ℝ 1 (fun z : ℝ³ => z 2) := by
    have := (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff (n := 1)
    exact this
  exact h1.add (h3.contDiffOn.mul h2)

end Cone

/-! ### The energy -/

/-- The integrand of `energy3d`. -/
def dens3 (y : ℝ³ → ℝ³) (z : ℝ³) : ℝ :=
  sInf {d | ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 ∧ R.det = 1 ∧
    d = ∑ α, ∑ k, (fderiv ℝ y z (e k) α - R α k) ^ 2}

/-- The cylinder `B₁ × (-h/2, h/2)` of `energy3d` is `cyl 1 h` of `ClampedCone.Statement`. -/
theorem cyl_one_eq (h : ℝ) :
    {z : ℝ³ | z 0 ^ 2 + z 1 ^ 2 < 1 ∧ |z 2| < h / 2} = ClampedConeStatement.cyl 1 h := by
  ext z
  simp only [ClampedConeStatement.cyl, mem_ofPred_eq, mem_ball_zero_iff, mem_Ioo, abs_lt,
    ← norm_horiz_sq, sq_lt_one_iff₀ (norm_nonneg _)]

theorem energy3d_eq (h : ℝ) (y : ℝ³ → ℝ³) :
    energy3d h y = h⁻¹ * ∫ z in ClampedConeStatement.cyl 1 h, dens3 y z := by
  rw [← cyl_one_eq]; rfl

theorem dens3_nonneg (y : ℝ³ → ℝ³) (z : ℝ³) : 0 ≤ dens3 y z :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hd⟩ => hd ▸
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dens3_eq (y : ℝ³ → ℝ³) (z : ℝ³) :
    dens3 y z = ClampedConeStatement.distSO3
      (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => fderiv ℝ y z (e ι.2) ι.1) ^ 2 :=
  sInf_SO3 (Matrix.of fun α k => fderiv ℝ y z (e k) α)

theorem continuousOn_dens3 {y : ℝ³ → ℝ³} {U : Set ℝ³} (hU : IsOpen U)
    (hy : ContDiffOn ℝ 1 y U) : ContinuousOn (dens3 y) U := by
  have hc : ∀ α k, ContinuousOn (fun z => fderiv ℝ y z (e k) α) U := fun α k =>
    (EuclideanSpace.proj α : ℝ³ →L[ℝ] ℝ).continuous.comp_continuousOn
      ((hy.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  refine (((continuous_infDist_pt _).comp_continuousOn ?_).pow 2).congr fun z _ => dens3_eq y z
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun ι => hc ι.1 ι.2)

/-- The closed cylinder `B̄_R × [-h/2, h/2]` is compact. -/
theorem isCompact_closedCyl (R h : ℝ) :
    IsCompact {z : ℝ³ | ‖horiz z‖ ≤ R ∧ |z 2| ≤ h / 2} := by
  refine isCompact_of_isClosed_isBounded ((isClosed_le continuous_normHoriz continuous_const).inter
    (isClosed_le ((EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).continuous.abs)
      continuous_const)) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨|R| + |h|, fun z ⟨hR, hh⟩ => ?_⟩
  have h2 : ‖z‖ ^ 2 = ‖horiz z‖ ^ 2 + z 2 ^ 2 := by
    rw [norm_horiz_sq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hR' : ‖horiz z‖ ≤ |R| := hR.trans (le_abs_self R)
  have hh' : |z 2| ≤ |h| := hh.trans (by linarith [le_abs_self h, abs_nonneg h])
  have : ‖z‖ ^ 2 ≤ (|R| + |h|) ^ 2 := by
    rw [h2]
    nlinarith [norm_nonneg (horiz z), abs_nonneg (z 2), sq_abs (z 2), abs_nonneg R, abs_nonneg h]
  exact (pow_le_pow_iff_left₀ (norm_nonneg z) (by positivity) two_ne_zero).1 this

/-- The energy per unit thickness as a lower integral. -/
theorem ofReal_energy3d {y : ℝ³ → ℝ³} {U : Set ℝ³} {h : ℝ} (hh : 0 < h) (hU : IsOpen U)
    (hy : ContDiffOn ℝ 1 y U) (hKU : {z : ℝ³ | ‖horiz z‖ ≤ 1 ∧ |z 2| ≤ h / 2} ⊆ U) :
    ENNReal.ofReal (energy3d h y) = ENNReal.ofReal h⁻¹ *
      ∫⁻ z in ClampedConeStatement.cyl 1 h, ENNReal.ofReal (dens3 y z) := by
  have hsub : ClampedConeStatement.cyl 1 h ⊆ {z : ℝ³ | ‖horiz z‖ ≤ 1 ∧ |z 2| ≤ h / 2} :=
    fun z ⟨h1, h2⟩ => ⟨(mem_ball_zero_iff.1 h1).le, abs_le.2 ⟨h2.1.le, h2.2.le⟩⟩
  have hmeas : MeasurableSet (ClampedConeStatement.cyl 1 h) := by
    rw [ClampedConeStatement.cyl_eq]
    exact (Sobolev.isOpen_cylinder isOpen_ball _ _).measurableSet
  rw [energy3d_eq, ENNReal.ofReal_mul (inv_nonneg.2 hh.le), ofReal_integral_eq_lintegral_ofReal
    ((((continuousOn_dens3 hU hy).mono hKU).integrableOn_compact
      (isCompact_closedCyl 1 h)).mono_set hsub)
    (ae_restrict_of_forall_mem hmeas fun z _ => dens3_nonneg y z)]

/-! ### The bounds -/

section Bounds

variable {Γ : ℝ → ℝ³} (hΓ : ContDiff ℝ 2 Γ) (hper : ∀ θ, Γ (θ + 2 * π) = Γ θ)
include hΓ hper

/-- **Lower bound** for clamped `C¹` competitors, from `ThreeDLowerBound`. -/
theorem threeD_lower (hS : ∀ θ, ‖Γ θ‖ = 1) (hsp : ∀ θ, ‖deriv Γ θ‖ = 1)
    (hgc : ¬ ∃ a b : ℝ³, ∀ θ, Γ θ = cos θ • a + sin θ • b) :
    ∃ c > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ y : ℝ³ → ℝ³, IsClamped3d Γ h y →
      c * h ^ 2 * log (1 / h) ≤ energy3d h y := by
  obtain ⟨c, hc, H⟩ := ClampedConeStatement.threeDLowerBound_proof (ucC Γ)
    (ucC_smooth hΓ hper) ucC_homog (ucC_isom hΓ hper hS hsp) (ucC_nonflat hΓ hper hgc)
  refine ⟨c, hc, fun h hh h1 y ⟨⟨U, hUo, hKU, hy⟩, hbc⟩ => ?_⟩
  set ρ : ℝ³ → ℝ := fun z => ‖horiz z‖
  set V : Set ℝ³ := {z | horiz z ≠ 0}
  have hKU' : {z : ℝ³ | ‖horiz z‖ ≤ 1 ∧ |z 2| ≤ h / 2} ⊆ U := fun z ⟨h1, h2⟩ => hKU
    ⟨by rw [← norm_horiz_sq]; nlinarith [norm_nonneg (horiz z)], h2⟩
  have hVo : IsOpen V := by
    rw [show V = (fun z : ℝ³ => horiz z) ⁻¹' {0}ᶜ from rfl, show (fun z : ℝ³ => horiz z) = hz
      from funext horiz_eq_hz]
    exact isOpen_compl_singleton.preimage hz.continuous
  have habs : ∀ z ∈ ClampedConeStatement.slab h, |z 2| ≤ h / 2 := fun z hz =>
    abs_le.2 ⟨hz.1.le, hz.2.le⟩
  have hSU : {z | ρ z ≤ 1} ∩ ClampedConeStatement.slab h ⊆ U := fun z hz =>
    hKU' ⟨hz.1, habs z hz.2⟩
  have hSV : {z | 1 ≤ ρ z} ∩ ClampedConeStatement.slab h ⊆ V := fun z hz (h0 : horiz z = 0) => by
    have := hz.1; simp only [mem_ofPred_eq, ρ, h0, norm_zero] at this; linarith
  have hy1 : ∀ α, ContDiffOn ℝ 1 (fun z => y z α) U := fun α => contDiffOn_component hy α
  have hc1 : ∀ α, ContDiffOn ℝ 1 (cone3 (ucC Γ) α) V := contDiffOn_cone3 hΓ hper
  -- `y = y_c` on the lateral boundary
  have h12 : ∀ α, ∀ z ∈ ClampedConeStatement.slab h, ρ z = 1 → y z α = cone3 (ucC Γ) α z := by
    intro α z hz hρ
    set θ := Complex.arg (toC (horiz z))
    have hhz : horiz z = er θ := eq_er_of_norm_eq_one hρ
    have hb := hbc θ (z 2) (habs z hz)
    rw [← eq_of_horiz_eq_er hhz] at hb
    rw [cone3_lateral hΓ hper hhz, hb]
  -- the glued competitor
  set yg : Fin 3 → ℝ³ → ℝ := fun α => glue ρ (fun z => y z α) (cone3 (ucC Γ) α)
  set Dyg : Fin 3 → Fin 3 → ℝ³ → ℝ := fun α k =>
    glue ρ (fun z => fderiv ℝ (fun z => y z α) z (EuclideanSpace.single k 1))
      (fun z => fderiv ℝ (cone3 (ucC Γ) α) z (EuclideanSpace.single k 1))
  have hD : ∀ α k, ClampedConeStatement.HasWeakPartialDeriv k (Dyg α k) (yg α)
      (ClampedConeStatement.slab h) := fun α k =>
    hasWeakPartialDeriv_glue (isOpen_slab h) (convex_slab h) continuous_normHoriz
      convex_normHoriz_le volume_normHoriz_eq_one hUo hVo hSU hSV (hy1 α) (hc1 α) (h12 α) k
  have hK2 := isCompact_closedCyl 2 h
  have hsub2 : ClampedConeStatement.cyl 2 h ⊆ {z : ℝ³ | ‖horiz z‖ ≤ 2 ∧ |z 2| ≤ h / 2} :=
    fun z ⟨h1, h2⟩ => ⟨(mem_ball_zero_iff.1 h1).le, abs_le.2 ⟨h2.1.le, h2.2.le⟩⟩
  have hL2 : ∀ {f₁ f₂ : ℝ³ → ℝ}, ContinuousOn f₁ U → ContinuousOn f₂ V →
      MemLp (glue ρ f₁ f₂) 2 (volume.restrict (ClampedConeStatement.cyl 2 h)) := fun h₁ h₂ =>
    (memLp_glue hK2 continuous_normHoriz
      (h₁.mono fun z hz => hKU' ⟨hz.1, hz.2.2⟩)
      (h₂.mono fun z hz (h0 : horiz z = 0) => by
        have := hz.1; simp only [mem_ofPred_eq, h0, norm_zero] at this; linarith) 2).mono_measure
      (Measure.restrict_mono hsub2 le_rfl)
  have hdc : ∀ {f : ℝ³ → ℝ} {W : Set ℝ³}, IsOpen W → ContDiffOn ℝ 1 f W → ∀ k : Fin 3,
      ContinuousOn (fun z => fderiv ℝ f z (EuclideanSpace.single k 1)) W := fun hW hf k =>
    (hf.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const
  have hout : ∀ α, ∀ᵐ z : ℝ³, z ∈ ClampedConeStatement.slab h → 1 ≤ ‖horiz z‖ →
      yg α z = cone3 (ucC Γ) α z := fun α =>
    Eventually.of_forall fun z hz hz1 => by
      rcases eq_or_lt_of_le hz1 with h1' | h1'
      · rw [show yg α z = y z α from glue_of_le (show ρ z ≤ 1 from h1'.ge)]
        exact h12 α z hz h1'.symm
      · exact glue_of_lt h1'
  have key := H h hh h1 yg Dyg hD (fun α => hL2 (hy1 α).continuousOn (hc1 α).continuousOn)
    (fun α k => hL2 (hdc hUo (hy1 α) k) (hdc hVo (hc1 α) k)) hout
  have hE : ClampedConeStatement.energy3 h Dyg = ENNReal.ofReal (energy3d h y) := by
    rw [ofReal_energy3d hh hUo hy hKU']
    unfold ClampedConeStatement.energy3
    congr 1
    have hmeas : MeasurableSet (ClampedConeStatement.cyl 1 h) := by
      rw [ClampedConeStatement.cyl_eq]
      exact (Sobolev.isOpen_cylinder isOpen_ball _ _).measurableSet
    refine setLIntegral_congr_fun hmeas fun z hz => ?_
    have hz1 : ρ z ≤ 1 := (mem_ball_zero_iff.1 hz.1).le
    have hzU : z ∈ U := hKU' ⟨hz1, abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩⟩
    have hd := differentiableAt_of_contDiffOn hUo hy one_ne_zero hzU
    have hDy : (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => Dyg ι.1 ι.2 z) =
        WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => fderiv ℝ y z (e ι.2) ι.1 := by
      congr 1; funext ι
      rw [show Dyg ι.1 ι.2 z = _ from glue_of_le hz1]
      exact fderiv_component hd ι.1 _
    rw [dens3_eq, hDy]
  rw [hE] at key
  have hnn : 0 ≤ energy3d h y := by
    rw [energy3d_eq]
    exact mul_nonneg (inv_nonneg.2 hh.le) (integral_nonneg fun z => dens3_nonneg y z)
  exact (ENNReal.ofReal_le_ofReal_iff hnn).1 key

/-- **Upper bound**, from `threeD_upper_bound_y3H`: the competitor `y3H` is `C¹` and equals the
Kirchhoff–Love extension of the cone on `{|(z₀, z₁)| > h/2}`. -/
theorem threeD_upper (hS : ∀ θ, ‖Γ θ‖ = 1) (hsp : ∀ θ, ‖deriv Γ θ‖ = 1) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ y : ℝ³ → ℝ³, IsClamped3d Γ h y ∧
      energy3d h y ≤
        (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) / 12 * h ^ 2 * log (1 / h) +
          C * h ^ 2 := by
  set Cn := ClampedConeStatement.toNLCone (ucC Γ) (ucC_smooth hΓ hper) ucC_homog
    (ucC_isom hΓ hper hS hsp)
  obtain ⟨K, H⟩ := ClampedCone.threeD_upper_bound_y3H Cn
  refine ⟨max K 0, fun h hh h1 => ?_⟩
  set y : ℝ³ → ℝ³ := fun z => WithLp.toLp 2 fun α => ClampedCone.y3H Cn h α z
  have hy : ContDiff ℝ 1 y := contDiff_euclidean.2 fun α => ClampedCone.contDiff_y3H Cn h α
  refine ⟨y, ⟨⟨univ, isOpen_univ, subset_univ _, hy.contDiffOn⟩, fun θ t _ => ?_⟩, ?_⟩
  · ext α
    have hz : h / 2 < ‖Sobolev.projInit (!₂[cos θ, sin θ, t] : ℝ³)‖ := by
      rw [← ClampedConeStatement.horiz_eq, horiz_lateral, norm_er]; linarith
    change ClampedCone.y3H Cn h α !₂[cos θ, sin θ, t] = _
    rw [ClampedCone.y3H_eq_cone Cn hh α hz, ← ClampedConeStatement.cone3_eq,
      cone3_lateral hΓ hper (horiz_lateral θ t)]
    simp
  · have hκ0 : 0 ≤ ∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
    have hlog : 0 ≤ log (1 / h) := log_nonneg (by rw [le_div_iff₀ hh]; linarith)
    have hR : 0 ≤ (∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2) / 12 * h ^ 2 * log (1 / h) +
        max K 0 * h ^ 2 := by positivity
    have hmeas : MeasurableSet (ClampedConeStatement.cyl 1 h) := by
      rw [ClampedConeStatement.cyl_eq]
      exact (Sobolev.isOpen_cylinder isOpen_ball _ _).measurableSet
    rw [← ENNReal.ofReal_le_ofReal_iff hR, ofReal_energy3d hh isOpen_univ hy.contDiffOn
      (subset_univ _)]
    have hEq : ClampedConeStatement.energy3 h (ClampedCone.Dy3H Cn h) = ENNReal.ofReal h⁻¹ *
        ∫⁻ z in ClampedConeStatement.cyl 1 h, ENNReal.ofReal (dens3 y z) := by
      unfold ClampedConeStatement.energy3
      congr 1
      refine setLIntegral_congr_fun hmeas fun z _ => ?_
      have hDy : (WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => ClampedCone.Dy3H Cn h ι.1 ι.2 z) =
          WithLp.toLp 2 fun ι : Fin 3 × Fin 3 => fderiv ℝ y z (e ι.2) ι.1 := by
        congr 1; funext ι
        exact fderiv_component (hy.differentiable one_ne_zero z) ι.1 _
      rw [dens3_eq, hDy]
    rw [← hEq, ClampedConeStatement.energy3_eq]
    refine (H h hh h1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hk : Cn.kappa = ∫ θ in 0..2 * π, ‖deriv (deriv Γ) θ + Γ θ‖ ^ 2 :=
      kappaPlate_ucC hΓ hper
    rw [hk]
    gcongr
    exact le_max_left _ _

end Bounds

end ClampedConeSmooth
