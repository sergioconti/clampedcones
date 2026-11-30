/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.ThreeD.Part5
import ClampedCone.Plate.Extension
/-!
# Proof of [CC] Theorem 2.2, part 6: integration and rescaling

[CC] §8, Steps 3–4.
* Scaling: for `w(x) = λ⁻¹ u(λx)`, `Dw(x) = Du(λx)` and `D²w(x) = λ D²u(λx)` (`gradU_scale`,
  `hessSqU_scale`).
* Volumes of balls (bounded by squares) and of cylinders.
* Tonelli: `∫_{B₁} ∫_{Qc(λx, h)} f ≤ h² ∫_{B_{λ+h} × I_h} f` (`lintegral_lintegral_Qc_le`).
* `threeD_reduction`: with `λ = 1 + h/4`, the rescaled plate map `w(x) = λ⁻¹ u(λx)` is admissible
  and `E_{h/λ}(w) ≤ A E^{3d}_h(y) + C₂ h²` ([CC] (8.2) and Step 4).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric Sobolev
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone
namespace ThreeD

/-! ### Scaling -/

theorem pd_scale {f : E2 → ℝ} (hf : Differentiable ℝ f) (c l : ℝ) (i : Fin 2) :
    pd i (fun x => c * f (l • x)) = fun x => c * l * pd i f (l • x) := by
  funext x
  have h1 : HasFDerivAt (fun x : E2 => l • x) (l • ContinuousLinearMap.id ℝ E2) x :=
    (l • ContinuousLinearMap.id ℝ E2).hasFDerivAt
  have h2 := ((hf (l • x)).hasFDerivAt.comp x h1).const_mul c
  have h2' : HasFDerivAt (fun x => c * f (l • x)) _ x := h2
  unfold pd
  rw [h2'.fderiv]
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq, map_smul,
    smul_eq_mul]
  ring

theorem gradU_scale {u : Fin 3 → E2 → ℝ} (hu : ∀ α, Differentiable ℝ (u α)) {l : ℝ} (hl : l ≠ 0)
    (x : E2) : gradU (fun α x => l⁻¹ * u α (l • x)) x = gradU u (l • x) := by
  ext ι
  simp only [gradU_apply]
  rw [pd_scale (hu ι.2), inv_mul_cancel₀ hl]
  simp

theorem hessSqU_scale {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) {l : ℝ} (hl : l ≠ 0)
    (x : E2) : hessSqU (fun α x => l⁻¹ * u α (l • x)) x = l ^ 2 * hessSqU u (l • x) := by
  unfold hessSqU hessSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_scale ((hu α).differentiable (by norm_num)),
    pd_scale ((contDiff_one_pd (hu α) j).differentiable one_ne_zero)]
  beta_reduce
  rw [inv_mul_cancel₀ hl]
  ring

/-! ### Volumes -/

theorem ball_subset_cube (r : ℝ) : ball (0 : E2) r ⊆ Rigidity.cube 0 r := by
  intro x hx j
  rw [mem_ball_zero_iff] at hx
  simpa using (Rigidity.abs_le_norm x j).trans_lt hx

theorem volume_ball_le (r : ℝ) (hr : 0 ≤ r) :
    volume (ball (0 : E2) r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
  refine (measure_mono (ball_subset_cube r)).trans (le_of_eq ?_)
  rw [Rigidity.volume_cube, ← ENNReal.ofReal_pow (by positivity)]
  congr 1; ring

theorem volume_cylinder (Ω : Set E2) {a b : ℝ} (_hab : a ≤ b) :
    volume (Sobolev.cylinder Ω a b) = volume Ω * ENNReal.ofReal (b - a) := by
  rw [← (cylEquiv_measurePreserving (m := 2)).measure_preimage_equiv,
    preimage_cylEquiv_cylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]

/-! ### Tonelli -/

theorem measurableSet_pairs (h l : ℝ) :
    MeasurableSet {q : E2 × E3s | q.2 ∈ Qc (l • q.1) h} := by
  refine IsOpen.measurableSet ?_
  have : {q : E2 × E3s | q.2 ∈ Qc (l • q.1) h} =
      (⋂ j : Fin 2, {q : E2 × E3s | |q.2 (Fin.castSucc j) - l * q.1 j| < h / 2}) ∩
        {q : E2 × E3s | q.2 (Fin.last 2) ∈ Ioo (-(h / 2)) (h / 2)} := by
    ext q
    simp [Qc, Sq, Sobolev.cylinder, Rigidity.cube]
  rw [this]
  refine IsOpen.inter (isOpen_iInter_of_finite fun j => isOpen_lt ?_ continuous_const) ?_
  · fun_prop
  · exact isOpen_Ioo.preimage (by fun_prop)

theorem volume_section_le {h l : ℝ} (hh : 0 < h) (hl : 1 ≤ l) (z : E3s) :
    volume {x : E2 | (x, z) ∈ {q : E2 × E3s | q.2 ∈ Qc (l • q.1) h}} ≤
      ENNReal.ofReal (h ^ 2) := by
  have hl0 : 0 < l := by linarith
  have hsub : {x : E2 | (x, z) ∈ {q : E2 × E3s | q.2 ∈ Qc (l • q.1) h}} ⊆
      Rigidity.cube (l⁻¹ • projInit z) (h / 2) := by
    intro x hx j
    have h1 := hx.1 j
    simp only [PiLp.smul_apply, smul_eq_mul] at h1 ⊢
    have e : l⁻¹ * projInit z j - x j = l⁻¹ * (projInit z j - l * x j) := by field_simp
    rw [abs_sub_comm, e, abs_mul, abs_of_pos (inv_pos.2 hl0)]
    calc l⁻¹ * |projInit z j - l * x j| ≤ 1 * |projInit z j - l * x j| :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hl) (abs_nonneg _)
      _ < h / 2 := by rw [one_mul]; exact h1
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [Rigidity.volume_cube, ← ENNReal.ofReal_pow (by positivity)]
  congr 1; ring

/-- Tonelli: `∫_{B₁} ∫_{Qc(λx, h)} f ≤ h² ∫_{B_{λ+h} × I_h} f`. -/
theorem lintegral_lintegral_Qc_le {h l : ℝ} (hh : 0 < h) (hl : 1 ≤ l) {f : E3s → ℝ≥0∞}
    (hf : AEMeasurable f) :
    ∫⁻ x in ball (0 : E2) 1, ∫⁻ z in Qc (l • x) h, f z ≤
      ENNReal.ofReal (h ^ 2) *
        ∫⁻ z in Sobolev.cylinder (ball (0 : E2) (l + h)) (-(h / 2)) (h / 2), f z := by
  set P := {q : E2 × E3s | q.2 ∈ Qc (l • q.1) h} with hP_def
  have hPm : MeasurableSet P := measurableSet_pairs h l
  set Z := Sobolev.cylinder (ball (0 : E2) (l + h)) (-(h / 2)) (h / 2) with hZ
  have hZm : MeasurableSet Z := (isOpen_cylinder isOpen_ball _ _).measurableSet
  have e1 : ∀ x : E2, ∫⁻ z in Qc (l • x) h, f z = ∫⁻ z, P.indicator 1 (x, z) * f z := by
    intro x
    rw [← lintegral_indicator (isOpen_Qc _ h).measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ Qc (l • x) h
    · rw [indicator_of_mem hz, indicator_of_mem (show (x, z) ∈ P from hz), Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show (x, z) ∉ P from hz), zero_mul]
  simp_rw [e1]
  have hmeas : AEMeasurable (Function.uncurry fun (x : E2) (z : E3s) => P.indicator 1 (x, z) * f z)
      ((volume.restrict (ball (0 : E2) 1)).prod volume) :=
    ((measurable_one.indicator hPm).aemeasurable).mul hf.comp_snd
  rw [lintegral_lintegral_swap hmeas]
  have hl0 : 0 < l := by linarith
  have e2 : ∀ z, ∫⁻ x in ball (0 : E2) 1, P.indicator 1 (x, z) * f z ≤
      Z.indicator (fun _ => ENNReal.ofReal (h ^ 2)) z * f z := by
    intro z
    have hmx : Measurable fun x : E2 => P.indicator (1 : E2 × E3s → ℝ≥0∞) (x, z) :=
      (measurable_one.indicator hPm).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const _ hmx]
    refine mul_le_mul_left ?_ _
    by_cases hz : z ∈ Z
    · rw [indicator_of_mem hz]
      have hsm : MeasurableSet {x : E2 | (x, z) ∈ P} :=
        hPm.preimage (measurable_id.prodMk measurable_const)
      calc ∫⁻ x in ball (0 : E2) 1, P.indicator 1 (x, z)
          ≤ ∫⁻ x, P.indicator (1 : E2 × E3s → ℝ≥0∞) (x, z) := setLIntegral_le_lintegral _ _
        _ = volume {x : E2 | (x, z) ∈ P} := by
            rw [← lintegral_indicator_one hsm]
            refine lintegral_congr fun x => ?_
            by_cases hx : (x, z) ∈ P
            · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x : E2 | (x, z) ∈ P} from hx)]
              rfl
            · rw [indicator_of_notMem hx,
                indicator_of_notMem (show x ∉ {x : E2 | (x, z) ∈ P} from hx)]
        _ ≤ ENNReal.ofReal (h ^ 2) := volume_section_le hh hl z
    · rw [indicator_of_notMem hz]
      refine (setLIntegral_mono' measurableSet_ball fun x hx => ?_).trans_eq
        (lintegral_zero (μ := volume.restrict (ball (0 : E2) 1)))
      rw [indicator_of_notMem]
      intro hxP
      apply hz
      refine Qc_subset hh ?_ hxP
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
      rw [mem_ball_zero_iff] at hx
      nlinarith
  refine (lintegral_mono e2).trans (le_of_eq ?_)
  have e3 : ∀ z, Z.indicator (fun _ => ENNReal.ofReal (h ^ 2)) z * f z =
      Z.indicator (fun z => ENNReal.ofReal (h ^ 2) * f z) z := fun z => by
    by_cases hz : z ∈ Z <;> simp [hz]
  simp_rw [e3]
  rw [lintegral_indicator hZm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-! ### The reduction to a plate -/

/-- **Reduction** ([CC] §8, Steps 3–4): a three-dimensional competitor at thickness `h` gives an
admissible plate map `w` with `E_{h/(1+h/4)}(w) ≤ A E^{3d}_h(y) + C₂ h²`. -/
theorem threeD_reduction (ker : Kernel) (C : NLCone) : ∃ A C₂ : ℝ, 0 ≤ A ∧ 0 ≤ C₂ ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 / 8 → ∀ (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ),
    Hyp h y Dy →
    (∀ α, ∀ᵐ z : E3s, z ∈ Sobolev.cylinder (univ : Set E2) (-(h / 2)) (h / 2) →
      1 ≤ ‖projInit z‖ → y α z = cone3 C α z) →
    ∃ w : Fin 3 → E2 → ℝ, AdmissibleN C w ∧
      energyN (h / (1 + h / 4)) w ≤ ENNReal.ofReal A * (ENNReal.ofReal h⁻¹ *
        ∫⁻ z in Sobolev.cylinder (ball (0 : E2) 1) (-(h / 2)) (h / 2),
          ENNReal.ofReal (dSy Dy z ^ 2)) + ENNReal.ofReal (C₂ * h ^ 2) := by
  obtain ⟨A, B, hA, hB, hpt⟩ := pointwise_bound ker C
  obtain ⟨Kc, hKc, hcol⟩ := collar_dist_le C
  refine ⟨A, 4 * A * Kc ^ 2 + 4 * B, hA, by positivity, ?_⟩
  intro h hh hh8 y Dy H heq
  set l : ℝ := 1 + h / 4 with hl_def
  have hl1 : 1 ≤ l := by rw [hl_def]; linarith
  have hl0 : 0 < l := by linarith
  set u := uM ker C h y with hu_def
  have hu2 : ∀ α, ContDiff ℝ 2 (u α) := fun α => contDiff_uM ker C hh H α
  refine ⟨fun α x => l⁻¹ * u α (l • x), ⟨fun α => contDiff_const.mul
    ((hu2 α).comp (contDiff_const_smul l)), fun α x hx => ?_⟩, ?_⟩
  · have hlx : 1 + h / 4 ≤ ‖l • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl0]; nlinarith
    rw [hu_def, uM_eq_cone ker C hh heq α hlx, C.y_homog α l hl0 x, ← mul_assoc,
      inv_mul_cancel₀ hl0.ne', one_mul]
  -- the energy of `w`
  set Q2 := Sobolev.cylinder (ball (0 : E2) 2) (-(h / 2)) (h / 2) with hQ2
  have hQ2m : MeasurableSet Q2 := (isOpen_cylinder isOpen_ball _ _).measurableSet
  set ft : E3s → ℝ≥0∞ := Q2.indicator fun z => ENNReal.ofReal (dSy Dy z ^ 2) with hft
  have hftm : AEMeasurable ft := by
    rw [hft, aemeasurable_indicator_iff hQ2m]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((aesm_dSy fun α k => (H.memD α k).aestronglyMeasurable).aemeasurable.pow_const 2)
  have hptw : ∀ x ∈ ball (0 : E2) 1,
      ENNReal.ofReal (dO (gradU (fun α x => l⁻¹ * u α (l • x)) x) ^ 2 +
        (h / l) ^ 2 * hessSqU (fun α x => l⁻¹ * u α (l • x)) x) ≤
      ENNReal.ofReal (A * (h ^ 3)⁻¹) * (∫⁻ z in Qc (l • x) h, ft z) +
        ENNReal.ofReal (B * h ^ 2) := by
    intro x hx
    rw [gradU_scale (fun α => (hu2 α).differentiable (by norm_num)) hl0.ne',
      hessSqU_scale hu2 hl0.ne']
    have hp : ‖l • x‖ + h < 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
      rw [mem_ball_zero_iff] at hx
      nlinarith
    have e : (h / l) ^ 2 * (l ^ 2 * hessSqU u (l • x)) = h ^ 2 * hessSqU u (l • x) := by
      field_simp
    rw [e]
    refine (ENNReal.ofReal_le_ofReal (hpt hh H hp)).trans ?_
    refine (ENNReal.ofReal_add_le).trans (add_le_add (le_of_eq ?_) le_rfl)
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
      (integrableOn_dSy_sq (volume_Qc_lt_top _ hh) (memLp_Qc hh H hp))
      (ae_of_all _ fun _ => sq_nonneg _)]
    congr 1
    refine setLIntegral_congr_fun (isOpen_Qc _ h).measurableSet fun z hz => ?_
    rw [hft, indicator_of_mem (Qc_subset hh hp hz)]
  have h1 : energyN (h / l) (fun α x => l⁻¹ * u α (l • x)) ≤
      ENNReal.ofReal (A * (h ^ 3)⁻¹) * (∫⁻ x in ball (0 : E2) 1, ∫⁻ z in Qc (l • x) h, ft z) +
        ENNReal.ofReal (B * h ^ 2) * ENNReal.ofReal 4 := by
    unfold energyN
    refine (setLIntegral_mono' measurableSet_ball hptw).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_const]
    refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
    have := volume_ball_le 1 zero_le_one
    simpa using this
  have h2 := lintegral_lintegral_Qc_le hh hl1 hftm
  -- splitting the cylinder `B_{l+h} × I_h`
  set Q1 := Sobolev.cylinder (ball (0 : E2) 1) (-(h / 2)) (h / 2) with hQ1
  set Col := Sobolev.cylinder {x : E2 | 1 ≤ ‖x‖ ∧ ‖x‖ < 2} (-(h / 2)) (h / 2) with hCol
  have hColm : MeasurableSet Col := by
    have h12 : MeasurableSet {x : E2 | 1 ≤ ‖x‖ ∧ ‖x‖ < 2} :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    exact (h12.preimage projInit.continuous.measurable).inter (measurableSet_Ioo.preimage
      (EuclideanSpace.proj (Fin.last 2) : _ →L[ℝ] ℝ).continuous.measurable)
  have h3 : ∫⁻ z in Sobolev.cylinder (ball (0 : E2) (l + h)) (-(h / 2)) (h / 2), ft z ≤
      (∫⁻ z in Q1, ENNReal.ofReal (dSy Dy z ^ 2)) + ENNReal.ofReal (4 * Kc ^ 2 * h ^ 3) := by
    have hsub : Sobolev.cylinder (ball (0 : E2) (l + h)) (-(h / 2)) (h / 2) ⊆ Q1 ∪ Col := by
      intro z hz
      by_cases h1z : ‖projInit z‖ < 1
      · exact Or.inl ⟨mem_ball_zero_iff.2 h1z, hz.2⟩
      · refine Or.inr ⟨⟨not_lt.1 h1z, ?_⟩, hz.2⟩
        have := mem_ball_zero_iff.1 hz.1
        rw [hl_def] at this
        linarith
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
    · refine (setLIntegral_mono' (isOpen_cylinder isOpen_ball _ _).measurableSet
        fun z hz => ?_)
      rw [hft, indicator_of_mem (show z ∈ Q2 from ⟨ball_subset_ball (by norm_num) hz.1, hz.2⟩)]
    · have hb : ∫⁻ z in Col, ft z ≤ ∫⁻ _z in Col, ENNReal.ofReal ((Kc * (h / 2)) ^ 2) := by
        refine setLIntegral_mono_ae' hColm ?_
        filter_upwards [hcol H.grad H.memD heq] with z hz hzC
        refine (indicator_le_self _ _ z).trans (ENNReal.ofReal_le_ofReal ?_)
        exact pow_le_pow_left₀ (dSy_nonneg Dy z) (hz hzC) 2
      refine hb.trans ?_
      rw [setLIntegral_const]
      have hv : volume Col ≤ ENNReal.ofReal 16 * ENNReal.ofReal h := by
        refine (measure_mono (show Col ⊆ Q2 from fun z hz =>
          ⟨mem_ball_zero_iff.2 hz.1.2, hz.2⟩)).trans ?_
        rw [hQ2, volume_cylinder _ (by linarith)]
        have e : h / 2 - -(h / 2) = h := by ring
        rw [e]
        refine mul_le_mul' ((volume_ball_le 2 (by norm_num)).trans (le_of_eq ?_)) le_rfl
        norm_num
      refine (mul_le_mul' le_rfl hv).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
  -- conclusion
  have hfin : ENNReal.ofReal (A * (h ^ 3)⁻¹) * (ENNReal.ofReal (h ^ 2) *
      ((∫⁻ z in Q1, ENNReal.ofReal (dSy Dy z ^ 2)) + ENNReal.ofReal (4 * Kc ^ 2 * h ^ 3))) +
      ENNReal.ofReal (B * h ^ 2) * ENNReal.ofReal 4 =
      ENNReal.ofReal A * (ENNReal.ofReal h⁻¹ * ∫⁻ z in Q1, ENNReal.ofReal (dSy Dy z ^ 2)) +
        ENNReal.ofReal ((4 * A * Kc ^ 2 + 4 * B) * h ^ 2) := by
    rw [← mul_assoc, mul_add, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← mul_assoc]
    have e1 : A * (h ^ 3)⁻¹ * h ^ 2 = A * h⁻¹ := by field_simp
    have e2 : A * h⁻¹ * (4 * Kc ^ 2) * h ^ 3 + B * h ^ 2 * 4 =
        (4 * A * Kc ^ 2 + 4 * B) * h ^ 2 := by field_simp
    rw [e1, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), e2,
      ENNReal.ofReal_mul hA, mul_assoc]
  rw [← hfin]
  refine h1.trans (add_le_add (mul_le_mul' le_rfl (h2.trans ?_)) le_rfl)
  exact mul_le_mul' le_rfl h3

end ThreeD
end ClampedCone
