/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.ThreeD.Part2
/-!
# Proof of [CC] Theorem 2.2, part 3: rigidity on cubes and thickness averages

On the cube `Q = (p + (-h/2, h/2)²) × I_h` (`Qc p h`, a cube of side `h` in the sense of
`rigidity`, `Qc_eq_cube`), the rigidity estimate of Friesecke, James and Müller gives a rotation
`M ∈ SO(3)` with `∫_Q |∇y - M|² ≤ C_F ∫_Q dist²(∇y, SO(3))` (`fjm_on_Qc`, from
`FJMAffine.fjm_rotation` of `rigidity`), and Jensen in the thickness variable gives
`∫_S |∂ᵢȳ - M|² ≤ h⁻¹ ∫_Q |∂ᵢy - M|²` (`jensen_Qc`). These are the ingredients of [CC] §8, Step 2.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric Sobolev
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone
namespace ThreeD

/-- The horizontal square `p + (-h/2, h/2)²`. -/
def Sq (p : E2) (h : ℝ) : Set E2 := Rigidity.cube p (h / 2)

/-- The cube `(p + (-h/2, h/2)²) × (-h/2, h/2)`. -/
def Qc (p : E2) (h : ℝ) : Set E3s := Sobolev.cylinder (Sq p h) (-(h / 2)) (h / 2)

theorem Qc_eq_cube (p : E2) (h : ℝ) : Qc p h = Rigidity.cube (cylPt p 0) (h / 2) := by
  ext z
  simp only [Qc, Sq, Sobolev.cylinder, Rigidity.cube, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change |z (Fin.last 2) - (cylPt p 0) (Fin.last 2)| < h / 2
      rw [cylPt_last, sub_zero, abs_lt]; exact ⟨h2, h3⟩
    · simpa using h1 j
  · intro h
    have hl := h (Fin.last 2)
    rw [cylPt_last, sub_zero] at hl
    exact ⟨fun j => by simpa using h (Fin.castSucc j), abs_lt.1 hl⟩

theorem isOpen_Qc (p : E2) (h : ℝ) : IsOpen (Qc p h) := by
  rw [Qc_eq_cube]; exact Rigidity.isOpen_cube _ _

theorem volume_Sq (p : E2) {h : ℝ} (hh : 0 < h) : volume (Sq p h) = ENNReal.ofReal (h ^ 2) := by
  rw [Sq, Rigidity.volume_cube, ← ENNReal.ofReal_pow (by positivity)]
  congr 1; ring

theorem volume_Qc (p : E2) {h : ℝ} (hh : 0 < h) : volume (Qc p h) = ENNReal.ofReal (h ^ 3) := by
  rw [Qc_eq_cube, Rigidity.volume_cube, ← ENNReal.ofReal_pow (by positivity)]
  congr 1; ring

theorem norm_sub_le_of_mem_Sq {p w : E2} {h : ℝ} (hh : 0 < h) (hw : w ∈ Sq p h) :
    ‖w - p‖ ≤ h := by
  have := Rigidity.norm_le_of_forall_abs_le (w - p) (by positivity : (0 : ℝ) ≤ h / 2)
    fun j => by simpa using (hw j).le
  simp only [Nat.cast_ofNat] at this
  linarith

theorem Sq_subset_ball {p : E2} {h R : ℝ} (hh : 0 < h) (hp : ‖p‖ + h < R) :
    Sq p h ⊆ ball (0 : E2) R := by
  intro w hw
  have h1 := norm_sub_le_of_mem_Sq hh hw
  rw [mem_ball_zero_iff]
  calc ‖w‖ = ‖(w - p) + p‖ := by rw [sub_add_cancel]
    _ ≤ ‖w - p‖ + ‖p‖ := norm_add_le _ _
    _ < R := by linarith

theorem Qc_subset {p : E2} {h R : ℝ} (hh : 0 < h) (hp : ‖p‖ + h < R) :
    Qc p h ⊆ Sobolev.cylinder (ball (0 : E2) R) (-(h / 2)) (h / 2) :=
  fun _ hz => ⟨Sq_subset_ball hh hp hz.1, hz.2⟩

/-! ### Competitors -/

/-- The hypotheses on a competitor used here (from `Admissible3`, `ThreeD/Lower`). -/
structure Hyp (h : ℝ) (y : Fin 3 → E3s → ℝ) (Dy : Fin 3 → Fin 3 → E3s → ℝ) : Prop where
  grad : ∀ α k, DeGiorgi.HasWeakPartialDeriv k (Dy α k) (y α)
    (Sobolev.cylinder (univ : Set E2) (-(h / 2)) (h / 2))
  memy : ∀ α, MemLp (y α) 2
      (volume.restrict (Sobolev.cylinder (ball (0 : E2) 2) (-(h / 2)) (h / 2)))
  memD : ∀ α k, MemLp (Dy α k) 2
    (volume.restrict (Sobolev.cylinder (ball (0 : E2) 2) (-(h / 2)) (h / 2)))

/-- `dist(∇y(z), SO(3))`. -/
def dSy (Dy : Fin 3 → Fin 3 → E3s → ℝ) (z : E3s) : ℝ := infDist (toE9 fun α k => Dy α k z) SO3

theorem dSy_nonneg (Dy : Fin 3 → Fin 3 → E3s → ℝ) (z : E3s) : 0 ≤ dSy Dy z := infDist_nonneg

theorem aesm_toE9 {μ : Measure E3s} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (hD : ∀ α k, AEStronglyMeasurable (Dy α k) μ) :
    AEStronglyMeasurable (fun z => toE9 fun α k => Dy α k z) μ := by
  have h1 : AEMeasurable (fun z => fun ι : Fin 3 × Fin 3 => Dy ι.1 ι.2 z) μ :=
    aemeasurable_pi_iff.2 fun ι => (hD ι.1 ι.2).aemeasurable
  exact ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable h1).aestronglyMeasurable

theorem aesm_dSy {μ : Measure E3s} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (hD : ∀ α k, AEStronglyMeasurable (Dy α k) μ) : AEStronglyMeasurable (dSy Dy) μ :=
  (continuous_infDist_pt SO3).comp_aestronglyMeasurable (aesm_toE9 hD)

theorem dSy_sq_le (Dy : Fin 3 → Fin 3 → E3s → ℝ) (z : E3s) :
    dSy Dy z ^ 2 ≤ 2 * infDist (toE9 fun _ _ => 0) SO3 ^ 2 + 2 * ∑ α, ∑ k, Dy α k z ^ 2 := by
  have h1 := infDist_le_infDist_add_dist (x := toE9 fun α k => Dy α k z)
    (y := toE9 fun _ _ => (0 : ℝ)) (s := SO3)
  rw [dist_toE9] at h1
  simp only [sub_zero] at h1
  have h0 := infDist_nonneg (x := toE9 fun α k => Dy α k z) (s := SO3)
  have hs00 : 0 ≤ ∑ α, ∑ k, Dy α k z ^ 2 := by positivity
  have hs := Real.sq_sqrt hs00
  have hs0 := Real.sqrt_nonneg (∑ α, ∑ k, Dy α k z ^ 2)
  unfold dSy
  nlinarith [sq_nonneg (infDist (toE9 fun _ _ => (0 : ℝ)) SO3 - √(∑ α, ∑ k, Dy α k z ^ 2))]

theorem integrableOn_dSy_sq {Ω : Set E3s} (hΩ : volume Ω < ⊤) {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (hD : ∀ α k, MemLp (Dy α k) 2 (volume.restrict Ω)) :
    IntegrableOn (fun z => dSy Dy z ^ 2) Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ⟩
  have hi : Integrable (fun z => ∑ α, ∑ k, Dy α k z ^ 2) (volume.restrict Ω) :=
    integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun k _ => (hD α k).integrable_sq
  refine Integrable.mono'
    (g := fun z => 2 * infDist (toE9 fun _ _ => 0) SO3 ^ 2 + 2 * ∑ α, ∑ k, Dy α k z ^ 2)
    ((integrable_const _).add (hi.const_mul 2))
    ((aesm_dSy fun α k => (hD α k).aestronglyMeasurable).pow 2) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact dSy_sq_le Dy z

theorem volume_Qc_lt_top (p : E2) {h : ℝ} (hh : 0 < h) : volume (Qc p h) < ⊤ := by
  rw [volume_Qc p hh]; exact ENNReal.ofReal_lt_top

theorem memLp_Qc {h : ℝ} (hh : 0 < h) {y : Fin 3 → E3s → ℝ} {Dy : Fin 3 → Fin 3 → E3s → ℝ}
    (H : Hyp h y Dy) {p : E2} (hp : ‖p‖ + h < 2) (α k : Fin 3) :
    MemLp (Dy α k) 2 (volume.restrict (Qc p h)) :=
  (H.memD α k).mono_measure (Measure.restrict_mono (Qc_subset hh hp) le_rfl)

open Rigidity Rigidity.CofDist Rigidity.TruncationSO in
/-- Rigidity on the cube `Qc p h` (Friesecke–James–Müller, `rigidity`), uniformly in `p` and `h`. -/
theorem fjm_on_Qc : ∃ CF : ℝ, 0 ≤ CF ∧ ∀ {h : ℝ}, 0 < h → ∀ {y : Fin 3 → E3s → ℝ}
    {Dy : Fin 3 → Fin 3 → E3s → ℝ}, Hyp h y Dy → ∀ {p : E2}, ‖p‖ + h < 2 →
    ∃ M : Fin 3 → Fin 3 → ℝ, toE9 M ∈ SO3 ∧
      ∫ z in Qc p h, ∑ α, ∑ k, (Dy α k z - M α k) ^ 2 ≤ CF * ∫ z in Qc p h, dSy Dy z ^ 2 := by
  obtain ⟨L, R, hLip⟩ := isLipschitzSet_cube (n := 3)
  obtain ⟨CF, hCF, hF⟩ := FJMAffine.fjm_rotation (n := 3) L R
  refine ⟨CF, hCF, fun {h} hh {y Dy} H {p} hp => ?_⟩
  have hQ := Qc_eq_cube p h
  have hsub := Qc_subset hh hp
  have hQs : Qc p h ⊆ Sobolev.cylinder (univ : Set E2) (-(h / 2)) (h / 2) :=
    fun z hz => ⟨mem_univ _, hz.2⟩
  obtain ⟨A, hArot, hA⟩ := hF (Qc p h) (by rw [hQ]; exact hLip _ _ (by positivity))
    (by rw [hQ]; exact isPreconnected_cube _ _) (fun z => WithLp.toLp 2 fun j => y j z)
    (fun i j => Dy j i)
    (fun j => (H.memy j).mono_measure (Measure.restrict_mono hsub le_rfl))
    (fun i j => memLp_Qc hh H hp j i)
    (fun i j => (H.grad j i).restrict (isOpen_Qc p h) hQs)
  refine ⟨fun α k => toMat A α k, ?_, ?_⟩
  · rw [mem_SO3_iff_matrix]
    have hR : IsRotation (matL (toMat A)) := by rw [matL_toMat]; exact hArot
    exact (isRotation_matL_iff _).1 hR
  have e1 : ∀ z, ∑ α, ∑ k, (Dy α k z - toMat A α k) ^ 2 =
      fnorm (jacL (fun i j => Dy j i) z - A) ^ 2 := by
    intro z
    conv_rhs => rw [← matL_toMat A]
    exact (fnorm_matL_sub_sq (fun α k => Dy α k z) (fun α k => toMat A α k)).symm
  simp_rw [e1]
  refine hA.trans (mul_le_mul_of_nonneg_left ?_ hCF)
  refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
    (integrableOn_dSy_sq (volume_Qc_lt_top p hh) (memLp_Qc hh H hp)) (ae_of_all _ fun z => ?_)
  exact pow_le_pow_left₀ (distSO_nonneg _) (distSO_matL_le (fun α k => Dy α k z)) 2

/-! ### Thickness averages on the squares -/

theorem enorm_rpow_two (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) (by norm_num),
    Real.rpow_two, sq_abs]

theorem memLp_thicknessAvg_Sq {p : E2} {h : ℝ} (hh : 0 < h) {g : E3s → ℝ}
    (hg : MemLp g 2 (volume.restrict (Qc p h))) :
    MemLp (thicknessAvg (-(h / 2)) (h / 2) g) 2 (volume.restrict (Sq p h)) := by
  have := memLp_thicknessAvg (m := 2) (Ω' := Sq p h) (a := -(h / 2)) (b := h / 2) (by linarith)
    (p := 2) one_le_two (by rw [ENNReal.ofReal_ofNat]; exact hg)
  simpa using this

/-- Jensen's inequality in the thickness variable on a square. -/
theorem jensen_Qc {p : E2} {h : ℝ} (hh : 0 < h) {g : E3s → ℝ}
    (hg : MemLp g 2 (volume.restrict (Qc p h))) (m : ℝ) :
    ∫ w in Sq p h, (thicknessAvg (-(h / 2)) (h / 2) g w - m) ^ 2 ≤
      h⁻¹ * ∫ z in Qc p h, (g z - m) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Qc p h)) := ⟨by simpa using volume_Qc_lt_top p hh⟩
  have hab : -(h / 2) < h / 2 := by linarith
  have hba : h / 2 - -(h / 2) = h := by ring
  set g' : E3s → ℝ := fun z => g z - m with hg'_def
  have hg' : MemLp g' 2 (volume.restrict (Qc p h)) := hg.sub (memLp_const m)
  have hJ := lintegral_thicknessAvg_rpow_le (Ω' := Sq p h) hab one_le_two hg'.aestronglyMeasurable
  rw [hba] at hJ
  have hgi : Integrable g (volume.restrict (Qc p h)) := hg.integrable one_le_two
  have hmp := measurePreserving_cylEquiv_restrict (Sq p h) (-(h / 2)) (h / 2)
  have hgi' : Integrable (g ∘ cylEquiv)
      ((volume.restrict (Sq p h)).prod (volume.restrict (Ioo (-(h / 2)) (h / 2)))) :=
    (hmp.integrable_comp_emb cylEquiv.measurableEmbedding).2 hgi
  have hEq : ∀ᵐ w ∂(volume.restrict (Sq p h)),
      thicknessAvg (-(h / 2)) (h / 2) g' w = thicknessAvg (-(h / 2)) (h / 2) g w - m := by
    filter_upwards [hgi'.prod_right_ae] with w hw
    simp only [Function.comp_def, cylEquiv_apply] at hw
    simp only [thicknessAvg, hg'_def]
    rw [integral_sub hw (integrableOn_const measure_Ioo_lt_top.ne), setIntegral_const,
      Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), hba, smul_eq_mul]
    field_simp
  have hSm : AEStronglyMeasurable (fun w => (thicknessAvg (-(h / 2)) (h / 2) g w - m) ^ 2)
      (volume.restrict (Sq p h)) :=
    ((aestronglyMeasurable_thicknessAvg hg.aestronglyMeasurable).sub
      aestronglyMeasurable_const).pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hSm]
  have hR : ∫⁻ z in Sobolev.cylinder (Sq p h) (-(h / 2)) (h / 2), ‖g' z‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ z in Qc p h, (g z - m) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg'.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    simp_rw [enorm_rpow_two]
    rfl
  have hL : ∫⁻ w in Sq p h, ENNReal.ofReal ((thicknessAvg (-(h / 2)) (h / 2) g w - m) ^ 2) =
      ∫⁻ w in Sq p h, ‖thicknessAvg (-(h / 2)) (h / 2) g' w‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hEq] with w hw
    rw [hw, enorm_rpow_two]
  rw [hL]
  rw [hR, ← ENNReal.ofReal_mul (inv_nonneg.2 hh.le)] at hJ
  have hI : 0 ≤ ∫ z in Qc p h, (g z - m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  calc _ ≤ (ENNReal.ofReal (h⁻¹ * ∫ z in Qc p h, (g z - m) ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
    _ = _ := ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hh.le) hI)

end ThreeD
end ClampedCone
