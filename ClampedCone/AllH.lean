/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Upper.Sharp
import ClampedCone.LowerBounds
import ClampedCone.Sobolev.Lower
import ClampedCone.ThreeD.Lower
/-!
# All thicknesses `h ∈ (0, 1]`

The lower bounds of `LowerBounds`, `Sobolev/Lower` and `ThreeD/Lower` are proved for `h` below a
threshold `h₀`. They extend to `h ∈ (0, 1]` ([CC], beginning of the proofs of Theorems 2.1, 2.2,
3.1):
- the plate and FvK energies are nondecreasing in `h`, so `E_h ≥ E_{h₁}` for `h ≥ h₁`;
- for three-dimensional elasticity, a competitor on `B₁ × I_h` restricts to one on the thinner
  cylinder `B₁ × I_{h₁}`, and `E^{3d}_h ≥ (h₁/h) E^{3d}_{h₁}`;
- `h² log(1/h) ≤ 1` for `h ∈ (0, 1]`.
The upper bounds extend from `h ∈ (0, 1/2)` to `h ∈ (0, 1]` with the competitor for `h = 1/4`,
since `E_h ≤ (h/h₁)² E_{h₁}` for `h ≥ h₁`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

/-! ### The extension lemma -/

theorem sq_mul_log_le_one {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : h ^ 2 * log (1 / h) ≤ 1 := by
  have hl : log (1 / h) ≤ 1 / h := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hl0 : 0 ≤ log (1 / h) := log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  calc h ^ 2 * log (1 / h) ≤ h ^ 2 * (1 / h) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = h := by field_simp
    _ ≤ 1 := h1

theorem log_one_div_nonneg {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : 0 ≤ log (1 / h) :=
  log_nonneg (by rw [le_div_iff₀ hh]; linarith)

/-- The auxiliary thickness `h₁ = min(h₀/2, 1/2)`. -/
def hOne (h₀ : ℝ) : ℝ := min (h₀ / 2) (1 / 2)

/-- The constant for all thicknesses, `c h₁³ log(1/h₁)`. -/
def cAll (c h₀ : ℝ) : ℝ := c * hOne h₀ ^ 3 * log (1 / hOne h₀)

theorem hOne_pos {h₀ : ℝ} (hh₀ : 0 < h₀) : 0 < hOne h₀ := lt_min (by positivity) (by norm_num)

theorem hOne_le_half (h₀ : ℝ) : hOne h₀ ≤ 1 / 2 := min_le_right _ _

theorem hOne_lt {h₀ : ℝ} (hh₀ : 0 < h₀) : hOne h₀ < h₀ :=
  (min_le_left _ _).trans_lt (by linarith)

theorem cAll_pos {c h₀ : ℝ} (hc : 0 < c) (hh₀ : 0 < h₀) : 0 < cAll c h₀ := by
  have h1 := hOne_pos hh₀
  have h2 := hOne_le_half h₀
  have : 0 < log (1 / hOne h₀) := log_pos (by rw [lt_div_iff₀ h1]; linarith)
  unfold cAll; positivity

theorem cAll_le {c h₀ : ℝ} (hc : 0 < c) (hh₀ : 0 < h₀) : cAll c h₀ ≤ c := by
  have h1 := hOne_pos hh₀
  have h2 := hOne_le_half h₀
  have hs := sq_mul_log_le_one h1 (by linarith)
  have : hOne h₀ ^ 3 * log (1 / hOne h₀) ≤ 1 := by
    have e : hOne h₀ ^ 3 * log (1 / hOne h₀) = hOne h₀ * (hOne h₀ ^ 2 * log (1 / hOne h₀)) := by
      ring
    rw [e]
    have := log_one_div_nonneg h1 (by linarith)
    nlinarith
  unfold cAll
  calc c * hOne h₀ ^ 3 * log (1 / hOne h₀) = c * (hOne h₀ ^ 3 * log (1 / hOne h₀)) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left this hc.le
    _ = c := mul_one c

/-- **Extension to all `h ∈ (0, 1]`.** If `F` satisfies the lower bound for `h' < h₀`, `h' ≤ h`,
and `F h ≥ h₁ F h₁` for `h ≥ h₁ = hOne h₀`, then `F h ≥ cAll c h₀ · h² log(1/h)`. -/
theorem lower_all_h {c h₀ h : ℝ} (hc : 0 < c) (hh₀ : 0 < h₀) (hh : 0 < h) (h1 : h ≤ 1)
    {F : ℝ → ℝ≥0∞}
    (hsmall : ∀ h' : ℝ, 0 < h' → h' ≤ h → h' < h₀ →
      ENNReal.ofReal (c * h' ^ 2 * log (1 / h')) ≤ F h')
    (hmono : hOne h₀ ≤ h → ENNReal.ofReal (hOne h₀) * F (hOne h₀) ≤ F h) :
    ENNReal.ofReal (cAll c h₀ * h ^ 2 * log (1 / h)) ≤ F h := by
  have hl := log_one_div_nonneg hh h1
  rcases lt_or_ge h h₀ with hlt | hge
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hsmall h hh le_rfl hlt)
    have := cAll_le hc hh₀
    have : 0 ≤ h ^ 2 * log (1 / h) := by positivity
    nlinarith
  · have hp := hOne_pos hh₀
    have hle : hOne h₀ ≤ h := (hOne_lt hh₀).le.trans hge
    have hs := hsmall (hOne h₀) hp hle (hOne_lt hh₀)
    refine le_trans ?_ (hmono hle)
    calc ENNReal.ofReal (cAll c h₀ * h ^ 2 * log (1 / h)) ≤ ENNReal.ofReal (cAll c h₀) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := cAll_pos hc hh₀
          have := sq_mul_log_le_one hh h1
          nlinarith
      _ = ENNReal.ofReal (hOne h₀) * ENNReal.ofReal (c * hOne h₀ ^ 2 * log (1 / hOne h₀)) := by
          rw [← ENNReal.ofReal_mul hp.le]; unfold cAll; congr 1; ring
      _ ≤ ENNReal.ofReal (hOne h₀) * F (hOne h₀) := by gcongr

/-! ### Monotonicity of the energies in `h` -/

theorem ofReal_mul_le {a : ℝ} (ha : a ≤ 1) (x : ℝ≥0∞) : ENNReal.ofReal a * x ≤ x :=
  calc ENNReal.ofReal a * x ≤ 1 * x := by gcongr; exact ENNReal.ofReal_le_one.2 ha
    _ = x := one_mul x

theorem ofReal_add_sq_mul_mono {a b h h' : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hle : h ≤ h') :
    ENNReal.ofReal (a + h ^ 2 * b) ≤ ENNReal.ofReal (a + h' ^ 2 * b) :=
  ENNReal.ofReal_le_ofReal (by gcongr)

theorem energy_mono {h h' : ℝ} (hh : 0 ≤ h) (hle : h ≤ h') (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ) :
    energy h w f ≤ energy h' w f :=
  lintegral_mono fun x => ofReal_add_sq_mul_mono (hessSq_nonneg f x) hh hle

theorem energyN_mono {h h' : ℝ} (hh : 0 ≤ h) (hle : h ≤ h') (u : Fin 3 → E2 → ℝ) :
    energyN h u ≤ energyN h' u :=
  lintegral_mono fun x => ofReal_add_sq_mul_mono
    (Finset.sum_nonneg fun α _ => hessSq_nonneg (u α) x) hh hle

theorem energyW_mono {h h' : ℝ} (hh : 0 ≤ h) (hle : h ≤ h') (Gw : Fin 2 → Fin 2 → E2 → ℝ)
    (Gf : Fin 2 → E2 → ℝ) (Hf : Fin 2 → Fin 2 → E2 → ℝ) :
    energyW h Gw Gf Hf ≤ energyW h' Gw Gf Hf :=
  lintegral_mono fun _x => ofReal_add_sq_mul_mono
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hh hle

theorem energyNW_mono {h h' : ℝ} (hh : 0 ≤ h) (hle : h ≤ h') (G : Fin 3 → Fin 2 → E2 → ℝ)
    (H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ) : energyNW h G H ≤ energyNW h' G H :=
  lintegral_mono fun _x => ofReal_add_sq_mul_mono
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _) hh hle

/-- `ofReal(a + h'² b) ≤ (h'/h)² ofReal(a + h² b)` for `a, b ≥ 0`, `0 < h ≤ h'`. -/
theorem ofReal_add_sq_mul_le {a b h h' : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hh : 0 < h)
    (hle : h ≤ h') :
    ENNReal.ofReal (a + h' ^ 2 * b) ≤ ENNReal.ofReal ((h' / h) ^ 2) * ENNReal.ofReal
        (a + h ^ 2 * b) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ (h' / h) ^ 2 := one_le_pow₀ (by rw [le_div_iff₀ hh]; linarith)
  have e : (h' / h) ^ 2 * (a + h ^ 2 * b) = (h' / h) ^ 2 * a + h' ^ 2 * b := by
    field_simp
  rw [e]
  nlinarith

theorem energy_le_scale {h h' : ℝ} (hh : 0 < h) (hle : h ≤ h') (w : Fin 2 → E2 → ℝ)
    (f : E2 → ℝ) : energy h' w f ≤ ENNReal.ofReal ((h' / h) ^ 2) * energy h w f := by
  unfold energy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => ofReal_add_sq_mul_le
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (hessSq_nonneg f x)
    hh hle

theorem energyN_le_scale {h h' : ℝ} (hh : 0 < h) (hle : h ≤ h') (u : Fin 3 → E2 → ℝ) :
    energyN h' u ≤ ENNReal.ofReal ((h' / h) ^ 2) * energyN h u := by
  unfold energyN
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => ofReal_add_sq_mul_le (sq_nonneg _)
    (Finset.sum_nonneg fun α _ => hessSq_nonneg (u α) x) hh hle

/-! ### Three dimensions: restriction to a thinner cylinder -/

theorem slab_subset {h₁ h : ℝ} (hle : h₁ ≤ h) : slab h₁ ⊆ slab h := by
  intro z hz
  simp only [slab, Sobolev.cylinder, mem_ofPred_eq, mem_univ, true_and, mem_Ioo] at hz ⊢
  constructor <;> linarith [hz.1, hz.2]

theorem cylB_subset {R h₁ h : ℝ} (hle : h₁ ≤ h) : cylB R h₁ ⊆ cylB R h := by
  intro z hz
  simp only [cylB, Sobolev.cylinder, mem_ofPred_eq, mem_Ioo] at hz ⊢
  exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩

theorem isOpen_slab (h : ℝ) : IsOpen (slab h) := by
  have : slab h = (fun z : E3s => z (Fin.last 2)) ⁻¹' Ioo (-(h / 2)) (h / 2) := by
    ext z; simp [slab, Sobolev.cylinder]
  rw [this]
  exact isOpen_Ioo.preimage ((EuclideanSpace.proj (Fin.last 2) : E3s →L[ℝ] ℝ).continuous)

theorem Admissible3.mono {C : NLCone} {h₁ h : ℝ} (hle : h₁ ≤ h) {y : Fin 3 → E3s → ℝ}
    {Dy : Fin 3 → Fin 3 → E3s → ℝ} (hy : Admissible3 C h y Dy) : Admissible3 C h₁ y Dy where
  grad α i := (hy.grad α i).restrict (isOpen_slab h₁) (slab_subset hle)
  memLp α := ⟨((hy.memLp α).1).mono_measure (Measure.restrict_mono (cylB_subset hle) le_rfl),
    fun i => ((hy.memLp α).2 i).mono_measure (Measure.restrict_mono (cylB_subset hle) le_rfl)⟩
  eq_cone α := by
    filter_upwards [hy.eq_cone α] with z hz hz1 hz2 using hz (slab_subset hle hz1) hz2

/-- `h₁ E^{3d}_{h₁}(y) ≤ h E^{3d}_h(y)` for `0 < h₁ ≤ h`. -/
theorem energy3_restrict {h₁ h : ℝ} (hh₁ : 0 < h₁) (hle : h₁ ≤ h) (Dy : Fin 3 → Fin 3 → E3s → ℝ) :
    ENNReal.ofReal h₁ * energy3 h₁ Dy ≤ ENNReal.ofReal h * energy3 h Dy := by
  have hh : 0 < h := hh₁.trans_le hle
  unfold energy3
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hh₁.le, ← ENNReal.ofReal_mul hh.le,
    mul_inv_cancel₀ hh₁.ne', mul_inv_cancel₀ hh.ne', ENNReal.ofReal_one, one_mul, one_mul]
  exact lintegral_mono_set (cylB_subset hle)

/-! ### The lower bounds for `h ∈ (0, 1]` -/

/-- **[CC], Theorem 3.1** (FvK, no slope bound), `C²` competitors, `h ∈ (0, 1]`. -/
theorem fvk_lower_bound_all (C : FvKCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ), Admissible C w f →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy h w f := by
  obtain ⟨c, hc, h₀, hh₀, H⟩ := fvk_lower_bound_of_not_isFlat C hC
  exact ⟨cAll c h₀, cAll_pos hc hh₀, fun h hh h1 w f hadm =>
    lower_all_h (F := fun h => energy h w f) hc hh₀ hh h1
      (fun h' hh' _ hlt => H h' hh' hlt w f hadm)
      (fun hle => (ofReal_mul_le (hOne_le_half h₀ |>.trans (by norm_num)) _).trans
        (energy_mono (hOne_pos hh₀).le hle w f))⟩

/-- **[CC], Theorem 2.1** (plates), `C²` competitors, `h ∈ (0, 1]`. -/
theorem nl_lower_bound_all (C : NLCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ u : Fin 3 → E2 → ℝ, AdmissibleN C u →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyN h u := by
  obtain ⟨c, hc, h₀, hh₀, H⟩ := nl_lower_bound_of_not_isFlat C hC
  exact ⟨cAll c h₀, cAll_pos hc hh₀, fun h hh h1 u hadm =>
    lower_all_h (F := fun h => energyN h u) hc hh₀ hh h1
      (fun h' hh' _ hlt => H h' hh' hlt u hadm)
      (fun hle => (ofReal_mul_le (hOne_le_half h₀ |>.trans (by norm_num)) _).trans
        (energyN_mono (hOne_pos hh₀).le hle u))⟩

/-- **[CC], Theorem 3.1** (FvK, no slope bound), Sobolev competitors, `h ∈ (0, 1]`. -/
theorem fvk_lower_bound_sobolev_all (C : FvKCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ w Gw f Gf Hf, AdmissibleW C w Gw f Gf Hf →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyW h Gw Gf Hf := by
  obtain ⟨c, hc, h₀, hh₀, H⟩ := fvk_lower_bound_sobolev C hC
  exact ⟨cAll c h₀, cAll_pos hc hh₀, fun h hh h1 w Gw f Gf Hf hadm =>
    lower_all_h (F := fun h => energyW h Gw Gf Hf) hc hh₀ hh h1
      (fun h' hh' _ hlt => H h' hh' hlt w Gw f Gf Hf hadm)
      (fun hle => (ofReal_mul_le (hOne_le_half h₀ |>.trans (by norm_num)) _).trans
        (energyW_mono (hOne_pos hh₀).le hle Gw Gf Hf))⟩

/-- **[CC], Theorem 2.1** (plates), Sobolev competitors, `h ∈ (0, 1]`. -/
theorem nl_lower_bound_sobolev_all (C : NLCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ u G H, AdmissibleNW C u G H →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energyNW h G H := by
  obtain ⟨c, hc, h₀, hh₀, H⟩ := nl_lower_bound_sobolev C hC
  exact ⟨cAll c h₀, cAll_pos hc hh₀, fun h hh h1 u G H' hadm =>
    lower_all_h (F := fun h => energyNW h G H') hc hh₀ hh h1
      (fun h' hh' _ hlt => H h' hh' hlt u G H' hadm)
      (fun hle => (ofReal_mul_le (hOne_le_half h₀ |>.trans (by norm_num)) _).trans
        (energyNW_mono (hOne_pos hh₀).le hle G H'))⟩

/-- **[CC], Theorem 2.2** (three-dimensional elasticity), `h ∈ (0, 1]`. -/
theorem threeD_lower_bound_all (C : NLCone) (hC : ¬ C.IsFlat) :
    ∃ c > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ y Dy, Admissible3 C h y Dy →
        ENNReal.ofReal (c * h ^ 2 * log (1 / h)) ≤ energy3 h Dy := by
  obtain ⟨c, hc, h₀, hh₀, H⟩ := threeD_lower_bound_of_not_isFlat C hC
  refine ⟨cAll c h₀, cAll_pos hc hh₀, fun h hh h1 y Dy hy => ?_⟩
  refine lower_all_h (F := fun h' => energy3 h' Dy) hc hh₀ hh h1
    (fun h' hh' hle hlt => H h' hh' hlt y Dy (hy.mono hle)) (fun hle => ?_)
  calc ENNReal.ofReal (hOne h₀) * energy3 (hOne h₀) Dy ≤ ENNReal.ofReal h * energy3 h Dy :=
        energy3_restrict (hOne_pos hh₀) hle Dy
    _ ≤ 1 * energy3 h Dy := by gcongr; exact ENNReal.ofReal_le_one.2 h1
    _ = energy3 h Dy := one_mul _

/-! ### The upper bounds for `h ∈ (0, 1]` -/

/-- **[CC], Remark 3.2** (FvK upper bound), `h ∈ (0, 1]`. -/
theorem fvk_upper_bound_all (C : FvKCone) :
    ∃ P K : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ), Admissible C w f ∧
        (∀ x : E2, ‖gradient f x‖ ≤ P) ∧
        energy h w f ≤ ENNReal.ofReal (C.kappa * h ^ 2 * log (1 / h) + K * h ^ 2) := by
  obtain ⟨P, K, H⟩ := fvk_upper_bound_sharp C
  set κ := C.kappa
  set K' := |κ| * (log 4 + log 2) + |K|
  refine ⟨P, K', fun h hh h1 => ?_⟩
  have hl := log_one_div_nonneg hh h1
  rcases lt_or_ge h (1 / 2) with hlt | hge
  · obtain ⟨w, f, hadm, hP, hE⟩ := H h hh hlt
    refine ⟨w, f, hadm, hP, hE.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hK : K ≤ K' := by
      have a := abs_nonneg κ
      have b : 0 ≤ log 4 + log 2 := by positivity
      have c := le_abs_self K
      simp only [K']
      nlinarith
    nlinarith [sq_nonneg h, mul_le_mul_of_nonneg_left hK (sq_nonneg h)]
  · obtain ⟨w, f, hadm, hP, hE⟩ := H (1 / 4) (by norm_num) (by norm_num)
    refine ⟨w, f, hadm, hP, ?_⟩
    calc energy h w f ≤ ENNReal.ofReal ((h / (1 / 4)) ^ 2) * energy (1 / 4) w f :=
          energy_le_scale (by norm_num) (by linarith) w f
      _ ≤ ENNReal.ofReal ((h / (1 / 4)) ^ 2) *
          ENNReal.ofReal (κ * (1 / 4) ^ 2 * log (1 / (1 / 4)) + K * (1 / 4) ^ 2) := by gcongr
      _ ≤ ENNReal.ofReal (κ * h ^ 2 * log (1 / h) + K' * h ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : (h / (1 / 4)) ^ 2 * (κ * (1 / 4) ^ 2 * log (1 / (1 / 4)) + K * (1 / 4) ^ 2) =
              h ^ 2 * (κ * log 4 + K) := by
            rw [show (1 : ℝ) / (1 / 4) = 4 by norm_num]; field_simp
          rw [e]
          have hl2 : log (1 / h) ≤ log 2 :=
            log_le_log (by positivity) (by rw [div_le_iff₀ hh]; linarith)
          have h4 : 0 ≤ log 4 := by positivity
          have h2 : 0 ≤ log 2 := by positivity
          have a1 : κ * log 4 ≤ |κ| * log 4 := mul_le_mul_of_nonneg_right (le_abs_self κ) h4
          have a2 : -(|κ| * log 2) ≤ κ * log (1 / h) := by
            have e1 : -|κ| * log (1 / h) ≤ κ * log (1 / h) :=
              mul_le_mul_of_nonneg_right (neg_abs_le κ) hl
            have e2 : |κ| * log (1 / h) ≤ |κ| * log 2 :=
              mul_le_mul_of_nonneg_left hl2 (abs_nonneg κ)
            have e3 : -|κ| * log (1 / h) = -(|κ| * log (1 / h)) := by ring
            linarith
          have a3 : K ≤ |K| := le_abs_self K
          have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
          simp only [K']
          nlinarith [mul_le_mul_of_nonneg_left a1 hh2, mul_le_mul_of_nonneg_left a2 hh2,
            mul_le_mul_of_nonneg_left a3 hh2]

/-- **[CC], Proposition 2.3** (plates, upper bound), `h ∈ (0, 1]`. -/
theorem nl_upper_bound_all (C : NLCone) :
    ∃ K : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ u : Fin 3 → E2 → ℝ, AdmissibleN C u ∧
        energyN h u ≤ ENNReal.ofReal (C.kappa * h ^ 2 * log (1 / h) + K * h ^ 2) := by
  obtain ⟨K, H⟩ := nl_upper_bound_sharp C
  set κ := C.kappa
  set K' := |κ| * (log 4 + log 2) + |K|
  refine ⟨K', fun h hh h1 => ?_⟩
  have hl := log_one_div_nonneg hh h1
  rcases lt_or_ge h (1 / 2) with hlt | hge
  · obtain ⟨u, hadm, hE⟩ := H h hh hlt
    refine ⟨u, hadm, hE.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hK : K ≤ K' := by
      have a := abs_nonneg κ
      have b : 0 ≤ log 4 + log 2 := by positivity
      have c := le_abs_self K
      simp only [K']
      nlinarith
    nlinarith [sq_nonneg h, mul_le_mul_of_nonneg_left hK (sq_nonneg h)]
  · obtain ⟨u, hadm, hE⟩ := H (1 / 4) (by norm_num) (by norm_num)
    refine ⟨u, hadm, ?_⟩
    calc energyN h u ≤ ENNReal.ofReal ((h / (1 / 4)) ^ 2) * energyN (1 / 4) u :=
          energyN_le_scale (by norm_num) (by linarith) u
      _ ≤ ENNReal.ofReal ((h / (1 / 4)) ^ 2) *
          ENNReal.ofReal (κ * (1 / 4) ^ 2 * log (1 / (1 / 4)) + K * (1 / 4) ^ 2) := by gcongr
      _ ≤ ENNReal.ofReal (κ * h ^ 2 * log (1 / h) + K' * h ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : (h / (1 / 4)) ^ 2 * (κ * (1 / 4) ^ 2 * log (1 / (1 / 4)) + K * (1 / 4) ^ 2) =
              h ^ 2 * (κ * log 4 + K) := by
            rw [show (1 : ℝ) / (1 / 4) = 4 by norm_num]; field_simp
          rw [e]
          have hl2 : log (1 / h) ≤ log 2 :=
            log_le_log (by positivity) (by rw [div_le_iff₀ hh]; linarith)
          have h4 : 0 ≤ log 4 := by positivity
          have h2 : 0 ≤ log 2 := by positivity
          have a1 : κ * log 4 ≤ |κ| * log 4 := mul_le_mul_of_nonneg_right (le_abs_self κ) h4
          have a2 : -(|κ| * log 2) ≤ κ * log (1 / h) := by
            have e1 : -|κ| * log (1 / h) ≤ κ * log (1 / h) :=
              mul_le_mul_of_nonneg_right (neg_abs_le κ) hl
            have e2 : |κ| * log (1 / h) ≤ |κ| * log 2 :=
              mul_le_mul_of_nonneg_left hl2 (abs_nonneg κ)
            have e3 : -|κ| * log (1 / h) = -(|κ| * log (1 / h)) := by ring
            linarith
          have a3 : K ≤ |K| := le_abs_self K
          have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
          simp only [K']
          nlinarith [mul_le_mul_of_nonneg_left a1 hh2, mul_le_mul_of_nonneg_left a2 hh2,
            mul_le_mul_of_nonneg_left a3 hh2]

end ClampedCone
