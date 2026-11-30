/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Sobolev.GlueRescale
import ClampedCone.Lobe.FvKLoop
/-!
# Density argument ([CC] §2.3), part 2: gluing and rescaling for FvK

`glue_rescale_fvk`: the analogue of `glue_rescale` for pairs `(w, f)` (`w ∈ C¹`, `f ∈ C²`), with
a bound on the slope of the rescaled `f` on `B₁`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone.Density

/-- `‖∇g‖ ≤ |∂₀g| + |∂₁g|`. -/
theorem norm_gradient_le (g : E2 → ℝ) (x : E2) : ‖gradient g x‖ ≤ |pd 0 g x| + |pd 1 g x| := by
  rw [gradient_eq_gradV]
  unfold gradV
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul, ev]

theorem abs_mul_sub_mul_le {p₁ p₂ q₁ q₂ d K : ℝ} (h₁ : |p₁ - q₁| ≤ d) (h₂ : |p₂ - q₂| ≤ d)
    (hq₁ : |q₁| ≤ K) (hq₂ : |q₂| ≤ K) :
    |p₁ * p₂ - q₁ * q₂| ≤ d * (K + d) + K * d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans h₁
  have hK : 0 ≤ K := (abs_nonneg _).trans hq₁
  have hp₂ : |p₂| ≤ K + d := by
    have := abs_sub_abs_le_abs_sub p₂ q₂; linarith
  have e : p₁ * p₂ - q₁ * q₂ = (p₁ - q₁) * p₂ + q₁ * (p₂ - q₂) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul h₁ hp₂ (abs_nonneg _) hd) (mul_le_mul hq₁ h₂ (abs_nonneg _) hK)

/-- Gluing to the cone and rescaling for FvK pairs (the analogue of `glue_rescale`). -/
theorem glue_rescale_fvk (C : FvKCone) (M : ℝ) : ∃ K, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
    ∀ (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ), (∀ j, ContDiff ℝ 1 (w j)) → ContDiff ℝ 2 f →
    (∀ x : E2, 1 + ε ≤ ‖x‖ → ‖x‖ ≤ 2 →
      (∀ j, |w j x - C.w j x| ≤ M * ε ^ 2 ∧ ∀ i, |pd i (w j) x - pd i (C.w j) x| ≤ M * ε ^ 2) ∧
      |f x - C.f x| ≤ M * ε ^ 2 ∧ (∀ i, |pd i f x - pd i C.f x| ≤ M * ε ^ 2) ∧
      ∀ i j, |pd i (pd j f) x - pd i (pd j C.f) x| ≤ M * ε ^ 2) →
    ∀ S : ℝ, 0 ≤ S → (∀ x : E2, ‖x‖ < 1 + ε → ∀ i, |pd i f x| ≤ S) →
    ∃ (vw : Fin 2 → E2 → ℝ) (vf : E2 → ℝ), Admissible C vw vf ∧
      (∀ x : E2, ‖x‖ < 1 → ‖gradient vf x‖ ≤ 2 * (S + K)) ∧ ∀ h : ℝ, 0 < h →
      energy (h / (1 + 2 * ε)) vw vf ≤
        ENNReal.ofReal (((1 + 2 * ε) ^ 2)⁻¹) * (∫⁻ x in ball (0 : E2) (1 + ε),
          ENNReal.ofReal (strainSq w f x + h ^ 2 * hessSq f x)) +
        ENNReal.ofReal (K * ε * (1 + h ^ 2)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hη⟩ := etaL_bounds
  obtain ⟨Kc, hKc0, hKc⟩ := cone_bounds C
  set M' := |M| with hM'
  have hM'0 : 0 ≤ M' := abs_nonneg M
  set δ₁ := M' * (C₁ + 1) with hδ₁
  set δ₂ := Kc + M' * (C₂ + 2 * C₁ + 1) with hδ₂
  set σ := δ₁ + (δ₁ * (Kc + δ₁) + Kc * δ₁) / 2 with hσ
  set B := 4 * σ ^ 2 + 4 * δ₂ ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hδ₁0 : 0 ≤ δ₁ := by positivity
  refine ⟨3 * π * B + Kc + δ₁, by positivity, fun ε hε hε8 w f hw hf hclose S hS hslope => ?_⟩
  have hε1 : ε ≤ 1 := by linarith
  set r := 1 + 2 * ε with hr
  have hr0 : 0 < r := by linarith
  set wt : Fin 2 → E2 → ℝ := fun j => gReg (C.w j) with hwt_def
  have hwt : ∀ j, ContDiff ℝ 1 (wt j) := fun j => contDiff_gReg (C.w_smooth j)
  set ft : E2 → ℝ := gReg C.f with hft_def
  have hft : ContDiff ℝ 2 ft := contDiff_gReg C.f_smooth
  have hwtev : ∀ j {x : E2}, 1 / 2 < ‖x‖ → wt j =ᶠ[𝓝 x] C.w j := fun j x hx =>
    gReg_eventually _ hx
  have hftev : ∀ {x : E2}, 1 / 2 < ‖x‖ → ft =ᶠ[𝓝 x] C.f := fun hx => gReg_eventually _ hx
  have hη2 : ContDiff ℝ 2 (etaL ε) := (contDiff_etaL ε).of_le (by simp)
  have hη1 : Differentiable ℝ (etaL ε) := hη2.differentiable (by norm_num)
  set wh : Fin 2 → E2 → ℝ := fun j => glue (etaL ε) (w j) (wt j) with hwh_def
  set fh : E2 → ℝ := glue (etaL ε) f ft with hfh_def
  have hwh : ∀ j, ContDiff ℝ 1 (wh j) := fun j =>
    contDiff_glue (hη2.of_le (by norm_num)) (hw j) (hwt j)
  have hfh : ContDiff ℝ 2 fh := contDiff_glue hη2 hf hft
  have hwhd : ∀ j, Differentiable ℝ (wh j) := fun j => (hwh j).differentiable (by norm_num)
  have hfhd : Differentiable ℝ fh := hfh.differentiable (by norm_num)
  -- estimates in the layer
  have hlay : ∀ y : E2, 1 + ε ≤ ‖y‖ → ‖y‖ ≤ 2 →
      (∀ i j, |pd i (wh j) y - pd i (wt j) y| ≤ δ₁) ∧ (∀ i, |pd i fh y - pd i ft y| ≤ δ₁) ∧
      (∀ i j, |pd i (pd j fh) y - pd i (pd j ft) y| ≤ M' * (C₂ + 2 * C₁ + 1)) := by
    intro y hy1 hy2
    have hyh : 1 / 2 < ‖y‖ := by linarith
    have hεM : M * ε ^ 2 ≤ M' * ε ^ 2 := by gcongr; exact le_abs_self M
    obtain ⟨hcw, hcf0, hcf1, hcf2⟩ := hclose y hy1 hy2
    have cw0 : ∀ j, |w j y - wt j y| ≤ M' * ε ^ 2 := fun j => by
      rw [(hwtev j hyh).eq_of_nhds]; exact (hcw j).1.trans hεM
    have cw1 : ∀ j i, |pd i (w j) y - pd i (wt j) y| ≤ M' * ε ^ 2 := fun j i => by
      rw [pd_congr (hwtev j hyh)]; exact ((hcw j).2 i).trans hεM
    have cf0 : |f y - ft y| ≤ M' * ε ^ 2 := by
      rw [(hftev hyh).eq_of_nhds]; exact hcf0.trans hεM
    have cf1 : ∀ i, |pd i f y - pd i ft y| ≤ M' * ε ^ 2 := fun i => by
      rw [pd_congr (hftev hyh)]; exact (hcf1 i).trans hεM
    have cf2 : ∀ i j, |pd i (pd j f) y - pd i (pd j ft) y| ≤ M' * ε ^ 2 := fun i j => by
      rw [pd_pd_congr (hftev hyh)]; exact (hcf2 i j).trans hεM
    have hle : M' * (C₁ + 1) * ε ≤ δ₁ := by
      calc M' * (C₁ + 1) * ε ≤ M' * (C₁ + 1) * 1 := by gcongr
        _ = δ₁ := by ring
    refine ⟨fun i j => ?_, fun i => ?_, fun i j => ?_⟩
    · exact (abs_pd_glue_sub_le hη1 ((hw j).differentiable one_ne_zero)
        ((hwt j).differentiable one_ne_zero) hε hM'0 (etaL_nonneg _ _) (etaL_le_one _ _)
        (fun i => (hη ε hε hε1 y hy2 i i).1) (cw0 j) (cw1 j) hε1 i).trans hle
    · exact (abs_pd_glue_sub_le hη1 (hf.differentiable (by norm_num))
        (hft.differentiable (by norm_num)) hε hM'0 (etaL_nonneg _ _) (etaL_le_one _ _)
        (fun i => (hη ε hε hε1 y hy2 i i).1) cf0 cf1 hε1 i).trans hle
    · exact abs_pd_pd_glue_sub_le hη2 hf hft hε hM'0 hε1 (etaL_nonneg _ _) (etaL_le_one _ _)
        (fun i => (hη ε hε hε1 y hy2 i i).1) (fun i j => (hη ε hε hε1 y hy2 i j).2)
        cf0 cf1 cf2 i j
  have hin_ev : ∀ y : E2, ‖y‖ < 1 + ε → (∀ j, wh j =ᶠ[𝓝 y] w j) ∧ fh =ᶠ[𝓝 y] f := by
    intro y hy
    refine ⟨fun j => ?_, ?_⟩ <;>
    · filter_upwards [etaL_eventually_one hε hy] with z hz
      simp [wh, fh, glue, hz]
  refine ⟨fun j x => r⁻¹ * wh j (r • x), fun x => r⁻¹ * fh (r • x),
    ⟨contDiff_rescale hfh r, fun j => contDiff_rescale (hwh j) r, fun x hx => ?_,
      fun j x hx => ?_⟩, fun x hx => ?_, fun h hh => ?_⟩
  · have hrx : 1 + 2 * ε ≤ ‖r • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; nlinarith
    change r⁻¹ * glue (etaL ε) f ft (r • x) = C.f x
    rw [glue, etaL_eq_zero hε hrx, zero_mul, add_zero,
      (hftev (by linarith : 1 / 2 < ‖r • x‖)).eq_of_nhds, C.f_homog r hr0 x]
    field_simp
  · have hrx : 1 + 2 * ε ≤ ‖r • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; nlinarith
    change r⁻¹ * glue (etaL ε) (w j) (wt j) (r • x) = C.w j x
    rw [glue, etaL_eq_zero hε hrx, zero_mul, add_zero,
      (hwtev j (by linarith : 1 / 2 < ‖r • x‖)).eq_of_nhds, C.w_homog j r hr0 x]
    field_simp
  · -- slope
    refine (norm_gradient_le _ x).trans ?_
    have hpd : ∀ i, |pd i (fun x => r⁻¹ * fh (r • x)) x| ≤ S + (3 * π * B + Kc + δ₁) := by
      intro i
      rw [pd_rescale hfhd hr0.ne']
      change |pd i fh (r • x)| ≤ _
      set y := r • x
      have hyr : ‖y‖ < r := by
        simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; nlinarith [norm_nonneg x]
      by_cases hy : ‖y‖ < 1 + ε
      · rw [pd_congr (hin_ev y hy).2]
        have := hslope y hy i
        have : 0 ≤ 3 * π * B := by positivity
        linarith
      · push Not at hy
        have h1 := (hlay y hy (by linarith)).2.1 i
        have k := (hKc y ⟨by linarith, by linarith⟩).2.1 i
        rw [← pd_congr (hftev (by linarith : 1 / 2 < ‖y‖))] at k
        have := abs_sub_abs_le_abs_sub (pd i fh y) (pd i ft y)
        have : 0 ≤ 3 * π * B := by positivity
        linarith
    linarith [hpd 0, hpd 1]
  · -- energy
    set F : E2 → ℝ≥0∞ := fun y => ENNReal.ofReal (strainSq wh fh y + h ^ 2 * hessSq fh y) with hF
    have hstr : ∀ x, strainSq (fun j x => r⁻¹ * wh j (r • x)) (fun x => r⁻¹ * fh (r • x)) x =
        strainSq wh fh (r • x) := fun x => by
      simp only [strainSq, strain, pd_rescale (hwhd _) hr0.ne', pd_rescale hfhd hr0.ne']
    have hhess : ∀ x, hessSq (fun x => r⁻¹ * fh (r • x)) x = r ^ 2 * hessSq fh (r • x) :=
      fun x => by
        simp only [hessSq, pd_pd_rescale hfh hr0.ne', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    have hE : energy (h / r) (fun j x => r⁻¹ * wh j (r • x)) (fun x => r⁻¹ * fh (r • x)) =
        ∫⁻ x in ball (0 : E2) 1, F (r • x) := by
      unfold energy
      refine lintegral_congr fun x => ?_
      rw [hstr, hhess]
      simp only [F]
      congr 2
      field_simp
    have hsplit : ∫⁻ y in ball (0 : E2) r, F y ≤ (∫⁻ y in ball (0 : E2) (1 + ε), F y) +
        ∫⁻ y in ball (0 : E2) r \ ball (0 : E2) (1 + ε), F y := by
      calc _ = ∫⁻ y in ball (0 : E2) (1 + ε) ∪ (ball (0 : E2) r \ ball (0 : E2) (1 + ε)), F y := by
            rw [union_sdiff_cancel (ball_subset_ball (by linarith))]
        _ ≤ _ := lintegral_union_le _ _ _
    have hin : ∫⁻ y in ball (0 : E2) (1 + ε), F y = ∫⁻ x in ball (0 : E2) (1 + ε),
        ENNReal.ofReal (strainSq w f x + h ^ 2 * hessSq f x) := by
      refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
      rw [mem_ball_zero_iff] at hy
      obtain ⟨hw', hf'⟩ := hin_ev y hy
      have hs : strainSq wh fh y = strainSq w f y := by
        simp only [strainSq, strain, pd_congr (hw' _), pd_congr hf']
      have hh' : hessSq fh y = hessSq f y := by
        simp only [hessSq, pd_pd_congr hf']
      simp only [F, hs, hh']
    have hpt : ∀ y ∈ ball (0 : E2) r \ ball (0 : E2) (1 + ε),
        F y ≤ ENNReal.ofReal (B * (1 + h ^ 2)) := by
      intro y hy
      simp only [Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hy
      obtain ⟨hyr, hy1⟩ := hy
      have hy2 : ‖y‖ ≤ 2 := by linarith
      have hy0 : y ≠ 0 := fun h0 => by rw [h0, norm_zero] at hy1; linarith
      have hyh : 1 / 2 < ‖y‖ := by linarith
      obtain ⟨g1, g2, g3⟩ := hlay y hy1 hy2
      have hKy := hKc y ⟨by linarith, by linarith⟩
      have kf1 : ∀ i, |pd i ft y| ≤ Kc := fun i => by
        rw [pd_congr (hftev hyh)]; exact hKy.2.1 i
      have kf2 : ∀ i j, |pd i (pd j ft) y| ≤ Kc := fun i j => by
        rw [pd_pd_congr (hftev hyh)]; exact hKy.2.2.1 i j
      have hs0 : ∀ i j, strain wt ft i j y = 0 := fun i j => by
        have := C.strain_free y hy0 i j
        simp only [strain] at this ⊢
        rw [pd_congr (hwtev _ hyh), pd_congr (hwtev _ hyh), pd_congr (hftev hyh),
          pd_congr (hftev hyh)]
        exact this
      have hsij : ∀ i j, |strain wh fh i j y| ≤ σ := fun i j => by
        rw [← sub_zero (strain wh fh i j y), ← hs0 i j]
        have e : strain wh fh i j y - strain wt ft i j y =
            ((pd i (wh j) y - pd i (wt j) y) + (pd j (wh i) y - pd j (wt i) y)) / 2 +
              (pd i fh y * pd j fh y - pd i ft y * pd j ft y) / 2 := by
          simp only [strain]; ring
        rw [e]
        have m := abs_mul_sub_mul_le (g2 i) (g2 j) (kf1 i) (kf1 j)
        have a1 := g1 i j
        have a2 := g1 j i
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_div, abs_two]
        have := abs_add_le (pd i (wh j) y - pd i (wt j) y) (pd j (wh i) y - pd j (wt i) y)
        have : 0 ≤ (δ₁ * (Kc + δ₁) + Kc * δ₁) := by positivity
        linarith
      have hsq : strainSq wh fh y ≤ 4 * σ ^ 2 := by
        unfold strainSq
        calc ∑ i, ∑ j, strain wh fh i j y ^ 2 ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, σ ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                sq_le_of_abs_le' (hsij i j)
          _ = 4 * σ ^ 2 := by simp; ring
      have hhs : hessSq fh y ≤ 4 * δ₂ ^ 2 := by
        unfold hessSq
        calc ∑ i, ∑ j, pd i (pd j fh) y ^ 2 ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, δ₂ ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sq_le_of_abs_le' (by
                have := abs_sub_abs_le_abs_sub (pd i (pd j fh) y) (pd i (pd j ft) y)
                linarith [g3 i j, kf2 i j])
          _ = 4 * δ₂ ^ 2 := by simp; ring
      refine ENNReal.ofReal_le_ofReal ?_
      have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
      have := mul_le_mul_of_nonneg_left hhs hh2
      nlinarith
    have hlayer : ∫⁻ y in ball (0 : E2) r \ ball (0 : E2) (1 + ε), F y ≤
        ENNReal.ofReal ((3 * π * B + Kc + δ₁) * ε * (1 + h ^ 2)) := by
      calc _ ≤ ∫⁻ y in ball (0 : E2) r \ ball (0 : E2) (1 + ε), ENNReal.ofReal (B * (1 + h ^ 2)) :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
        _ = ENNReal.ofReal (B * (1 + h ^ 2)) * ENNReal.ofReal (π * (r ^ 2 - (1 + ε) ^ 2)) := by
            rw [setLIntegral_const, volume_ball_diff (by linarith) (by linarith)]
        _ ≤ ENNReal.ofReal (B * (1 + h ^ 2)) * ENNReal.ofReal (3 * π * ε) := by
            refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
            rw [hr]
            nlinarith [mul_nonneg (mul_nonneg pi_pos.le hε.le) (by linarith : (0 : ℝ) ≤ 1 - 3 * ε)]
        _ = ENNReal.ofReal (3 * π * B * ε * (1 + h ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            have : 0 ≤ (Kc + δ₁) * ε * (1 + h ^ 2) := by positivity
            nlinarith)
    have hr1 : ENNReal.ofReal ((r ^ 2)⁻¹) ≤ 1 :=
      ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (by nlinarith))
    rw [hE, lintegral_ball_comp_smul hr0]
    calc ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ y in ball (0 : E2) r, F y
        ≤ ENNReal.ofReal ((r ^ 2)⁻¹) * ((∫⁻ y in ball (0 : E2) (1 + ε), F y) +
          ENNReal.ofReal ((3 * π * B + Kc + δ₁) * ε * (1 + h ^ 2))) := by
          gcongr; exact hsplit.trans (add_le_add le_rfl hlayer)
      _ = ENNReal.ofReal ((r ^ 2)⁻¹) * (∫⁻ y in ball (0 : E2) (1 + ε), F y) +
          ENNReal.ofReal ((r ^ 2)⁻¹) *
            ENNReal.ofReal ((3 * π * B + Kc + δ₁) * ε * (1 + h ^ 2)) := mul_add _ _ _
      _ ≤ ENNReal.ofReal ((r ^ 2)⁻¹) * (∫⁻ y in ball (0 : E2) (1 + ε), F y) +
          ENNReal.ofReal ((3 * π * B + Kc + δ₁) * ε * (1 + h ^ 2)) := by
          gcongr
          calc _ ≤ 1 * ENNReal.ofReal ((3 * π * B + Kc + δ₁) * ε * (1 + h ^ 2)) := by gcongr
            _ = _ := one_mul _
      _ = _ := by rw [hin]

end ClampedCone.Density
