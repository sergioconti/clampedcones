/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Extension
import ClampedCone.Sobolev.Density1
/-!
# Gluing to the cone and rescaling (density argument, [CC] §2.3)

`glue_rescale`: a `C²` map `u` which is `Mε²`-close to the cone in `C²` on `{1 + ε ≤ |x| ≤ 2}` is
glued to the cone on the layer `{1 + ε ≤ |x| ≤ 1 + 2ε}` (`û = u_c + η(u - u_c)`, `η = etaL ε`),
and rescaled, `v(x) = û(rx)/r` with `r = 1 + 2ε` (as in [CC] §8, Step 4). Then `v` is admissible,
and its energy at thickness `h/r` is controlled by the energy of `u` on `B_{1+ε}` plus
`K ε (1 + h²)`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

namespace Density

theorem sq_le_of_abs_le' {t D : ℝ} (h : |t| ≤ D) : t ^ 2 ≤ D ^ 2 :=
  sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

/-- `gradU C.y x ∈ O(2,3)` for `x ≠ 0`. -/
theorem gradU_cone_mem (C : NLCone) {x : E2} (hx : x ≠ 0) : gradU C.y x ∈ O23 := fun a b => by
  simp only [gm, gradU_apply]
  exact C.isom x hx a b

/-- `dO(P)² ≤ Σ (P - Q)²` for `Q ∈ O(2,3)`. -/
theorem dO_sq_le_of_mem {P Q : E6} (hQ : Q ∈ O23) : dO P ^ 2 ≤ ∑ ι, (P ι - Q ι) ^ 2 := by
  have h1 : dO P ≤ dist P Q := infDist_le_dist_of_mem hQ
  have h2 : dist P Q ^ 2 = ∑ ι, (P ι - Q ι) ^ 2 := by
    rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.dist_eq, sq_abs]
  rw [← h2]
  exact pow_le_pow_left₀ (dO_nonneg P) h1 2

theorem sum_idx_le {f : Idx → ℝ} {c : ℝ} (h : ∀ ι, f ι ≤ c) : ∑ ι, f ι ≤ 6 * c := by
  calc ∑ ι, f ι ≤ ∑ _ι : Idx, c := Finset.sum_le_sum fun ι _ => h ι
    _ = 6 * c := by simp

theorem hessSqU_le {U : Fin 3 → E2 → ℝ} {x : E2} {c : ℝ}
    (h : ∀ α i j, pd i (pd j (U α)) x ^ 2 ≤ c) : hessSqU U x ≤ 12 * c := by
  unfold hessSqU hessSq
  calc ∑ α, ∑ i, ∑ j, pd i (pd j (U α)) x ^ 2 ≤ ∑ _α : Fin 3, ∑ _i : Fin 2, ∑ _j : Fin 2, c :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => h α i j
    _ = 12 * c := by simp; ring

end Density

open Density in
theorem glue_rescale (C : NLCone) (M : ℝ) : ∃ K, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
    ∀ u : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (u α)) →
    (∀ α, ∀ x : E2, 1 + ε ≤ ‖x‖ → ‖x‖ ≤ 2 → |u α x - C.y α x| ≤ M * ε ^ 2 ∧
      (∀ i, |pd i (u α) x - pd i (C.y α) x| ≤ M * ε ^ 2) ∧
      ∀ i j, |pd i (pd j (u α)) x - pd i (pd j (C.y α)) x| ≤ M * ε ^ 2) →
    ∃ v : Fin 3 → E2 → ℝ, AdmissibleN C v ∧ ∀ h : ℝ, 0 < h →
      energyN (h / (1 + 2 * ε)) v ≤
        ENNReal.ofReal (((1 + 2 * ε) ^ 2)⁻¹) * (∫⁻ x in ball (0 : E2) (1 + ε),
          ENNReal.ofReal (dO (gradU u x) ^ 2 + h ^ 2 * hessSqU u x)) +
        ENNReal.ofReal (K * ε * (1 + h ^ 2)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hη⟩ := etaL_bounds
  obtain ⟨Ky, hKy0, hKy⟩ := nlcone_bounds C
  set M' := |M| with hM'
  have hM'0 : 0 ≤ M' := abs_nonneg M
  set δ₁ := M' * (C₁ + 1) with hδ₁
  set δ₂ := Ky + M' * (C₂ + 2 * C₁ + 1) with hδ₂
  set B := 6 * δ₁ ^ 2 + 12 * δ₂ ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨3 * π * B * π, by positivity, fun ε hε hε8 u hu hclose => ?_⟩
  have hε1 : ε ≤ 1 := by linarith
  set r := 1 + 2 * ε with hr
  have hr0 : 0 < r := by linarith
  set yt : Fin 3 → E2 → ℝ := fun α => gReg (C.y α) with hyt_def
  have hyt : ∀ α, ContDiff ℝ 2 (yt α) := fun α => contDiff_gReg (C.y_smooth α)
  have hytev : ∀ α {x : E2}, 1 / 2 < ‖x‖ → yt α =ᶠ[𝓝 x] C.y α := fun α x hx =>
    gReg_eventually _ hx
  have hη2 : ContDiff ℝ 2 (etaL ε) := (contDiff_etaL ε).of_le (by simp)
  set uh : Fin 3 → E2 → ℝ := fun α => glue (etaL ε) (u α) (yt α) with huh_def
  have huh : ∀ α, ContDiff ℝ 2 (uh α) := fun α => contDiff_glue hη2 (hu α) (hyt α)
  refine ⟨fun α x => r⁻¹ * uh α (r • x), ⟨fun α => contDiff_rescale (huh α) r,
    fun α x hx => ?_⟩, fun h hh => ?_⟩
  · -- admissibility
    have hrx : 1 + 2 * ε ≤ ‖r • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; nlinarith
    change r⁻¹ * glue (etaL ε) (u α) (yt α) (r • x) = C.y α x
    rw [glue, etaL_eq_zero hε hrx, zero_mul, add_zero,
      (hytev α (by linarith : 1 / 2 < ‖r • x‖)).eq_of_nhds, C.y_homog α r hr0 x]
    field_simp
  · -- energy
    set F : E2 → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (dO (gradU uh y) ^ 2 + h ^ 2 * hessSqU uh y) with hF
    have hgrad : ∀ x, gradU (fun α x => r⁻¹ * uh α (r • x)) x = gradU uh (r • x) := fun x => by
      ext ι
      simp only [gradU_apply]
      rw [pd_rescale ((huh ι.2).differentiable (by norm_num)) hr0.ne']
    have hhess : ∀ x, hessSqU (fun α x => r⁻¹ * uh α (r • x)) x =
        r ^ 2 * hessSqU uh (r • x) := fun x => by
      simp only [hessSqU, hessSq, pd_pd_rescale (huh _) hr0.ne', Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      ring
    have hE : energyN (h / r) (fun α x => r⁻¹ * uh α (r • x)) =
        ∫⁻ x in ball (0 : E2) 1, F (r • x) := by
      unfold energyN
      refine lintegral_congr fun x => ?_
      rw [hgrad, hhess]
      simp only [F]
      congr 2
      field_simp
    have hsplit : ∫⁻ y in ball (0 : E2) r, F y ≤ (∫⁻ y in ball (0 : E2) (1 + ε), F y) +
        ∫⁻ y in ball (0 : E2) r \ ball (0 : E2) (1 + ε), F y := by
      calc _ = ∫⁻ y in ball (0 : E2) (1 + ε) ∪ (ball (0 : E2) r \ ball (0 : E2) (1 + ε)), F y := by
            rw [union_sdiff_cancel (ball_subset_ball (by linarith))]
        _ ≤ _ := lintegral_union_le _ _ _
    have hin : ∫⁻ y in ball (0 : E2) (1 + ε), F y = ∫⁻ x in ball (0 : E2) (1 + ε),
        ENNReal.ofReal (dO (gradU u x) ^ 2 + h ^ 2 * hessSqU u x) := by
      refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have hev : ∀ α, uh α =ᶠ[𝓝 y] u α := fun α => by
        rw [mem_ball_zero_iff] at hy
        filter_upwards [etaL_eventually_one hε hy] with z hz
        simp [uh, glue, hz]
      have hg : gradU uh y = gradU u y := by
        ext ι; simp only [gradU_apply]; exact pd_congr (hev ι.2) _
      have hh' : hessSqU uh y = hessSqU u y := by
        simp only [hessSqU, hessSq, pd_pd_congr (hev _)]
      simp only [F, hg, hh']
    have hpt : ∀ y ∈ ball (0 : E2) r \ ball (0 : E2) (1 + ε),
        F y ≤ ENNReal.ofReal (B * (1 + h ^ 2)) := by
      intro y hy
      simp only [Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hy
      obtain ⟨hyr, hy1⟩ := hy
      have hy2 : ‖y‖ ≤ 2 := by linarith
      have hy0 : y ≠ 0 := fun h0 => by rw [h0, norm_zero] at hy1; linarith
      have hyh : 1 / 2 < ‖y‖ := by linarith
      have hεM : M * ε ^ 2 ≤ M' * ε ^ 2 := by gcongr; exact le_abs_self M
      have c0 : ∀ α, |u α y - yt α y| ≤ M' * ε ^ 2 := fun α => by
        rw [(hytev α hyh).eq_of_nhds]
        exact (hclose α y hy1 hy2).1.trans hεM
      have c1 : ∀ α i, |pd i (u α) y - pd i (yt α) y| ≤ M' * ε ^ 2 := fun α i => by
        rw [pd_congr (hytev α hyh)]
        exact ((hclose α y hy1 hy2).2.1 i).trans hεM
      have c2 : ∀ α i j, |pd i (pd j (u α)) y - pd i (pd j (yt α)) y| ≤ M' * ε ^ 2 :=
        fun α i j => by
          rw [pd_pd_congr (hytev α hyh)]
          exact ((hclose α y hy1 hy2).2.2 i j).trans hεM
      have g1 : ∀ α i, |pd i (uh α) y - pd i (yt α) y| ≤ M' * (C₁ + 1) * ε := fun α i =>
        abs_pd_glue_sub_le (hη2.differentiable (by norm_num)) ((hu α).differentiable (by norm_num))
          ((hyt α).differentiable (by norm_num)) hε hM'0 (etaL_nonneg _ _) (etaL_le_one _ _)
          (fun i => (hη ε hε hε1 y hy2 i i).1) (c0 α) (c1 α) hε1 i
      have g2 : ∀ α i j, |pd i (pd j (uh α)) y - pd i (pd j (yt α)) y| ≤
          M' * (C₂ + 2 * C₁ + 1) := fun α i j =>
        abs_pd_pd_glue_sub_le hη2 (hu α) (hyt α) hε hM'0 hε1 (etaL_nonneg _ _) (etaL_le_one _ _)
          (fun i => (hη ε hε hε1 y hy2 i i).1) (fun i j => (hη ε hε hε1 y hy2 i j).2)
          (c0 α) (c1 α) (c2 α) i j
      have hd : dO (gradU uh y) ^ 2 ≤ 6 * δ₁ ^ 2 := by
        have hmem : gradU yt y ∈ O23 := by
          have : gradU yt y = gradU C.y y := by
            ext ι; simp only [gradU_apply]; exact pd_congr (hytev _ hyh) _
          rw [this]; exact gradU_cone_mem C hy0
        refine (dO_sq_le_of_mem hmem).trans (sum_idx_le fun ι => ?_)
        simp only [gradU_apply]
        refine sq_le_of_abs_le' ((g1 ι.2 ι.1).trans ?_)
        calc M' * (C₁ + 1) * ε ≤ M' * (C₁ + 1) * 1 := by gcongr
          _ = δ₁ := by ring
      have hhs : hessSqU uh y ≤ 12 * δ₂ ^ 2 := by
        refine hessSqU_le fun α i j => sq_le_of_abs_le' ?_
        have k := (hKy α y ⟨by linarith, by linarith⟩).2.2 i j
        rw [← pd_pd_congr (hytev α hyh)] at k
        have := abs_sub_abs_le_abs_sub (pd i (pd j (uh α)) y) (pd i (pd j (yt α)) y)
        linarith [g2 α i j]
      refine ENNReal.ofReal_le_ofReal ?_
      have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
      have := mul_le_mul_of_nonneg_left hhs hh2
      nlinarith
    have hlayer : ∫⁻ y in ball (0 : E2) r \ ball (0 : E2) (1 + ε), F y ≤
        ENNReal.ofReal (3 * π * B * ε * (1 + h ^ 2)) := by
      calc _ ≤ ∫⁻ y in ball (0 : E2) r \ ball (0 : E2) (1 + ε), ENNReal.ofReal (B * (1 + h ^ 2)) :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
        _ = ENNReal.ofReal (B * (1 + h ^ 2)) * ENNReal.ofReal (π * (r ^ 2 - (1 + ε) ^ 2)) := by
            rw [setLIntegral_const, volume_ball_diff (by linarith) (by linarith)]
        _ ≤ ENNReal.ofReal (B * (1 + h ^ 2)) * ENNReal.ofReal (3 * π * ε) := by
            refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
            rw [hr]
            nlinarith [mul_nonneg (mul_nonneg pi_pos.le hε.le) (by linarith : (0 : ℝ) ≤ 1 - 3 * ε)]
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hr1 : ENNReal.ofReal ((r ^ 2)⁻¹) ≤ 1 :=
      ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (by nlinarith))
    rw [hE, lintegral_ball_comp_smul hr0]
    calc ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ y in ball (0 : E2) r, F y
        ≤ ENNReal.ofReal ((r ^ 2)⁻¹) * ((∫⁻ y in ball (0 : E2) (1 + ε), F y) +
          ENNReal.ofReal (3 * π * B * ε * (1 + h ^ 2))) := by
          gcongr; exact hsplit.trans (add_le_add le_rfl hlayer)
      _ = ENNReal.ofReal ((r ^ 2)⁻¹) * (∫⁻ y in ball (0 : E2) (1 + ε), F y) +
          ENNReal.ofReal ((r ^ 2)⁻¹) * ENNReal.ofReal (3 * π * B * ε * (1 + h ^ 2)) := mul_add _ _ _
      _ ≤ ENNReal.ofReal ((r ^ 2)⁻¹) * (∫⁻ y in ball (0 : E2) (1 + ε), F y) +
          ENNReal.ofReal (3 * π * B * ε * (1 + h ^ 2)) := by
          gcongr
          calc _ ≤ 1 * ENNReal.ofReal (3 * π * B * ε * (1 + h ^ 2)) := by gcongr
            _ = _ := one_mul _
      _ ≤ ENNReal.ofReal ((r ^ 2)⁻¹) * (∫⁻ y in ball (0 : E2) (1 + ε), F y) +
          ENNReal.ofReal ((r ^ 2)⁻¹) * (ENNReal.ofReal (3 * π * B * ε * (1 + h ^ 2)) *
            volume (ball (0 : E2) (1 + ε))) := by
          gcongr
          have hq : 1 ≤ (r ^ 2)⁻¹ * ((1 + ε) ^ 2 * π) := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity), hr]
            nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg (1 + ε))]
          rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by linarith),
            ← ENNReal.ofReal_mul (by positivity)]
          calc ENNReal.ofReal (3 * π * B * ε * (1 + h ^ 2))
              = ENNReal.ofReal (3 * π * B * ε * (1 + h ^ 2)) * 1 := (mul_one _).symm
            _ ≤ ENNReal.ofReal (3 * π * B * ε * (1 + h ^ 2)) *
                ENNReal.ofReal ((r ^ 2)⁻¹ * ((1 + ε) ^ 2 * π)) := by
                gcongr; exact ENNReal.one_le_ofReal.2 hq
            _ = _ := by
                rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (r ^ 2)⁻¹)]
                exact mul_left_comm _ _ _
      _ ≤ _ := by
          rw [hin]
          gcongr
          rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by linarith),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr1 : (1 + ε) ^ 2 / r ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity), hr]; nlinarith
          have hB0 : 0 ≤ 3 * π * B * ε * (1 + h ^ 2) * π := by positivity
          calc (r ^ 2)⁻¹ * (3 * π * B * ε * (1 + h ^ 2) * ((1 + ε) ^ 2 * π))
              = 3 * π * B * ε * (1 + h ^ 2) * π * ((1 + ε) ^ 2 / r ^ 2) := by ring
            _ ≤ 3 * π * B * ε * (1 + h ^ 2) * π * 1 := by gcongr
            _ = 3 * π * B * π * ε * (1 + h ^ 2) := by ring

end ClampedCone
