/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Sobolev.GlueRescale
import ClampedCone.Annulus.Poincare
/-!
# Classical clamped competitors on an annulus ([CC] Appendix A)

The lower bound of [CC] Appendix A is proved for admissible maps (`AdmissibleN`: `C²` on `ℝ²`,
`= y_c` on `{|x| ≥ 1}`), with the energy taken on the annulus `B₁ ∖ B̄_R(x₀)`. Here a competitor
`u` which is `C²` only on an open neighbourhood `O` of the closed annulus `B̄₁ ∖ B_R(x₀)`, and
clamped classically on the unit circle (`u = y_c`, `Du = Dy_c` on `|x| = 1`), is converted into
admissible maps, up to a rescaling by `r = 1 + ε` (`glue_classical`):
1. `u` is cut off inside the hole and outside a neighbourhood of `B̄₁` (`exists_cutoff`): the
   result `f` is `C²` on `ℝ²` and agrees with `u` near `B̄₁ ∖ B̄_R(x₀)`.
2. Taylor expansion off the unit circle (`taylor_sphere`, `taylor_cone`): on `{1 ≤ |x| ≤ 2}`,
   `|f - y_c| ≤ M (|x| - 1)²`, `|D(f - y_c)| ≤ M (|x| - 1)`, `|D²(f - y_c)| ≤ M`.
3. Gluing: `U = y_c + η(f - y_c)`, with `η = etaL (ε/2)` (`= 1` on `B_{1+ε/2}`, `= 0` off
   `B_{1+ε}`, `|Dη| ≲ 1/ε`, `|D²η| ≲ 1/ε²`). In the layer `{1 ≤ |x| ≤ 1 + ε}`,
   `|DU - Dy_c|` and `|D²U|` are bounded uniformly in `ε` (`layer_pt`), and the layer has area
   `≤ 3πε`.
4. Rescaling: `w(x) = r⁻¹ U(r x)` equals `y_c` on `{|x| ≥ 1}`, and its energy at thickness `h/r`
   on `B₁ ∖ B̄_{R/r}(x₀/r)` is `r⁻²` times the energy of `U` at thickness `h` on
   `B_r ∖ B̄_R(x₀)` (`energy_rescale`), that is, of `u` on `B₁ ∖ B̄_R(x₀)` plus the layer.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

namespace GlueC

open Density

/-- `|y|⁻¹ y` is a unit vector at distance `|y| - 1` from `y`, for `|y| ≥ 1`. -/
theorem norm_unit {y : E2} (hy : 1 ≤ ‖y‖) :
    ‖‖y‖⁻¹ • y‖ = 1 ∧ ‖y - ‖y‖⁻¹ • y‖ = ‖y‖ - 1 := by
  have hy0 : 0 < ‖y‖ := by linarith
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne'], ?_⟩
  have e : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
  have h1 : 0 ≤ 1 - ‖y‖⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hy)
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1]
  field_simp

/-- A neighbourhood of the closed annulus `B̄₁ ∖ B_R(x₀)` inside the open set `O`. -/
theorem exists_nbhd {x₀ : E2} {R : ℝ} (hR : 0 < R) (hhole : closedBall x₀ R ⊆ ball (0 : E2) 1)
    {O : Set E2} (hO : IsOpen O) (hsub : closedBall (0 : E2) 1 \ ball x₀ R ⊆ O) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ R / 2 ∧ closedBall (0 : E2) (1 + ρ) \ ball x₀ (R - ρ) ⊆ O := by
  have hK : IsCompact (closedBall (0 : E2) 1 \ ball x₀ R) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hsub
  refine ⟨min δ (R / 2), lt_min hδ (by linarith), min_le_right _ _, fun x hx => hδO ?_⟩
  have hρδ : min δ (R / 2) ≤ δ := min_le_left _ _
  have hρR : min δ (R / 2) ≤ R / 2 := min_le_right _ _
  obtain ⟨hx1, hx2⟩ := hx
  rw [mem_closedBall_zero_iff] at hx1
  rw [mem_ball, not_lt] at hx2
  by_cases h1 : 1 < ‖x‖
  · obtain ⟨n1, n2⟩ := norm_unit h1.le
    refine mem_cthickening_of_dist_le x (‖x‖⁻¹ • x) δ _ ⟨?_, fun hm => ?_⟩ ?_
    · rw [mem_closedBall_zero_iff, n1]
    · have := mem_ball_zero_iff.1 (hhole (ball_subset_closedBall hm))
      rw [n1] at this
      exact lt_irrefl _ this
    · rw [dist_eq_norm, n2]; linarith
  · push Not at h1
    by_cases h2 : R ≤ dist x x₀
    · exact self_subset_cthickening _ ⟨mem_closedBall_zero_iff.2 h1, by
        rw [mem_ball, not_lt]; exact h2⟩
    · push Not at h2
      have hd : 0 < dist x x₀ := by linarith
      set z := x₀ + (R / dist x x₀) • (x - x₀) with hz_def
      have hz : dist z x₀ = R := by
        rw [dist_eq_norm, hz_def, add_sub_cancel_left, norm_smul, ← dist_eq_norm,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        field_simp
      refine mem_cthickening_of_dist_le x z δ _ ⟨?_, ?_⟩ ?_
      · exact mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 (hhole (mem_closedBall.2 hz.le))).le
      · rw [mem_ball, hz]; exact lt_irrefl R
      · have e : x - z = (1 - R / dist x x₀) • (x - x₀) := by
          rw [hz_def, sub_smul, one_smul]; abel
        rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (by rw [sub_nonpos, le_div_iff₀ hd]; linarith), ← dist_eq_norm]
        have : -(1 - R / dist x x₀) * dist x x₀ = R - dist x x₀ := by field_simp; ring
        rw [this]; linarith

/-- `|Df| ≤ 2A` if `|∂ⱼf| ≤ A`. -/
theorem norm_fderiv_le_two {φ : E2 → ℝ} {z : E2} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ j, |pd j φ z| ≤ A) : ‖fderiv ℝ φ z‖ ≤ 2 * A := by
  have h0 := norm_fderiv_sq_le_pd φ z
  have a0 := sq_le_of_abs_le' (h 0)
  have a1 := sq_le_of_abs_le' (h 1)
  nlinarith [norm_nonneg (fderiv ℝ φ z)]

theorem pd_pd_sub {a b : E2 → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (i j : Fin 2)
    (x : E2) : pd i (pd j (fun y => a y - b y)) x = pd i (pd j a) x - pd i (pd j b) x := by
  have hs1 : pd j (fun y => a y - b y) = fun y => pd j a y - pd j b y :=
    funext (pd_sub (ha.differentiable (by norm_num)) (hb.differentiable (by norm_num)) j)
  rw [hs1, pd_sub ((contDiff_one_pd ha j).differentiable one_ne_zero)
    ((contDiff_one_pd hb j).differentiable one_ne_zero)]

/-- Taylor expansion off the unit circle: if `a = b` and `Da = Db` on `|x| = 1`, then on
`{1 ≤ |y| ≤ 2}`, `|a - b| ≤ M (|y| - 1)²`, `|D(a - b)| ≤ M (|y| - 1)`, `|D²(a - b)| ≤ M`. -/
theorem taylor_sphere {a b : E2 → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (h0 : ∀ x : E2, ‖x‖ = 1 → a x = b x) (h1 : ∀ x : E2, ‖x‖ = 1 → ∀ i, pd i a x = pd i b x) :
    ∃ M, 0 ≤ M ∧ ∀ y : E2, 1 ≤ ‖y‖ → ‖y‖ ≤ 2 → |a y - b y| ≤ M * (‖y‖ - 1) ^ 2 ∧
      (∀ i, |pd i a y - pd i b y| ≤ M * (‖y‖ - 1)) ∧
      ∀ i j, |pd i (pd j a) y - pd i (pd j b) y| ≤ M := by
  set g : E2 → ℝ := fun y => a y - b y with hg_def
  have hg : ContDiff ℝ 2 g := ha.sub hb
  have hpd : ∀ i y, pd i g y = pd i a y - pd i b y := fun i y =>
    pd_sub (ha.differentiable (by norm_num)) (hb.differentiable (by norm_num)) i y
  have hpd2 : ∀ i j y, pd i (pd j g) y = pd i (pd j a) y - pd i (pd j b) y :=
    fun i j y => pd_pd_sub ha hb i j y
  have hB : ∀ j, ∃ Mj, ∀ x ∈ closedBall (0 : E2) 2, ‖fderiv ℝ (pd j g) x‖ ≤ Mj := fun j =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (((contDiff_one_pd hg j).continuous_fderiv one_ne_zero).continuousOn) |>.imp
      fun _ h x hx => (le_abs_self _).trans (by simpa using h x hx)
  choose Mj hMj using hB
  set A := ∑ j, |Mj j| with hA_def
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA : ∀ j, ∀ x ∈ closedBall (0 : E2) 2, ‖fderiv ℝ (pd j g) x‖ ≤ A := fun j x hx =>
    (hMj j x hx).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Mj j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
  -- first order
  have hd1 : ∀ w : E2, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 → ∀ j, |pd j g w| ≤ A * (‖w‖ - 1) := by
    intro w hw1 hw2 j
    obtain ⟨n1, n2⟩ := norm_unit hw1
    have k := (convex_closedBall (0 : E2) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => ((contDiff_one_pd hg j).differentiable one_ne_zero) x) (hA j)
      (mem_closedBall_zero_iff.2 (by rw [n1]; norm_num)) (mem_closedBall_zero_iff.2 hw2)
    rw [n2, hpd j (‖w‖⁻¹ • w), h1 _ n1 j, sub_self, sub_zero, Real.norm_eq_abs] at k
    exact k
  refine ⟨2 * A, by positivity, fun y hy1 hy2 => ⟨?_, fun i => ?_, fun i j => ?_⟩⟩
  · obtain ⟨n1, n2⟩ := norm_unit hy1
    have hseg : ∀ w ∈ segment ℝ (‖y‖⁻¹ • y) y, 1 ≤ ‖w‖ ∧ ‖w‖ ≤ ‖y‖ := by
      rintro w ⟨s, t, hs, ht, hst, rfl⟩
      have e : s • (‖y‖⁻¹ • y) + t • y = (s * ‖y‖⁻¹ + t) • y := by
        rw [smul_smul, add_smul]
      have hy0 : 0 < ‖y‖ := by linarith
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul,
        mul_assoc, inv_mul_cancel₀ hy0.ne', mul_one]
      constructor <;> nlinarith
    have k := (convex_segment (‖y‖⁻¹ • y) y).norm_image_sub_le_of_norm_fderiv_le
      (C := 2 * (A * (‖y‖ - 1)))
      (fun x _ => (hg.differentiable (by norm_num)) x) (fun w hw => by
        obtain ⟨hw1, hw2⟩ := hseg w hw
        refine norm_fderiv_le_two (by nlinarith) fun j => (hd1 w hw1 (by linarith) j).trans ?_
        gcongr)
      (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    have hz : g (‖y‖⁻¹ • y) = 0 := by simp only [hg_def, h0 _ n1, sub_self]
    rw [n2, hz, sub_zero, Real.norm_eq_abs] at k
    simp only [hg_def] at k
    refine k.trans (le_of_eq ?_); ring
  · rw [← hpd]
    refine (hd1 y hy1 hy2 i).trans ?_
    nlinarith
  · rw [← hpd2]
    refine (abs_pd_le_norm_fderiv _ i y).trans ((hA j y (mem_closedBall_zero_iff.2 hy2)).trans ?_)
    linarith

/-- First-order estimate in the layer, from `|a - b| ≤ D t²`, `|D(a - b)| ≤ D t`. -/
theorem abs_pd_glue_le {η a b : E2 → ℝ} (hη : Differentiable ℝ η) (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) {x : E2} {t D C₁ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hD : 0 ≤ D)
    (hη0 : 0 ≤ η x) (hη1 : η x ≤ 1) (hC : ∀ i, t * |pd i η x| ≤ C₁)
    (h0 : |a x - b x| ≤ D * t ^ 2) (h1 : ∀ i, |pd i a x - pd i b x| ≤ D * t) (i : Fin 2) :
    |pd i (glue η a b) x - pd i b x| ≤ D * (C₁ + 1) := by
  rw [pd_glue_sub hη ha hb]
  have hC₁ : 0 ≤ C₁ := le_trans (by positivity) (hC i)
  have k1 : |pd i η x * (a x - b x)| ≤ C₁ * D := by
    rw [abs_mul]
    calc |pd i η x| * |a x - b x| ≤ |pd i η x| * (D * t ^ 2) :=
          mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      _ = (t * |pd i η x|) * D * t := by ring
      _ ≤ C₁ * D * 1 := by gcongr; exact hC i
      _ = C₁ * D := mul_one _
  have k2 : |η x * (pd i a x - pd i b x)| ≤ D := by
    rw [abs_mul, abs_of_nonneg hη0]
    calc η x * |pd i a x - pd i b x| ≤ 1 * (D * t) :=
          mul_le_mul hη1 (h1 i) (abs_nonneg _) zero_le_one
      _ ≤ 1 * (D * 1) := by gcongr
      _ = D := by ring
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ C₁ * D + D := add_le_add k1 k2
    _ = D * (C₁ + 1) := by ring

/-- Second-order estimate in the layer, from `|a - b| ≤ D t²`, `|D(a - b)| ≤ D t`,
`|D²(a - b)| ≤ D`. -/
theorem abs_pd_pd_glue_le {η a b : E2 → ℝ} (hη : ContDiff ℝ 2 η) (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) {x : E2} {t D C₁ C₂ : ℝ} (hD : 0 ≤ D)
    (hη0 : 0 ≤ η x) (hη1 : η x ≤ 1) (hC1 : ∀ i, t * |pd i η x| ≤ C₁)
    (hC2 : ∀ i j, t ^ 2 * |pd i (pd j η) x| ≤ C₂)
    (h0 : |a x - b x| ≤ D * t ^ 2) (h1 : ∀ i, |pd i a x - pd i b x| ≤ D * t)
    (h2 : ∀ i j, |pd i (pd j a) x - pd i (pd j b) x| ≤ D) (i j : Fin 2) :
    |pd i (pd j (glue η a b)) x - pd i (pd j b) x| ≤ D * (C₂ + 2 * C₁ + 1) := by
  rw [pd_pd_glue_sub hη ha hb]
  have k0 : |pd i (pd j η) x * (a x - b x)| ≤ C₂ * D := by
    rw [abs_mul]
    calc |pd i (pd j η) x| * |a x - b x| ≤ |pd i (pd j η) x| * (D * t ^ 2) :=
          mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      _ = (t ^ 2 * |pd i (pd j η) x|) * D := by ring
      _ ≤ C₂ * D := mul_le_mul_of_nonneg_right (hC2 i j) hD
  have k1 : ∀ k l, |pd k η x * (pd l a x - pd l b x)| ≤ C₁ * D := fun k l => by
    rw [abs_mul]
    calc |pd k η x| * |pd l a x - pd l b x| ≤ |pd k η x| * (D * t) :=
          mul_le_mul_of_nonneg_left (h1 l) (abs_nonneg _)
      _ = (t * |pd k η x|) * D := by ring
      _ ≤ C₁ * D := mul_le_mul_of_nonneg_right (hC1 k) hD
  have k3 : |η x * (pd i (pd j a) x - pd i (pd j b) x)| ≤ D := by
    rw [abs_mul, abs_of_nonneg hη0]
    calc η x * |pd i (pd j a) x - pd i (pd j b) x| ≤ 1 * D :=
          mul_le_mul hη1 (h2 i j) (abs_nonneg _) zero_le_one
      _ = D := one_mul _
  have := k1 j i
  have := k1 i j
  calc _ ≤ |pd i (pd j η) x * (a x - b x) + pd j η x * (pd i a x - pd i b x)| +
        |pd i η x * (pd j a x - pd j b x) + η x * (pd i (pd j a) x - pd i (pd j b) x)| :=
        abs_add_le _ _
    _ ≤ (|pd i (pd j η) x * (a x - b x)| + |pd j η x * (pd i a x - pd i b x)|) +
        (|pd i η x * (pd j a x - pd j b x)| + |η x * (pd i (pd j a) x - pd i (pd j b) x)|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ ≤ D * (C₂ + 2 * C₁ + 1) := by nlinarith

/-- Change of variables `∫_S F(r x) dx = r⁻² ∫_T F` for `T = r S`. -/
theorem setIntegral_comp_smul (F : E2 → ℝ) {r : ℝ} (hr : 0 < r) {S T : Set E2}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : ∀ x, r • x ∈ T ↔ x ∈ S) :
    ∫ x in S, F (r • x) = (r ^ 2)⁻¹ * ∫ y in T, F y := by
  rw [← integral_indicator hS, ← integral_indicator hT]
  have : S.indicator (fun x => F (r • x)) = fun x => T.indicator F (r • x) := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem ((hST x).2 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((hST x).1 h))]
  rw [this, Measure.integral_comp_smul (volume : Measure E2) (fun y => T.indicator F y) r,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]

/-- The energy density `dist²(DU, O(2,3)) + h² |D²U|²`. -/
def dens (h : ℝ) (U : Fin 3 → E2 → ℝ) (y : E2) : ℝ := dO (gradU U y) ^ 2 + h ^ 2 * hessSqU U y

theorem continuous_dens (h : ℝ) {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) :
    Continuous (dens h U) :=
  ((continuous_dO.comp (continuous_gradU fun α => (hU α).of_le (by norm_num))).pow 2).add
    (continuous_const.mul (continuous_hessSqU hU))

theorem dens_congr (h : ℝ) {U V : Fin 3 → E2 → ℝ} {y : E2} (hev : ∀ α, U α =ᶠ[𝓝 y] V α) :
    dens h U y = dens h V y := by
  have hg : gradU U y = gradU V y := by
    ext ι; simp only [gradU_apply]; exact pd_congr (hev ι.2) _
  have hh : hessSqU U y = hessSqU V y := by
    simp only [hessSqU, hessSq, pd_pd_congr (hev _)]
  simp only [dens, hg, hh]

/-- Rescaling: the energy of `x ↦ r⁻¹ U(r x)` at thickness `h/r` on
`B₁ ∖ B̄_{R/r}(x₀/r)` is `r⁻²` times the energy of `U` at thickness `h` on `B_r ∖ B̄_R(x₀)`. -/
theorem energy_rescale {U : Fin 3 → E2 → ℝ} (hU : ∀ α, ContDiff ℝ 2 (U α)) {r : ℝ} (hr0 : 0 < r)
    (x₀ : E2) (R h : ℝ) :
    ∫ x in ball (0 : E2) 1 \ closedBall (r⁻¹ • x₀) (r⁻¹ * R),
      (dO (gradU (fun α x => r⁻¹ * U α (r • x)) x) ^ 2 +
        (h / r) ^ 2 * hessSqU (fun α x => r⁻¹ * U α (r • x)) x) =
      (r ^ 2)⁻¹ * ∫ y in ball (0 : E2) r \ closedBall x₀ R, dens h U y := by
  have hgrad : ∀ x, gradU (fun α x => r⁻¹ * U α (r • x)) x = gradU U (r • x) := fun x => by
    ext ι
    simp only [gradU_apply]
    rw [pd_rescale ((hU ι.2).differentiable (by norm_num)) hr0.ne']
  have hhess : ∀ x, hessSqU (fun α x => r⁻¹ * U α (r • x)) x = r ^ 2 * hessSqU U (r • x) :=
    fun x => by
      simp only [hessSqU, hessSq, pd_pd_rescale (hU _) hr0.ne', Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      ring
  rw [← setIntegral_comp_smul (dens h U) hr0 (measurableSet_ball.diff measurableSet_closedBall)
    (measurableSet_ball.diff measurableSet_closedBall)]
  · congr 1
    funext x
    simp only [hgrad, hhess, dens]
    field_simp
  · intro x
    have e : r • x - x₀ = r • (x - r⁻¹ • x₀) := by rw [smul_sub, smul_inv_smul₀ hr0.ne']
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall, dist_eq_norm, e, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr0]
    rw [le_inv_mul_iff₀ hr0]
    have : r * ‖x‖ < r ↔ ‖x‖ < 1 := by
      constructor <;> intro hc <;> nlinarith
    rw [this]

/-- Step 1: `u` is cut off inside the hole and outside a neighbourhood of `B̄₁`; the result is
`C²` on `ℝ²` and agrees with `u` near `B̄₁ ∖ B̄_R(x₀)`. -/
theorem exists_cutoff {x₀ : E2} {R : ℝ} (hR : 0 < R) (hhole : closedBall x₀ R ⊆ ball (0 : E2) 1)
    {u : Fin 3 → E2 → ℝ} {O : Set E2} (hO : IsOpen O)
    (hsub : closedBall (0 : E2) 1 \ ball x₀ R ⊆ O) (hu : ∀ α, ContDiffOn ℝ 2 (u α) O) :
    ∃ f : Fin 3 → E2 → ℝ, (∀ α, ContDiff ℝ 2 (f α)) ∧
      ∀ α y, ‖y‖ ≤ 1 → R < dist y x₀ → f α =ᶠ[𝓝 y] u α := by
  obtain ⟨ρ, hρ, hρR, hρO⟩ := exists_nbhd hR hhole hO hsub
  obtain ⟨χ, hχin, hχout⟩ : ∃ χ : ContDiffBump (0 : E2), χ.rIn = 1 + ρ / 2 ∧ χ.rOut = 1 + ρ :=
    ⟨⟨1 + ρ / 2, 1 + ρ, by linarith, by linarith⟩, rfl, rfl⟩
  obtain ⟨φ, hφin, hφout⟩ : ∃ φ : ContDiffBump x₀, φ.rIn = R - ρ ∧ φ.rOut = R :=
    ⟨⟨R - ρ, R, by linarith, by linarith⟩, rfl, rfl⟩
  refine ⟨fun α x => χ x * ((1 - φ x) * u α x), fun α => ?_, fun α y hy1 hy2 => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxO : x ∈ O
    · exact χ.contDiffAt.mul ((contDiffAt_const.sub φ.contDiffAt).mul
        ((hu α).contDiffAt (hO.mem_nhds hxO)))
    by_cases hx1 : dist x x₀ < R - ρ
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hx1)] with z hz
      rw [φ.one_of_mem_closedBall (by rw [hφin]; exact ball_subset_closedBall hz)]
      simp
    · have hx2 : 1 + ρ < ‖x‖ := by
        by_contra hc
        push Not at hc
        exact hxO (hρO ⟨mem_closedBall_zero_iff.2 hc, by rw [mem_ball]; exact hx1⟩)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show x ∈ {z : E2 | 1 + ρ < ‖z‖} from hx2)] with z (hz : 1 + ρ < ‖z‖)
      rw [χ.zero_of_le_dist (by rw [dist_zero_right, hχout]; exact hz.le)]
      simp
  · filter_upwards [χ.eventuallyEq_one_of_mem_ball (by rw [mem_ball_zero_iff, hχin]; linarith),
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        (show y ∈ {z : E2 | R < dist z x₀} from hy2)] with z hz1 (hz2 : R < dist z x₀)
    rw [hz1, φ.zero_of_le_dist (by rw [hφout]; exact hz2.le)]
    simp

/-- Step 2: Taylor expansion of `f - y_c` off the unit circle, for all components. -/
theorem taylor_cone (C : NLCone) {f : Fin 3 → E2 → ℝ} (hf : ∀ α, ContDiff ℝ 2 (f α))
    (hbc : ∀ α, ∀ x : E2, ‖x‖ = 1 → f α x = C.y α x ∧ ∀ i, pd i (f α) x = pd i (C.y α) x) :
    ∃ M, 0 ≤ M ∧ ∀ α, ∀ y : E2, 1 ≤ ‖y‖ → ‖y‖ ≤ 2 →
      |f α y - C.yR α y| ≤ M * (‖y‖ - 1) ^ 2 ∧
      (∀ i, |pd i (f α) y - pd i (C.yR α) y| ≤ M * (‖y‖ - 1)) ∧
      ∀ i j, |pd i (pd j (f α)) y - pd i (pd j (C.yR α)) y| ≤ M := by
  have hyev : ∀ α {x : E2}, ‖x‖ = 1 → C.yR α =ᶠ[𝓝 x] C.y α := fun α x hx =>
    gReg_eventually _ (by rw [hx]; norm_num)
  have hT : ∀ α, ∃ M, 0 ≤ M ∧ ∀ y : E2, 1 ≤ ‖y‖ → ‖y‖ ≤ 2 →
      |f α y - C.yR α y| ≤ M * (‖y‖ - 1) ^ 2 ∧
      (∀ i, |pd i (f α) y - pd i (C.yR α) y| ≤ M * (‖y‖ - 1)) ∧
      ∀ i j, |pd i (pd j (f α)) y - pd i (pd j (C.yR α)) y| ≤ M := fun α =>
    taylor_sphere (hf α) (C.contDiff_yR α)
      (fun x hx => by rw [(hyev α hx).eq_of_nhds]; exact (hbc α x hx).1)
      (fun x hx i => by rw [pd_congr (hyev α hx)]; exact (hbc α x hx).2 i)
  choose M hM0 hM using hT
  have hMle : ∀ α, M α ≤ ∑ α, M α := fun α =>
    Finset.single_le_sum (f := M) (fun α _ => hM0 α) (Finset.mem_univ α)
  refine ⟨∑ α, M α, Finset.sum_nonneg fun α _ => hM0 α, fun α y hy1 hy2 => ?_⟩
  obtain ⟨k0, k1, k2⟩ := hM α y hy1 hy2
  have hs : 0 ≤ ‖y‖ - 1 := by linarith
  exact ⟨k0.trans (by gcongr; exact hMle α), fun i => (k1 i).trans (by gcongr; exact hMle α),
    fun i j => (k2 i j).trans (hMle α)⟩

/-- Step 3: pointwise bounds for the glued map `y_c + η(f - y_c)` in the layer
`1 ≤ |y| ≤ 1 + 2t`. -/
theorem layer_pt (C : NLCone) {f : Fin 3 → E2 → ℝ} (hf : ∀ α, ContDiff ℝ 2 (f α)) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ α, ∀ y : E2, 1 ≤ ‖y‖ → ‖y‖ ≤ 2 →
      |f α y - C.yR α y| ≤ M * (‖y‖ - 1) ^ 2 ∧
      (∀ i, |pd i (f α) y - pd i (C.yR α) y| ≤ M * (‖y‖ - 1)) ∧
      ∀ i j, |pd i (pd j (f α)) y - pd i (pd j (C.yR α)) y| ≤ M)
    {C₁ C₂ : ℝ} (hη : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : E2, ‖x‖ ≤ 2 → ∀ i j : Fin 2,
      ε * |pd i (etaL ε) x| ≤ C₁ ∧ ε ^ 2 * |pd i (pd j (etaL ε)) x| ≤ C₂)
    {Ky : ℝ} (hKy : ∀ α, ∀ x ∈ annR, |C.y α x| ≤ Ky ∧ (∀ a, |pd a (C.y α) x| ≤ Ky) ∧
      ∀ a b, |pd a (pd b (C.y α)) x| ≤ Ky)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) {y : E2} (hy1 : 1 ≤ ‖y‖) (hy2 : ‖y‖ ≤ 1 + 2 * t) :
    dO (gradU (fun α => glue (etaL t) (f α) (C.yR α)) y) ^ 2 ≤ 6 * (4 * M * (C₁ + 1)) ^ 2 ∧
      hessSqU (fun α => glue (etaL t) (f α) (C.yR α)) y ≤
        12 * (Ky + 4 * M * (C₂ + 2 * C₁ + 1)) ^ 2 := by
  set U : Fin 3 → E2 → ℝ := fun α => glue (etaL t) (f α) (C.yR α) with hU_def
  have ht1' : t ≤ 1 := by linarith
  have hη2 : ContDiff ℝ 2 (etaL t) := (contDiff_etaL t).of_le (by simp)
  have hy3 : ‖y‖ ≤ 2 := by linarith
  have hy0 : y ≠ 0 := fun h0 => by rw [h0, norm_zero] at hy1; linarith
  have hyh : 1 / 2 < ‖y‖ := by linarith
  have hyev : ∀ α, C.yR α =ᶠ[𝓝 y] C.y α := fun α => gReg_eventually _ hyh
  have hs0 : 0 ≤ ‖y‖ - 1 := by linarith
  have hs1 : ‖y‖ - 1 ≤ 2 * t := by linarith
  have hD0 : 0 ≤ 4 * M := by positivity
  have c0 : ∀ α, |f α y - C.yR α y| ≤ 4 * M * t ^ 2 := fun α => by
    refine ((hM α y hy1 hy3).1).trans ?_
    calc M * (‖y‖ - 1) ^ 2 ≤ M * (2 * t) ^ 2 := by gcongr
      _ = 4 * M * t ^ 2 := by ring
  have c1 : ∀ α i, |pd i (f α) y - pd i (C.yR α) y| ≤ 4 * M * t := fun α i => by
    refine (((hM α y hy1 hy3).2.1 i)).trans ?_
    calc M * (‖y‖ - 1) ≤ M * (2 * t) := by gcongr
      _ ≤ 4 * M * t := by nlinarith [mul_nonneg hM0 ht.le]
  have c2 : ∀ α i j, |pd i (pd j (f α)) y - pd i (pd j (C.yR α)) y| ≤ 4 * M := fun α i j =>
    ((hM α y hy1 hy3).2.2 i j).trans (by linarith)
  have g1 : ∀ α i, |pd i (U α) y - pd i (C.yR α) y| ≤ 4 * M * (C₁ + 1) := fun α i =>
    abs_pd_glue_le (hη2.differentiable (by norm_num)) ((hf α).differentiable (by norm_num))
      ((C.contDiff_yR α).differentiable (by norm_num)) ht ht1' hD0 (etaL_nonneg _ _)
      (etaL_le_one _ _) (fun i => (hη t ht ht1' y hy3 i i).1) (c0 α) (c1 α) i
  have g2 : ∀ α i j, |pd i (pd j (U α)) y - pd i (pd j (C.yR α)) y| ≤
      4 * M * (C₂ + 2 * C₁ + 1) := fun α i j =>
    abs_pd_pd_glue_le hη2 (hf α) (C.contDiff_yR α) hD0 (etaL_nonneg _ _) (etaL_le_one _ _)
      (fun i => (hη t ht ht1' y hy3 i i).1) (fun i j => (hη t ht ht1' y hy3 i j).2)
      (c0 α) (c1 α) (c2 α) i j
  refine ⟨?_, ?_⟩
  · have hmem : gradU C.yR y ∈ O23 := by
      have : gradU C.yR y = gradU C.y y := by
        ext ι; simp only [gradU_apply]; exact pd_congr (hyev _) _
      rw [this]; exact gradU_cone_mem C hy0
    refine (dO_sq_le_of_mem hmem).trans (sum_idx_le fun ι => ?_)
    simp only [gradU_apply]
    exact sq_le_of_abs_le' (g1 ι.2 ι.1)
  · refine hessSqU_le fun α i j => sq_le_of_abs_le' ?_
    have k := (hKy α y ⟨hy1, by linarith⟩).2.2 i j
    rw [← pd_pd_congr (hyev α)] at k
    have := abs_sub_abs_le_abs_sub (pd i (pd j (U α)) y) (pd i (pd j (C.yR α)) y)
    have hk : 0 ≤ Ky := (abs_nonneg _).trans k
    rw [abs_le]
    constructor <;> linarith [g2 α i j, abs_le.1 (g2 α i j), abs_le.1 k]

end GlueC

open GlueC Density in
/-- **Classical clamped competitors on an annulus** ([CC] Appendix A). A map `u`, `C²` on a
neighbourhood `O` of the closed annulus `B̄₁ ∖ B_R(x₀)` and clamped classically on the unit circle
(`u = y_c`, `Du = Dy_c`), is turned into admissible maps `w` (`= y_c` off `B₁`) whose energy at
thickness `h/(1+ε)` on the rescaled annulus `B₁ ∖ B̄_{R/(1+ε)}(x₀/(1+ε))` is at most
`(1+ε)⁻²` times the energy of `u` at thickness `h` on `B₁ ∖ B̄_R(x₀)`, plus `K ε (1 + h²)`. -/
theorem glue_classical (C : NLCone) {x₀ : E2} {R : ℝ} (hR : 0 < R)
    (hhole : closedBall x₀ R ⊆ ball (0 : E2) 1)
    {u : Fin 3 → E2 → ℝ} {O : Set E2} (hO : IsOpen O)
    (hsub : closedBall (0 : E2) 1 \ ball x₀ R ⊆ O)
    (hu : ∀ α, ContDiffOn ℝ 2 (u α) O)
    (hbc : ∀ α, ∀ x : E2, ‖x‖ = 1 → u α x = C.y α x ∧ ∀ i, pd i (u α) x = pd i (C.y α) x) :
    ∃ K, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 → ∃ w : Fin 3 → E2 → ℝ, AdmissibleN C w ∧
      ∀ h : ℝ, 0 < h →
        ∫ x in ball (0 : E2) 1 \ closedBall ((1 + ε)⁻¹ • x₀) ((1 + ε)⁻¹ * R),
            (dO (gradU w x) ^ 2 + (h / (1 + ε)) ^ 2 * hessSqU w x) ≤
          (((1 + ε) ^ 2)⁻¹ * ∫ x in ball (0 : E2) 1 \ closedBall x₀ R,
            (dO (gradU u x) ^ 2 + h ^ 2 * hessSqU u x)) + K * ε * (1 + h ^ 2) := by
  obtain ⟨f, hf, hfev⟩ := exists_cutoff hR hhole hO hsub hu
  have hsph : ∀ y : E2, ‖y‖ = 1 → R < dist y x₀ := fun y hy => by
    by_contra hc
    push Not at hc
    have := mem_ball_zero_iff.1 (hhole (mem_closedBall.2 hc))
    linarith
  obtain ⟨M, hM0, hM⟩ := taylor_cone C hf fun α x hx =>
    ⟨by rw [(hfev α x hx.le (hsph x hx)).eq_of_nhds]; exact (hbc α x hx).1, fun i => by
      rw [pd_congr (hfev α x hx.le (hsph x hx))]; exact (hbc α x hx).2 i⟩
  obtain ⟨C₁, C₂, -, -, hη⟩ := etaL_bounds
  obtain ⟨Ky, -, hKy⟩ := nlcone_bounds C
  set B := 6 * (4 * M * (C₁ + 1)) ^ 2 + 12 * (Ky + 4 * M * (C₂ + 2 * C₁ + 1)) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨3 * π * B, by positivity, fun ε hε hε8 => ?_⟩
  -- the glued map `U = y_c + η(f - y_c)`, `η = 1` on `B_{1+ε/2}`, `η = 0` off `B_{1+ε}`
  set t := ε / 2 with ht_def
  have ht : 0 < t := by positivity
  set r := 1 + ε with hr
  have hr0 : 0 < r := by linarith
  have hη2 : ContDiff ℝ 2 (etaL t) := (contDiff_etaL t).of_le (by simp)
  set U : Fin 3 → E2 → ℝ := fun α => glue (etaL t) (f α) (C.yR α) with hU_def
  have hU : ∀ α, ContDiff ℝ 2 (U α) := fun α => contDiff_glue hη2 (hf α) (C.contDiff_yR α)
  -- the rescaled map
  refine ⟨fun α x => r⁻¹ * U α (r • x), ⟨fun α => contDiff_rescale (hU α) r,
    fun α x hx => ?_⟩, fun h hh => ?_⟩
  · have hrx : 1 + 2 * t ≤ ‖r • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; nlinarith
    change r⁻¹ * glue (etaL t) (f α) (C.yR α) (r • x) = C.y α x
    rw [glue, etaL_eq_zero ht hrx, zero_mul, add_zero,
      (show C.yR α =ᶠ[𝓝 (r • x)] C.y α from
        gReg_eventually _ (by linarith : 1 / 2 < ‖r • x‖)).eq_of_nhds, C.y_homog α r hr0 x]
    field_simp
  have hint : ∀ {G : E2 → ℝ}, Continuous G → ∀ S ⊆ closedBall (0 : E2) 2, IntegrableOn G S :=
    fun hG S hS => (hG.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hS
  have hsplit : ball (0 : E2) r \ closedBall x₀ R =
      (ball (0 : E2) 1 \ closedBall x₀ R) ∪ (ball (0 : E2) r \ ball (0 : E2) 1) := by
    ext y
    simp only [mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hy : y ∈ ball (0 : E2) 1
      · exact Or.inl ⟨hy, h2⟩
      · exact Or.inr ⟨h1, hy⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨ball_subset_ball (by linarith) h1, h2⟩
      · exact ⟨h1, fun hc => h2 (hhole hc)⟩
  have hdisj : Disjoint (ball (0 : E2) 1 \ closedBall x₀ R) (ball (0 : E2) r \ ball (0 : E2) 1) :=
    disjoint_left.2 fun y h1 h2 => h2.2 h1.1
  have hA2 : ball (0 : E2) 1 \ closedBall x₀ R ⊆ closedBall (0 : E2) 2 :=
    sdiff_subset.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hL2 : ball (0 : E2) r \ ball (0 : E2) 1 ⊆ closedBall (0 : E2) 2 :=
    sdiff_subset.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  -- on the annulus, `U = u`
  have hA : ∫ y in ball (0 : E2) 1 \ closedBall x₀ R, dens h U y =
      ∫ y in ball (0 : E2) 1 \ closedBall x₀ R, (dO (gradU u y) ^ 2 + h ^ 2 * hessSqU u y) := by
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall)
      fun y hy => ?_
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy.1
    have hy2 : R < dist y x₀ := by
      have := hy.2
      rw [mem_closedBall, not_le] at this
      exact this
    refine dens_congr h fun α => EventuallyEq.trans ?_ (hfev α y hy1.le hy2)
    filter_upwards [etaL_eventually_one ht (by linarith : ‖y‖ < 1 + t)] with z hz
    simp [U, glue, hz]
  -- the layer `1 ≤ |y| < 1 + ε`
  have hlayer : ∫ y in ball (0 : E2) r \ ball (0 : E2) 1, dens h U y ≤
      3 * π * B * ε * (1 + h ^ 2) := by
    have hpt : ∀ y ∈ ball (0 : E2) r \ ball (0 : E2) 1, dens h U y ≤ B * (1 + h ^ 2) := by
      intro y hy
      simp only [Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hy
      obtain ⟨k1, k2⟩ := layer_pt C hf hM0 hM hη hKy ht (by linarith) hy.2 (by linarith)
      have := mul_le_mul_of_nonneg_left k2 (sq_nonneg h)
      simp only [dens, hB]
      nlinarith
    have hr1 : r ^ 2 - 1 ^ 2 ≤ 3 * ε := by nlinarith
    calc _ ≤ ∫ y in ball (0 : E2) r \ ball (0 : E2) 1, B * (1 + h ^ 2) :=
          setIntegral_mono_on (hint (continuous_dens h hU) _ hL2) (hint continuous_const _ hL2)
            (measurableSet_ball.diff measurableSet_ball) hpt
      _ = π * B * (1 + h ^ 2) * (r ^ 2 - 1 ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def,
            volume_ball_diff (by norm_num) (by linarith),
            ENNReal.toReal_ofReal (mul_nonneg pi_pos.le (by nlinarith))]
          ring
      _ ≤ π * B * (1 + h ^ 2) * (3 * ε) := by gcongr
      _ = 3 * π * B * ε * (1 + h ^ 2) := by ring
  rw [energy_rescale hU hr0, hsplit, setIntegral_union hdisj
    (measurableSet_ball.diff measurableSet_ball) (hint (continuous_dens h hU) _ hA2)
    (hint (continuous_dens h hU) _ hL2), hA, mul_add]
  have hq0 : 0 ≤ (r ^ 2)⁻¹ := by positivity
  have hq1 : (r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hX : 0 ≤ 3 * π * B * ε * (1 + h ^ 2) := by positivity
  have k1 := mul_le_mul_of_nonneg_left hlayer hq0
  have k2 := mul_le_of_le_one_left hX hq1
  linarith

end ClampedCone
