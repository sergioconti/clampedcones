/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Distance
import ClampedCone.FvK.Extension
import ClampedCone.Lobe.NonNeutralPlate
/-!
# Admissible maps into `ℝ³` and their extension `U = χ₈ u` ([CC] §7.2, Step 1)

`AdmissibleN`: `u : Fin 3 → E2 → ℝ` is `C²` and equals the cone `y_c` on `{|x| ≥ 1}` (Sobolev
competitors are treated in `Sobolev/`). The extension `U^α = χ₈ u^α` (`extU`) has `DU`, `D²U`
bounded on `{|x| ≥ 1}`, `DU ∈ O(2,3)` on `{1 < |x| < 4}` (so (U4) holds there), and
`‖D²U‖² ≤ ∫_{B₁}|D²u|² + C` (`extU_hessSqU`, (U1)). The distance `d = dist(DU, O(2,3))` (`dU`)
vanishes on `{1 < |x| < 4}`; its localization `D₂ = (χ₂ d)²` satisfies
`∫ D₂ ≤ ∫_{B₁} dist²(Du, O(2,3))`. Also the plate energy `energyN`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

/-! ### Bounds on the annulus -/

/-- Bounds for a function `C²` off the origin on `{1 ≤ |x| ≤ 9}`. -/
theorem annR_bounds {g : E2 → ℝ} (hg : ContDiffOn ℝ 2 g {0}ᶜ) : ∃ K, 0 ≤ K ∧ ∀ x ∈ annR,
    |g x| ≤ K ∧ (∀ a, |pd a g x| ≤ K) ∧ (∀ a b, |pd a (pd b g) x| ≤ K) := by
  set h : E2 → ℝ := fun x => |g x| + ∑ a, |pd a g x| + ∑ a, ∑ b, |pd a (pd b g) x|
  have hc : ContinuousOn h {0}ᶜ := by
    have h1 := hg.continuousOn
    have h2 := fun a => continuousOn_pd hg (by norm_num) a
    have h3 := fun a b => continuousOn_pd (contDiffOn_pd hg b) le_rfl a
    exact (h1.abs.add (continuousOn_finsetSum _ fun a _ => (h2 a).abs)).add
      (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => (h3 a b).abs)
  obtain ⟨K, hK⟩ := isCompact_annR.exists_bound_of_continuousOn (hc.mono annR_subset)
  have hh : ∀ x ∈ annR, h x ≤ K := fun x hx => (le_abs_self _).trans (by simpa using hK x hx)
  have hh0 : ∀ x, 0 ≤ h x := fun x => by simp only [h]; positivity
  refine ⟨K, le_trans (hh0 _) (hh (EuclideanSpace.single 0 1) ⟨by simp, by simp⟩),
    fun x hx => ?_⟩
  have hx := hh x hx
  have s1 : ∀ a, |pd a g x| ≤ ∑ a, |pd a g x| := fun a =>
    Finset.single_le_sum (f := fun a => |pd a g x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have s2 : ∀ a b, |pd a (pd b g) x| ≤ ∑ a, ∑ b, |pd a (pd b g) x| := fun a b =>
    (Finset.single_le_sum (f := fun b => |pd a (pd b g) x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum
        (f := fun a => ∑ b, |pd a (pd b g) x|) (fun _ _ => Finset.sum_nonneg fun _ _ =>
          abs_nonneg _) (Finset.mem_univ a))
  have n1 : 0 ≤ ∑ a, |pd a g x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n2 : 0 ≤ ∑ a, ∑ b, |pd a (pd b g) x| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [h] at hx
  exact ⟨by linarith, fun a => by linarith [s1 a, abs_nonneg (g x)],
    fun a b => by linarith [s2 a b, abs_nonneg (g x)]⟩

/-- Bounds for the plate cone on `{1 ≤ |x| ≤ 9}`. -/
theorem nlcone_bounds (C : NLCone) : ∃ K, 0 ≤ K ∧ ∀ α, ∀ x ∈ annR,
    |C.y α x| ≤ K ∧ (∀ a, |pd a (C.y α) x| ≤ K) ∧ (∀ a b, |pd a (pd b (C.y α)) x| ≤ K) := by
  choose K hK0 hK using fun α => annR_bounds (C.y_smooth α)
  refine ⟨∑ α, K α, Finset.sum_nonneg fun α _ => hK0 α, fun α x hx => ?_⟩
  have hle : K α ≤ ∑ α, K α :=
    Finset.single_le_sum (f := K) (fun α _ => hK0 α) (Finset.mem_univ α)
  obtain ⟨h1, h2, h3⟩ := hK α x hx
  exact ⟨h1.trans hle, fun a => (h2 a).trans hle, fun a b => (h3 a b).trans hle⟩

/-! ### Admissible maps -/

/-- Admissible maps for the plate problem: `C²`, equal to `y_c` on `{|x| ≥ 1}`. -/
structure AdmissibleN (C : NLCone) (u : Fin 3 → E2 → ℝ) : Prop where
  u_smooth : ∀ α, ContDiff ℝ 2 (u α)
  u_eq : ∀ α, ∀ x : E2, 1 ≤ ‖x‖ → u α x = C.y α x

theorem admN_eventually {C : NLCone} {u : Fin 3 → E2 → ℝ} (h : AdmissibleN C u) {x : E2}
    (hx : 1 < ‖x‖) (α : Fin 3) : u α =ᶠ[𝓝 x] C.y α := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (Set.mem_ofPred.2 hx)] with y hy
  exact h.u_eq α y hy.le

/-- Uniform bounds for admissible maps on `{1 ≤ |x| ≤ 9}`. -/
theorem admN_bounds (C : NLCone) : ∃ K, 0 ≤ K ∧ ∀ {u : Fin 3 → E2 → ℝ}, AdmissibleN C u →
    ∀ α, ∀ x ∈ annR, |u α x| ≤ K ∧ (∀ a, |pd a (u α) x| ≤ K) ∧
      (∀ a b, |pd a (pd b (u α)) x| ≤ K) := by
  obtain ⟨K, hK0, hK⟩ := nlcone_bounds C
  refine ⟨K, hK0, fun {u} h α x hx => ?_⟩
  have hout : ∀ y : E2, 1 < ‖y‖ → ‖y‖ ≤ 9 → |u α y| ≤ K ∧ (∀ a, |pd a (u α) y| ≤ K) ∧
      (∀ a b, |pd a (pd b (u α)) y| ≤ K) := fun y hy1 hy9 => by
    have hf := admN_eventually h hy1 α
    obtain ⟨k1, k2, k3⟩ := hK α y ⟨hy1.le, hy9⟩
    exact ⟨by rw [hf.eq_of_nhds]; exact k1, fun a => by rw [pd_congr hf]; exact k2 a,
      fun a b => by rw [pd_pd_congr hf]; exact k3 a b⟩
  rcases hx.1.lt_or_eq with h1 | h1
  · exact hout x h1 hx.2
  · have hx1 : ‖x‖ = 1 := h1.symm
    have cf := h.u_smooth α
    exact ⟨bound_on_sphere cf.continuous (fun y a b => (hout y a b).1) hx1,
      fun a => bound_on_sphere (continuous_pd_of_C1 (cf.of_le (by norm_num)) a)
        (fun y h1 h2 => (hout y h1 h2).2.1 a) hx1,
      fun a b => bound_on_sphere (continuous_pd_of_C1 (contDiff_one_pd cf b) a)
        (fun y h1 h2 => (hout y h1 h2).2.2 a b) hx1⟩

/-! ### The extension -/

/-- `U^α = χ₈ u^α`. -/
def extU (u : Fin 3 → E2 → ℝ) : Fin 3 → E2 → ℝ := fun α => extF (u α)

theorem contDiff_extU {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) (α : Fin 3) :
    ContDiff ℝ 2 (extU u α) ∧ HasCompactSupport (extU u α) := contDiff_extF (hu α)

/-- `|DF| ≤ MK + K` and `|D²F| ≤ 3MK + K` on `{|x| ≥ 1}` for `F = χ₈ f`. -/
theorem extF_bounds_gen {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) {K M : ℝ} (hK0 : 0 ≤ K) (hM0 : 0 ≤ M)
    (hM : ∀ a b y, |pd a chi8 y| ≤ M ∧ |pd a (pd b chi8) y| ≤ M)
    (hK : ∀ x ∈ annR, |f x| ≤ K ∧ (∀ a, |pd a f x| ≤ K) ∧ (∀ a b, |pd a (pd b f) x| ≤ K))
    {x : E2} (h1 : 1 ≤ ‖x‖) :
    (∀ a, |pd a (extF f) x| ≤ M * K + K) ∧ ∀ i j, |pd i (pd j (extF f)) x| ≤ 3 * M * K + K := by
  by_cases h9 : ‖x‖ ≤ 9
  · obtain ⟨k1, k2, k3⟩ := hK x ⟨h1, h9⟩
    have c0 := chi8.le_one (x := x)
    have c0' := chi8.nonneg' x
    refine ⟨fun a => ?_, fun i j => ?_⟩
    · rw [show extF f = fun y => chi8 y * f y from rfl,
        pd_mul (chi8.contDiff (n := 1)).differentiable_one (hf.differentiable (by norm_num))]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg c0']
      have e1 := mul_le_mul (hM a a x).1 k1 (abs_nonneg _) hM0
      have e2 := mul_le_mul c0 (k2 a) (abs_nonneg _) zero_le_one
      linarith
    · rw [show extF f = fun y => chi8 y * f y from rfl,
        pd_pd_mul (chi8.contDiff (n := 2)) hf i j x]
      have e1 := mul_le_mul (hM i j x).2 k1 (abs_nonneg _) hM0
      have e2 := mul_le_mul (hM j j x).1 (k2 i) (abs_nonneg _) hM0
      have e3 := mul_le_mul (hM i i x).1 (k2 j) (abs_nonneg _) hM0
      have e4 := mul_le_mul c0 (k3 i j) (abs_nonneg _) zero_le_one
      calc _ ≤ |pd i (pd j chi8) x| * |f x| + |pd j chi8 x| * |pd i f x| +
            (|pd i chi8 x| * |pd j f x| + |chi8 x| * |pd i (pd j f) x|) := by
            rw [← abs_mul, ← abs_mul, ← abs_mul, ← abs_mul]
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
        _ ≤ _ := by rw [abs_of_nonneg c0']; linarith
  · push Not at h9
    refine ⟨fun a => ?_, fun i j => ?_⟩
    · rw [pd_eq_zero_of_eventually (extF_eventually_zero (by linarith)), abs_zero]; positivity
    · rw [pd_pd_eq_zero_of_eventually (extF_eventually_zero (by linarith)), abs_zero]; positivity

/-- Bounds for the extension on `{|x| ≥ 1}`. -/
theorem extU_bounds (C : NLCone) : ∃ P₁ K₂, 0 ≤ P₁ ∧ 0 ≤ K₂ ∧ ∀ {u : Fin 3 → E2 → ℝ},
    AdmissibleN C u → ∀ α, ∀ x : E2, 1 ≤ ‖x‖ →
      (∀ a, |pd a (extU u α) x| ≤ P₁) ∧ ∀ i j, |pd i (pd j (extU u α)) x| ≤ K₂ := by
  obtain ⟨K, hK0, hK⟩ := admN_bounds C
  obtain ⟨M, hM0, hM⟩ := chi8_bounds
  exact ⟨M * K + K, 3 * M * K + K, by positivity, by positivity, fun {u} h α x h1 =>
    extF_bounds_gen (h.u_smooth α) hK0 hM0 hM (hK h α) h1⟩

theorem extU_eventually {u : Fin 3 → E2 → ℝ} {x : E2} (hx : ‖x‖ < 4) (α : Fin 3) :
    extU u α =ᶠ[𝓝 x] u α := extF_eventually hx

/-- `U = y_c` near `x` for `1 < |x| < 4`. -/
theorem extU_eventually_cone {C : NLCone} {u : Fin 3 → E2 → ℝ} (h : AdmissibleN C u) {x : E2}
    (h1 : 1 < ‖x‖) (h4 : ‖x‖ < 4) (α : Fin 3) : extU u α =ᶠ[𝓝 x] C.y α :=
  (extU_eventually h4 α).trans (admN_eventually h h1 α)

/-- `DU ∈ O(2,3)` on `{1 < |x| < 4}`. -/
theorem gradU_extU_mem {C : NLCone} {u : Fin 3 → E2 → ℝ} (h : AdmissibleN C u) {x : E2}
    (h1 : 1 < ‖x‖) (h4 : ‖x‖ < 4) : gradU (extU u) x ∈ O23 := fun a b => by
  have hx0 : x ≠ 0 := fun hx => by rw [hx, norm_zero] at h1; linarith
  simp only [gm, gradU_apply]
  rw [show (∑ α : Fin 3, pd a (extU u α) x * pd b (extU u α) x) =
      ∑ α, pd a (C.y α) x * pd b (C.y α) x from Finset.sum_congr rfl fun α _ => by
    rw [pd_congr (extU_eventually_cone h h1 h4 α), pd_congr (extU_eventually_cone h h1 h4 α)],
    C.isom x hx0 a b]
  rfl

/-- **Bending of the extension**: `‖D²U‖² ≤ ∫_{B₁}|D²u|² + C_ext`. -/
theorem extU_hessSqU (C : NLCone) : ∃ Cext, 0 ≤ Cext ∧ ∀ {u : Fin 3 → E2 → ℝ},
    AdmissibleN C u → ∫ x, hessSqU (extU u) x ≤ (∫ x in ball 0 1, hessSqU u x) + Cext := by
  obtain ⟨P₁, K₂, -, hK0, hK⟩ := extU_bounds C
  refine ⟨3 * (4 * K₂ ^ 2 * (81 * π)), by positivity, fun {u} h => ?_⟩
  have hcont : ∀ (v : E2 → ℝ), ContDiff ℝ 2 v → Continuous (hessSq v) := fun v hv => by
    unfold hessSq
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_pd_of_C1 (contDiff_one_pd hv j) i).pow 2
  have one : ∀ α, ∫ x, hessSq (extU u α) x ≤
      (∫ x in ball 0 1, hessSq (u α) x) + 4 * K₂ ^ 2 * (81 * π) := fun α => by
    obtain ⟨hF, hFc⟩ := contDiff_extU h.u_smooth α
    have hHc : HasCompactSupport (hessSq (extU u α)) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) 9) fun x hx => ?_
      have hx' : 8 < ‖x‖ := by simp at hx; linarith
      simp [hessSq, extU, pd_pd_eq_zero_of_eventually (extF_eventually_zero hx')]
    have hint : Integrable (hessSq (extU u α)) := (hcont _ hF).integrable_of_hasCompactSupport hHc
    rw [← integral_add_compl (measurableSet_ball (x := (0 : E2)) (ε := 1)) hint]
    refine add_le_add (le_of_eq ?_) ?_
    · refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      have hx' : ‖x‖ < 4 := by rw [mem_ball_zero_iff] at hx; linarith
      simp only [hessSq, pd_pd_congr (extU_eventually hx' α)]
    · have hK9 : IntegrableOn (fun _ : E2 => 4 * K₂ ^ 2) (closedBall (0 : E2) 9) :=
        integrableOn_const (by rw [EuclideanSpace.volume_closedBall_fin_two]; finiteness)
      have hpt : ∀ x, x ∈ (ball (0 : E2) 1)ᶜ →
          hessSq (extU u α) x ≤ (closedBall (0 : E2) 9).indicator (fun _ => 4 * K₂ ^ 2) x := by
        intro x hx
        simp only [mem_compl_iff, mem_ball_zero_iff, not_lt] at hx
        by_cases h9 : ‖x‖ ≤ 9
        · rw [indicator_of_mem (by simpa using h9)]
          simp only [hessSq, Fin.sum_univ_two]
          have b : ∀ i j, pd i (pd j (extU u α)) x ^ 2 ≤ K₂ ^ 2 := fun i j =>
            sq_le_sq' (abs_le.1 ((hK h α x hx).2 i j)).1 (abs_le.1 ((hK h α x hx).2 i j)).2
          linarith [b 0 0, b 0 1, b 1 0, b 1 1]
        · push Not at h9
          rw [indicator_of_notMem (by simp; linarith)]
          simp [hessSq, extU,
            pd_pd_eq_zero_of_eventually (extF_eventually_zero (show 8 < ‖x‖ by linarith))]
      calc ∫ x in (ball (0 : E2) 1)ᶜ, hessSq (extU u α) x
          ≤ ∫ x in (ball (0 : E2) 1)ᶜ, (closedBall (0 : E2) 9).indicator
              (fun _ => 4 * K₂ ^ 2) x :=
            setIntegral_mono_on hint.integrableOn
              ((integrable_indicator_iff measurableSet_closedBall).2 hK9).integrableOn
              measurableSet_ball.compl hpt
        _ ≤ ∫ x, (closedBall (0 : E2) 9).indicator (fun _ => 4 * K₂ ^ 2) x :=
            setIntegral_le_integral ((integrable_indicator_iff measurableSet_closedBall).2 hK9)
              (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => by positivity) x)
        _ = 4 * K₂ ^ 2 * (81 * π) := by
            rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
              volume_closedBall_real _ (by norm_num)]; ring
  have hU : ∀ α, Integrable (hessSq (extU u α)) := fun α => by
    obtain ⟨hF, hFc⟩ := contDiff_extU h.u_smooth α
    refine (hcont _ hF).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) 9) fun x hx => ?_
    have hx' : 8 < ‖x‖ := by simp at hx; linarith
    simp [hessSq, extU, pd_pd_eq_zero_of_eventually (extF_eventually_zero hx')]
  have hu : ∀ α, IntegrableOn (hessSq (u α)) (ball (0 : E2) 1) := fun α =>
    ((hcont _ (h.u_smooth α)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E2) 1)).mono_set ball_subset_closedBall
  have e1 : ∫ x, hessSqU (extU u) x = ∑ α, ∫ x, hessSq (extU u α) x :=
    integral_finsetSum _ fun α _ => hU α
  have e2 : ∫ x in ball 0 1, hessSqU u x = ∑ α, ∫ x in ball 0 1, hessSq (u α) x :=
    integral_finsetSum _ fun α _ => hu α
  rw [e1, e2]
  calc ∑ α, ∫ x, hessSq (extU u α) x ≤
        ∑ α : Fin 3, ((∫ x in ball 0 1, hessSq (u α) x) + 4 * K₂ ^ 2 * (81 * π)) :=
        Finset.sum_le_sum fun α _ => one α
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; ring

/-! ### The distance to `O(2,3)` of the extension -/

/-- `d = dist(DU, O(2,3))`. -/
def dU (u : Fin 3 → E2 → ℝ) (x : E2) : ℝ := dO (gradU (extU u) x)

theorem continuous_dU {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) : Continuous (dU u) :=
  continuous_dO.comp (continuous_gradU fun α => (contDiff_extU hu α).1.of_le (by norm_num))

theorem dU_nonneg (u : Fin 3 → E2 → ℝ) (x : E2) : 0 ≤ dU u x := dO_nonneg _

theorem dU_eq_zero {C : NLCone} {u : Fin 3 → E2 → ℝ} (h : AdmissibleN C u) {x : E2}
    (h1 : 1 < ‖x‖) (h4 : ‖x‖ < 4) : dU u x = 0 := dO_eq_zero (gradU_extU_mem h h1 h4)

theorem dU_eq_inner {u : Fin 3 → E2 → ℝ} {x : E2} (hx : ‖x‖ < 4) :
    dU u x = dO (gradU u x) := by
  unfold dU
  congr 1
  ext ι
  simp only [gradU_apply]
  exact pd_congr (extU_eventually hx ι.2) ι.1

/-- `d ≤ C_d` on `{|x| ≥ 1}`. -/
theorem dU_le_out (C : NLCone) : ∃ Cd, 0 ≤ Cd ∧ ∀ {u : Fin 3 → E2 → ℝ}, AdmissibleN C u →
    ∀ x : E2, 1 ≤ ‖x‖ → dU u x ^ 2 ≤ Cd := by
  obtain ⟨P₁, K₂, hP0, -, hK⟩ := extU_bounds C
  refine ⟨2 * (6 * P₁ ^ 2) + 4, by positivity, fun {u} h x hx => ?_⟩
  have hd : dU u x ≤ ‖gradU (extU u) x‖ + √2 := by
    have := infDist_le_dist_of_mem (x := gradU (extU u) x) R0_mem
    rw [dist_eq_norm] at this
    have h2 := norm_sub_le (gradU (extU u) x) R0
    rw [norm_of_mem R0_mem] at h2
    unfold dU dO; linarith [norm_sub_rev (gradU (extU u) x) R0]
  have hn : ‖gradU (extU u) x‖ ^ 2 ≤ 6 * P₁ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ ι : Idx, ‖gradU (extU u) x ι‖ ^ 2 ≤ ∑ _ι : Idx, P₁ ^ 2 :=
          Finset.sum_le_sum fun ι _ => by
            rw [Real.norm_eq_abs, sq_abs, gradU_apply]
            exact sq_le_sq' (abs_le.1 ((hK h ι.2 x hx).1 ι.1)).1
              (abs_le.1 ((hK h ι.2 x hx).1 ι.1)).2
      _ = 6 * P₁ ^ 2 := by simp
  have h0 := dU_nonneg u x
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (‖gradU (extU u) x‖ - √2), norm_nonneg (gradU (extU u) x)]

/-- `χ₂ = 1` on `B̄_{3/2}`, `0` off `B₂`. -/
def chi2 : ContDiffBump (0 : E2) := ⟨3 / 2, 2, by norm_num, by norm_num⟩

/-- `D₂ = (χ₂ d)²`, the localized squared distance. -/
def D2 (u : Fin 3 → E2 → ℝ) (x : E2) : ℝ := (chi2 x * dU u x) ^ 2

theorem isCc_D2 {u : Fin 3 → E2 → ℝ} (hu : ∀ α, ContDiff ℝ 2 (u α)) : IsCc (D2 u) :=
  ⟨(chi2.continuous.mul (continuous_dU hu)).pow 2,
    (chi2.hasCompactSupport.mul_right (f' := dU u)).comp_left (g := fun r : ℝ => r ^ 2)
      (by norm_num)⟩

theorem D2_nonneg (u : Fin 3 → E2 → ℝ) (x : E2) : 0 ≤ D2 u x := sq_nonneg _

/-- `χ₂ d` vanishes on `{|x| ≥ 1}`. -/
theorem chi2_dU_eq_zero {C : NLCone} {u : Fin 3 → E2 → ℝ} (h : AdmissibleN C u) {x : E2}
    (hx : 1 ≤ ‖x‖) : chi2 x * dU u x = 0 := by
  have hout : ∀ y : E2, 1 < ‖y‖ → ‖y‖ ≤ 9 → |chi2 y * dU u y| ≤ 0 := fun y h1 h9 => by
    by_cases h2 : ‖y‖ < 2
    · rw [dU_eq_zero h h1 (by linarith)]; simp
    · push Not at h2
      rw [chi2.zero_of_le_dist (by rw [dist_zero_right]; exact h2)]; simp
  rcases hx.lt_or_eq with h1 | h1
  · by_cases h9 : ‖x‖ ≤ 9
    · exact abs_nonpos_iff.1 (hout x h1 h9)
    · push Not at h9
      rw [chi2.zero_of_le_dist (by rw [dist_zero_right]; change (2 : ℝ) ≤ ‖x‖; linarith)]; simp
  · exact abs_nonpos_iff.1 (bound_on_sphere (chi2.continuous.mul (continuous_dU h.u_smooth))
      hout h1.symm)

theorem D2_le_indicator {C : NLCone} {u : Fin 3 → E2 → ℝ} (h : AdmissibleN C u) (x : E2) :
    D2 u x ≤ (ball (0 : E2) 1).indicator (fun y => dO (gradU u y) ^ 2) x := by
  by_cases hx : x ∈ ball (0 : E2) 1
  · rw [indicator_of_mem hx]
    have hx1 : ‖x‖ < 1 := by simpa using hx
    rw [D2, ← dU_eq_inner (by linarith), mul_pow]
    have := chi2.nonneg' x
    have := chi2.le_one (x := x)
    have : chi2 x ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (dU u x)]
  · rw [indicator_of_notMem hx, D2, chi2_dU_eq_zero h (by simpa using hx)]; simp

theorem integral_D2_le {C : NLCone} {u : Fin 3 → E2 → ℝ} (h : AdmissibleN C u) :
    ∫ x, D2 u x ≤ ∫ x in ball 0 1, dO (gradU u x) ^ 2 := by
  have hc : Continuous fun y => dO (gradU u y) ^ 2 :=
    (continuous_dO.comp (continuous_gradU fun α => (h.u_smooth α).of_le (by norm_num))).pow 2
  have hi : IntegrableOn (fun y => dO (gradU u y) ^ 2) (ball (0 : E2) 1) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
      ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball]
  exact integral_mono (isCc_D2 h.u_smooth).integrable
    ((integrable_indicator_iff measurableSet_ball).2 hi) (D2_le_indicator h)

/-- `d² ≤ D₂ + C_d 1_{|y| ≥ 4}`. -/
theorem dU_sq_le {C : NLCone} {Cd : ℝ} {u : Fin 3 → E2 → ℝ} (h : AdmissibleN C u)
    (hCd : ∀ x : E2, 1 ≤ ‖x‖ → dU u x ^ 2 ≤ Cd) (x : E2) :
    dU u x ^ 2 ≤ D2 u x + Cd * {y : E2 | 4 ≤ ‖y‖}.indicator 1 x := by
  have hD := D2_nonneg u x
  by_cases h4 : 4 ≤ ‖x‖
  · rw [indicator_of_mem (show x ∈ {y : E2 | 4 ≤ ‖y‖} from h4), Pi.one_apply, mul_one]
    linarith [hCd x (by linarith)]
  · push Not at h4
    rw [indicator_of_notMem (show x ∉ {y : E2 | 4 ≤ ‖y‖} from fun h' => by
      simp only [mem_ofPred_eq] at h'; linarith), mul_zero, add_zero]
    by_cases h1 : 1 < ‖x‖
    · rw [dU_eq_zero h h1 h4]; simpa using hD
    · push Not at h1
      rw [D2, chi2.one_of_mem_closedBall (by
          rw [mem_closedBall, dist_zero_right]; change ‖x‖ ≤ 3 / 2; linarith),
        one_mul]

/-- The plate energy `E_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h²|D²u|²`. -/
def energyN (h : ℝ) (u : Fin 3 → E2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball (0 : E2) 1, ENNReal.ofReal (dO (gradU u x) ^ 2 + h ^ 2 * hessSqU u x)


end ClampedCone
