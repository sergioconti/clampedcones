/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Lobe.NonNeutralFvK
/-!
# Non-neutral loops (generic form of [CC] Lemma 5.2, Step 2)

For a `C¹`, `2π`-periodic loop `γ` in a finite-dimensional inner product space whose velocity
`V` is not identically zero, and such that two passages through the same point have the same
velocity outside a countable set of parameters, some `b ∈ C^∞_c` has a nonzero line integral:
otherwise testing with `b_n = ψ_n v`, `ψ_n → 1_{γ(I)}`, gives `∫ 1_{γ(I)}(γ) v·γ' = 0`, while the
integrand is `≥ 0` a.e. and `≥ |v|²/2` on a short arc `I` with `v = γ'(θ₀) ≠ 0`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace ClampedCone

/-- A zero at which the derivative is injective is isolated. -/
theorem isolated_zero_inj {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : X → Y} {L : X →L[ℝ] Y} {x₀ : X} (hF : HasFDerivAt F L x₀) (h0 : F x₀ = 0)
    (hL : Function.Injective L) : ∃ U ∈ 𝓝 x₀, ∀ y ∈ U, F y = 0 → y = x₀ := by
  obtain ⟨K, hK⟩ := L.antilipschitz_of_injective_of_isClosed_range hL
    (LinearMap.range (L : X →ₗ[ℝ] Y)).isClosed_of_finiteDimensional
  set c : ℝ := 1 / ((K : ℝ) + 1)
  have hc : 0 < c := by positivity
  have hLc : ∀ h, c * ‖h‖ ≤ ‖L h‖ := fun h => by
    have h1 := hK.le_mul_dist h 0
    simp only [dist_zero_right, map_zero] at h1
    have h2 : ‖h‖ ≤ ((K : ℝ) + 1) * ‖L h‖ :=
      h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    simp only [c]; rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
  have ho := hF.isLittleO.def (half_pos hc)
  refine ⟨_, ho, fun y hy hFy => ?_⟩
  simp only [mem_ofPred_eq, hFy, h0, sub_zero, zero_sub, norm_neg] at hy
  have := hLc (y - x₀)
  have hn : ‖y - x₀‖ = 0 := by nlinarith [norm_nonneg (y - x₀)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hn)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Smooth approximations of `1_K`: `= 1` on `K`, `= 0` at distance `≥ 1/(n+1)`. -/
theorem exists_cut {K : Set E} (hK : IsCompact K) (n : ℕ) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ x, |ψ x| ≤ 1) ∧
      (∀ x ∈ K, ψ x = 1) ∧ (∀ x, (∀ z ∈ K, 1 / ((n : ℝ) + 1) ≤ dist x z) → ψ x = 0) := by
  obtain ⟨ψ, hψ, hr, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := 1 / ((n : ℝ) + 1)) (E := K)) hK.isClosed
    (self_subset_thickening (by positivity) K)
  refine ⟨ψ, hψ, ?_, fun x => ?_, fun x hx => (h1 x).1 hx, fun x hx => ?_⟩
  · refine (hK.cthickening (r := 1 / ((n : ℝ) + 1))).of_isClosed_subset isClosed_closure ?_
    unfold tsupport; rw [hs]; exact closure_thickening_subset_cthickening _ _
  · have := hr (mem_range_self x)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · by_contra hne
    have : x ∈ Function.support ψ := hne
    rw [hs, mem_thickening_iff] at this
    obtain ⟨z, hz, hd⟩ := this
    exact absurd (hx z hz) (not_le.2 hd)

/-- **Non-neutral loops**. -/
theorem nonNeutral_of_loop {γ V : ℝ → E} (hγ : ∀ θ, HasDerivAt γ (V θ) θ) (hV : Continuous V)
    (hγp : Function.Periodic γ (2 * π)) (hVp : Function.Periodic V (2 * π)) {θ₀ : ℝ}
    (hθ₀ : V θ₀ ≠ 0)
    (hexc : {θ | ∃ θ', γ θ' = γ θ ∧ V θ ≠ 0 ∧ V θ' ≠ 0 ∧ V θ' ≠ V θ}.Countable) :
    ∃ b : E → E, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ lineIntegral b γ ≠ 0 := by
  by_contra hN
  have hzero : ∀ b : E → E, ContDiff ℝ ∞ b → HasCompactSupport b → lineIntegral b γ = 0 :=
    fun b hb hbc => by by_contra h; exact hN ⟨b, hb, hbc, h⟩
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun θ => (hγ θ).continuousAt
  set v := V θ₀
  set c := ‖v‖ ^ 2 / 2
  have hc : 0 < c := by have := norm_pos_iff.2 hθ₀; positivity
  have hiv : Continuous fun θ => ⟪v, V θ⟫ := continuous_const.inner hV
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ θ, dist θ θ₀ < ε → c < ⟪v, V θ⟫ := by
    have h1 : c < ⟪v, V θ₀⟫ := by
      rw [real_inner_self_eq_norm_sq]; simp only [c]
      have := pow_pos (norm_pos_iff.2 hθ₀) 2; linarith
    exact Metric.eventually_nhds_iff.1 (hiv.continuousAt.eventually (lt_mem_nhds h1))
  set δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  set I := Icc (θ₀ - δ) (θ₀ + δ)
  have hIV : ∀ θ ∈ I, c ≤ ⟪v, V θ⟫ := fun θ hθ => by
    refine (hεV θ ?_).le
    rw [Real.dist_eq, abs_lt]
    have := min_le_left (ε / 2) 1
    constructor <;> linarith [hθ.1, hθ.2]
  set K := γ '' I
  have hK : IsCompact K := isCompact_Icc.image hγc
  choose ψ hψ using exists_cut hK
  set f : ℝ → ℝ := fun θ => K.indicator 1 (γ θ) * ⟪v, V θ⟫
  set a := θ₀ - π
  have hab : a ≤ a + 2 * π := by linarith [pi_pos]
  have hfm : Measurable f :=
    ((measurable_const.indicator hK.measurableSet).comp hγc.measurable).mul hiv.measurable
  -- (1) the integral of `f` is positive
  have hpos : 0 < ∫ θ in a..a + 2 * π, f θ := by
    have hae : ∀ᵐ θ ∂volume, I.indicator (fun _ => c) θ ≤ f θ := by
      have hnull := hexc.measure_zero (volume : Measure ℝ)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with θ hθ
      by_cases hθI : θ ∈ I
      · rw [indicator_of_mem hθI]
        have h1 : K.indicator (1 : E → ℝ) (γ θ) = 1 := indicator_of_mem (mem_image_of_mem γ hθI) _
        simp only [f]; rw [h1, one_mul]
        exact hIV θ hθI
      · rw [indicator_of_notMem hθI]
        simp only [f]
        by_cases hK' : γ θ ∈ K
        · rw [indicator_of_mem hK', Pi.one_apply, one_mul]
          obtain ⟨θ'', hθ'', hγ''⟩ := hK'
          by_cases hV0 : V θ = 0
          · rw [hV0, inner_zero_right]
          · have hc'' := hIV θ'' hθ''
            have hV'' : V θ'' ≠ 0 := fun h => by
              rw [h, inner_zero_right] at hc''; linarith
            have heq : V θ'' = V θ := by
              by_contra hne
              exact hθ ⟨θ'', hγ'', hV0, hV'', hne⟩
            rw [← heq]; linarith
        · rw [indicator_of_notMem hK', zero_mul]
    have hfi : IntervalIntegrable f volume a (a + 2 * π) := by
      refine (hiv.intervalIntegrable a (a + 2 * π)).mono_fun hfm.aestronglyMeasurable ?_
      refine Eventually.of_forall fun θ => ?_
      simp only [f, Real.norm_eq_abs, abs_mul]
      by_cases h : γ θ ∈ K <;> simp [h]
    have hIi : IntervalIntegrable (I.indicator fun _ => c) volume a (a + 2 * π) :=
      (intervalIntegrable_const (c := c)).mono_fun
        (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
        (Eventually.of_forall fun θ => by
          by_cases h : θ ∈ I <;> simp [h, abs_of_pos hc, hc.le])
    have hmono := intervalIntegral.integral_mono_ae hab hIi hfi hae
    have hIsub : I ⊆ Ioc a (a + 2 * π) := fun θ hθ => by
      have := min_le_right (ε / 2) 1
      simp only [a]; constructor <;> linarith [hθ.1, hθ.2, pi_gt_three]
    have hval : ∫ θ in a..a + 2 * π, I.indicator (fun _ => c) θ = c * (2 * δ) := by
      rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Icc,
        inter_eq_right.2 hIsub, setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
      rw [max_eq_left (by linarith)]; ring
    rw [hval] at hmono
    have : 0 < c * (2 * δ) := by positivity
    linarith
  -- (2) the integral of `f` vanishes
  have hzf : ∫ θ in a..a + 2 * π, f θ = 0 := by
    set F : ℕ → ℝ → ℝ := fun n θ => ψ n (γ θ) * ⟪v, V θ⟫
    have hFn : ∀ n, ∫ θ in a..a + 2 * π, F n θ = 0 := fun n => by
      obtain ⟨hs, hcs, -, -, -⟩ := hψ n
      have hb := hzero (fun p => ψ n p • v) (hs.smul contDiff_const) hcs.smul_right
      have hper : Function.Periodic (F n) (2 * π) := fun θ => by
        simp only [F]; rw [hγp θ, hVp θ]
      unfold lineIntegral at hb
      have e : (fun θ => ⟪ψ n (γ θ) • v, deriv γ θ⟫) = F n := by
        funext θ
        rw [(hγ θ).deriv, real_inner_smul_left]
      rw [e] at hb
      rw [hper.intervalIntegral_add_eq a 0, zero_add]
      exact hb
    have hlim : Tendsto (fun n => ∫ θ in a..a + 2 * π, F n θ) atTop
        (𝓝 (∫ θ in a..a + 2 * π, f θ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun θ => |⟪v, V θ⟫|) (Eventually.of_forall fun n => ?_)
        (Eventually.of_forall fun n => Eventually.of_forall fun θ _ => ?_)
        (hiv.abs.intervalIntegrable _ _) (Eventually.of_forall fun θ _ => ?_)
      · exact (((hψ n).1.continuous.comp hγc).mul hiv).aestronglyMeasurable
      · simp only [F, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) ((hψ n).2.2.1 _)
      · simp only [F, f]
        refine Tendsto.mul_const _ ?_
        by_cases hθ : γ θ ∈ K
        · rw [indicator_of_mem hθ]
          exact tendsto_const_nhds.congr fun n => ((hψ n).2.2.2.1 _ hθ).symm
        · rw [indicator_of_notMem hθ]
          rcases K.eq_empty_or_nonempty with hKe | hKne
          · refine tendsto_const_nhds.congr fun n => ?_
            exact ((hψ n).2.2.2.2 _ (by simp [hKe])).symm
          obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne
            (continuous_const.dist continuous_id).continuousOn (f := fun z => dist (γ θ) z)
          have hd : 0 < dist (γ θ) z₀ := dist_pos.2 fun h => hθ (h ▸ hz₀)
          have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < dist (γ θ) z₀ :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hd)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with n hn
          exact ((hψ n).2.2.2.2 _ fun z hz => hn.le.trans (hmin hz)).symm
    exact tendsto_nhds_unique hlim (by simp only [hFn]; exact tendsto_const_nhds)
  linarith

end ClampedCone
