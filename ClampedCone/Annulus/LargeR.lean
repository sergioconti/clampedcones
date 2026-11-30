/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Extension
import ClampedCone.Lobe.FvKLoop
import ClampedCone.Smooth.Common
/-!
# Bending energy next to the clamped circle ([CC] Appendix A, "large R")

If the gradient of a plate cone `y_c` is not constant on the unit circle, then every
admissible map `u` (`u = y_c` on `{|x| ≥ 1}`) has bending energy bounded below on every ring
`{1 - ρ < |x| < 1}`, uniformly in `u` (`ring_bending_pos`).

The argument. Fix a component `f = ∂ᵢu^α` with `∂ᵢy_c^α(x₁) ≠ ∂ᵢy_c^α(x₂)`. On the unit circle
`f = ∂ᵢy_c^α` (`u = y_c` outside `B₁`), and `ψ(θ) := ∂ᵢy_c^α(e^{iθ})` is continuous. Hence
there are two arcs `I₁, I₂ ⊂ (-π, π)` of length `δ` with `|ψ(θ₁) - ψ(θ₂)| ≥ η/2` for
`θₖ ∈ Iₖ`. With `S = (1-ρ, 1)`, `H = ε + |D²u|²/ε ≥ 2|D²u|`, and the fundamental theorem of
calculus along the rays `s ↦ s e^{iθₖ}`, `s ∈ (r, 1)`, and along the arc `θ ↦ r e^{iθ}`
(`ofReal_abs_sub_le_curve`),
`η/2 ≤ A(θ₁) + A(θ₂) + B(r)`, `A(θ) = ∫_S H(s e^{iθ}) ds`, `B(r) = ∫_{-π}^{π} H(r e^{iθ}) dθ`.
Averaging over `r ∈ S`, `θ₁ ∈ I₁`, `θ₂ ∈ I₂` gives `η ρ δ² / 2 ≤ (2ρδ + δ²) T`, with
`T = ∫_S ∫_{-π}^{π} H(r e^{iθ}) dθ dr ≤ 2 ∫_{ring} H` in polar coordinates (`r ≥ 1/2`). Since
`∫_{ring} H ≤ ε |B₁| + ε⁻¹ ∫_{ring} |D²u|²`, a suitable choice of `ε` gives the bound.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

namespace LargeR

/-! ### One-dimensional tools -/

/-- The fundamental theorem of calculus as a bound by a lower integral. -/
theorem ofReal_abs_sub_le {φ φ' h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t, HasDerivAt φ (φ' t) t) (hc : Continuous φ') (hh : Continuous h)
    (hle : ∀ t, |φ' t| ≤ h t) :
    ENNReal.ofReal |φ b - φ a| ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (h t) := by
  have h1 : ∫ t in a..b, φ' t = φ b - φ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable a b)
  have h2 : |φ b - φ a| ≤ ∫ t in a..b, h t := by
    rw [← h1]
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    exact intervalIntegral.integral_mono_on hab (hc.abs.intervalIntegrable a b)
      (hh.intervalIntegrable a b) fun t _ => hle t
  rw [intervalIntegral.integral_of_le hab] at h2
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hh.integrableOn_Ioc
    (ae_of_all _ fun t => (abs_nonneg _).trans (hle t))]
  exact ENNReal.ofReal_le_ofReal h2

/-- `|a| ≤ (ε + a²/ε)/2`. -/
theorem abs_le_amgm {ε : ℝ} (hε : 0 < ε) (a : ℝ) : |a| ≤ (ε + a ^ 2 / ε) / 2 := by
  have h : (ε - |a|) ^ 2 / ε = ε + a ^ 2 / ε - 2 * |a| := by
    field_simp; rw [← sq_abs a]; ring
  have : 0 ≤ (ε - |a|) ^ 2 / ε := by positivity
  linarith

/-- A directional derivative bounded by the partial derivatives. -/
theorem abs_fderiv_apply_le {f : E2 → ℝ} {x v : E2} {H : ℝ} (h0 : |pd 0 f x| ≤ H / 2)
    (h1 : |pd 1 f x| ≤ H / 2) (hv0 : |v 0| ≤ 1) (hv1 : |v 1| ≤ 1) : |fderiv ℝ f x v| ≤ H := by
  have hz : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have he : fderiv ℝ f x v = v 0 * pd 0 f x + v 1 * pd 1 f x := by
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]; rfl
  rw [he]
  have a0 : |v 0 * pd 0 f x| ≤ H / 2 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hv0).trans h0
  have a1 : |v 1 * pd 1 f x| ≤ H / 2 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hv1).trans h1
  linarith [abs_add_le (v 0 * pd 0 f x) (v 1 * pd 1 f x)]

/-- The fundamental theorem of calculus along a curve whose velocity has components bounded
by `1`. -/
theorem ofReal_abs_sub_le_curve {f : E2 → ℝ} (hf : ContDiff ℝ 1 f) {H : E2 → ℝ}
    (hH : Continuous H) (hfH : ∀ x j, |pd j f x| ≤ H x / 2) {γ γ' : ℝ → E2}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ') (hb : ∀ t j, |γ' t j| ≤ 1)
    {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal |f (γ b) - f (γ a)| ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (H (γ t)) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  refine ofReal_abs_sub_le (φ := fun t => f (γ t))
    (φ' := fun t => fderiv ℝ f (γ t) (γ' t)) hab (fun t => ?_)
    (((hf.continuous_fderiv one_ne_zero).comp hγc).clm_apply hγ') (hH.comp hγc)
    (fun t => abs_fderiv_apply_le (hfH _ 0) (hfH _ 1) (hb t 0) (hb t 1))
  exact ((hf.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)

/-- Averaging: if `m ≤ f + c` on `I` and `∫_I f ≤ F`, then `m |I| ≤ F + c |I|`. -/
theorem avg_step {I : Set ℝ} (hI : MeasurableSet I) {f : ℝ → ℝ≥0∞} {m c F : ℝ≥0∞}
    (h : ∀ t ∈ I, m ≤ f t + c) (hF : ∫⁻ t in I, f t ≤ F) :
    m * volume I ≤ F + c * volume I := by
  calc m * volume I = ∫⁻ t in I, m := (setLIntegral_const I m).symm
    _ ≤ ∫⁻ t in I, (f t + c) := setLIntegral_mono' hI h
    _ = (∫⁻ t in I, f t) + c * volume I := by
        rw [lintegral_add_right' _ aemeasurable_const, setLIntegral_const]
    _ ≤ F + c * volume I := by gcongr

/-! ### The circle -/

/-- If `ψ(θ) = g(e^{iθ})` is continuous and `g` is not constant on the unit circle, then `ψ`
is not constant on `(-π, π)`. -/
theorem exists_ne_Ioo {ψ : ℝ → ℝ} (hψ : Continuous ψ) {g : E2 → ℝ}
    (hg : ∀ θ, ψ θ = g (circ θ)) {x₁ x₂ : E2} (h₁ : ‖x₁‖ = 1) (h₂ : ‖x₂‖ = 1)
    (hne : g x₁ ≠ g x₂) : ∃ a ∈ Ioo (-π) π, ∃ b ∈ Ioo (-π) π, ψ a ≠ ψ b := by
  by_contra! h
  have hc : Icc (-π) π ⊆ {θ | ψ θ = ψ 0} := by
    have hsub : Ioo (-π) π ⊆ {θ | ψ θ = ψ 0} := fun θ hθ =>
      h θ hθ 0 ⟨by linarith [pi_pos], pi_pos⟩
    have := closure_minimal hsub (isClosed_eq hψ continuous_const)
    rwa [closure_Ioo (by linarith [pi_pos] : -π ≠ π)] at this
  have hx : ∀ x : E2, ‖x‖ = 1 → g x = ψ 0 := fun x hx => by
    have e := ClampedConeSmooth.eq_er_of_norm_eq_one hx
    rw [ClampedConeSmooth.er_eq] at e
    have e' : x = circ (ClampedConeSmooth.toC x).arg := e
    rw [e', ← hg]
    exact hc ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  exact hne ((hx x₁ h₁).trans (hx x₂ h₂).symm)

/-- A short arc `[a, a + δ] ⊂ (-π, π)` on which `ψ` stays `η`-close to `ψ(a)`. -/
theorem exists_arc {ψ : ℝ → ℝ} (hψ : Continuous ψ) {a : ℝ} (ha : a ∈ Ioo (-π) π) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ δ' ≤ δ, ∀ θ ∈ Icc a (a + δ'), θ ∈ Ioo (-π) π ∧
      |ψ θ - ψ a| < η := by
  obtain ⟨d, hd, hdψ⟩ := Metric.continuousAt_iff.1 hψ.continuousAt η hη
  refine ⟨min (d / 2) ((π - a) / 2), lt_min (by linarith) (by linarith [ha.2]),
    fun δ' hδ' θ hθ => ?_⟩
  have h1 := (hδ'.trans (min_le_left _ _))
  have h2 := (hδ'.trans (min_le_right _ _))
  refine ⟨⟨by linarith [ha.1, hθ.1], by linarith [hθ.2, ha.2]⟩, ?_⟩
  have := hdψ (x := θ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2])
  rwa [Real.dist_eq] at this

/-! ### Polar coordinates on the ring -/

/-- `∫_{1-ρ}^{1} ∫_{-π}^{π} F(r e^{iθ}) dθ dr ≤ 2 ∫_{1-ρ < |x| < 1} F` for `ρ ≤ 1/2`. -/
theorem lintegral_polar_le {F : E2 → ℝ≥0∞} {ρ : ℝ} (hρ : ρ ≤ 1 / 2) :
    ∫⁻ p in Ioo (1 - ρ) 1 ×ˢ Ioo (-π) π, F (p.1 • circ p.2) ≤
      2 * ∫⁻ x in {x : E2 | 1 - ρ < ‖x‖ ∧ ‖x‖ < 1}, F x := by
  set R : Set E2 := {x : E2 | 1 - ρ < ‖x‖ ∧ ‖x‖ < 1}
  have hR : MeasurableSet R :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  set Φ : E2 → ℝ≥0∞ := R.indicator F
  have e1 : ∫⁻ x in R, F x = ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 * Φ (p.1 • circ p.2) := by
    rw [← lintegral_indicator hR,
      ← e2prod_mp.symm.lintegral_comp_emb e2prod.symm.measurableEmbedding,
      ← lintegral_comp_polarCoord_symm]
    simp only [e2prod_symm_polar, smul_eq_mul, Φ]
  have hsub : Ioo (1 - ρ) 1 ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨mem_Ioi.2 (by linarith [hr.1]), hθ⟩
  rw [e1, ← lintegral_const_mul' _ _ (by simp)]
  refine (setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) ?_).trans
    (lintegral_mono_set hsub)
  rintro ⟨r, θ⟩ ⟨hr, -⟩
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hmem : r • circ θ ∈ R := by
    change 1 - ρ < ‖r • circ θ‖ ∧ ‖r • circ θ‖ < 1
    rw [norm_smul_circ hr0]; exact hr
  simp only [Φ, indicator_of_mem hmem]
  have h2 : (1 : ℝ≥0∞) ≤ 2 * ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.one_le_ofReal.2 (by linarith [hr.1])
  calc F (r • circ θ) = 1 * F (r • circ θ) := (one_mul _).symm
    _ ≤ 2 * ENNReal.ofReal r * F (r • circ θ) := by gcongr
    _ = _ := by rw [mul_assoc]

end LargeR

open LargeR

/-- **Bending energy next to the clamped circle** ([CC] Appendix A, "large R"): if `∇y_c` takes
two different values on the unit circle, then for every `ρ ∈ (0, 1/2]` the bending energy of
any admissible `u` on the ring `{1 - ρ < |x| < 1}` is bounded below by a constant `c > 0`
independent of `u`. -/
theorem ring_bending_pos (C : NLCone) {x₁ x₂ : E2} (h₁ : ‖x₁‖ = 1) (h₂ : ‖x₂‖ = 1)
    (hne : gradU C.y x₁ ≠ gradU C.y x₂) :
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → ∃ c > 0, ∀ u : Fin 3 → E2 → ℝ, AdmissibleN C u →
      c ≤ ∫ x in {x : E2 | 1 - ρ < ‖x‖ ∧ ‖x‖ < 1}, hessSqU u x := by
  intro ρ hρ hρ2
  -- a component of `∇y_c` which differs at `x₁` and `x₂`
  obtain ⟨⟨i, α⟩, hι⟩ : ∃ ι : Idx, pd ι.1 (C.y ι.2) x₁ ≠ pd ι.1 (C.y ι.2) x₂ := by
    by_contra! h
    exact hne (by ext ι; exact h ι)
  set g : E2 → ℝ := pd i (C.y α)
  set ψ : ℝ → ℝ := fun θ => g (circ θ)
  have hψ : Continuous ψ :=
    (continuousOn_pd (C.y_smooth α) (by norm_num) i).comp_continuous continuous_circ'
      fun θ => circ_ne_zero θ
  obtain ⟨a, ha, b, hb, hab⟩ := exists_ne_Ioo hψ (fun θ => rfl) h₁ h₂ hι
  set η := |ψ a - ψ b|
  have hη : 0 < η := abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨δa, hδa, hIa⟩ := exists_arc hψ ha (show 0 < η / 4 by positivity)
  obtain ⟨δb, hδb, hIb⟩ := exists_arc hψ hb (show 0 < η / 4 by positivity)
  set δ := min δa δb
  have hδ : 0 < δ := lt_min hδa hδb
  set I₁ := Icc a (a + δ)
  set I₂ := Icc b (b + δ)
  have hI₁ := hIa δ (min_le_left _ _)
  have hI₂ := hIb δ (min_le_right _ _)
  -- the constants
  set S : Set ℝ := Ioo (1 - ρ) 1
  set Θ : Set ℝ := Ioo (-π) π
  set R : Set E2 := {x : E2 | 1 - ρ < ‖x‖ ∧ ‖x‖ < 1}
  set V : ℝ := (volume (ball (0 : E2) 1)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set P : ℝ := η / 2 * ρ * δ ^ 2
  set K : ℝ := 2 * (2 * ρ * δ + δ ^ 2)
  have hP : 0 < P := by positivity
  have hK : 0 < K := by positivity
  set ε : ℝ := P / (2 * K * (V + 1))
  have hε : 0 < ε := by positivity
  refine ⟨ε * P / (2 * K), by positivity, fun u hu => ?_⟩
  -- the bound for a fixed `u`
  set G : E2 → ℝ := hessSqU u
  have hG : Continuous G := continuous_hessSqU hu.u_smooth
  set H : E2 → ℝ := fun x => ε + G x / ε
  have hH : Continuous H := continuous_const.add (hG.div_const ε)
  set f : E2 → ℝ := pd i (u α)
  have hf : ContDiff ℝ 1 f := contDiff_one_pd (hu.u_smooth α) i
  have hfH : ∀ x j, |pd j f x| ≤ H x / 2 := fun x j => by
    refine (abs_le_amgm hε _).trans ?_
    have h1 : pd j f x ^ 2 ≤ hessSq (u α) x := by
      unfold hessSq
      refine (Finset.single_le_sum (f := fun j' => pd j (pd j' (u α)) x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
      exact Finset.single_le_sum (f := fun i' => ∑ j', pd i' (pd j' (u α)) x ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : hessSq (u α) x ≤ G x :=
      Finset.single_le_sum (f := fun α' => hessSq (u α') x)
        (fun _ _ => hessSq_nonneg _ _) (Finset.mem_univ α)
    have : pd j f x ^ 2 / ε ≤ G x / ε := div_le_div_of_nonneg_right (h1.trans h2) hε.le
    simp only [H]; linarith
  -- `f = ψ` on the unit circle
  have hfψ : ∀ θ, f (circ θ) = ψ θ := fun θ => by
    have hd : DifferentiableAt ℝ (C.y α) (circ θ) :=
      ((C.y_smooth α).differentiableOn (by norm_num)).differentiableAt
        (isOpen_compl_singleton.mem_nhds (circ_ne_zero θ))
    simp only [f, ψ, g, pd]
    rw [ClampedConeSmooth.fderiv_eq_of_eqOn_outside (norm_circ θ)
      (((hu.u_smooth α).differentiable (by norm_num)) _) hd (hu.u_eq α)]
  -- the integrand in polar coordinates
  set F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (H (p.1 • circ p.2))
  have hFm : Measurable F := (ENNReal.continuous_ofReal.comp
    (hH.comp (continuous_fst.smul (continuous_circ'.comp continuous_snd)))).measurable
  set A : ℝ → ℝ≥0∞ := fun θ => ∫⁻ s in S, F (s, θ)
  set B : ℝ → ℝ≥0∞ := fun r => ∫⁻ θ in Θ, F (r, θ)
  set T : ℝ≥0∞ := ∫⁻ p in S ×ˢ Θ, F p
  have hTB : ∫⁻ r in S, B r = T := by
    simp only [T, B, Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [lintegral_prod _ hFm.aemeasurable]
  have hTA : ∀ I ⊆ Θ, ∫⁻ θ in I, A θ ≤ T := fun I hI => by
    have : T = ∫⁻ θ in Θ, A θ := by
      simp only [T, A, Measure.volume_eq_prod, ← Measure.prod_restrict]
      rw [lintegral_prod_symm _ hFm.aemeasurable]
    rw [this]; exact lintegral_mono_set hI
  -- the pointwise estimate
  have hray : ∀ θ, ∀ r ∈ S, ENNReal.ofReal |ψ θ - f (r • circ θ)| ≤ A θ := fun θ r hr => by
    have h := ofReal_abs_sub_le_curve hf hH hfH (γ := fun s => s • circ θ)
      (γ' := fun _ => circ θ) (fun s => by simpa using (hasDerivAt_id s).smul_const (circ θ))
      continuous_const (fun _ j => by fin_cases j <;> simp [circ, abs_cos_le_one,
        abs_sin_le_one]) hr.2.le
    simp only [one_smul, hfψ] at h
    exact h.trans (lintegral_mono_set (Ioo_subset_Ioo_left hr.1.le))
  have harc : ∀ r ∈ S, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      ENNReal.ofReal |f (r • circ θ₁) - f (r • circ θ₂)| ≤ B r := fun r hr θ₁ h₁ θ₂ h₂ => by
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have key : ∀ t₁ ∈ Θ, ∀ t₂ ∈ Θ, t₁ ≤ t₂ →
        ENNReal.ofReal |f (r • circ t₂) - f (r • circ t₁)| ≤ B r := fun t₁ k₁ t₂ k₂ ht => by
      refine (ofReal_abs_sub_le_curve hf hH hfH (γ := fun t => r • circ t)
        (fun t => hasDerivAt_r_circ r t) (by fun_prop) (fun t j => ?_) ht).trans
        (lintegral_mono_set (Ioo_subset_Ioo k₁.1.le k₂.2.le))
      have hr1 : r ≤ 1 := hr.2.le
      fin_cases j
      · simp only [ev]
        simp [abs_mul, abs_of_nonneg hr0]
        nlinarith [abs_nonneg (sin t), abs_sin_le_one t]
      · simp only [ev]
        simp [abs_mul, abs_of_nonneg hr0]
        nlinarith [abs_nonneg (cos t), abs_cos_le_one t]
    rcases le_total θ₁ θ₂ with h | h
    · rw [abs_sub_comm]; exact key θ₁ h₁ θ₂ h₂ h
    · exact key θ₂ h₂ θ₁ h₁ h
  have hpt : ∀ θ₁ ∈ I₁, ∀ θ₂ ∈ I₂, ∀ r ∈ S,
      ENNReal.ofReal (η / 2) ≤ B r + (A θ₁ + A θ₂) := fun θ₁ k₁ θ₂ k₂ r hr => by
    obtain ⟨m₁, e₁⟩ := hI₁ θ₁ k₁
    obtain ⟨m₂, e₂⟩ := hI₂ θ₂ k₂
    have hreal : η / 2 ≤ |f (r • circ θ₁) - f (r • circ θ₂)| +
        (|ψ θ₁ - f (r • circ θ₁)| + |ψ θ₂ - f (r • circ θ₂)|) := by
      have t1 : η ≤ |ψ θ₁ - ψ a| + |ψ θ₁ - ψ b| := by
        rw [abs_sub_comm (ψ θ₁) (ψ a)]; exact abs_sub_le _ _ _
      have t2 := abs_sub_le (ψ θ₁) (ψ θ₂) (ψ b)
      have t3 := abs_sub_le (ψ θ₁) (f (r • circ θ₁)) (ψ θ₂)
      have t4 := abs_sub_le (f (r • circ θ₁)) (f (r • circ θ₂)) (ψ θ₂)
      rw [abs_sub_comm (f (r • circ θ₂))] at t4
      linarith
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    refine (ENNReal.ofReal_add_le).trans (add_le_add (harc r hr θ₁ m₁ θ₂ m₂) ?_)
    exact (ENNReal.ofReal_add_le).trans (add_le_add (hray θ₁ r hr) (hray θ₂ r hr))
  -- averaging over `r`, `θ₁`, `θ₂`
  set m : ℝ≥0∞ := ENNReal.ofReal (η / 2)
  set ρ' : ℝ≥0∞ := ENNReal.ofReal ρ
  set δ' : ℝ≥0∞ := ENNReal.ofReal δ
  have vS : volume S = ρ' := by simp only [S, ρ', Real.volume_Ioo]; ring_nf
  have vI₁ : volume I₁ = δ' := by simp only [I₁, δ', Real.volume_Icc]; ring_nf
  have vI₂ : volume I₂ = δ' := by simp only [I₂, δ', Real.volume_Icc]; ring_nf
  have st1 : ∀ θ₁ ∈ I₁, ∀ θ₂ ∈ I₂, m * ρ' ≤ T + (A θ₁ + A θ₂) * ρ' := fun θ₁ k₁ θ₂ k₂ => by
    have := avg_step measurableSet_Ioo (hpt θ₁ k₁ θ₂ k₂) hTB.le
    rwa [vS] at this
  have st2 : ∀ θ₂ ∈ I₂, m * ρ' * δ' ≤ T * ρ' + (T + A θ₂ * ρ') * δ' := fun θ₂ k₂ => by
    have := avg_step (f := fun θ₁ => A θ₁ * ρ') (c := T + A θ₂ * ρ') (F := T * ρ')
      measurableSet_Icc (fun θ₁ k₁ => (st1 θ₁ k₁ θ₂ k₂).trans (le_of_eq (by ring)))
      (by rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          gcongr; exact hTA I₁ fun θ k => (hI₁ θ k).1)
    rwa [vI₁] at this
  have st3 : m * ρ' * δ' * δ' ≤ T * ρ' * δ' + (T * ρ' + T * δ') * δ' := by
    have := avg_step (f := fun θ₂ => A θ₂ * (ρ' * δ')) (c := T * ρ' + T * δ')
      (F := T * ρ' * δ') measurableSet_Icc
      (fun θ₂ k₂ => (st2 θ₂ k₂).trans (le_of_eq (by ring)))
      (by rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top), ← mul_assoc]
          gcongr; exact hTA I₂ fun θ k => (hI₂ θ k).1)
    rwa [vI₂] at this
  -- polar coordinates and the integral of `H` on the ring
  have hRm : MeasurableSet R :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hRB : R ⊆ closedBall (0 : E2) 1 := fun x hx => by
    rw [mem_closedBall_zero_iff]; exact hx.2.le
  have hint : ∀ {Q : E2 → ℝ}, Continuous Q → IntegrableOn Q R := fun hQ =>
    (hQ.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set hRB
  have hTle : T ≤ 2 * ENNReal.ofReal (∫ x in R, H x) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint hH)
      (ae_of_all _ fun x => by simp only [H]; have := hessSqU_nonneg u x; positivity)]
    exact lintegral_polar_le (F := fun x => ENNReal.ofReal (H x)) hρ2
  have hHint : ∫ x in R, H x ≤ ε * V + (∫ x in R, G x) / ε := by
    have e : ∫ x in R, H x = ε * volume.real R + (∫ x in R, G x) / ε := by
      simp only [H]
      rw [integral_add (integrableOn_const (measure_ne_top_of_subset hRB
        (measure_closedBall_lt_top.ne))) ((hint hG).div_const ε), setIntegral_const,
        integral_div, smul_eq_mul, mul_comm]
    have hvR : volume.real R ≤ V := by
      refine ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono fun x hx => ?_)
      rw [mem_ball_zero_iff]; exact hx.2
    rw [e]; gcongr
  -- back to real numbers
  set E := ∫ x in R, G x
  have hE : 0 ≤ E := setIntegral_nonneg hRm fun x _ => hessSqU_nonneg u x
  have hreal : P ≤ K * (ε * V + E / ε) := by
    have h1 : m * ρ' * δ' * δ' ≤ ENNReal.ofReal (K * (ε * V + E / ε)) := by
      refine st3.trans (le_of_eq_of_le (show _ = T * ENNReal.ofReal (2 * ρ * δ + δ ^ 2) by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow
          hδ.le]
        simp only [ρ', δ', ENNReal.ofReal_ofNat]; ring) ?_)
      have hE0 : 0 ≤ ∫ x in R, H x :=
        setIntegral_nonneg hRm fun x _ => by
          simp only [H]; have := hessSqU_nonneg u x; positivity
      calc T * ENNReal.ofReal (2 * ρ * δ + δ ^ 2)
          ≤ 2 * ENNReal.ofReal (∫ x in R, H x) * ENNReal.ofReal (2 * ρ * δ + δ ^ 2) := by
            gcongr
        _ = ENNReal.ofReal (K * ∫ x in R, H x) := by
            simp only [K]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
            simp only [ENNReal.ofReal_ofNat]; ring
        _ ≤ ENNReal.ofReal (K * (ε * V + E / ε)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hHint hK.le)
    have h2 : m * ρ' * δ' * δ' = ENNReal.ofReal P := by
      simp only [m, ρ', δ', P]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      ring_nf
    rw [h2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  -- the choice of `ε`
  have hKεV : K * (ε * V) ≤ P / 2 := by
    have : K * (ε * V) = P / 2 * (V / (V + 1)) := by
      simp only [ε]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h3 : P / 2 ≤ K * (E / ε) := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have : K * (E / ε) * ε = K * E := by field_simp
  nlinarith

end ClampedCone
