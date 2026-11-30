/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Plate.Extension
/-!
# Density argument ([CC] §2.3), part 1: the layer cutoff and rescaling

Helpers for `glue_rescale` (`GlueRescale`).
* `etaL ε`: a smooth cutoff, `= 1` near `B̄_{1+ε}`, `= 0` off `B_{1+2ε}`, with
  `|Dη| ≤ C₁/ε`, `|D²η| ≤ C₂/ε²` on `B̄₂` (`etaL_bounds`).
* the derivatives of the glued map `b + η(a - b)` (`pd_glue_sub`, `pd_pd_glue_sub`).
* rescaling `x ↦ r⁻¹ g(r x)` (`pd_rescale`, `pd_pd_rescale`) and the change of variables
  `∫_{B₁} F(r x) dx = r⁻² ∫_{B_r} F` (`lintegral_ball_comp_smul`).
* volume of an annulus (`volume_ball_diff`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone.Density

/-! ### The profile -/

theorem smoothTransition_eventually {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    ∃ c : ℝ, smoothTransition =ᶠ[𝓝 t] fun _ => c := by
  rcases ht with h | h
  · refine ⟨0, ?_⟩
    filter_upwards [(isOpen_gt' 0).mem_nhds h] with s hs
    exact smoothTransition.zero_of_nonpos (le_of_lt hs)
  · refine ⟨1, ?_⟩
    filter_upwards [(isOpen_lt' 1).mem_nhds h] with s hs
    exact smoothTransition.one_of_one_le (le_of_lt hs)

theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv smoothTransition t = 0 := by
  obtain ⟨c, hc⟩ := smoothTransition_eventually ht
  rw [hc.deriv_eq]; simp

theorem deriv_deriv_smoothTransition_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv (deriv smoothTransition) t = 0 := by
  have hev : deriv smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
    rcases ht with h | h
    · filter_upwards [(isOpen_gt' 0).mem_nhds h] with s hs
      exact deriv_smoothTransition_eq_zero (Or.inl hs)
    · filter_upwards [(isOpen_lt' 1).mem_nhds h] with s hs
      exact deriv_smoothTransition_eq_zero (Or.inr hs)
  rw [hev.deriv_eq]; simp

theorem contDiff_smoothTransition_top : ContDiff ℝ ∞ smoothTransition :=
  smoothTransition.contDiff

theorem contDiff_deriv_smoothTransition : ContDiff ℝ ∞ (deriv smoothTransition) :=
  contDiff_smoothTransition_top.iterate_deriv 1

theorem contDiff_deriv_deriv_smoothTransition : ContDiff ℝ ∞ (deriv (deriv smoothTransition)) :=
  contDiff_smoothTransition_top.iterate_deriv 2

theorem smoothTransition_deriv_bounds : ∃ B, 0 ≤ B ∧ ∀ t : ℝ,
    |deriv smoothTransition t| ≤ B ∧ |deriv (deriv smoothTransition) t| ≤ B := by
  have hs : ∀ g : ℝ → ℝ, Continuous g → (∀ t : ℝ, t < 0 ∨ 1 < t → g t = 0) →
      ∃ B, ∀ t, |g t| ≤ B := fun g hg hz => by
    have hc : HasCompactSupport g := HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun t ht => hz t (by
        simp only [mem_Icc, not_and_or, not_le] at ht; exact ht)
    obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hc
    exact ⟨B, fun t => by simpa using hB t⟩
  obtain ⟨B₁, h1⟩ := hs _ contDiff_deriv_smoothTransition.continuous
    fun t ht => deriv_smoothTransition_eq_zero ht
  obtain ⟨B₂, h2⟩ := hs _ contDiff_deriv_deriv_smoothTransition.continuous
    fun t ht => deriv_deriv_smoothTransition_eq_zero ht
  refine ⟨|B₁| + |B₂|, by positivity, fun t => ⟨?_, ?_⟩⟩
  · linarith [h1 t, le_abs_self B₁, abs_nonneg B₂]
  · linarith [h2 t, le_abs_self B₂, abs_nonneg B₁]

/-! ### Calculus -/

/-- Chain rule for `pd`. -/
theorem pd_comp_real {ψ : ℝ → ℝ} {s : E2 → ℝ} {x : E2} (hψ : DifferentiableAt ℝ ψ (s x))
    (hs : DifferentiableAt ℝ s x) (i : Fin 2) :
    pd i (fun y => ψ (s y)) x = deriv ψ (s x) * pd i s x := by
  have h : HasFDerivAt (fun y => ψ (s y)) (deriv ψ (s x) • fderiv ℝ s x) x :=
    hψ.hasDerivAt.comp_hasFDerivAt x hs.hasFDerivAt
  unfold pd
  rw [h.fderiv]
  simp

theorem pd_coord (i j : Fin 2) (x : E2) : pd j (fun y : E2 => y i) x = if i = j then 1 else 0 := by
  have h : HasFDerivAt (fun y : E2 => y i) (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt
  unfold pd
  rw [h.fderiv]
  simp

theorem abs_coord_le (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

/-! ### The layer cutoff -/

/-- `s(x) = ((1 + 2ε)² - |x|²)/(2ε)`. -/
def layerArg (ε : ℝ) (x : E2) : ℝ := ((1 + 2 * ε) ^ 2 - ‖x‖ ^ 2) / (2 * ε)

/-- The cutoff `η_ε = ψ(s)`: `1` on `B_{1+ε}`, `0` off `B_{1+2ε}`. -/
def etaL (ε : ℝ) (x : E2) : ℝ := smoothTransition (layerArg ε x)

theorem layerArg_eq (ε : ℝ) :
    layerArg ε = fun y => (2 * ε)⁻¹ * ((1 + 2 * ε) ^ 2 - ‖y‖ ^ 2) := by
  funext y; unfold layerArg; rw [div_eq_inv_mul]

theorem hasFDerivAt_layerArg (ε : ℝ) (x : E2) :
    HasFDerivAt (layerArg ε) ((2 * ε)⁻¹ • -((2 : ℕ) • innerSL ℝ x)) x := by
  rw [layerArg_eq]
  exact (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_sub ((1 + 2 * ε) ^ 2)).const_mul _

theorem contDiff_layerArg (ε : ℝ) : ContDiff ℝ ∞ (layerArg ε) := by
  unfold layerArg
  exact (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _

theorem pd_layerArg {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (x : E2) :
    pd i (layerArg ε) x = -(x i) / ε := by
  unfold pd
  rw [(hasFDerivAt_layerArg ε x).fderiv]
  simp [EuclideanSpace.inner_single_right]
  field_simp

theorem contDiff_etaL (ε : ℝ) : ContDiff ℝ ∞ (etaL ε) :=
  contDiff_smoothTransition_top.comp (contDiff_layerArg ε)

theorem etaL_nonneg (ε : ℝ) (x : E2) : 0 ≤ etaL ε x := smoothTransition.nonneg _

theorem etaL_le_one (ε : ℝ) (x : E2) : etaL ε x ≤ 1 := smoothTransition.le_one _

theorem etaL_eq_zero {ε : ℝ} (hε : 0 < ε) {x : E2} (hx : 1 + 2 * ε ≤ ‖x‖) : etaL ε x = 0 := by
  unfold etaL
  refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
  nlinarith

theorem layerArg_gt_one {ε : ℝ} (hε : 0 < ε) {x : E2} (hx : ‖x‖ < 1 + ε) : 1 < layerArg ε x := by
  unfold layerArg
  rw [lt_div_iff₀ (by linarith)]
  have h0 := norm_nonneg x
  nlinarith

theorem etaL_eventually_one {ε : ℝ} (hε : 0 < ε) {x : E2} (hx : ‖x‖ < 1 + ε) :
    etaL ε =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  exact smoothTransition.one_of_one_le (layerArg_gt_one hε hy).le

theorem pd_etaL {ε : ℝ} (hε : 0 < ε) (i : Fin 2) :
    pd i (etaL ε) = fun x => deriv smoothTransition (layerArg ε x) * (-(x i) / ε) := by
  funext x
  rw [show etaL ε = fun y => smoothTransition (layerArg ε y) from rfl,
    pd_comp_real (contDiff_smoothTransition_top.differentiable (by simp) _)
      ((contDiff_layerArg ε).differentiable (by simp) x), pd_layerArg hε]

/-- `|∂η| ≤ C₁/ε`, `|∂²η| ≤ C₂/ε²` on `B̄₂`, `0 < ε ≤ 1`. -/
theorem etaL_bounds : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : E2,
    ‖x‖ ≤ 2 → ∀ i j : Fin 2, ε * |pd i (etaL ε) x| ≤ C₁ ∧
      ε ^ 2 * |pd i (pd j (etaL ε)) x| ≤ C₂ := by
  obtain ⟨B, hB0, hB⟩ := smoothTransition_deriv_bounds
  refine ⟨2 * B, 5 * B, by positivity, by positivity, fun ε hε hε1 x hx i j => ⟨?_, ?_⟩⟩
  · rw [pd_etaL hε]
    have hxi := (abs_coord_le x i).trans hx
    rw [abs_mul, abs_div, abs_neg, abs_of_pos hε]
    have := (hB (layerArg ε x)).1
    calc ε * (|deriv smoothTransition (layerArg ε x)| * (|x i| / ε))
        = |deriv smoothTransition (layerArg ε x)| * |x i| := by field_simp
      _ ≤ B * 2 := mul_le_mul this hxi (abs_nonneg _) hB0
      _ = 2 * B := by ring
  · rw [pd_etaL hε]
    have hd1 : Differentiable ℝ (fun y => deriv smoothTransition (layerArg ε y)) :=
      (contDiff_deriv_smoothTransition.differentiable (by simp)).comp
        ((contDiff_layerArg ε).differentiable (by simp))
    have hd2 : Differentiable ℝ (fun y : E2 => -(y j) / ε) := by fun_prop
    rw [pd_mul hd1 hd2, pd_comp_real (contDiff_deriv_smoothTransition.differentiable (by simp) _)
      ((contDiff_layerArg ε).differentiable (by simp) x), pd_layerArg hε]
    have e2 : pd i (fun y : E2 => -(y j) / ε) x = -(if j = i then 1 else 0) / ε := by
      have : (fun y : E2 => -(y j) / ε) = fun y => (-ε⁻¹) * y j := by
        funext y; field_simp
      rw [this, pd_const_mul _ (by fun_prop), pd_coord]; field_simp
    rw [e2]
    have hxi := (abs_coord_le x i).trans hx
    have hxj := (abs_coord_le x j).trans hx
    have hδ : |(if j = i then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    have b1 := (hB (layerArg ε x)).1
    have b2 := (hB (layerArg ε x)).2
    set a := deriv (deriv smoothTransition) (layerArg ε x)
    set b := deriv smoothTransition (layerArg ε x)
    set δ := (if j = i then (1 : ℝ) else 0)
    have e : ε ^ 2 * (a * (-(x i) / ε) * (-(x j) / ε) + b * (-δ / ε)) =
        a * x i * x j - ε * b * δ := by field_simp; ring
    rw [← abs_of_pos (by positivity : (0 : ℝ) < ε ^ 2), ← abs_mul, e]
    have h1 : |a * x i * x j| ≤ B * 2 * 2 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul b2 hxi (abs_nonneg _) hB0) hxj (abs_nonneg _) (by positivity)
    have h2 : |ε * b * δ| ≤ 1 * B * 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hε]
      exact mul_le_mul (mul_le_mul hε1 b1 (abs_nonneg _) zero_le_one) hδ (abs_nonneg _)
        (by positivity)
    calc |a * x i * x j - ε * b * δ| ≤ |a * x i * x j| + |ε * b * δ| := abs_sub _ _
      _ ≤ 5 * B := by linarith

/-! ### The glued map -/

/-- `b + η(a - b)`. -/
def glue (η a b : E2 → ℝ) (x : E2) : ℝ := b x + η x * (a x - b x)

theorem contDiff_glue {n : WithTop ℕ∞} {η a b : E2 → ℝ} (hη : ContDiff ℝ n η)
    (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) : ContDiff ℝ n (glue η a b) :=
  hb.add (hη.mul (ha.sub hb))

theorem pd_glue_sub {η a b : E2 → ℝ} (hη : Differentiable ℝ η) (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) (i : Fin 2) (x : E2) :
    pd i (glue η a b) x - pd i b x =
      pd i η x * (a x - b x) + η x * (pd i a x - pd i b x) := by
  unfold glue
  rw [pd_add (f := b) (g := fun y => η y * (a y - b y)) hb (hη.mul (ha.sub hb)),
    pd_mul (f := η) (g := fun y => a y - b y) hη (ha.sub hb), pd_sub ha hb]
  ring

theorem pd_pd_glue_sub {η a b : E2 → ℝ} (hη : ContDiff ℝ 2 η) (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) (i j : Fin 2) (x : E2) :
    pd i (pd j (glue η a b)) x - pd i (pd j b) x =
      pd i (pd j η) x * (a x - b x) + pd j η x * (pd i a x - pd i b x) +
        (pd i η x * (pd j a x - pd j b x) +
          η x * (pd i (pd j a) x - pd i (pd j b) x)) := by
  have hd : ContDiff ℝ 2 (fun y => a y - b y) := ha.sub hb
  have e1 : glue η a b = fun y => b y + (fun y => η y * (a y - b y)) y := rfl
  rw [e1, pd_pd_add hb (hη.mul hd), pd_pd_mul hη hd]
  have hs1 : pd j (fun y => a y - b y) = fun y => pd j a y - pd j b y :=
    funext (pd_sub (ha.differentiable (by norm_num)) (hb.differentiable (by norm_num)) j)
  have hs2 : pd i (pd j (fun y => a y - b y)) x = pd i (pd j a) x - pd i (pd j b) x := by
    rw [hs1, pd_sub ((contDiff_one_pd ha j).differentiable one_ne_zero)
      ((contDiff_one_pd hb j).differentiable one_ne_zero)]
  rw [hs2, pd_sub (ha.differentiable (by norm_num)) (hb.differentiable (by norm_num)),
    pd_sub (ha.differentiable (by norm_num)) (hb.differentiable (by norm_num))]
  ring

/-- First-order estimate in the layer. -/
theorem abs_pd_glue_sub_le {η a b : E2 → ℝ} (hη : Differentiable ℝ η) (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) {x : E2} {ε δ C₁ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hη0 : 0 ≤ η x) (hη1 : η x ≤ 1) (hC : ∀ i, ε * |pd i η x| ≤ C₁)
    (h0 : |a x - b x| ≤ δ * ε ^ 2) (h1 : ∀ i, |pd i a x - pd i b x| ≤ δ * ε ^ 2) (hε1 : ε ≤ 1)
    (i : Fin 2) : |pd i (glue η a b) x - pd i b x| ≤ δ * (C₁ + 1) * ε := by
  rw [pd_glue_sub hη ha hb]
  have k1 : |pd i η x * (a x - b x)| ≤ C₁ * δ * ε := by
    rw [abs_mul]
    have := hC i
    calc |pd i η x| * |a x - b x| ≤ |pd i η x| * (δ * ε ^ 2) :=
          mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      _ = (ε * |pd i η x|) * δ * ε := by ring
      _ ≤ C₁ * δ * ε := by gcongr
  have k2 : |η x * (pd i a x - pd i b x)| ≤ δ * ε := by
    rw [abs_mul, abs_of_nonneg hη0]
    calc η x * |pd i a x - pd i b x| ≤ 1 * (δ * ε ^ 2) :=
          mul_le_mul hη1 (h1 i) (abs_nonneg _) zero_le_one
      _ = δ * ε * ε := by ring
      _ ≤ δ * ε * 1 := by gcongr
      _ = δ * ε := by ring
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ C₁ * δ * ε + δ * ε := add_le_add k1 k2
    _ = δ * (C₁ + 1) * ε := by ring

/-- Second-order estimate in the layer. -/
theorem abs_pd_pd_glue_sub_le {η a b : E2 → ℝ} (hη : ContDiff ℝ 2 η) (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) {x : E2} {ε δ C₁ C₂ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hε1 : ε ≤ 1)
    (hη0 : 0 ≤ η x) (hη1 : η x ≤ 1) (hC1 : ∀ i, ε * |pd i η x| ≤ C₁)
    (hC2 : ∀ i j, ε ^ 2 * |pd i (pd j η) x| ≤ C₂)
    (h0 : |a x - b x| ≤ δ * ε ^ 2) (h1 : ∀ i, |pd i a x - pd i b x| ≤ δ * ε ^ 2)
    (h2 : ∀ i j, |pd i (pd j a) x - pd i (pd j b) x| ≤ δ * ε ^ 2) (i j : Fin 2) :
    |pd i (pd j (glue η a b)) x - pd i (pd j b) x| ≤ δ * (C₂ + 2 * C₁ + 1) := by
  rw [pd_pd_glue_sub hη ha hb]
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have k0 : |pd i (pd j η) x * (a x - b x)| ≤ C₂ * δ := by
    rw [abs_mul]
    calc |pd i (pd j η) x| * |a x - b x| ≤ |pd i (pd j η) x| * (δ * ε ^ 2) :=
          mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      _ = (ε ^ 2 * |pd i (pd j η) x|) * δ := by ring
      _ ≤ C₂ * δ := mul_le_mul_of_nonneg_right (hC2 i j) hδ
  have k1 : ∀ k l, |pd k η x * (pd l a x - pd l b x)| ≤ C₁ * δ := fun k l => by
    rw [abs_mul]
    calc |pd k η x| * |pd l a x - pd l b x| ≤ |pd k η x| * (δ * ε ^ 2) :=
          mul_le_mul_of_nonneg_left (h1 l) (abs_nonneg _)
      _ = (ε * |pd k η x|) * δ * ε := by ring
      _ ≤ C₁ * δ * 1 := by
          have := hC1 k
          have hC1' : 0 ≤ C₁ := le_trans (by positivity) this
          gcongr
      _ = C₁ * δ := by ring
  have k3 : |η x * (pd i (pd j a) x - pd i (pd j b) x)| ≤ δ := by
    rw [abs_mul, abs_of_nonneg hη0]
    calc η x * |pd i (pd j a) x - pd i (pd j b) x| ≤ 1 * (δ * ε ^ 2) :=
          mul_le_mul hη1 (h2 i j) (abs_nonneg _) zero_le_one
      _ ≤ 1 * (δ * 1) := by gcongr
      _ = δ := by ring
  have := k1 j i
  have := k1 i j
  calc _ ≤ |pd i (pd j η) x * (a x - b x) + pd j η x * (pd i a x - pd i b x)| +
        |pd i η x * (pd j a x - pd j b x) + η x * (pd i (pd j a) x - pd i (pd j b) x)| :=
        abs_add_le _ _
    _ ≤ (|pd i (pd j η) x * (a x - b x)| + |pd j η x * (pd i a x - pd i b x)|) +
        (|pd i η x * (pd j a x - pd j b x)| + |η x * (pd i (pd j a) x - pd i (pd j b) x)|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ ≤ δ * (C₂ + 2 * C₁ + 1) := by nlinarith

/-! ### Rescaling -/

/-- `∂ᵢ (r⁻¹ g(r x)) = (∂ᵢ g)(r x)`. -/
theorem pd_rescale {g : E2 → ℝ} (hg : Differentiable ℝ g) {r : ℝ} (hr : r ≠ 0) (i : Fin 2) :
    pd i (fun x => r⁻¹ * g (r • x)) = fun x => pd i g (r • x) := by
  funext x
  have hd : Differentiable ℝ (fun y : E2 => g (r • y)) :=
    hg.comp (differentiable_id.const_smul r)
  rw [pd_const_mul _ hd, pd_comp_smul hg, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

/-- `∂ᵢ∂ⱼ (r⁻¹ g(r x)) = r (∂ᵢ∂ⱼ g)(r x)`. -/
theorem pd_pd_rescale {g : E2 → ℝ} (hg : ContDiff ℝ 2 g) {r : ℝ} (hr : r ≠ 0) (i j : Fin 2)
    (x : E2) : pd i (pd j (fun x => r⁻¹ * g (r • x))) x = r * pd i (pd j g) (r • x) := by
  rw [pd_rescale (hg.differentiable (by norm_num)) hr,
    pd_comp_smul ((contDiff_one_pd hg j).differentiable one_ne_zero)]

theorem contDiff_rescale {n : WithTop ℕ∞} {g : E2 → ℝ} (hg : ContDiff ℝ n g) (r : ℝ) :
    ContDiff ℝ n (fun x => r⁻¹ * g (r • x)) :=
  contDiff_const.mul (hg.comp (contDiff_id.const_smul r))

/-- Change of variables `∫_{B₁} F(r x) dx = r⁻² ∫_{B_r} F`. -/
theorem lintegral_ball_comp_smul {r : ℝ} (hr : 0 < r) (F : E2 → ℝ≥0∞) :
    ∫⁻ x in ball (0 : E2) 1, F (r • x) =
      ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ y in ball (0 : E2) r, F y := by
  set e : E2 ≃ₜ E2 := Homeomorph.smulOfNeZero r hr.ne'
  have hmap : Measure.map (⇑e.toMeasurableEquiv) (volume : Measure E2) =
      ENNReal.ofReal (|r ^ 2|⁻¹) • volume := by
    rw [show (⇑e.toMeasurableEquiv : E2 → E2) = fun x => r • x from rfl,
      Measure.map_addHaar_smul _ hr.ne', finrank_euclideanSpace_fin, abs_inv]
  have hind : ∀ x : E2, (ball (0 : E2) 1).indicator (fun x => F (r • x)) x =
      (ball (0 : E2) r).indicator F (e.toMeasurableEquiv x) := fun x => by
    have hmem : r • x ∈ ball (0 : E2) r ↔ x ∈ ball (0 : E2) 1 := by
      simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      constructor
      · intro h; nlinarith [norm_nonneg x]
      · intro h; nlinarith [norm_nonneg x]
    change _ = (ball (0 : E2) r).indicator F (r • x)
    by_cases hx : x ∈ ball (0 : E2) 1
    · rw [indicator_of_mem hx, indicator_of_mem (hmem.2 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (hmem.1 h))]
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  simp_rw [hind]
  rw [← lintegral_map_equiv _ e.toMeasurableEquiv, hmap, lintegral_smul_measure, abs_of_pos
      (by positivity)]
  rfl

/-- Volume of the annulus `B_b ∖ B_a`. -/
theorem volume_ball_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume (ball (0 : E2) b \ ball (0 : E2) a) = ENNReal.ofReal (π * (b ^ 2 - a ^ 2)) := by
  rw [measure_sdiff (ball_subset_ball hab) measurableSet_ball.nullMeasurableSet
    (by rw [EuclideanSpace.volume_ball_fin_two]; finiteness),
    EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_pow (ha.trans hab),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; ring

end ClampedCone.Density
