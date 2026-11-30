/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Lobe.PlateLoop
/-!
# Pullback of vector fields; fields with radial curl ([CC] Lemma 5.2(ii), Step 3)

For `f : ℝ^ι → ℝ^κ` and a field `b₀` on `ℝ^κ`, the pullback `f^*b₀ = Dfᵀ (b₀ ∘ f)` is the field
of the `1`-form `b₀ · d f`. Naturality of the exterior derivative: the antisymmetric form
`S_b(p)[X,Y] = Y · Db(p)X - X · Db(p)Y` satisfies `S_{f^*b₀}(p)[X,Y] = S_{b₀}(f p)[Df X, Df Y]`
(`sForm_pullback`). Used with `f = n` (`n(p,q) = p × q`) in the Gauss formula, and with the
radial projection `e ↦ e/|e|` for the radial curl.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace ClampedCone

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

set_option linter.unusedSectionVars false

/-- The pullback `Dfᵀ b₀(f)`. -/
def pullback (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (b₀ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (p : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => ⟪b₀ (f p), fderiv ℝ f p (EuclideanSpace.single i 1)⟫

/-- `S_b(p)[X,Y] = Y · Db(p)X - X · Db(p)Y`. -/
def sForm (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (p X Y : EuclideanSpace ℝ ι) : ℝ :=
  ⟪Y, fderiv ℝ b p X⟫ - ⟪X, fderiv ℝ b p Y⟫

/-! ### The pullback: basic facts -/

omit [DecidableEq κ] in
/-- `Dfᵀ b₀(f) · V = b₀(f) · Df V`. -/
theorem inner_pullback (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (b₀ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (p V : EuclideanSpace ℝ ι) :
    ⟪pullback f b₀ p, V⟫ = ⟪b₀ (f p), fderiv ℝ f p V⟫ := by
  have hV : V = ∑ i, V i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr V]
    simp
  conv_rhs => rw [hV]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pullback, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]

omit [DecidableEq κ] in
theorem contDiff_pullback {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hf : ContDiff ℝ n f) {b₀ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} (hb₀ : ContDiff ℝ m b₀)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (pullback f b₀) := by
  have hfm : ContDiff ℝ m f := hf.of_le (le_trans le_self_add hmn)
  have hd : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right hmn
  have h : ∀ i : ι, ContDiff ℝ m fun p =>
      ⟪b₀ (f p), fderiv ℝ f p (EuclideanSpace.single i 1)⟫ := fun i =>
    (hb₀.comp hfm).inner ℝ (hd.clm_apply contDiff_const)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.contDiff.comp (contDiff_pi.2 h)

omit [DecidableEq κ] in
/-- `Y · D(f^*b₀)(p)X = Db₀(f p)[Df X] · Df Y + b₀(f p) · D²f(p)[X, Y]`. -/
theorem inner_fderiv_pullback {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hf : ContDiff ℝ 2 f)
    {b₀ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} (hb₀ : ContDiff ℝ 1 b₀)
    (p X Y : EuclideanSpace ℝ ι) :
    ⟪Y, fderiv ℝ (pullback f b₀) p X⟫ = ⟪fderiv ℝ b₀ (f p) (fderiv ℝ f p X), fderiv ℝ f p Y⟫ +
      ⟪b₀ (f p), fderiv ℝ (fderiv ℝ f) p X Y⟫ := by
  have hP : Differentiable ℝ (pullback f b₀) :=
    (contDiff_pullback hf hb₀ (by norm_num)).differentiable one_ne_zero
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hb : Differentiable ℝ b₀ := hb₀.differentiable one_ne_zero
  have e1 : ⟪Y, fderiv ℝ (pullback f b₀) p X⟫ = fderiv ℝ (fun q => ⟪Y, pullback f b₀ q⟫) p X := by
    rw [fderiv_inner_apply ℝ (differentiableAt_const Y) (hP p)]; simp
  have e2 : (fun q => ⟪Y, pullback f b₀ q⟫) = fun q => ⟪b₀ (f q), fderiv ℝ f q Y⟫ :=
    funext fun q => by rw [real_inner_comm, inner_pullback]
  have hbf : DifferentiableAt ℝ (fun q => b₀ (f q)) p := (hb _).comp p (hfd p)
  rw [e1, e2, fderiv_inner_apply ℝ hbf
    ((hDf p).clm_apply (differentiableAt_const Y)),
    fderiv_clm_apply (hDf p) (differentiableAt_const _), fderiv_fun_comp p (hb _) (hfd p)]
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, fderiv_fun_const, Pi.zero_apply, zero_apply,
    map_zero, zero_add]
  ring

omit [DecidableEq κ] in
/-- Naturality. -/
theorem sForm_pullback {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} (hf : ContDiff ℝ 2 f)
    {b₀ : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} (hb₀ : ContDiff ℝ 1 b₀)
    (p X Y : EuclideanSpace ℝ ι) :
    sForm (pullback f b₀) p X Y = sForm b₀ (f p) (fderiv ℝ f p X) (fderiv ℝ f p Y) := by
  have hs := (hf.contDiffAt (x := p)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
  unfold sForm
  rw [inner_fderiv_pullback hf hb₀, inner_fderiv_pullback hf hb₀, hs.eq X Y,
    real_inner_comm (fderiv ℝ f p Y), real_inner_comm (fderiv ℝ f p X)]
  ring

theorem pd3_bc3_eq {b₀ : E3 → E3} {e : E3} (hb : DifferentiableAt ℝ b₀ e) (c d : Fin 3) :
    pd3 d (bc3 b₀ c) e = fderiv ℝ b₀ e (EuclideanSpace.single d 1) c := by
  unfold pd3
  have h := (EuclideanSpace.proj c : E3 →L[ℝ] ℝ).hasFDerivAt.comp e hb.hasFDerivAt
  rw [show bc3 b₀ c = (EuclideanSpace.proj c : E3 →L[ℝ] ℝ) ∘ b₀ from rfl, h.fderiv]
  rfl

theorem inner_clm_e3 (L : E3 →L[ℝ] E3) (V W : E3) :
    ⟪W, L V⟫ = ∑ c, ∑ d, L (EuclideanSpace.single d 1) c * V d * W c := by
  have hV : V = ∑ d, V d • EuclideanSpace.single d (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr V]
    simp
  conv_lhs => rw [hV]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- In `ℝ³`: `S_{b₀}(e)[X,Y] = curl b₀(e) · (X × Y)`. -/
theorem sForm_eq_curl3 {b₀ : E3 → E3} (hb₀ : ContDiff ℝ 1 b₀) (e X Y : E3) :
    sForm b₀ e X Y = ⟪curl3 b₀ e, cross3 X Y⟫ := by
  have hb := hb₀.differentiable one_ne_zero e
  unfold sForm
  rw [inner_clm_e3, inner_clm_e3, ← curl_eq]
  simp only [pd3_bc3_eq hb]
  simp only [Fin.sum_univ_three]; ring

/-! ### Fields with radial curl -/

/-- `π̃(e) = ρ(|e|²) e`: globally smooth, equal to `e/|e|` for `|e|² ≥ 1/32`. -/
def projR (e : E3) : E3 := rhoF (‖e‖ ^ 2) • e

theorem contDiff_projR : ContDiff ℝ ∞ projR :=
  (contDiff_rhoF.comp (contDiff_norm_sq ℝ)).smul contDiff_id

theorem projR_eq {e : E3} (he : 1 / 32 ≤ ‖e‖ ^ 2) : projR e = ‖e‖⁻¹ • e := by
  rw [projR, rhoF_eq he, Real.sqrt_sq (norm_nonneg e)]

theorem projR_smul {e : E3} (he : 1 / 2 ≤ ‖e‖) {s : ℝ} (hs : 1 / 2 ≤ s) :
    projR (s • e) = projR e := by
  have hs0 : 0 < s := by linarith
  have he0 : 0 < ‖e‖ := by linarith
  have h1 : 1 / 32 ≤ ‖e‖ ^ 2 := by nlinarith
  have h2 : 1 / 32 ≤ ‖s • e‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have : 1 / 4 ≤ s * ‖e‖ := by nlinarith
    nlinarith
  rw [projR_eq h1, projR_eq h2, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, smul_smul]
  congr 1
  field_simp

/-- `Dπ̃(e) e = 0` on `{|e| ≥ 1/2}` (`π̃` is `0`-homogeneous there). -/
theorem fderiv_projR_radial {e : E3} (he : 1 / 2 ≤ ‖e‖) : fderiv ℝ projR e e = 0 := by
  have hd : HasDerivAt (fun s : ℝ => projR (s • e)) (fderiv ℝ projR e e) 1 := by
    have h1 : HasDerivAt (fun s : ℝ => s • e) e 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const e
    have := ((contDiff_projR.differentiable (by simp)) ((1 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt
      (1 : ℝ) h1
    rw [one_smul] at this; exact this
  have hc : (fun s : ℝ => projR (s • e)) =ᶠ[𝓝 1] fun _ => projR e := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
    exact projR_smul he (le_of_lt hs)
  exact hd.unique ((hasDerivAt_const (1 : ℝ) (projR e)).congr_of_eventuallyEq hc)

/-- The cutoff: `1` for `t ≤ 16`, `0` for `t ≥ 25`. -/
def cutS (t : ℝ) : ℝ := Real.smoothTransition ((25 - t) / 9)

theorem contDiff_cutS : ContDiff ℝ ∞ cutS :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 9)

theorem cutS_eq_one {t : ℝ} (ht : t ≤ 16) : cutS t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem cutS_eq_zero {t : ℝ} (ht : 25 ≤ t) : cutS t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- `b̃(e) = φ(|e|²) Dπ̃(e)ᵀ b(π̃(e))`; for `1/2 ≤ |e| ≤ 4`,
`b̃(e) = |e|⁻¹ (b(ê) - (ê·b(ê)) ê)` as in [CC]. -/
def btil (b : E3 → E3) (e : E3) : E3 := cutS (‖e‖ ^ 2) • pullback projR b e

theorem contDiff_btil {b : E3 → E3} (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (btil b) :=
  (contDiff_cutS.comp (contDiff_norm_sq ℝ)).smul
    (contDiff_pullback contDiff_projR hb (by simp))

theorem hasCompactSupport_btil (b : E3 → E3) : HasCompactSupport (btil b) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) 5) fun e he => by
    have h5 : 5 < ‖e‖ := by simpa using he
    simp [btil, cutS_eq_zero (show 25 ≤ ‖e‖ ^ 2 by nlinarith)]

theorem norm_normalLoop (C : NLCone) (θ : ℝ) : ‖normalLoop C θ‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (normSq_normalLoop C θ)

theorem lineIntegral_btil (C : NLCone) (b : E3 → E3) :
    lineIntegral (btil b) (normalLoop C) = lineIntegral b (normalLoop C) := by
  unfold lineIntegral
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hn : HasDerivAt (normalLoop C) (C.vel θ) θ := by rw [← C.nrm_eq]; exact C.hasDerivAt_nrm θ
  have hp : ∀ t, projR (normalLoop C t) = normalLoop C t := fun t => by
    rw [projR_eq (by rw [normSq_normalLoop]; norm_num), norm_normalLoop]; simp
  have hc : HasDerivAt (fun t => projR (normalLoop C t))
      (fderiv ℝ projR (normalLoop C θ) (C.vel θ)) θ :=
    ((contDiff_projR.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt θ hn
  have hc' : fderiv ℝ projR (normalLoop C θ) (C.vel θ) = C.vel θ := by
    have e : (fun t => projR (normalLoop C t)) = normalLoop C := funext hp
    rw [e] at hc; exact hc.unique hn
  simp only [hn.deriv, btil, cutS_eq_one (show ‖normalLoop C θ‖ ^ 2 ≤ 16 by
    rw [normSq_normalLoop]; norm_num), one_smul, inner_pullback, hc', hp]

/-- `curl b̃(e) ∥ e` on the shell. -/
theorem curl_btil_par {b : E3 → E3} (hb : ContDiff ℝ ∞ b) {e : E3} (h1 : 1 / 2 ≤ ‖e‖)
    (h3 : ‖e‖ ≤ 3) : cross3 (curl3 (btil b) e) e = 0 := by
  have hbt : ContDiff ℝ ∞ (btil b) := contDiff_btil hb
  have hev : btil b =ᶠ[𝓝 e] pullback projR b := by
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun x : E3 => ‖x‖ ^ 2)
      continuous_const).mem_nhds (show ‖e‖ ^ 2 < 16 by nlinarith [norm_nonneg e])] with x hx
    simp [btil, cutS_eq_one hx.le]
  have hS : ∀ Y, ⟪curl3 (btil b) e, cross3 e Y⟫ = 0 := fun Y => by
    rw [← sForm_eq_curl3 (hbt.of_le (by simp))]
    have : sForm (btil b) e e Y = sForm (pullback projR b) e e Y := by
      unfold sForm; rw [hev.fderiv_eq]
    rw [this, sForm_pullback (contDiff_projR.of_le (by simp)) (hb.of_le (by simp)),
      fderiv_projR_radial h1]
    simp [sForm]
  set c := curl3 (btil b) e
  have ht : ∀ Y, ⟪c, cross3 e Y⟫ = ⟪cross3 c e, Y⟫ := fun Y => by
    simp only [inner_e3, cross3_apply', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have h0 := hS (cross3 c e)
  rw [ht, real_inner_self_eq_norm_sq] at h0
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

/-- [CC] Lemma 5.2(ii), Step 3: a non-neutral plate cone has a non-neutral field `b₀ ∈ C^∞_c` with
`curl b₀(e) ∥ e` on the shell `½ ≤ |e| ≤ 3`. -/
theorem NLCone.exists_radialCurl (C : NLCone) (hC : C.NonNeutral) :
    ∃ b₀ : E3 → E3, ContDiff ℝ ∞ b₀ ∧ HasCompactSupport b₀ ∧
      lineIntegral b₀ (normalLoop C) ≠ 0 ∧
      ∀ e : E3, 1 / 2 ≤ ‖e‖ → ‖e‖ ≤ 3 → cross3 (curl3 b₀ e) e = 0 := by
  obtain ⟨b, hb, -, hL⟩ := hC
  exact ⟨btil b, contDiff_btil hb, hasCompactSupport_btil b, by rwa [lineIntegral_btil],
    fun e h1 h3 => curl_btil_par hb h1 h3⟩

end ClampedCone
