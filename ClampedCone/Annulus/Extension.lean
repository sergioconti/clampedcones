/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Annulus.Rescale
import ClampedCone.Annulus.Translate
/-!
# The extended map for an annulus ([CC] Appendix A, (i)–(iii))

Let `u` be an admissible `C²` map (`= y_c` outside `B₁`), `B_{2R}(x₀) ⊆ B₁`, and `v` a `C²` map
with `v = u` on `{|x - x₀| > 7R/4}` (the extension of `u|_{B₁ ∖ B_R(x₀)}` into the hole,
`fill_hole`). With a cutoff `χ = 1` on `B_{6s}`, `U = χ v` agrees with `u` on
`B_{6s} ∖ B̄_{7R/4}(x₀)` and with `W = χ y_c` outside `B₁`. The chain of [CC] §7.2 is applied to
`U_s(x) = s⁻¹ U(x₀ + s x)` (`chainMap`), with inner radius `r₀ = 2R/s`, and the extra factor
`e = dist(DU_s, O(2,3))` cut off inside `B_{7R/(4s)}` and outside `B₅`.

Here: the local identities, the bound `∫ e² ≤ ∫_{B₁ ∖ B̄_R(x₀)} dist²(Du, O(2,3))`, the bending
bound `∫ |D²U|² ≤ ∫_{B₁ ∖ B̄_{2R}(x₀)} |D²u|² + ∫_{B_{2R}(x₀)} |D²v|² + ∫ |D²W|²`, and the top
scale: on `{1 ≤ |x| ≤ 2}`, `U_s` is the translated cone `x ↦ y_c(x + x₀/s)`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone.Annulus

open Plate

variable {C : NLCone} {u v : Fin 3 → E2 → ℝ} {x₀ : E2} {R s : ℝ}

/-- The cutoff `χ = 1` on `B̄_{6s}`, supported in `B_{12s}`. -/
def chiS (s : ℝ) (hs : 0 < s) : ContDiffBump (0 : E2) := ⟨6 * s, 12 * s, by positivity, by linarith⟩

/-- `W = χ y_c` (with the cone regularized at the apex). -/
def coneW (C : NLCone) (s : ℝ) (hs : 0 < s) : Fin 3 → E2 → ℝ := fun α y => chiS s hs y * C.yR α y

/-- `U = χ v`. -/
def extA (v : Fin 3 → E2 → ℝ) (s : ℝ) (hs : 0 < s) : Fin 3 → E2 → ℝ :=
  fun α y => chiS s hs y * v α y

theorem contDiff_coneW (C : NLCone) {s : ℝ} (hs : 0 < s) (α : Fin 3) :
    ContDiff ℝ 2 (coneW C s hs α) :=
  (chiS s hs).contDiff.mul (C.contDiff_yR α)

theorem hasCompactSupport_coneW (C : NLCone) {s : ℝ} (hs : 0 < s) (α : Fin 3) :
    HasCompactSupport (coneW C s hs α) := (chiS s hs).hasCompactSupport.mul_right

theorem contDiff_extA (hv : ∀ α, ContDiff ℝ 2 (v α)) {s : ℝ} (hs : 0 < s) (α : Fin 3) :
    ContDiff ℝ 2 (extA v s hs α) := (chiS s hs).contDiff.mul (hv α)

theorem hasCompactSupport_extA (v : Fin 3 → E2 → ℝ) {s : ℝ} (hs : 0 < s) (α : Fin 3) :
    HasCompactSupport (extA v s hs α) := (chiS s hs).hasCompactSupport.mul_right

theorem chiS_eventually_one {s : ℝ} (hs : 0 < s) {y : E2} (hy : ‖y‖ < 6 * s) :
    (fun z => chiS s hs z) =ᶠ[𝓝 y] fun _ => 1 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
  exact (chiS s hs).one_of_mem_closedBall (ball_subset_closedBall hz)

/-- Outside `B₁`, `U = W` near every point. -/
theorem extA_eventually_coneW (hu : AdmissibleN C u)
    (hvu : ∀ α x, 7 / 4 * R < ‖x - x₀‖ → v α x = u α x) (hR : 0 < R)
    (hball : ball x₀ (2 * R) ⊆ ball 0 1) {s : ℝ} (hs : 0 < s) {y : E2} (hy : 1 < ‖y‖)
    (α : Fin 3) : extA v s hs α =ᶠ[𝓝 y] coneW C s hs α := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (Set.mem_ofPred.2 hy)] with z hz
  have hz' : 1 < ‖z‖ := hz
  have h2 : 7 / 4 * R < ‖z - x₀‖ := by
    by_contra hc
    have : z ∈ ball x₀ (2 * R) := by rw [mem_ball, dist_eq_norm]; linarith
    have := mem_ball_zero_iff.1 (hball this); linarith
  simp only [extA, coneW]
  rw [hvu α z h2, hu.u_eq α z hz'.le]
  congr 1
  exact ((gReg_eventually (C.y α) (by linarith : (1 : ℝ) / 2 < ‖z‖)).eq_of_nhds).symm

/-- Inside `B_{6s}`, `U = v` near every point. -/
theorem extA_eventually_v {s : ℝ} (hs : 0 < s) {y : E2} (hy : ‖y‖ < 6 * s) (α : Fin 3) :
    extA v s hs α =ᶠ[𝓝 y] v α := by
  filter_upwards [chiS_eventually_one hs hy] with z hz
  simp only [extA, hz, one_mul]

/-- Away from the hole, `v = u` near every point. -/
theorem v_eventually_u (hvu : ∀ α x, 7 / 4 * R < ‖x - x₀‖ → v α x = u α x) {y : E2}
    (hy : 7 / 4 * R < ‖y - x₀‖) (α : Fin 3) : v α =ᶠ[𝓝 y] u α := by
  filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp
    (continuous_id.sub continuous_const))).mem_nhds (Set.mem_ofPred.2 hy)] with z hz
  exact hvu α z hz

theorem gradU_congr {U V : Fin 3 → E2 → ℝ} {y : E2} (h : ∀ α, U α =ᶠ[𝓝 y] V α) :
    gradU U y = gradU V y := by
  ext ι; simp only [gradU_apply]; exact pd_congr (h ι.2) ι.1

theorem hessSqU_congr {U V : Fin 3 → E2 → ℝ} {y : E2} (h : ∀ α, U α =ᶠ[𝓝 y] V α) :
    hessSqU U y = hessSqU V y := by
  simp only [hessSqU, hessSq]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by rw [pd_pd_congr (h α) i j]


theorem ae_norm_ne_one : ∀ᵐ y : E2, ‖y‖ ≠ 1 := by
  have h : volume (sphere (0 : E2) 1) = 0 := Measure.addHaar_sphere _ _ _
  rw [ae_iff]; simpa [sphere, dist_eq_norm] using h

theorem ae_norm_affine_ne_one (x₀ : E2) {s : ℝ} (hs : 0 < s) : ∀ᵐ x : E2, ‖x₀ + s • x‖ ≠ 1 := by
  have h : volume (sphere (-(s⁻¹ • x₀)) s⁻¹) = 0 := Measure.addHaar_sphere _ _ _
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h
  simp only [ne_eq, not_not, mem_ofPred_eq] at hx
  rw [mem_sphere, dist_eq_norm, sub_neg_eq_add]
  have e1 : x₀ + s • x = s • (x + s⁻¹ • x₀) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_comm]
  rw [e1, norm_smul, Real.norm_of_nonneg hs.le] at hx
  calc ‖x + s⁻¹ • x₀‖ = s⁻¹ * (s * ‖x + s⁻¹ • x₀‖) := by field_simp
    _ = s⁻¹ := by rw [hx, mul_one]

/-- **The bending of the extended map**: `∫ |D²U|² ≤ ∫_{B₁ ∖ B_{2R}(x₀)} |D²u|² +
∫_{B_{2R}(x₀)} |D²v|² + ∫ |D²W|²`. -/
theorem integral_hessSqU_extA_le (hu : AdmissibleN C u) (hv : ∀ α, ContDiff ℝ 2 (v α))
    (hvu : ∀ α x, 7 / 4 * R < ‖x - x₀‖ → v α x = u α x) (hR : 0 < R)
    (hball : ball x₀ (2 * R) ⊆ ball 0 1) {s : ℝ} (hs : 0 < s) (hs1 : 1 ≤ s) :
    ∫ y, hessSqU (extA v s hs) y ≤ (∫ y in ball 0 1 \ ball x₀ (2 * R), hessSqU u y) +
      (∫ y in ball x₀ (2 * R), hessSqU v y) + ∫ y, hessSqU (coneW C s hs) y := by
  have hU := contDiff_extA hv hs
  have hW := contDiff_coneW C hs
  have hcU := continuous_hessSqU hU
  have hcu := continuous_hessSqU hu.u_smooth
  have hcv := continuous_hessSqU hv
  have hcW := continuous_hessSqU hW
  have hiW : Integrable (hessSqU (coneW C s hs)) :=
    hcW.integrable_of_hasCompactSupport (hasCompactSupport_hessSqU (hasCompactSupport_coneW C hs))
  have hiU : Integrable (hessSqU (extA v s hs)) :=
    hcU.integrable_of_hasCompactSupport (hasCompactSupport_hessSqU (hasCompactSupport_extA v hs))
  have hm1 : MeasurableSet (ball (0 : E2) 1 \ ball x₀ (2 * R)) :=
    measurableSet_ball.diff measurableSet_ball
  have hi1 : Integrable ((ball (0 : E2) 1 \ ball x₀ (2 * R)).indicator (hessSqU u)) :=
    ((hcu.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
      (sdiff_subset.trans ball_subset_closedBall)).integrable_indicator hm1
  have hi2 : Integrable ((ball x₀ (2 * R)).indicator (hessSqU v)) :=
    ((hcv.continuousOn.integrableOn_compact (isCompact_closedBall x₀ (2 * R))).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  set i1 := (ball (0 : E2) 1 \ ball x₀ (2 * R)).indicator (hessSqU u)
  set i2 := (ball x₀ (2 * R)).indicator (hessSqU v)
  rw [← integral_indicator hm1, ← integral_indicator measurableSet_ball]
  have hsum : ∫ y, (i1 y + i2 y + hessSqU (coneW C s hs) y) =
      (∫ y, i1 y) + (∫ y, i2 y) + ∫ y, hessSqU (coneW C s hs) y := by
    rw [integral_add (f := fun y => i1 y + i2 y) (hi1.add hi2) hiW, integral_add hi1 hi2]
  rw [← hsum]
  refine integral_mono_ae hiU ((hi1.add hi2).add hiW) ?_
  filter_upwards [ae_norm_ne_one] with y hy
  have h0 : 0 ≤ i1 y := indicator_nonneg (fun z _ => hessSqU_nonneg u z) y
  have h0' : 0 ≤ i2 y := indicator_nonneg (fun z _ => hessSqU_nonneg v z) y
  have hW0 := hessSqU_nonneg (coneW C s hs) y
  rcases lt_or_gt_of_ne hy with h1 | h1
  · rw [hessSqU_congr fun α => extA_eventually_v hs (by linarith) α]
    by_cases h2 : y ∈ ball x₀ (2 * R)
    · have : i2 y = hessSqU v y := indicator_of_mem h2 _
      linarith
    · have h3 : 7 / 4 * R < ‖y - x₀‖ := by
        rw [mem_ball, dist_eq_norm, not_lt] at h2; linarith
      have : i1 y = hessSqU u y :=
        indicator_of_mem (⟨mem_ball_zero_iff.2 h1, h2⟩ : y ∈ ball 0 1 \ ball x₀ (2 * R)) _
      rw [hessSqU_congr fun α => v_eventually_u hvu h3 α]
      linarith
  · rw [hessSqU_congr fun α => extA_eventually_coneW hu hvu hR hball hs h1 α]
    linarith

/-- The factor `e`: `dist(DU_s, O(2,3))`, cut off inside `B_{7R/(4s)}` and outside `B₅`. -/
def eA (v : Fin 3 → E2 → ℝ) (x₀ : E2) (R s : ℝ) (hs : 0 < s) (x : E2) : ℝ :=
  rampUp (7 * R / (4 * s)) (2 * R / s) x * rampDown x *
    dO (gradU (chainMap (extA v s hs) x₀ s) x)

theorem continuous_eA (hv : ∀ α, ContDiff ℝ 2 (v α)) (x₀ : E2) (R : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (eA v x₀ R s hs) :=
  ((continuous_rampUp _ _).mul continuous_rampDown).mul (continuous_dO.comp
    (continuous_gradU fun α => (contDiff_chainMap (contDiff_extA hv hs) x₀ s α).of_le
      (by norm_num)))

theorem eA_nonneg (v : Fin 3 → E2 → ℝ) (x₀ : E2) (R : ℝ) {s : ℝ} (hs : 0 < s) (x : E2) :
    0 ≤ eA v x₀ R s hs x :=
  mul_nonneg (mul_nonneg (rampUp_mem _ _ x).1 (rampDown_mem x).1) (dO_nonneg _)

theorem hasCompactSupport_eA (v : Fin 3 → E2 → ℝ) (x₀ : E2) (R : ℝ) {s : ℝ} (hs : 0 < s) :
    HasCompactSupport (eA v x₀ R s hs) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E2) 5) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    simp [eA, rampDown_eq_zero hx.le]

theorem eA_eq (v : Fin 3 → E2 → ℝ) (x₀ : E2) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) {x : E2}
    (hx0 : 2 * R / s ≤ ‖x‖) (hx : ‖x‖ ≤ 4) :
    eA v x₀ R s hs x = dO (gradU (chainMap (extA v s hs) x₀ s) x) := by
  have hlt : 7 * R / (4 * s) < 2 * R / s := by
    rw [div_lt_div_iff₀ (by positivity) hs]; nlinarith
  simp [eA, rampUp_eq_one hlt hx0, rampDown_eq_one hx]

set_option maxHeartbeats 1000000 in -- a long proof with many constants
/-- **The membrane part**: `∫ e² ≤ ∫_{B₁ ∖ B̄_R(x₀)} dist²(Du, O(2,3))`. -/
theorem integral_eA_sq_le (hu : AdmissibleN C u) (hv : ∀ α, ContDiff ℝ 2 (v α))
    (hvu : ∀ α x, 7 / 4 * R < ‖x - x₀‖ → v α x = u α x) (hR : 0 < R)
    (hball : ball x₀ (2 * R) ⊆ ball 0 1) {s : ℝ} (hs : 0 < s) (hs1 : 1 ≤ s) :
    ∫ x, eA v x₀ R s hs x ^ 2 ≤ ∫ y in ball 0 1 \ closedBall x₀ R, dO (gradU u y) ^ 2 := by
  have hx₀ : ‖x₀‖ < 1 := mem_ball_zero_iff.1 (hball (mem_ball_self (by positivity)))
  set A := ball (0 : E2) 1 \ closedBall x₀ R
  have hmA : MeasurableSet A := measurableSet_ball.diff measurableSet_closedBall
  set g : E2 → ℝ := A.indicator fun y => dO (gradU u y) ^ 2
  have hgc : Continuous fun y => dO (gradU u y) ^ 2 :=
    (continuous_dO.comp (continuous_gradU fun α => (hu.u_smooth α).of_le (by norm_num))).pow 2
  have hgi : Integrable g :=
    ((hgc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
      (sdiff_subset.trans ball_subset_closedBall)).integrable_indicator hmA
  have hg0 : ∀ y, 0 ≤ g y := fun y => indicator_nonneg (fun z _ => sq_nonneg _) y
  have he := continuous_eA hv x₀ R hs
  have hes2 : HasCompactSupport fun x => eA v x₀ R s hs x ^ 2 :=
    (hasCompactSupport_eA v x₀ R hs).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hei : Integrable fun x => eA v x₀ R s hs x ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (he.pow 2) hes2
  have hgi' : Integrable fun x => g (x₀ + s • x) := by
    have h1 : Integrable fun x => g (x₀ + x) := hgi.comp_add_left x₀
    exact h1.comp_smul hs.ne'
  have hU := contDiff_extA hv hs
  calc ∫ x, eA v x₀ R s hs x ^ 2 ≤ ∫ x, g (x₀ + s • x) := by
        refine integral_mono_ae hei hgi' ?_
        filter_upwards [ae_norm_affine_ne_one x₀ hs] with x hx1
        set y := x₀ + s • x
        by_cases ha : ‖x‖ ≤ 7 * R / (4 * s)
        · have hlt : 7 * R / (4 * s) < 2 * R / s := by
            rw [div_lt_div_iff₀ (by positivity) hs]; nlinarith
          have : eA v x₀ R s hs x = 0 := by simp only [eA, rampUp_eq_zero hlt ha, zero_mul]
          rw [this, sq, zero_mul]; exact hg0 _
        by_cases hb : 5 ≤ ‖x‖
        · have : eA v x₀ R s hs x = 0 := by
            simp only [eA, rampDown_eq_zero hb, mul_zero, zero_mul]
          rw [this, sq, zero_mul]; exact hg0 _
        push Not at ha hb
        have hyx : ‖y - x₀‖ = s * ‖x‖ := by
          simp only [y, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
        have h74 : 7 / 4 * R < ‖y - x₀‖ := by
          rw [hyx]; rw [div_lt_iff₀ (by positivity)] at ha; linarith
        have hy6 : ‖y‖ < 6 * s := by
          have := norm_add_le x₀ (s • x)
          rw [norm_smul, Real.norm_of_nonneg hs.le] at this
          have : s * ‖x‖ < s * 5 := mul_lt_mul_of_pos_left hb hs
          linarith
        have hgr : gradU (chainMap (extA v s hs) x₀ s) x = gradU u y := by
          rw [gradU_chainMap hU x₀ hs.ne', gradU_congr fun α => extA_eventually_v hs hy6 α,
            gradU_congr fun α => v_eventually_u hvu h74 α]
        have he2 : eA v x₀ R s hs x ^ 2 ≤ dO (gradU u y) ^ 2 := by
          rw [eA, hgr]
          have hr1 := rampUp_mem (7 * R / (4 * s)) (2 * R / s) x
          have hr2 := rampDown_mem x
          have hd := dO_nonneg (gradU u y)
          have hp : rampUp (7 * R / (4 * s)) (2 * R / s) x * rampDown x ≤ 1 :=
            by nlinarith [hr1.1, hr1.2, hr2.1, hr2.2]
          have hp0 : 0 ≤ rampUp (7 * R / (4 * s)) (2 * R / s) x * rampDown x :=
            mul_nonneg hr1.1 hr2.1
          have := mul_le_of_le_one_left hd hp
          exact pow_le_pow_left₀ (mul_nonneg hp0 hd) this 2
        rcases lt_or_gt_of_ne hx1 with h1 | h1
        · have hyA : y ∈ A := ⟨mem_ball_zero_iff.2 h1, by
            rw [mem_closedBall, dist_eq_norm, not_le]; linarith⟩
          simp only [g, indicator_of_mem hyA]; exact he2
        · have hev : ∀ α, u α =ᶠ[𝓝 y] C.y α := fun α => by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
              (Set.mem_ofPred.2 h1)] with z hz
            exact hu.u_eq α z (le_of_lt hz)
          have hmem : gradU u y ∈ O23 := by
            rw [gradU_congr hev]
            have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
            exact fun a b => by simp only [gm, gradU_apply]; exact C.isom y hy0 a b
          rw [dO_eq_zero hmem] at he2
          exact he2.trans (by rw [sq, zero_mul]; exact hg0 y)
    _ = (s ^ 2)⁻¹ * ∫ y, g y := integral_comp_affine g x₀ hs
    _ ≤ ∫ y, g y := by
        have hI : 0 ≤ ∫ y, g y := integral_nonneg hg0
        have : (s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        nlinarith
    _ = _ := integral_indicator hmA

/-- **Top scale**: on `{7/8 < |x| < 17/8}`, `U_s` is the translated cone `y_c(x + x₀/s)`. -/
theorem chainMap_eq_translate (hu : AdmissibleN C u)
    (hvu : ∀ α x, 7 / 4 * R < ‖x - x₀‖ → v α x = u α x) (hR : 0 < R)
    (hball : ball x₀ (2 * R) ⊆ ball 0 1) {s : ℝ} (hs : 0 < s) (hs8 : 8 ≤ s) {x : E2}
    (hx1 : 7 / 8 < ‖x‖) (hx2 : ‖x‖ < 17 / 8) (α : Fin 3) :
    chainMap (extA v s hs) x₀ s α x = C.yR α (x + s⁻¹ • x₀) := by
  have hx₀ : ‖x₀‖ < 1 := mem_ball_zero_iff.1 (hball (mem_ball_self (by positivity)))
  set y := x₀ + s • x
  have hsx : ‖s • x‖ = s * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
  have hy1 : 1 < ‖y‖ := by
    have := norm_sub_norm_le (s • x) (-x₀)
    rw [sub_neg_eq_add, add_comm, norm_neg] at this
    nlinarith
  have hy6 : ‖y‖ < 6 * s := by have := norm_add_le x₀ (s • x); nlinarith
  have ha : ‖s⁻¹ • x₀‖ ≤ 1 / 8 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    rw [inv_mul_le_iff₀ hs]; nlinarith
  have hxa : 1 / 2 < ‖x + s⁻¹ • x₀‖ := by
    have := norm_sub_norm_le x (-(s⁻¹ • x₀)); rw [sub_neg_eq_add, norm_neg] at this; linarith
  have e1 : extA v s hs α y = C.y α y := by
    rw [(extA_eventually_coneW hu hvu hR hball hs hy1 α).eq_of_nhds]
    simp only [coneW]
    rw [(chiS s hs).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy6.le), one_mul]
    exact (gReg_eventually (C.y α) (by linarith)).eq_of_nhds
  have e2 : y = s • (x + s⁻¹ • x₀) := by
    simp only [y]; rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_comm]
  simp only [chainMap]
  rw [e1, e2, C.y_homog α s hs, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  exact ((gReg_eventually (C.y α) hxa).eq_of_nhds).symm

end ClampedCone.Annulus
