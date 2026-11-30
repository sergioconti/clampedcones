/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Sobolev.Density3
/-!
# Density argument ([CC] §2.3), part 4: tools for the energy limit; plates near the cone

* `young`: `s² ≤ (1+ε)t² + (1+1/ε)(s-t)²`;
* `le_of_forall_eps_le`: the final limit `ε → 0`;
* plates: the weak derivatives are those of the cone on `{|x| > 1}` (`plate_ext_ae`), the mollified
  maps are `ε²`-close to the cone on `{1 + ε ≤ |x| ≤ 2}` (`plate_close`), and the pointwise Young
  inequality for the plate integrand (`plate_young_pt`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone.Density

open DeGiorgi Sobolev

/-! ### Generic tools -/

theorem young {ε : ℝ} (hε : 0 < ε) (s t : ℝ) :
    s ^ 2 ≤ (1 + ε) * t ^ 2 + (1 + 1 / ε) * (s - t) ^ 2 := by
  have key : ε * s ^ 2 ≤ ε * ((1 + ε) * t ^ 2) + (ε + 1) * (s - t) ^ 2 := by
    nlinarith [sq_nonneg (ε * t - (s - t))]
  have e1 : s ^ 2 = (ε * s ^ 2) / ε := by field_simp
  have e2 : (1 + ε) * t ^ 2 + (1 + 1 / ε) * (s - t) ^ 2 =
      (ε * ((1 + ε) * t ^ 2) + (ε + 1) * (s - t) ^ 2) / ε := by field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right key hε.le

/-- The limit `ε → 0` at the end of the density argument. -/
theorem le_of_forall_eps_le {X E : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
      X ≤ ENNReal.ofReal (1 + ε) * (E + ENNReal.ofReal (a * ε)) + ENNReal.ofReal (b * ε)) :
    X ≤ E := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hE => ?_
  set e := E.toReal
  have hEe : E = ENNReal.ofReal e := (ENNReal.ofReal_toReal hE.ne).symm
  have he : 0 ≤ e := ENNReal.toReal_nonneg
  set D := e + 2 * a + b + 1
  have hD : 0 < D := by positivity
  set ε := min (1 / 8) ((δ : ℝ) / D)
  have hδ' : (0 : ℝ) < δ := hδ
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hδ' hD)
  have hε8 : ε ≤ 1 / 8 := min_le_left _ _
  have hεD : ε * D ≤ δ := (le_div_iff₀ hD).1 (min_le_right _ _)
  refine (h ε hε hε8).trans ?_
  rw [hEe, ← ENNReal.ofReal_add he (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.coe_nnreal_eq,
    ← ENNReal.ofReal_add he hδ'.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (1 + ε) * (e + a * ε) + b * ε = e + ε * (e + a + a * ε + b) := by ring
  rw [this]
  have : ε * (e + a + a * ε + b) ≤ ε * D := by
    apply mul_le_mul_of_nonneg_left _ hε.le
    have : a * ε ≤ a * 1 := mul_le_mul_of_nonneg_left (by linarith) ha
    linarith
  linarith

/-! ### Plates: the exterior -/

/-- The weak derivatives of a glued Sobolev map are those of the cone on `{|x| > 1}`. -/
theorem plate_ext_ae (C : NLCone) {u : Fin 3 → E2 → ℝ} {G : Fin 3 → Fin 2 → E2 → ℝ}
    {H : Fin 3 → Fin 2 → Fin 2 → E2 → ℝ}
    (hess : ∀ α, HasWeakHessian (G α) (H α) (u α) univ)
    (hloc : ∀ α, ∀ K : Set E2, IsCompact K → MemLp (u α) 2 (volume.restrict K) ∧
      (∀ i, MemLp (G α i) 2 (volume.restrict K)) ∧ ∀ i j, MemLp (H α i j) 2 (volume.restrict K))
    (heq : ∀ α, ∀ᵐ x : E2, 1 ≤ ‖x‖ → u α x = C.y α x) :
    ∀ᵐ x : E2, 1 < ‖x‖ → ∀ α, (∀ i, G α i x = pd i (gReg (C.y α)) x) ∧
      ∀ i j, H α i j x = pd j (pd i (gReg (C.y α))) x := by
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have one : ∀ α, ∀ᵐ x : E2, 1 < ‖x‖ → (∀ i, G α i x = pd i (gReg (C.y α)) x) ∧
      ∀ i j, H α i j x = pd j (pd i (gReg (C.y α))) x := fun α => by
    have hyt : ContDiff ℝ 2 (gReg (C.y α)) := contDiff_gReg (C.y_smooth α)
    have hu : ∀ᵐ x : E2, 1 < ‖x‖ → u α x = gReg (C.y α) x := by
      filter_upwards [heq α] with x hx h1
      rw [hx h1.le, (gReg_eventually _ (by linarith : 1 / 2 < ‖x‖)).eq_of_nhds]
    have hG : ∀ i, ∀ᵐ x : E2, 1 < ‖x‖ → G α i x = pd i (gReg (C.y α)) x := fun i =>
      ae_weak_eq_pd ((hess α).1 i)
        (locallyIntegrable_of_forall_isCompact_memLp h12 fun K hK => (hloc α K hK).2.1 i)
        (hyt.of_le (by norm_num)) hu
    have hH : ∀ i j, ∀ᵐ x : E2, 1 < ‖x‖ → H α i j x = pd j (pd i (gReg (C.y α))) x :=
      fun i j => ae_weak_eq_pd ((hess α).2 i j)
        (locallyIntegrable_of_forall_isCompact_memLp h12 fun K hK => (hloc α K hK).2.2 i j)
        (contDiff_one_pd hyt i) (hG i)
    have hG' := ae_all_iff.2 hG
    have hH' := ae_all_iff.2 fun i => ae_all_iff.2 (hH i)
    filter_upwards [hG', hH'] with x h1 h2 hx
    exact ⟨fun i => h1 i hx, fun i j => h2 i j hx⟩
  filter_upwards [ae_all_iff.2 one] with x hx h1 α
  exact hx α h1

/-- The mollified maps are `ε²`-close to the cone in `C²` on `{1 + ε ≤ |x| ≤ 2}`. -/
theorem plate_close (C : NLCone) {u : Fin 3 → E2 → ℝ}
    (heq : ∀ α, ∀ᵐ x : E2, 1 ≤ ‖x‖ → u α x = C.y α x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ α, ∀ x : E2, 1 + ε ≤ ‖x‖ → ‖x‖ ≤ 2 →
      |mol n (u α) x - C.y α x| ≤ 1 * ε ^ 2 ∧
      (∀ i, |pd i (mol n (u α)) x - pd i (C.y α) x| ≤ 1 * ε ^ 2) ∧
      ∀ i j, |pd i (pd j (mol n (u α))) x - pd i (pd j (C.y α)) x| ≤ 1 * ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hyt : ∀ α, ContDiff ℝ 2 (gReg (C.y α)) := fun α => contDiff_gReg (C.y_smooth α)
  have h0 := fun α => eventually_abs_mol_sub_le (hyt α).continuous hε2
  have h1 := fun α i => eventually_abs_mol_sub_le
    (continuous_pd_of_C1 ((hyt α).of_le (by norm_num)) i) hε2
  have h2 := fun α i j => eventually_abs_mol_sub_le
    (continuous_pd_of_C1 (contDiff_one_pd (hyt α) j) i) hε2
  filter_upwards [eventually_rad_lt hε, eventually_all.2 h0,
    eventually_all.2 fun α => eventually_all.2 (h1 α),
    eventually_all.2 fun α => eventually_all.2 fun i => eventually_all.2 (h2 α i)]
    with n hn H0 H1 H2 α x hx1 hx2
  have hae : ∀ᵐ y : E2, 1 ≤ ‖y‖ → u α y = gReg (C.y α) y := by
    filter_upwards [heq α] with y hy h1
    rw [hy h1, (gReg_eventually _ (by linarith : 1 / 2 < ‖y‖)).eq_of_nhds]
  have hev := mol_eventuallyEq hae n (by linarith : 1 + rad n < ‖x‖)
  have hyev : gReg (C.y α) =ᶠ[𝓝 x] C.y α := gReg_eventually _ (by linarith)
  have d1 : ∀ i, pd i (mol n (gReg (C.y α))) = mol n (pd i (gReg (C.y α))) := fun i =>
    pd_mol ((hyt α).of_le (by norm_num)) n i
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · rw [hev.eq_of_nhds, ← hyev.eq_of_nhds, one_mul]; exact H0 α x hx2
  · rw [pd_congr hev, ← pd_congr hyev, d1, one_mul]; exact H1 α i x hx2
  · rw [pd_pd_congr hev, ← pd_pd_congr hyev, d1 j, pd_mol (contDiff_one_pd (hyt α) j), one_mul]
    exact H2 α i j x hx2

/-! ### Plates: the energy of the mollified maps -/

/-- The pointwise Young inequality for the plate integrand. -/
theorem plate_young_pt {ε : ℝ} (hε : 0 < ε) (h : ℝ) (P Q : E6)
    (a b : Fin 3 → Fin 2 → Fin 2 → ℝ) :
    dO P ^ 2 + h ^ 2 * ∑ α, ∑ i, ∑ j, a α i j ^ 2 ≤
      (1 + ε) * (dO Q ^ 2 + h ^ 2 * ∑ α, ∑ i, ∑ j, b α i j ^ 2) +
      (1 + 1 / ε) * (1 + h ^ 2) * ((∑ ι, (P ι - Q ι) ^ 2) +
        ∑ α, ∑ i, ∑ j, (a α i j - b α i j) ^ 2) := by
  have hd : dist P Q ^ 2 = ∑ ι, (P ι - Q ι) ^ 2 := by
    rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.dist_eq, sq_abs]
  have h1 : dO P ^ 2 ≤ (1 + ε) * dO Q ^ 2 + (1 + 1 / ε) * dist P Q ^ 2 := by
    have hle : dO P ≤ dO Q + dist P Q := infDist_le_infDist_add_dist
    have := young hε (dO Q + dist P Q) (dO Q)
    have h0 : dO P ^ 2 ≤ (dO Q + dist P Q) ^ 2 :=
      pow_le_pow_left₀ (dO_nonneg P) hle 2
    simp only [add_sub_cancel_left] at this
    linarith
  have h2 : ∑ α, ∑ i, ∑ j, a α i j ^ 2 ≤ ∑ α, ∑ i, ∑ j,
      ((1 + ε) * b α i j ^ 2 + (1 + 1 / ε) * (a α i j - b α i j) ^ 2) :=
    Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      young hε _ _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  rw [hd] at h1
  have hS1 : 0 ≤ ∑ ι, (P ι - Q ι) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS2 : 0 ≤ ∑ α, ∑ i, ∑ j, (a α i j - b α i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _
  have hc : 0 ≤ 1 + 1 / ε := by positivity
  have hh : 0 ≤ h ^ 2 := sq_nonneg h
  have k1 := mul_le_mul_of_nonneg_left h2 hh
  have k2 : (1 + 1 / ε) * ∑ ι, (P ι - Q ι) ^ 2 ≤
      (1 + 1 / ε) * (1 + h ^ 2) * ∑ ι, (P ι - Q ι) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by nlinarith : ∑ ι, (P ι - Q ι) ^ 2 ≤
      (1 + h ^ 2) * ∑ ι, (P ι - Q ι) ^ 2) hc
    linarith [mul_assoc (1 + 1 / ε) (1 + h ^ 2) (∑ ι, (P ι - Q ι) ^ 2)]
  have k3 : h ^ 2 * ((1 + 1 / ε) * ∑ α, ∑ i, ∑ j, (a α i j - b α i j) ^ 2) ≤
      (1 + 1 / ε) * (1 + h ^ 2) * ∑ α, ∑ i, ∑ j, (a α i j - b α i j) ^ 2 := by
    have := mul_nonneg hc hS2
    nlinarith
  nlinarith

end ClampedCone.Density
