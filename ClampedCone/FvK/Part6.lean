/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.FvK.Part5
import ClampedCone.FvK.Scales
import ClampedCone.Lobe.NonNeutralFvK
/-!
# Proof of [CC] Theorem 3.1, part 6: auxiliary facts for the conclusion

Bounds on `b`, the energy as an integral, the comparison map
`ũ = fcReg C` (equal to the cone on `{|x| > 1/2}`) and its agreement with `U = χ₈ f` on
`{1 ≤ |x| ≤ 2}`, the asymptotics `log(1/h) h^{1/4} → 0`, and the arithmetic of the conclusion
(`arith_top`, `arith_ref`, `arith_mem`, `arith_charge`, `arith_final`).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff ENNReal

noncomputable section

namespace ClampedCone

theorem b_boundsM {b : E2 → E2} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) :
    ∃ B B' Z Z' : ℝ, (∀ a p, |bc b a p| ≤ B) ∧ (∀ c a p, |pd c (bc b a) p| ≤ B') ∧
      (∀ p, |rotB b p| ≤ Z) ∧ ∀ c p, |pd c (rotB b) p| ≤ Z' := by
  have hs : ∀ a, IsSmoothCc (bc b a) := fun a =>
    ⟨(EuclideanSpace.proj a : E2 →L[ℝ] ℝ).contDiff.comp hb,
      hbc.comp_left (g := fun v : E2 => v a) (by simp)⟩
  have hr : IsSmoothCc (rotB b) :=
    ⟨((hs 1).pd 0).1.sub ((hs 0).pd 1).1, ((hs 1).pd 0).2.sub ((hs 0).pd 1).2⟩
  obtain ⟨B, -, hB⟩ := exists_bound_family (fun a => (hs a).1.continuous) fun a => (hs a).2
  obtain ⟨B', -, hB'⟩ := exists_bound_family (g := fun p : Fin 2 × Fin 2 => pd p.1 (bc b p.2))
    (fun p => ((hs p.2).pd p.1).1.continuous) fun p => ((hs p.2).pd p.1).2
  obtain ⟨Z, hZ⟩ := hr.isCc.exists_bound
  obtain ⟨Z', -, hZ'⟩ := exists_bound_family (fun c => (hr.pd c).1.continuous)
    fun c => (hr.pd c).2
  exact ⟨B, B', Z, Z', hB, fun c a p => hB' (c, a) p, hZ, hZ'⟩

theorem energy_eqM {w : Fin 2 → E2 → ℝ} {f : E2 → ℝ} (hw : ∀ c, ContDiff ℝ 1 (w c))
    (hf : ContDiff ℝ 2 f) (h : ℝ) :
    energy h w f = ENNReal.ofReal (∫ x in ball 0 1, (strainSq w f x + h ^ 2 * hessSq f x)) := by
  have hc : Continuous fun x => strainSq w f x + h ^ 2 * hessSq f x :=
    (continuous_strainSq hw (hf.of_le (by norm_num))).add
      (continuous_const.mul (continuous_hessSq hf))
  have hi : IntegrableOn (fun x => strainSq w f x + h ^ 2 * hessSq f x) (ball (0 : E2) 1) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
      ball_subset_closedBall
  unfold energy
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by
    have := hessSq_nonneg f x
    have : 0 ≤ strainSq w f x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _
    positivity)]

/-- A continuous function vanishing on `{1 < |y| ≤ 2}` vanishes on the unit circle. -/
theorem eq_zero_on_sphere {g : E2 → ℝ} (hg : Continuous g)
    (h : ∀ y : E2, 1 < ‖y‖ → ‖y‖ ≤ 2 → g y = 0) {x : E2} (hx : ‖x‖ = 1) : g x = 0 := by
  have ht : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • x) atTop (𝓝 x) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).smul_const x
    simpa using this
  refine (isClosed_eq hg continuous_const).mem_of_tendsto ht
    (Eventually.of_forall fun n => h _ ?_ ?_)
  · rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith

/-- `∇(χ₈ f) = ∇ũ` on `{1 ≤ |x| ≤ 2}`, `ũ = fcReg C`. -/
theorem pd_extF_eq_fcReg {C : FvKCone} {w : Fin 2 → E2 → ℝ} {f : E2 → ℝ} (h : Admissible C w f)
    {x : E2} (h1 : 1 ≤ ‖x‖) (h2 : ‖x‖ ≤ 2) (a : Fin 2) :
    pd a (extF f) x = pd a (fcReg C) x := by
  have hgt : ∀ y : E2, 1 < ‖y‖ → ‖y‖ ≤ 2 → pd a (extF f) y - pd a (fcReg C) y = 0 :=
    fun y hy1 hy2 => by
    have e : extF f =ᶠ[𝓝 y] fcReg C :=
      ((extF_eventually (by linarith : ‖y‖ < 4)).trans (adm_eventually h hy1).1).trans
        (fcReg_eventually C (by linarith)).symm
    rw [pd_congr e, sub_self]
  have hc : Continuous fun y => pd a (extF f) y - pd a (fcReg C) y :=
    (continuous_pd_of_C1 ((contDiff_extF h.f_smooth).1.of_le (by norm_num)) a).sub
      (continuous_pd_of_C1 ((contDiff_fcReg C).of_le (by norm_num)) a)
  rcases eq_or_lt_of_le h1 with he | hlt
  · exact sub_eq_zero.1 (eq_zero_on_sphere hc hgt he.symm)
  · exact sub_eq_zero.1 (hgt x hlt h2)

/-- `|D²ũ| ≤ K` on `{1 ≤ |x| ≤ 2}`. -/
theorem fcReg_hess_le (C : FvKCone) : ∃ K, 0 ≤ K ∧ ∀ x : E2, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 →
    ∀ a c, |pd a (pd c (fcReg C)) x| ≤ K := by
  obtain ⟨K, hK0, hK⟩ := cone_bounds C
  refine ⟨K, hK0, fun x h1 h2 a c => ?_⟩
  rw [pd_pd_congr (fcReg_eventually C (by linarith))]
  exact (hK x ⟨h1, by linarith⟩).2.2.1 a c

/-- `log(1/h) h^{1/4} → 0` as `h → 0⁺`. -/
theorem tendsto_log_mul_rpow_quarter :
    Tendsto (fun h : ℝ => log (1 / h) * h ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 4) (by norm_num)).neg
  rw [neg_zero] at this
  refine this.congr fun h => ?_
  simp [one_div, Real.log_inv]

theorem tendsto_log_one_div :
    Tendsto (fun h : ℝ => log (1 / h)) (𝓝[>] 0) atTop := by
  have := tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  refine this.congr fun h => ?_
  simp [one_div, Real.log_inv]

/-- `h · 2^{k₁} 4^{j₂} ≤ h^{1/4}`. -/
theorem mul_pow_le_rpow {h : ℝ} (hh : 0 < h) {k₁ j₂ : ℕ} (hk : (2 : ℝ) ^ k₁ ≤ h ^ (-(1 / 2 : ℝ)))
    (hj : (4 : ℝ) ^ j₂ ≤ h ^ (-(1 / 4 : ℝ))) : h * (2 ^ k₁ * 4 ^ j₂) ≤ h ^ (1 / 4 : ℝ) := by
  have e : h ^ (1 / 4 : ℝ) = h * (h ^ (-(1 / 2 : ℝ)) * h ^ (-(1 / 4 : ℝ))) := by
    rw [← rpow_add hh, ← rpow_one_add' hh.le (by norm_num)]; norm_num
  rw [e]
  have : 0 ≤ (2 : ℝ) ^ k₁ := by positivity
  gcongr


/-! ### Arithmetic of the final assembly -/

theorem arith_top {A1 K Cext c L H q C₂ lam : ℝ} (hA1 : 0 ≤ A1) (hCext0 : 0 ≤ Cext)
    (hc1 : c ≤ 1) (hL1 : 1 ≤ L) (hHL : H ≤ c * L + Cext) (hq0 : 0 ≤ q) (hqL : q * L ≤ 1 / C₂)
    (hC₂ : 4 * A1 * (5 + 5 * Cext + 256 * K ^ 2) / lam ≤ C₂) (hC₂1 : 1 ≤ C₂) (hlam : 0 < lam) :
    A1 * q * (5 * H + 256 * K ^ 2) ≤ lam / 4 := by
  set X := 5 + 5 * Cext + 256 * K ^ 2
  have hL0 : 0 < L := by linarith
  have h5 : 5 * H + 256 * K ^ 2 ≤ L * X := by
    have a1 : c * L ≤ L := mul_le_of_le_one_left hL0.le hc1
    have a2 : Cext ≤ Cext * L := le_mul_of_one_le_right hCext0 hL1
    have a3 : K ^ 2 ≤ K ^ 2 * L := le_mul_of_one_le_right (sq_nonneg K) hL1
    have e : L * X = 5 * L + 5 * (Cext * L) + 256 * (K ^ 2 * L) := by simp only [X]; ring
    linarith
  have hX : 0 ≤ X := by positivity
  calc A1 * q * (5 * H + 256 * K ^ 2) ≤ A1 * q * (L * X) :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg hA1 hq0)
    _ = A1 * X * (q * L) := by ring
    _ ≤ A1 * X * (1 / C₂) := mul_le_mul_of_nonneg_left hqL (mul_nonneg hA1 hX)
    _ ≤ lam / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        have := (div_le_iff₀ hlam).1 hC₂
        linarith

theorem arith_ref {A2 Cext c L H q C₂ lam : ℝ} (hA2 : 0 ≤ A2) (hCext0 : 0 ≤ Cext)
    (hc1 : c ≤ 1) (hL1 : 1 ≤ L) (hHL : H ≤ c * L + Cext) (hq0 : 0 ≤ q) (hqL : q * L ≤ 1 / C₂)
    (hC₂ : 8 * A2 * (1 + Cext) / lam ≤ C₂) (hC₂1 : 1 ≤ C₂) (hlam : 0 < lam) :
    A2 * q * H ≤ lam / 8 := by
  have hL0 : 0 < L := by linarith
  have h5 : H ≤ L * (1 + Cext) := by
    have a1 : c * L ≤ L := mul_le_of_le_one_left hL0.le hc1
    have a2 : Cext ≤ Cext * L := le_mul_of_one_le_right hCext0 hL1
    linarith
  calc A2 * q * H ≤ A2 * q * (L * (1 + Cext)) := mul_le_mul_of_nonneg_left h5 (mul_nonneg hA2 hq0)
    _ = A2 * (1 + Cext) * (q * L) := by ring
    _ ≤ A2 * (1 + Cext) * (1 / C₂) := mul_le_mul_of_nonneg_left hqL (by positivity)
    _ ≤ lam / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        have := (div_le_iff₀ hlam).1 hC₂
        linarith

theorem arith_mem {A3 S h c L t δ lam : ℝ} (hA3 : 0 ≤ A3) (_hc : 0 ≤ c) (hh : 0 < h)
    (hL1 : 1 ≤ L) (hSle : S ≤ h * (√c * √L)) (ht0 : 0 ≤ t) (ht : h * t ≤ h ^ (1 / 4 : ℝ))
    (hE : L * h ^ (1 / 4 : ℝ) < δ) (hδ : δ = lam / (8 * (A3 * √c + 1))) (hlam : 0 < lam) :
    A3 * S * t ≤ lam / 8 := by
  have hsL : √L ≤ L := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hr0 : 0 ≤ h ^ (1 / 4 : ℝ) := by positivity
  have hsc : 0 ≤ √c := Real.sqrt_nonneg c
  calc A3 * S * t ≤ A3 * (h * (√c * √L)) * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSle hA3) ht0
    _ = A3 * √c * √L * (h * t) := by ring
    _ ≤ A3 * √c * L * h ^ (1 / 4 : ℝ) := by
        have := mul_le_mul hsL ht (by positivity) (by linarith)
        have h0 : 0 ≤ A3 * √c := mul_nonneg hA3 hsc
        calc A3 * √c * √L * (h * t) = A3 * √c * (√L * (h * t)) := by ring
          _ ≤ A3 * √c * (L * h ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left this h0
          _ = _ := by ring
    _ = A3 * √c * (L * h ^ (1 / 4 : ℝ)) := by ring
    _ ≤ A3 * √c * δ := mul_le_mul_of_nonneg_left hE.le (mul_nonneg hA3 hsc)
    _ ≤ lam / 8 := by
        rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 0 ≤ A3 * √c := mul_nonneg hA3 hsc
        nlinarith

theorem arith_charge {Cch c L H Cext card lam : ℝ} (hCch0 : 0 ≤ Cch) (hlam : 0 < lam)
    (hL0 : 0 < L) (hHL : H ≤ c * L + Cext) (hc2 : c ≤ lam / (320 * (Cch + 1)))
    (hLb : 320 * Cch * (Cext + 1) / lam ≤ L) (hcard : L / 20 ≤ card) :
    Cch * (H + 1) ≤ card * (lam / 8) := by
  have e1 : Cch * c ≤ lam / 320 := by
    calc Cch * c ≤ Cch * (lam / (320 * (Cch + 1))) := mul_le_mul_of_nonneg_left hc2 hCch0
      _ ≤ lam / 320 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have e2 : Cch * (Cext + 1) ≤ L * lam / 320 := by
    have := (div_le_iff₀ hlam).1 hLb
    linarith
  have e3 : Cch * (H + 1) ≤ Cch * c * L + Cch * (Cext + 1) := by
    have := mul_le_mul_of_nonneg_left hHL hCch0
    have e : Cch * c * L + Cch * (Cext + 1) = Cch * (c * L + Cext) + Cch := by ring
    have e' : Cch * (H + 1) = Cch * H + Cch := by ring
    linarith
  have e4 : Cch * c * L ≤ lam / 320 * L := mul_le_mul_of_nonneg_right e1 hL0.le
  have e5 : L / 20 * (lam / 8) ≤ card * (lam / 8) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have e6 : lam / 320 * L + L * lam / 320 = L / 20 * (lam / 8) := by ring
  linarith

theorem arith_final {Q c lam L H Cext k : ℝ} (hQ : 0 ≤ Q) (hlam : 0 < lam) (hL0 : 0 < L)
    (hc3 : c ≤ 9 * lam ^ 2 / (256 * (Q + 1))) (hLb : 256 * (Q * Cext + 1) / (9 * lam ^ 2) ≤ L)
    (hk1 : L ≤ 2 * (k + 1)) (hfin : 9 / 64 * lam ^ 2 * (k + 1) ≤ Q * H)
    (hHL : H ≤ c * L + Cext) : False := by
  have hQc : Q * c ≤ 9 * lam ^ 2 / 256 := by
    calc Q * c ≤ Q * (9 * lam ^ 2 / (256 * (Q + 1))) := mul_le_mul_of_nonneg_left hc3 hQ
      _ ≤ 9 * lam ^ 2 / 256 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [sq_nonneg lam]
  have hbig : Q * Cext + 1 ≤ 9 * lam ^ 2 / 256 * L := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 9 * lam ^ 2)).1 hLb
    linarith
  have h1 : 9 / 128 * lam ^ 2 * L ≤ Q * H := by
    have : 9 / 128 * lam ^ 2 * L ≤ 9 / 64 * lam ^ 2 * (k + 1) := by
      have := mul_le_mul_of_nonneg_left hk1 (by positivity : (0 : ℝ) ≤ 9 / 128 * lam ^ 2)
      linarith
    exact this.trans hfin
  have h2 : Q * H ≤ Q * c * L + Q * Cext := by
    have := mul_le_mul_of_nonneg_left hHL hQ; linarith
  have h3 : Q * c * L ≤ 9 * lam ^ 2 / 256 * L := mul_le_mul_of_nonneg_right hQc hL0.le
  have e : 9 / 128 * lam ^ 2 * L = 2 * (9 * lam ^ 2 / 256 * L) := by ring
  linarith

end ClampedCone
