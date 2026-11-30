/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.OneStepBasic
/-!
# Translation and second-order mollification estimates (for [CC] Lemma 4.4(iv))

`∫ |φ(x - z) - φ(x)|² ≤ |z|² ∫ |∇φ|²` for `φ ∈ C¹_c` (`integral_sq_sub_translate_le`), and,
since `ω_n` is even, the second-order bound `‖ψ - ω_n * ψ‖² ≤ (ε_n/4)⁴/4 ‖D²ψ‖²` for `ψ ∈ C²_c`
(`integral_sq_sub_mollStep_le_two`), used in [CC] Lemma 4.4(iv).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

namespace Charge

/-- Jensen on `(0, 1]`. -/
theorem sq_setIntegral_Ioc_le {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ t in Ioc (0 : ℝ) 1, h t) ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1, h t ^ 2 := by
  set c := ∫ t in Ioc (0 : ℝ) 1, h t
  have i1 : IntegrableOn h (Ioc 0 1) := hh.integrableOn_Ioc
  have i2 : IntegrableOn (fun t => h t ^ 2) (Ioc 0 1) := (hh.pow 2).integrableOn_Ioc
  have i3 : IntegrableOn (fun _ : ℝ => c ^ 2) (Ioc 0 1) := continuous_const.integrableOn_Ioc
  have h0 : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, (h t - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun t _ => sq_nonneg _
  have e : ∫ t in Ioc (0 : ℝ) 1, (h t - c) ^ 2 = (∫ t in Ioc (0 : ℝ) 1, h t ^ 2) - c ^ 2 := by
    have : (fun t => (h t - c) ^ 2) = fun t => h t ^ 2 - 2 * c * h t + c ^ 2 := by
      funext t; ring
    have i4 : IntegrableOn (fun t => h t ^ 2 - 2 * c * h t) (Ioc 0 1) := i2.sub (i1.const_mul _)
    rw [this, integral_add i4 i3, integral_sub i2 (i1.const_mul _), integral_const_mul,
      setIntegral_const]
    simp [c]
    ring
  linarith

theorem integrable_pd_sq {f : E2 → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (k : Fin 2) : Integrable fun x => pd k f x ^ 2 := by
  have h0 : HasCompactSupport fun x => pd k f x ^ 2 :=
    (hasCompactSupport_pd hfc k).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have c0 : Continuous fun x => pd k f x ^ 2 := (continuous_pd_of_C1 hf k).pow 2
  exact c0.integrable_of_hasCompactSupport h0

theorem integrable_gradSq {f : E2 → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable fun x => pd 0 f x ^ 2 + pd 1 f x ^ 2 := by
  have h0 : HasCompactSupport fun x => pd 0 f x ^ 2 :=
    (hasCompactSupport_pd hfc 0).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have h1 : HasCompactSupport fun x => pd 1 f x ^ 2 :=
    (hasCompactSupport_pd hfc 1).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have c0 : Continuous fun x => pd 0 f x ^ 2 := (continuous_pd_of_C1 hf 0).pow 2
  have c1 : Continuous fun x => pd 1 f x ^ 2 := (continuous_pd_of_C1 hf 1).pow 2
  exact (c0.integrable_of_hasCompactSupport h0).add (c1.integrable_of_hasCompactSupport h1)

/-- The translation estimate `∫ |φ(x - z) - φ(x)|² ≤ |z|² ∫ |∇φ|²`. -/
theorem integral_sq_sub_translate_le {φ : E2 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (z : E2) :
    ∫ x, (φ (x - z) - φ x) ^ 2 ≤ ‖z‖ ^ 2 * ∫ x, (pd 0 φ x ^ 2 + pd 1 φ x ^ 2) := by
  set g : E2 → ℝ := fun x => pd 0 φ x ^ 2 + pd 1 φ x ^ 2
  have cg : Continuous g :=
    ((continuous_pd_of_C1 hφ 0).pow 2).add ((continuous_pd_of_C1 hφ 1).pow 2)
  have ig : Integrable g := integrable_gradSq hφ hφc
  have cdφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  -- pointwise, by the fundamental theorem of calculus and Jensen
  have hpt : ∀ x, (φ (x - z) - φ x) ^ 2 ≤ ‖z‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, g (x - t • z) := by
    intro x
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (x - t • z)) (fderiv ℝ φ (x - t • z) (-z)) t :=
      fun t => by
        have h1 : HasDerivAt (fun t : ℝ => x - t • z) (-z) t := by
          simpa using ((hasDerivAt_id t).smul_const z).const_sub x
        exact ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h1
    have hcont : Continuous fun t : ℝ => fderiv ℝ φ (x - t • z) (-z) :=
      (cdφ.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hcont.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, sub_zero] at hftc
    rw [intervalIntegral.integral_of_le zero_le_one] at hftc
    rw [← hftc]
    calc (∫ t in Ioc (0 : ℝ) 1, fderiv ℝ φ (x - t • z) (-z)) ^ 2
        ≤ ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ φ (x - t • z) (-z) ^ 2 := sq_setIntegral_Ioc_le hcont
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖z‖ ^ 2 * g (x - t • z) := by
          refine setIntegral_mono_on (hcont.pow 2).integrableOn_Ioc
            ((continuous_const.mul (cg.comp (continuous_const.sub
              (continuous_id.smul continuous_const)))).integrableOn_Ioc) measurableSet_Ioc
            fun t _ => ?_
          have := sq_fderiv_apply_le (φ := φ) (x - t • z) (-z)
          rwa [norm_neg] at this
      _ = ‖z‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, g (x - t • z) := integral_const_mul _ _
  -- integrability on the product
  have cF : Continuous fun p : E2 × ℝ => g (p.1 - p.2 • z) :=
    cg.comp (continuous_fst.sub (continuous_snd.smul continuous_const))
  have iF : Integrable (fun p : E2 × ℝ => g (p.1 - p.2 • z))
      ((volume : Measure E2).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [integrable_prod_iff' cF.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t => ig.comp_sub_right (t • z), ?_⟩
    have : (fun t : ℝ => ∫ x, ‖g (x - t • z)‖) = fun _ => ∫ x, ‖g x‖ := by
      funext t; exact integral_sub_right_eq_self (fun x => ‖g x‖) (t • z)
    simp only at this ⊢
    rw [this]
    exact integrable_const _
  calc ∫ x, (φ (x - z) - φ x) ^ 2 ≤ ∫ x, ‖z‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, g (x - t • z) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
          (iF.integral_prod_left.const_mul _) (Eventually.of_forall hpt)
    _ = ‖z‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ∫ x, g (x - t • z) := by
        rw [integral_const_mul, integral_integral_swap (f := fun x t => g (x - t • z)) iF]
    _ = ‖z‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ∫ x, g x := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        exact integral_sub_right_eq_self g (t • z)
    _ = ‖z‖ ^ 2 * ∫ x, g x := by
        rw [setIntegral_const]
        simp

theorem pd_translate {φ : E2 → ℝ} (y : E2) (k : Fin 2) (x : E2) :
    pd k (fun x => φ (x + y)) x = pd k φ (x + y) := by
  unfold pd; rw [fderiv_comp_add_right]

/-- Second-order estimate for an even kernel: `‖ψ - ω_n * ψ‖² ≤ (ε_n/4)⁴/4 ‖D²ψ‖²`. -/
theorem integral_sq_sub_mollStep_le_two (ker : Kernel) (n : ℕ) {ψ : E2 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, (ψ x - mollStep ker n ψ x) ^ 2 ≤
      (epsM n / 4) ^ 4 / 4 * ∫ x, ∑ k : Fin 2, (pd 0 (pd k ψ) x ^ 2 + pd 1 (pd k ψ) x ^ 2) := by
  set K := ker.scaled n
  set r := epsM n / 4
  have hr : 0 ≤ r := by unfold r; linarith [epsM_pos n]
  have cK : Continuous K := ker.continuous_scaled n
  have sK : HasCompactSupport K := ker.hasCompactSupport_scaled n
  have K0 : ∀ y, 0 ≤ K y := ker.scaled_nonneg n
  have K1 : ∫ y, K y = 1 := ker.integral_scaled n
  have cψ := hψ.continuous
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  set S2 := ∫ x, ∑ k : Fin 2, (pd 0 (pd k ψ) x ^ 2 + pd 1 (pd k ψ) x ^ 2)
  have S20 : 0 ≤ S2 := integral_nonneg fun x => Finset.sum_nonneg fun k _ => by positivity
  set D : E2 → E2 → ℝ := fun x y => ψ (x - y) + ψ (x + y) - 2 * ψ x
  have cD : Continuous fun p : E2 × E2 => D p.1 p.2 :=
    ((cψ.comp (continuous_fst.sub continuous_snd)).add (cψ.comp (continuous_fst.add
      continuous_snd))).sub (continuous_const.mul (cψ.comp continuous_fst))
  have iK : ∀ {h : E2 → ℝ}, Continuous h → Integrable fun y => K y * h y := fun hh =>
    (cK.mul hh).integrable_of_hasCompactSupport sK.mul_right
  -- (1) representation, using the evenness of the kernel
  have e1 : ∀ x, ψ x - mollStep ker n ψ x = -(1 / 2) * ∫ y, K y * D x y := by
    intro x
    have m1 : mollStep ker n ψ x = ∫ y, K y * ψ (x - y) := rfl
    have m2 : ∫ y, K y * ψ (x + y) = ∫ y, K y * ψ (x - y) := by
      rw [← integral_neg_eq_self (fun y => K y * ψ (x + y))]
      congr 1; funext y
      rw [show K (-y) = K y from scaled_even ker n y, ← sub_eq_add_neg]
    have i1 : Integrable fun y => K y * ψ (x - y) :=
      iK (cψ.comp (continuous_const.sub continuous_id))
    have i2 : Integrable fun y => K y * ψ (x + y) :=
      iK (cψ.comp (continuous_const.add continuous_id))
    have i3 : Integrable fun y => 2 * ψ x * K y :=
      (cK.integrable_of_hasCompactSupport sK).const_mul _
    have j : Integrable fun y => K y * ψ (x - y) + K y * ψ (x + y) := i1.add i2
    have e : (fun y => K y * D x y) =
        fun y => K y * ψ (x - y) + K y * ψ (x + y) - 2 * ψ x * K y := by
      funext y; simp only [D]; ring
    rw [e, integral_sub j i3, integral_add i1 i2, integral_const_mul, K1, m2, ← m1]
    ring
  -- (2) Jensen for the probability density `K`
  have e2 : ∀ x, (ψ x - mollStep ker n ψ x) ^ 2 ≤ 1 / 4 * ∫ y, K y * D x y ^ 2 := by
    intro x
    have cDx : Continuous (D x) := cD.comp (continuous_const.prodMk continuous_id)
    have h := integral_cov (w := K) (p := D x) (q := D x) (cK.integrable_of_hasCompactSupport sK)
      K1 (iK cDx) (iK cDx) (iK (cDx.mul cDx))
    have h0 : 0 ≤ ∫ y, K y * ((D x y - ∫ z, K z * D x z) * (D x y - ∫ z, K z * D x z)) :=
      integral_nonneg fun y => mul_nonneg (K0 y) (mul_self_nonneg _)
    rw [e1 x]
    have e : (fun y => K y * D x y ^ 2) = fun y => K y * (D x y * D x y) := by funext y; ring
    have : (∫ y, K y * D x y) ^ 2 ≤ ∫ y, K y * D x y ^ 2 := by rw [e]; nlinarith [h, h0]
    nlinarith
  -- (4) the second difference, by the translation estimate twice
  have e4 : ∀ y, ∫ x, D x y ^ 2 ≤ ‖y‖ ^ 4 * S2 := by
    intro y
    set g : E2 → ℝ := fun x => ψ x - ψ (x + y)
    have dψ : Differentiable ℝ ψ := hψ1.differentiable one_ne_zero
    have hg : ContDiff ℝ 1 g := hψ1.sub (hψ1.comp (contDiff_id.add contDiff_const))
    have hgc : HasCompactSupport g := hψc.sub (hψc.comp_homeomorph (Homeomorph.addRight y))
    have hD : ∀ x, D x y = g (x - y) - g x := fun x => by simp only [D, g, sub_add_cancel]; ring
    have hpg : ∀ k x, pd k g x = pd k ψ x - pd k ψ (x + y) := fun k x => by
      rw [show g = fun x => ψ x - ψ (x + y) from rfl,
        pd_sub (f := ψ) (g := fun x => ψ (x + y)) dψ (dψ.comp (differentiable_id.add_const y)),
        pd_translate]
    have t1 := integral_sq_sub_translate_le hg hgc y
    have t2 : ∀ k : Fin 2, ∫ x, pd k g x ^ 2 ≤
        ‖y‖ ^ 2 * ∫ x, (pd 0 (pd k ψ) x ^ 2 + pd 1 (pd k ψ) x ^ 2) := by
      intro k
      have := integral_sq_sub_translate_le (contDiff_one_pd hψ k) (hasCompactSupport_pd hψc k) y
      calc ∫ x, pd k g x ^ 2 = ∫ x, (pd k ψ (x - y) - pd k ψ x) ^ 2 := by
            simp_rw [hpg]
            rw [← integral_sub_right_eq_self (fun x => (pd k ψ x - pd k ψ (x + y)) ^ 2) y]
            simp only [sub_add_cancel]
        _ ≤ _ := this
    have ipg : ∀ k, Integrable fun x => pd k g x ^ 2 := fun k => integrable_pd_sq hg hgc k
    have iS : ∀ k : Fin 2, Integrable fun x => (pd 0 (pd k ψ) x ^ 2 + pd 1 (pd k ψ) x ^ 2) :=
      fun k => integrable_gradSq (contDiff_one_pd hψ k) (hasCompactSupport_pd hψc k)
    have y2 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
    calc ∫ x, D x y ^ 2 = ∫ x, (g (x - y) - g x) ^ 2 := by simp_rw [hD]
      _ ≤ ‖y‖ ^ 2 * ∫ x, (pd 0 g x ^ 2 + pd 1 g x ^ 2) := t1
      _ = ‖y‖ ^ 2 * ((∫ x, pd 0 g x ^ 2) + ∫ x, pd 1 g x ^ 2) := by
          rw [integral_add (ipg 0) (ipg 1)]
      _ ≤ ‖y‖ ^ 2 * (‖y‖ ^ 2 * (∫ x, (pd 0 (pd 0 ψ) x ^ 2 + pd 1 (pd 0 ψ) x ^ 2)) +
            ‖y‖ ^ 2 * ∫ x, (pd 0 (pd 1 ψ) x ^ 2 + pd 1 (pd 1 ψ) x ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add (t2 0) (t2 1)) y2
      _ = ‖y‖ ^ 4 * S2 := by
          simp only [S2]
          rw [integral_finsetSum _ fun k _ => iS k, Fin.sum_univ_two]
          ring
  -- (3) Fubini and (5) the support of the kernel
  set F : E2 × E2 → ℝ := fun p => K p.2 * D p.1 p.2 ^ 2
  have cF : Continuous F := (cK.comp continuous_snd).mul (cD.pow 2)
  have sF : HasCompactSupport F := by
    refine HasCompactSupport.intro ((hψc.isCompact.cthickening (r := r)).prod
      (isCompact_closedBall (0 : E2) r)) ?_
    rintro ⟨x, y⟩ hxy
    simp only [F]
    by_cases hy : y ∈ closedBall (0 : E2) r
    · have hx : x ∉ cthickening r (tsupport ψ) := fun h => hxy ⟨h, hy⟩
      have hy' : ‖y‖ ≤ r := mem_closedBall_zero_iff.1 hy
      have z1 : ψ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (self_subset_cthickening _ h)
      have z2 : ψ (x - y) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (mem_cthickening_of_dist_le x (x - y) r _ h
          (by rw [dist_eq_norm, sub_sub_cancel]; exact hy'))
      have z3 : ψ (x + y) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (mem_cthickening_of_dist_le x (x + y) r _ h
          (by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]; exact hy'))
      simp [D, z1, z2, z3]
    · rw [show K y = 0 from ker.scaled_eq_zero n (le_of_lt (not_le.1 (by simpa using hy)))]
      ring
  have iF : Integrable F ((volume : Measure E2).prod volume) :=
    cF.integrable_of_hasCompactSupport sF
  have cN : Continuous fun y : E2 => ‖y‖ ^ 4 * S2 := (continuous_norm.pow 4).mul continuous_const
  calc ∫ x, (ψ x - mollStep ker n ψ x) ^ 2 ≤ ∫ x, 1 / 4 * ∫ y, K y * D x y ^ 2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
          (iF.integral_prod_left.const_mul _) (Eventually.of_forall e2)
    _ = 1 / 4 * ∫ y, K y * ∫ x, D x y ^ 2 := by
        rw [integral_const_mul, integral_integral_swap_of_hasCompactSupport
          (f := fun x y => K y * D x y ^ 2) cF sF]
        congr 1; congr 1; funext y
        exact integral_const_mul _ _
    _ ≤ 1 / 4 * ∫ y, K y * (‖y‖ ^ 4 * S2) := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Eventually.of_forall fun y =>
          mul_nonneg (K0 y) (integral_nonneg fun x => sq_nonneg _)) (iK cN)
          (Eventually.of_forall fun y => mul_le_mul_of_nonneg_left (e4 y) (K0 y))) (by norm_num)
    _ ≤ 1 / 4 * ∫ y, K y * (r ^ 4 * S2) := by
        refine mul_le_mul_of_nonneg_left (integral_mono (iK cN) (iK continuous_const)
          fun y => ?_) (by norm_num)
        by_cases hy : ‖y‖ < r
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hy.le 4) S20) (K0 y)
        · simp only
          rw [show K y = 0 from ker.scaled_eq_zero n (not_lt.1 hy)]
          simp
    _ = r ^ 4 / 4 * S2 := by
        rw [integral_mul_const, K1]; ring

end Charge

end ClampedCone
