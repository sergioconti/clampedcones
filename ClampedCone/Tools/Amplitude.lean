/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.MollifierBasic
/-!
# Hessian amplitude and variance ([CC] Lemma 4.1)

`hess_cov_le_varB`: the three bounds of [CC] Lemma 4.1 for `u_m = P_{[m,N)} u`, from the bounds
(K2), (K3) on the cumulative kernel `Ω_m`; before it, elementary estimates on balls and the
covariance identity under a probability kernel.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

namespace Conv

/-! ### Bounds on balls -/

theorem volume_ball_real (x : E2) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball x r) = r ^ 2 * π := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal pi_pos.le]

theorem integrableOn_ball_of_continuous {h : E2 → ℝ} (hh : Continuous h) (x : E2) (ρ : ℝ) :
    IntegrableOn h (ball x ρ) :=
  (hh.continuousOn.integrableOn_compact (isCompact_closedBall x ρ)).mono_set
    ball_subset_closedBall

/-- `|ψ * h(x)| ≤ S ∫_{B_ρ(x)} |h|` if `|ψ| ≤ S` and `ψ = 0` off `B_ρ`. -/
theorem abs_conv_le_setIntegral {ψ h : E2 → ℝ} {S ρ : ℝ} (hψ : Continuous ψ)
    (hψS : ∀ z, |ψ z| ≤ S) (hψρ : ∀ z, ρ ≤ ‖z‖ → ψ z = 0) (hh : Continuous h) (x : E2) :
    |conv ψ h x| ≤ S * ∫ y in ball x ρ, |h y| := by
  rw [conv_eq_swap, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x ρ)]
  · refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ ?_ measurableSet_ball fun y _ => ?_
    · exact integrableOn_ball_of_continuous
        ((hψ.comp (continuous_const.sub continuous_id)).mul hh).abs x ρ
    · exact integrableOn_ball_of_continuous (continuous_const.mul hh.abs) x ρ
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hψS _) (abs_nonneg _)
  · intro y hy
    rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hy
    rw [hψρ _ hy, zero_mul]

/-- Cauchy–Schwarz on a ball: `(∫_B |h|)² ≤ |B| ∫_B h²`. -/
theorem sq_setIntegral_abs_le {h : E2 → ℝ} (hh : Continuous h) (x : E2) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ y in ball x ρ, |h y|) ^ 2 ≤ volume.real (ball x ρ) * ∫ y in ball x ρ, h y ^ 2 := by
  set V := volume.real (ball x ρ)
  have hV : 0 < V := by
    rw [show V = ρ ^ 2 * π from volume_ball_real x hρ.le]; positivity
  have hJ := sq_integral_weight_le (μ := volume.restrict (ball x ρ)) (w := fun _ => V⁻¹)
    (f := fun y => |h y|) (fun _ => (inv_pos.2 hV).le) (by
      rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
      exact mul_inv_cancel₀ hV.ne')
    (integrableOn_const (measure_ball_lt_top).ne)
    (integrableOn_ball_of_continuous (continuous_const.mul hh.abs) x ρ)
    (integrableOn_ball_of_continuous (continuous_const.mul (hh.abs.pow 2)) x ρ)
  rw [integral_const_mul, integral_const_mul] at hJ
  simp only [sq_abs] at hJ
  rw [mul_pow] at hJ
  have h2 : (V⁻¹) ^ 2 * (∫ y in ball x ρ, |h y|) ^ 2 * V ^ 2 ≤
      V⁻¹ * (∫ y in ball x ρ, h y ^ 2) * V ^ 2 :=
    mul_le_mul_of_nonneg_right hJ (by positivity)
  have e1 : (V⁻¹) ^ 2 * (∫ y in ball x ρ, |h y|) ^ 2 * V ^ 2 = (∫ y in ball x ρ, |h y|) ^ 2 := by
    field_simp
  have e2 : V⁻¹ * (∫ y in ball x ρ, h y ^ 2) * V ^ 2 = V * ∫ y in ball x ρ, h y ^ 2 := by
    field_simp
  linarith

/-- `∫_B |h₁ h₂| ≤ ½ (∫_B h₁² + ∫_B h₂²)`. -/
theorem setIntegral_abs_mul_le {h₁ h₂ : E2 → ℝ} (h₁c : Continuous h₁) (h₂c : Continuous h₂)
    (x : E2) (ρ : ℝ) :
    ∫ y in ball x ρ, |h₁ y * h₂ y| ≤
      ((∫ y in ball x ρ, h₁ y ^ 2) + ∫ y in ball x ρ, h₂ y ^ 2) / 2 := by
  rw [← integral_add (f := fun y => h₁ y ^ 2) (g := fun y => h₂ y ^ 2)
    (integrableOn_ball_of_continuous (h := fun y => h₁ y ^ 2) (h₁c.pow 2) x ρ)
    (integrableOn_ball_of_continuous (h := fun y => h₂ y ^ 2) (h₂c.pow 2) x ρ), ← integral_div]
  refine setIntegral_mono_on (integrableOn_ball_of_continuous (h₁c.mul h₂c).abs x ρ)
    (integrableOn_ball_of_continuous (((h₁c.pow 2).add (h₂c.pow 2)).div_const 2) x ρ)
    measurableSet_ball fun y _ => ?_
  rw [abs_mul]
  nlinarith [sq_nonneg (|h₁ y| - |h₂ y|), sq_abs (h₁ y), sq_abs (h₂ y)]

/-- `(∫_B |h₁|)(∫_B |h₂|) ≤ |B|/2 (∫_B h₁² + ∫_B h₂²)`. -/
theorem setIntegral_abs_mul_setIntegral_abs_le {h₁ h₂ : E2 → ℝ} (h₁c : Continuous h₁)
    (h₂c : Continuous h₂) (x : E2) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ y in ball x ρ, |h₁ y|) * (∫ y in ball x ρ, |h₂ y|) ≤
      volume.real (ball x ρ) / 2 * ((∫ y in ball x ρ, h₁ y ^ 2) + ∫ y in ball x ρ, h₂ y ^ 2) := by
  have a := sq_setIntegral_abs_le h₁c x hρ
  have b := sq_setIntegral_abs_le h₂c x hρ
  nlinarith [sq_nonneg ((∫ y in ball x ρ, |h₁ y|) - ∫ y in ball x ρ, |h₂ y|)]

theorem fderiv_eq_zero_of_eq_zero {ψ : E2 → ℝ} {ρ : ℝ} (h : ∀ z, ρ ≤ ‖z‖ → ψ z = 0) {z : E2}
    (hz : ρ < ‖z‖) : fderiv ℝ ψ z = 0 := by
  have : ψ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with z' hz'
    exact h z' (le_of_lt hz')
  rw [this.fderiv_eq]; simp

theorem pd_const' (c : ℝ) (i : Fin 2) (x : E2) : pd i (fun _ => c) x = 0 := by
  unfold pd; simp

/-- `∂ᵢ(Ω * F) = ∂ᵢΩ * (F - c)` for a probability kernel `Ω` and any constant `c`. -/
theorem pd_conv_sub_const {Ω F : E2 → ℝ} (hΩ : ContDiff ℝ ∞ Ω) (hΩc : HasCompactSupport Ω)
    (hΩ1 : ∫ z, Ω z = 1) (hF : Continuous F) (c : ℝ) (i : Fin 2) (x : E2) :
    pd i (conv Ω F) x = conv (pd i Ω) (fun y => F y - c) x := by
  have hΩ1' : ContDiff ℝ 1 Ω := hΩ.of_le (by simp)
  have hpc : Continuous (pd i Ω) := continuous_pd_of_C1 hΩ1' i
  have hpcc : HasCompactSupport (pd i Ω) := hasCompactSupport_pd hΩc i
  rw [conv_sub hpc hpcc hF continuous_const, ← pd_conv_left hΩ1' hΩc hF,
    ← pd_conv_left hΩ1' hΩc continuous_const]
  have : conv Ω (fun _ => c) = fun _ => c := funext fun y => conv_const hΩ1 c y
  rw [this, pd_const', sub_zero]

/-- The covariance under a probability kernel does not change when constants are subtracted. -/
theorem conv_cov_identity {Ω f g : E2 → ℝ} (hΩ : Continuous Ω) (hΩc : HasCompactSupport Ω)
    (hΩ1 : ∫ z, Ω z = 1) (hf : Continuous f) (hg : Continuous g) (c d : ℝ) (x : E2) :
    conv Ω (fun y => f y * g y) x - conv Ω f x * conv Ω g x =
      conv Ω (fun y => (f y - c) * (g y - d)) x -
        conv Ω (fun y => f y - c) x * conv Ω (fun y => g y - d) x := by
  have e1 : conv Ω (fun y => f y - c) x = conv Ω f x - c := by
    rw [conv_sub hΩ hΩc hf continuous_const, conv_const hΩ1]
  have e2 : conv Ω (fun y => g y - d) x = conv Ω g x - d := by
    rw [conv_sub hΩ hΩc hg continuous_const, conv_const hΩ1]
  have e3 : conv Ω (fun y => (f y - c) * (g y - d)) x =
      conv Ω (fun y => f y * g y) x - c * conv Ω g x - d * conv Ω f x + c * d := by
    have : (fun y => (f y - c) * (g y - d)) =
        fun y => ((f y * g y - c * g y) - d * f y) + c * d := funext fun y => by ring
    rw [this, conv_add hΩ hΩc (by fun_prop) continuous_const,
      conv_sub hΩ hΩc (by fun_prop) (by fun_prop), conv_sub hΩ hΩc (by fun_prop) (by fun_prop),
      conv_smul, conv_smul, conv_const hΩ1]
  rw [e1, e2, e3]; ring

theorem pd_finset_sum {ι : Type*} (s : Finset ι) {A : ι → E2 → ℝ}
    (hA : ∀ i, Differentiable ℝ (A i)) (k : Fin 2) (x : E2) :
    pd k (fun y => ∑ i ∈ s, A i y) x = ∑ i ∈ s, pd k (A i) x := by
  unfold pd
  rw [fderiv_fun_sum fun i _ => hA i x, sum_apply]

end Conv

open Conv

/-- [CC] Lemma 4.1 (i)–(iii): for `u ∈ C¹` and `m < N`, with `u_m = P_{[m,N)} u`,
`ε_m²|D²u_m|² ≤ c₁² Var^B_m(Du)`, `|Cov_m(u)| ≤ c₁ Var^B_m(Du)`,
`|D Cov_m(u)| ≤ C ε_m⁻¹ Var^B_m(Du)` (componentwise). -/
theorem hess_cov_le_varB (ker : Kernel) : ∃ c₁ C, 0 ≤ c₁ ∧ 0 ≤ C ∧
    ∀ {d : ℕ} (u : Fin d → E2 → ℝ), (∀ α, ContDiff ℝ 1 (u α)) → ∀ {m N : ℕ}, m < N → ∀ x : E2,
      epsM m ^ 2 * (∑ i : Fin 2, ∑ j : Fin 2, ∑ α, pd i (pd j (Pm ker m N (u α))) x ^ 2) ≤
          c₁ ^ 2 * varB m (gradF u) x ∧
      (∀ a b : Fin 2, |covM ker m N u a b x| ≤ c₁ * varB m (gradF u) x) ∧
      (∀ a b k : Fin 2, |pd k (covM ker m N u a b) x| ≤ C / epsM m * varB m (gradF u) x) := by
  obtain ⟨c₀, hc₀, hΩp⟩ := OmegaK_props ker
  set K := c₀ * π / 4 with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨c₀ * π + K * (1 + K), K * (1 + 2 * K), by positivity, by positivity, ?_⟩
  intro d u hu m N hmN x
  obtain ⟨hΩs, hΩ0, -, hΩ1, hΩr, hΩ4, hΩ8, -⟩ := hΩp m (N - m - 1)
  set Ω := OmegaK ker m (N - m - 1) with hΩdef
  have hΩc : Continuous Ω := hΩs.continuous
  have hΩcs : HasCompactSupport Ω := hasCompactSupport_OmegaK ker m _
  have hΩ1' : ContDiff ℝ 1 Ω := hΩs.of_le (by simp)
  set ρ := epsM m / 2 with hρdef
  have hρ : 0 < ρ := by have := epsM_pos m; positivity
  set B := ball x ρ with hBdef
  set V := volume.real B with hVdef
  have hV : V = ρ ^ 2 * π := volume_ball_real x hρ.le
  have hV0 : 0 < V := by rw [hV]; positivity
  set S4 := c₀ * 4 ^ m with hS4def
  set S8 := c₀ * 8 ^ m with hS8def
  have hS40 : 0 ≤ S4 := by positivity
  have hS80 : 0 ≤ S8 := by positivity
  have h4m : (4 : ℝ) ^ m * epsM m ^ 2 = 1 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul, ← mul_pow,
      two_pow_mul_epsM, one_pow]
  have hS4V : S4 * V = K := by
    have : S4 * V = c₀ * π / 4 * ((4 : ℝ) ^ m * epsM m ^ 2) := by
      rw [hV, hρdef, hS4def]; ring
    rw [this, h4m, mul_one]
  have hS8V : S8 * V = 2 ^ m * K := by
    have : S8 * V = 2 ^ m * (c₀ * π / 4) * ((4 : ℝ) ^ m * epsM m ^ 2) := by
      rw [hV, hρdef, hS8def, show (8 : ℝ) ^ m = 2 ^ m * 4 ^ m by rw [← mul_pow]; norm_num]
      ring
    rw [this, h4m, mul_one]
  have hinv : (epsM m)⁻¹ = 2 ^ m := inv_eq_of_mul_eq_one_left (two_pow_mul_epsM m)
  -- the kernel and its derivatives
  have hΩabs : ∀ z, |Ω z| ≤ S4 := fun z => by rw [abs_of_nonneg (hΩ0 z)]; exact hΩ4 z
  have hΩρ' := OmegaK_eq_zero ker (N - m - 1) m
  have hdΩabs : ∀ k z, |pd k Ω z| ≤ S8 := fun k z =>
    (abs_pd_le_norm_fderiv Ω k z).trans (hΩ8 z)
  have hdΩρ : ∀ k z, ρ ≤ ‖z‖ → pd k Ω z = 0 := fun k z hz => by
    unfold pd
    rw [fderiv_eq_zero_of_eq_zero hΩρ' (lt_of_lt_of_le (by
      have := epsM_pos (m + (N - m - 1) + 1); linarith) hz)]
    rfl
  have hdΩc : ∀ k, Continuous (pd k Ω) := fun k => continuous_pd_of_C1 hΩ1' k
  -- the components of `Du` and their oscillations on `B`
  set F : Fin 2 × Fin d → E2 → ℝ := gradF u with hFdef
  have hF : ∀ ι, Continuous (F ι) := fun ι => continuous_pd_of_C1 (hu ι.2) ι.1
  set c : Fin 2 × Fin d → ℝ := fun ι => ballAvg m (F ι) x with hcdef
  set D : Fin 2 × Fin d → E2 → ℝ := fun ι y => F ι y - c ι with hDdef
  have hD : ∀ ι, Continuous (D ι) := fun ι => (hF ι).sub continuous_const
  set I : Fin 2 × Fin d → ℝ := fun ι => ∫ y in B, D ι y ^ 2 with hIdef
  have hI0 : ∀ ι, 0 ≤ I ι := fun ι =>
    setIntegral_nonneg measurableSet_ball fun y _ => sq_nonneg _
  have hvar : varB m F x = V⁻¹ * ∑ ι, I ι := by
    unfold varB
    rw [setAverage_eq, smul_eq_mul, integral_finsetSum]
    intro i _
    exact integrableOn_ball_of_continuous (h := fun y => D i y ^ 2) ((hD i).pow 2) x ρ
  have hsumI : ∑ ι, I ι = V * varB m F x := by rw [hvar]; field_simp
  have hvar0 : 0 ≤ varB m F x := by
    rw [hvar]; exact mul_nonneg (inv_nonneg.2 hV0.le) (Finset.sum_nonneg fun ι _ => hI0 ι)
  have hsplit : ∑ ι, I ι = ∑ j, ∑ α, I (j, α) := Fintype.sum_prod_type _
  have hIa : ∀ a, ∑ α, I (a, α) ≤ ∑ ι, I ι := fun a => by
    rw [hsplit]
    exact Finset.single_le_sum (f := fun j => ∑ α, I (j, α))
      (fun j _ => Finset.sum_nonneg fun α _ => hI0 _) (Finset.mem_univ a)
  -- basic bounds
  have hB1 : ∀ ι, |conv Ω (D ι) x| ≤ S4 * ∫ y in B, |D ι y| := fun ι =>
    abs_conv_le_setIntegral hΩc hΩabs hΩr (hD ι) x
  have hB1d : ∀ k ι, |conv (pd k Ω) (D ι) x| ≤ S8 * ∫ y in B, |D ι y| := fun k ι =>
    abs_conv_le_setIntegral (hdΩc k) (hdΩabs k) (hdΩρ k) (hD ι) x
  have hB1p : ∀ ι ι', |conv Ω (fun y => D ι y * D ι' y) x| ≤ S4 * ((I ι + I ι') / 2) :=
    fun ι ι' => (abs_conv_le_setIntegral hΩc hΩabs hΩr ((hD ι).mul (hD ι')) x).trans
      (mul_le_mul_of_nonneg_left (setIntegral_abs_mul_le (hD ι) (hD ι') x ρ) hS40)
  have hB1pd : ∀ k ι ι', |conv (pd k Ω) (fun y => D ι y * D ι' y) x| ≤ S8 * ((I ι + I ι') / 2) :=
    fun k ι ι' => (abs_conv_le_setIntegral (hdΩc k) (hdΩabs k) (hdΩρ k) ((hD ι).mul (hD ι'))
      x).trans (mul_le_mul_of_nonneg_left (setIntegral_abs_mul_le (hD ι) (hD ι') x ρ) hS80)
  have hB2 : ∀ ι, (∫ y in B, |D ι y|) ^ 2 ≤ V * I ι := fun ι => sq_setIntegral_abs_le (hD ι) x hρ
  have hB4 : ∀ ι ι', (∫ y in B, |D ι y|) * (∫ y in B, |D ι' y|) ≤ V / 2 * (I ι + I ι') :=
    fun ι ι' => setIntegral_abs_mul_setIntegral_abs_le (hD ι) (hD ι') x hρ
  have hA0 : ∀ ι, 0 ≤ ∫ y in B, |D ι y| := fun ι =>
    setIntegral_nonneg measurableSet_ball fun y _ => abs_nonneg _
  -- `D Pm u` as a convolution
  have hP : ∀ j α, pd j (Pm ker m N (u α)) = conv Ω (F (j, α)) := fun j α => by
    rw [pd_Pm ker m N (hu α), Pm_eq_conv ker hmN (continuous_pd_of_C1 (hu α) j)]; rfl
  have hdiff : ∀ {h : E2 → ℝ}, Continuous h → Differentiable ℝ (conv Ω h) := fun hh =>
    (contDiff_conv_left hΩs hΩcs hh).differentiable (by simp)
  -- the covariance as a sum of centred covariances
  have hcov : ∀ a b, covM ker m N u a b = fun x' => ∑ α,
      (conv Ω (fun y => D (a, α) y * D (b, α) y) x' -
        conv Ω (D (a, α)) x' * conv Ω (D (b, α)) x') := by
    intro a b; funext x'
    unfold covM
    rw [Pm_eq_conv ker hmN (g := fun y => ∑ α, pd a (u α) y * pd b (u α) y)
        (continuous_finsetSum _ fun α _ => (hF (a, α)).mul (hF (b, α))),
      conv_finset_sum _ (g := fun α y => pd a (u α) y * pd b (u α) y) hΩc hΩcs
        (fun α => (hF (a, α)).mul (hF (b, α)))]
    simp_rw [hP]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact conv_cov_identity hΩc hΩcs hΩ1 (hF (a, α)) (hF (b, α)) (c (a, α)) (c (b, α)) x'
  have hfin : ∀ (a b : Fin 2) (L : ℝ), 0 ≤ L →
      ∑ α : Fin d, L * (I (a, α) + I (b, α)) ≤ L * (2 * (V * varB m F x)) := by
    intro a b L hL
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hsumI]
    exact mul_le_mul_of_nonneg_left (by linarith [hIa a, hIa b]) hL
  refine ⟨?_, ?_, ?_⟩
  · -- the Hessian
    have hD2 : ∀ i j α, pd i (pd j (Pm ker m N (u α))) x ^ 2 ≤ S8 ^ 2 * V * I (j, α) := by
      intro i j α
      rw [hP j α, pd_conv_sub_const hΩs hΩcs hΩ1 (hF (j, α)) (c (j, α)) i x, ← sq_abs]
      calc |conv (pd i Ω) (D (j, α)) x| ^ 2 ≤ (S8 * ∫ y in B, |D (j, α) y|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hB1d i (j, α)) 2
        _ = S8 ^ 2 * (∫ y in B, |D (j, α) y|) ^ 2 := mul_pow _ _ _
        _ ≤ S8 ^ 2 * (V * I (j, α)) := mul_le_mul_of_nonneg_left (hB2 _) (sq_nonneg _)
        _ = S8 ^ 2 * V * I (j, α) := by ring
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2, ∑ α, pd i (pd j (Pm ker m N (u α))) x ^ 2) ≤
        2 * (S8 * V) ^ 2 * varB m F x := by
      calc (∑ i : Fin 2, ∑ j : Fin 2, ∑ α, pd i (pd j (Pm ker m N (u α))) x ^ 2)
          ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ α, S8 ^ 2 * V * I (j, α) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun α _ => hD2 i j α
        _ = 2 * (S8 ^ 2 * V * ∑ j, ∑ α, I (j, α)) := by
            simp only [← Finset.mul_sum, Fin.sum_univ_two]; ring
        _ = 2 * (S8 * V) ^ 2 * varB m F x := by rw [← hsplit, hsumI]; ring
    calc epsM m ^ 2 * (∑ i : Fin 2, ∑ j : Fin 2, ∑ α, pd i (pd j (Pm ker m N (u α))) x ^ 2)
        ≤ epsM m ^ 2 * (2 * (S8 * V) ^ 2 * varB m F x) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = 2 * K ^ 2 * ((4 : ℝ) ^ m * epsM m ^ 2) * varB m F x := by
          rw [hS8V, show (4 : ℝ) ^ m = (2 ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          ring
      _ ≤ (c₀ * π + K * (1 + K)) ^ 2 * varB m F x := by
          rw [h4m, mul_one]
          refine mul_le_mul_of_nonneg_right ?_ hvar0
          have : c₀ * π = 4 * K := by rw [hKdef]; ring
          rw [this]; nlinarith [mul_nonneg hK hK, mul_nonneg (mul_nonneg hK hK) hK]
  · -- the covariance
    intro a b
    have hT : ∀ α, |conv Ω (fun y => D (a, α) y * D (b, α) y) x -
        conv Ω (D (a, α)) x * conv Ω (D (b, α)) x| ≤
        (S4 / 2 + S4 ^ 2 * V / 2) * (I (a, α) + I (b, α)) := by
      intro α
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have h1 := hB1p (a, α) (b, α)
      have h2 : |conv Ω (D (a, α)) x| * |conv Ω (D (b, α)) x| ≤
          S4 ^ 2 * (V / 2 * (I (a, α) + I (b, α))) := by
        calc |conv Ω (D (a, α)) x| * |conv Ω (D (b, α)) x|
            ≤ (S4 * ∫ y in B, |D (a, α) y|) * (S4 * ∫ y in B, |D (b, α) y|) :=
              mul_le_mul (hB1 _) (hB1 _) (abs_nonneg _) (mul_nonneg hS40 (hA0 _))
          _ = S4 ^ 2 * ((∫ y in B, |D (a, α) y|) * ∫ y in B, |D (b, α) y|) := by ring
          _ ≤ S4 ^ 2 * (V / 2 * (I (a, α) + I (b, α))) :=
              mul_le_mul_of_nonneg_left (hB4 _ _) (sq_nonneg _)
      nlinarith
    rw [hcov a b]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ => hT α).trans ?_)
    refine (hfin a b _ (by positivity)).trans
      (le_of_eq_of_le (b := (K + K ^ 2) * varB m F x) ?_ ?_)
    · rw [← hS4V]; ring
    · refine mul_le_mul_of_nonneg_right ?_ hvar0
      have : c₀ * π = 4 * K := by rw [hKdef]; ring
      rw [this]; nlinarith
  · -- its derivative
    intro a b k
    have hA : ∀ α, Differentiable ℝ (conv Ω (fun y => D (a, α) y * D (b, α) y)) := fun α =>
      hdiff (h := fun y => D (a, α) y * D (b, α) y) ((hD _).mul (hD _))
    have hPa : ∀ ι, Differentiable ℝ (conv Ω (D ι)) := fun ι => hdiff (hD ι)
    have hTd : ∀ α, pd k (fun x' => conv Ω (fun y => D (a, α) y * D (b, α) y) x' -
        conv Ω (D (a, α)) x' * conv Ω (D (b, α)) x') x =
        conv (pd k Ω) (fun y => D (a, α) y * D (b, α) y) x -
          (conv (pd k Ω) (D (a, α)) x * conv Ω (D (b, α)) x +
            conv Ω (D (a, α)) x * conv (pd k Ω) (D (b, α)) x) := by
      intro α
      rw [pd_sub (g := fun x' => conv Ω (D (a, α)) x' * conv Ω (D (b, α)) x') (hA α)
        ((hPa (a, α)).mul (hPa (b, α))), pd_mul (hPa (a, α)) (hPa (b, α)),
        pd_conv_left hΩ1' hΩcs (g := fun y => D (a, α) y * D (b, α) y) ((hD _).mul (hD _)),
        pd_conv_left hΩ1' hΩcs (hD _), pd_conv_left hΩ1' hΩcs (hD _)]
    have hT : ∀ α, |conv (pd k Ω) (fun y => D (a, α) y * D (b, α) y) x -
          (conv (pd k Ω) (D (a, α)) x * conv Ω (D (b, α)) x +
            conv Ω (D (a, α)) x * conv (pd k Ω) (D (b, α)) x)| ≤
        (S8 / 2 + S8 * S4 * V) * (I (a, α) + I (b, α)) := by
      intro α
      refine (abs_sub _ _).trans ?_
      refine (add_le_add le_rfl (abs_add_le _ _)).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := hB1pd k (a, α) (b, α)
      have hab := hB4 (a, α) (b, α)
      have h2 : |conv (pd k Ω) (D (a, α)) x| * |conv Ω (D (b, α)) x| ≤
          S8 * S4 * (V / 2 * (I (a, α) + I (b, α))) := by
        calc |conv (pd k Ω) (D (a, α)) x| * |conv Ω (D (b, α)) x|
            ≤ (S8 * ∫ y in B, |D (a, α) y|) * (S4 * ∫ y in B, |D (b, α) y|) :=
              mul_le_mul (hB1d _ _) (hB1 _) (abs_nonneg _) (mul_nonneg hS80 (hA0 _))
          _ = S8 * S4 * ((∫ y in B, |D (a, α) y|) * ∫ y in B, |D (b, α) y|) := by ring
          _ ≤ S8 * S4 * (V / 2 * (I (a, α) + I (b, α))) :=
              mul_le_mul_of_nonneg_left hab (by positivity)
      have h3 : |conv Ω (D (a, α)) x| * |conv (pd k Ω) (D (b, α)) x| ≤
          S8 * S4 * (V / 2 * (I (a, α) + I (b, α))) := by
        calc |conv Ω (D (a, α)) x| * |conv (pd k Ω) (D (b, α)) x|
            ≤ (S4 * ∫ y in B, |D (a, α) y|) * (S8 * ∫ y in B, |D (b, α) y|) :=
              mul_le_mul (hB1 _) (hB1d _ _) (abs_nonneg _) (mul_nonneg hS40 (hA0 _))
          _ = S8 * S4 * ((∫ y in B, |D (a, α) y|) * ∫ y in B, |D (b, α) y|) := by ring
          _ ≤ S8 * S4 * (V / 2 * (I (a, α) + I (b, α))) :=
              mul_le_mul_of_nonneg_left hab (by positivity)
      nlinarith
    rw [hcov a b, pd_finset_sum _ (A := fun α x' => conv Ω (fun y => D (a, α) y * D (b, α) y) x' -
      conv Ω (D (a, α)) x' * conv Ω (D (b, α)) x')
      (fun α => (hA α).sub ((hPa (a, α)).mul (hPa (b, α)))) k x]
    simp_rw [hTd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ => hT α).trans ?_)
    refine (hfin a b _ (by positivity)).trans (le_of_eq ?_)
    rw [div_eq_mul_inv (K * (1 + 2 * K)), hinv]
    have e : (S8 / 2 + S8 * S4 * V) * (2 * (V * varB m F x)) =
        (S8 * V) * (1 + 2 * (S4 * V)) * varB m F x := by ring
    rw [e, hS8V, hS4V]; ring

end ClampedCone
