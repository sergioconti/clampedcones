/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Carleson
import ClampedCone.Tools.Amplitude
import ClampedCone.FvK.Annuli
import ClampedCone.FvK.Extension
/-!
# Proof of [CC] Theorem 3.1, part 1: properties of the iterated mollification

General facts about `P_{[m,N)}`: pointwise bounds by locality (`Pm_mem_Icc_of_ball`), uniform
convergence as `m → ∞` (`eventually_abs_Pm_sub_le`), the Hessian bound
`|D²P_m g| ≤ c₂ ε_m⁻¹ sup|∇g|` (`hess_Pm_bound`, from [CC] Lemma 4.1(i)), derivatives of `P_m`,
and the local `L²` bound for Hessians (`setIntegral_hessSq_Pm_le`, [CC] Lemma 4.2(i)).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-! ### Pointwise bounds by locality -/

/-- If `a ≤ g ≤ b` on `B_{ε_m/2}(x)`, then `a ≤ P_m g(x) ≤ b`. -/
theorem Pm_mem_Icc_of_ball (ker : Kernel) (m N : ℕ) {g : E2 → ℝ} (hg : Continuous g) {x : E2}
    {a b : ℝ} (hab : a ≤ b) (h : ∀ y ∈ ball x (epsM m / 2), a ≤ g y ∧ g y ≤ b) :
    a ≤ Pm ker m N g x ∧ Pm ker m N g x ≤ b := by
  set g' : E2 → ℝ := fun y => max a (min (g y) b)
  have hg' : Continuous g' := continuous_const.max (hg.min continuous_const)
  have he : Pm ker m N g x = Pm ker m N g' x := Pm_congr ker m N fun y hy => by
    obtain ⟨h1, h2⟩ := h y hy
    simp only [g']; rw [min_eq_left h2, max_eq_right h1]
  rw [he]
  have h1 := Pm_mono ker m N continuous_const hg' (fun y => le_max_left a (min (g y) b)) x
  have h2 := Pm_mono ker m N hg' continuous_const
    (fun y => max_le hab (min_le_right (g y) b)) x
  rw [Pm_const] at h1 h2
  exact ⟨h1, h2⟩

theorem abs_Pm_le_of_ball (ker : Kernel) (m N : ℕ) {g : E2 → ℝ} (hg : Continuous g) {x : E2}
    {S : ℝ} (h : ∀ y ∈ ball x (epsM m / 2), |g y| ≤ S) : |Pm ker m N g x| ≤ S := by
  have hS : 0 ≤ S := le_trans (abs_nonneg _) (h x (mem_ball_self (by
    have := epsM_pos m; positivity)))
  have := Pm_mem_Icc_of_ball ker m N hg (by linarith : -S ≤ S) fun y hy => abs_le.1 (h y hy)
  exact abs_le.2 this

theorem abs_Pm_le (ker : Kernel) (m N : ℕ) {g : E2 → ℝ} (hg : Continuous g) {S : ℝ}
    (h : ∀ y, |g y| ≤ S) (x : E2) : |Pm ker m N g x| ≤ S :=
  abs_Pm_le_of_ball ker m N hg fun y _ => h y

theorem abs_Pm_sub_le_of_ball (ker : Kernel) (m N : ℕ) {g : E2 → ℝ} (hg : Continuous g) {x : E2}
    {δ : ℝ} (h : ∀ y ∈ ball x (epsM m / 2), |g y - g x| ≤ δ) :
    |Pm ker m N g x - g x| ≤ δ := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (h x (mem_ball_self (by
    have := epsM_pos m; positivity)))
  have := Pm_mem_Icc_of_ball ker m N hg (by linarith : g x - δ ≤ g x + δ) fun y hy => by
    have := abs_le.1 (h y hy); constructor <;> linarith
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem Pm_eq_zero_of_ball (ker : Kernel) (m N : ℕ) {g : E2 → ℝ} {x : E2}
    (h : ∀ y ∈ ball x (epsM m / 2), g y = 0) : Pm ker m N g x = 0 := by
  rw [Pm_congr ker m N (g' := fun _ => 0) h, Pm_const]

/-- `P_{[m,N)} g → g` uniformly as `m → ∞`, uniformly in `N`, for `g ∈ C_c`. -/
theorem eventually_abs_Pm_sub_le (ker : Kernel) {g : E2 → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ N x, |Pm ker m N g x - g x| ≤ δ := by
  obtain ⟨r, hr, hu⟩ := Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous hg)
    δ hδ
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  refine eventually_atTop.2 ⟨n₀, fun m hm N x => abs_Pm_sub_le_of_ball ker m N hg fun y hy => ?_⟩
  have hmono : epsM m ≤ epsM n₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hy' : dist y x < r := by
    rw [mem_ball] at hy
    have h1 : epsM m / 2 ≤ epsM m := by have := epsM_pos m; linarith
    have h2 : epsM m < r := lt_of_le_of_lt hmono hn₀
    linarith
  have := hu hy'
  rw [Real.dist_eq] at this
  exact this.le

/-! ### Averages and the Hessian bound -/

theorem abs_setAverage_le {s : Set E2} (hs : volume s ≠ ⊤) {f : E2 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y ∈ s, |f y| ≤ c) : |⨍ y in s, f y| ≤ c := by
  rw [setAverage_eq, smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg measureReal_nonneg]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := s) (f := f) (C := c)
    hs.lt_top fun y hy => by rw [Real.norm_eq_abs]; exact h y hy
  rw [Real.norm_eq_abs] at h1
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := s)) with h0 | h0
  · rw [← h0, inv_zero, zero_mul]; exact hc
  · rw [inv_mul_le_iff₀ h0]; linarith

theorem volume_ball_ne_top (x : E2) (r : ℝ) : volume (ball x r) ≠ ⊤ :=
  measure_ball_lt_top.ne

/-- `Var^B_m φ(x) ≤ |ι| (2S)²` if `|φ_i| ≤ S` on the ball. -/
theorem varB_le_of_bound {ι : Type*} [Fintype ι] (m : ℕ) {φ : ι → E2 → ℝ} {x : E2} {S : ℝ}
    (h : ∀ y ∈ ball x (epsM m / 2), ∀ i, |φ i y| ≤ S) :
    varB m φ x ≤ Fintype.card ι * (2 * S) ^ 2 := by
  have hS : 0 ≤ S ∨ IsEmpty ι := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · exact Or.inr hι
    · exact Or.inl (le_trans (abs_nonneg _) (h x (mem_ball_self (by
        have := epsM_pos m; positivity)) i))
  rcases hS with hS | hι
  swap
  · have : varB m φ x = 0 := by simp [varB]
    rw [this]; positivity
  have havg : ∀ i, |ballAvg m (φ i) x| ≤ S := fun i =>
    abs_setAverage_le (volume_ball_ne_top x _) hS fun y hy => h y hy i
  have hpt : ∀ y ∈ ball x (epsM m / 2),
      |∑ i, (φ i y - ballAvg m (φ i) x) ^ 2| ≤ Fintype.card ι * (2 * S) ^ 2 := by
    intro y hy
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ i, (φ i y - ballAvg m (φ i) x) ^ 2 ≤ ∑ _i : ι, (2 * S) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := h y hy i
          have h2 := havg i
          have : |φ i y - ballAvg m (φ i) x| ≤ 2 * S :=
            (abs_sub _ _).trans (by linarith)
          exact sq_le_sq' (by linarith [abs_le.1 this]) (abs_le.1 this).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (le_abs_self _).trans (abs_setAverage_le (volume_ball_ne_top x _) (by positivity) hpt)

/-- `|D²P_m g| ≤ c₂ ε_m⁻¹ sup|∇g|`, from [CC] Lemma 4.1(i). -/
theorem hess_Pm_bound (ker : Kernel) : ∃ c₂, 0 ≤ c₂ ∧ ∀ {g : E2 → ℝ}, ContDiff ℝ 1 g →
    ∀ {S : ℝ}, (∀ a y, |pd a g y| ≤ S) → ∀ {m N : ℕ}, m < N → ∀ i j x,
      |pd i (pd j (Pm ker m N g)) x| ≤ c₂ * S / epsM m := by
  obtain ⟨c₁, C, hc₁, -, h⟩ := hess_cov_le_varB ker
  refine ⟨3 * c₁, by positivity, fun {g} hg {S} hS {m N} hmN i j x => ?_⟩
  have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hS 0 0)
  set u : Fin 1 → E2 → ℝ := fun _ => g
  obtain ⟨h1, -⟩ := h u (fun _ => hg) hmN x
  have hv : varB m (gradF u) x ≤ 8 * S ^ 2 := by
    have := varB_le_of_bound (ι := Fin 2 × Fin 1) m (φ := gradF u) (x := x) (S := S)
      fun y _ ι => hS ι.1 y
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    norm_num at this; linarith
  have hsingle : pd i (pd j (Pm ker m N g)) x ^ 2 ≤
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ α, pd i (pd j (Pm ker m N (u α))) x ^ 2 := by
    have e : ∀ i j : Fin 2, ∑ α : Fin 1, pd i (pd j (Pm ker m N (u α))) x ^ 2 =
        pd i (pd j (Pm ker m N g)) x ^ 2 := fun i j => by simp [u]
    simp only [e]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j : Fin 2,
      pd i (pd j (Pm ker m N g)) x ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => pd i (pd j (Pm ker m N g)) x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hε := epsM_pos m
  have key : (epsM m * |pd i (pd j (Pm ker m N g)) x|) ^ 2 ≤ (3 * c₁ * S) ^ 2 := by
    rw [mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hsingle (sq_nonneg (epsM m))
    have h2 : c₁ ^ 2 * varB m (gradF u) x ≤ c₁ ^ 2 * (8 * S ^ 2) :=
      mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    nlinarith
  have h3 := (abs_le_of_sq_le_sq' key (by positivity)).2
  rw [le_div_iff₀ hε]
  linarith [mul_comm (epsM m) |pd i (pd j (Pm ker m N g)) x|]

/-! ### Derivatives of `P_m` -/

theorem pd_pd_Pm (ker : Kernel) (m N : ℕ) {U : E2 → ℝ} (hU : ContDiff ℝ 2 U) (i j : Fin 2) :
    pd i (pd j (Pm ker m N U)) = Pm ker m N (pd i (pd j U)) := by
  rw [pd_Pm ker m N (hU.of_le (by norm_num)) j, pd_Pm ker m N (contDiff_one_pd hU j) i]

theorem contDiff_Pm_two (ker : Kernel) (m N : ℕ) {U : E2 → ℝ} (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 2 (Pm ker m N U) := by
  rcases lt_or_ge m N with h | h
  · exact (contDiff_Pm ker h hU.continuous).of_le (by simp)
  · rw [Pm_of_le ker h]; exact hU

/-- [CC] Lemma 4.2(i) for Hessians: `∫_Y |D²U_m|² ≤ ∫_{Y + B_{ε_m/2}} |D²U|²`. -/
theorem setIntegral_hessSq_Pm_le (ker : Kernel) (m N : ℕ) {U : E2 → ℝ} (hU : ContDiff ℝ 2 U)
    (hUc : HasCompactSupport U) {Y : Set E2} (hY : MeasurableSet Y) :
    ∫ x in Y, hessSq (Pm ker m N U) x ≤ ∫ x in thickening (epsM m / 2) Y, hessSq U x := by
  have hc : ∀ i j, Continuous (pd i (pd j U)) := continuous_pd_pd hU
  have hs : ∀ i j, HasCompactSupport (pd i (pd j U)) := hasCompactSupport_pd_pd hUc
  have hint : ∀ (g : E2 → ℝ) (A : Set E2), Continuous g → HasCompactSupport g →
      IntegrableOn g A := fun g A hg hgc => (hg.integrable_of_hasCompactSupport hgc).integrableOn
  have e1 : (fun x => hessSq (Pm ker m N U) x) =
      fun x => ∑ i : Fin 2, ∑ j : Fin 2, Pm ker m N (pd i (pd j U)) x ^ 2 := by
    funext x; unfold hessSq; simp only [pd_pd_Pm ker m N hU]
  have hI1 : ∀ i j, IntegrableOn (fun x => Pm ker m N (pd i (pd j U)) x ^ 2) Y := fun i j =>
    hint _ _ ((continuous_Pm ker m N (hc i j)).pow 2)
      ((hasCompactSupport_Pm ker m N (hs i j)).comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  have hI2 : ∀ i j, IntegrableOn (fun x => pd i (pd j U) x ^ 2) (thickening (epsM m / 2) Y) :=
    fun i j => hint _ _ ((hc i j).pow 2) ((hs i j).comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  rw [e1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI1 i j]
  unfold hessSq
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI2 i j]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hI1 i j, integral_finsetSum _ fun j _ => hI2 i j]
  exact Finset.sum_le_sum fun j _ => setIntegral_sq_Pm_le ker m N (hc i j) (hs i j) hY

/-- Cauchy–Schwarz on a compact set. -/
theorem setIntegral_mul_le_sqrt {T : Set E2} (hT : IsCompact T) {f g : E2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x in T, f x * g x ≤ √(∫ x in T, f x ^ 2) * √(∫ x in T, g x ^ 2) := by
  have hi : ∀ {u : E2 → ℝ}, Continuous u → Integrable u (volume.restrict T) := fun hu =>
    hu.continuousOn.integrableOn_compact hT
  exact integral_mul_le_sqrt hf0 hg0 (hi (hf.pow 2)) (hi (hg.pow 2)) (hi (hf.mul hg))

end ClampedCone
