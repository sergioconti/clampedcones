/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Basic.Weights
import ClampedCone.Tools.MollifierBasic
/-!
# Radial weights and annuli ([CC] §6, Step 2)

The weights `η_k = η_{ρ_k}` (`etaR k`, `Basic/Weights`) at `ρ_k = ε_k = 2^{-k}`,
`μ_k = η_k - η_{k+1}` (`muR k`), `T_k = {ρ_k/2 ≤ |x| ≤ 2ρ_k}` (`annT k`),
`T_k' = {3ρ_k/8 ≤ |x| ≤ 17ρ_k/8}` (`annTp k`), with the properties listed in Step 2: `muR_nonneg`,
`sum_muR_le_one`, `abs_pd_etaR_le`, `muR_eq_zero_of_notMem`,
`thickening_annT_subset` and the overlap bound (6.1) `sum_indicator_annTp_le`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- `μ_k = η_k - η_{k+1}`. -/
def muR (k : ℕ) (x : E2) : ℝ := etaR k x - etaR (k + 1) x

/-- `T_k = {ρ_k/2 ≤ |x| ≤ 2ρ_k}`. -/
def annT (k : ℕ) : Set E2 := {x | epsM k / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * epsM k}

/-- `T_k' = {3ρ_k/8 ≤ |x| ≤ 17ρ_k/8}`. -/
def annTp (k : ℕ) : Set E2 := {x | 3 / 8 * epsM k ≤ ‖x‖ ∧ ‖x‖ ≤ 17 / 8 * epsM k}

theorem norm_two_pow_smul_epsM (k : ℕ) (x : E2) : ‖((2 : ℝ) ^ k) • x‖ = ‖x‖ / epsM k := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), epsM, one_div_pow]; field_simp

theorem etaR_eq_chiW (k : ℕ) (x : E2) : etaR k x = chiW ((‖x‖ / epsM k) ^ 2) := by
  rw [etaR, etaW, norm_two_pow_smul_epsM]

theorem etaR_eq_one {k : ℕ} {x : E2} (hx : ‖x‖ ≤ epsM k) : etaR k x = 1 := by
  rw [etaR_eq_chiW]
  refine chiW_eq_one ?_
  have : ‖x‖ / epsM k ≤ 1 := by rw [div_le_one (epsM_pos k)]; exact hx
  have h0 : 0 ≤ ‖x‖ / epsM k := div_nonneg (norm_nonneg _) (epsM_pos k).le
  nlinarith

theorem etaR_eq_zero {k : ℕ} {x : E2} (hx : 2 * epsM k ≤ ‖x‖) : etaR k x = 0 := by
  rw [etaR_eq_chiW]
  refine chiW_eq_zero ?_
  have : 2 ≤ ‖x‖ / epsM k := by rw [le_div_iff₀ (epsM_pos k)]; exact hx
  nlinarith

theorem etaR_mem_Icc (k : ℕ) (x : E2) : 0 ≤ etaR k x ∧ etaR k x ≤ 1 := by
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- `|∇η_k| ≤ M/ρ_k`, componentwise. -/
theorem abs_pd_etaR_le : ∃ M, 0 ≤ M ∧ ∀ (k : ℕ) (i : Fin 2) (x : E2),
    |pd i (etaR k) x| ≤ M / epsM k := by
  have hcs := hasCompactSupport_etaW
  obtain ⟨M, hM⟩ : ∃ M, ∀ i : Fin 2, ∀ y, |pd i etaW y| ≤ M := by
    have h := fun i : Fin 2 => ((continuous_pd_of_C1 (contDiff_etaW.of_le (by simp)) i).norm
      ).bounded_above_of_compact_support (hasCompactSupport_pd hcs i).norm
    choose C hC using h
    refine ⟨∑ i, |C i|, fun i y => ?_⟩
    have := hC i y
    simp only [Real.norm_eq_abs, abs_abs] at this
    exact this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  refine ⟨M, hM0, fun k i x => ?_⟩
  have hd : Differentiable ℝ etaW := contDiff_etaW.differentiable (by simp)
  have e : pd i (etaR k) x = (2 : ℝ) ^ k * pd i etaW (((2 : ℝ) ^ k) • x) :=
    pd_comp_smul hd _ i x
  rw [e, abs_mul, abs_of_pos (by positivity), epsM, one_div_pow, div_div_eq_mul_div, div_one,
    mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM i _) (by positivity)

/-- `∇η_k = 0` off `{ρ_k ≤ |x| ≤ 2ρ_k}`. -/
theorem pd_etaR_eq_zero {k : ℕ} {x : E2} (hx : ‖x‖ < epsM k ∨ 2 * epsM k < ‖x‖) (i : Fin 2) :
    pd i (etaR k) x = 0 := by
  unfold pd
  rcases hx with h | h
  · have hev : (etaR k : E2 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with z hz
      exact etaR_eq_one (le_of_lt hz)
    rw [hev.fderiv_eq]; simp
  · have hev : (etaR k : E2 → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with z hz
      exact etaR_eq_zero (le_of_lt hz)
    rw [hev.fderiv_eq]; simp

theorem muR_nonneg (k : ℕ) (x : E2) : 0 ≤ muR k x := by
  unfold muR
  by_cases h : ‖x‖ ≤ epsM k
  · rw [etaR_eq_one h]; exact sub_nonneg.2 (etaR_mem_Icc _ _).2
  · push Not at h
    rw [etaR_eq_zero (k := k + 1) (by rw [epsM_succ]; linarith), sub_zero]
    exact (etaR_mem_Icc _ _).1

/-- `μ_k`, `∇η_k`, `∇η_{k+1}` vanish off `T_k`. -/
theorem muR_eq_zero_of_notMem {k : ℕ} {x : E2} (hx : x ∉ annT k) :
    muR k x = 0 ∧ (∀ i, pd i (etaR k) x = 0) ∧ (∀ i, pd i (etaR (k + 1)) x = 0) := by
  have hρ := epsM_pos k
  have h1 := epsM_succ k
  simp only [annT, Set.mem_ofPred_eq, not_and_or, not_le] at hx
  rcases hx with h | h
  · refine ⟨?_, fun i => pd_etaR_eq_zero (Or.inl (by linarith)) i,
      fun i => pd_etaR_eq_zero (Or.inl (by linarith)) i⟩
    unfold muR
    rw [etaR_eq_one (by linarith), etaR_eq_one (k := k + 1) (by linarith)]; ring
  · refine ⟨?_, fun i => pd_etaR_eq_zero (Or.inr (by linarith)) i,
      fun i => pd_etaR_eq_zero (Or.inr (by linarith)) i⟩
    unfold muR
    rw [etaR_eq_zero h.le, etaR_eq_zero (k := k + 1) (by linarith)]; ring

theorem sum_muR_le_one (n : ℕ) (x : E2) : ∑ k ∈ Finset.range n, muR k x ≤ 1 := by
  have e : ∑ k ∈ Finset.range n, muR k x = etaR 0 x - etaR n x := by
    unfold muR; exact Finset.sum_range_sub' (fun k => etaR k x) n
  rw [e]; linarith [(etaR_mem_Icc 0 x).2, (etaR_mem_Icc n x).1]

/-- At most three dyadic radii `ρ_k = 2^{-k}` satisfy `aρ_k ≤ r ≤ bρ_k`, if `0 ≤ b < 8a`. -/
theorem card_dyadic_le_three {a b : ℝ} (_ha : 0 < a) (hb : 0 ≤ b) (hab : b < 8 * a) (r : ℝ)
    (n : ℕ) : ((Finset.range n).filter fun k => a * epsM k ≤ r ∧ r ≤ b * epsM k).card ≤ 3 := by
  set S := (Finset.range n).filter fun k => a * epsM k ≤ r ∧ r ≤ b * epsM k
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  set k₀ := S.min' h
  have hk₀ := (Finset.mem_filter.1 (S.min'_mem h)).2
  have hsub : S ⊆ Finset.Icc k₀ (k₀ + 2) := fun k hk => by
    have hk' := (Finset.mem_filter.1 hk).2
    refine Finset.mem_Icc.2 ⟨S.min'_le k hk, ?_⟩
    by_contra hc
    push Not at hc
    have h3 : epsM k ≤ epsM (k₀ + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h4 : epsM (k₀ + 3) = epsM k₀ / 8 := by unfold epsM; rw [pow_add]; norm_num; ring
    have hp := epsM_pos k₀
    have h5 : b * epsM k ≤ b * (epsM k₀ / 8) := by rw [← h4]; exact mul_le_mul_of_nonneg_left h3 hb
    nlinarith [hk₀.1, hk'.2]
  calc S.card ≤ (Finset.Icc k₀ (k₀ + 2)).card := Finset.card_le_card hsub
    _ = 3 := by simp; omega

/-- [CC] (6.1): `Σ_k 1_{T_k'} ≤ 3`. -/
theorem sum_indicator_annTp_le (n : ℕ) (x : E2) :
    ∑ k ∈ Finset.range n, (annTp k).indicator (fun _ => (1 : ℝ)) x ≤ 3 := by
  classical
  have e : ∑ k ∈ Finset.range n, (annTp k).indicator (fun _ => (1 : ℝ)) x =
      ((Finset.range n).filter fun k => 3 / 8 * epsM k ≤ ‖x‖ ∧ ‖x‖ ≤ 17 / 8 * epsM k).card := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Set.indicator_apply, annTp, Set.mem_ofPred_eq]
    split_ifs <;> simp
  rw [e]
  exact_mod_cast card_dyadic_le_three (by norm_num) (by norm_num) (by norm_num) ‖x‖ n

/-- `T_k + B_ε ⊂ T_k'` for `ε ≤ ρ_k/8`. -/
theorem thickening_annT_subset {k : ℕ} {ε : ℝ} (hε : ε ≤ epsM k / 8) :
    thickening ε (annT k) ⊆ annTp k := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := Metric.mem_thickening_iff.1 hy
  rw [dist_eq_norm] at hxy
  have h1 := norm_sub_norm_le y x
  have h2 := norm_sub_norm_le x y
  rw [norm_sub_rev] at h2
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem isCompact_annT (k : ℕ) : IsCompact (annT k) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : E2)) (r := 2 * epsM k)).subset
      fun x hx => by simpa using hx.2

theorem measurableSet_annTp (k : ℕ) : MeasurableSet (annTp k) := by
  exact ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).measurableSet

theorem volume_annT_le (k : ℕ) : volume.real (annT k) ≤ 13 * epsM k ^ 2 := by
  have hρ := epsM_pos k
  have hsub : annT k ⊆ closedBall (0 : E2) (2 * epsM k) := fun x hx => by simpa using hx.2
  calc volume.real (annT k) ≤ volume.real (closedBall (0 : E2) (2 * epsM k)) :=
        measureReal_mono hsub measure_closedBall_lt_top.ne
    _ = (2 * epsM k) ^ 2 * π := volume_closedBall_real _ (by positivity)
    _ ≤ 13 * epsM k ^ 2 := by nlinarith [pi_lt_d2, sq_nonneg (epsM k)]

end ClampedCone
