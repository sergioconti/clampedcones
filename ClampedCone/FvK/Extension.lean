/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.FvK.Membrane
/-!
# The extension `F = χ₈ f`, `W = χ₈ w` of an admissible pair ([CC] §6, Step 1)

The extension `extF`, `extW` of an admissible `C²` pair by the cone, with bounds that depend only
on the cone: the bending bound (F1) `extF_hessSq`, the bound `extF_hess` for `D²F` outside `B₁`,
and the equality of the strains on `B₄` (`strain_ext_eq`), used for (F2).

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Set Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-- The annulus `{1 ≤ |x| ≤ 9}`. -/
def annR : Set E2 := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 9}

theorem isCompact_annR : IsCompact annR := by
  refine (isCompact_closedBall (0 : E2) 9).of_isClosed_subset ?_ fun x hx => ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · rw [mem_closedBall_zero_iff]; exact hx.2

theorem annR_subset : annR ⊆ {0}ᶜ := fun x hx h => by
  rw [mem_singleton_iff] at h; have := hx.1; rw [h, norm_zero] at this; linarith

theorem continuousOn_pd {g : E2 → ℝ} {n : WithTop ℕ∞} (hg : ContDiffOn ℝ n g {0}ᶜ)
    (hn : 1 ≤ n) (a : Fin 2) : ContinuousOn (pd a g) {0}ᶜ :=
  (hg.continuousOn_fderiv_of_isOpen isOpen_compl_singleton hn).clm_apply continuousOn_const

theorem contDiffOn_pd {g : E2 → ℝ} (hg : ContDiffOn ℝ 2 g {0}ᶜ) (a : Fin 2) :
    ContDiffOn ℝ 1 (pd a g) {0}ᶜ :=
  (hg.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)).clm_apply contDiffOn_const

/-- Bounds for the cone on the annulus `{1 ≤ |x| ≤ 9}`. -/
theorem cone_bounds (C : FvKCone) : ∃ K, 0 ≤ K ∧ ∀ x ∈ annR,
    |C.f x| ≤ K ∧ (∀ a, |pd a C.f x| ≤ K) ∧ (∀ a b, |pd a (pd b C.f) x| ≤ K) ∧
      (∀ c, |C.w c x| ≤ K) ∧ (∀ a c, |pd a (C.w c) x| ≤ K) := by
  set g : E2 → ℝ := fun x => |C.f x| + ∑ a, |pd a C.f x| + ∑ a, ∑ b, |pd a (pd b C.f) x| +
    ∑ c, |C.w c x| + ∑ a, ∑ c, |pd a (C.w c) x|
  have hc : ContinuousOn g {0}ᶜ := by
    have h1 := C.f_smooth.continuousOn
    have h2 := fun a => continuousOn_pd C.f_smooth (by norm_num) a
    have h3 := fun a b => continuousOn_pd (contDiffOn_pd C.f_smooth b) le_rfl a
    have h4 := fun c => (C.w_smooth c).continuousOn
    have h5 := fun a c => continuousOn_pd (C.w_smooth c) le_rfl a
    exact (((h1.abs.add (continuousOn_finsetSum _ fun a _ => (h2 a).abs)).add
      (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => (h3 a b).abs)).add
      (continuousOn_finsetSum _ fun c _ => (h4 c).abs)).add
      (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun c _ => (h5 a c).abs)
  obtain ⟨K, hK⟩ := isCompact_annR.exists_bound_of_continuousOn (hc.mono annR_subset)
  have hg : ∀ x ∈ annR, g x ≤ K := fun x hx => (le_abs_self _).trans (by simpa using hK x hx)
  have hg0 : ∀ x, 0 ≤ g x := fun x => by simp only [g]; positivity
  refine ⟨K, le_trans (hg0 _) (hg (EuclideanSpace.single 0 1) ⟨by simp, by simp⟩),
    fun x hx => ?_⟩
  have h := hg x hx
  have s1 : ∀ a, |pd a C.f x| ≤ ∑ a, |pd a C.f x| := fun a =>
    Finset.single_le_sum (f := fun a => |pd a C.f x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have s2 : ∀ a b, |pd a (pd b C.f) x| ≤ ∑ a, ∑ b, |pd a (pd b C.f) x| := fun a b =>
    (Finset.single_le_sum (f := fun b => |pd a (pd b C.f) x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum
        (f := fun a => ∑ b, |pd a (pd b C.f) x|) (fun _ _ => Finset.sum_nonneg fun _ _ =>
          abs_nonneg _) (Finset.mem_univ a))
  have s3 : ∀ c, |C.w c x| ≤ ∑ c, |C.w c x| := fun c =>
    Finset.single_le_sum (f := fun c => |C.w c x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
  have s4 : ∀ a c, |pd a (C.w c) x| ≤ ∑ a, ∑ c, |pd a (C.w c) x| := fun a c =>
    (Finset.single_le_sum (f := fun c => |pd a (C.w c) x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ c)).trans (Finset.single_le_sum
        (f := fun a => ∑ c, |pd a (C.w c) x|) (fun _ _ => Finset.sum_nonneg fun _ _ =>
          abs_nonneg _) (Finset.mem_univ a))
  have n1 : 0 ≤ ∑ a, |pd a C.f x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n2 : 0 ≤ ∑ a, ∑ b, |pd a (pd b C.f) x| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n3 : 0 ≤ ∑ c, |C.w c x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n4 : 0 ≤ ∑ a, ∑ c, |pd a (C.w c) x| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [g] at h
  refine ⟨by linarith [abs_nonneg (C.f x)], fun a => by linarith [s1 a, abs_nonneg (C.f x)],
    fun a b => by linarith [s2 a b, abs_nonneg (C.f x)],
    fun c => by linarith [s3 c, abs_nonneg (C.f x)],
    fun a c => by linarith [s4 a c, abs_nonneg (C.f x)]⟩

/-! ### Admissible pairs -/

theorem pd_congr {u v : E2 → ℝ} {x : E2} (h : u =ᶠ[𝓝 x] v) (a : Fin 2) : pd a u x = pd a v x := by
  unfold pd; rw [h.fderiv_eq]

theorem pd_pd_congr {u v : E2 → ℝ} {x : E2} (h : u =ᶠ[𝓝 x] v) (a b : Fin 2) :
    pd a (pd b u) x = pd a (pd b v) x := by
  refine pd_congr ?_ a
  filter_upwards [h.eventuallyEq_nhds] with y hy
  exact pd_congr hy b

theorem adm_eventually {C : FvKCone} {w : Fin 2 → E2 → ℝ} {f : E2 → ℝ} (h : Admissible C w f)
    {x : E2} (hx : 1 < ‖x‖) : f =ᶠ[𝓝 x] C.f ∧ ∀ c, w c =ᶠ[𝓝 x] C.w c := by
  have hev : ∀ᶠ y in 𝓝 x, 1 ≤ ‖y‖ := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (Set.mem_ofPred.2 hx)] with y hy
    exact le_of_lt hy
  exact ⟨hev.mono fun y hy => h.f_eq y hy, fun c => hev.mono fun y hy => h.w_eq c y hy⟩

/-- A continuous `g` bounded on `{1 < |y| ≤ 9}` is bounded on `{|y| = 1}`. -/
theorem bound_on_sphere {g : E2 → ℝ} (hg : Continuous g) {K : ℝ}
    (h : ∀ y : E2, 1 < ‖y‖ → ‖y‖ ≤ 9 → |g y| ≤ K) {x : E2} (hx : ‖x‖ = 1) : |g x| ≤ K := by
  have ht : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • x) atTop (𝓝 x) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).smul_const x
    simpa using this
  refine (isClosed_le (continuous_abs.comp hg) continuous_const).mem_of_tendsto ht
    (Eventually.of_forall fun n => h _ ?_ ?_)
  · rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith

/-- Uniform bounds for an admissible pair on `{1 ≤ |x| ≤ 9}`. -/
theorem adm_bounds (C : FvKCone) : ∃ K, 0 ≤ K ∧ ∀ {w : Fin 2 → E2 → ℝ} {f : E2 → ℝ},
    Admissible C w f → ∀ x ∈ annR, |f x| ≤ K ∧ (∀ a, |pd a f x| ≤ K) ∧
      (∀ a b, |pd a (pd b f) x| ≤ K) ∧ (∀ c, |w c x| ≤ K) ∧ (∀ a c, |pd a (w c) x| ≤ K) := by
  obtain ⟨K, hK0, hK⟩ := cone_bounds C
  refine ⟨K, hK0, fun {w f} h x hx => ?_⟩
  have hout : ∀ y : E2, 1 < ‖y‖ → ‖y‖ ≤ 9 → |f y| ≤ K ∧ (∀ a, |pd a f y| ≤ K) ∧
      (∀ a b, |pd a (pd b f) y| ≤ K) ∧ (∀ c, |w c y| ≤ K) ∧ (∀ a c, |pd a (w c) y| ≤ K) :=
    fun y hy1 hy9 => by
    obtain ⟨hf, hw⟩ := adm_eventually h hy1
    obtain ⟨k1, k2, k3, k4, k5⟩ := hK y ⟨hy1.le, hy9⟩
    refine ⟨by rw [hf.eq_of_nhds]; exact k1, fun a => by rw [pd_congr hf]; exact k2 a,
      fun a b => by rw [pd_pd_congr hf]; exact k3 a b,
      fun c => by rw [(hw c).eq_of_nhds]; exact k4 c,
      fun a c => by rw [pd_congr (hw c)]; exact k5 a c⟩
  rcases hx.1.lt_or_eq with h1 | h1
  · exact hout x h1 hx.2
  · have hx1 : ‖x‖ = 1 := h1.symm
    have cf := h.f_smooth
    have cw := h.w_smooth
    refine ⟨bound_on_sphere cf.continuous (fun y a b => (hout y a b).1) hx1,
      fun a => bound_on_sphere (continuous_pd_of_C1 (cf.of_le (by norm_num)) a)
        (fun y h1 h2 => (hout y h1 h2).2.1 a) hx1,
      fun a b => bound_on_sphere (continuous_pd_of_C1 (contDiff_one_pd cf b) a)
        (fun y h1 h2 => (hout y h1 h2).2.2.1 a b) hx1,
      fun c => bound_on_sphere (cw c).continuous (fun y h1 h2 => (hout y h1 h2).2.2.2.1 c) hx1,
      fun a c => bound_on_sphere (continuous_pd_of_C1 (cw c) a)
        (fun y h1 h2 => (hout y h1 h2).2.2.2.2 a c) hx1⟩

/-! ### The extension -/

/-- `χ₈ = 1` on `B̄₄`, `0` off `B₈`. -/
def chi8 : ContDiffBump (0 : E2) := ⟨4, 8, by norm_num, by norm_num⟩

def extF (f : E2 → ℝ) (x : E2) : ℝ := chi8 x * f x

def extW (w : Fin 2 → E2 → ℝ) (c : Fin 2) (x : E2) : ℝ := chi8 x * w c x

theorem chi8_bounds : ∃ M, 0 ≤ M ∧ ∀ a b y, |pd a chi8 y| ≤ M ∧ |pd a (pd b chi8) y| ≤ M := by
  have h1 : ∀ a, IsCc (pd a chi8) := fun a =>
    ⟨continuous_pd_of_C1 chi8.contDiff a, hasCompactSupport_pd chi8.hasCompactSupport a⟩
  have h2 : ∀ a b, IsCc (pd a (pd b chi8)) := fun a b =>
    ⟨continuous_pd_of_C1 (contDiff_one_pd (chi8.contDiff (n := 2)) b) a,
      hasCompactSupport_pd (hasCompactSupport_pd chi8.hasCompactSupport b) a⟩
  choose M1 hM1 using fun a => (h1 a).exists_bound
  choose M2 hM2 using fun p : Fin 2 × Fin 2 => (h2 p.1 p.2).exists_bound
  refine ⟨∑ a, |M1 a| + ∑ p, |M2 p|, by positivity, fun a b y => ⟨?_, ?_⟩⟩
  · refine (hM1 a y).trans ((le_abs_self _).trans ?_)
    have := Finset.single_le_sum (f := fun a => |M1 a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)
    have : 0 ≤ ∑ p, |M2 p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · refine (hM2 (a, b) y).trans ((le_abs_self _).trans ?_)
    have := Finset.single_le_sum (f := fun p => |M2 p|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (a, b))
    have : 0 ≤ ∑ a, |M1 a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

theorem chi8_eventually_one {x : E2} (hx : ‖x‖ < 4) : (chi8 : E2 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  exact chi8.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact le_of_lt hy)

theorem chi8_eventually_zero {x : E2} (hx : 8 < ‖x‖) : (chi8 : E2 → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (Set.mem_ofPred.2 hx)] with y hy
  exact chi8.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hy)

theorem extF_eventually {f : E2 → ℝ} {x : E2} (hx : ‖x‖ < 4) : extF f =ᶠ[𝓝 x] f := by
  filter_upwards [chi8_eventually_one hx] with y hy
  simp [extF, hy]

theorem extF_eventually_zero {f : E2 → ℝ} {x : E2} (hx : 8 < ‖x‖) :
    extF f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [chi8_eventually_zero hx] with y hy
  simp [extF, hy]

theorem extW_eventually {w : Fin 2 → E2 → ℝ} {x : E2} (hx : ‖x‖ < 4) (c : Fin 2) :
    extW w c =ᶠ[𝓝 x] w c := by
  filter_upwards [chi8_eventually_one hx] with y hy
  simp [extW, hy]

theorem contDiff_extF {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (extF f) ∧ HasCompactSupport (extF f) :=
  ⟨chi8.contDiff.mul hf, chi8.hasCompactSupport.mul_right⟩

theorem contDiff_extW {w : Fin 2 → E2 → ℝ} (hw : ∀ c, ContDiff ℝ 1 (w c)) (c : Fin 2) :
    ContDiff ℝ 1 (extW w c) ∧ HasCompactSupport (extW w c) :=
  ⟨chi8.contDiff.mul (hw c), chi8.hasCompactSupport.mul_right⟩

theorem pd_eq_zero_of_eventually {u : E2 → ℝ} {x : E2} (h : u =ᶠ[𝓝 x] fun _ => 0) (a : Fin 2) :
    pd a u x = 0 := by
  rw [pd_congr h]; simp [pd]

theorem pd_pd_eq_zero_of_eventually {u : E2 → ℝ} {x : E2} (h : u =ᶠ[𝓝 x] fun _ => 0)
    (a b : Fin 2) : pd a (pd b u) x = 0 := by
  rw [pd_pd_congr h]
  have : pd b (fun _ : E2 => (0 : ℝ)) = fun _ => 0 := by funext y; simp [pd]
  rw [this]; simp [pd]

/-- `|D²F| ≤ K₂` on `{|x| ≥ 1}`. -/
theorem extF_hess (C : FvKCone) : ∃ K₂, 0 ≤ K₂ ∧ ∀ {w : Fin 2 → E2 → ℝ} {f : E2 → ℝ},
    Admissible C w f → ∀ x : E2, 1 ≤ ‖x‖ → ∀ i j, |pd i (pd j (extF f)) x| ≤ K₂ := by
  obtain ⟨K, hK0, hK⟩ := adm_bounds C
  obtain ⟨M, hM0, hM⟩ := chi8_bounds
  refine ⟨3 * M * K + K, by positivity, fun {w f} h x h1 i j => ?_⟩
  by_cases h9 : ‖x‖ ≤ 9
  · obtain ⟨k1, k2, k3, -⟩ := hK h x ⟨h1, h9⟩
    rw [show extF f = fun y => chi8 y * f y from rfl,
      pd_pd_mul (chi8.contDiff (n := 2)) h.f_smooth i j x]
    have c0 := chi8.le_one (x := x)
    have c0' := chi8.nonneg' x
    have e1 := mul_le_mul (hM i j x).2 k1 (abs_nonneg _) hM0
    have e2 := mul_le_mul (hM j j x).1 (k2 i) (abs_nonneg _) hM0
    have e3 := mul_le_mul (hM i i x).1 (k2 j) (abs_nonneg _) hM0
    have e4 := mul_le_mul c0 (k3 i j) (abs_nonneg _) zero_le_one
    calc _ ≤ |pd i (pd j chi8) x| * |f x| + |pd j chi8 x| * |pd i f x| +
          (|pd i chi8 x| * |pd j f x| + |chi8 x| * |pd i (pd j f) x|) := by
          rw [← abs_mul, ← abs_mul, ← abs_mul, ← abs_mul]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ _ := by rw [abs_of_nonneg c0']; linarith
  · push Not at h9
    rw [pd_pd_eq_zero_of_eventually (extF_eventually_zero (by linarith)), abs_zero]
    positivity

/-- **Bending of the extension**: `‖D²F‖² ≤ ∫_{B₁}|D²f|² + C_ext`. -/
theorem extF_hessSq (C : FvKCone) : ∃ Cext, 0 ≤ Cext ∧ ∀ {w : Fin 2 → E2 → ℝ} {f : E2 → ℝ},
    Admissible C w f → ∫ x, hessSq (extF f) x ≤ (∫ x in ball 0 1, hessSq f x) + Cext := by
  obtain ⟨K₂, hK0, hK⟩ := extF_hess C
  refine ⟨4 * K₂ ^ 2 * (81 * π), by positivity, fun {w f} h => ?_⟩
  obtain ⟨hF, hFc⟩ := contDiff_extF h.f_smooth
  have hcont : ∀ (u : E2 → ℝ), ContDiff ℝ 2 u → Continuous (hessSq u) := fun u hu => by
    unfold hessSq
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_pd_of_C1 (contDiff_one_pd hu j) i).pow 2
  have hHc : HasCompactSupport (hessSq (extF f)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) 9) fun x hx => ?_
    have hx' : 8 < ‖x‖ := by simp at hx; linarith
    simp [hessSq, pd_pd_eq_zero_of_eventually (extF_eventually_zero hx')]
  have hint : Integrable (hessSq (extF f)) := (hcont _ hF).integrable_of_hasCompactSupport hHc
  rw [← integral_add_compl (measurableSet_ball (x := (0 : E2)) (ε := 1)) hint]
  refine add_le_add (le_of_eq ?_) ?_
  · refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hx' : ‖x‖ < 4 := by rw [mem_ball_zero_iff] at hx; linarith
    simp only [hessSq, pd_pd_congr (extF_eventually hx')]
  · have hK9 : IntegrableOn (fun _ : E2 => 4 * K₂ ^ 2) (closedBall (0 : E2) 9) :=
      integrableOn_const (by rw [EuclideanSpace.volume_closedBall_fin_two]; finiteness)
    have hpt : ∀ x, x ∈ (ball (0 : E2) 1)ᶜ →
        hessSq (extF f) x ≤ (closedBall (0 : E2) 9).indicator (fun _ => 4 * K₂ ^ 2) x := by
      intro x hx
      simp only [mem_compl_iff, mem_ball_zero_iff, not_lt] at hx
      by_cases h9 : ‖x‖ ≤ 9
      · rw [indicator_of_mem (by simpa using h9)]
        simp only [hessSq, Fin.sum_univ_two]
        have b : ∀ i j, pd i (pd j (extF f)) x ^ 2 ≤ K₂ ^ 2 := fun i j =>
          sq_le_sq' (abs_le.1 (hK h x hx i j)).1 (abs_le.1 (hK h x hx i j)).2
        linarith [b 0 0, b 0 1, b 1 0, b 1 1]
      · push Not at h9
        rw [indicator_of_notMem (by simp; linarith)]
        simp [hessSq, pd_pd_eq_zero_of_eventually (extF_eventually_zero (show 8 < ‖x‖ by linarith))]
    calc ∫ x in (ball (0 : E2) 1)ᶜ, hessSq (extF f) x
        ≤ ∫ x in (ball (0 : E2) 1)ᶜ, (closedBall (0 : E2) 9).indicator (fun _ => 4 * K₂ ^ 2) x :=
          setIntegral_mono_on hint.integrableOn
            ((integrable_indicator_iff measurableSet_closedBall).2 hK9).integrableOn
            measurableSet_ball.compl hpt
      _ ≤ ∫ x, (closedBall (0 : E2) 9).indicator (fun _ => 4 * K₂ ^ 2) x :=
          setIntegral_le_integral ((integrable_indicator_iff measurableSet_closedBall).2 hK9)
            (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => by positivity) x)
      _ = 4 * K₂ ^ 2 * (81 * π) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
            volume_closedBall_real _ (by norm_num)]; ring

/-- The strain of the extension equals that of `(w, f)` on `B₄`. -/
theorem strain_ext_eq {w : Fin 2 → E2 → ℝ} {f : E2 → ℝ} {x : E2} (h4 : ‖x‖ < 4) (a b : Fin 2) :
    strain (extW w) (extF f) a b x = strain w f a b x := by
  unfold strain
  rw [pd_congr (extW_eventually h4 b), pd_congr (extW_eventually h4 a),
    pd_congr (extF_eventually h4), pd_congr (extF_eventually h4)]

end ClampedCone
