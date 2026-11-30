/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.FvK.Part1
/-!
# Proof of [CC] Theorem 3.1, part 2: the membrane identity ([CC] §6, (F2) and Step 4)

- `integral_mul_Pm_comm`: `∫ ψ P_m g = ∫ (P_m ψ) g` (the kernels are even);
- `membrane_identity_C2`: `∫ φ det D²U = -∫ e(W,U) : cof D²φ` for `U ∈ C²_c`, `W ∈ C¹` and
  `φ ∈ C^∞_c`, by approximation of `U` with `ω_m * U` (uniform convergence of `D²(ω_m * U)`);
- `abs_integral_mul_hessDet_ext_le`: for the extension `U = χ₈ f`, `W = χ₈ w` of an admissible
  pair and `φ` vanishing off `B₃`, `|∫ φ det D²U| ≤ ‖e(w,f)‖_{L²(B₁)} ‖D²φ‖_{L²(B₁)}`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

/-! ### Symmetry of `P_m` -/

/-- `∫ ψ P_m g = ∫ (P_m ψ) g`. -/
theorem integral_mul_Pm_comm (ker : Kernel) (m N : ℕ) {ψ g : E2 → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hg : Continuous g) :
    ∫ x, ψ x * Pm ker m N g x = ∫ x, Pm ker m N ψ x * g x := by
  rcases lt_or_ge m N with h | h
  swap
  · rw [Pm_of_le ker h, Pm_of_le ker h]
  obtain ⟨c₁, -, hΩ⟩ := OmegaK_props ker
  obtain ⟨hΩs, -, hΩe, -, hΩ0, -⟩ := hΩ m (N - m - 1)
  set Ω := OmegaK ker m (N - m - 1)
  rw [Pm_eq_conv ker h hg, Pm_eq_conv ker h hψ]
  simp only [Conv.conv_eq_swap]
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall 0
  set F : E2 → E2 → ℝ := fun x y => ψ x * (Ω (x - y) * g y)
  have hFc : Continuous (Function.uncurry F) :=
    (hψ.comp continuous_fst).mul ((hΩs.continuous.comp (continuous_fst.sub continuous_snd)).mul
      (hg.comp continuous_snd))
  have hFs : HasCompactSupport (Function.uncurry F) := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : E2) R).prod
      (isCompact_closedBall (0 : E2) (R + epsM m))) fun p hp => ?_
    simp only [Function.uncurry, F]
    by_cases h1 : p.1 ∈ tsupport ψ
    · have h1' : ‖p.1‖ ≤ R := by simpa using hR h1
      have h2 : R + epsM m < ‖p.2‖ := by
        by_contra hc
        push Not at hc
        exact hp ⟨by simpa using h1', by simpa using hc⟩
      have : epsM m / 2 ≤ ‖p.1 - p.2‖ := by
        have := norm_sub_norm_le p.2 p.1
        rw [norm_sub_rev] at this
        have := epsM_pos m
        linarith
      rw [hΩ0 _ this]; ring
    · rw [image_eq_zero_of_notMem_tsupport h1]; ring
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) :=
    hFc.integrable_of_hasCompactSupport hFs
  calc ∫ x, ψ x * ∫ y, Ω (x - y) * g y = ∫ x, ∫ y, F x y := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [F]; rw [integral_const_mul]
    _ = ∫ y, ∫ x, F x y := integral_integral_swap hFi
    _ = ∫ y, (∫ x, Ω (y - x) * ψ x) * g y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [F]
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have : Ω (x - y) = Ω (y - x) := by rw [← neg_sub, hΩe]
        simp only [this]; ring

/-! ### Uniform bounds on compact sets -/

theorem exists_bound_family {ι : Type*} [Finite ι] {g : ι → E2 → ℝ}
    (hg : ∀ i, Continuous (g i)) (hgc : ∀ i, HasCompactSupport (g i)) :
    ∃ M, 0 ≤ M ∧ ∀ i y, |g i y| ≤ M := by
  have := Fintype.ofFinite ι
  choose M hM using fun i => (show IsCc (g i) from ⟨hg i, hgc i⟩).exists_bound
  refine ⟨∑ i, |M i|, by positivity, fun i y => (hM i y).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- `|∫ f| ≤ c |K|` if `f` vanishes off the compact set `K` and `|f| ≤ c` on `K`. -/
theorem abs_integral_le_of_compact {f : E2 → ℝ} {K : Set E2} (hK : IsCompact K) {c : ℝ}
    (h0 : ∀ x ∉ K, f x = 0) (hc : ∀ x ∈ K, |f x| ≤ c) : |∫ x, f x| ≤ c * volume.real K := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := K) (f := f) (C := c)
    hK.measure_lt_top fun x hx => by rw [Real.norm_eq_abs]; exact hc x hx
  rwa [Real.norm_eq_abs] at this

theorem abs_mul_sub_mul_le {a b a' b' K δ : ℝ} (ha' : |a'| ≤ K) (hb : |b| ≤ K)
    (hda : |a - a'| ≤ δ) (hdb : |b - b'| ≤ δ) : |a * b - a' * b'| ≤ 2 * K * δ := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hK : 0 ≤ K := le_trans (abs_nonneg _) hb
  have h1 := mul_le_mul hda hb (abs_nonneg _) (le_trans (abs_nonneg _) hda)
  have h2 := mul_le_mul ha' hdb (abs_nonneg _) hK
  linarith

theorem pd_zero_fun (i : Fin 2) : pd i (fun _ : E2 => (0 : ℝ)) = fun _ => 0 := by
  funext x; simp [pd]

/-! ### The identity `det D²U = -curl curl (½ ∇U ⊗ ∇U)` for `U ∈ C²_c` -/

/-- `½ ∇U ⊗ ∇U : cof D²φ`. -/
def quadDot (U φ : E2 → ℝ) (x : E2) : ℝ :=
  cofDotS (fun x => pd 0 U x * pd 0 U x / 2) (fun x => pd 0 U x * pd 1 U x / 2)
    (fun x => pd 1 U x * pd 1 U x / 2) φ x

theorem integral_hessDet_smooth {G : E2 → ℝ} (hG : IsSmoothCc G) {φ : E2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) : ∫ x, φ x * hessDet G x = -∫ x, quadDot G φ x := by
  have hW : ∀ c : Fin 2, IsSmoothCc ((fun _ _ => 0 : Fin 2 → E2 → ℝ) c) := fun c =>
    ⟨contDiff_const, HasCompactSupport.zero⟩
  rw [membrane_identity hW hG hφ]
  congr 1
  have e : ∀ a c, strain (fun _ _ => 0 : Fin 2 → E2 → ℝ) G a c =
      fun x => pd a G x * pd c G x / 2 := fun a c => by
    funext x; simp only [strain, pd_zero_fun]; ring
  simp only [e, quadDot]

theorem continuous_quadDot {U : E2 → ℝ} (hU : ContDiff ℝ 1 U) {φ : E2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) : Continuous (quadDot U φ) := by
  have hp : ∀ a, Continuous (pd a U) := continuous_pd_of_C1 hU
  have hq : ∀ a b, Continuous (pd a (pd b φ)) := continuous_pd_pd hφ
  unfold quadDot cofDotS
  exact (((((hp 0).mul (hp 0)).div_const 2).mul (hq 1 1)).sub
    ((continuous_const.mul (((hp 0).mul (hp 1)).div_const 2)).mul (hq 0 1))).add
    ((((hp 1).mul (hp 1)).div_const 2).mul (hq 0 0))

theorem pd_pd_eq_zero_of_notMem_tsupport {φ : E2 → ℝ} {x : E2} (hx : x ∉ tsupport φ)
    (a b : Fin 2) : pd a (pd b φ) x = 0 :=
  pd_pd_eq_zero_of_eventually ((notMem_tsupport_iff_eventuallyEq).1 hx) a b

theorem integral_hessDet_C2 (ker : Kernel) {U : E2 → ℝ} (hU : ContDiff ℝ 2 U)
    (hUc : HasCompactSupport U) {φ : E2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, φ x * hessDet U x = -∫ x, quadDot U φ x := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  set K := tsupport φ
  have hK : IsCompact K := hφc
  -- bounds
  obtain ⟨Kφ, hKφ0, hKφ⟩ := exists_bound_family (ι := Option (Fin 2 × Fin 2))
    (g := fun o => match o with | none => φ | some p => pd p.1 (pd p.2 φ))
    (fun o => by cases o <;> simp only <;> [exact hφ2.continuous; exact continuous_pd_pd hφ2 _ _])
    (fun o => by cases o <;> simp only <;> [exact hφc; exact hasCompactSupport_pd_pd hφc _ _])
  obtain ⟨K1, hK10, hK1⟩ := exists_bound_family (g := fun a : Fin 2 => pd a U)
    (fun a => continuous_pd_of_C1 hU1 a) (fun a => hasCompactSupport_pd hUc a)
  obtain ⟨K2, hK20, hK2⟩ := exists_bound_family (g := fun p : Fin 2 × Fin 2 => pd p.1 (pd p.2 U))
    (fun p => continuous_pd_pd hU p.1 p.2) (fun p => hasCompactSupport_pd_pd hUc p.1 p.2)
  set KU := K1 + K2
  have hKU1 : ∀ a y, |pd a U y| ≤ KU := fun a y => (hK1 a y).trans (by simp only [KU]; linarith)
  have hKU2 : ∀ a b y, |pd a (pd b U) y| ≤ KU := fun a b y =>
    (hK2 (a, b) y).trans (by simp only [KU]; linarith)
  have hφb : ∀ y, |φ y| ≤ Kφ := fun y => hKφ none y
  have hφb2 : ∀ a b y, |pd a (pd b φ) y| ≤ Kφ := fun a b y => hKφ (some (a, b)) y
  set V := volume.real K
  have hV : 0 ≤ V := measureReal_nonneg
  -- the defect `D = ∫ φ det D²U + ∫ quadDot U φ`
  have hint : ∀ (G : E2 → ℝ), ContDiff ℝ 2 G →
      Integrable (fun x => φ x * hessDet G x) ∧ Integrable (quadDot G φ) := fun G hG => by
    have hcd : Continuous (hessDet G) := by
      unfold hessDet
      exact ((continuous_pd_pd hG 0 0).mul (continuous_pd_pd hG 1 1)).sub
        ((continuous_pd_pd hG 0 1).mul (continuous_pd_pd hG 1 0))
    refine ⟨(hφ2.continuous.mul hcd).integrable_of_hasCompactSupport hφc.mul_right,
      (continuous_quadDot (hG.of_le (by norm_num)) hφ2).integrable_of_hasCompactSupport ?_⟩
    refine HasCompactSupport.intro hK fun x hx => ?_
    simp [quadDot, cofDotS, pd_pd_eq_zero_of_notMem_tsupport hx]
  suffices hD : |(∫ x, φ x * hessDet U x) + ∫ x, quadDot U φ x| ≤ 0 by
    have := abs_nonpos_iff.1 hD; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (8 * KU * Kφ * V + 1)
  have hδ : 0 < δ := by positivity
  have hδε : 8 * KU * Kφ * δ * V ≤ ε := by
    simp only [δ]
    rw [show 8 * KU * Kφ * (ε / (8 * KU * Kφ * V + 1)) * V =
      ε * ((8 * KU * Kφ * V) / (8 * KU * Kφ * V + 1)) by ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  -- approximation
  have ev1 : ∀ a : Fin 2, ∀ᶠ m in atTop, ∀ N x, |Pm ker m N (pd a U) x - pd a U x| ≤ δ :=
    fun a => eventually_abs_Pm_sub_le ker (continuous_pd_of_C1 hU1 a) (hasCompactSupport_pd hUc a)
        hδ
  have ev2 : ∀ a b : Fin 2, ∀ᶠ m in atTop,
      ∀ N x, |Pm ker m N (pd a (pd b U)) x - pd a (pd b U) x| ≤ δ := fun a b =>
    eventually_abs_Pm_sub_le ker (continuous_pd_pd hU a b) (hasCompactSupport_pd_pd hUc a b) hδ
  obtain ⟨m, h0, h1, h00, h01, h10, h11⟩ := ((ev1 0).and ((ev1 1).and ((ev2 0 0).and
    ((ev2 0 1).and ((ev2 1 0).and (ev2 1 1)))))).exists
  set G := Pm ker m (m + 1) U
  have hGs : IsSmoothCc G := ⟨contDiff_Pm ker (Nat.lt_succ_self m) hU.continuous,
    hasCompactSupport_Pm ker m (m + 1) hUc⟩
  have hG2 : ContDiff ℝ 2 G := hGs.1.of_le (by simp)
  have hGid := integral_hessDet_smooth hGs hφ2
  have hpG : ∀ a, pd a G = Pm ker m (m + 1) (pd a U) := fun a => pd_Pm ker m (m + 1) hU1 a
  have hppG : ∀ a b, pd a (pd b G) = Pm ker m (m + 1) (pd a (pd b U)) := fun a b =>
    pd_pd_Pm ker m (m + 1) hU a b
  have hd1 : ∀ a x, |pd a U x - pd a G x| ≤ δ := fun a x => by
    rw [abs_sub_comm, hpG]
    fin_cases a
    · exact h0 _ x
    · exact h1 _ x
  have hd2 : ∀ a b x, |pd a (pd b U) x - pd a (pd b G) x| ≤ δ := fun a b x => by
    rw [abs_sub_comm, hppG]
    fin_cases a <;> fin_cases b
    · exact h00 _ x
    · exact h01 _ x
    · exact h10 _ x
    · exact h11 _ x
  have hG1b : ∀ a x, |pd a G x| ≤ KU := fun a x => by
    rw [hpG]; exact abs_Pm_le ker m (m + 1) (continuous_pd_of_C1 hU1 a) (hKU1 a) x
  have hG2b : ∀ a b x, |pd a (pd b G) x| ≤ KU := fun a b x => by
    rw [hppG]; exact abs_Pm_le ker m (m + 1) (continuous_pd_pd hU a b) (hKU2 a b) x
  -- the pointwise bound
  obtain ⟨iU1, iU2⟩ := hint U hU
  obtain ⟨iG1, iG2⟩ := hint G hG2
  have hsplit : (∫ x, φ x * hessDet U x) + ∫ x, quadDot U φ x =
      ∫ x, (φ x * (hessDet U x - hessDet G x) + (quadDot U φ x - quadDot G φ x)) := by
    have e : (fun x => φ x * (hessDet U x - hessDet G x) + (quadDot U φ x - quadDot G φ x)) =
        fun x => (φ x * hessDet U x + quadDot U φ x) - (φ x * hessDet G x + quadDot G φ x) := by
      funext x; ring
    rw [e, integral_sub (f := fun x => φ x * hessDet U x + quadDot U φ x)
      (g := fun x => φ x * hessDet G x + quadDot G φ x) (iU1.add iU2) (iG1.add iG2),
      integral_add (f := fun x => φ x * hessDet U x) (g := fun x => quadDot U φ x) iU1 iU2,
      integral_add (f := fun x => φ x * hessDet G x) (g := fun x => quadDot G φ x) iG1 iG2, hGid]
    ring
  rw [hsplit, zero_add]
  refine le_trans (abs_integral_le_of_compact hK (c := 8 * KU * Kφ * δ) (fun x hx => ?_)
    (fun x _ => ?_)) hδε
  · simp [quadDot, cofDotS, pd_pd_eq_zero_of_notMem_tsupport hx,
      image_eq_zero_of_notMem_tsupport hx]
  · have hdet : |hessDet U x - hessDet G x| ≤ 4 * KU * δ := by
      unfold hessDet
      have a1 := abs_mul_sub_mul_le (hG2b 0 0 x) (hKU2 1 1 x) (hd2 0 0 x) (hd2 1 1 x)
      have a2 := abs_mul_sub_mul_le (hG2b 0 1 x) (hKU2 1 0 x) (hd2 0 1 x) (hd2 1 0 x)
      rw [show pd 0 (pd 0 U) x * pd 1 (pd 1 U) x - pd 0 (pd 1 U) x * pd 1 (pd 0 U) x -
        (pd 0 (pd 0 G) x * pd 1 (pd 1 G) x - pd 0 (pd 1 G) x * pd 1 (pd 0 G) x) =
        (pd 0 (pd 0 U) x * pd 1 (pd 1 U) x - pd 0 (pd 0 G) x * pd 1 (pd 1 G) x) -
        (pd 0 (pd 1 U) x * pd 1 (pd 0 U) x - pd 0 (pd 1 G) x * pd 1 (pd 0 G) x) by ring]
      refine (abs_sub _ _).trans ?_
      linarith
    have hq : ∀ a c, |pd a U x * pd c U x / 2 - pd a G x * pd c G x / 2| ≤ KU * δ := fun a c => by
      have := abs_mul_sub_mul_le (hG1b a x) (hKU1 c x) (hd1 a x) (hd1 c x)
      rw [← sub_div, abs_div, abs_two]; linarith
    have hquad : |quadDot U φ x - quadDot G φ x| ≤ 4 * KU * Kφ * δ := by
      unfold quadDot cofDotS
      rw [show pd 0 U x * pd 0 U x / 2 * pd 1 (pd 1 φ) x - 2 * (pd 0 U x * pd 1 U x / 2) *
          pd 0 (pd 1 φ) x + pd 1 U x * pd 1 U x / 2 * pd 0 (pd 0 φ) x -
          (pd 0 G x * pd 0 G x / 2 * pd 1 (pd 1 φ) x - 2 * (pd 0 G x * pd 1 G x / 2) *
          pd 0 (pd 1 φ) x + pd 1 G x * pd 1 G x / 2 * pd 0 (pd 0 φ) x) =
          (pd 0 U x * pd 0 U x / 2 - pd 0 G x * pd 0 G x / 2) * pd 1 (pd 1 φ) x -
          2 * ((pd 0 U x * pd 1 U x / 2 - pd 0 G x * pd 1 G x / 2) * pd 0 (pd 1 φ) x) +
          (pd 1 U x * pd 1 U x / 2 - pd 1 G x * pd 1 G x / 2) * pd 0 (pd 0 φ) x by ring]
      have b1 := mul_le_mul (hq 0 0) (hφb2 1 1 x) (abs_nonneg _) (by positivity)
      have b2 := mul_le_mul (hq 0 1) (hφb2 0 1 x) (abs_nonneg _) (by positivity)
      have b3 := mul_le_mul (hq 1 1) (hφb2 0 0 x) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at b1 b2 b3
      set A1 := (pd 0 U x * pd 0 U x / 2 - pd 0 G x * pd 0 G x / 2) * pd 1 (pd 1 φ) x
      set A2 := (pd 0 U x * pd 1 U x / 2 - pd 0 G x * pd 1 G x / 2) * pd 0 (pd 1 φ) x
      set A3 := (pd 1 U x * pd 1 U x / 2 - pd 1 G x * pd 1 G x / 2) * pd 0 (pd 0 φ) x
      have t : |A1 - 2 * A2 + A3| ≤ |A1| + 2 * |A2| + |A3| := by
        calc |A1 - 2 * A2 + A3| ≤ |A1 - 2 * A2| + |A3| := abs_add_le _ _
          _ ≤ |A1| + |2 * A2| + |A3| := by gcongr; exact abs_sub _ _
          _ = _ := by rw [abs_mul (2 : ℝ) A2, abs_two]
      linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul (hφb x) hdet (abs_nonneg _) hKφ0
    nlinarith

/-! ### The membrane identity for `U ∈ C²_c`, `W ∈ C¹` -/

/-- **[CC] (F2)**: `∫ φ det D²U = -∫ e(W,U) : cof D²φ` for `U ∈ C²_c`, `W ∈ C¹`, `φ ∈ C^∞_c`. -/
theorem membrane_identity_C2 (ker : Kernel) {W : Fin 2 → E2 → ℝ} (hW : ∀ c, ContDiff ℝ 1 (W c))
    {U : E2 → ℝ} (hU : ContDiff ℝ 2 U) (hUc : HasCompactSupport U) {φ : E2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, φ x * hessDet U x =
      -∫ x, cofDotS (strain W U 0 0) (strain W U 0 1) (strain W U 1 1) φ x := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  set T : Fin 2 → Fin 2 → Fin 2 → Fin 2 → E2 → ℝ := fun a b i c x =>
    pd a (pd b φ) x * pd i (W c) x
  have hη : ∀ a b, ContDiff ℝ 1 (pd a (pd b φ)) := fun a b =>
    (contDiff_pd_smooth (contDiff_pd_smooth hφ b) a).of_le (by simp)
  have hTi : ∀ a b i c, Integrable (T a b i c) := fun a b i c =>
    ((continuous_pd_pd hφ2 a b).mul (continuous_pd_of_C1 (hW c) i)).integrable_of_hasCompactSupport
      (hasCompactSupport_pd_pd hφc a b).mul_right
  have hI : ∀ a b i c, ∫ x, T a b i c x = -∫ x, pd i (pd a (pd b φ)) x * W c x :=
    fun a b i c => integral_mul_pd_eq_neg (hη a b) (hasCompactSupport_pd_pd hφc a b) (hW c) i
  have hpt : ∀ x, cofDotS (strain W U 0 0) (strain W U 0 1) (strain W U 1 1) φ x =
      (((T 1 1 0 0 x - T 0 1 0 1 x) - T 0 1 1 0 x) + T 0 0 1 1 x) + quadDot U φ x := fun x => by
    simp only [T, cofDotS, strain, quadDot]; ring
  have c1 : pd 0 (pd 1 (pd 1 φ)) = pd 1 (pd 0 (pd 1 φ)) :=
    pd_comm (contDiff_pd_smooth hφ 1 |>.of_le (by simp)) 0 1
  have c2 : pd 1 (pd 0 (pd 0 φ)) = pd 0 (pd 0 (pd 1 φ)) := by
    rw [pd_comm (contDiff_pd_smooth hφ 0 |>.of_le (by simp)) 1 0, pd_comm hφ2 1 0]
  have hA : ∫ x, (((T 1 1 0 0 x - T 0 1 0 1 x) - T 0 1 1 0 x) + T 0 0 1 1 x) = 0 := by
    rw [integral_add (f := fun x => T 1 1 0 0 x - T 0 1 0 1 x - T 0 1 1 0 x)
        (g := fun x => T 0 0 1 1 x) (((hTi 1 1 0 0).sub (hTi 0 1 0 1)).sub (hTi 0 1 1 0))
        (hTi 0 0 1 1),
      integral_sub (f := fun x => T 1 1 0 0 x - T 0 1 0 1 x) (g := fun x => T 0 1 1 0 x)
        ((hTi 1 1 0 0).sub (hTi 0 1 0 1)) (hTi 0 1 1 0),
      integral_sub (f := fun x => T 1 1 0 0 x) (g := fun x => T 0 1 0 1 x)
        (hTi 1 1 0 0) (hTi 0 1 0 1), hI, hI, hI, hI, c1, c2]
    ring
  have hQi : Integrable (quadDot U φ) :=
    (continuous_quadDot (hU.of_le (by norm_num)) hφ2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hφc fun x hx => by
        simp [quadDot, cofDotS, pd_pd_eq_zero_of_notMem_tsupport hx])
  simp only [hpt]
  rw [integral_add (f := fun x => T 1 1 0 0 x - T 0 1 0 1 x - T 0 1 1 0 x + T 0 0 1 1 x)
    (g := fun x => quadDot U φ x)
    ((((hTi 1 1 0 0).sub (hTi 0 1 0 1)).sub (hTi 0 1 1 0)).add (hTi 0 0 1 1)) hQi,
    hA, zero_add, integral_hessDet_C2 ker hU hUc hφ hφc]

/-! ### The membrane bound for the extension -/

/-- The strain of an admissible pair vanishes on `{|x| ≥ 1}`. -/
theorem strain_eq_zero_of_one_le {C : FvKCone} {w : Fin 2 → E2 → ℝ} {f : E2 → ℝ}
    (h : Admissible C w f) {x : E2} (hx : 1 ≤ ‖x‖) (a b : Fin 2) : strain w f a b x = 0 := by
  have hgt : ∀ y : E2, 1 < ‖y‖ → strain w f a b y = 0 := fun y hy => by
    obtain ⟨hf, hw⟩ := adm_eventually h hy
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, norm_zero] at hy; linarith
    have := C.strain_free y hy0 a b
    unfold strain at this ⊢
    rw [pd_congr hf, pd_congr hf, pd_congr (hw b), pd_congr (hw a)]
    exact this
  rcases eq_or_lt_of_le hx with h1 | h1
  · have := bound_on_sphere (g := strain w f a b)
      (continuous_strain h.w_smooth (h.f_smooth.of_le (by norm_num)) a b) (K := 0)
      (fun y hy _ => by rw [hgt y hy, abs_zero]) h1.symm
    exact abs_nonpos_iff.1 this
  · exact hgt x h1

theorem strainSq_eq' (w : Fin 2 → E2 → ℝ) (f : E2 → ℝ) (x : E2) :
    strainSq w f x = strain w f 0 0 x ^ 2 + 2 * strain w f 0 1 x ^ 2 + strain w f 1 1 x ^ 2 := by
  have h : strain w f 1 0 x = strain w f 0 1 x := by unfold strain; ring
  simp only [strainSq, Fin.sum_univ_two, h]; ring

/-- **Membrane bound** ([CC] §6, Step 4): for `φ ∈ C^∞_c` vanishing off `B₃`,
`|∫ φ det D²U| ≤ ‖e(w,f)‖_{L²(B₁)} ‖D²φ‖_{L²(B₁)}`, `U = χ₈ f`. -/
theorem abs_integral_mul_hessDet_ext_le (ker : Kernel) {C : FvKCone} {w : Fin 2 → E2 → ℝ}
    {f : E2 → ℝ} (h : Admissible C w f) {φ : E2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (h3 : ∀ x : E2, 3 < ‖x‖ → φ x = 0) :
    |∫ x, φ x * hessDet (extF f) x| ≤
      √(∫ x in ball 0 1, strainSq w f x) * √(∫ x in ball 0 1, hessSq φ x) := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  obtain ⟨hU, hUc⟩ := contDiff_extF h.f_smooth
  have hW := fun c => (contDiff_extW h.w_smooth c).1
  rw [membrane_identity_C2 ker hW hU hUc hφ hφc, abs_neg]
  set W := extW w
  set U := extF f
  set g := cofDotS (strain W U 0 0) (strain W U 0 1) (strain W U 1 1) φ
  have hzero : ∀ x ∉ ball (0 : E2) 1, g x = 0 := fun x hx => by
    rw [mem_ball_zero_iff, not_lt] at hx
    by_cases h4 : ‖x‖ < 4
    · have e : ∀ a b, strain W U a b x = 0 := fun a b => by
        rw [strain_ext_eq h4 a b]; exact strain_eq_zero_of_one_le h hx a b
      simp [g, cofDotS, e]
    · have hev : φ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (Set.mem_ofPred.2 (show (3 : ℝ) < ‖x‖ by linarith))] with y hy
        exact h3 y hy
      simp [g, cofDotS, pd_pd_eq_zero_of_eventually hev]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hB : ∀ {u : E2 → ℝ}, Continuous u → Integrable u (volume.restrict (ball (0 : E2) 1)) :=
    fun hu => (hu.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) 1)).mono_set
      ball_subset_closedBall
  have hS : ∀ a b, Continuous (strain W U a b) := fun a b =>
    continuous_strain hW (hU.of_le (by norm_num)) a b
  set sa : E2 → ℝ := fun x => √(strain W U 0 0 x ^ 2 + 2 * strain W U 0 1 x ^ 2 +
    strain W U 1 1 x ^ 2)
  set sb : E2 → ℝ := fun x => √(hessSq φ x)
  have csa : Continuous sa := Real.continuous_sqrt.comp ((((hS 0 0).pow 2).add
    (continuous_const.mul ((hS 0 1).pow 2))).add ((hS 1 1).pow 2))
  have csb : Continuous sb := Real.continuous_sqrt.comp (continuous_hessSq hφ2)
  have cg : Continuous g := by
    simp only [g]
    exact (((hS 0 0).mul (continuous_pd_pd hφ2 1 1)).sub ((continuous_const.mul (hS 0 1)).mul
      (continuous_pd_pd hφ2 0 1))).add ((hS 1 1).mul (continuous_pd_pd hφ2 0 0))
  have h1 : |∫ x in ball 0 1, g x| ≤ ∫ x in ball 0 1, sa x * sb x :=
    (abs_integral_le_integral_abs).trans (integral_mono (hB cg).abs (hB (csa.mul csb))
      fun x => abs_cofDotS_le hφ2 x)
  have h2 := integral_mul_le_sqrt (μ := volume.restrict (ball (0 : E2) 1)) (f := sa) (g := sb)
    (fun x => Real.sqrt_nonneg _) (fun x => Real.sqrt_nonneg _) (hB (csa.pow 2))
    (hB (csb.pow 2)) (hB (csa.mul csb))
  have hsa : ∀ x, sa x ^ 2 = strain W U 0 0 x ^ 2 + 2 * strain W U 0 1 x ^ 2 +
      strain W U 1 1 x ^ 2 := fun x => Real.sq_sqrt (by positivity)
  have hsb : ∀ x, sb x ^ 2 = hessSq φ x := fun x => Real.sq_sqrt (hessSq_nonneg φ x)
  simp only [hsa, hsb] at h2
  have he : ∫ x in ball 0 1, (strain W U 0 0 x ^ 2 + 2 * strain W U 0 1 x ^ 2 +
      strain W U 1 1 x ^ 2) = ∫ x in ball 0 1, strainSq w f x := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have h4 : ‖x‖ < 4 := by rw [mem_ball_zero_iff] at hx; linarith
    rw [strainSq_eq']; simp only [W, U, strain_ext_eq h4]
  rw [he] at h2
  exact h1.trans h2

end ClampedCone
