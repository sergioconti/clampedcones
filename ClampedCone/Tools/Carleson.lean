/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Tools.Defect
import ClampedCone.Tools.CarlesonSums
/-!
# The created charge is Carleson ([CC] Theorem 4.5)

Finite version: the finest band contributes the remainder `r_N(F)` (finest index `N`, see
`README.md`); the constant depends only on the kernel, not on `N`.

Main results:
- `carleson_L1`: `Σ_{m<N} ‖Q_m(F)‖₁ ≤ C (‖D²F‖² + r_N(F))`; the duality with `sign Q_m` is done
  with continuous test functions (`integral_abs_le_of_forall_test`);
- `carleson`: the tested form, the second statement of [CC] Theorem 4.5 (for `C¹` test
  functions), as a corollary.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace ClampedCone

namespace Charge

theorem pd_pd_add' {v w : E2 → ℝ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (i j : Fin 2) :
    pd i (pd j (fun y => v y + w y)) = fun y => pd i (pd j v) y + pd i (pd j w) y := by
  have h1 : pd j (fun y => v y + w y) = fun y => pd j v y + pd j w y :=
    funext fun y => pd_add (hv.differentiable (by norm_num)) (hw.differentiable (by norm_num)) j y
  rw [h1]
  exact funext fun y => pd_add ((contDiff_one_pd hv j).differentiable one_ne_zero)
    ((contDiff_one_pd hw j).differentiable one_ne_zero) i y

theorem pd_pd_sub' {v w : E2 → ℝ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (i j : Fin 2) :
    pd i (pd j (fun y => v y - w y)) = fun y => pd i (pd j v) y - pd i (pd j w) y := by
  have h1 : pd j (fun y => v y - w y) = fun y => pd j v y - pd j w y :=
    funext fun y => pd_sub (hv.differentiable (by norm_num)) (hw.differentiable (by norm_num)) j y
  rw [h1]
  exact funext fun y => pd_sub ((contDiff_one_pd hv j).differentiable one_ne_zero)
    ((contDiff_one_pd hw j).differentiable one_ne_zero) i y

theorem hessF_sub {v w : E2 → ℝ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (ι : Fin 2 × Fin 2) (x : E2) :
    hessF (fun y => v y - w y) ι x = hessF v ι x - hessF w ι x := by
  unfold hessF; rw [pd_pd_sub' hv hw]

theorem cofForm_add_right (u : E2 → ℝ) {v w : E2 → ℝ} (hv : ContDiff ℝ 2 v)
    (hw : ContDiff ℝ 2 w) (x : E2) :
    cofForm u (fun y => v y + w y) x = cofForm u v x + cofForm u w x := by
  unfold cofForm
  simp only [pd_pd_add' hv hw]
  ring

theorem charge1_add_right (ker : Kernel) (n : ℕ) {G v w : E2 → ℝ} (hG : ContDiff ℝ 2 G)
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : E2) :
    charge1 ker n G (fun y => v y + w y) x = charge1 ker n G v x + charge1 ker n G w x := by
  unfold charge1
  have e1 : mollStep ker n (fun y => v y + w y) =
      fun y => mollStep ker n v y + mollStep ker n w y :=
    funext (mollStep_add ker n hv.continuous hw.continuous)
  have sv : ContDiff ℝ 2 (mollStep ker n v) :=
    (contDiff_mollStep ker n hv.continuous).of_le (by simp)
  have sw : ContDiff ℝ 2 (mollStep ker n w) :=
    (contDiff_mollStep ker n hw.continuous).of_le (by simp)
  have e2 : cofForm G (fun y => v y + w y) = fun y => cofForm G v y + cofForm G w y :=
    funext (cofForm_add_right G hv hw)
  rw [e1, cofForm_add_right _ sv sw, e2,
    mollStep_add ker n (continuous_cofForm hG hv) (continuous_cofForm hG hw)]
  ring

/-- Adjointness of `P_{[m,n)}` (the kernels are even). -/
theorem integral_mul_Pm (ker : Kernel) (m n : ℕ) {f ψ : E2 → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hψ : Continuous ψ) :
    ∫ x, ψ x * Pm ker m n f x = ∫ x, Pm ker m n ψ x * f x := by
  rcases lt_or_ge m n with h | h
  · obtain ⟨c₁, -, hc⟩ := OmegaK_props ker
    obtain ⟨hs, -, he, -, hsupp, -⟩ := hc m (n - m - 1)
    have hKc : HasCompactSupport (OmegaK ker m (n - m - 1)) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : E2) (epsM m / 2)) fun x hx =>
        hsupp x (le_of_lt (not_le.1 (by simpa using hx)))
    rw [Pm_eq_conv ker h hf, Pm_eq_conv ker h hψ]
    exact integral_mul_conv hs.continuous hKc he hf hfc hψ
  · simp only [Pm_of_le ker h]

/-- The squared band `β_l² = ‖D²F_{l+1} - D²F_l‖²`. -/
def band (ker : Kernel) (l N : ℕ) (F : E2 → ℝ) : ℝ :=
  ∫ x, ∑ ι, (hessF (Pm ker (l + 1) N F) ι x - hessF (Pm ker l N F) ι x) ^ 2

theorem band_nonneg (ker : Kernel) (l N : ℕ) (F : E2 → ℝ) : 0 ≤ band ker l N F :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `‖D²(F_{n+1} - F_m)‖² ≤ (n - m + 1) Σ_{m ≤ l ≤ n} β_l²`. -/
theorem integral_hessF_diff_le (ker : Kernel) {F : E2 → ℝ} (hF : ContDiff ℝ 2 F)
    (hFc : HasCompactSupport F) {m n N : ℕ} (hmn : m ≤ n) :
    ∫ x, ∑ ι, hessF (fun y => Pm ker (n + 1) N F y - Pm ker m N F y) ι x ^ 2 ≤
      (((n - m : ℕ) : ℝ) + 1) * ∑ l ∈ Finset.Ico m (n + 1), band ker l N F := by
  have hP : ∀ k, ContDiff ℝ 2 (Pm ker k N F) := fun k => contDiff_two_Pm ker k N hF
  have hPc : ∀ k, HasCompactSupport (Pm ker k N F) := fun k => hasCompactSupport_Pm ker k N hFc
  have tele : ∀ ι x, hessF (fun y => Pm ker (n + 1) N F y - Pm ker m N F y) ι x =
      ∑ l ∈ Finset.Ico m (n + 1), (hessF (Pm ker (l + 1) N F) ι x - hessF (Pm ker l N F) ι x) := by
    intro ι x
    rw [hessF_sub (hP _) (hP _), Finset.sum_Ico_eq_sum_range]
    have := Finset.sum_range_sub (fun j => hessF (Pm ker (m + j) N F) ι x) (n + 1 - m)
    rw [show m + (n + 1 - m) = n + 1 by omega, Nat.add_zero] at this
    exact this.symm
  have card : ((Finset.Ico m (n + 1)).card : ℝ) = ((n - m : ℕ) : ℝ) + 1 := by
    rw [Nat.card_Ico, show n + 1 - m = (n - m) + 1 by omega]
    push_cast; ring
  have ib : ∀ l, Integrable fun x =>
      ∑ ι, (hessF (Pm ker (l + 1) N F) ι x - hessF (Pm ker l N F) ι x) ^ 2 := fun l =>
    integrable_finsetSum _ fun ι _ => integrable_sq_sub (continuous_hessF (hP _) ι)
      (continuous_hessF (hP _) ι) (hasCompactSupport_hessF (hPc _) ι)
      (hasCompactSupport_hessF (hPc _) ι)
  simp_rw [tele]
  calc ∫ x, ∑ ι, (∑ l ∈ Finset.Ico m (n + 1),
        (hessF (Pm ker (l + 1) N F) ι x - hessF (Pm ker l N F) ι x)) ^ 2
      ≤ ∫ x, (((n - m : ℕ) : ℝ) + 1) * ∑ l ∈ Finset.Ico m (n + 1),
          ∑ ι, (hessF (Pm ker (l + 1) N F) ι x - hessF (Pm ker l N F) ι x) ^ 2 := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)
          ((integrable_finsetSum _ fun l _ => ib l).const_mul _) (Eventually.of_forall fun x => ?_)
        beta_reduce
        rw [Finset.sum_comm, Finset.mul_sum, ← card]
        exact Finset.sum_le_sum fun ι _ => sq_sum_le_card_mul_sum_sq
    _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ fun l _ => ib l]
        rfl

/-- One term of the proof of [CC] Theorem 4.5: for `m ≤ n < N`, with `Ψ` a test function on the
scale `ε_m` (`|Ψ| ≤ 1`, `|∇Ψ| ≤ K/ε_m`, `K ≥ 1`),
`|∫ Ψ Q'_n(F_{n+1},F_{n+1})| ≤ K 2^{m-n} ((n-m+2) δ_n + C_F δ_m + Σ_{l=m}^n β_l²)/16`. -/
theorem carleson_term (ker : Kernel) {CF : ℝ} (hCF0 : 0 ≤ CF)
    (hCF : ∀ {F : E2 → ℝ}, ContDiff ℝ 2 F → HasCompactSupport F → ∀ {m N : ℕ}, m < N →
      epsM m ^ 2 * ∫ x, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        pd i (pd j (pd k (Pm ker m N F))) x ^ 2 ≤ CF * defect ker m N F)
    {F : E2 → ℝ} (hF : ContDiff ℝ 2 F) (hFc : HasCompactSupport F) {m n N : ℕ} (hmn : m ≤ n)
    (hnN : n < N) {Ψ : E2 → ℝ} (hΨ : ContDiff ℝ 1 Ψ) (hΨb : ∀ x, |Ψ x| ≤ 1)
    {K : ℝ} (hK : 1 ≤ K) (hΨL : ∀ x, pd 0 Ψ x ^ 2 + pd 1 Ψ x ^ 2 ≤ (K / epsM m) ^ 2) :
    |∫ x, Ψ x * charge1 ker n (Pm ker (n + 1) N F) (Pm ker (n + 1) N F) x| ≤
      K * ((1 / 2) ^ (n - m) * ((((n - m : ℕ) : ℝ) + 2) * defect ker n N F +
        CF * defect ker m N F + ∑ l ∈ Finset.Ico m (n + 1), band ker l N F) / 16) := by
  have hmN : m < N := lt_of_le_of_lt hmn hnN
  set G := Pm ker (n + 1) N F with hGdef
  set Fm := Pm ker m N F with hFmdef
  have hG : ContDiff ℝ 2 G := contDiff_two_Pm ker _ _ hF
  have hGc : HasCompactSupport G := hasCompactSupport_Pm ker _ _ hFc
  have hFms : ContDiff ℝ ∞ Fm := contDiff_Pm ker hmN hF.continuous
  have hFm : ContDiff ℝ 2 Fm := hFms.of_le (by simp)
  have hFmc : HasCompactSupport Fm := hasCompactSupport_Pm ker _ _ hFc
  set H : E2 → ℝ := fun y => G y - Fm y with hHdef
  have hH : ContDiff ℝ 2 H := hG.sub hFm
  have hHc : HasCompactSupport H := hGc.sub hFmc
  set e := epsM m with hedef
  set ρ : ℝ := (1 / 2) ^ (n - m) with hρdef
  have he : 0 < e := epsM_pos m
  have hρ : 0 < ρ := by positivity
  have hen : epsM n = e * ρ := by
    simp only [e, ρ, epsM]; rw [← pow_add, Nat.add_sub_cancel' hmn]
  set δn := defect ker n N F
  set δm := defect ker m N F
  set Sβ := ∑ l ∈ Finset.Ico m (n + 1), band ker l N F
  have hδn : δn = ∫ x, varW ker n (hessF G) x := defect_eq ker hnN hF hFc
  -- the split `Q'_n(G,G) = Q'_n(G,F_m) + Q'_n(G,G - F_m)`
  have hGe : (fun y => Fm y + H y) = G := by funext y; simp [H]
  have hsplit : ∀ x, charge1 ker n G G x = charge1 ker n G Fm x + charge1 ker n G H x :=
    fun x => by rw [← charge1_add_right ker n hG hFm hH x, hGe]
  have cΨ := hΨ.continuous
  have iQ : ∀ {v : E2 → ℝ}, ContDiff ℝ 2 v → HasCompactSupport v →
      Integrable fun x => Ψ x * charge1 ker n G v x := fun hv hvc =>
    (cΨ.mul (continuous_charge1 ker n hG hv)).integrable_of_hasCompactSupport
      (hasCompactSupport_charge1 ker n hvc).mul_left
  have e0 : ∫ x, Ψ x * charge1 ker n G G x =
      (∫ x, Ψ x * charge1 ker n G Fm x) + ∫ x, Ψ x * charge1 ker n G H x := by
    rw [← integral_add (iQ hFm hFmc) (iQ hH hHc)]
    congr 1; funext x; rw [hsplit, mul_add]
  have v1i := integrable_varW ker n (continuous_hessF hG) (hasCompactSupport_hessF hGc)
  have v2i := integrable_varW ker n (continuous_hessF hFm) (hasCompactSupport_hessF hFmc)
  have cH1 : ∀ i : Fin 2, Continuous (pd i H) := fun i =>
    continuous_pd_of_C1 (hH.of_le (by norm_num)) i
  have wi := integrable_varW ker n (φ := fun i : Fin 2 => pd i H) cH1
    (fun i => hasCompactSupport_pd hHc i)
  -- (a): the low-frequency part
  have hV : ∫ x, varW ker n (hessF Fm) x ≤ epsM n ^ 2 / 16 *
      ∫ x, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, pd i (pd j (pd k Fm)) x ^ 2 := by
    have := setIntegral_varW_le ker n (φ := hessF Fm)
      (fun ι => (contDiff_pd_smooth (contDiff_pd_smooth hFms ι.2) ι.1).of_le (by simp))
      (hasCompactSupport_hessF hFmc) MeasurableSet.univ
    rw [thickening_univ' (by linarith [epsM_pos n]), setIntegral_univ, setIntegral_univ] at this
    have e : (fun x => ∑ ι : Fin 2 × Fin 2, (pd 0 (hessF Fm ι) x ^ 2 + pd 1 (hessF Fm ι) x ^ 2)) =
        fun x => ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, pd i (pd j (pd k Fm)) x ^ 2 :=
      funext (sum_third_eq Fm)
    rwa [e] at this
  have hS3 := hCF hF hFc hmN
  set S3 := ∫ x, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, pd i (pd j (pd k Fm)) x ^ 2
  have ha : |∫ x, Ψ x * charge1 ker n G Fm x| ≤ ρ * (δn + CF * δm) / 16 := by
    set t := ρ / 4 with htdef
    have ht : 0 < t := by positivity
    have hint : Integrable fun x =>
        (t * varW ker n (hessF G) x + varW ker n (hessF Fm) x / t) / 4 :=
      ((v1i.const_mul t).add (v2i.div_const t)).div_const 4
    calc |∫ x, Ψ x * charge1 ker n G Fm x| ≤ ∫ x, |Ψ x * charge1 ker n G Fm x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (t * varW ker n (hessF G) x + varW ker n (hessF Fm) x / t) / 4 := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) hint
            (Eventually.of_forall fun x => ?_)
          change |Ψ x * charge1 ker n G Fm x| ≤
            (t * varW ker n (hessF G) x + varW ker n (hessF Fm) x / t) / 4
          rw [abs_mul]
          have h1 := abs_charge1_le ker n hG hFm x
          have h2 := sqrt_mul_sqrt_le (varW_nonneg ker n (hessF G) x)
            (varW_nonneg ker n (hessF Fm) x) ht
          have h3 := mul_le_mul_of_nonneg_right (hΨb x) (abs_nonneg (charge1 ker n G Fm x))
          linarith
      _ = (t * δn + (∫ x, varW ker n (hessF Fm) x) / t) / 4 := by
          rw [integral_div, integral_add (v1i.const_mul t) (v2i.div_const t), integral_const_mul,
            integral_div, ← hδn]
      _ ≤ (t * δn + (epsM n ^ 2 / 16 * S3) / t) / 4 := by gcongr
      _ = ρ * δn / 16 + ρ * (e ^ 2 * S3) / 16 := by rw [hen, htdef]; field_simp; ring
      _ ≤ ρ * δn / 16 + ρ * (CF * δm) / 16 := by gcongr
      _ = ρ * (δn + CF * δm) / 16 := by ring
  -- (b): the high-frequency part, in divergence form
  have hW : ∫ x, varW ker n (fun i : Fin 2 => pd i H) x ≤
      epsM n ^ 2 / 16 * ∫ x, ∑ ι, hessF H ι x ^ 2 := by
    have := setIntegral_varW_le ker n (φ := fun i : Fin 2 => pd i H) (fun i => contDiff_one_pd hH i)
      (fun i => hasCompactSupport_pd hHc i) MeasurableSet.univ
    rw [thickening_univ' (by linarith [epsM_pos n]), setIntegral_univ, setIntegral_univ] at this
    have e : (fun x => ∑ i : Fin 2, (pd 0 (pd i H) x ^ 2 + pd 1 (pd i H) x ^ 2)) =
        fun x => ∑ ι, hessF H ι x ^ 2 := by
      funext x; simp only [hessF, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rwa [e] at this
  have hB : ∫ x, ∑ ι, hessF H ι x ^ 2 ≤ (((n - m : ℕ) : ℝ) + 1) * Sβ :=
    integral_hessF_diff_le ker hF hFc hmn
  have hb : |∫ x, Ψ x * charge1 ker n G H x| ≤
      K * (ρ * ((((n - m : ℕ) : ℝ) + 1) * δn + Sβ) / 16) := by
    set k : ℝ := ((n - m : ℕ) : ℝ) + 1 with hkdef
    have hk : 0 < k := by positivity
    set t := k * epsM n / 4 with htdef
    have ht : 0 < t := by have := epsM_pos n; positivity
    have h1 := abs_integral_mul_charge1_le ker n hG hGc hH hHc hΨ (L := K / e)
      (div_nonneg (zero_le_one.trans hK) he.le) hΨL
    have hint : Integrable fun x => (t * varW ker n (hessF G) x +
        varW ker n (fun i : Fin 2 => pd i H) x / t) / 2 :=
      ((v1i.const_mul t).add (wi.div_const t)).div_const 2
    have h2 : ∫ x, √(varW ker n (hessF G) x) * √(varW ker n (fun i : Fin 2 => pd i H) x) ≤
        ∫ x, (t * varW ker n (hessF G) x + varW ker n (fun i : Fin 2 => pd i H) x / t) / 2 :=
      integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hint
        (Eventually.of_forall fun x => sqrt_mul_sqrt_le (varW_nonneg ker n _ x)
          (varW_nonneg ker n _ x) ht)
    have h3 : ∫ x, (t * varW ker n (hessF G) x + varW ker n (fun i : Fin 2 => pd i H) x / t) / 2 =
        (t * δn + (∫ x, varW ker n (fun i : Fin 2 => pd i H) x) / t) / 2 := by
      rw [integral_div, integral_add (v1i.const_mul t) (wi.div_const t), integral_const_mul,
        integral_div, ← hδn]
    have hW' : ∫ x, varW ker n (fun i : Fin 2 => pd i H) x ≤ epsM n ^ 2 / 16 * (k * Sβ) :=
      hW.trans (by gcongr)
    calc |∫ x, Ψ x * charge1 ker n G H x|
        ≤ K / e / 2 * ∫ x, √(varW ker n (hessF G) x) *
            √(varW ker n (fun i : Fin 2 => pd i H) x) := h1
      _ ≤ K / e / 2 * ((t * δn + (∫ x, varW ker n (fun i : Fin 2 => pd i H) x) / t) / 2) := by
          have : 0 ≤ K / e / 2 := by have := zero_le_one.trans hK; positivity
          rw [← h3]; gcongr
      _ ≤ K / e / 2 * ((t * δn + (epsM n ^ 2 / 16 * (k * Sβ)) / t) / 2) := by
          have : 0 ≤ K / e / 2 := by have := zero_le_one.trans hK; positivity
          gcongr
      _ = K * (ρ * (k * δn + Sβ) / 16) := by rw [htdef, hen]; field_simp; ring
  rw [e0]
  calc |(∫ x, Ψ x * charge1 ker n G Fm x) + ∫ x, Ψ x * charge1 ker n G H x|
      ≤ |∫ x, Ψ x * charge1 ker n G Fm x| + |∫ x, Ψ x * charge1 ker n G H x| := abs_add_le _ _
    _ ≤ ρ * (δn + CF * δm) / 16 + K * (ρ * ((((n - m : ℕ) : ℝ) + 1) * δn + Sβ) / 16) :=
        add_le_add ha hb
    _ ≤ K * (ρ * (δn + CF * δm) / 16) + K * (ρ * ((((n - m : ℕ) : ℝ) + 1) * δn + Sβ) / 16) := by
        have : 0 ≤ ρ * (δn + CF * δm) / 16 := by
          have h1 : 0 ≤ δn := defect_nonneg ker n N hF hFc
          have h2 : 0 ≤ δm := defect_nonneg ker m N hF hFc
          positivity
        gcongr
        exact le_mul_of_one_le_left this hK
    _ = _ := by ring

theorem abs_pd_le_opNorm (g : E2 → ℝ) (i : Fin 2) (z : E2) : |pd i g z| ≤ ‖fderiv ℝ g z‖ := by
  unfold pd
  calc |fderiv ℝ g z (EuclideanSpace.single i 1)| = ‖fderiv ℝ g z (EuclideanSpace.single i 1)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ g z‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ g z‖ := by rw [PiLp.norm_single, norm_one, mul_one]

/-- For `m < n` and a merely continuous `ψ` with `|ψ| ≤ A`, `|∂ᵢ P_{[m,n)} ψ| ≤ c₁ A/ε_m`: the
derivative falls on the cumulative kernel (`c₁` from `OmegaK_props`), whatever the regularity of
`ψ`. -/
theorem abs_pd_Pm_le (ker : Kernel) : ∃ c₁, 0 ≤ c₁ ∧ ∀ {m n : ℕ}, m < n → ∀ {ψ : E2 → ℝ} {A : ℝ},
    Continuous ψ → (∀ x, |ψ x| ≤ A) → ∀ (i : Fin 2) (x : E2),
      |pd i (Pm ker m n ψ) x| ≤ c₁ * A / epsM m := by
  obtain ⟨c₁, hc₁, hc⟩ := OmegaK_props ker
  refine ⟨c₁, hc₁, fun {m n} hmn {ψ A} hψ hψb i x => ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hψb 0)
  obtain ⟨hs, -, -, -, hsupp, -, -, hint⟩ := hc m (n - m - 1)
  set K := OmegaK ker m (n - m - 1)
  have hK1 : ContDiff ℝ 1 K := hs.of_le (by simp)
  have hKc : HasCompactSupport K :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E2) (epsM m / 2)) fun x hx =>
      hsupp x (le_of_lt (not_le.1 (by simpa using hx)))
  have cdK : Continuous fun z => ‖fderiv ℝ K z‖ := (hs.continuous_fderiv (by simp)).norm
  have sdK : HasCompactSupport fun z => ‖fderiv ℝ K z‖ := (hKc.fderiv ℝ).norm
  rw [Pm_eq_conv ker hmn hψ, pd_conv_kernel hK1 hKc hψ i x]
  have hi : Integrable fun y => ‖fderiv ℝ K (x - y)‖ * A :=
    ((cdK.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hasCompactSupport_comp_sub sdK x)).mul_const A
  calc |∫ y, pd i K (x - y) * ψ y| ≤ ∫ y, |pd i K (x - y) * ψ y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, ‖fderiv ℝ K (x - y)‖ * A :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) hi
          (Eventually.of_forall fun y => by
            change |pd i K (x - y) * ψ y| ≤ ‖fderiv ℝ K (x - y)‖ * A
            rw [abs_mul]
            exact mul_le_mul (abs_pd_le_opNorm K i _) (hψb y) (abs_nonneg _) (norm_nonneg _))
    _ = (∫ y, ‖fderiv ℝ K y‖) * A := by
        rw [integral_mul_const, integral_kernel_sub (fun z => ‖fderiv ℝ K z‖) x]
    _ ≤ c₁ * 2 ^ m * A := mul_le_mul_of_nonneg_right hint hA
    _ = c₁ * A / epsM m := by
        rw [eq_div_iff (epsM_pos m).ne']
        calc c₁ * 2 ^ m * A * epsM m = c₁ * A * (2 ^ m * epsM m) := by ring
          _ = _ := by rw [two_pow_mul_epsM, mul_one]

/-- For `m < n` and a merely continuous `ψ` with `|ψ| ≤ 1`, `Ψ = P_{[m,n)} ψ` is a test function
on the scale `ε_m`: `|∇Ψ| ≤ 2c₁/ε_m` (`abs_pd_Pm_le`). -/
theorem Pm_test_of_lt (ker : Kernel) : ∃ c, 0 ≤ c ∧ ∀ {m n : ℕ}, m < n → ∀ {ψ : E2 → ℝ},
    Continuous ψ → (∀ x, |ψ x| ≤ 1) →
    ContDiff ℝ 1 (Pm ker m n ψ) ∧ (∀ x, |Pm ker m n ψ x| ≤ 1) ∧
      (∀ x, pd 0 (Pm ker m n ψ) x ^ 2 + pd 1 (Pm ker m n ψ) x ^ 2 ≤ (c / epsM m) ^ 2) := by
  obtain ⟨c₁, hc₁, hc⟩ := abs_pd_Pm_le ker
  refine ⟨2 * c₁, by positivity, fun {m n} hmn {ψ} hψ hψb => ⟨?_, fun x => ?_, fun x => ?_⟩⟩
  · exact (contDiff_Pm ker hmn hψ).of_le (by simp)
  · have h1 := sq_Pm_le ker m n hψ x
    have h2 : Pm ker m n (fun y => ψ y ^ 2) x ≤ Pm ker m n (fun _ => 1) x :=
      Pm_mono ker m n (hψ.pow 2) continuous_const
        (fun y => (sq_le_one_iff_abs_le_one _).2 (hψb y)) x
    simp only [Pm_const] at h2
    exact (sq_le_one_iff_abs_le_one _).1 (h1.trans h2)
  · have h0 := hc hmn hψ hψb 0 x
    have h1 := hc hmn hψ hψb 1 x
    rw [mul_one] at h0 h1
    have hq : 0 ≤ c₁ / epsM m := div_nonneg hc₁ (epsM_pos m).le
    rw [abs_le] at h0 h1
    rw [show 2 * c₁ / epsM m = 2 * (c₁ / epsM m) by ring]
    nlinarith

/-- Duality for the `L¹` norm: if `∫ ψ Q ≤ B` for every continuous `ψ` with `|ψ| ≤ 1`, then
`∫ |Q| ≤ B` (`Q` continuous with compact support). The test functions `Q / max(|Q|, t)`,
`t → 0`, replace `sign Q`. -/
theorem integral_abs_le_of_forall_test {Q : E2 → ℝ} (hQ : Continuous Q)
    (hQc : HasCompactSupport Q) {B : ℝ}
    (h : ∀ ψ : E2 → ℝ, Continuous ψ → (∀ x, |ψ x| ≤ 1) → ∫ x, ψ x * Q x ≤ B) :
    ∫ x, |Q x| ≤ B := by
  set S := tsupport Q
  have hSm : MeasurableSet S := (isClosed_tsupport Q).measurableSet
  have hS : volume S ≠ ⊤ := hQc.isCompact.measure_lt_top.ne
  set V := volume.real S
  have hV : 0 ≤ V := measureReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set t := ε / (V + 1)
  have ht : 0 < t := by positivity
  have hpos : ∀ x, 0 < max |Q x| t := fun x => lt_max_of_lt_right ht
  set ψ : E2 → ℝ := fun x => Q x / max |Q x| t
  have hψc : Continuous ψ := hQ.div (hQ.abs.max continuous_const) fun x => (hpos x).ne'
  have hψb : ∀ x, |ψ x| ≤ 1 := fun x => by
    simp only [ψ]
    rw [abs_div, abs_of_pos (hpos x)]
    exact (div_le_one (hpos x)).2 (le_max_left _ _)
  have hψQ0 : ∀ x, 0 ≤ ψ x * Q x := fun x => by
    simp only [ψ]
    rw [div_mul_eq_mul_div]
    exact div_nonneg (mul_self_nonneg _) (hpos x).le
  have key : ∀ x, |Q x| ≤ ψ x * Q x + t * S.indicator 1 x := by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      rcases le_total t |Q x| with h1 | h1
      · have hm : max |Q x| t = |Q x| := max_eq_left h1
        have hQ0 : |Q x| ≠ 0 := (ht.trans_le h1).ne'
        have e : ψ x * Q x = |Q x| := by
          simp only [ψ]
          rw [hm, div_mul_eq_mul_div, ← abs_mul_abs_self (Q x), mul_div_assoc, div_self hQ0,
            mul_one]
        linarith
      · linarith [hψQ0 x]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
      simp
  have iψQ : Integrable fun x => ψ x * Q x :=
    (hψc.mul hQ).integrable_of_hasCompactSupport hQc.mul_left
  have iind : Integrable (S.indicator (1 : E2 → ℝ)) :=
    (integrable_indicator_iff hSm).2 (integrableOn_const hS)
  calc ∫ x, |Q x| ≤ ∫ x, (ψ x * Q x + t * S.indicator 1 x) :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (iψQ.add (iind.const_mul t)) (Eventually.of_forall key)
    _ = (∫ x, ψ x * Q x) + t * V := by
        rw [integral_add iψQ (iind.const_mul t), integral_const_mul, integral_indicator_one hSm]
    _ ≤ B + ε := by
        have : t * V ≤ ε := by
          simp only [t]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        linarith [h ψ hψc hψb]

theorem continuous_charge' (ker : Kernel) (m N : ℕ) {F : E2 → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous (charge ker m N F) :=
  (continuous_hessDet (contDiff_two_Pm ker m N hF)).sub
    (continuous_Pm ker m N (continuous_hessDet hF))

theorem hasCompactSupport_charge' (ker : Kernel) (m N : ℕ) {F : E2 → ℝ}
    (hFc : HasCompactSupport F) : HasCompactSupport (charge ker m N F) := by
  unfold charge
  rw [hessDet_eq_cofForm, hessDet_eq_cofForm]
  exact (hasCompactSupport_cofForm (hasCompactSupport_Pm ker m N hFc)).sub
    (hasCompactSupport_Pm ker m N (hasCompactSupport_cofForm hFc))

/-- The bookkeeping of the proof of [CC] Theorem 4.5: with
`T(m,n) = 2^{m-n} ((n-m+2) δ_n + C_F δ_m + Σ_{l=m}^n β_l²)/16`,
`Σ_{m<N} Σ_{m≤n<N} T(m,n) ≤ C (‖D²F‖² + r_N(F))`. -/
theorem sum_T_le (ker : Kernel) {CF : ℝ} (hCF0 : 0 ≤ CF)
    (hCF : ∀ {F : E2 → ℝ}, ContDiff ℝ 2 F → HasCompactSupport F → ∀ {m N : ℕ},
      m + 1 < N → band ker m N F ≤ CF * defect ker (m + 1) N F)
    {F : E2 → ℝ} (hF : ContDiff ℝ 2 F) (hFc : HasCompactSupport F) (N : ℕ) :
    ∑ m ∈ Finset.range N, ∑ n ∈ Finset.Ico m N, (1 / 2 : ℝ) ^ (n - m) *
      ((((n - m : ℕ) : ℝ) + 2) * defect ker n N F + CF * defect ker m N F +
        ∑ l ∈ Finset.Ico m (n + 1), band ker l N F) / 16 ≤
      ((6 + 6 * CF) / 16 + 1 / 4) * ((∫ x, hessSq F x) + finestRem ker N F) := by
  set δ : ℕ → ℝ := fun n => defect ker n N F with hδdef
  set β : ℕ → ℝ := fun l => band ker l N F with hβdef
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => defect_nonneg ker n N hF hFc
  have hβ0 : ∀ l, 0 ≤ β l := fun l => band_nonneg ker l N F
  have hSδ : ∑ n ∈ Finset.range N, δ n ≤ ∫ x, hessSq F x := by
    rw [Finset.range_eq_Ico]; exact sum_defect_le ker 0 N hF hFc
  have hI0 : 0 ≤ ∫ x, hessSq F x := integral_nonneg fun x => hessSq_nonneg F x
  have hr0 := finestRem_nonneg ker N F
  have hSβ : ∑ l ∈ Finset.range N, β l ≤ CF * (∫ x, hessSq F x) + finestRem ker N F := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp only [Finset.range_zero, Finset.sum_empty]; positivity
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [Finset.sum_range_succ]
      have hlast : β N' = finestRem ker (N' + 1) F := by
        simp only [β, band]
        rw [Pm_of_le ker le_rfl, ← finest_band_eq ker hN hF hFc]
        simp
      have hrest : ∑ l ∈ Finset.range N', β l ≤ CF * ∫ x, hessSq F x := by
        calc ∑ l ∈ Finset.range N', β l ≤ ∑ l ∈ Finset.range N', CF * δ (1 + l) :=
              Finset.sum_le_sum fun l hl => by
                simp only [Finset.mem_range] at hl
                have := hCF hF hFc (m := l) (N := N' + 1) (by omega)
                simp only [β, δ]
                rw [add_comm 1 l]
                exact this
          _ = CF * ∑ n ∈ Finset.Ico 1 (N' + 1), δ n := by
              rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]; simp
          _ ≤ CF * ∫ x, hessSq F x := mul_le_mul_of_nonneg_left (sum_defect_le ker 1 _ hF hFc) hCF0
      linarith
  have eT : ∀ m n, (1 / 2 : ℝ) ^ (n - m) * ((((n - m : ℕ) : ℝ) + 2) * δ n + CF * δ m +
      ∑ l ∈ Finset.Ico m (n + 1), β l) / 16 =
      ((1 / 2 : ℝ) ^ (n - m) * ((((n - m : ℕ) : ℝ) + 2) * δ n) +
      CF * ((1 / 2 : ℝ) ^ (n - m) * δ m) +
      (1 / 2 : ℝ) ^ (n - m) * ∑ l ∈ Finset.Ico m (n + 1), β l) / 16 := fun m n => by ring
  calc ∑ m ∈ Finset.range N, ∑ n ∈ Finset.Ico m N, (1 / 2 : ℝ) ^ (n - m) *
        ((((n - m : ℕ) : ℝ) + 2) * δ n + CF * δ m + ∑ l ∈ Finset.Ico m (n + 1), β l) / 16
      = ((∑ m ∈ Finset.range N, ∑ n ∈ Finset.Ico m N,
          (1 / 2 : ℝ) ^ (n - m) * ((((n - m : ℕ) : ℝ) + 2) * δ n)) +
          CF * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.Ico m N, (1 / 2 : ℝ) ^ (n - m) * δ m) +
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.Ico m N,
            (1 / 2 : ℝ) ^ (n - m) * ∑ l ∈ Finset.Ico m (n + 1), β l) / 16 := by
        simp_rw [eT, ← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (6 * ∑ n ∈ Finset.range N, δ n + CF * (2 * ∑ m ∈ Finset.range N, δ m) +
          4 * ∑ l ∈ Finset.range N, β l) / 16 := by
        gcongr
        · exact sum_tri_one hδ0
        · exact sum_tri_two hδ0
        · exact sum_tri_three hβ0
    _ ≤ (6 * (∫ x, hessSq F x) + CF * (2 * ∫ x, hessSq F x) +
          4 * (CF * (∫ x, hessSq F x) + finestRem ker N F)) / 16 := by gcongr
    _ ≤ ((6 + 6 * CF) / 16 + 1 / 4) * ((∫ x, hessSq F x) + finestRem ker N F) := by
        nlinarith [mul_nonneg hCF0 hr0, mul_nonneg hCF0 hI0]

end Charge

open Charge


/-- [CC] Theorem 4.5, `L¹` form: for `F ∈ C²_c`,
`Σ_{m<N} ‖Q_m(F)‖_{L¹} ≤ C (‖D²F‖² + r_N(F))`. The charge of the last step (`n = m`) is bounded
by its defect, `‖Q'_m(F_{m+1},F_{m+1})‖₁ ≤ δ_m/2`, without derivatives; for `n > m` the test
function `P_{[m,n)} ψ` is Lipschitz on the scale `ε_m` because it contains the factor `ω_m`. -/
theorem carleson_L1 (ker : Kernel) : ∃ C, 0 ≤ C ∧ ∀ {F : E2 → ℝ}, ContDiff ℝ 2 F →
    HasCompactSupport F → ∀ N : ℕ,
    ∑ m ∈ Finset.range N, ∫ x, |charge ker m N F x| ≤
      C * ((∫ x, hessSq F x) + finestRem ker N F) := by
  obtain ⟨CF, hCF0, hCF⟩ := defect_bounds ker
  obtain ⟨c, hc0, hc⟩ := Pm_test_of_lt ker
  set K := max 4 c with hKdef
  have hK1 : 1 ≤ K := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨K * ((6 + 6 * CF) / 16 + 1 / 4), by positivity, ?_⟩
  intro F hF hFc N
  set T : ℕ → ℕ → ℝ := fun m n => (1 / 2 : ℝ) ^ (n - m) *
    ((((n - m : ℕ) : ℝ) + 2) * defect ker n N F + CF * defect ker m N F +
      ∑ l ∈ Finset.Ico m (n + 1), band ker l N F) / 16 with hTdef
  have hQc : ∀ n, Continuous (charge1 ker n (Pm ker (n + 1) N F) (Pm ker (n + 1) N F)) :=
    fun n => continuous_charge1 ker n (contDiff_two_Pm ker _ _ hF) (contDiff_two_Pm ker _ _ hF)
  have hQs : ∀ n, HasCompactSupport (charge1 ker n (Pm ker (n + 1) N F) (Pm ker (n + 1) N F)) :=
    fun n => hasCompactSupport_charge1 ker n (hasCompactSupport_Pm ker _ _ hFc)
  -- one term `n`, for a continuous `ψ` with `|ψ| ≤ 1`
  have hterm : ∀ {m n : ℕ}, m ≤ n → n < N → ∀ {ψ : E2 → ℝ}, Continuous ψ → (∀ x, |ψ x| ≤ 1) →
      |∫ x, Pm ker m n ψ x * charge1 ker n (Pm ker (n + 1) N F) (Pm ker (n + 1) N F) x| ≤
        K * T m n := by
    intro m n hmn hnN ψ hψ hψb
    rcases hmn.lt_or_eq with hlt | rfl
    · obtain ⟨h1, h2, h3⟩ := hc hlt hψ hψb
      have h3' : ∀ x, pd 0 (Pm ker m n ψ) x ^ 2 + pd 1 (Pm ker m n ψ) x ^ 2 ≤ (K / epsM m) ^ 2 :=
        fun x => (h3 x).trans (by
          have := epsM_pos m
          gcongr
          exact le_max_right _ _)
      exact carleson_term ker hCF0 (fun {_} hF hFc {m N} h => (hCF hF hFc (m := m) (N := N)).1 h)
        hF hFc hlt.le hnN h1 h2 hK1 h3'
    · -- the last step: no derivative on `ψ`
      rw [Pm_of_le ker le_rfl]
      set G := Pm ker (m + 1) N F
      have hG : ContDiff ℝ 2 G := contDiff_two_Pm ker _ _ hF
      have hGc : HasCompactSupport G := hasCompactSupport_Pm ker _ _ hFc
      have hδ : defect ker m N F = ∫ x, varW ker m (hessF G) x := defect_eq ker hnN hF hFc
      have vi := integrable_varW ker m (continuous_hessF hG) (hasCompactSupport_hessF hGc)
      have hδ0 := defect_nonneg ker m N hF hFc
      have hβ0 : 0 ≤ ∑ l ∈ Finset.Ico m (m + 1), band ker l N F :=
        Finset.sum_nonneg fun l _ => band_nonneg ker l N F
      calc |∫ x, ψ x * charge1 ker m G G x| ≤ ∫ x, |ψ x * charge1 ker m G G x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, varW ker m (hessF G) x / 2 := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
              (vi.div_const 2) (Eventually.of_forall fun x => ?_)
            change |ψ x * charge1 ker m G G x| ≤ varW ker m (hessF G) x / 2
            rw [abs_mul]
            have h1 := abs_charge1_le ker m hG hG x
            rw [Real.mul_self_sqrt (varW_nonneg ker m _ x)] at h1
            calc |ψ x| * |charge1 ker m G G x| ≤ 1 * |charge1 ker m G G x| :=
                  mul_le_mul_of_nonneg_right (hψb x) (abs_nonneg _)
              _ ≤ _ := by rw [one_mul]; exact h1
        _ = defect ker m N F / 2 := by rw [integral_div, hδ]
        _ ≤ 4 * T m m := by
            simp only [T, Nat.sub_self, pow_zero, one_mul, Nat.cast_zero, zero_add]
            nlinarith [mul_nonneg hCF0 hδ0]
        _ ≤ K * T m m := by
            have : 0 ≤ T m m := by
              simp only [T, Nat.sub_self, pow_zero, one_mul, Nat.cast_zero, zero_add]
              positivity
            gcongr
            exact le_max_left _ _
  -- duality: `‖Q_m‖₁ ≤ K Σ_n T(m,n)` for every `m < N`
  have hm : ∀ m ∈ Finset.range N, ∫ x, |charge ker m N F x| ≤ K * ∑ n ∈ Finset.Ico m N, T m n := by
    intro m hm
    have hmN : m < N := Finset.mem_range.1 hm
    refine integral_abs_le_of_forall_test (continuous_charge' ker m N hF)
      (hasCompactSupport_charge' ker m N hFc) fun ψ hψ hψb => ?_
    rw [charge_eq_sum ker hmN.le hF hFc]
    have iP : ∀ n, Integrable fun x => ψ x *
        Pm ker m n (charge1 ker n (Pm ker (n + 1) N F) (Pm ker (n + 1) N F)) x := fun n =>
      (hψ.mul (continuous_Pm ker m n (hQc n))).integrable_of_hasCompactSupport
        (hasCompactSupport_Pm ker m n (hQs n)).mul_left
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun n _ => iP n]
    refine Finset.sum_le_sum fun n hn => ?_
    simp only [Finset.mem_Ico] at hn
    rw [integral_mul_Pm ker m n (hQc n) (hQs n) hψ]
    exact (le_abs_self _).trans (hterm hn.1 hn.2 hψ hψb)
  calc ∑ m ∈ Finset.range N, ∫ x, |charge ker m N F x|
      ≤ ∑ m ∈ Finset.range N, K * ∑ n ∈ Finset.Ico m N, T m n := Finset.sum_le_sum hm
    _ = K * ∑ m ∈ Finset.range N, ∑ n ∈ Finset.Ico m N, T m n := by rw [Finset.mul_sum]
    _ ≤ K * (((6 + 6 * CF) / 16 + 1 / 4) * ((∫ x, hessSq F x) + finestRem ker N F)) := by
        gcongr
        exact sum_T_le ker hCF0 (fun {_} hF hFc {m N} h => (hCF hF hFc (m := m) (N := N)).2.1 h)
          hF hFc N
    _ = _ := by ring

/-- [CC] Theorem 4.5, tested form: for `F ∈ C²_c`, a finite set `M` of scales `m < N`, and test
functions `ψ_m ∈ C¹` with `|ψ_m| ≤ 1`, `|∇ψ_m| ≤ ε_m⁻¹`,
`Σ_{m∈M} |∫ ψ_m Q_m(F)| ≤ C (‖D²F‖² + r_N(F))`. A corollary of `carleson_L1`; only `|ψ_m| ≤ 1`
is used. -/
theorem carleson (ker : Kernel) : ∃ C, 0 ≤ C ∧ ∀ {F : E2 → ℝ}, ContDiff ℝ 2 F →
    HasCompactSupport F → ∀ (N : ℕ) (M : Finset ℕ) (ψ : ℕ → E2 → ℝ), (∀ m ∈ M, m < N) →
    (∀ m ∈ M, ContDiff ℝ 1 (ψ m)) → (∀ m ∈ M, ∀ x, |ψ m x| ≤ 1) →
    (∀ m ∈ M, ∀ x, pd 0 (ψ m) x ^ 2 + pd 1 (ψ m) x ^ 2 ≤ (1 / epsM m) ^ 2) →
    ∑ m ∈ M, |∫ x, ψ m x * charge ker m N F x| ≤
      C * ((∫ x, hessSq F x) + finestRem ker N F) := by
  obtain ⟨C, hC0, hC⟩ := carleson_L1 ker
  refine ⟨C, hC0, fun {F} hF hFc N M ψ hMN hψ hψb _ => ?_⟩
  have hQ : ∀ m, Integrable fun x => |charge ker m N F x| := fun m =>
    ((continuous_charge' ker m N hF).integrable_of_hasCompactSupport
      (hasCompactSupport_charge' ker m N hFc)).abs
  calc ∑ m ∈ M, |∫ x, ψ m x * charge ker m N F x|
      ≤ ∑ m ∈ M, ∫ x, |charge ker m N F x| := Finset.sum_le_sum fun m hm =>
        abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (Eventually.of_forall fun x => abs_nonneg _) (hQ m) (Eventually.of_forall fun x => by
            change |ψ m x * charge ker m N F x| ≤ |charge ker m N F x|
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hψb m hm x)))
    _ ≤ ∑ m ∈ Finset.range N, ∫ x, |charge ker m N F x| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_range.2 (hMN m hm))
          fun m _ _ => integral_nonneg fun x => abs_nonneg _
    _ ≤ C * ((∫ x, hessSq F x) + finestRem ker N F) := hC hF hFc N

end ClampedCone
