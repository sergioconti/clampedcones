/-
Copyright (c) 2026 Sergio Conti, Patrick Dondl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Patrick Dondl
-/
import ClampedCone.Statement

/-!
# Gluing two `C¹` functions along a level set

Let `ρ : ℝᵈ → ℝ` be continuous with `{ρ ≤ 1}` convex and `{ρ = 1}` a null set (in the
applications `ρ(x) = |x|` on `ℝ²` and `ρ(z) = |(z₀, z₁)|` on `ℝ³`). If `f₁` is `C¹` near
`{ρ ≤ 1}`, `f₂` is `C¹` near `{ρ ≥ 1}` and `f₁ = f₂` on `{ρ = 1}`, then the glued function
`glue ρ f₁ f₂ = f₁` on `{ρ ≤ 1}`, `= f₂` on `{ρ > 1}`, has the glued partial derivatives as weak
partial derivatives (`hasWeakPartialDeriv_glue`), and glued functions of this kind are in
`L^p_loc` (`memLp_glue`).

The proof: the glued function is Lipschitz on every convex compact set (`lipschitzOnWith_glue`;
a segment from `{ρ ≤ 1}` to `{ρ > 1}` is split at its last point in `{ρ ≤ 1}`, which lies on
`{ρ = 1}`), so it agrees near the support of a test function with a globally Lipschitz function
(McShane), to which the integration by parts of Rademacher's theorem
(`LipschitzWith.integral_lineDeriv_mul_eq`) applies. Its line derivative is the glued derivative
off the null set `{ρ = 1}`.

The code was written by Claude Opus 5.5 and Claude Fable 5.2 (Anthropic), under the guidance of the
authors.
-/

open MeasureTheory Metric Set Filter Topology
open scoped NNReal Pointwise

noncomputable section

namespace ClampedConeSmooth

variable {d : ℕ}

/-- The function equal to `f₁` on `{ρ ≤ 1}` and to `f₂` on `{ρ > 1}`. -/
def glue {X : Type*} (ρ : X → ℝ) (f₁ f₂ : X → ℝ) (x : X) : ℝ := if ρ x ≤ 1 then f₁ x else f₂ x

theorem glue_of_le {X : Type*} {ρ : X → ℝ} {f₁ f₂ : X → ℝ} {x : X} (h : ρ x ≤ 1) :
    glue ρ f₁ f₂ x = f₁ x := by simp [glue, h]

theorem glue_of_lt {X : Type*} {ρ : X → ℝ} {f₁ f₂ : X → ℝ} {x : X} (h : 1 < ρ x) :
    glue ρ f₁ f₂ x = f₂ x := by simp [glue, not_le.2 h]

/-! ### Lipschitz bound -/

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A segment from `{ρ ≤ 1}` to `{ρ > 1}`: the glued function satisfies the Lipschitz bound. -/
theorem dist_glue_le_of_le_of_lt {ρ : E → ℝ} (hρ : Continuous ρ) {f₁ f₂ : E → ℝ} {C : Set E}
    (hC : Convex ℝ C) {L : ℝ≥0} (h₁ : LipschitzOnWith L f₁ ({x | ρ x ≤ 1} ∩ C))
    (h₂ : ∀ s, Convex ℝ s → s ⊆ {x | 1 ≤ ρ x} ∩ C → LipschitzOnWith L f₂ s)
    (h12 : ∀ x ∈ C, ρ x = 1 → f₁ x = f₂ x) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hx1 : ρ x ≤ 1) (hy1 : 1 < ρ y) :
    dist (glue ρ f₁ f₂ x) (glue ρ f₁ f₂ y) ≤ L * dist x y := by
  set p : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y with hp_def
  have hpc : Continuous p := AffineMap.lineMap_continuous
  have hpC : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ C := fun t ht =>
    hC.segment_subset hx hy ((segment_eq_image_lineMap ℝ x y).symm ▸ mem_image_of_mem _ ht)
  set T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ρ (p t) ≤ 1} with hT_def
  have hTc : IsClosed T :=
    isClosed_Icc.inter (isClosed_le (hρ.comp hpc) continuous_const)
  have hT0 : (0 : ℝ) ∈ T := ⟨left_mem_Icc.2 zero_le_one, by simpa [hp_def] using hx1⟩
  have hTb : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  set t₀ := sSup T with ht₀_def
  have ht₀T : t₀ ∈ T := hTc.csSup_mem ⟨0, hT0⟩ hTb
  have ht₀1 : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀T.1.2 fun h => ?_
    have := ht₀T.2
    rw [h, hp_def, AffineMap.lineMap_apply_one] at this
    linarith
  -- for `t > t₀`, `p t` is outside `{ρ ≤ 1}`
  have hgt : ∀ t ∈ Icc (0 : ℝ) 1, t₀ < t → 1 < ρ (p t) := fun t ht htt =>
    not_le.1 fun hle => (not_le.2 htt) (le_csSup hTb ⟨ht, hle⟩)
  -- `ρ (p t₀) = 1`, by the intermediate value theorem
  have hρ₀ : ρ (p t₀) = 1 := by
    have hiv := intermediate_value_Icc ht₀1.le ((hρ.comp hpc).continuousOn)
    have hy' : ρ (p 1) = ρ y := by rw [hp_def, AffineMap.lineMap_apply_one]
    obtain ⟨s, hs, hs1⟩ := hiv ⟨ht₀T.2, by simp only [Function.comp_apply, hy']; exact hy1.le⟩
    have hs0 : s ∈ Icc (0 : ℝ) 1 := ⟨ht₀T.1.1.trans hs.1, hs.2⟩
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [h]; exact hs1
    · exact absurd hs1 (ne_of_gt (hgt s hs0 h))
  set w := p t₀ with hw_def
  have hwC : w ∈ C := hpC t₀ ht₀T.1
  have hwseg : w ∈ segment ℝ x y := by
    rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ ht₀T.1
  -- the part of the segment beyond `w` lies in `{ρ ≥ 1}`
  set s : Set E := p '' Icc t₀ 1 with hs_def
  have hsconv : Convex ℝ s := (convex_Icc t₀ 1).affine_image p
  have hsub : s ⊆ {x | 1 ≤ ρ x} ∩ C := by
    rintro _ ⟨t, ht, rfl⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀T.1.1.trans ht.1, ht.2⟩
    refine ⟨?_, hpC t ht01⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact hρ₀.ge
    · exact (hgt t ht01 h).le
  have hws : w ∈ s := mem_image_of_mem _ (left_mem_Icc.2 ht₀1.le)
  have hys : y ∈ s := ⟨1, right_mem_Icc.2 ht₀1.le, AffineMap.lineMap_apply_one _ _⟩
  have e1 : glue ρ f₁ f₂ x = f₁ x := glue_of_le hx1
  have e2 : glue ρ f₁ f₂ y = f₂ y := glue_of_lt hy1
  have hw12 : f₁ w = f₂ w := h12 w hwC hρ₀
  rw [e1, e2]
  calc dist (f₁ x) (f₂ y) ≤ dist (f₁ x) (f₁ w) + dist (f₂ w) (f₂ y) := by
        rw [hw12]; exact dist_triangle _ _ _
    _ ≤ L * dist x w + L * dist w y := by
        gcongr
        · exact h₁.dist_le_mul x ⟨hx1, hx⟩ w ⟨hρ₀.le, hwC⟩
        · exact (h₂ s hsconv hsub).dist_le_mul w hws y hys
    _ = L * dist x y := by rw [← mul_add, dist_add_dist_of_mem_segment hwseg]

/-- **The glued function is Lipschitz on convex sets** on which `f₁` (on `{ρ ≤ 1}`) and `f₂`
(on convex subsets of `{ρ ≥ 1}`) are `L`-Lipschitz. -/
theorem lipschitzOnWith_glue {ρ : E → ℝ} (hρ : Continuous ρ) {f₁ f₂ : E → ℝ} {C : Set E}
    (hC : Convex ℝ C) {L : ℝ≥0} (h₁ : LipschitzOnWith L f₁ ({x | ρ x ≤ 1} ∩ C))
    (h₂ : ∀ s, Convex ℝ s → s ⊆ {x | 1 ≤ ρ x} ∩ C → LipschitzOnWith L f₂ s)
    (h12 : ∀ x ∈ C, ρ x = 1 → f₁ x = f₂ x) : LipschitzOnWith L (glue ρ f₁ f₂) C := by
  have mixed := fun {x y : E} => dist_glue_le_of_le_of_lt hρ hC h₁ h₂ h12 (x := x) (y := y)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_or_gt (ρ x) 1 with hx1 | hx1 <;> rcases le_or_gt (ρ y) 1 with hy1 | hy1
  · rw [glue_of_le hx1, glue_of_le hy1]; exact h₁.dist_le_mul x ⟨hx1, hx⟩ y ⟨hy1, hy⟩
  · exact mixed hx hy hx1 hy1
  · rw [dist_comm, dist_comm x]; exact mixed hy hx hy1 hx1
  · -- both outside: split the segment at a point of `{ρ ≤ 1}`, if there is one
    by_cases hz : ∃ z ∈ segment ℝ x y, ρ z ≤ 1
    · obtain ⟨z, hzs, hz1⟩ := hz
      have hzC : z ∈ C := hC.segment_subset hx hy hzs
      calc dist (glue ρ f₁ f₂ x) (glue ρ f₁ f₂ y)
          ≤ dist (glue ρ f₁ f₂ x) (glue ρ f₁ f₂ z) + dist (glue ρ f₁ f₂ z) (glue ρ f₁ f₂ y) :=
            dist_triangle _ _ _
        _ ≤ L * dist x z + L * dist z y := by
            gcongr
            · rw [dist_comm, dist_comm x]; exact mixed hzC hx hz1 hx1
            · exact mixed hzC hy hz1 hy1
        _ = L * dist x y := by rw [← mul_add, dist_add_dist_of_mem_segment hzs]
    · simp only [not_exists, not_and, not_le] at hz
      have hsub : segment ℝ x y ⊆ {x | 1 ≤ ρ x} ∩ C := fun z hzs =>
        ⟨(hz z hzs).le, hC.segment_subset hx hy hzs⟩
      rw [glue_of_lt hx1, glue_of_lt hy1]
      exact (h₂ _ (convex_segment x y) hsub).dist_le_mul x (left_mem_segment ℝ x y) y
        (right_mem_segment ℝ x y)

/-- A `C¹` function is `L`-Lipschitz on convex subsets of a compact subset of its (open) domain,
for some `L`. -/
theorem exists_lipschitz_of_contDiffOn {f : E → ℝ} {U K : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L : ℝ≥0, ∀ s, Convex ℝ s → s ⊆ K → LipschitzOnWith L f s := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  refine ⟨M.toNNReal, fun s hs hsK => ?_⟩
  refine hs.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fderiv ℝ f) (fun x hx => ?_)
    (fun x hx => ?_)
  · exact ((hf.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hKU (hsK hx)))).hasFDerivAt.hasFDerivWithinAt
  · rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hM x (hsK hx)).trans (Real.le_coe_toNNReal M)

end Lipschitz

/-! ### Convex compact neighbourhoods -/

/-- A compact subset `K` of a convex open set `Ω ⊆ ℝᵈ` has a convex compact neighbourhood in
`Ω`. -/
theorem exists_convex_compact_nhd {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C, Convex ℝ C ∧ IsCompact C ∧ K ⊆ interior C ∧ C ⊆ Ω := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  refine ⟨cthickening (δ / 2) (convexHull ℝ K), (convex_convexHull ℝ K).cthickening _,
    isCompact_of_isClosed_isBounded isClosed_cthickening
      (isBounded_convexHull.2 hK.isBounded).cthickening, ?_, ?_⟩
  · exact (subset_convexHull ℝ K).trans ((self_subset_thickening (by positivity) _).trans
      (thickening_subset_interior_cthickening _ _))
  · intro q hq
    obtain ⟨c, hc, hqc⟩ := mem_thickening_iff.1
      (cthickening_subset_thickening' hδ (by linarith) _ hq)
    have h1 : q ∈ (q - c) +ᵥ convexHull ℝ K := ⟨c, hc, by simp⟩
    rw [← convexHull_vadd] at h1
    refine convexHull_min ?_ hΩc h1
    rintro _ ⟨k, hk, rfl⟩
    refine hδΩ (mem_cthickening_of_dist_le _ k δ K hk ?_)
    change dist ((q - c) + k) k ≤ δ
    rw [dist_eq_norm, add_sub_cancel_right, ← dist_eq_norm]
    exact hqc.le

/-! ### Weak derivatives -/

local notation "Eᵈ" => EuclideanSpace ℝ (Fin d)

/-- **Weak derivatives of glued functions.** -/
theorem hasWeakPartialDeriv_glue {Ω : Set Eᵈ} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {ρ : Eᵈ → ℝ} (hρ : Continuous ρ) (hS : Convex ℝ {x | ρ x ≤ 1})
    (hN : volume {x | ρ x = 1} = 0) {f₁ f₂ : Eᵈ → ℝ} {U V : Set Eᵈ} (hU : IsOpen U)
    (hV : IsOpen V) (hSU : {x | ρ x ≤ 1} ∩ Ω ⊆ U) (hSV : {x | 1 ≤ ρ x} ∩ Ω ⊆ V)
    (hf₁ : ContDiffOn ℝ 1 f₁ U) (hf₂ : ContDiffOn ℝ 1 f₂ V)
    (h12 : ∀ x ∈ Ω, ρ x = 1 → f₁ x = f₂ x) (i : Fin d) :
    ClampedConeStatement.HasWeakPartialDeriv i
      (glue ρ (fun x => fderiv ℝ f₁ x (EuclideanSpace.single i 1))
        (fun x => fderiv ℝ f₂ x (EuclideanSpace.single i 1)))
      (glue ρ f₁ f₂) Ω := by
  intro φ hφ hφc hφΩ
  set v : Eᵈ := EuclideanSpace.single i 1
  set g := glue ρ f₁ f₂
  set G := glue ρ (fun x => fderiv ℝ f₁ x v) (fun x => fderiv ℝ f₂ x v)
  -- a convex compact neighbourhood `C` of the support of `φ`
  obtain ⟨C, hCc, hCK, hKC, hCΩ⟩ := exists_convex_compact_nhd hΩ hΩc hφc hφΩ
  -- `g` is Lipschitz on `C`
  have hS1 : IsCompact ({x | ρ x ≤ 1} ∩ C) := hCK.inter_left (isClosed_le hρ continuous_const)
  have hS2 : IsCompact ({x | 1 ≤ ρ x} ∩ C) := hCK.inter_left (isClosed_le continuous_const hρ)
  obtain ⟨L₁, hL₁⟩ := exists_lipschitz_of_contDiffOn hU hf₁ hS1
    (fun x hx => hSU ⟨hx.1, hCΩ hx.2⟩)
  obtain ⟨L₂, hL₂⟩ := exists_lipschitz_of_contDiffOn hV hf₂ hS2
    (fun x hx => hSV ⟨hx.1, hCΩ hx.2⟩)
  have hg : LipschitzOnWith (max L₁ L₂) g C := by
    refine lipschitzOnWith_glue hρ hCc ((hL₁ _ (hS.inter hCc) subset_rfl).weaken
      (le_max_left _ _)) (fun s hs hsub => (hL₂ s hs hsub).weaken (le_max_right _ _))
      (fun x hx hx1 => h12 x (hCΩ hx) hx1)
  -- McShane extension
  obtain ⟨F, hF, hFg⟩ := hg.extend_real
  obtain ⟨Lφ, hLφ⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by simp)
  have hRad := hF.integral_lineDeriv_mul_eq (μ := volume) hLφ hφc v
  -- the derivative of `φ` vanishes off its support
  have hdφ0 : ∀ x, x ∉ tsupport φ → fderiv ℝ φ x = 0 := fun x hx =>
    Function.notMem_support.1 fun h => hx (support_fderiv_subset ℝ h)
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdiffφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  -- left-hand side
  have hL : ∫ x in Ω, g x * fderiv ℝ φ x v = -∫ x, lineDeriv ℝ φ x (-v) * F x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hdφ0 x fun h => hx (hφΩ h)]; simp, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change g x * fderiv ℝ φ x v = -(lineDeriv ℝ φ x (-v) * F x)
    rw [(hdiffφ x).lineDeriv_eq_fderiv, map_neg]
    by_cases hx : x ∈ tsupport φ
    · rw [hFg (interior_subset (hKC hx))]; ring
    · rw [hdφ0 x hx]; simp
  -- right-hand side: the line derivative of `F` is `G` off `{ρ = 1}`
  have hR : ∫ x, lineDeriv ℝ F x v * φ x = ∫ x in Ω, G x * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ0 x fun h => hx (hφΩ h)]; simp]
    have hae : ∀ᵐ x, x ∉ {x | ρ x = 1} := measure_eq_zero_iff_ae_notMem.1 hN
    refine integral_congr_ae (hae.mono fun x hx1 => ?_)
    change lineDeriv ℝ F x v * φ x = G x * φ x
    by_cases hx : x ∈ tsupport φ
    · have hxC : x ∈ interior C := hKC hx
      have hFg' : F =ᶠ[𝓝 x] g :=
        Filter.mem_of_superset (isOpen_interior.mem_nhds hxC) fun y hy =>
          (hFg (interior_subset hy)).symm
      have hxΩ : x ∈ Ω := hCΩ (interior_subset hxC)
      rcases lt_or_gt_of_ne (show ρ x ≠ 1 from hx1) with hlt | hgt
      · have hg1 : g =ᶠ[𝓝 x] f₁ := Filter.mem_of_superset
          ((isOpen_lt hρ continuous_const).mem_nhds hlt) fun y hy => glue_of_le (le_of_lt hy)
        have hd : HasFDerivAt f₁ (fderiv ℝ f₁ x) x :=
          ((hf₁.differentiableOn one_ne_zero).differentiableAt
            (hU.mem_nhds (hSU ⟨hlt.le, hxΩ⟩))).hasFDerivAt
        rw [((hd.congr_of_eventuallyEq (hFg'.trans hg1)).hasLineDerivAt v).lineDeriv]
        simp only [G, glue_of_le hlt.le]
      · have hg2 : g =ᶠ[𝓝 x] f₂ := Filter.mem_of_superset
          ((isOpen_lt continuous_const hρ).mem_nhds (show x ∈ {y | (1 : ℝ) < ρ y} from hgt))
          fun y (hy : 1 < ρ y) => glue_of_lt hy
        have hd : HasFDerivAt f₂ (fderiv ℝ f₂ x) x :=
          ((hf₂.differentiableOn one_ne_zero).differentiableAt
            (hV.mem_nhds (hSV ⟨hgt.le, hxΩ⟩))).hasFDerivAt
        rw [((hd.congr_of_eventuallyEq (hFg'.trans hg2)).hasLineDerivAt v).lineDeriv]
        simp only [G, glue_of_lt hgt]
    · rw [hφ0 x hx]; simp
  rw [hL, ← hRad, hR]

/-! ### Local integrability -/

/-- A glued function of two functions which are continuous on the two pieces of a compact set
`K` is in `Lᵖ(K)`. -/
theorem memLp_glue {K : Set Eᵈ} (hK : IsCompact K) {ρ : Eᵈ → ℝ} (hρ : Continuous ρ)
    {f₁ f₂ : Eᵈ → ℝ} (h₁ : ContinuousOn f₁ ({x | ρ x ≤ 1} ∩ K))
    (h₂ : ContinuousOn f₂ ({x | 1 ≤ ρ x} ∩ K)) (p : ENNReal) :
    MemLp (glue ρ f₁ f₂) p (volume.restrict K) := by
  have hK1 : IsCompact ({x | ρ x ≤ 1} ∩ K) := hK.inter_left (isClosed_le hρ continuous_const)
  have hK2 : IsCompact ({x | 1 ≤ ρ x} ∩ K) := hK.inter_left (isClosed_le continuous_const hρ)
  obtain ⟨M₁, hM₁⟩ := hK1.exists_bound_of_continuousOn h₁
  obtain ⟨M₂, hM₂⟩ := hK2.exists_bound_of_continuousOn h₂
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hmA : MeasurableSet ({x | ρ x ≤ 1} ∩ K) :=
    (measurableSet_le hρ.measurable measurable_const).inter hK.measurableSet
  have hmB : MeasurableSet ({x | 1 < ρ x} ∩ K) :=
    (measurableSet_lt measurable_const hρ.measurable).inter hK.measurableSet
  have hAB : K = ({x | ρ x ≤ 1} ∩ K) ∪ ({x | 1 < ρ x} ∩ K) := by
    ext x
    constructor
    · intro hx; rcases le_or_gt (ρ x) 1 with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  have hm : AEStronglyMeasurable (glue ρ f₁ f₂) (volume.restrict K) := by
    rw [hAB, aestronglyMeasurable_union_iff]
    refine ⟨?_, ?_⟩
    · exact (h₁.congr fun x (hx : x ∈ {x | ρ x ≤ 1} ∩ K) => glue_of_le hx.1).aestronglyMeasurable
        hmA
    · exact ((h₂.mono fun x (hx : x ∈ {x | 1 < ρ x} ∩ K) => ⟨show 1 ≤ ρ x from hx.1.le, hx.2⟩).congr
        fun x (hx : x ∈ {x | 1 < ρ x} ∩ K) => glue_of_lt hx.1).aestronglyMeasurable hmB
  refine MemLp.of_bound hm (max M₁ M₂) ?_
  refine (ae_restrict_mem hK.measurableSet).mono fun x hx => ?_
  rcases le_or_gt (ρ x) 1 with h | h
  · rw [glue_of_le h]; exact (hM₁ x ⟨show ρ x ≤ 1 from h, hx⟩).trans (le_max_left _ _)
  · rw [glue_of_lt h]; exact (hM₂ x ⟨show 1 ≤ ρ x from h.le, hx⟩).trans (le_max_right _ _)

/-! ### The level set is a null set -/

/-- If `ρ` is positively homogeneous and `{ρ ≤ 1}` is convex, then `{ρ = 1}` is a null set: it
is contained in the frontier of `{ρ ≤ 1}`. -/
theorem volume_levelSet_eq_zero {ρ : Eᵈ → ℝ} (hS : Convex ℝ {x | ρ x ≤ 1})
    (hhom : ∀ t : ℝ, 0 < t → ∀ x, ρ (t • x) = t * ρ x) : volume {x | ρ x = 1} = 0 := by
  refine measure_mono_null (fun x (hx : ρ x = 1) => ?_) (Convex.addHaar_frontier volume hS)
  refine ⟨subset_closure (show ρ x ≤ 1 from hx.le), fun hint => ?_⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 1, t • x ∈ interior {x | ρ x ≤ 1} := by
    have hc : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
      have : Tendsto (fun t : ℝ => t • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact hc (isOpen_interior.mem_nhds hint)
  obtain ⟨t, ht, ht1⟩ := (hev.and self_mem_nhdsWithin).exists
  have h1 : t • x ∈ {x | ρ x ≤ 1} := interior_subset ht
  change ρ (t • x) ≤ 1 at h1
  rw [hhom t (lt_trans one_pos ht1) x, hx, mul_one] at h1
  exact absurd ht1 (not_lt.2 h1)

end ClampedConeSmooth
