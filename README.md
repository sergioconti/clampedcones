# A logarithmic lower bound for clamped conical sheets: Lean formalization

This repository contains a Lean 4 / Mathlib formalization of the main results of the paper (cited
as [CC] in the Lean files)

> S. Conti, P. Dondl, *A logarithmic lower bound for clamped conical sheets*, preprint (2026),
> [arXiv:2612.00263](https://arxiv.org/abs/2612.00263).

A thin elastic disk is clamped along its boundary to a non-flat developable cone (d-cone): the
position and the gradient of the cone are prescribed on `∂B₁`, and nothing is imposed at the apex.
The paper proves that the elastic energy of a sheet of thickness `h ∈ (0, 1]` is at least
`c h² log(1/h)` for:

* **Theorem 2.1** (nonlinear plates): the energy
  `E^plate_h(u) = ∫_{B₁} dist²(Du, O(2,3)) + h²|D²u|²`, with no assumption beyond the boundary
  conditions;
* **Theorem 2.2** (three-dimensional elasticity): the energy per unit thickness
  `h⁻¹ ∫_{B₁ × (−h/2, h/2)} dist²(∇y, SO(3))`, with Dirichlet data on the lateral boundary;
* **Theorem 3.1** (Föppl–von Kármán): the energy
  `E^FvK_h(w,f) = ∫_{B₁} |e(w,f)|² + h²|D²f|²`, with no assumption beyond the boundary
  conditions.

This lower bound is optimal: **Proposition 2.3** for plates and **Remark 3.2** for FvK show that
the cone regularized at scale `h` has energy `κ h² log(1/h) + O(h²)`, and **Proposition 2.3** for
three-dimensional elasticity that its Kirchhoff–Love extension has energy per unit thickness
`(κ/12) h² log(1/h) + O(h²)`. The key geometric input is
**Lemma 5.2**: the gradient loop of a non-flat FvK cone, resp. the loop of normals of a non-flat
plate cone, has a nonzero line integral against some smooth compactly supported vector field.

All of these are formalized. The plate and FvK lower bounds are formalized both for `C²`
competitors and for Sobolev competitors. The formal proof contains no `sorry` and uses only the
three standard axioms of Lean/Mathlib (`propext`, `Classical.choice`, `Quot.sound`).

## What exactly is proved

The statements are in [`ClampedCone/Statement.lean`](ClampedCone/Statement.lean). This file
**imports only Mathlib** and contains short, self-contained definitions (with comments relating
them to the notation of the paper) and the main results as propositions. A reader who wants to
check *what* has been proved only needs to read this file. The proofs are in
[`ClampedCone/Main.lean`](ClampedCone/Main.lean).

| `ClampedConeStatement.…` | Paper | Proof in `Main.lean` |
| --- | --- | --- |
| `PlateLowerBound` | Theorem 2.1, `C²` competitors | `plateLowerBound_proof` |
| `PlateLowerBoundSobolev` | Theorem 2.1, `W^{2,2}` competitors | `plateLowerBoundSobolev_proof` |
| `ThreeDLowerBound` | Theorem 2.2, `W^{1,2}` competitors | `threeDLowerBound_proof` |
| `FvKLowerBound` | Theorem 3.1, `C²` competitors | `fvkLowerBound_proof` |
| `FvKLowerBoundSobolev` | Theorem 3.1, Sobolev competitors | `fvkLowerBoundSobolev_proof` |
| `PlateUpperBound` | Proposition 2.3 (plates) | `plateUpperBound_proof` |
| `ThreeDUpperBound` | Proposition 2.3 (three dimensions) | `threeDUpperBound_proof` |
| `FvKUpperBound` | Remark 3.2 | `fvkUpperBound_proof` |
| `FvKNonNeutral`, `PlateNonNeutral` | Lemma 5.2 (i), (ii) | `fvkNonNeutral_proof`, `plateNonNeutral_proof` |

### The main results for smooth data

[`ClampedCone/StatementSmooth.lean`](ClampedCone/StatementSmooth.lean) is a second, shorter
statement file, written for readers who do not know Lean or the conventions above. It also
**imports only Mathlib**, and it introduces nothing but the energies and the clamped
boundary conditions, written out with Mathlib's derivative `fderiv` and integral `∫`. The cones
are given by their rims as in the paper: `u_c(r cos θ, r sin θ) = r Γ(θ)` with `Γ` of class `C²`,
`2π`-periodic, `|Γ| = |Γ'| = 1` and not a great circle, resp. `f_c = r φ(θ)`,
`w_c = r (-φ²/2 e_r + β e_θ)` with `β' = (φ² − φ'²)/2`. The competitors are `C²` (`C¹` for the
in-plane displacement and in three dimensions) on a neighbourhood of the closed disk (resp.
cylinder) and satisfy the clamped boundary conditions `u = u_c`, `Du = Du_c` on `∂B₁` in the
classical sense. Each statement contains the lower bound `c h² log(1/h)` for all competitors and
the upper bound `κ h² log(1/h) + C h²` with the sharp constant for some competitor. The proofs, in
[`ClampedCone/MainSmooth.lean`](ClampedCone/MainSmooth.lean), derive them from the statements of
`Statement.lean`: a clamped competitor glued to the cone outside `B₁` is a Sobolev competitor.

| `ClampedConeSmooth.…` | Paper | Proof in `MainSmooth.lean` |
| --- | --- | --- |
| `PlateScaling` | Theorem 2.1 and Proposition 2.3 (plates) | `plateScaling_proof` |
| `FvKScaling` | Theorem 3.1 and Remark 3.2 | `fvkScaling_proof` |
| `ThreeDScaling` | Theorem 2.2 and Proposition 2.3 (three dimensions) | `threeDScaling_proof` |
| `PlateAnnulusScaling` | Theorem A.1 (plates on annuli `B₁ ∖ B̄_R(x₀)`) | `plateAnnulusScaling_proof` |

Theorem A.1 is formalized for `C²` competitors only, i.e. in `StatementSmooth.lean`: the competitor
is `C²` on a neighbourhood of the closed annulus `B̄₁ ∖ B_R(x₀)` and clamped on `∂B₁`; nothing is
imposed on the boundary of the hole.

## Relation to the paper

* **Boundary conditions.** The paper imposes the clamped conditions through traces. The
  formalization uses them in glued form: the competitors are defined on `ℝ²` (resp. on the slab
  `ℝ² × (−h/2, h/2)`) and coincide with the cone outside `B₁` (resp. `B₁ × (−h/2, h/2)`), almost
  everywhere for Sobolev maps. For `C²` competitors the two forms are equivalent; in general the
  equivalence (a statement about traces) is not formalized.
* **Sobolev maps.** A Sobolev map is given together with its weak derivatives, which are defined
  as usual by integration against smooth compactly supported test functions. Second weak
  derivatives are weak derivatives of the first ones.
* **Cones.** The paper describes the cones through a profile: `f_c = ρ φ(θ)` with
  `∫(φ'² − φ²) = 0`, resp. `u_c = ρ Γ(θ)` with `|Γ| = |Γ'| = 1`. The formalization uses the
  defining properties directly: `1`-homogeneity, regularity away from the apex, and no strain
  (resp. isometry). Both descriptions give the same cones.
* **Mollification.** The formalization follows Section 4 of the paper, with one difference: the
  iterated mollification `ω_m * ω_{m+1} * ⋯` is stopped at a finest index `N`. The identities of
  Lemma 4.3(iii) and Lemma 4.4(i) are then finite sums. All constants are independent of `N` and
  `h`, and the finest band only produces a remainder that is controlled separately.
* **Further details.** Smaller deliberate deviations (the remainder of the finest band, the
  test functions in Theorem 4.5, the chain, the three-dimensional upper bound) are described in
  [`FORMALIZATION-NOTES.md`](FORMALIZATION-NOTES.md).
* **Appendix A.** Theorem A.1 is formalized for `C²` competitors (`PlateAnnulusScaling`), not for
  Sobolev competitors, and without the remarks after it (`R < h`, holes close to `∂B₁`).
* **Numbering.** Numbers of sections, theorems, lemmas and equations refer to the paper.

## Dependencies

* Lean `v4.36.0` and Mathlib `v4.36.0` (commit `fc4f59e`), as pinned in `lean-toolchain` and
  `lake-manifest.json`.
* **`rigidity`** (<https://github.com/sergioconti/rigidity>), the Lean formalization of
  S. Conti, *Lecture notes on geometric rigidity and Korn's inequality in elasticity*, for:
  * weak derivatives and Sobolev spaces, including second weak derivatives and thickness
    averages;
  * the rigidity estimate of Friesecke, James and Müller on cubes;
  * the Gagliardo–Nirenberg (Ladyzhenskaya) inequality, `W^{1,2}(ℝ²) ⊂ L⁴`, used for the FvK energy
    of Sobolev competitors.

  It is required in `lakefile.toml`, pinned to commit `966238d`.

## Building and checking

### Requirements

* [elan](https://github.com/leanprover/elan) (the Lean version manager). The Lean version
  (`v4.36.0`) is pinned in `lean-toolchain` and is installed automatically.
* `git` and `curl`, about 10 GB of free disk space (Mathlib takes about 7 GB, its compressed cache
  about 1 GB), and at least 8 GB of memory (16 GB recommended).

### Build

```sh
git clone https://github.com/sergioconti/clampedcones.git
cd clampedcones
lake exe cache get     # download precompiled Mathlib (strongly recommended)
lake build
```

With the Mathlib cache, `lake build` compiles `rigidity` and this project (about 18,600 jobs, most
of them Mathlib modules taken from the cache). On a clean checkout this took about 5 minutes on a 36-core
workstation, with about 35 minutes of CPU time in total and a peak memory of about 7.6 GB for a
single Lean process; on a machine with fewer cores the build takes correspondingly longer.

### Check

1. **Read the statements** in `ClampedCone/Statement.lean`, or their versions for smooth data in
   `ClampedCone/StatementSmooth.lean`. They use only Mathlib and the definitions in that file.
2. **Build.** `lake build` must finish with `Build completed successfully`. The build prints
   ```
   info: ClampedCone/Main.lean:…: 'ClampedConeStatement.fvkLowerBound_proof' depends on axioms:
     [propext, Classical.choice, Quot.sound]
   ```
   and the same line for each of the ten proofs, and for the three proofs
   `ClampedConeSmooth.*_proof` in `ClampedCone/MainSmooth.lean`. This shows that no `sorry` (it
   would appear as `sorryAx`) and no additional axioms are used.
3. **Optional:** `grep -rn "sorry\|axiom" ClampedCone/` finds only the `#print axioms` commands
   and comments.

## Structure of the proof

All files are in `ClampedCone/`. The subdirectories follow the sections of the paper; a proof that
is split over several files has consecutively numbered parts (`Part1`, `Part2`, …).

| File(s) | Content (paper section) |
| --- | --- |
| `Statement` | The public statements (Mathlib only) |
| `Main`, `StatementBridge` | Proofs of the public statements, agreement of the definitions, axiom checks |
| `StatementSmooth` | The public statements for smooth data (Mathlib only) |
| `MainSmooth` | Their proofs, axiom checks |
| `Basic/`: `Calculus`, `Defs`, `Weights`, `RegularizedCone` | Partial derivatives, the FvK cone and energies, radial cutoffs, the cone regularized at the apex |
| **`Tools/`** | **Analytic tools (§4)** |
| `Mollifier`, `MollifierBasic`, `Convolution`, `DiffQuotient` | Iterated mollification, (K1)–(K3), Glaeser's inequality, an explicit kernel |
| `Amplitude`, `Localization` | Lemmas 4.1 and 4.2 |
| `OneStepBasic`, `Piola`, `OneStep`, `Taylor`, `Defect` | Lemmas 4.3 and 4.4 |
| `CarlesonSums`, `Carleson` | Theorem 4.5 (the created charge is Carleson, `carleson_L1`) |
| `MomentsSums`, `MomentsBalls`, `Moments`, `MomentsLocal` | Lemma 4.6 (second moments); its localized form (Appendix A (iv)) |
| **`Lobe/`** | **The lobe functional (§5)** |
| `Basic`, `Plate`, `PlateBall`, `Radial` | Lemma 5.1, for FvK and for plates; the lobe functional of the cone |
| `FvKLoop`, `Loop`, `NonNeutralFvK` | Lemma 5.2 (i) |
| `PlateLoop`, `NonNeutralPlate`, `RadialCurl` | Lemma 5.2 (ii); plate cones; fields with radial curl |
| **`FvK/`** | **Proof of Theorem 3.1 (§6)** |
| `Annuli`, `Scales`, `ChainReal`, `Chain` | Step 2 (weights, annuli, scales); Step 6 as a statement about real numbers |
| `Membrane`, `Extension` | Step 1 |
| `Part1`–`Part6`, `Lower` | Steps 1–6; Theorem 3.1 |
| **`Plate/`** | **Proof of Theorem 2.1 (§7)** |
| `GaussTools`, `Gauss` | The vector field and Gauss' formula without denominators, Lemma 7.1 |
| `Distance`, `Extension` | The distance to `O(2,3)`; Step 1 |
| `Part1`–`Part10`, `Lower` | Steps 1–6; Theorem 2.1 |
| `LowerBounds` | Theorems 2.1 and 3.1 for every non-flat cone (`C²` competitors, `h` below a threshold) |
| **`Annulus/`** | **Annular domains (Appendix A)** |
| `Setup`, `Rescale`, `Extension`, `Translate` | The chain outside a disk, centred at the hole; the extended map; the top scale for a translated cone |
| `Poincare`, `Fill` | Poincaré on annuli; the extension into the hole (Appendix A (i)) |
| `Lower`, `LargeR`, `Bound` | The chain for small holes; large holes; Theorem A.1 for admissible `C²` maps |
| `Glue`, `Classical`, `Upper` | Gluing a classically clamped competitor to the cone; the lower and the upper bound |
| **`Sobolev/`** | **Sobolev competitors** |
| `Density1`–`Density10`, `GlueRescale`, `Lower` | Mollification, gluing to the cone and rescaling; Theorems 2.1 and 3.1 for Sobolev maps (`Density10`: the FvK nonlinearity, via `L⁴`) |
| **`ThreeD/`** | **Three dimensions (§8)** |
| `Part1`–`Part6`, `Lower` | Theorem 2.2 |
| `Upper` | Proposition 2.3 (three dimensions) |
| **`Upper/`** | **Upper bounds** |
| `FvK`, `Sharp` | Proposition 2.3 (plates) and Remark 3.2, with the sharp constant |
| `AllH` | All bounds for `h ∈ (0, 1]` (monotonicity in `h`; restriction to a thinner cylinder in 3D) |
| **`Smooth/`** | **The statements for smooth data** |
| `Polar` | The cones `x ↦ ‖x‖ G(arg x)` built from the rims, their first and second derivatives |
| `Glue` | Weak derivatives of functions glued along `{ρ = 1}` (via Rademacher's integration by parts) |
| `Common` | Components of derivatives, distances to `O(2,3)` and `SO(3)` as infima over matrices |
| `Plate`, `FvK`, `ThreeD` | `StatementSmooth` from `Statement`: cones from rims, gluing, energies |
| `Annulus` | `PlateAnnulusScaling` (Theorem A.1) from `Annulus/` |

## Citation

If you use this code, please cite the paper above; see also [`CITATION.cff`](CITATION.cff).

```bibtex
@misc{ContiDondl2026,
  author        = {Conti, Sergio and Dondl, Patrick},
  title         = {A logarithmic lower bound for clamped conical sheets},
  year          = {2026},
  eprint        = {2612.00263},
  archivePrefix = {arXiv},
  url           = {https://arxiv.org/abs/2612.00263},
  doi           = {10.48550/arXiv.2612.00263},
}
```

## Authorship and license

The Lean code in this repository was written entirely by the AI models Claude Opus 5.5 and
Claude Fable 5.2 (Anthropic), using Claude Code, under the guidance of the authors of the paper,
Sergio Conti and Patrick Dondl. The authors specified the statements and the proof strategy and
checked the formal statements in `ClampedCone/Statement.lean` and
`ClampedCone/StatementSmooth.lean`. The correctness of the proofs is checked by the Lean
kernel.

Copyright (c) 2026 Sergio Conti, Patrick Dondl.
Released under the Apache License 2.0, see [`LICENSE`](LICENSE). One definition is derived from
the Lean project DeGiorgi by S. Armstrong and J. Kempe; see [`NOTICE`](NOTICE).
