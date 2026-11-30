# Notes on the formalization

The formalization follows the proofs of the paper (cited as [CC]; the full reference is in
`README.md`). This file collects the deliberate deviations, beyond those listed in `README.md`
(section "Relation to the paper"). Numbers of sections, theorems, lemmas and equations refer to
the paper.

## Mollification stops at a finest scale

[CC], Section 4, mollifies with the infinite product `Ω_m = ω_m * ω_{m+1} * ⋯`. The formalization
fixes a finest index `N` and uses the finite products `P_{[m,N)} = ω_m * ⋯ * ω_{N-1}`, with
`P_{[N,N)} = Id` (`Tools/Mollifier`).
- This avoids proving that the infinite product converges.
- The identities of Lemma 4.3(iii) and Lemma 4.4(i) become finite telescoping sums.

All estimates hold with constants independent of `N` and `h`. The finest scale is visible in one
place only: the last band, `‖D²F − ω_{N-1} * D²F‖_{L²}`. In the paper it is controlled by the
defect of a finer step. In the formalization it remains as an additive remainder `r_N(F)`
(`finestRem`) in Theorem 4.5 and Lemma 4.6, and it tends to zero as `N → ∞` for every fixed
`F ∈ C²_c`. The lower bounds are proved with one fixed `N` for which this remainder is small.

A side effect is that the competitors need not be smoothed before the argument starts: for
`F ∈ C²_c`, all `F_m` with `m < N` are smooth.

## The mollifier

As in the paper, the statements of Section 4 are formalized for any radial kernel
`ω ∈ C^∞_c(B_{1/4})` with `ω ≥ 0` and `∫ω = 1`. The final theorems use one explicit kernel,
`ω(x) = c · exp(−1/(1 − 16|x|²))` for `|x| < 1/4` and `0` otherwise.

## Theorem 4.5 and the test functions

`carleson_L1` proves `Σ_{m<N} ‖Q_m(F)‖_{L¹} ≤ C (‖D²F‖² + r_N(F))`.
- **Duality.** The duality with `sign Q_m`, which is not continuous, is replaced by the continuous
  test functions `Q_m / max(|Q_m|, t)` with `t → 0` (`integral_abs_le_of_forall_test`).
- **Gradient bound.** For `n > m`, `|∇P_{[m,n)} ψ| ≤ c₁ sup|ψ| / ε_m` for every continuous `ψ`
  (`abs_pd_Pm_le`): the derivative falls on the cumulative kernel.
- **Membrane terms (Sections 6 and 7).** They use `P_{[m,N)} ψ = ω_m * P_{[m+1,N)} ψ`: the gradient
  bound for the inner function, then one more derivative on `ω_m`. This gives
  `|D²P_{[m,N)} ψ| ≤ C sup|ψ| / ε_m²`, the bound which the paper obtains from `D²Ω_m * ψ`.

## The chain (Step 6 of Sections 6 and 7)

The paper averages the lobe functional over the admissible mollification scales `j`. The
formalization instead picks one `j` for which the sum of the created-charge terms (and, for plates,
of the Gauss-formula error terms) is at most its average over `j` (`chain_abstract`,
`exists_le_avg`), and follows the chain for this `j` only. The bound used is the same.

## Sobolev competitors

The theorems are first proved for `C²` competitors. They are then extended to Sobolev competitors
by mollification, gluing to the cone and rescaling (`Sobolev/`). For the Föppl–von Kármán energy,
`∇f ∈ L⁴_loc` by the Gagliardo–Nirenberg (Ladyzhenskaya) inequality of `rigidity`, applied to
`η ∂ᵢf ∈ W^{1,2}(ℝ²)` with a cutoff `η`. This gives the convergence of `∇f ⊗ ∇f` in `L²`, and no
slope bound is needed.

## All thicknesses

The chains prove the lower bounds for `h` below a threshold `h₀`. `AllH` extends them to
`h ∈ (0, 1]`, as at the beginning of the proofs in the paper:
- The plate and FvK energies are nondecreasing in `h`.
- In three dimensions, a competitor restricts to a thinner cylinder.

The plate and FvK upper bounds are proved for `h < 1/2` and extended to `h ≤ 1` with the competitor
for a fixed smaller thickness; the three-dimensional upper bound is proved directly for `h ≤ 1`.

## Three dimensions: the upper bound (Proposition 2.3)

The competitor is `y_h(z) = h Y(z/h)`, where `Y(z) = ũ(z') + z₃ ν̃(z')`, `ũ = (1 − η_{1/4}) u_c` and
`ν̃ = ∂₁ũ × ∂₂ũ` (`ThreeD/Upper`). It differs from the paper's competitor in three points:
- **Normal.** `ν̃` is not a unit vector in the core, so `π₁(S²) = 0` is not used. There,
  `dist²(∇Y, SO(3))` is bounded by compactness.
- **Inequality instead of identity.** Away from the core,
  `dist²(∇y_h, SO(3)) ≤ z₃² |Dν_c|² ≤ z₃² |D²u_c|²` is used instead of the identity
  `|Dν_c| = |κ_g|/ρ`.
- **Core radius.** The annulus starts at `|z'| = h` instead of `h/2`.

## Annular domains (Appendix A)

The proof of Theorem A.1 is the proof of Theorem 2.1 with the changes (i)–(iv) of the sketch in
Appendix A. The chain of Section 7 (`Plate/Part3`–`Part8`) is written once, for maps satisfying the
standing hypotheses outside a disk `B_{r₀}` (`Plate.Setup`); Theorem 2.1 is the case `r₀ = 0`.
- **Centring.** The annuli are not moved; the map is: the chain is applied to
  `U_s(x) = s⁻¹ U(x₀ + s x)` with a fixed scale `s ≥ 8` (`Annulus/Rescale`). At the top scale
  `U_s` is the cone translated by `x₀/s`. Its lobe functional is not computed exactly; it differs
  from `λ_c` by at most `C|x₀|/s` (Lemma 5.1(iv), `lobeN_translate_le`), and `s` is chosen so that
  it is at least `λ_c/2`.
- **Extension into the hole** (`Annulus/Fill`). `U = ψ(u − A) + A` near the hole, with `A` affine,
  and the Poincaré inequality on annuli, proved in polar coordinates from the Poincaré inequality
  on boxes of `rigidity` (`Annulus/Poincare`).
- **Second moments** (`Tools/MomentsLocal`). In Lemma 4.6 the choice of the band `a` is capped at
  `A = j − 3` on the annulus `T_k`; the capped term is integrated locally (integrated Poincaré on
  balls with a tent kernel), and the bands are summed globally as before.
- **Large holes** (`Annulus/LargeR`): for `log(1/R) < L₀`, the bending on the ring
  `{1 − ρ < |x| < 1}` next to the clamped boundary is bounded below, by the fundamental theorem of
  calculus along rays and circles.
- **Competitors.** The theorem is proved for `C²` competitors on a neighbourhood of the closed
  annulus, clamped classically on `∂B₁`. They are glued to the cone in a layer of width `ε` outside
  `B₁` (where `u − u_c` vanishes to second order) and rescaled by `1 + ε` (`Annulus/Glue`), and
  `ε → 0` (`Annulus/Classical`).
