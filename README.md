# Numerical methods for elliptic equations in double-divergence form

A Lean 4 / Mathlib formalization of Theorems 1–3 of E. A. Pimentel, *Numerical
methods for elliptic equations in double-divergence form*,
[arXiv:2612.33532](https://arxiv.org/abs/2612.33532), for the Dirichlet
problem

    ∂²_{x_i x_j}(a_{ij}(x) u(x)) = f  in Ω,    u = g  on ∂Ω,

with Hölder-continuous coefficients.

## Layout

- `Challenge.lean`: the statements, with every definition they use, and one
  `sorry` per theorem. It imports only Mathlib. Read this file to see what is
  claimed.
- `Solution.lean`: the same statements, proved from the library.
- `DoubleDiv/`: the proof development. `DoubleDiv/Defs.lean` is kept textually
  identical to the definitions part of `Challenge.lean`, in the same order, so
  that both compile to the same declarations.
- `comparator.json`: the configuration for `lake comparator`.
- `formalization.yaml`: metadata, scope and known divergences from the paper.

## Results (namespace `DoubleDiv.Main`)

| Lean name | Paper |
| --- | --- |
| `theorem1_grid` | Theorem 1, first part: `‖u_h^ε − R_h u^ε‖_∞ ≤ C(ε) h` |
| `scheme_wellposed` | Proposition 3: unique solvability of the scheme for an operator with pointwise coefficients; the regularised scheme of Theorem 1 is the case `regCoeffs a`, `a ∈ C²` |
| `theorem1_limit` | Theorem 1, second part; Theorem 2, estimate (6); Proposition 7, for an abstract regularised family and any conjugate pair `p`, `q` (the paper: `p = d/(d-1)`) |
| `adjoint_wellposed` | Lemma 4: unique solvability of the adjoint scheme, `f ∈ L¹(Ω)` |
| `weak_pairing_integrable` | Auxiliary: under the hypotheses of Theorem 3, `u a_ij ∂²_ij φ` and `f φ` are integrable for integrable `u`, `f` and `C²` test `φ` |
| `weakD_pairing_integrable` | Auxiliary: the same for the weak formulation of Theorems 1–2 and a regularised family |
| `theorem3_rate` | Theorem 3, estimate (7): rate `h^α` for `f ∈ L¹(Ω)`, with a bound `N` on the test function in place of its Hölder norm |
| `theorem3` | Theorem 3: convergence against continuous test functions |
| `theorem3_weak` | Theorem 3: weak convergence in `L^{d/(d-1)}(Ω)` under discrete ABP, for `u` assumed in `L^{d/(d-1)}(Ω)` |

The development uses no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`, and contains no `sorry`.

## What is and is not proved

The two well-posedness theorems and `weak_pairing_integrable` have no PDE
hypothesis. The grid estimate takes a fixed classical solution as input. The limit theorem
and the three adjoint convergence results are **conditional** on the PDE
inputs listed below. The proof of `weakD_pairing_integrable` uses only
openness, boundedness, coefficient continuity and bounds, and source
integrability from `RegFamily`. Its statement takes the full family.

The development uses the following PDE hypotheses.

- Green's identity on `Ω` (`GreenIdentity`).
- Solvability of the direct problem `a_{ij} ∂²_{ij} φ = ψ` for smooth `ψ` with
  `L^q` Hessian, supremum and boundary error estimates (field `direct` of `RegFamily`).
- The uniform `L^p` bound on `u^ε` (field `uε_bound`) and the uniform interior
  Hölder estimate (hypothesis `hHol`). In the paper `q = d` and `p = d/(d-1)`.
- Schauder theory for the direct problem (`SchauderEstimate`).
- The discrete ABP estimate (`DiscreteABP`), which is an assumption in the
  paper too.

Proved in Lean: consistency of the stencils, the discrete maximum principle
and the barrier stability estimate, the discrete duality and `ℓ¹` bound for
the adjoint scheme, the duality argument giving the rate in `ε`, uniqueness of
weak solutions, and locally uniform convergence via an `L¹` estimate and
uniform interior Hölder bounds.

Known divergences from the paper:

- The boundary term `∫_{∂Ω} g a_{ij} ∂_i φ ν_j` is not written as a surface
  integral. It is a functional `B` characterised by `IsBoundaryTerm`: the limit
  of the Green-identity volume expressions `greenB` along smooth
  approximations of `(a, g)` that converge uniformly on `∂Ω`. Its
  identification with the surface integral is not formalized.
- Mollification is abstract: `RegFamily` assumes the properties of the
  regularised data, including `|a^ε_ij − a_ij| ≤ Aε` on `Ω̄`, `Aε → 0`, convergence
  of the data and classical solvability. The paper supplies a particular
  choice of `Aε` through mollification.
- `RegFamily` contains no sign condition. Where the paper uses `c^ε ≤ 0`
  (solvability of the regularised problem, Lemma 3), the conclusions are
  hypotheses of `RegFamily`. The condition `c ≤ 0` is assumed only in
  `theorem1_grid` and `scheme_wellposed`, through `Admissible`, and is not
  derived from the sign condition of Assumption A2.
- In Theorem 3 the weak solution `u` is given: `theorem3_rate` and `theorem3`
  assume it integrable, `theorem3_weak` assumes `u ∈ L^{d/(d-1)}(Ω)`.
- In Mathlib, integrals of non-integrable functions and derivatives of
  non-differentiable functions are `0`. The hypotheses exclude these defaults
  where the paper's objects are meant. `adjoint_wellposed` assumes `f`
  integrable for this reason, although its proof does not use it. For the
  two weak formulations the exclusion is proved in Lean: `Thm3Hyp` assumes
  `a` continuous in `Ω`, and `weak_pairing_integrable` and
  `weakD_pairing_integrable` show that `u a_ij ∂²_ij φ` and `f φ` are
  integrable for integrable `u`, `f` and every `C²` test function. The
  predicates `IsWeakSolution` and `IsWeakSolutionD` on their own, for a
  non-measurable `a` or a non-integrable `u`, do not exclude the default.
  For the other integrals the reasons are given in the header of
  `Challenge.lean`. The library file `DoubleDiv/WeakForm.lean` states the
  consequence as equivalences: under the hypotheses of the main theorems,
  each predicate holds if and only if the identity holds with both volume
  integrands integrable.
- In Theorem 3, `Thm3Hyp` keeps only the continuity of `a` in `Ω`; its Hölder
  regularity enters through `SchauderEstimate`.
- In `theorem1_limit` the exponents `p`, `q` are any conjugate pair, and the
  constants `K`, `CW` and the error terms `Aε`, `δg` of Theorem 2 are
  parameters of `RegFamily`. The paper's estimate (6) is the case
  `p = d/(d-1)`, `q = d`, `Aε = max [a_ij]_{C^α} ε^α`.
- In `theorem3_rate` the norm `‖ψ‖_{C^α(Ω̄)}` is replaced by a number `N`
  bounding `|ψ|` and the Hölder seminorm of `ψ` on `Ω̄`.
- `ℝ^d` carries the sup norm; test functions are `C²` on `ℝ^d`.
- Lemma 2, Corollary 1, the rate `ε^{min(α,β)}` of Theorem 2 and the numerical
  experiments are not formalized.
- No concrete instance of `RegFamily` or `SchauderEstimate` has been
  constructed, so non-vacuity of the hypotheses rests on the classical theory.

## Checking

    lake exe cache get
    lake build
    ruby scripts/validate-formalization.rb
    ./scripts/verify-comparator.sh      # Linux with bubblewrap; also run in CI

Toolchain: `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1`.

## Authorship

The Lean code was written by an AI model (Claude, Anthropic) under the
direction of the author of the paper, who compared the statements with the
manuscript. See `formalization.yaml`.

## Palomar

This repository follows the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).
Submissions go through the form at https://submit.palomar-registry.org/.

## License

Apache-2.0, see `LICENSE`.
