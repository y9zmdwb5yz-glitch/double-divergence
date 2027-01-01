# Statement reviews of `Challenge.lean` against the manuscript

Two rounds, both by AI agents; neither is a human review. Round 1 looked at
the five theorems then compared; round 2 at all seven.

# Round 1

Date: 20 December 2026. Reviewer: an AI model (Claude Fable 5.2) run as a
separate agent, which had not seen how the Lean code was written and was
instructed to judge the formal terms only, not the docstrings. It read
`Challenge.lean` and the revised manuscript in full. Nothing was compiled by
the reviewer. This is not a human review.

## Verdict

No Lean statement was found to say something mathematically different from
the paper.

| Theorem | Verdict |
| --- | --- |
| `theorem1_grid` | Weaker: an abstract form of the grid-convergence proposition for one `C²` matrix standing for `A^ε` |
| `theorem1_limit` | Faithful, conditional on `RegFamily` and the uniform interior Hölder estimate |
| `theorem3_rate` | Faithful, conditional on `SchauderEstimate` |
| `theorem3` | Faithful, conditional on `SchauderEstimate` |
| `theorem3_weak` | Faithful, conditional on `SchauderEstimate` and the discrete ABP estimate (as in the paper) |

## Gaps (the Lean theorems prove less, or assume what the paper proves)

1. Unique solvability of the two schemes is not part of the compared
   statements; the theorems quantify over any grid function satisfying the
   scheme.
2. `theorem1_grid` assumes the properties of the mollified matrix (symmetry,
   diagonal dominance, `c^ε ≤ 0`, bounds) and the existence of a classical
   solution `u ∈ C³`; the paper derives these from Assumptions A1–A3.
3. The uniform interior Hölder hypothesis of `theorem1_limit` is the output
   of Proposition 1 applied to the regularised family.
4. `RegFamily.uε_bound` assumes Lemma 3, which the paper proves; `K` is free.
5. The boundary-term estimate inside `RegFamily.direct` is a step of the
   paper's proof taken as a hypothesis. The reviewer judged it deliverable
   with a constant independent of `ψ` and `ε`.
6. The rate is stated with abstract `Aε`, `δg`, `CW`, `K`, `p`, `q`; the
   paper's estimate (6) is recovered by instantiation. Dependence of the
   constants on the data is not expressed.
7. Not stated: "`f ≡ 0` implies `u ∈ C(Ω̄)`, `u = g` on `∂Ω`"; the rate
   `ε^{min(α,β)}`; the explicit `C(ε)`; `h_Ω`.
8. Ellipticity, Hölder continuity and the sign condition for `a` are not
   fields of `RegFamily`; they enter through its other hypotheses.

## Harmless variants

- The boundary term as a functional characterised by `IsBoundaryTerm`: sign
  and form of `greenB` agree with Green's identity and the weak formulation;
  the characterisation is satisfiable and determines `B` on admissible test
  functions. Its equality with the surface integral rests on the divergence
  theorem, outside Lean.
- Test functions in `C²(ℝ^d)` vanishing on `∂Ω`; sup norm on `ℝ^d`;
  `h ≤ 1` in place of `h ≤ h_Ω`; `u ∈ C³`; ellipticity used in one direction;
  discrete ABP required only for small `h`; extension by zero outside the
  interior nodes.

## Checked term by term and found to agree

The second-difference stencils and their sign thresholds, the upwind
differences, `L_h`, the matrix entries and the side on which the adjoint
scheme sums, the node sets and half-open cells, the cell averages, the
expanded coefficients `b = 2 div a`, `c = ∂²_{ij} a_{ij}`, the weights
`h^d`, the exponents `d/(d-1)`, `d`, `1/d`, the four terms of the rate, and
the quantifier order (constants chosen before `f`, `u`, `ψ`, `h`).

## Remarks on the manuscript

- The source still carries a comment that the references for Proposition 1
  were not verified. The uniformity in `ε` claimed there is what the locally
  uniform convergence depends on.
- Theorem 1 states `C^{4,α}` while the text notes `C^{3,α}` suffices for the
  first-order rate.

# Round 2

Date: 20 December 2026. Reviewer: a second, separate AI agent (Claude Fable
5.2) with no knowledge of round 1 or of how the code was written, instructed
to disregard docstrings and to try to break each statement. It read the
485-line `Challenge.lean` (seven theorems) and the manuscript in full.
Nothing was compiled or run; all checks are by hand.

## Verdict

No error and no counterexample found.

| Theorem | Verdict |
| --- | --- |
| `theorem1_grid` | Faithful, conditional; slightly more general than the paper's proposition |
| `scheme_wellposed` | Faithful; holds for all `h > 0` with ellipticity in one direction |
| `theorem1_limit` | Faithful, but heavily conditional |
| `adjoint_wellposed` | Faithful to the solvability part of Lemma 4 |
| `theorem3_rate` | Faithful, conditional on `SchauderEstimate` |
| `theorem3` | Faithful, conditional on `SchauderEstimate` |
| `theorem3_weak` | Faithful, conditional on `SchauderEstimate` and discrete ABP |

## Break attempts (all survived)

- Empty domain; domains with no interior nodes or not open: the statements
  hold, by the boundary-layer argument or trivially.
- `d = 0`: excluded by the hypotheses where it would fail (`adjoint_wellposed`
  does need `0 < d`); `d = 1` excluded in `theorem3_weak`.
- Infinite node sets cannot occur for bounded `Ω`, so the "empty if infinite"
  convention never triggers.
- `a_ij = 0`, `b_i = 0`, `N = 0`, `CW = 0`, `K < 0`: consistent or excluded.
- Non-integrable data and the "integral is zero" convention: the reviewer
  recorded that every integrand used is integrable under the hypotheses.
  **This was wrong for `adjoint_wellposed`**, which at the time took an
  arbitrary `f`; see the corrections below.
- Irregular domains make `SchauderEstimate` false, so Theorem 3 is vacuous
  there, not false. At `α = 1` it is likewise vacuous in general.

## Findings beyond round 1

1. In the setting of Theorem 3, existence and uniqueness of the weak solution
   are not stated; `u` is given (as in the paper's statement).
2. Of the four terms of the rate, only `‖f^ε − f‖_{L¹}` is concrete in Lean;
   `Aε`, `δg`, `K`, `CW` are parameters tied to the paper only through the
   hypotheses of `RegFamily`.
3. Assumption A2 does not appear in `theorem1_limit`; all its use is inside
   `direct`, `uε_bound` and the Hölder hypothesis.
4. `GreenIdentity` may be provable for every bounded open set (reviewer's
   sketch, unchecked); if so it could be removed as a hypothesis.
5. The stability estimate of Proposition 3 and the bounds of Lemma 4 are not
   among the compared statements.

## Remarks on the manuscript

- The unverified-citation comment on Proposition 1 again.
- The `f ≡ 0` clause relies on a cited theorem the reviewer could not check.
- `δ₀` is fixed in A2 but later taken small depending on `Ω`.
- Proposition 3 assumes full ellipticity and `|b| ≤ B` but uses only
  `a₁₁ ≥ λ` and `|b₁| ≤ B`; `h ≤ h_Ω` is not needed for stability.

# Note on manuscript versions

Both rounds read the manuscript as it stood on 19 December 2026. The version
of 20 December 2026 was compared with it mechanically. The statements of
Theorems 1-3, Assumptions A1-A3, the definition of weak solution and the
definition of the adjoint scheme are unchanged. The changes are in the
exposition; in addition one displayed equation lost its number, so equation
numbers from (29) onwards are one lower (the adjoint scheme is now (33)).
Line numbers and the scheme number quoted in the reviews above refer to the
earlier file.

# Corrections after Palomar's automated review (26 December 2026)

Palomar's review of a first submission identified points that the two rounds
above missed or misstated. They are recorded here so that the audit is not
read as stronger than it was.

1. **`adjoint_wellposed`.** As reviewed above it was stated for every `f`.
   Its hypotheses did not guarantee that `f` is integrable on the cells, and
   for a non-integrable source Lean's cell integral is `0` by convention.
   Round 2's statement that the integrands are integrable under the
   hypotheses was incorrect for this theorem. The theorem now assumes
   `IntegrableOn f Ω`; its docstring says that the proof does not use this.
2. **`scheme_wellposed`.** As reviewed above it used `regCoeffs a` with no
   differentiability hypothesis on `a`. Round 2 noted that without
   smoothness `regCoeffs a` contains default derivatives, but treated this
   as harmless and still called the theorem faithful to the regularised
   scheme. That overstated it: for non-smooth `a` the stencil is not the
   classical expansion. The theorem is now stated for a general operator
   with pointwise coefficients (Proposition 3), and the regularised scheme
   is identified as the case `regCoeffs a` with `a ∈ C²`.
3. **`theorem3_weak`.** The theorem assumes `u ∈ L^{d/(d-1)}(Ω)`. The
   reviews described the weak solution only as "given". The docstring and
   the metadata now state the membership hypothesis.
4. **Sign condition.** The metadata listed `c^ε ≤ 0` among the hypotheses of
   `RegFamily`. It is not one: `c ≤ 0` is assumed only in `theorem1_grid`
   and `scheme_wellposed`, through `Admissible`.

The two rounds above have not been repeated on the changed statements.

# Correction after Palomar's second automated review (1 January 2027)

5. **Weak formulation in Theorem 3.** `Thm3Hyp` bounded the matrix `a` but
   assumed no measurability. Round 2 noted this and called a non-measurable
   `a` "harmless", and the documentation then said that the hypotheses
   exclude Lean's default integrals. That was not justified: for a
   non-measurable `a` the integrand `u a_ij ∂²_ij φ` need not be integrable
   for every admissible test function, and the identity in `IsWeakSolution`
   would then not be the usual weak formulation. `Thm3Hyp` now includes the
   continuity of `a` in `Ω` (the paper assumes Hölder continuity), and the
   integrability is proved in Lean as the compared theorem
   `weak_pairing_integrable`.
