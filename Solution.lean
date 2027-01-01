module

public import DoubleDiv

@[expose] public section

/-!
# Proved solution

Each theorem below has exactly the statement of its counterpart in `Challenge.lean` and is
proved by the corresponding result of the development in `DoubleDiv/`.
-/

noncomputable section

namespace DoubleDiv

variable {d : ℕ}

namespace Main

open Set Filter Topology Metric MeasureTheory Bornology Finset
open scoped ENNReal

/-- **Theorem 1, first part.** Let `a` (the mollified matrix `A^ε`) be `C²`, symmetric,
diagonally dominant, with `a_{i₀i₀} ≥ λ` (`hell`), `∑ ∂²_{ij} a_{ij} ≤ 0` (in `Admissible`) and
bounded `a`, `b = 2 div a` on `Ω`. If `u ∈ C³` solves the double-divergence equation
`∂²_{ij}(a_{ij} u) = f` in `Ω` with `u = g` on `∂Ω`, `g ∈ C¹`, then the solution of the scheme for
the expanded operator satisfies `|u_h - R_h u| ≤ C h` at every node, for `0 < h ≤ 1`. -/
theorem theorem1_grid {Ω : Set (Pt d)} (hΩb : IsBounded Ω) {a : Fin d → Fin d → Pt d → ℝ}
    {lam Λ B : ℝ} {i₀ : Fin d} (hlam : 0 < lam) (hB : 0 ≤ B)
    (ha2 : ∀ i j, ContDiff ℝ 2 (a i j)) (hsymm : ∀ i j, a i j = a j i)
    (hadm : ∀ x ∈ Ω, Admissible (regCoeffs a) x) (hell : ∀ x ∈ Ω, lam ≤ a i₀ i₀ x)
    (ha : ∀ x ∈ Ω, ∀ i j, |a i j x| ≤ Λ) (hb : ∀ x ∈ Ω, ∀ i, |(regCoeffs a).b i x| ≤ B)
    {u g f : Pt d → ℝ} (hu : ContDiff ℝ 3 u) (hg : ContDiff ℝ 1 g)
    (hug : ∀ x ∈ frontier Ω, u x = g x) (heq : ∀ x ∈ Ω, div2 a u x = f x) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ uh : GridFn d,
      (∀ k ∈ intF Ω h, Lh (regCoeffs a) h uh k = f (pos h k)) →
      (∀ k ∈ nodesF Ω h, k ∉ intF Ω h → uh k = g (pos h k)) →
      ∀ k ∈ nodesF Ω h, |uh k - u (pos h k)| ≤ Cst * h := by
  exact _root_.DoubleDiv.theorem1_grid hΩb hlam hB ha2 hsymm hadm hell ha hb hu hg hug heq

/-- **Theorem 1 (second part), Theorem 2 (estimate (6)) and Proposition 7**, in abstract form.
For a regularised family `RegFamily … p q …`, with `p`, `q` any conjugate pair, and under a
uniform Hölder bound for the `u^ε` near each compact subset of `Ω` (hypothesis `hHol`; in the
paper it follows from Proposition 1), there is one function `u`, continuous in `Ω`, such that:
* `u ∈ L^p(Ω)` is a weak solution of the Dirichlet problem with boundary term `B`;
* every integrable weak solution equals `u` almost everywhere (Lemma 1);
* `‖u^ε - u‖_{L^p(Ω)} ≤ R(ε)`, with `R(ε) = rate …` built from the parameters `Aε`, `δg`, `K`, `CW`
  of the family;
* `u^ε → u` uniformly on every compact subset of `Ω`.
The statements of the paper are the case `p = d/(d-1)`, `q = d`, with the values of `Aε`, `δg`,
`K` given in the docstring of `RegFamily`; those values are not imposed by the hypotheses. -/
theorem theorem1_limit {Ω : Set (Pt d)} {p q : ℝ} {a : Fin d → Fin d → Pt d → ℝ}
    {aε : ℝ → Fin d → Fin d → Pt d → ℝ} {f : Pt d → ℝ} {fε : ℝ → Pt d → ℝ}
    {g : Pt d → ℝ} {gε uε : ℝ → Pt d → ℝ} {B : (Pt d → ℝ) → ℝ}
    {Aε δg : ℝ → ℝ} {ε₀ Λ K CW : ℝ}
    (H : RegFamily Ω p q a aε f fε g gε uε B Aε δg ε₀ Λ K CW)
    {α : ℝ} (hα : 0 < α)
    (hHol : ∀ Kc : Set (Pt d), IsCompact Kc → Kc ⊆ Ω → ∃ C r0 : ℝ, 0 < r0 ∧
      cthickening r0 Kc ⊆ Ω ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ cthickening r0 Kc,
        ∀ y ∈ cthickening r0 Kc, |uε ε x - uε ε y| ≤ C * dist x y ^ α) :
    ∃ u : Pt d → ℝ, ContinuousOn u Ω ∧ MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
      IsWeakSolutionD Ω a f B u ∧
      (∀ v : Pt d → ℝ, IntegrableOn v Ω → IsWeakSolutionD Ω a f B v →
        ∀ᵐ x ∂(volume.restrict Ω), v x = u x) ∧
      (∀ ε ∈ Ioo 0 ε₀, lpNorm Ω p (uε ε - u) ≤ rate Ω f fε Aε δg K CW ε) ∧
      ∀ Kc : Set (Pt d), IsCompact Kc → Kc ⊆ Ω → ∀ η > 0,
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Kc, |uε ε x - u x| < η := by
  exact _root_.DoubleDiv.theorem1_limit_revised H hα hHol

/-- **Theorem 3, the rate (7).** There is `C`, independent of `f`, `u`, `ψ`, `N` and `h`, such
that `|h^d ∑_{N_h} u_h ψ - ∫_Ω u ψ| ≤ C h^α ‖f‖_{L¹(Ω)} N` for `0 < h ≤ 1`, for every integrable
`f`, every integrable weak solution `u`, and every `ψ`, `N` with `HolderBound Ω α N ψ` (that is,
`|ψ| ≤ N` and `[ψ]_{C^α} ≤ N` on `Ω̄`, in the sup metric). Any such `N` works.
Taking `N = ‖ψ‖∞ + [ψ]_{C^α}` gives the estimate with the usual sum norm in this metric. -/
theorem theorem3_rate {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 0 < d) {α Cs : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hCs : 0 ≤ Cs) (hS : SchauderEstimate Ω a α Cs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f u : Pt d → ℝ), IntegrableOn f Ω → IntegrableOn u Ω →
      IsWeakSolution Ω a f u → ∀ (ψ : Pt d → ℝ) (N : ℝ), HolderBound Ω α N ψ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ U : GridFn d, IsAdjointSolution Ω a f h U →
        |h ^ d * ∑ k ∈ nodesF Ω h, U k * ψ (pos h k) - ∫ x in Ω, u x * ψ x|
          ≤ C * h ^ α * (∫ x in Ω, |f x|) * N := by
  exact _root_.DoubleDiv.theorem3_rate H hd hα hα1 hCs hS

/-- **Theorem 3, first assertion, for `f ∈ L¹(Ω)`**:
`h^d ∑_{N_h} u_h θ → ∫_Ω u θ` for every `θ ∈ C(Ω̄)`. -/
theorem theorem3 {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 0 < d) {α Cs : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hCs : 0 ≤ Cs) (hS : SchauderEstimate Ω a α Cs)
    {f : Pt d → ℝ} (hf : IntegrableOn f Ω) {u : Pt d → ℝ} (hu : IntegrableOn u Ω)
    (hweak : IsWeakSolution Ω a f u)
    {U : ℝ → GridFn d} (hU : ∀ h > 0, IsAdjointSolution Ω a f h (U h))
    {θ : Pt d → ℝ} (hθ : ContinuousOn θ (closure Ω)) :
    Tendsto (fun h => h ^ d * ∑ k ∈ nodesF Ω h, U h k * θ (pos h k)) (𝓝[>] 0)
      (𝓝 (∫ x in Ω, u x * θ x)) := by
  exact _root_.DoubleDiv.theorem3_L1 H hd hα hα1 hCs hS hf hu hweak hU hθ

/-- **Theorem 3, last assertion, for `f ∈ L¹(Ω)`**: under the discrete ABP estimate,
`U_h ⇀ u` weakly in `L^{d/(d-1)}(Ω)`. As in the statement of Theorem 3, the weak solution `u` is
given and is assumed to belong to `L^{d/(d-1)}(Ω)` (hypothesis `hu`); this membership is not
derived from the other hypotheses. -/
theorem theorem3_weak {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 1 < d) {α Cs : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hCs : 0 ≤ Cs) (hS : SchauderEstimate Ω a α Cs)
    {f : Pt d → ℝ} (hf : IntegrableOn f Ω)
    {u : Pt d → ℝ} (hu : MemLp u (ENNReal.ofReal (pExp d)) (volume.restrict Ω))
    (hweak : IsWeakSolution Ω a f u)
    {U : ℝ → GridFn d} (hU : ∀ h > 0, IsAdjointSolution Ω a f h (U h))
    {CABP : ℝ} (hC : 0 ≤ CABP) (hABP : DiscreteABP Ω a CABP)
    {θ : Pt d → ℝ} (hθ : MemLp θ (ENNReal.ofReal d) (volume.restrict Ω)) :
    Tendsto (fun h => ∫ x in Ω, pwConst Ω h (U h) x * θ x) (𝓝[>] 0)
      (𝓝 (∫ x in Ω, u x * θ x)) := by
  exact _root_.DoubleDiv.theorem3_weak_L1 H hd hα hα1 hCs hS hf hu hweak hU hC hABP hθ

/-- **Unique solvability of the scheme `L_h v_h = f`, `v_h = g`** (Proposition 3, last
assertion), for a general operator `L_h` with coefficients `C = (A, b, c)` given pointwise: if on
`Ω` the matrix is symmetric and diagonally dominant with `c ≤ 0` (`Admissible`), `a_{i₀i₀} ≥ λ`
and `|b_{i₀}| ≤ B`, then for every mesh size `h > 0` and all data `f`, `g` the scheme has a
solution, and any two solutions agree at every node of `Ω`. No regularity of the coefficients
is assumed: the scheme uses only their values at the nodes.

The regularised scheme of Theorem 1 is the case `C = regCoeffs a`, with `a` (the mollified
matrix `A^ε`) symmetric and of class `C²`, as in `theorem1_grid`; for such `a`, `regCoeffs a`
are the coefficients of the classical expansion of `∂²_{ij}(a_{ij} u)`. -/
theorem scheme_wellposed {Ω : Set (Pt d)} (hΩb : IsBounded Ω) (C : Coeffs d)
    {lam B : ℝ} {i₀ : Fin d} (hlam : 0 < lam) (hB : 0 ≤ B)
    (hadm : ∀ x ∈ Ω, Admissible C x) (hell : ∀ x ∈ Ω, lam ≤ C.a i₀ i₀ x)
    (hb : ∀ x ∈ Ω, |C.b i₀ x| ≤ B) (f g : Pt d → ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ uh : GridFn d, (∀ k ∈ intF Ω h, Lh C h uh k = f (pos h k)) ∧
      (∀ k ∈ nodesF Ω h, k ∉ intF Ω h → uh k = g (pos h k)) ∧
      ∀ wh : GridFn d, (∀ k ∈ intF Ω h, Lh C h wh k = f (pos h k)) →
        (∀ k ∈ nodesF Ω h, k ∉ intF Ω h → wh k = g (pos h k)) →
        ∀ k ∈ nodesF Ω h, wh k = uh k := by
  exact _root_.DoubleDiv.exists_unique_scheme_solution hΩb C hlam hB hadm hell hb f g hh

/-- **Unique solvability of the adjoint scheme** (Lemma 4, first assertion): for `f ∈ L¹(Ω)`
and every `h > 0`, the scheme (33) has exactly one solution under `Thm3Hyp`. Its continuity
field is shared with the convergence results. The solvability argument uses only pointwise
coefficient conditions. Integrability of `f` makes the cell
averages `f_h` ordinary integrals. (The hypothesis is not used by the proof: for a source that is
not integrable on a cell, Lean's integral is `0` by convention, and the same argument gives
unique solvability for that right-hand side; this is not a statement about the paper's scheme.) -/
theorem adjoint_wellposed {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 0 < d) {f : Pt d → ℝ} (hf : IntegrableOn f Ω)
    {h : ℝ} (hh : 0 < h) :
    ∃ u : GridFn d, IsAdjointSolution Ω a f h u ∧
      ∀ u' : GridFn d, IsAdjointSolution Ω a f h u' → u' = u := by
  have _ := hf
  exact _root_.DoubleDiv.exists_unique_adjointSolution H hd f hh

/-- **The weak formulation of Theorem 3 is an ordinary integral identity.** Under `Thm3Hyp`,
for all `u, f ∈ L¹(Ω)` and every `φ ∈ C²(ℝ^d)`, the functions `u a_{ij} ∂²_{ij} φ` and `f φ` are
integrable on `Ω`. Hence, in `theorem3_rate`, `theorem3` and `theorem3_weak`, both sides of the
identity in `IsWeakSolution` are Lebesgue integrals of integrable functions, and Lean's default
value `0` for non-integrable integrands does not occur. -/
theorem weak_pairing_integrable {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) {u f : Pt d → ℝ} (hu : IntegrableOn u Ω) (hf : IntegrableOn f Ω)
    {φ : Pt d → ℝ} (hφ : ContDiff ℝ 2 φ) :
    IntegrableOn (fun x => u x * ∑ i, ∑ j, a i j x * hess φ x i j) Ω ∧
      IntegrableOn (fun x => f x * φ x) Ω := by
  exact ⟨H.integrableOn_pairing hu hφ,
    integrableOn_source_mul H.isOpen H.isBounded hf hφ.continuous⟩

/-- **The weak formulation of Theorems 1 and 2 is an ordinary integral identity.** For a
regularised family, every `v ∈ L¹(Ω)` and every `φ ∈ C²(ℝ^d)`, the functions `v a_{ij} ∂²_{ij} φ`
and `f φ` are integrable on `Ω` (the matrix `a` is continuous and bounded on `Ω̄` and `f` is
integrable, by the fields of `RegFamily`). Hence both integrals in `IsWeakSolutionD` are
Lebesgue integrals of integrable functions in `theorem1_limit`, where the solution is in
`L^p(Ω)`, `p > 1`, on a bounded set, and the competitors in the uniqueness clause are integrable. -/
theorem weakD_pairing_integrable {Ω : Set (Pt d)} {p q : ℝ} {a : Fin d → Fin d → Pt d → ℝ}
    {aε : ℝ → Fin d → Fin d → Pt d → ℝ} {f : Pt d → ℝ} {fε : ℝ → Pt d → ℝ}
    {g : Pt d → ℝ} {gε uε : ℝ → Pt d → ℝ} {B : (Pt d → ℝ) → ℝ}
    {Aε δg : ℝ → ℝ} {ε₀ Λ K CW : ℝ}
    (H : RegFamily Ω p q a aε f fε g gε uε B Aε δg ε₀ Λ K CW)
    {v : Pt d → ℝ} (hv : IntegrableOn v Ω) {φ : Pt d → ℝ} (hφ : ContDiff ℝ 2 φ) :
    IntegrableOn (fun x => v x * Aop a φ x) Ω ∧ IntegrableOn (fun x => f x * φ x) Ω := by
  refine ⟨?_, integrableOn_source_mul H.isOpen H.isBounded H.f_int hφ.continuous⟩
  exact integrableOn_pairing H.isOpen H.isBounded (fun i j => (H.a_cont i j).mono subset_closure)
    (fun x hx i j => H.a_bound x (subset_closure hx) i j) hv hφ

end Main

end DoubleDiv
