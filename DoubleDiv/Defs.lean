module

public import Mathlib

@[expose] public section

/-!
# Definitions

The definitions used in the statements of the main theorems. This file is kept textually
identical to the definitions part of `Challenge.lean`, in the same order, so that the two
compile to the same declarations.
-/

noncomputable section

namespace DoubleDiv

variable {d : ℕ}

section DiscreteDefs

open Finset

/-- Points of `ℝ^d` (with the sup norm and Lebesgue measure). -/
abbrev Pt (d : ℕ) := Fin d → ℝ

/-- Grid nodes are integer vectors. -/
abbrev Node (d : ℕ) := Fin d → ℤ

/-- Grid functions. -/
abbrev GridFn (d : ℕ) := Node d → ℝ

/-- The position `h k ∈ ℝ^d` of the node `k`. -/
def pos (h : ℝ) (k : Node d) : Pt d := fun i => h * (k i : ℝ)

/-- The unit integer vector `e_i`. -/
def unit (i : Fin d) : Node d := Pi.single i 1

/-- The unscaled centred second difference `v(k+e) + v(k-e) - 2 v(k)`. -/
def d2 (v : GridFn d) (k e : Node d) : ℝ := v (k + e) + v (k - e) - 2 * v k

/-- The discrete second derivative `∂²_{x_i x_j}` of (14). For `i ≠ j` the stencil depends on the
sign of `s = a_{ij}(x)`. -/
def D2 (s h : ℝ) (v : GridFn d) (k : Node d) (i j : Fin d) : ℝ :=
  if i = j then d2 v k (unit i) / h ^ 2
  else if s ≤ 0 then
    (d2 v k (unit i) + d2 v k (unit j) - d2 v k (unit i - unit j)) / (2 * h ^ 2)
  else (d2 v k (unit i + unit j) - d2 v k (unit i) - d2 v k (unit j)) / (2 * h ^ 2)

/-- The upwind difference (15), where `s = b_i(x)`. -/
def Dup (s h : ℝ) (v : GridFn d) (k : Node d) (i : Fin d) : ℝ :=
  if 0 < s then (v (k + unit i) - v k) / h
  else if s < 0 then (v k - v (k - unit i)) / h
  else 0

/-- Coefficients of a second-order operator `Tr (A D²u) + b · Du + c u`, see (12). -/
structure Coeffs (d : ℕ) where
  a : Fin d → Fin d → Pt d → ℝ
  b : Fin d → Pt d → ℝ
  c : Pt d → ℝ

/-- The discrete operator `L_h` of (13), with the Hessian (14) and the upwind gradient (15). -/
def Lh (C : Coeffs d) (h : ℝ) (v : GridFn d) (k : Node d) : ℝ :=
  (∑ i, ∑ j, C.a i j (pos h k) * D2 (C.a i j (pos h k)) h v k i j)
    + (∑ i, C.b i (pos h k) * Dup (C.b i (pos h k)) h v k i)
    + C.c (pos h k) * v k

/-- Symmetry, diagonal dominance (9) and `c ≤ 0`, at a point. -/
structure Admissible (C : Coeffs d) (x : Pt d) : Prop where
  symm : ∀ i j, C.a i j x = C.a j i x
  diagDom : ∀ i, ∑ j ∈ univ.erase i, |C.a i j x| ≤ C.a i i x
  c_nonpos : C.c x ≤ 0

/-- Matrix entries `L_h(x, y)` of the operator, see (31). -/
def Lmat (C : Coeffs d) (h : ℝ) (k m : Node d) : ℝ := Lh C h (Pi.single m 1) k

end DiscreteDefs

section GridDefs

open Finset Bornology
open Classical

/-- The nodes `Ω ∩ hℤ^d`, as integer vectors. -/
def nodeSet (Ω : Set (Pt d)) (h : ℝ) : Set (Node d) := {k | pos h k ∈ Ω}

/-- The interior nodes of Definition 2: the closed cube `x + [-h, h]^d` lies in `Ω`. -/
def intSet (Ω : Set (Pt d)) (h : ℝ) : Set (Node d) :=
  {k | ∀ y : Pt d, (∀ i, |y i - pos h k i| ≤ h) → y ∈ Ω}

/-- The finite set of grid nodes (by convention empty if `Ω ∩ hℤ^d` is infinite). -/
def nodesF (Ω : Set (Pt d)) (h : ℝ) : Finset (Node d) :=
  if hfin : (nodeSet Ω h).Finite then hfin.toFinset else ∅

/-- The finite set of interior nodes. -/
def intF (Ω : Set (Pt d)) (h : ℝ) : Finset (Node d) :=
  (nodesF Ω h).filter (fun k => k ∈ intSet Ω h)

end GridDefs

section ConsistencyDefs

open Set Filter Topology Metric Finset

/-- The second derivative `∂²_{x_i x_j} φ(x)`. -/
def hess (φ : Pt d → ℝ) (x : Pt d) (i j : Fin d) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single j 1)

/-- The coefficients `(A, b, c) = (a, 0, 0)` of the operator `L⁰ = a_{ij} ∂²_{ij}`. -/
def C0 (a : Fin d → Fin d → Pt d → ℝ) : Coeffs d := ⟨a, fun _i _x => 0, fun _x => 0⟩

end ConsistencyDefs

section Theorem1Defs

open Set Filter Topology Metric MeasureTheory Bornology Finset

/-- The partial derivative `∂_{x_i} v(x)`. -/
def grad (v : Pt d → ℝ) (x : Pt d) (i : Fin d) : ℝ := fderiv ℝ v x (Pi.single i 1)

end Theorem1Defs

section Theorem2Defs

open Set Filter Topology Metric MeasureTheory Bornology Finset

/-- The `L^p(Ω)` norm `(∫_Ω |f|^p)^{1/p}`. -/
def lpNorm (Ω : Set (Pt d)) (p : ℝ) (f : Pt d → ℝ) : ℝ := (∫ x in Ω, |f x| ^ p) ^ (1 / p)

/-- The second-order operator `a_{ij} ∂²_{ij} φ`. -/
def Aop (a : Fin d → Fin d → Pt d → ℝ) (φ : Pt d → ℝ) (x : Pt d) : ℝ :=
  ∑ i, ∑ j, a i j x * hess φ x i j

end Theorem2Defs

section Theorem3Defs

open Set Filter Topology Metric MeasureTheory Bornology Finset
open scoped ENNReal

/-- The cell `Q_h(x) = x + [-h/2, h/2)^d` of the node `k`. -/
def cell (h : ℝ) (k : Node d) : Set (Pt d) :=
  Set.pi Set.univ (fun i => Set.Ico (pos h k i - h / 2) (pos h k i + h / 2))

/-- The cell averages `f_h(x) = h^{-d} ∫_{Q_h(x)} f̃` of Section 4 (`f̃` = extension by zero). -/
def cellAvg (Ω : Set (Pt d)) (f : Pt d → ℝ) (h : ℝ) (k : Node d) : ℝ :=
  (∫ z in cell h k, Ω.indicator f z) / h ^ d

/-- Weak solution of the Dirichlet problem (1) with `g ≡ 0` (Definition 1(b)), tested against
`C²` functions on `ℝ^d` that vanish on `∂Ω`. The identity is the usual one when both integrands
are integrable; under `Thm3Hyp` with `u` and `f` integrable they are, by
`Main.weak_pairing_integrable`. -/
def IsWeakSolution (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (f u : Pt d → ℝ) : Prop :=
  ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
    ∫ x in Ω, u x * ∑ i, ∑ j, a i j x * hess φ x i j = ∫ x in Ω, f x * φ x

/-- Standing assumptions on `Ω` and `A` in Theorem 3: Assumption A2 without the sign
condition (10), restricted to `Ω`. Of the Hölder continuity of `A` only continuity in `Ω` is
kept here (field `cont`); the Hölder regularity enters through `SchauderEstimate`. Continuity
and the bound `|a_{ij}| ≤ Λ`, which follows from `ell` and `diagDom`, make the integrand of the
weak formulation integrable for every integrable `u` and every `C²` test function; see
`Main.weak_pairing_integrable`. -/
structure Thm3Hyp (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (lam Lam : ℝ) : Prop where
  isOpen : IsOpen Ω
  isBounded : IsBounded Ω
  lam_pos : 0 < lam
  symm : ∀ x ∈ Ω, ∀ i j, a i j x = a j i x
  ell : ∀ x ∈ Ω, ∀ ξ : Pt d, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j ∧
    ∑ i, ∑ j, a i j x * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2
  diagDom : ∀ x ∈ Ω, ∀ i, ∑ j ∈ univ.erase i, |a i j x| ≤ a i i x
  cont : ∀ i j, ContinuousOn (a i j) Ω

/-- The adjoint scheme (33) on the concrete grid, with homogeneous boundary data. -/
def IsAdjointSolution (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (f : Pt d → ℝ) (h : ℝ)
    (u : GridFn d) : Prop :=
  (∀ k, k ∉ intF Ω h → u k = 0) ∧
    ∀ y ∈ intF Ω h, ∑ x ∈ intF Ω h, Lmat (C0 a) h x y * u x = cellAvg Ω f h y

end Theorem3Defs

section Theorem3WeakDefs

open Set Filter Topology Metric MeasureTheory Bornology Finset
open scoped ENNReal

/-- The exponent `d/(d-1)`. -/
def pExp (d : ℕ) : ℝ := (d : ℝ) / ((d : ℝ) - 1)

/-- The discrete ABP estimate of Lemma 4 for `L⁰_h = a_{ij} δ_{ij}` at mesh size `h`:
`max |φ_h| ≤ C_ABP (h^d ∑_{Ω°_h} |L⁰_h φ_h|^d)^{1/d}` for grid functions vanishing off `Ω°_h`. -/
def DiscreteABPAt (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (CABP h : ℝ) : Prop :=
  ∀ φ : GridFn d, (∀ k, k ∉ intF Ω h → φ k = 0) →
    ∀ k, |φ k| ≤ CABP * (h ^ d * ∑ j ∈ intF Ω h, |Lh (C0 a) h φ j| ^ (d : ℝ)) ^ (1 / (d : ℝ))

/-- The discrete ABP estimate with a constant `C_ABP` independent of `h` (for all small `h`). -/
def DiscreteABP (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (CABP : ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), DiscreteABPAt Ω a CABP h

/-- The piecewise-constant function `U_h = ∑_{x ∈ N_h} u_h(x) χ_{Q_h(x)}` (the values on `∂Ω_h`
vanish, so the sum runs over `Ω°_h`). -/
def pwConst (Ω : Set (Pt d)) (h : ℝ) (u : GridFn d) : Pt d → ℝ :=
  fun z => ∑ k ∈ intF Ω h, (cell h k).indicator (fun _z => u k) z

end Theorem3WeakDefs

section ExistenceDefs

open Set Filter Topology Metric MeasureTheory Bornology Finset
open scoped ENNReal

/-- Weak solution of the Dirichlet problem (1) in the sense of (11), Definition 1(b). The number
`B φ` stands for the boundary term `∫_{∂Ω} g a_{ij} ∂_i φ ν_j dH^{d-1}`. The identity is the usual
one when both integrands are integrable; for a `RegFamily` and integrable `u` they are, by
`Main.weakD_pairing_integrable`. -/
def IsWeakSolutionD (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (f : Pt d → ℝ)
    (B : (Pt d → ℝ) → ℝ) (u : Pt d → ℝ) : Prop :=
  ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
    ∫ x in Ω, u x * Aop a φ x = (∫ x in Ω, f x * φ x) + B φ

/-- The right-hand side of (6): `R(ε) = CW (d² Aε K + ‖f^ε - f‖_{L¹(Ω)} + δg)`. -/
def rate (Ω : Set (Pt d)) (f : Pt d → ℝ) (fε : ℝ → Pt d → ℝ) (Aε δg : ℝ → ℝ) (K CW ε : ℝ) : ℝ :=
  CW * ((Fintype.card (Fin d) : ℝ) ^ 2 * Aε ε * K + (∫ x in Ω, |fε ε x - f x|) + δg ε)

end ExistenceDefs

section RevisedDefs

open Set Filter Topology Metric MeasureTheory Bornology Finset
open scoped ENNReal

/-- The double divergence `∂²_{x_i x_j}(c_{ij} G)` of `C²` data. -/
def div2 (c : Fin d → Fin d → Pt d → ℝ) (G : Pt d → ℝ) (x : Pt d) : ℝ :=
  ∑ i, ∑ j, hess (fun y => c i j y * G y) x i j

/-- The boundary term `∫_{∂Ω} G c_{ij} ∂_i φ ν_j` of the weak formulation, for `C²` data `(c, G)`
and a test function `φ` vanishing on `∂Ω`, written with volume integrals only:
`∫_Ω G c_{ij} ∂²_{ij} φ - ∫_Ω φ ∂²_{ij}(c_{ij} G)` (Green's identity). -/
def greenB (Ω : Set (Pt d)) (c : Fin d → Fin d → Pt d → ℝ) (G φ : Pt d → ℝ) : ℝ :=
  (∫ x in Ω, G x * Aop c φ x) - ∫ x in Ω, φ x * div2 c G x

/-- `B` is the boundary term of the Dirichlet problem with coefficients `a` and datum `g`:
it is the limit of `greenB` along every `C²` approximation of `a` and `g` that converges
uniformly on `∂Ω`. On a `C¹` domain the surface integral `∫_{∂Ω} g a_{ij} ∂_i φ ν_j dH^{d-1}` has
this property, by the divergence theorem; this identification is not formalized, and no surface
integral appears in the Lean statements. -/
def IsBoundaryTerm (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (g : Pt d → ℝ)
    (B : (Pt d → ℝ) → ℝ) : Prop :=
  ∀ (c : ℕ → Fin d → Fin d → Pt d → ℝ) (G : ℕ → Pt d → ℝ),
    (∀ n i j, ContDiff ℝ 2 (c n i j)) → (∀ n, ContDiff ℝ 2 (G n)) →
    (∀ i j, TendstoUniformlyOn (fun n => c n i j) (a i j) atTop (frontier Ω)) →
    TendstoUniformlyOn G g atTop (frontier Ω) →
    ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
      Tendsto (fun n => greenB Ω (c n) (G n) φ) atTop (𝓝 (B φ))

/-- **Green's identity on `Ω`** (classical; divergence theorem on a `C¹` domain): for `C²`
coefficients and two `C²` functions vanishing on `∂Ω`,
`∫_Ω w c_{ij} ∂²_{ij} φ = ∫_Ω φ ∂²_{ij}(c_{ij} w)`. A property of the domain only. -/
def GreenIdentity (Ω : Set (Pt d)) : Prop :=
  ∀ (c : Fin d → Fin d → Pt d → ℝ) (w φ : Pt d → ℝ), (∀ i j, ContDiff ℝ 2 (c i j)) →
    ContDiff ℝ 2 w → ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, w x = 0) →
    (∀ x ∈ frontier Ω, φ x = 0) →
    ∫ x in Ω, w x * Aop c φ x = ∫ x in Ω, φ x * div2 c w x

/-- The coefficients of the non-divergence form of `∂²_{ij}(a_{ij} u)`:
`b_i = 2 ∑_j ∂_j a_{ij}` and `c = ∑_{i,j} ∂²_{ij} a_{ij}`. -/
def regCoeffs (a : Fin d → Fin d → Pt d → ℝ) : Coeffs d where
  a := a
  b := fun i x => 2 * ∑ j, grad (a i j) x j
  c := fun x => ∑ i, ∑ j, hess (a i j) x i j

/-- Inputs for Theorems 1 and 2: one family of regularised problems, `ε ∈ (0, ε₀)`.
`u^ε` is a classical solution of `∂²_{ij}(a^ε_{ij} u^ε) = f^ε` in `Ω`, `u^ε = g^ε` on `∂Ω`;
`B` is the boundary term of `(a, g)`. The exponents `p`, `q` are any conjugate pair, and `Aε`,
`δg`, `K`, `CW` are parameters, constrained only by the fields below. In the paper
`p = d/(d-1)`, `q = d`, `Aε = max [a_{ij}]_{C^α} ε^α`, `K` is the constant of Lemma 3, `CW` the
constant in the `W^{2,d}`, ABP and trace estimates, and
`δg = ‖g^ε - g‖_{L^∞(∂Ω)} + Aε ‖g‖_{L^∞(∂Ω)}`; these values are not imposed here. -/
structure RegFamily (Ω : Set (Pt d)) (p q : ℝ) (a : Fin d → Fin d → Pt d → ℝ)
    (aε : ℝ → Fin d → Fin d → Pt d → ℝ) (f : Pt d → ℝ) (fε : ℝ → Pt d → ℝ)
    (g : Pt d → ℝ) (gε uε : ℝ → Pt d → ℝ) (B : (Pt d → ℝ) → ℝ)
    (Aε δg : ℝ → ℝ) (ε₀ Λ K CW : ℝ) : Prop where
  isOpen : IsOpen Ω
  isBounded : IsBounded Ω
  conj : p.HolderConjugate q
  ε₀_pos : 0 < ε₀
  CW_nonneg : 0 ≤ CW
  /-- Green's identity on `Ω` (classical) -/
  green : GreenIdentity Ω
  /-- `B` is the boundary term of `(a, g)` -/
  bdry : IsBoundaryTerm Ω a g B
  a_cont : ∀ i j, ContinuousOn (a i j) (closure Ω)
  a_bound : ∀ x ∈ closure Ω, ∀ i j, |a i j x| ≤ Λ
  f_int : IntegrableOn f Ω
  aε_smooth : ∀ ε ∈ Ioo 0 ε₀, ∀ i j, ContDiff ℝ 2 (aε ε i j)
  gε_smooth : ∀ ε ∈ Ioo 0 ε₀, ContDiff ℝ 2 (gε ε)
  uε_smooth : ∀ ε ∈ Ioo 0 ε₀, ContDiff ℝ 2 (uε ε)
  fε_int : ∀ ε ∈ Ioo 0 ε₀, IntegrableOn (fε ε) Ω
  Aε_nonneg : ∀ ε ∈ Ioo 0 ε₀, 0 ≤ Aε ε
  δg_nonneg : ∀ ε ∈ Ioo 0 ε₀, 0 ≤ δg ε
  /-- the mollifier estimate, on `Ω̄` -/
  moll : ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ closure Ω, ∀ i j, |aε ε i j x - a i j x| ≤ Aε ε
  /-- `g^ε → g` uniformly on `∂Ω` -/
  gε_tendsto : TendstoUniformlyOn gε g (𝓝[>] (0 : ℝ)) (frontier Ω)
  /-- `u^ε` is a classical solution of the regularised double-divergence equation -/
  uε_eq : ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ Ω, div2 (aε ε) (uε ε) x = fε ε x
  uε_bdry : ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ frontier Ω, uε ε x = gε ε x
  /-- Lemma 3 (see `lemma3_L1`) -/
  uε_bound : ∀ ε ∈ Ioo 0 ε₀, lpNorm Ω p (uε ε) ≤ K
  /-- solvability of the direct problem with the `W^{2,d}`, ABP and trace estimates -/
  direct : ∀ ψ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
    ∃ φ : Pt d → ℝ, ContDiff ℝ 2 φ ∧ (∀ x ∈ frontier Ω, φ x = 0) ∧
      (∀ x ∈ Ω, Aop a φ x = ψ x) ∧
      (∀ i j, lpNorm Ω q (fun x => hess φ x i j) ≤ CW * lpNorm Ω q ψ) ∧
      (∀ x ∈ Ω, |φ x| ≤ CW * lpNorm Ω q ψ) ∧
      ∀ ε ∈ Ioo 0 ε₀, |greenB Ω (aε ε) (gε ε) φ - B φ| ≤ CW * δg ε * lpNorm Ω q ψ
  Aε_tendsto : Tendsto Aε (𝓝[>] 0) (𝓝 0)
  fε_tendsto : Tendsto (fun ε => ∫ x in Ω, |fε ε x - f x|) (𝓝[>] 0) (𝓝 0)
  δg_tendsto : Tendsto δg (𝓝[>] 0) (𝓝 0)

/-- `N ≥ 0`, and `ψ` is bounded by `N` and `α`-Hölder with constant `N` on `Ω̄`
(so `‖ψ‖_{C^α(Ω̄)} ≤ 2N`, in the sup metric of `ℝ^d`). -/
def HolderBound (Ω : Set (Pt d)) (α N : ℝ) (ψ : Pt d → ℝ) : Prop :=
  0 ≤ N ∧ (∀ x ∈ closure Ω, |ψ x| ≤ N) ∧
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |ψ x - ψ y| ≤ N * dist x y ^ α

/-- **Hypothesis standing for Schauder theory for the direct problem** (in the paper:
Gilbarg–Trudinger Thms 3.7, 6.6, 6.14 and the extension Lemma 6.37). For every `ψ` and `N` with
`HolderBound Ω α N ψ` there is `φ ∈ C²(ℝ^d)` with `a_{ij} ∂²_{ij} φ = ψ` in `Ω`, `φ = 0` on `∂Ω`,
`‖Dφ‖ ≤ Cs N` in `Ω` and `‖D²φ(x) - D²φ(y)‖ ≤ Cs N |x - y|^α` for `x, y ∈ Ω`. The norms are the
operator norms for the sup norm of `ℝ^d`, and `N` plays the role of `‖ψ‖_{C^α(Ω̄)}`. -/
def SchauderEstimate (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (α Cs : ℝ) : Prop :=
  ∀ (ψ : Pt d → ℝ) (N : ℝ), HolderBound Ω α N ψ →
    ∃ φ : Pt d → ℝ, ContDiff ℝ 2 φ ∧ (∀ x ∈ frontier Ω, φ x = 0) ∧
      (∀ x ∈ Ω, Aop a φ x = ψ x) ∧
      (∀ x ∈ Ω, ‖fderiv ℝ φ x‖ ≤ Cs * N) ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ ≤ Cs * N * dist x y ^ α

end RevisedDefs

end DoubleDiv
