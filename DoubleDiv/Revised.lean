module

public import Mathlib
public import DoubleDiv.Existence
public import DoubleDiv.Theorem3Weak

@[expose] public section

/-!
# The revised manuscript: Theorems 1, 2 and 3

Revised version of: E. A. Pimentel, *Numerical methods for elliptic equations in
double-divergence form* (revision prepared after the first formalization).

All results in this file are proved (no `sorry`); see `Audit.lean` for the axiom check.

What is new with respect to the first formalization:

* **A. The boundary term is a defined object.** `greenB` writes the boundary term of the weak
  formulation as volume integrals for `C²` data, and `IsBoundaryTerm Ω a g B` says that `B` is
  the boundary term of `(a, g)`. The functional `B` is no longer a free parameter.
* **B. One regularised family.** `regCoeffs a` is the non-divergence operator obtained by
  expanding `∂²_{ij}(a_{ij} u)`; `RegFamily` bundles one family `u^ε` that is used both by the grid
  estimate and by the limit `ε → 0`.
* **C. Theorems 1 and 2**: `theorem1_grid`, `theorem1_limit_revised`, `rate_le_paper`.
* **D. Lemma 3** with `‖f‖_{L¹}`: `lemma3_L1`.
* **E. Theorem 3** with `f ∈ L¹(Ω)` and the rate `h^α`: `adjoint_l1_bound_L1`,
  `theorem3_rate`, `theorem3_L1`, `theorem3_weak_L1`.

Classical inputs appear only as named hypotheses: `GreenIdentity`, `SchauderEstimate`,
the fields `direct` and `uε_bound` of `RegFamily`, the interior Hölder bound in
`theorem1_limit_revised`, and `DiscreteABP`.
-/

open Set Filter Topology Metric MeasureTheory Bornology Finset
open scoped ENNReal

noncomputable section

namespace DoubleDiv

variable {d : ℕ}

/-! ### A. The boundary term -/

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
uniformly on `∂Ω`. On a `C¹` domain this is `B φ = ∫_{∂Ω} g a_{ij} ∂_i φ ν_j dH^{d-1}`, because the
surface integral depends only on the values of `a` and `g` on `∂Ω` and is continuous under
uniform convergence there. -/
def IsBoundaryTerm (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (g : Pt d → ℝ)
    (B : (Pt d → ℝ) → ℝ) : Prop :=
  ∀ (c : ℕ → Fin d → Fin d → Pt d → ℝ) (G : ℕ → Pt d → ℝ),
    (∀ n i j, ContDiff ℝ 2 (c n i j)) → (∀ n, ContDiff ℝ 2 (G n)) →
    (∀ i j, TendstoUniformlyOn (fun n => c n i j) (a i j) atTop (frontier Ω)) →
    TendstoUniformlyOn G g atTop (frontier Ω) →
    ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
      Tendsto (fun n => greenB Ω (c n) (G n) φ) atTop (𝓝 (B φ))

/-- **Fidelity check.** The boundary term is determined by `(Ω, a, g)`: two functionals
satisfying `IsBoundaryTerm` agree on every admissible test function, as soon as one `C²`
approximation of `(a, g)` exists. -/
theorem IsBoundaryTerm.unique {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {g : Pt d → ℝ}
    {B B' : (Pt d → ℝ) → ℝ} (hB : IsBoundaryTerm Ω a g B) (hB' : IsBoundaryTerm Ω a g B')
    (hex : ∃ (c : ℕ → Fin d → Fin d → Pt d → ℝ) (G : ℕ → Pt d → ℝ),
      (∀ n i j, ContDiff ℝ 2 (c n i j)) ∧ (∀ n, ContDiff ℝ 2 (G n)) ∧
      (∀ i j, TendstoUniformlyOn (fun n => c n i j) (a i j) atTop (frontier Ω)) ∧
      TendstoUniformlyOn G g atTop (frontier Ω))
    {φ : Pt d → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ0 : ∀ x ∈ frontier Ω, φ x = 0) :
    B φ = B' φ := by
  obtain ⟨c, G, hc, hG, hca, hGg⟩ := hex
  exact tendsto_nhds_unique (hB c G hc hG hca hGg φ hφ hφ0) (hB' c G hc hG hca hGg φ hφ hφ0)

/-- **Green's identity on `Ω`** (classical; divergence theorem on a `C¹` domain): for `C²`
coefficients and two `C²` functions vanishing on `∂Ω`,
`∫_Ω w c_{ij} ∂²_{ij} φ = ∫_Ω φ ∂²_{ij}(c_{ij} w)`. A property of the domain only. -/
def GreenIdentity (Ω : Set (Pt d)) : Prop :=
  ∀ (c : Fin d → Fin d → Pt d → ℝ) (w φ : Pt d → ℝ), (∀ i j, ContDiff ℝ 2 (c i j)) →
    ContDiff ℝ 2 w → ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, w x = 0) →
    (∀ x ∈ frontier Ω, φ x = 0) →
    ∫ x in Ω, w x * Aop c φ x = ∫ x in Ω, φ x * div2 c w x

/-! ### B. The regularised operator and the regularised family -/

/-- The coefficients of the non-divergence form of `∂²_{ij}(a_{ij} u)`:
`b_i = 2 ∑_j ∂_j a_{ij}` and `c = ∑_{i,j} ∂²_{ij} a_{ij}`. -/
def regCoeffs (a : Fin d → Fin d → Pt d → ℝ) : Coeffs d where
  a := a
  b := fun i x => 2 * ∑ j, grad (a i j) x j
  c := fun x => ∑ i, ∑ j, hess (a i j) x i j

/-- The second derivatives of a product of two `C²` functions. -/
lemma hess_mul {a u : Pt d → ℝ} (ha : ContDiff ℝ 2 a) (hu : ContDiff ℝ 2 u) (x : Pt d)
    (i j : Fin d) :
    hess (fun y => a y * u y) x i j
      = a x * hess u x i j + grad a x i * grad u x j + grad u x i * grad a x j
        + u x * hess a x i j := by
  have ha1 : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have ha2 : Differentiable ℝ (fderiv ℝ a) :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hu2 : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : fderiv ℝ (fun y => a y * u y)
      = fun y => a y • fderiv ℝ u y + u y • fderiv ℝ a y := by
    funext y
    exact fderiv_fun_mul (ha1 y) (hu1 y)
  unfold hess grad
  have hA : DifferentiableAt ℝ (fun y => a y • fderiv ℝ u y) x := (ha1 x).smul (hu2 x)
  have hB : DifferentiableAt ℝ (fun y => u y • fderiv ℝ a y) x := (hu1 x).smul (ha2 x)
  rw [h1, fderiv_fun_add hA hB, fderiv_fun_smul (ha1 x) (hu2 x),
    fderiv_fun_smul (hu1 x) (ha2 x)]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- Expanding the derivatives: `∂²_{ij}(a_{ij} u) = Tr(A D²u) + b · Du + c u` for symmetric `C²`
coefficients and `u ∈ C²`. -/
theorem div2_eq_Lop {a : Fin d → Fin d → Pt d → ℝ} (ha : ∀ i j, ContDiff ℝ 2 (a i j))
    (hsymm : ∀ i j, a i j = a j i) {u : Pt d → ℝ} (hu : ContDiff ℝ 2 u) (x : Pt d) :
    div2 a u x = Lop (regCoeffs a) u x := by
  have hm : ∀ i j, hess (fun y => a i j y * u y) x i j
      = a i j x * hess u x i j + grad (a i j) x i * grad u x j + grad u x i * grad (a i j) x j
        + u x * hess (a i j) x i j := fun i j => hess_mul (ha i j) hu x i j
  have h0 : div2 a u x = (∑ i, ∑ j, a i j x * hess u x i j)
      + (∑ i, ∑ j, grad (a i j) x i * grad u x j)
      + (∑ i, ∑ j, grad u x i * grad (a i j) x j) + ∑ i, ∑ j, u x * hess (a i j) x i j := by
    unfold div2
    simp only [hm, Finset.sum_add_distrib]
  have h1 : Lop (regCoeffs a) u x = (∑ i, ∑ j, a i j x * hess u x i j)
      + (∑ i, (2 * ∑ j, grad (a i j) x j) * grad u x i)
      + (∑ i, ∑ j, hess (a i j) x i j) * u x := rfl
  have hswap : ∑ i, ∑ j, grad (a i j) x i * grad u x j
      = ∑ i, ∑ j, grad (a i j) x j * grad u x i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm j i]
  have e1 : ∑ i, (2 * ∑ j, grad (a i j) x j) * grad u x i
      = (∑ i, ∑ j, grad (a i j) x j * grad u x i)
        + ∑ i, ∑ j, grad u x i * grad (a i j) x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : (∑ i, ∑ j, hess (a i j) x i j) * u x = ∑ i, ∑ j, u x * hess (a i j) x i j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h0, h1, hswap, e1, e2]
  ring

/-- Inputs for Theorems 1 and 2: one family of regularised problems, `ε ∈ (0, ε₀)`.
`u^ε` is a classical solution of `∂²_{ij}(a^ε_{ij} u^ε) = f^ε` in `Ω`, `u^ε = g^ε` on `∂Ω`;
`B` is the boundary term of `(a, g)`. `Aε = max [a_{ij}]_{C^α} ε^α`, `K` is the constant of
Lemma 3, `CW` the constant in the `W^{2,d}`, ABP and trace estimates, and
`δg = ‖g^ε - g‖_{L^∞(∂Ω)} + Aε ‖g‖_{L^∞(∂Ω)}`. -/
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

/-- The second derivatives of a difference of two `C²` functions. -/
lemma hess_sub {F G : Pt d → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (x : Pt d)
    (i j : Fin d) :
    hess (fun y => F y - G y) x i j = hess F x i j - hess G x i j := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hG1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hF2 : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hG2 : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : fderiv ℝ (fun y => F y - G y) = fun y => fderiv ℝ F y - fderiv ℝ G y := by
    funext y
    exact fderiv_fun_sub (hF1 y) (hG1 y)
  unfold hess
  rw [h1, fderiv_fun_sub (hF2 x) (hG2 x)]
  simp only [sub_apply]

/-- The double divergence is linear in the function. -/
lemma div2_sub {c : Fin d → Fin d → Pt d → ℝ} (hc : ∀ i j, ContDiff ℝ 2 (c i j))
    {u g : Pt d → ℝ} (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 2 g) (x : Pt d) :
    div2 c (fun y => u y - g y) x = div2 c u x - div2 c g x := by
  unfold div2
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (fun y => c i j y * (u y - g y)) = fun y => c i j y * u y - c i j y * g y := by
    funext y; ring
  show hess (fun y => c i j y * (u y - g y)) x i j = _
  rw [e]
  exact hess_sub ((hc i j).mul hu) ((hc i j).mul hg) x i j

lemma Aop_continuous {c : Fin d → Fin d → Pt d → ℝ} (hc : ∀ i j, Continuous (c i j))
    {φ : Pt d → ℝ} (hφ : ContDiff ℝ 2 φ) : Continuous (Aop c φ) := by
  show Continuous fun x => ∑ i, ∑ j, c i j x * hess φ x i j
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hc i j).mul (hess_continuous hφ i j)

lemma div2_continuous {c : Fin d → Fin d → Pt d → ℝ} (hc : ∀ i j, ContDiff ℝ 2 (c i j))
    {G : Pt d → ℝ} (hG : ContDiff ℝ 2 G) : Continuous (div2 c G) := by
  show Continuous fun x => ∑ i, ∑ j, hess (fun y => c i j y * G y) x i j
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    hess_continuous ((hc i j).mul hG) i j

lemma integrableOn_of_continuous {Ω : Set (Pt d)} (hΩb : IsBounded Ω) {F : Pt d → ℝ}
    (hF : Continuous F) : IntegrableOn F Ω :=
  (hF.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure

/-- The classical solution `u^ε` satisfies the weak formulation with boundary term
`greenB Ω a^ε g^ε`: Green's identity applied to `u^ε - g^ε`. -/
lemma RegFamily.weak_uε {Ω : Set (Pt d)} {p q : ℝ} {a : Fin d → Fin d → Pt d → ℝ}
    {aε : ℝ → Fin d → Fin d → Pt d → ℝ} {f : Pt d → ℝ} {fε : ℝ → Pt d → ℝ}
    {g : Pt d → ℝ} {gε uε : ℝ → Pt d → ℝ} {B : (Pt d → ℝ) → ℝ}
    {Aε δg : ℝ → ℝ} {ε₀ Λ K CW : ℝ}
    (H : RegFamily Ω p q a aε f fε g gε uε B Aε δg ε₀ Λ K CW) {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀) :
    IsWeakSolutionD Ω (aε ε) (fε ε) (greenB Ω (aε ε) (gε ε)) (uε ε) := by
  intro φ hφ2 hφ0
  have hΩm : MeasurableSet Ω := H.isOpen.measurableSet
  have hKc : IsCompact (closure Ω) := H.isBounded.isCompact_closure
  have hc := H.aε_smooth ε hε
  have hu := H.uε_smooth ε hε
  have hg := H.gε_smooth ε hε
  have hA : Continuous (Aop (aε ε) φ) := Aop_continuous (fun i j => (hc i j).continuous) hφ2
  have hD : Continuous (div2 (aε ε) (gε ε)) := div2_continuous hc hg
  have iuA : IntegrableOn (fun x => uε ε x * Aop (aε ε) φ x) Ω :=
    integrableOn_of_continuous H.isBounded (hu.continuous.mul hA)
  have igA : IntegrableOn (fun x => gε ε x * Aop (aε ε) φ x) Ω :=
    integrableOn_of_continuous H.isBounded (hg.continuous.mul hA)
  have iφD : IntegrableOn (fun x => φ x * div2 (aε ε) (gε ε) x) Ω :=
    integrableOn_of_continuous H.isBounded (hφ2.continuous.mul hD)
  have ifφ : IntegrableOn (fun x => fε ε x * φ x) Ω :=
    (H.fε_int ε hε).mul_continuousOn_of_subset hφ2.continuous.continuousOn hΩm hKc subset_closure
  have hgreen := H.green (aε ε) (fun x => uε ε x - gε ε x) φ hc (hu.sub hg) hφ2
    (fun x hx => by
      show uε ε x - gε ε x = 0
      rw [H.uε_bdry ε hε x hx]; exact sub_self _) hφ0
  have eL : ∫ x in Ω, (uε ε x - gε ε x) * Aop (aε ε) φ x
      = (∫ x in Ω, uε ε x * Aop (aε ε) φ x) - ∫ x in Ω, gε ε x * Aop (aε ε) φ x := by
    rw [← integral_sub iuA igA]
    exact setIntegral_congr_fun hΩm fun x _ => by ring
  have eR : ∫ x in Ω, φ x * div2 (aε ε) (fun x => uε ε x - gε ε x) x
      = (∫ x in Ω, fε ε x * φ x) - ∫ x in Ω, φ x * div2 (aε ε) (gε ε) x := by
    rw [← integral_sub ifφ iφD]
    refine setIntegral_congr_fun hΩm fun x hx => ?_
    show φ x * div2 (aε ε) (fun x => uε ε x - gε ε x) x
      = fε ε x * φ x - φ x * div2 (aε ε) (gε ε) x
    rw [div2_sub hc hu hg x, H.uε_eq ε hε x hx]
    ring
  have key : (∫ x in Ω, uε ε x * Aop (aε ε) φ x) - ∫ x in Ω, gε ε x * Aop (aε ε) φ x
      = (∫ x in Ω, fε ε x * φ x) - ∫ x in Ω, φ x * div2 (aε ε) (gε ε) x := by
    rw [← eL, ← eR]; exact hgreen
  unfold greenB
  linarith

/-- The boundary terms of the regularised problems converge to the boundary term of `(a, g)`. -/
lemma RegFamily.B_tendsto {Ω : Set (Pt d)} {p q : ℝ} {a : Fin d → Fin d → Pt d → ℝ}
    {aε : ℝ → Fin d → Fin d → Pt d → ℝ} {f : Pt d → ℝ} {fε : ℝ → Pt d → ℝ}
    {g : Pt d → ℝ} {gε uε : ℝ → Pt d → ℝ} {B : (Pt d → ℝ) → ℝ}
    {Aε δg : ℝ → ℝ} {ε₀ Λ K CW : ℝ}
    (H : RegFamily Ω p q a aε f fε g gε uε B Aε δg ε₀ Λ K CW)
    {φ : Pt d → ℝ} (hφ2 : ContDiff ℝ 2 φ) (hφ0 : ∀ x ∈ frontier Ω, φ x = 0) :
    Tendsto (fun ε => greenB Ω (aε ε) (gε ε) φ) (𝓝[>] 0) (𝓝 (B φ)) := by
  classical
  refine tendsto_of_seq_tendsto fun e he => ?_
  have hev : ∀ᶠ n in atTop, e n ∈ Ioo 0 ε₀ :=
    he.eventually (Ioo_mem_nhdsGT H.ε₀_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀)
  set ε' : ℕ → ℝ := fun n => if e n ∈ Ioo 0 ε₀ then e n else ε₀ / 2 with hε'
  have hmem : ∀ n, ε' n ∈ Ioo 0 ε₀ := by
    intro n
    by_cases h : e n ∈ Ioo 0 ε₀
    · simp only [hε', if_pos h]; exact h
    · simp only [hε', if_neg h]
      exact ⟨by linarith [H.ε₀_pos], by linarith [H.ε₀_pos]⟩
  have heq : ∀ᶠ n in atTop, ε' n = e n := hev.mono fun n hn => by simp only [hε', if_pos hn]
  have hε'lim : Tendsto ε' atTop (𝓝[>] 0) := he.congr' (heq.mono fun n hn => hn.symm)
  have ha' : ∀ i j, TendstoUniformlyOn (fun n => aε (ε' n) i j) (a i j) atTop (frontier Ω) := by
    intro i j
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Aε ε < η := H.Aε_tendsto.eventually_lt_const hη
    filter_upwards [hε'lim.eventually h1] with n hn x hx
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (H.moll _ (hmem n) x (frontier_subset_closure hx) i j) hn
  have hg' : TendstoUniformlyOn (fun n => gε (ε' n)) g atTop (frontier Ω) := by
    intro u hu
    exact hε'lim.eventually (H.gε_tendsto u hu)
  have key := H.bdry (fun n => aε (ε' n)) (fun n => gε (ε' n))
    (fun n i j => H.aε_smooth _ (hmem n) i j) (fun n => H.gε_smooth _ (hmem n)) ha' hg'
    φ hφ2 hφ0
  refine key.congr' (heq.mono fun n hn => ?_)
  simp only [Function.comp_apply, hn]

/-- A regularised family satisfies the inputs `ExistHyp` of the first formalization, with the
boundary functionals `B^ε = greenB Ω a^ε g^ε`. The weak formulation of `u^ε` follows from
Green's identity applied to `u^ε - g^ε`; the convergence `B^ε φ → B φ` from `IsBoundaryTerm`. -/
theorem RegFamily.existHyp {Ω : Set (Pt d)} {p q : ℝ} {a : Fin d → Fin d → Pt d → ℝ}
    {aε : ℝ → Fin d → Fin d → Pt d → ℝ} {f : Pt d → ℝ} {fε : ℝ → Pt d → ℝ}
    {g : Pt d → ℝ} {gε uε : ℝ → Pt d → ℝ} {B : (Pt d → ℝ) → ℝ}
    {Aε δg : ℝ → ℝ} {ε₀ Λ K CW : ℝ}
    (H : RegFamily Ω p q a aε f fε g gε uε B Aε δg ε₀ Λ K CW) :
    ExistHyp Ω p q a aε f fε uε B (fun ε => greenB Ω (aε ε) (gε ε)) Aε δg ε₀ Λ K CW := by
  have hΩm : MeasurableSet Ω := H.isOpen.measurableSet
  exact
    { isOpen := H.isOpen
      isBounded := H.isBounded
      conj := H.conj
      ε₀_pos := H.ε₀_pos
      CW_nonneg := H.CW_nonneg
      a_cont := fun i j => (H.a_cont i j).mono subset_closure
      a_bound := fun x hx => H.a_bound x (subset_closure hx)
      f_int := H.f_int
      aε_cont := fun ε hε i j => (H.aε_smooth ε hε i j).continuous.continuousOn
      Aε_nonneg := H.Aε_nonneg
      δg_nonneg := H.δg_nonneg
      moll := fun ε hε x hx => H.moll ε hε x (subset_closure hx)
      fε_int := H.fε_int
      uε_memLp := fun ε hε =>
        memLp_of_continuous hΩm H.isBounded (H.uε_smooth ε hε).continuous _
      uε_bound := H.uε_bound
      weak_uε := fun ε hε => H.weak_uε hε
      direct := H.direct
      B_tendsto := fun φ hφ2 hφ0 => H.B_tendsto hφ2 hφ0
      Aε_tendsto := H.Aε_tendsto
      fε_tendsto := H.fε_tendsto
      δg_tendsto := H.δg_tendsto }

/-- Two functions that are `α`-Hölder with the same constant near a compact set `K` and close in
`L¹(Ω)` are uniformly close on `K` (quantitative form of `tendsto_locUnif_of_L1`). -/
lemma sup_lt_of_holder_of_L1 {Ω K : Set (Pt d)} {r0 C α : ℝ} (hr0 : 0 < r0) (hα : 0 < α)
    (hKΩ : cthickening r0 K ⊆ Ω) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v w : Pt d → ℝ, IntegrableOn (fun x => v x - w x) Ω →
      (∀ x ∈ cthickening r0 K, ∀ y ∈ cthickening r0 K, |v x - v y| ≤ C * dist x y ^ α) →
      (∀ x ∈ cthickening r0 K, ∀ y ∈ cthickening r0 K, |w x - w y| ≤ C * dist x y ^ α) →
      ∫ x in Ω, |v x - w x| < δ → ∀ x ∈ K, |v x - w x| < η := by
  set C' := |C| + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  set ρ := (η / (4 * C')) ^ (1 / α) with hρ
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  set r := min r0 ρ with hr
  have hrpos : 0 < r := lt_min hr0 hρpos
  have hrα : |C| * r ^ α ≤ η / 4 := by
    have h1 : r ^ α ≤ ρ ^ α := Real.rpow_le_rpow hrpos.le (min_le_right _ _) hα.le
    have h2 : ρ ^ α = η / (4 * C') := by
      rw [hρ, ← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    rw [h2] at h1
    calc |C| * r ^ α ≤ C' * (η / (4 * C')) := by
          apply mul_le_mul (by linarith) h1 (Real.rpow_nonneg hrpos.le _) hC'pos.le
      _ = η / 4 := by field_simp; try ring
  -- Hölder bounds at distance `≤ r`
  have hbound : ∀ {s t : ℝ}, 0 ≤ s → s ≤ r → C * s ^ α ≤ |C| * r ^ α := by
    intro s t hs hsr
    calc C * s ^ α ≤ |C| * s ^ α :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hs _)
      _ ≤ |C| * r ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hsr hα.le) (abs_nonneg _)
  set V := (2 * r) ^ d with hV
  have hVpos : 0 < V := by positivity
  refine ⟨V * η / 2, by positivity, fun v w hε2 hε3 hHolu hε1 x hx => ?_⟩
  set Bx := closedBall x r with hBx
  have hBK : Bx ⊆ cthickening r0 K := fun y hy =>
    mem_cthickening_of_dist_le y x r0 K hx ((mem_closedBall.mp hy).trans (min_le_left _ _))
  have hBΩ : Bx ⊆ Ω := hBK.trans hKΩ
  have hxB : x ∈ Bx := mem_closedBall_self hrpos.le
  have hvol : volume Bx = ENNReal.ofReal V := by
    rw [hBx, Real.volume_pi_closedBall x hrpos.le, Fintype.card_fin]
  have hvolr : volume.real Bx = V := by
    rw [Measure.real, hvol, ENNReal.toReal_ofReal hVpos.le]
  haveI : IsFiniteMeasure (volume.restrict Bx) :=
    isFiniteMeasure_restrict.mpr (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  have hintB : IntegrableOn (fun y => |v y - w y|) Bx := (hε2.mono_set hBΩ).abs
  have hpt : ∀ y ∈ Bx, |v x - w x| ≤ 2 * (|C| * r ^ α) + |v y - w y| := by
    intro y hy
    have hd : dist x y ≤ r := by rw [dist_comm]; exact mem_closedBall.mp hy
    have h1 := hε3 x (hBK hxB) y (hBK hy)
    have h2 := hHolu y (hBK hy) x (hBK hxB)
    have h1' := hbound (t := 0) dist_nonneg hd
    have h2' := hbound (t := 0) (dist_nonneg (x := y) (y := x)) (by rw [dist_comm]; exact hd)
    calc |v x - w x| ≤ |v x - v y| + |v y - w y| + |w y - w x| := by
          have := abs_sub_le (v x - v y + (v y - w y)) 0 (w x - w y)
          have e : v x - w x = (v x - v y) + (v y - w y) + (w y - w x) := by ring
          rw [e]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ |C| * r ^ α + |v y - w y| + |C| * r ^ α := by linarith
      _ = 2 * (|C| * r ^ α) + |v y - w y| := by ring
  have hmono : ∫ y in Bx, |v x - w x| ≤ ∫ y in Bx, (2 * (|C| * r ^ α) + |v y - w y|) :=
    setIntegral_mono_on (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
      ((integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)).add hintB)
      measurableSet_closedBall hpt
  rw [setIntegral_const, hvolr, smul_eq_mul,
    integral_add (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
      hintB, setIntegral_const, hvolr, smul_eq_mul] at hmono
  have hsub : ∫ y in Bx, |v y - w y| ≤ ∫ y in Ω, |v y - w y| :=
    setIntegral_mono_set hε2.abs (ae_of_all _ fun _ => abs_nonneg _) (Filter.Eventually.of_forall fun y hy => hBΩ hy)
  have hfinal : V * |v x - w x| < V * η := by
    calc V * |v x - w x| ≤ V * (2 * (|C| * r ^ α)) + ∫ y in Bx, |v y - w y| := hmono
      _ < V * (2 * (η / 4)) + V * η / 2 := by
          have : V * (2 * (|C| * r ^ α)) ≤ V * (2 * (η / 4)) := by gcongr
          linarith
      _ = V * η := by ring
  exact lt_of_mul_lt_mul_left hfinal hVpos.le

/-! ### C. Theorems 1 and 2 -/

/-- **Theorem 1, first part.** Let `a` (the mollified matrix `A^ε`) be `C²`, symmetric,
diagonally dominant, with `a_{i₀i₀} ≥ λ`, `∑ ∂²_{ij} a_{ij} ≤ 0` (these are in `Admissible`) and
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
  refine prop6 hΩb (regCoeffs a) hlam hB hadm hell ha hb hu hg hug (fun x hx => ?_)
  rw [← div2_eq_Lop ha2 hsymm (hu.of_le (by norm_cast)) x]
  exact heq x hx

/-- **Theorem 1 (second part), Theorem 2 (estimate (6)) and Proposition 7.** For a regularised
family, and under the uniform interior Hölder estimate of Proposition 1 for the `u^ε`, there is
one function `u`, continuous in `Ω`, such that:
* `u ∈ L^{d/(d-1)}(Ω)` is a weak solution of the Dirichlet problem with boundary term `B`;
* every integrable weak solution equals `u` almost everywhere (Lemma 1);
* `‖u^ε - u‖_{L^{d/(d-1)}(Ω)} ≤ R(ε)` (Theorem 2);
* `u^ε → u` uniformly on every compact subset of `Ω`. -/
theorem theorem1_limit_revised {Ω : Set (Pt d)} {p q : ℝ} {a : Fin d → Fin d → Pt d → ℝ}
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
  have E := H.existHyp
  obtain ⟨u0, hu0, hweak0, huniq0, hrate0, hconv0⟩ := theorem1_weak_solution E
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr H.isBounded.measure_lt_top.ne
  have hΩm : MeasurableSet Ω := H.isOpen.measurableSet
  have hKc : IsCompact (closure Ω) := H.isBounded.isCompact_closure
  have hu0int : IntegrableOn u0 Ω := hu0.integrable (ENNReal.one_le_ofReal.mpr H.conj.lt.le)
  have hI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀ := Ioo_mem_nhdsGT H.ε₀_pos
  -- Step A: convergence in `L¹(Ω)`
  have hL1 : Tendsto (fun ε => ∫ x in Ω, |uε ε x - u0 x|) (𝓝[>] 0) (𝓝 0) := by
    have hbt : Tendsto (fun ε => (volume Ω).toReal ^ (1 / q) * lpNorm Ω p (uε ε - u0))
        (𝓝[>] 0) (𝓝 0) := by
      have := hconv0.const_mul ((volume Ω).toReal ^ (1 / q))
      simpa only [mul_zero] using this
    refine squeeze_zero' (Eventually.of_forall fun ε =>
      setIntegral_nonneg_of_ae (ae_of_all _ fun _ => abs_nonneg _)) ?_ hbt
    filter_upwards [hI] with ε hε
    exact integral_abs_le_lpNorm H.isBounded H.conj ((E.uε_memLp ε hε).sub hu0)
  -- Step B: the family is uniformly Cauchy on compact subsets of `Ω`
  have hcauchy : ∀ Kc : Set (Pt d), IsCompact Kc → Kc ⊆ Ω → ∀ η > 0, ∃ S ∈ 𝓝[>] (0 : ℝ),
      ∀ ε ∈ S, ∀ ε' ∈ S, ∀ x ∈ Kc, |uε ε x - uε ε' x| < η := by
    intro Kc hKcc hKΩ η hη
    obtain ⟨C, r0, hr0, hsub, hHolEv⟩ := hHol Kc hKcc hKΩ
    obtain ⟨δ, hδ, hsup⟩ := sup_lt_of_holder_of_L1 (C := C) hr0 hα hsub hη
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ x in Ω, |uε ε x - u0 x| < δ / 2 :=
      (tendsto_order.1 hL1).2 _ (by positivity)
    refine ⟨{ε | ε ∈ Ioo 0 ε₀ ∧ (∀ x ∈ cthickening r0 Kc, ∀ y ∈ cthickening r0 Kc,
      |uε ε x - uε ε y| ≤ C * dist x y ^ α) ∧ ∫ x in Ω, |uε ε x - u0 x| < δ / 2},
      hI.and (hHolEv.and h1), ?_⟩
    rintro ε ⟨hε, hHε, hLε⟩ ε' ⟨hε', hHε', hLε'⟩ x hx
    have i1 : IntegrableOn (fun x => |uε ε x - u0 x|) Ω := ((E.uε_int hε).sub hu0int).abs
    have i2 : IntegrableOn (fun x => |uε ε' x - u0 x|) Ω := ((E.uε_int hε').sub hu0int).abs
    have hint : IntegrableOn (fun x => uε ε x - uε ε' x) Ω :=
      (E.uε_int hε).sub (E.uε_int hε')
    have htri : ∫ x in Ω, |uε ε x - uε ε' x|
        ≤ (∫ x in Ω, |uε ε x - u0 x|) + ∫ x in Ω, |uε ε' x - u0 x| := by
      rw [← integral_add i1 i2]
      refine integral_mono hint.abs (i1.add i2) fun x => ?_
      have := abs_sub_le (uε ε x) (u0 x) (uε ε' x)
      rw [abs_sub_comm (u0 x) (uε ε' x)] at this
      exact this
    exact hsup (uε ε) (uε ε') hint hHε hHε' (by linarith) x hx
  -- Step C: the pointwise limit
  have hpt : ∀ x ∈ Ω, ∃ y, Tendsto (fun ε => uε ε x) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    intro x hx
    have hc : Cauchy (map (fun ε => uε ε x) (𝓝[>] (0 : ℝ))) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun η hη => ?_⟩
      obtain ⟨S, hS, hSc⟩ :=
        hcauchy {x} isCompact_singleton (singleton_subset_iff.mpr hx) η hη
      refine ⟨(fun ε => uε ε x) '' S, image_mem_map hS, ?_⟩
      rintro _ ⟨ε, hε, rfl⟩ _ ⟨ε', hε', rfl⟩
      rw [Real.dist_eq]
      exact hSc ε hε ε' hε' x (mem_singleton x)
    exact CompleteSpace.complete hc
  choose! u hu using hpt
  -- Step D: uniform convergence on compact subsets
  have hunif : ∀ Kc : Set (Pt d), IsCompact Kc → Kc ⊆ Ω → ∀ η > 0,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Kc, |uε ε x - u x| < η := by
    intro Kc hKcc hKΩ η hη
    obtain ⟨S, hS, hSc⟩ := hcauchy Kc hKcc hKΩ (η / 2) (by positivity)
    filter_upwards [hS] with ε hε x hx
    have hlim : Tendsto (fun ε' => |uε ε x - uε ε' x|) (𝓝[>] (0 : ℝ))
        (𝓝 |uε ε x - u x|) := (tendsto_const_nhds.sub (hu x (hKΩ hx))).abs
    have hle : |uε ε x - u x| ≤ η / 2 :=
      le_of_tendsto hlim (Filter.eventually_of_mem hS fun ε' hε' =>
        (hSc ε hε ε' hε' x hx).le)
    linarith
  -- Step E: the limit is continuous in `Ω`
  have hucont : ContinuousOn u Ω := by
    intro x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp H.isOpen x hx
    have hsubB : closedBall x (ρ / 2) ⊆ Ω :=
      (closedBall_subset_ball (by linarith)).trans hball
    have hTU : TendstoUniformlyOn uε u (𝓝[>] (0 : ℝ)) (closedBall x (ρ / 2)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro η hη
      filter_upwards [hunif _ (isCompact_closedBall x (ρ / 2)) hsubB η hη] with ε hε y hy
      rw [Real.dist_eq, abs_sub_comm]
      exact hε y hy
    have hc : ContinuousOn u (closedBall x (ρ / 2)) :=
      hTU.continuousOn
        (hI.mono fun ε hε => (H.uε_smooth ε hε).continuous.continuousOn).frequently
    exact (hc.continuousAt (closedBall_mem_nhds x (by positivity))).continuousWithinAt
  -- Step F: the limit agrees almost everywhere with the `L^p` limit
  have hae : ∀ᵐ x ∂(volume.restrict Ω), u x = u0 x := by
    have hloc : LocallyIntegrableOn (fun x => u x - u0 x) Ω volume := fun x hx =>
      ((hucont.locallyIntegrableOn hΩm) x hx).sub
        ((IntegrableOn.locallyIntegrableOn hu0int) x hx)
    have key := H.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      (fun g hg hgc hgU => by
        have hsupp : ∀ x, x ∉ Ω → g x • (u x - u0 x) = 0 := by
          intro x hx
          have : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hgU h))
          simp [this]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
        by_cases hF : IntegrableOn (fun x => g x • (u x - u0 x)) Ω
        swap
        · exact integral_undef hF
        obtain ⟨Mg, hMg⟩ := hg.continuous.bounded_above_of_compact_support hgc
        have hMg0 : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0)
        have hV0 : 0 ≤ (volume Ω).toReal := ENNReal.toReal_nonneg
        refine abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))
        apply le_of_forall_pos_le_add
        intro ε0 hε0
        have hden : 0 < Mg * (volume Ω).toReal + Mg + 1 := by positivity
        obtain ⟨η, hη, hηeq⟩ : ∃ η : ℝ, 0 < η ∧
            η * (Mg * (volume Ω).toReal + Mg + 1) = ε0 :=
          ⟨ε0 / (Mg * (volume Ω).toReal + Mg + 1), div_pos hε0 hden, by field_simp⟩
        obtain ⟨ε, ⟨hε, hεK⟩, hεL⟩ := ((hI.and
          (hunif (tsupport g) hgc.isCompact hgU η hη)).and
          ((tendsto_order.1 hL1).2 η hη)).exists
        have idiff : IntegrableOn (fun x => uε ε x - u0 x) Ω := (E.uε_int hε).sub hu0int
        have iJ : IntegrableOn (fun x => (uε ε x - u0 x) * g x) Ω :=
          idiff.mul_continuousOn_of_subset hg.continuous.continuousOn hΩm hKc subset_closure
        have iabs : IntegrableOn (fun x => |uε ε x - u0 x|) Ω :=
          ((E.uε_int hε).sub hu0int).abs
        have e1 : (∫ x in Ω, g x • (u x - u0 x)) - ∫ x in Ω, (uε ε x - u0 x) * g x
            = ∫ x in Ω, (g x • (u x - u0 x) - (uε ε x - u0 x) * g x) :=
          (integral_sub hF iJ).symm
        have hb1 : |∫ x in Ω, (g x • (u x - u0 x) - (uε ε x - u0 x) * g x)|
            ≤ Mg * η * (volume Ω).toReal := by
          have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ω)
            (f := fun x => g x • (u x - u0 x) - (uε ε x - u0 x) * g x) (C := Mg * η)
            H.isBounded.measure_lt_top (fun x hx => by
              show ‖g x • (u x - u0 x) - (uε ε x - u0 x) * g x‖ ≤ Mg * η
              have e : g x • (u x - u0 x) - (uε ε x - u0 x) * g x
                  = g x * (u x - uε ε x) := by
                simp only [smul_eq_mul]; ring
              rw [Real.norm_eq_abs, e, abs_mul]
              by_cases hxK : x ∈ tsupport g
              · have h1 : |g x| ≤ Mg := by
                  have := hMg x
                  rwa [Real.norm_eq_abs] at this
                have h2 : |u x - uε ε x| ≤ η := by
                  rw [abs_sub_comm]; exact (hεK x hxK).le
                exact mul_le_mul h1 h2 (abs_nonneg _) hMg0
              · have h0 : g x = 0 := image_eq_zero_of_notMem_tsupport hxK
                rw [h0, abs_zero, zero_mul]
                exact mul_nonneg hMg0 hη.le)
          rw [Real.norm_eq_abs, Measure.real] at hb
          exact hb
        have hb2 : |∫ x in Ω, (uε ε x - u0 x) * g x| ≤ Mg * η := by
          calc |∫ x in Ω, (uε ε x - u0 x) * g x| ≤ ∫ x in Ω, |uε ε x - u0 x| * Mg := by
                rw [← Real.norm_eq_abs]
                refine norm_integral_le_of_norm_le (iabs.mul_const Mg) (ae_of_all _ fun x => ?_)
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (by have := hMg x; rwa [Real.norm_eq_abs] at this) (abs_nonneg _)
            _ = (∫ x in Ω, |uε ε x - u0 x|) * Mg := integral_mul_const _ _
            _ ≤ η * Mg := mul_le_mul_of_nonneg_right hεL.le hMg0
            _ = Mg * η := by ring
        have t : |∫ x in Ω, g x • (u x - u0 x)|
            ≤ |(∫ x in Ω, g x • (u x - u0 x)) - ∫ x in Ω, (uε ε x - u0 x) * g x|
              + |∫ x in Ω, (uε ε x - u0 x) * g x| := by
          have := abs_add_le ((∫ x in Ω, g x • (u x - u0 x))
            - ∫ x in Ω, (uε ε x - u0 x) * g x) (∫ x in Ω, (uε ε x - u0 x) * g x)
          rwa [sub_add_cancel] at this
        rw [e1] at t
        nlinarith [t, hb1, hb2, hηeq, hη.le, hMg0, hV0])
    rw [ae_restrict_iff' hΩm]
    filter_upwards [key] with x hx hxΩ
    exact sub_eq_zero.mp (hx hxΩ)
  -- conclusion
  have hae' : u =ᵐ[volume.restrict Ω] u0 := hae
  have humem : MemLp u (ENNReal.ofReal p) (volume.restrict Ω) := hu0.ae_eq hae'.symm
  have huweak : IsWeakSolutionD Ω a f B u := fun φ hφ2 hφ0 => by
    rw [← hweak0 φ hφ2 hφ0]
    exact integral_congr_ae (hae'.mono fun x hx => by simp only [hx])
  have hlp : ∀ ε, lpNorm Ω p (uε ε - u) = lpNorm Ω p (uε ε - u0) := fun ε => by
    unfold lpNorm
    congr 1
    exact integral_congr_ae (hae'.mono fun x hx => by simp only [Pi.sub_apply, hx])
  exact ⟨u, hucont, humem, huweak,
    fun v hv hvw => Filter.EventuallyEq.trans (huniq0 v hv hvw) hae'.symm,
    fun ε hε => by rw [hlp]; exact hrate0 ε hε, hunif⟩

/-- **Theorem 2 in the paper's form.** With `Aε = H ε^α` and `δg = Gε + Aε ‖g‖_∞`, the rate
`R(ε)` is bounded by `C (‖f^ε - f‖_{L¹} + ‖g^ε - g‖_∞ + ε^α (K + ‖g‖_∞))`, which is (6). -/
theorem rate_le_paper {Ω : Set (Pt d)} {f : Pt d → ℝ} {fε : ℝ → Pt d → ℝ}
    {Aε δg Gε : ℝ → ℝ} {K CW H Gn α ε : ℝ} (hCW : 0 ≤ CW) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hGn : 0 ≤ Gn) (hGε : 0 ≤ Gε ε) (hε : 0 < ε)
    (hA : Aε ε = H * ε ^ α) (hδ : δg ε = Gε ε + Aε ε * Gn) :
    rate Ω f fε Aε δg K CW ε
      ≤ CW * (1 + (Fintype.card (Fin d) : ℝ) ^ 2 * H + H)
        * ((∫ x in Ω, |fε ε x - f x|) + Gε ε + ε ^ α * (K + Gn)) := by
  unfold rate
  rw [hδ, hA]
  have he : 0 ≤ ε ^ α := Real.rpow_nonneg hε.le _
  have hI : 0 ≤ ∫ x in Ω, |fε ε x - f x| := integral_nonneg fun _ => abs_nonneg _
  have hn : 0 ≤ (Fintype.card (Fin d) : ℝ) ^ 2 := sq_nonneg _
  set e := ε ^ α with he_def
  set I := ∫ x in Ω, |fε ε x - f x| with hI_def
  set n := (Fintype.card (Fin d) : ℝ) ^ 2 with hn_def
  have key : CW * (1 + n * H + H) * (I + Gε ε + e * (K + Gn))
      - CW * (n * (H * e) * K + I + (Gε ε + H * e * Gn))
      = CW * ((n * H + H) * (I + Gε ε) + e * (K + Gn) + n * H * e * Gn + H * e * K) := by
    ring
  have hpos : 0 ≤ CW * ((n * H + H) * (I + Gε ε) + e * (K + Gn) + n * H * e * Gn + H * e * K) := by
    positivity
  linarith

/-! ### D. Lemma 3 with the `L¹` norm of the source -/

/-- **Lemma 3 (revised).** `‖u^ε‖_{L^p(Ω)} ≤ |Ω|^{1/p} ‖g‖_∞ + C₀ ‖f‖_{L¹(Ω)}`: as `lemma3`, with
the bound `‖f^ε‖_{L¹(Ω)} ≤ F₁` in place of a sup bound. -/
theorem lemma3_L1 {Ω : Set (Pt d)} (hΩo : IsOpen Ω) (hΩb : IsBounded Ω) {p q : ℝ}
    (hpq : p.HolderConjugate q) {aε : Fin d → Fin d → Pt d → ℝ} {fε u0 u1 : Pt d → ℝ}
    {F1 G C0 : ℝ} (hfε : IntegrableOn fε Ω) (hF1 : ∫ x in Ω, |fε x| ≤ F1)
    (hG : 0 ≤ G) (hu0 : ∀ x ∈ Ω, |u0 x| ≤ G)
    (hu0m : AEStronglyMeasurable u0 (volume.restrict Ω))
    (hu1 : MemLp u1 (ENNReal.ofReal p) (volume.restrict Ω))
    (hweak1 : ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
      ∫ x in Ω, u1 x * Aop aε φ x = ∫ x in Ω, fε x * φ x)
    (hC0 : 0 ≤ C0)
    (hdirect : ∀ ψ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      ∃ φ : Pt d → ℝ, ContDiff ℝ 2 φ ∧ (∀ x ∈ frontier Ω, φ x = 0) ∧
        (∀ x ∈ Ω, Aop aε φ x = ψ x) ∧ ∀ x ∈ Ω, |φ x| ≤ C0 * lpNorm Ω q ψ) :
    lpNorm Ω p (u0 + u1) ≤ G * (volume Ω).toReal ^ (1 / p) + C0 * F1 := by
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hp1 : 1 < p := hpq.lt
  have hp0 : 0 < p := by linarith
  have hF10 : 0 ≤ F1 := le_trans (integral_nonneg fun _ => abs_nonneg _) hF1
  have hu0mem : MemLp u0 (ENNReal.ofReal p) (volume.restrict Ω) :=
    MemLp.of_bound hu0m G (ae_restrict_of_forall_mem hΩm fun x hx => by
      rw [Real.norm_eq_abs]; exact hu0 x hx)
  have h0 : lpNorm Ω p u0 ≤ G * (volume Ω).toReal ^ (1 / p) :=
    lpNorm_le_of_bound hp0 hΩm hΩb hG hu0 hu0m
  have h1 : lpNorm Ω p u1 ≤ C0 * F1 := by
    apply lpNorm_le_of_dual hΩo hΩb hpq hu1 (mul_nonneg hC0 hF10)
    intro ψ hψ
    obtain ⟨φ, hφ2, hφ0, hφeq, hφsup⟩ := hdirect ψ hψ
    have e : ∫ x in Ω, u1 x * ψ x = ∫ x in Ω, fε x * φ x := by
      rw [← hweak1 φ hφ2 hφ0]
      exact setIntegral_congr_fun hΩm fun x hx => by simp only [hφeq x hx]
    rw [e]
    have hN : 0 ≤ C0 * lpNorm Ω q ψ := mul_nonneg hC0 (lpNorm_nonneg _ _ _)
    calc |∫ x in Ω, fε x * φ x| ≤ ∫ x in Ω, |fε x| * (C0 * lpNorm Ω q ψ) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hfε.abs.mul_const _) ?_
          filter_upwards [ae_restrict_mem hΩm] with x hx
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hφsup x hx) (abs_nonneg _)
      _ = (∫ x in Ω, |fε x|) * (C0 * lpNorm Ω q ψ) := integral_mul_const _ _
      _ ≤ F1 * (C0 * lpNorm Ω q ψ) := mul_le_mul_of_nonneg_right hF1 hN
      _ = C0 * F1 * lpNorm Ω q ψ := by ring
  calc lpNorm Ω p (u0 + u1) ≤ lpNorm Ω p u0 + lpNorm Ω p u1 := lpNorm_add_le hp1.le hu0mem hu1
    _ ≤ _ := add_le_add h0 h1

/-! ### E. Theorem 3 with an integrable source and the rate `h^α` -/

/-- `N ≥ 0`, and `ψ` is bounded by `N` and `α`-Hölder with constant `N` on `Ω̄`
(so `‖ψ‖_{C^α(Ω̄)} ≤ 2N`, in the sup metric of `ℝ^d`). -/
def HolderBound (Ω : Set (Pt d)) (α N : ℝ) (ψ : Pt d → ℝ) : Prop :=
  0 ≤ N ∧ (∀ x ∈ closure Ω, |ψ x| ≤ N) ∧
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |ψ x - ψ y| ≤ N * dist x y ^ α

/-- **Schauder theory for the direct problem** (Gilbarg–Trudinger Thms 3.7, 6.6, 6.14 and the
extension Lemma 6.37): for `ψ ∈ C^α(Ω̄)` there is `φ ∈ C²(ℝ^d)` with `a_{ij} ∂²_{ij} φ = ψ` in `Ω`,
`φ = 0` on `∂Ω`, `|Dφ| ≤ C_* ‖ψ‖_{C^α}` and `[D²φ]_{C^α(Ω)} ≤ C_* ‖ψ‖_{C^α}`. -/
def SchauderEstimate (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (α Cs : ℝ) : Prop :=
  ∀ (ψ : Pt d → ℝ) (N : ℝ), HolderBound Ω α N ψ →
    ∃ φ : Pt d → ℝ, ContDiff ℝ 2 φ ∧ (∀ x ∈ frontier Ω, φ x = 0) ∧
      (∀ x ∈ Ω, Aop a φ x = ψ x) ∧
      (∀ x ∈ Ω, ‖fderiv ℝ φ x‖ ≤ Cs * N) ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ ≤ Cs * N * dist x y ^ α

/-- `‖f_h‖_{ℓ¹_h} ≤ ‖f‖_{L¹(Ω)}`: the cells are pairwise disjoint. -/
theorem sum_abs_cellAvg_le_L1 {Ω : Set (Pt d)} (hΩo : IsOpen Ω)
    {f : Pt d → ℝ} (hf : IntegrableOn f Ω) {h : ℝ} (hh : 0 < h) :
    h ^ d * ∑ k ∈ intF Ω h, |cellAvg Ω f h k| ≤ ∫ x in Ω, |f x| := by
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hd0 : 0 < h ^ d := by positivity
  have hgint : Integrable (fun z => |Ω.indicator f z|) := (hf.integrable_indicator hΩm).abs
  have hk : ∀ k ∈ intF Ω h, h ^ d * |cellAvg Ω f h k|
      ≤ ∫ z, (cell h k).indicator (fun z => |Ω.indicator f z|) z := by
    intro k _
    unfold cellAvg
    rw [integral_indicator (measurableSet_cell h k), abs_div, abs_of_pos hd0]
    have e : h ^ d * (|∫ z in cell h k, Ω.indicator f z| / h ^ d)
        = |∫ z in cell h k, Ω.indicator f z| := by field_simp
    rw [e]
    exact abs_integral_le_integral_abs
  have hpt : ∀ z : Pt d, ∑ k ∈ intF Ω h, (cell h k).indicator (fun z => |Ω.indicator f z|) z
      ≤ |Ω.indicator f z| := by
    intro z
    have hcell : ∀ k, (cell h k).indicator (fun z => |Ω.indicator f z|) z
        = if k = nodeOf h z then |Ω.indicator f z| else 0 := by
      intro k
      by_cases hkz : k = nodeOf h z
      · rw [if_pos hkz, Set.indicator_of_mem ((mem_cell_iff hh z k).mpr hkz)]
      · rw [if_neg hkz,
          Set.indicator_of_notMem (fun hz => hkz ((mem_cell_iff hh z k).mp hz))]
    simp only [hcell, Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  have hlast : ∫ z, |Ω.indicator f z| = ∫ x in Ω, |f x| := by
    rw [← integral_indicator hΩm]
    congr 1
    funext z
    by_cases hz : z ∈ Ω
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, abs_zero]
  calc h ^ d * ∑ k ∈ intF Ω h, |cellAvg Ω f h k|
      = ∑ k ∈ intF Ω h, h ^ d * |cellAvg Ω f h k| := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ intF Ω h, ∫ z, (cell h k).indicator (fun z => |Ω.indicator f z|) z :=
        Finset.sum_le_sum hk
    _ = ∫ z, ∑ k ∈ intF Ω h, (cell h k).indicator (fun z => |Ω.indicator f z|) z :=
        (integral_finsetSum _ fun k _ => hgint.indicator (measurableSet_cell h k)).symm
    _ ≤ ∫ z, |Ω.indicator f z| :=
        integral_mono (integrable_finsetSum _ fun k _ =>
          hgint.indicator (measurableSet_cell h k)) hgint hpt
    _ = ∫ x in Ω, |f x| := hlast

/-- **Lemma 4 (revised)**: `‖u_h‖_{ℓ¹_h} ≤ λ e^{M/λ} ‖f‖_{L¹(Ω)}`. -/
theorem adjoint_l1_bound_L1 {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) {i₀ : Fin d} {m M : ℝ}
    (hslab : ∀ x ∈ Ω, m ≤ x i₀ ∧ x i₀ ≤ m + M) {f : Pt d → ℝ} (hf : IntegrableOn f Ω)
    {h : ℝ} (hh : 0 < h) {u : GridFn d} (hu : IsAdjointSolution Ω a f h u) :
    h ^ d * ∑ k ∈ intF Ω h, |u k| ≤ stabConst lam 0 M * ∫ x in Ω, |f x| := by
  have HS := H.stabHyp hslab hh
  have hb := l1_bound HS (u := u) (f := cellAvg Ω f h) hu.2
  calc h ^ d * ∑ k ∈ intF Ω h, |u k|
      ≤ h ^ d * (stabConst lam 0 M * ∑ k ∈ intF Ω h, |cellAvg Ω f h k|) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = stabConst lam 0 M * (h ^ d * ∑ k ∈ intF Ω h, |cellAvg Ω f h k|) := by ring
    _ ≤ stabConst lam 0 M * ∫ x in Ω, |f x| :=
        mul_le_mul_of_nonneg_left (sum_abs_cellAvg_le_L1 H.isOpen hf hh)
          (stabConst_pos H.lam_pos le_rfl).le

/-- A `C¹` function vanishing on `∂Ω`, with gradient bounded by `L` in `Ω`, is bounded at
`z ∈ Ω` by `L` times the distance from `z` to any point outside `Ω`. -/
lemma abs_le_mul_dist_of_not_mem {Ω : Set (Pt d)} {φ : Pt d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ0 : ∀ x ∈ frontier Ω, φ x = 0) {L : ℝ} (hL : ∀ x ∈ Ω, ‖fderiv ℝ φ x‖ ≤ L)
    {z y : Pt d} (hz : z ∈ Ω) (hy : y ∉ Ω) : |φ z| ≤ L * dist z y := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL z hz)
  have hne : Ω ≠ Set.univ := fun h' => hy (h' ▸ Set.mem_univ y)
  obtain ⟨q, hq, hqd⟩ := exists_mem_frontier_infDist_compl_eq_dist hz hne
  have hry : dist z q ≤ dist z y := by
    rw [← hqd]; exact Metric.infDist_le_dist_of_mem hy
  have hcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hLcl : ∀ x ∈ closure Ω, ‖fderiv ℝ φ x‖ ≤ L := fun x hx =>
    closure_minimal (fun x hx => hL x hx) (isClosed_le hcont.norm continuous_const) hx
  have hball : ball z (dist z q) ⊆ Ω := by
    intro w hw
    by_contra hwΩ
    have h1 : Metric.infDist z Ωᶜ ≤ dist z w := Metric.infDist_le_dist_of_mem hwΩ
    rw [hqd] at h1
    rw [mem_ball, dist_comm w z] at hw
    linarith
  have hcb : closedBall z (dist z q) ⊆ closure Ω := by
    by_cases hr : dist z q = 0
    · intro w hw
      rw [mem_closedBall, hr] at hw
      have hwz : w = z := dist_le_zero.mp hw
      rw [hwz]; exact subset_closure hz
    · rw [← closure_ball z hr]
      exact closure_mono hball
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (C := L)
    (s := closedBall z (dist z q)) (x := z) (y := q)
    (fun y _ => (hφ.differentiable (by norm_num)) y)
    (fun y hy => hLcl y (hcb hy))
    (convex_closedBall _ _) (mem_closedBall_self dist_nonneg)
    (mem_closedBall.mpr (le_of_eq (dist_comm q z)))
  rw [hφ0 q hq, zero_sub, norm_neg, Real.norm_eq_abs] at hmvt
  calc |φ z| ≤ L * ‖q - z‖ := hmvt
    _ = L * dist z q := by rw [← dist_eq_norm, dist_comm]
    _ ≤ L * dist z y := mul_le_mul_of_nonneg_left hry hL0

/-- The source term of the adjoint scheme: if the piecewise-constant sampling of `φ` on the
cells of the interior nodes is within `E` of `φ` in `Ω`, then
`|h^d ∑ φ(x) f_h(x) - ∫_Ω f φ| ≤ E ‖f‖_{L¹(Ω)}`. -/
lemma source_bound {Ω : Set (Pt d)} (hΩo : IsOpen Ω) (hΩb : IsBounded Ω) {f : Pt d → ℝ}
    (hf : IntegrableOn f Ω) {φ : Pt d → ℝ} (hφ : Continuous φ) {h : ℝ} (hh : 0 < h) {E : ℝ}
    (hE : ∀ z ∈ Ω,
      |(if nodeOf h z ∈ intF Ω h then φ (pos h (nodeOf h z)) else 0) - φ z| ≤ E) :
    |h ^ d * ∑ k ∈ intF Ω h, φ (pos h k) * cellAvg Ω f h k - ∫ x in Ω, f x * φ x|
      ≤ E * ∫ x in Ω, |f x| := by
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hd0 : 0 < h ^ d := by positivity
  have hfi : Integrable (Ω.indicator f) := hf.integrable_indicator hΩm
  have hfφ : IntegrableOn (fun x => f x * φ x) Ω :=
    hf.mul_continuousOn_of_subset hφ.continuousOn hΩm hΩb.isCompact_closure subset_closure
  have hfφi : Integrable (Ω.indicator fun x => f x * φ x) := hfφ.integrable_indicator hΩm
  have hterm : ∀ k, Integrable
      ((cell h k).indicator fun z => φ (pos h k) * Ω.indicator f z) := fun k =>
    (hfi.const_mul _).indicator (measurableSet_cell h k)
  have e1 : h ^ d * ∑ k ∈ intF Ω h, φ (pos h k) * cellAvg Ω f h k
      = ∫ z, ∑ k ∈ intF Ω h,
          (cell h k).indicator (fun z => φ (pos h k) * Ω.indicator f z) z := by
    rw [integral_finsetSum _ fun k _ => hterm k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator (measurableSet_cell h k), integral_const_mul]
    unfold cellAvg
    field_simp
  have e2 : ∫ x in Ω, f x * φ x = ∫ z, Ω.indicator (fun x => f x * φ x) z :=
    (integral_indicator hΩm).symm
  have hsumint : Integrable fun z => ∑ k ∈ intF Ω h,
      (cell h k).indicator (fun z => φ (pos h k) * Ω.indicator f z) z :=
    integrable_finsetSum _ fun k _ => hterm k
  have hlast : ∫ z, |Ω.indicator f z| = ∫ x in Ω, |f x| := by
    rw [← integral_indicator hΩm]
    congr 1
    funext z
    by_cases hz : z ∈ Ω
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, abs_zero]
  rw [e1, e2, ← integral_sub hsumint hfφi]
  calc |∫ z, ((∑ k ∈ intF Ω h,
            (cell h k).indicator (fun z => φ (pos h k) * Ω.indicator f z) z)
          - Ω.indicator (fun x => f x * φ x) z)|
      ≤ ∫ z, E * |Ω.indicator f z| := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hfi.abs.const_mul E) (ae_of_all _ fun z => ?_)
        show ‖(∑ k ∈ intF Ω h,
            (cell h k).indicator (fun z => φ (pos h k) * Ω.indicator f z) z)
          - Ω.indicator (fun x => f x * φ x) z‖ ≤ E * |Ω.indicator f z|
        rw [Real.norm_eq_abs, sum_indicator_cell hh (intF Ω h)
          (fun k z => φ (pos h k) * Ω.indicator f z) z]
        by_cases hz : z ∈ Ω
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          have hEz := hE z hz
          by_cases hk : nodeOf h z ∈ intF Ω h
          · rw [if_pos hk] at hEz ⊢
            calc |φ (pos h (nodeOf h z)) * f z - f z * φ z|
                = |φ (pos h (nodeOf h z)) - φ z| * |f z| := by
                  rw [← abs_mul]; congr 1; ring
              _ ≤ E * |f z| := mul_le_mul_of_nonneg_right hEz (abs_nonneg _)
          · rw [if_neg hk] at hEz ⊢
            calc |0 - f z * φ z| = |0 - φ z| * |f z| := by
                  rw [← abs_mul]; congr 1; ring
              _ ≤ E * |f z| := mul_le_mul_of_nonneg_right hEz (abs_nonneg _)
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
          simp
    _ = E * ∫ z, |Ω.indicator f z| := integral_const_mul _ _
    _ = E * ∫ x in Ω, |f x| := by rw [hlast]

set_option maxHeartbeats 1600000 in
/-- **Theorem 3, the rate (7).** There is `C`, independent of `f`, `u`, `ψ` and `h`, such that
`|h^d ∑_{N_h} u_h ψ - ∫_Ω u ψ| ≤ C h^α ‖f‖_{L¹(Ω)} ‖ψ‖_{C^α(Ω̄)}` for `0 < h ≤ 1`. -/
theorem theorem3_rate {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 0 < d) {α Cs : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hCs : 0 ≤ Cs) (hS : SchauderEstimate Ω a α Cs) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f u : Pt d → ℝ), IntegrableOn f Ω → IntegrableOn u Ω →
      IsWeakSolution Ω a f u → ∀ (ψ : Pt d → ℝ) (N : ℝ), HolderBound Ω α N ψ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ U : GridFn d, IsAdjointSolution Ω a f h U →
        |h ^ d * ∑ k ∈ nodesF Ω h, U k * ψ (pos h k) - ∫ x in Ω, u x * ψ x|
          ≤ C * h ^ α * (∫ x in Ω, |f x|) * N := by
  set i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨m, M, _, hslab⟩ := exists_slab H.isBounded i₀
  set K := stabConst lam 0 M with hKdef
  have hK0 : 0 < K := stabConst_pos H.lam_pos le_rfl
  refine ⟨Cs * (5 / 2 + 3 * (Fintype.card (Fin d) : ℝ) ^ 2 * |Lam| * K), by positivity, ?_⟩
  intro f u hf _ hweak ψ N hψ h hh hh1 U hUsol
  have hN0 : 0 ≤ N := hψ.1
  have hΩm : MeasurableSet Ω := H.isOpen.measurableSet
  set F1 := ∫ x in Ω, |f x| with hF1def
  have hF10 : 0 ≤ F1 := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨φ, hφ2, hφ0, hφeq, hφD, hφH⟩ := hS ψ N hψ
  set L := Cs * N with hLdef
  have hL0 : 0 ≤ L := mul_nonneg hCs hN0
  have hφ1 : ContDiff ℝ 1 φ := hφ2.of_le one_le_two
  have hl1 : h ^ d * ∑ k ∈ intF Ω h, |U k| ≤ K * F1 :=
    adjoint_l1_bound_L1 H hslab hf hh hUsol
  have hfl1 : h ^ d * ∑ k ∈ intF Ω h, |cellAvg Ω f h k| ≤ F1 :=
    sum_abs_cellAvg_le_L1 H.isOpen hf hh
  have hlimit : ∫ x in Ω, f x * φ x = ∫ x in Ω, u x * ψ x := by
    rw [← hweak φ hφ2 hφ0]
    refine setIntegral_congr_fun hΩm (fun x hx => ?_)
    show u x * ∑ i, ∑ j, a i j x * hess φ x i j = u x * ψ x
    rw [← hφeq x hx]
    rfl
  have hsumN : ∑ k ∈ nodesF Ω h, U k * ψ (pos h k)
      = ∑ k ∈ intF Ω h, U k * ψ (pos h k) := by
    symm
    apply Finset.sum_subset (intF_subset_nodesF Ω h)
    intro k _ hk
    rw [hUsol.1 k hk, zero_mul]
  -- boundary layer
  have hbl : ∀ k ∈ nodesF Ω h, k ∉ intF Ω h → |φ (pos h k)| ≤ L * h := by
    intro k hkN hkI
    have hx : pos h k ∈ Ω := (mem_nodesF H.isBounded hh).mp hkN
    rw [mem_intF H.isBounded hh] at hkI
    simp only [intSet, Set.mem_setOf_eq, not_forall, exists_prop] at hkI
    obtain ⟨y, hy, hyΩ⟩ := hkI
    calc |φ (pos h k)| ≤ L * dist (pos h k) y :=
          abs_le_mul_dist_of_not_mem hφ1 hφ0 hφD hx hyΩ
      _ ≤ L * h := by
          refine mul_le_mul_of_nonneg_left ?_ hL0
          rw [dist_pi_le_iff hh.le]
          intro i
          rw [Real.dist_eq, abs_sub_comm]
          exact hy i
  -- sampling error of `φ`
  have hE : ∀ z ∈ Ω,
      |(if nodeOf h z ∈ intF Ω h then φ (pos h (nodeOf h z)) else 0) - φ z|
        ≤ L * (3 / 2 * h) := by
    intro z hz
    have hzd : dist z (pos h (nodeOf h z)) ≤ h / 2 := by
      rw [dist_comm]; exact dist_pos_nodeOf_le hh z
    by_cases hk : nodeOf h z ∈ intF Ω h
    · rw [if_pos hk]
      have hsub : closedBall (pos h (nodeOf h z)) (h / 2) ⊆ Ω := fun y hy =>
        mem_of_intF H.isBounded hh hk (fun i => by
          have hyi := (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ h / 2)).mp
            (mem_closedBall.mp hy) i
          rw [Real.dist_eq] at hyi
          linarith)
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (C := L)
        (s := closedBall (pos h (nodeOf h z)) (h / 2)) (x := z) (y := pos h (nodeOf h z))
        (fun y _ => (hφ1.differentiable (by norm_num)) y) (fun y hy => hφD y (hsub hy))
        (convex_closedBall _ _) (mem_closedBall.mpr hzd)
        (mem_closedBall_self (by positivity))
      rw [Real.norm_eq_abs] at hmvt
      calc |φ (pos h (nodeOf h z)) - φ z| ≤ L * ‖pos h (nodeOf h z) - z‖ := hmvt
        _ ≤ L * (3 / 2 * h) := by
            refine mul_le_mul_of_nonneg_left ?_ hL0
            rw [← dist_eq_norm, dist_comm]
            linarith
    · rw [if_neg hk, zero_sub, abs_neg]
      rw [mem_intF H.isBounded hh] at hk
      simp only [intSet, Set.mem_setOf_eq, not_forall, exists_prop] at hk
      obtain ⟨y, hy, hyΩ⟩ := hk
      have hd1 : dist (pos h (nodeOf h z)) y ≤ h := by
        rw [dist_pi_le_iff hh.le]
        intro i
        rw [Real.dist_eq, abs_sub_comm]
        exact hy i
      have hd2 : dist z y ≤ 3 / 2 * h := by
        have := dist_triangle z (pos h (nodeOf h z)) y
        linarith
      calc |φ z| ≤ L * dist z y := abs_le_mul_dist_of_not_mem hφ1 hφ0 hφD hz hyΩ
        _ ≤ L * (3 / 2 * h) := mul_le_mul_of_nonneg_left hd2 hL0
  have hsrc : |h ^ d * ∑ k ∈ intF Ω h, φ (pos h k) * cellAvg Ω f h k - ∫ x in Ω, f x * φ x|
      ≤ L * (3 / 2 * h) * F1 := source_bound H.isOpen H.isBounded hf hφ2.continuous hh hE
  -- the grid, duality and the corrector, as in the proof of `theorem3_smooth`
  set G := gridOf Ω H.isBounded h hh with hG
  have HS : StabHyp G (C0 a) h lam 0 m M i₀ := H.stabHyp hslab hh
  set φhat : GridFn d := fun k => if k ∈ intF Ω h then φ (pos h k) else 0 with hφhat
  set ρ : GridFn d := φhat - restrict φ h with hρ
  have hφhatB : ∀ k ∈ G.N, k ∉ G.I → φhat k = 0 := fun k _ hk => by
    simp only [hφhat, hG, gridOf_I] at hk ⊢; simp [hk]
  have hdual := duality G (C0 a) h hφhatB U
  have hLstar : ∀ y ∈ G.I, Lstar G (C0 a) h U y = cellAvg Ω f h y := hUsol.2
  have hA : ∑ k ∈ intF Ω h, Lh (C0 a) h φhat k * U k
      = ∑ k ∈ intF Ω h, φ (pos h k) * cellAvg Ω f h k := by
    rw [show intF Ω h = G.I from rfl, hdual]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hLstar y hy]
    simp only [hφhat, show y ∈ intF Ω h from hy, if_true]
  obtain ⟨ζ, hζI, hζB⟩ := exists_solution HS (fun k => Lh (C0 a) h ρ k) 0
  have hζdual := duality G (C0 a) h (φ := ζ) (fun k hk hkI => hζB k hk hkI) U
  have hB : ∑ k ∈ intF Ω h, Lh (C0 a) h ρ k * U k
      = ∑ k ∈ intF Ω h, ζ k * cellAvg Ω f h k := by
    calc ∑ k ∈ intF Ω h, Lh (C0 a) h ρ k * U k
        = ∑ k ∈ G.I, Lh (C0 a) h ζ k * U k :=
          Finset.sum_congr rfl fun k hk => by rw [hζI k hk]
      _ = ∑ m ∈ G.I, ζ m * Lstar G (C0 a) h U m := hζdual
      _ = ∑ k ∈ intF Ω h, ζ k * cellAvg Ω f h k :=
          Finset.sum_congr rfl fun y hy => by rw [hLstar y hy]
  have hζbd : ∀ k ∈ intF Ω h, |ζ k| ≤ L * h := by
    intro k hk
    have hst := stability HS (v := ζ - ρ) (Fb := 0) (Gb := L * h) le_rfl (by positivity)
      (fun k' hk' => by simp [Lh_sub, hζI k' hk'])
      (fun k' hk' hk'I => by
        have h1 := hζB k' hk' hk'I
        have h2 := hφhatB k' hk' hk'I
        simp only [Pi.sub_apply, hρ, h1, h2, Pi.zero_apply, restrict, sub_zero, zero_sub,
          neg_neg, abs_neg]
        exact hbl k' hk' hk'I)
      k (G.I_sub hk)
    have hρk : ρ k = 0 := by
      simp only [hρ, Pi.sub_apply, hφhat, restrict, show k ∈ intF Ω h from hk, if_true, sub_self]
    simp only [Pi.sub_apply, hρk, sub_zero, mul_zero, add_zero] at hst
    exact hst
  -- consistency with the Hölder modulus of `D²φ`
  have hconsk : ∀ k ∈ intF Ω h, |Lh (C0 a) h (restrict φ h) k - ψ (pos h k)|
      ≤ (Fintype.card (Fin d) : ℝ) ^ 2 * |Lam| * (3 * (L * h ^ α)) := by
    intro k hk
    have hx : pos h k ∈ Ω := intSet_pos_mem hh.le ((mem_intF H.isBounded hh).mp hk)
    have hloc : ∀ y, dist y (pos h k) ≤ h →
        ‖fderiv ℝ (fderiv ℝ φ) y - fderiv ℝ (fderiv ℝ φ) (pos h k)‖ ≤ L * h ^ α := by
      intro y hy
      have hyΩ : y ∈ Ω := mem_of_intF H.isBounded hh hk (fun i => by
        have hyi := (dist_pi_le_iff hh.le).mp hy i
        rwa [Real.dist_eq] at hyi)
      calc ‖fderiv ℝ (fderiv ℝ φ) y - fderiv ℝ (fderiv ℝ φ) (pos h k)‖
          ≤ L * dist y (pos h k) ^ α := hφH y hyΩ (pos h k) hx
        _ ≤ L * h ^ α :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hy hα.le) hL0
    rw [← hφeq _ hx, Lh_C0]
    unfold Aop
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (∑ j, a i j (pos h k) * D2 (a i j (pos h k)) h (restrict φ h) k i j
            - ∑ j, a i j (pos h k) * hess φ (pos h k) i j)|
        = |∑ i, ∑ j, a i j (pos h k) *
            (D2 (a i j (pos h k)) h (restrict φ h) k i j - hess φ (pos h k) i j)| := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, |Lam| * (3 * (L * h ^ α)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul ((H.abs_le hx i j).trans (le_abs_self Lam))
            (D2_restrict_error hφ2 hh hloc _ i j) (abs_nonneg _) (abs_nonneg _)
      _ = (Fintype.card (Fin d) : ℝ) ^ 2 * |Lam| * (3 * (L * h ^ α)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hlin : ∀ k, Lh (C0 a) h (restrict φ h) k = Lh (C0 a) h φhat k - Lh (C0 a) h ρ k := by
    intro k; rw [hρ, Lh_sub]; ring
  have hdecomp : ∑ k ∈ intF Ω h, U k * ψ (pos h k)
      = ∑ k ∈ intF Ω h, φ (pos h k) * cellAvg Ω f h k
        - ∑ k ∈ intF Ω h, ζ k * cellAvg Ω f h k
        + ∑ k ∈ intF Ω h, (ψ (pos h k) - Lh (C0 a) h (restrict φ h) k) * U k := by
    rw [← hA, ← hB, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hlin]; ring
  have hT : |h ^ d * ∑ k ∈ intF Ω h, ζ k * cellAvg Ω f h k| ≤ L * h * F1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h ^ d)]
    calc h ^ d * |∑ k ∈ intF Ω h, ζ k * cellAvg Ω f h k|
        ≤ h ^ d * ∑ k ∈ intF Ω h, L * h * |cellAvg Ω f h k| := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hζbd k hk) (abs_nonneg _)
      _ = L * h * (h ^ d * ∑ k ∈ intF Ω h, |cellAvg Ω f h k|) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ L * h * F1 := mul_le_mul_of_nonneg_left hfl1 (mul_nonneg hL0 hh.le)
  have hc0 : 0 ≤ (Fintype.card (Fin d) : ℝ) ^ 2 * |Lam| * (3 * (L * h ^ α)) := by positivity
  have hC : |h ^ d * ∑ k ∈ intF Ω h, (ψ (pos h k) - Lh (C0 a) h (restrict φ h) k) * U k|
      ≤ (Fintype.card (Fin d) : ℝ) ^ 2 * |Lam| * (3 * (L * h ^ α)) * (K * F1) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h ^ d)]
    calc h ^ d * |∑ k ∈ intF Ω h, (ψ (pos h k) - Lh (C0 a) h (restrict φ h) k) * U k|
        ≤ h ^ d * ∑ k ∈ intF Ω h,
            (Fintype.card (Fin d) : ℝ) ^ 2 * |Lam| * (3 * (L * h ^ α)) * |U k| := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hconsk k hk) (abs_nonneg _)
      _ = (Fintype.card (Fin d) : ℝ) ^ 2 * |Lam| * (3 * (L * h ^ α))
            * (h ^ d * ∑ k ∈ intF Ω h, |U k|) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (Fintype.card (Fin d) : ℝ) ^ 2 * |Lam| * (3 * (L * h ^ α)) * (K * F1) :=
          mul_le_mul_of_nonneg_left hl1 hc0
  -- conclusion
  have hhα : h ≤ h ^ α := by
    have := Real.rpow_le_rpow_of_exponent_ge hh hh1 hα1
    rwa [Real.rpow_one] at this
  rw [hsumN, ← hlimit, hdecomp, mul_add, mul_sub]
  set A := h ^ d * ∑ k ∈ intF Ω h, φ (pos h k) * cellAvg Ω f h k with hAdef
  set T := h ^ d * ∑ k ∈ intF Ω h, ζ k * cellAvg Ω f h k with hTdef
  set Cc := h ^ d * ∑ k ∈ intF Ω h, (ψ (pos h k) - Lh (C0 a) h (restrict φ h) k) * U k
    with hCcdef
  set Lint := ∫ x in Ω, f x * φ x with hLintdef
  have e : A - T + Cc - Lint = ((A - Lint) + -T) + Cc := by ring
  rw [e]
  have tri : |((A - Lint) + -T) + Cc| ≤ |A - Lint| + |T| + |Cc| := by
    calc |((A - Lint) + -T) + Cc| ≤ |(A - Lint) + -T| + |Cc| := abs_add_le _ _
      _ ≤ |A - Lint| + |-T| + |Cc| := by gcongr; exact abs_add_le _ _
      _ = |A - Lint| + |T| + |Cc| := by rw [abs_neg]
  have hP : 0 ≤ L * F1 := mul_nonneg hL0 hF10
  have h2 : (L * F1) * (5 / 2 * h) ≤ (L * F1) * (5 / 2 * h ^ α) :=
    mul_le_mul_of_nonneg_left (by linarith) hP
  have e3 : Cs * (5 / 2 + 3 * (Fintype.card (Fin d) : ℝ) ^ 2 * |Lam| * K) * h ^ α * F1 * N
      = (L * F1) * (5 / 2 * h ^ α)
        + (Fintype.card (Fin d) : ℝ) ^ 2 * |Lam| * (3 * (L * h ^ α)) * (K * F1) := by
    rw [hLdef]; ring
  rw [e3]
  linarith [tri, hsrc, hT, hC, h2]

/-- A `C¹` function is bounded and `α`-Hölder (`0 < α ≤ 1`) on the closure of a bounded set. -/
lemma exists_holderBound {Ω : Set (Pt d)} (hΩb : IsBounded Ω) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) {ψ : Pt d → ℝ} (hψ : ContDiff ℝ 1 ψ) : ∃ N, HolderBound Ω α N ψ := by
  obtain ⟨R, hR⟩ := hΩb.exists_norm_le
  have hKc : IsCompact (closedBall (0 : Pt d) R) := isCompact_closedBall 0 R
  have hsub : closure Ω ⊆ closedBall (0 : Pt d) R :=
    closure_minimal (fun x hx => by
      rw [mem_closedBall, dist_zero_right]; exact hR x hx) hKc.isClosed
  obtain ⟨M0, hM0⟩ := hKc.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨M1, hM1⟩ :=
    hKc.exists_bound_of_continuousOn (hψ.continuous_fderiv (by norm_num)).continuousOn
  have hb0 : ∀ x ∈ closure Ω, |ψ x| ≤ |M0| := fun x hx => by
    have h0 := hM0 x (hsub hx)
    rw [Real.norm_eq_abs] at h0
    exact h0.trans (le_abs_self _)
  have hlip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |ψ x - ψ y| ≤ |M1| * dist x y := by
    intro x hx y hy
    have hm := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ψ) (C := |M1|)
      (s := closedBall (0 : Pt d) R) (x := y) (y := x)
      (fun z _ => (hψ.differentiable (by norm_num)) z)
      (fun z hz => (hM1 z hz).trans (le_abs_self _)) (convex_closedBall _ _)
      (hsub hy) (hsub hx)
    rw [Real.norm_eq_abs, ← dist_eq_norm] at hm
    exact hm
  have hN : 0 ≤ 2 * |M0| + |M1| := by positivity
  refine ⟨2 * |M0| + |M1|, ?_⟩
  unfold HolderBound
  refine ⟨hN, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have h0 := hb0 x hx
    linarith [abs_nonneg M0, abs_nonneg M1]
  · rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
    · have hxy : x = y := dist_eq_zero.mp h0.symm
      rw [hxy, sub_self, abs_zero]
      exact mul_nonneg hN (Real.rpow_nonneg dist_nonneg _)
    · by_cases h1 : dist x y ≤ 1
      · have hpow : dist x y ≤ dist x y ^ α := by
          have hp := Real.rpow_le_rpow_of_exponent_ge hpos h1 hα1
          rwa [Real.rpow_one] at hp
        calc |ψ x - ψ y| ≤ |M1| * dist x y := hlip x hx y hy
          _ ≤ |M1| * dist x y ^ α := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
          _ ≤ (2 * |M0| + |M1|) * dist x y ^ α :=
              mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M0])
                (Real.rpow_nonneg dist_nonneg _)
      · have hge : 1 ≤ dist x y ^ α := Real.one_le_rpow (not_le.mp h1).le hα.le
        have hx0 := hb0 x hx
        have hy0 := hb0 y hy
        calc |ψ x - ψ y| ≤ |ψ x| + |ψ y| := abs_sub _ _
          _ ≤ 2 * |M0| := by linarith
          _ ≤ (2 * |M0|) * dist x y ^ α := by nlinarith [abs_nonneg M0]
          _ ≤ (2 * |M0| + |M1|) * dist x y ^ α :=
              mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M1])
                (Real.rpow_nonneg dist_nonneg _)

/-- **Theorem 3, first assertion, for `f ∈ L¹(Ω)`**:
`h^d ∑_{N_h} u_h θ → ∫_Ω u θ` for every `θ ∈ C(Ω̄)`. -/
theorem theorem3_L1 {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 0 < d) {α Cs : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hCs : 0 ≤ Cs) (hS : SchauderEstimate Ω a α Cs)
    {f : Pt d → ℝ} (hf : IntegrableOn f Ω) {u : Pt d → ℝ} (hu : IntegrableOn u Ω)
    (hweak : IsWeakSolution Ω a f u)
    {U : ℝ → GridFn d} (hU : ∀ h > 0, IsAdjointSolution Ω a f h (U h))
    {θ : Pt d → ℝ} (hθ : ContinuousOn θ (closure Ω)) :
    Tendsto (fun h => h ^ d * ∑ k ∈ nodesF Ω h, U h k * θ (pos h k)) (𝓝[>] 0)
      (𝓝 (∫ x in Ω, u x * θ x)) := by
  set i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨m, M, _, hslab⟩ := exists_slab H.isBounded i₀
  have hΩm : MeasurableSet Ω := H.isOpen.measurableSet
  set F1 := ∫ x in Ω, |f x| with hF1def
  have hF10 : 0 ≤ F1 := integral_nonneg fun _ => abs_nonneg _
  set C1 := stabConst lam 0 M * F1 with hC1
  have hC10 : 0 ≤ C1 := mul_nonneg (stabConst_pos H.lam_pos le_rfl).le hF10
  have hl1 : ∀ h > 0, h ^ d * ∑ k ∈ intF Ω h, |U h k| ≤ C1 := fun h hh =>
    adjoint_l1_bound_L1 H hslab hf hh (hU h hh)
  set Lu := ∫ x in Ω, |u x| with hLu
  have hLu0 : 0 ≤ Lu := setIntegral_nonneg hΩm fun x _ => abs_nonneg _
  have hsumN : ∀ (χ : Pt d → ℝ), ∀ h > 0, ∑ k ∈ nodesF Ω h, U h k * χ (pos h k)
      = ∑ k ∈ intF Ω h, U h k * χ (pos h k) := by
    intro χ h hh
    symm
    apply Finset.sum_subset (intF_subset_nodesF Ω h)
    intro k _ hk
    rw [(hU h hh).1 k hk, zero_mul]
  have hKc : IsCompact (closure Ω) := H.isBounded.isCompact_closure
  have hint_θ : IntegrableOn (fun x => u x * θ x) Ω :=
    hu.mul_continuousOn_of_subset hθ hΩm hKc subset_closure
  obtain ⟨Crate, hCrate0, hrate⟩ := theorem3_rate H hd hα hα1 hCs hS
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := ε / (3 * (C1 + Lu + 1)) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨ψ, hψ, hψθ⟩ := exists_smooth_approx hKc hθ hε'pos
  have hint_ψ : IntegrableOn (fun x => u x * ψ x) Ω :=
    hu.mul_continuousOn_of_subset hψ.continuous.continuousOn hΩm hKc subset_closure
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  obtain ⟨N, hN⟩ := exists_holderBound H.isBounded hα hα1 hψ1
  have hN0 : 0 ≤ N := hN.1
  set P := Crate * F1 * N with hPdef
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg hCrate0 hF10) hN0
  set x0 := ε / (6 * (P + 1)) with hx0
  have hx0pos : 0 < x0 := by positivity
  have hPx : P * x0 ≤ ε / 6 := by
    rw [hx0, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set δ := x0 ^ (1 / α) with hδ
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hx0pos _
  have hδα : δ ^ α = x0 := by
    rw [hδ, ← Real.rpow_mul hx0pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < min δ 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (lt_min hδpos one_pos))
  filter_upwards [hsmall, eventually_mem_nhdsWithin] with h hh_small hpos
  have hh : (0 : ℝ) < h := hpos
  have hhδ : h < δ := lt_of_lt_of_le hh_small (min_le_left _ _)
  have hh1 : h ≤ 1 := (lt_of_lt_of_le hh_small (min_le_right _ _)).le
  have hhα : h ^ α ≤ x0 := by
    rw [← hδα]; exact Real.rpow_le_rpow hh.le hhδ.le hα.le
  rw [hsumN θ h hh, Real.dist_eq]
  -- `|S_h θ - S_h ψ| ≤ ε' C1`
  have h1 : |h ^ d * ∑ k ∈ intF Ω h, U h k * θ (pos h k)
      - h ^ d * ∑ k ∈ intF Ω h, U h k * ψ (pos h k)| ≤ ε' * C1 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0:ℝ) < h ^ d)]
    calc h ^ d * |∑ k ∈ intF Ω h, (U h k * θ (pos h k) - U h k * ψ (pos h k))|
        ≤ h ^ d * ∑ k ∈ intF Ω h, ε' * |U h k| := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [← mul_sub, abs_mul, mul_comm]
          have hx : pos h k ∈ Ω := intSet_pos_mem hh.le ((mem_intF H.isBounded hh).mp hk)
          exact mul_le_mul_of_nonneg_right (hψθ _ (subset_closure hx)).le (abs_nonneg _)
      _ = ε' * (h ^ d * ∑ k ∈ intF Ω h, |U h k|) := by rw [← Finset.mul_sum]; ring
      _ ≤ ε' * C1 := mul_le_mul_of_nonneg_left (hl1 h hh) hε'pos.le
  -- `|∫ u θ - ∫ u ψ| ≤ ε' ∫ |u|`
  have h2 : |(∫ x in Ω, u x * θ x) - ∫ x in Ω, u x * ψ x| ≤ ε' * Lu := by
    have e : (∫ x in Ω, u x * θ x) - ∫ x in Ω, u x * ψ x
        = ∫ x in Ω, (u x * θ x - u x * ψ x) := (integral_sub hint_θ hint_ψ).symm
    rw [e]
    calc |∫ x in Ω, (u x * θ x - u x * ψ x)| ≤ ∫ x in Ω, ε' * |u x| := by
          rw [← Real.norm_eq_abs]
          apply norm_integral_le_of_norm_le (hu.abs.const_mul ε')
          filter_upwards [ae_restrict_mem hΩm] with x hx
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hψθ x (subset_closure hx)).le (abs_nonneg _)
      _ = ε' * Lu := by rw [integral_const_mul]
  -- the rate for the Hölder test function `ψ`
  have h3 : |h ^ d * ∑ k ∈ intF Ω h, U h k * ψ (pos h k) - ∫ x in Ω, u x * ψ x| ≤ ε / 6 := by
    rw [← hsumN ψ h hh]
    calc |h ^ d * ∑ k ∈ nodesF Ω h, U h k * ψ (pos h k) - ∫ x in Ω, u x * ψ x|
        ≤ Crate * h ^ α * F1 * N := hrate f u hf hu hweak ψ N hN h hh hh1 (U h) (hU h hh)
      _ = P * h ^ α := by rw [hPdef]; ring
      _ ≤ P * x0 := mul_le_mul_of_nonneg_left hhα hP0
      _ ≤ ε / 6 := hPx
  have hε'bd : ε' * C1 + ε' * Lu ≤ 2 * (ε / 3) := by
    have : ε' * (C1 + Lu) ≤ ε / 3 := by
      rw [hε', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  set Sθ := h ^ d * ∑ k ∈ intF Ω h, U h k * θ (pos h k) with hSθ
  set Sψ := h ^ d * ∑ k ∈ intF Ω h, U h k * ψ (pos h k) with hSψ
  set Iθ := ∫ x in Ω, u x * θ x with hIθ
  set Iψ := ∫ x in Ω, u x * ψ x with hIψ
  have tri : |Sθ - Iθ| ≤ |Sθ - Sψ| + |Sψ - Iψ| + |Iθ - Iψ| := by
    calc |Sθ - Iθ| = |((Sθ - Sψ) + (Sψ - Iψ)) + -(Iθ - Iψ)| := by congr 1; ring
      _ ≤ |(Sθ - Sψ) + (Sψ - Iψ)| + |-(Iθ - Iψ)| := abs_add_le _ _
      _ ≤ |Sθ - Sψ| + |Sψ - Iψ| + |Iθ - Iψ| := by
          rw [abs_neg]; gcongr; exact abs_add_le _ _
  calc |Sθ - Iθ| ≤ |Sθ - Sψ| + |Sψ - Iψ| + |Iθ - Iψ| := tri
    _ ≤ ε' * C1 + ε / 6 + ε' * Lu := by linarith
    _ < ε := by linarith

/-- `∫_Ω U_h θ → ∫_Ω u θ` for continuous `θ`, for an integrable source. -/
theorem pwConst_tendsto_continuous_L1 {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 0 < d) {α Cs : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hCs : 0 ≤ Cs) (hS : SchauderEstimate Ω a α Cs)
    {f : Pt d → ℝ} (hf : IntegrableOn f Ω)
    {u : Pt d → ℝ} (hu : IntegrableOn u Ω) (hweak : IsWeakSolution Ω a f u)
    {U : ℝ → GridFn d} (hU : ∀ h > 0, IsAdjointSolution Ω a f h (U h))
    {θ : Pt d → ℝ} (hθ : Continuous θ) :
    Tendsto (fun h => ∫ x in Ω, pwConst Ω h (U h) x * θ x) (𝓝[>] 0)
      (𝓝 (∫ x in Ω, u x * θ x)) := by
  have hKc : IsCompact (closure Ω) := H.isBounded.isCompact_closure
  have hθΩ : IntegrableOn θ Ω :=
    (hθ.continuousOn.integrableOn_compact hKc).mono_set subset_closure
  set i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨m, M, _, hslab⟩ := exists_slab H.isBounded i₀
  set C1 := stabConst lam 0 M * ∫ x in Ω, |f x| with hC1
  have hC10 : 0 ≤ C1 :=
    mul_nonneg (stabConst_pos H.lam_pos le_rfl).le (integral_nonneg fun _ => abs_nonneg _)
  have hl1 : ∀ h > 0, h ^ d * ∑ k ∈ intF Ω h, |U h k| ≤ C1 := fun h hh =>
    adjoint_l1_bound_L1 H hslab hf hh (hU h hh)
  have main := theorem3_L1 H hd hα hα1 hCs hS hf hu hweak hU hθ.continuousOn
  rw [Metric.tendsto_nhds] at main ⊢
  intro ε hε
  set η := ε / (2 * (C1 + 1)) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨δ, hδ, hδθ⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hθ.continuousOn) η hηpos
  filter_upwards [main (ε / 2) (by positivity), eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds hδ)] with h hmain hpos hhδ
  have hh : (0 : ℝ) < h := hpos
  rw [Real.dist_eq] at hmain ⊢
  have hsumN : ∑ k ∈ nodesF Ω h, U h k * θ (pos h k)
      = ∑ k ∈ intF Ω h, U h k * θ (pos h k) := by
    symm
    apply Finset.sum_subset (intF_subset_nodesF Ω h)
    intro k _ hk
    rw [(hU h hh).1 k hk, zero_mul]
  rw [hsumN] at hmain
  have hI := integral_pwConst_mul H.isBounded hh (U h) hθΩ
  have hcellk : ∀ k ∈ intF Ω h, |U h k * (∫ x in cell h k, θ x) - h ^ d * (U h k * θ (pos h k))|
      ≤ |U h k| * (η * h ^ d) := by
    intro k hk
    have hcell : cell h k ⊆ Ω := cell_subset H.isBounded hh hk
    have hxk : pos h k ∈ Ω := intSet_pos_mem hh.le ((mem_intF H.isBounded hh).mp hk)
    have hvol : (volume (cell h k)).toReal = h ^ d := by
      rw [volume_cell hh.le, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le]
    have hfin : volume (cell h k) < ⊤ := by
      rw [volume_cell hh.le]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
    have hconst : ∫ _ in cell h k, θ (pos h k) = h ^ d * θ (pos h k) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
    have hint : IntegrableOn θ (cell h k) := hθΩ.mono_set hcell
    have e : U h k * (∫ x in cell h k, θ x) - h ^ d * (U h k * θ (pos h k))
        = U h k * ∫ x in cell h k, (θ x - θ (pos h k)) := by
      rw [integral_sub hint (integrableOn_const hfin.ne), hconst]; ring
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cell h k)
      (f := fun x => θ x - θ (pos h k)) (C := η) hfin (fun x hx => by
        rw [Real.norm_eq_abs]
        have hxΩ : x ∈ Ω := hcell hx
        have hdist : dist x (pos h k) < δ := by
          have h1 := dist_pos_nodeOf_le hh x
          rw [← (mem_cell_iff hh x k).mp hx] at h1
          rw [dist_comm]; linarith
        have := hδθ x (subset_closure hxΩ) (pos h k) (subset_closure hxk) hdist
        rw [Real.dist_eq] at this
        exact this.le)
    rw [Real.norm_eq_abs, Measure.real, hvol] at hb
    exact hb
  have hdiff : |(∫ x in Ω, pwConst Ω h (U h) x * θ x)
      - h ^ d * ∑ k ∈ intF Ω h, U h k * θ (pos h k)| ≤ η * C1 := by
    rw [hI, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ intF Ω h, (U h k * (∫ x in cell h k, θ x) - h ^ d * (U h k * θ (pos h k)))|
        ≤ ∑ k ∈ intF Ω h, |U h k * (∫ x in cell h k, θ x) - h ^ d * (U h k * θ (pos h k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ intF Ω h, |U h k| * (η * h ^ d) := Finset.sum_le_sum hcellk
      _ = η * (h ^ d * ∑ k ∈ intF Ω h, |U h k|) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ η * C1 := mul_le_mul_of_nonneg_left (hl1 h hh) hηpos.le
  have hηC : η * C1 < ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  calc |(∫ x in Ω, pwConst Ω h (U h) x * θ x) - ∫ x in Ω, u x * θ x|
      ≤ |(∫ x in Ω, pwConst Ω h (U h) x * θ x) - h ^ d * ∑ k ∈ intF Ω h, U h k * θ (pos h k)|
        + |h ^ d * ∑ k ∈ intF Ω h, U h k * θ (pos h k) - ∫ x in Ω, u x * θ x| :=
        abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- The uniform bound `‖U_h‖_{L^{d/(d-1)}(Ω)} ≤ C_ABP ‖f‖_{L¹(Ω)}`. -/
theorem pwConst_lpNorm_bound_L1 {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 1 < d) {f : Pt d → ℝ} (hf : IntegrableOn f Ω)
    {U : ℝ → GridFn d} (hU : ∀ h > 0, IsAdjointSolution Ω a f h (U h))
    {CABP : ℝ} (hC : 0 ≤ CABP) (hABP : DiscreteABP Ω a CABP) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      lpNorm Ω (pExp d) (pwConst Ω h (U h)) ≤ CABP * ∫ x in Ω, |f x| := by
  have hp0 : 0 < pExp d := by linarith [(pExp_conj hd).lt]
  filter_upwards [hABP, eventually_mem_nhdsWithin] with h hA hpos
  have hh : (0 : ℝ) < h := hpos
  rw [lpNorm_pwConst H.isBounded hh (U h) hp0]
  calc _ ≤ CABP * (h ^ d * ∑ k ∈ intF Ω h, |cellAvg Ω f h k|) :=
        adjoint_lp_bound H hd hh (hU h hh) hC hA
    _ ≤ CABP * ∫ x in Ω, |f x| :=
        mul_le_mul_of_nonneg_left (sum_abs_cellAvg_le_L1 H.isOpen hf hh) hC

/-- **Theorem 3, second assertion, for `f ∈ L¹(Ω)`**: under the discrete ABP estimate,
`U_h ⇀ u` weakly in `L^{d/(d-1)}(Ω)`. -/
theorem theorem3_weak_L1 {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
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
  have hd0 : 0 < d := by omega
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr H.isBounded.measure_lt_top.ne
  have hpq : (pExp d).HolderConjugate (d : ℝ) := pExp_conj hd
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal (pExp d)) (ENNReal.ofReal d) :=
    hpq.ennrealOfReal
  have hD1 : (1 : ℝ) ≤ d := hpq.symm.lt.le
  have hu1 : IntegrableOn u Ω := hu.integrable (ENNReal.one_le_ofReal.mpr hpq.lt.le)
  set Mb := CABP * ∫ x in Ω, |f x| with hMb
  have hMb0 : 0 ≤ Mb := mul_nonneg hC (integral_nonneg fun _ => abs_nonneg _)
  have hbound := pwConst_lpNorm_bound_L1 H hd hf hU hC hABP
  rw [Metric.tendsto_nhds]
  intro ε hε
  set Nu := lpNorm Ω (pExp d) u with hNu
  have hNu0 : 0 ≤ Nu := lpNorm_nonneg _ _ _
  set δ := ε / (4 * (Mb + Nu + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨ψ, hψ, hψmem, hψclose⟩ := exists_smooth_lpNorm_sub_le H.isOpen H.isBounded hD1 hθ hδpos
  have hcont := pwConst_tendsto_continuous_L1 H hd0 hα hα1 hCs hS hf hu1 hweak hU hψ.continuous
  rw [Metric.tendsto_nhds] at hcont
  filter_upwards [hcont (ε / 2) (by positivity), hbound, eventually_mem_nhdsWithin]
    with h hch hbh hpos
  have hh : (0 : ℝ) < h := hpos
  have hPmem := pwConst_memLp H.isBounded hh (U h) (ENNReal.ofReal (pExp d))
  have i1 : IntegrableOn (fun x => pwConst Ω h (U h) x * θ x) Ω := hPmem.integrable_mul hθ
  have i2 : IntegrableOn (fun x => pwConst Ω h (U h) x * ψ x) Ω := hPmem.integrable_mul hψmem
  have i3 : IntegrableOn (fun x => u x * θ x) Ω := hu.integrable_mul hθ
  have i4 : IntegrableOn (fun x => u x * ψ x) Ω := hu.integrable_mul hψmem
  have hT1 : |(∫ x in Ω, pwConst Ω h (U h) x * θ x) - ∫ x in Ω, pwConst Ω h (U h) x * ψ x|
      ≤ Mb * δ := by
    rw [← integral_sub i1 i2]
    have e : ∫ x in Ω, (pwConst Ω h (U h) x * θ x - pwConst Ω h (U h) x * ψ x)
        = ∫ x in Ω, pwConst Ω h (U h) x * (θ - ψ) x := by
      congr 1; funext x; simp only [Pi.sub_apply]; ring
    rw [e]
    calc _ ≤ lpNorm Ω (pExp d) (pwConst Ω h (U h)) * lpNorm Ω d (θ - ψ) :=
          abs_integral_mul_le_lpNorm hpq hPmem (hθ.sub hψmem)
      _ ≤ Mb * δ := mul_le_mul hbh hψclose (lpNorm_nonneg _ _ _) hMb0
  have hT3 : |(∫ x in Ω, u x * θ x) - ∫ x in Ω, u x * ψ x| ≤ Nu * δ := by
    rw [← integral_sub i3 i4]
    have e : ∫ x in Ω, (u x * θ x - u x * ψ x) = ∫ x in Ω, u x * (θ - ψ) x := by
      congr 1; funext x; simp only [Pi.sub_apply]; ring
    rw [e]
    calc _ ≤ lpNorm Ω (pExp d) u * lpNorm Ω d (θ - ψ) :=
          abs_integral_mul_le_lpNorm hpq hu (hθ.sub hψmem)
      _ ≤ Nu * δ := mul_le_mul_of_nonneg_left hψclose hNu0
  have hδbd : Mb * δ + Nu * δ ≤ ε / 4 := by
    have : (Mb + Nu) * δ ≤ ε / 4 := by
      rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  rw [Real.dist_eq] at hch ⊢
  set A := ∫ x in Ω, pwConst Ω h (U h) x * θ x
  set B := ∫ x in Ω, pwConst Ω h (U h) x * ψ x
  set Cc := ∫ x in Ω, u x * ψ x
  set Dd := ∫ x in Ω, u x * θ x
  have t1 := abs_sub_le A B Cc
  have t2 := abs_sub_le A Cc Dd
  rw [abs_sub_comm Cc Dd] at t2
  linarith

end DoubleDiv
