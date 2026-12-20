module

public import Mathlib
public import DoubleDiv.Theorem1Limit

@[expose] public section

/-!
# Lemma 3 and Theorem 1 (second part): existence, uniqueness and the limit `ε → 0`

* `lemma3`: the uniform bound of Lemma 3, `‖u^ε‖_{L^{d/(d-1)}} ≤ |Ω|^{(d-1)/d} ‖g‖_∞ + C₀ |Ω| ‖f‖_∞`,
  from the decomposition `u^ε = u^ε_0 + u^ε_1`, the weak maximum principle for `u^ε_0`, and the
  duality/ABP argument for `u^ε_1` (all classical inputs are hypotheses).
* `ExistHyp`: inputs for the family of regularised problems.
* `ExistHyp.exists_limit`: `(u^ε)` is Cauchy in `L^{d/(d-1)}(Ω)` as `ε → 0`, hence converges.
  The paper (Proposition 7) uses Arzelà–Ascoli instead; here the core estimate of the proof of
  Theorem 2 (`theorem2_core`), which does not need a limit solution, gives the Cauchy property.
* `ExistHyp.limit_isWeakSolution`: the limit is a weak solution of (1) (Proposition 7, Step 2).
* `theorem1_weak_solution`: existence and uniqueness (Lemma 1) of the weak solution `u`, with
  `‖u^ε - u‖_{L^{d/(d-1)}} ≤ R(ε) → 0` (Theorem 2).
* `theorem1_second_part`: with the uniform interior Hölder estimate (Proposition 1), `u^ε → u`
  locally uniformly, `u` being the Hölder representative.
-/

open Set Filter Topology Metric MeasureTheory Bornology Finset
open scoped ENNReal

noncomputable section

namespace DoubleDiv

variable {d : ℕ} {Ω : Set (Pt d)}

/-- Weak solution of the Dirichlet problem (1) in the sense of (10), Definition 1(b). The number
`B φ` stands for the boundary term `∫_{∂Ω} g a_{ij} ∂_i φ ν_j dH^{d-1}`. -/
def IsWeakSolutionD (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (f : Pt d → ℝ)
    (B : (Pt d → ℝ) → ℝ) (u : Pt d → ℝ) : Prop :=
  ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
    ∫ x in Ω, u x * Aop a φ x = (∫ x in Ω, f x * φ x) + B φ

lemma hess_continuous {φ : Pt d → ℝ} (hφ : ContDiff ℝ 2 φ) (i j : Fin d) :
    Continuous (fun x => hess φ x i j) := by
  have hD2cont : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) le_rfl).continuous_fderiv (by norm_num)
  exact (hD2cont.clm_apply continuous_const).clm_apply continuous_const

lemma exists_hess_bound (hΩb : IsBounded Ω) {φ : Pt d → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∃ Mh, 0 ≤ Mh ∧ ∀ x ∈ closure Ω, ∀ i j, |hess φ x i j| ≤ Mh := by
  have hKc : IsCompact (closure Ω) := hΩb.isCompact_closure
  have : ∀ i j, ∃ M, ∀ x ∈ closure Ω, ‖hess φ x i j‖ ≤ M := fun i j =>
    hKc.exists_bound_of_continuousOn (hess_continuous hφ i j).continuousOn
  choose M hM using this
  refine ⟨∑ i, ∑ j, |M i j|,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x hx i j => ?_⟩
  have h1 : |hess φ x i j| ≤ |M i j| := by
    have := hM i j x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  have h2 : |M i j| ≤ ∑ j', |M i j'| :=
    Finset.single_le_sum (f := fun j' => |M i j'|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have h3 : ∑ j', |M i j'| ≤ ∑ i', ∑ j', |M i' j'| :=
    Finset.single_le_sum (f := fun i' => ∑ j', |M i' j'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
  linarith

/-- `a_{ij} ∂²_{ij} φ ∈ L^r(Ω)` for bounded continuous coefficients and `φ ∈ C²`. -/
lemma memLp_Aop (hΩo : IsOpen Ω) (hΩb : IsBounded Ω) {c : Fin d → Fin d → Pt d → ℝ}
    (hc : ∀ i j, ContinuousOn (c i j) Ω) {Λc : ℝ} (hcb : ∀ x ∈ Ω, ∀ i j, |c i j x| ≤ Λc)
    {φ : Pt d → ℝ} (hφ : ContDiff ℝ 2 φ) (r : ℝ≥0∞) : MemLp (Aop c φ) r (volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  obtain ⟨Mh, _, hMh⟩ := exists_hess_bound hΩb hφ
  have hcont : ContinuousOn (fun x => ∑ i, ∑ j, c i j x * hess φ x i j) Ω :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hc i j).mul (hess_continuous hφ i j).continuousOn
  refine MemLp.of_bound (hcont.aestronglyMeasurable hΩo.measurableSet)
    (∑ _i : Fin d, ∑ _j : Fin d, |Λc| * Mh)
    (ae_restrict_of_forall_mem hΩo.measurableSet fun x hx => ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul ((hcb x hx i j).trans (le_abs_self _)) (hMh x (subset_closure hx) i j)
    (abs_nonneg _) (abs_nonneg _)

/-! ### Lemma 3 -/

/-- **Lemma 3**, from its classical inputs. Write `u^ε = u^ε_0 + u^ε_1`, where `|u^ε_0| ≤ G`
(weak maximum principle, `G = ‖g‖_{L^∞(∂Ω)}`) and `u^ε_1` solves (10) with zero boundary data,
and suppose the direct problem `a^ε_{ij} ∂²_{ij} φ = ψ`, `φ = 0` on `∂Ω`, is solvable with the ABP
bound `|φ| ≤ C₀ ‖ψ‖_{L^d(Ω)}`. Then `‖u^ε‖_{L^p(Ω)} ≤ |Ω|^{1/p} G + C₀ |Ω| F`, `p = d/(d-1)`. -/
theorem lemma3 (hΩo : IsOpen Ω) (hΩb : IsBounded Ω) {p q : ℝ} (hpq : p.HolderConjugate q)
    {aε : Fin d → Fin d → Pt d → ℝ} {fε u0 u1 : Pt d → ℝ} {F G C0 : ℝ}
    (hF : 0 ≤ F) (hfε : ∀ x ∈ Ω, |fε x| ≤ F)
    (hG : 0 ≤ G) (hu0 : ∀ x ∈ Ω, |u0 x| ≤ G) (hu0m : AEStronglyMeasurable u0 (volume.restrict Ω))
    (hu1 : MemLp u1 (ENNReal.ofReal p) (volume.restrict Ω))
    (hweak1 : ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
      ∫ x in Ω, u1 x * Aop aε φ x = ∫ x in Ω, fε x * φ x)
    (hC0 : 0 ≤ C0)
    (hdirect : ∀ ψ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      ∃ φ : Pt d → ℝ, ContDiff ℝ 2 φ ∧ (∀ x ∈ frontier Ω, φ x = 0) ∧
        (∀ x ∈ Ω, Aop aε φ x = ψ x) ∧ ∀ x ∈ Ω, |φ x| ≤ C0 * lpNorm Ω q ψ) :
    lpNorm Ω p (u0 + u1) ≤ G * (volume Ω).toReal ^ (1 / p) + C0 * (volume Ω).toReal * F := by
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hp1 : 1 < p := hpq.lt
  have hp0 : 0 < p := by linarith
  have hu0mem : MemLp u0 (ENNReal.ofReal p) (volume.restrict Ω) :=
    MemLp.of_bound hu0m G (ae_restrict_of_forall_mem hΩm fun x hx => by
      rw [Real.norm_eq_abs]; exact hu0 x hx)
  have h0 : lpNorm Ω p u0 ≤ G * (volume Ω).toReal ^ (1 / p) :=
    lpNorm_le_of_bound hp0 hΩm hΩb hG hu0 hu0m
  have h1 : lpNorm Ω p u1 ≤ C0 * (volume Ω).toReal * F := by
    apply lpNorm_le_of_dual hΩo hΩb hpq hu1
      (mul_nonneg (mul_nonneg hC0 ENNReal.toReal_nonneg) hF)
    intro ψ hψ
    obtain ⟨φ, hφ2, hφ0, hφeq, hφsup⟩ := hdirect ψ hψ
    have e : ∫ x in Ω, u1 x * ψ x = ∫ x in Ω, fε x * φ x := by
      rw [← hweak1 φ hφ2 hφ0]
      exact setIntegral_congr_fun hΩm fun x hx => by simp only [hφeq x hx]
    rw [e]
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ω)
      (f := fun x => fε x * φ x) (C := F * (C0 * lpNorm Ω q ψ)) hΩb.measure_lt_top
      (fun x hx => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hfε x hx) (hφsup x hx) (abs_nonneg _) hF)
    rw [Real.norm_eq_abs, Measure.real] at hb
    calc |∫ x in Ω, fε x * φ x| ≤ F * (C0 * lpNorm Ω q ψ) * (volume Ω).toReal := hb
      _ = C0 * (volume Ω).toReal * F * lpNorm Ω q ψ := by ring
  calc lpNorm Ω p (u0 + u1) ≤ lpNorm Ω p u0 + lpNorm Ω p u1 := lpNorm_add_le hp1.le hu0mem hu1
    _ ≤ _ := add_le_add h0 h1

/-! ### The family of regularised problems -/

/-- Inputs for the second part of Theorem 1, for the regularised problems `ε ∈ (0, ε₀)`.
`Aε = max [a_{ij}]_{C^α} ε^α`, `K` is the constant of Lemma 3, `CW` the constant in the `W^{2,d}`,
ABP and trace estimates for the direct problem `a_{ij} ∂²_{ij} φ = ψ`, `φ = 0` on `∂Ω`, and
`δg = ‖g^ε - g‖_{L^∞(∂Ω)} + Aε ‖g‖_{L^∞(∂Ω)}`. -/
structure ExistHyp (Ω : Set (Pt d)) (p q : ℝ) (a : Fin d → Fin d → Pt d → ℝ)
    (aε : ℝ → Fin d → Fin d → Pt d → ℝ) (f : Pt d → ℝ) (fε uε : ℝ → Pt d → ℝ)
    (B : (Pt d → ℝ) → ℝ) (Bε : ℝ → (Pt d → ℝ) → ℝ) (Aε δg : ℝ → ℝ) (ε₀ Λ K CW : ℝ) : Prop where
  isOpen : IsOpen Ω
  isBounded : IsBounded Ω
  conj : p.HolderConjugate q
  ε₀_pos : 0 < ε₀
  CW_nonneg : 0 ≤ CW
  a_cont : ∀ i j, ContinuousOn (a i j) Ω
  a_bound : ∀ x ∈ Ω, ∀ i j, |a i j x| ≤ Λ
  f_int : IntegrableOn f Ω
  aε_cont : ∀ ε ∈ Ioo 0 ε₀, ∀ i j, ContinuousOn (aε ε i j) Ω
  Aε_nonneg : ∀ ε ∈ Ioo 0 ε₀, 0 ≤ Aε ε
  δg_nonneg : ∀ ε ∈ Ioo 0 ε₀, 0 ≤ δg ε
  /-- the mollifier estimate in (22) -/
  moll : ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ Ω, ∀ i j, |aε ε i j x - a i j x| ≤ Aε ε
  fε_int : ∀ ε ∈ Ioo 0 ε₀, IntegrableOn (fε ε) Ω
  uε_memLp : ∀ ε ∈ Ioo 0 ε₀, MemLp (uε ε) (ENNReal.ofReal p) (volume.restrict Ω)
  /-- Lemma 3 (see `lemma3`) -/
  uε_bound : ∀ ε ∈ Ioo 0 ε₀, lpNorm Ω p (uε ε) ≤ K
  /-- the classical solutions `u^ε` satisfy (10) for `(a^ε, f^ε, g^ε)` -/
  weak_uε : ∀ ε ∈ Ioo 0 ε₀, IsWeakSolutionD Ω (aε ε) (fε ε) (Bε ε) (uε ε)
  /-- solvability of the direct problem with the `W^{2,d}`, ABP and trace estimates -/
  direct : ∀ ψ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
    ∃ φ : Pt d → ℝ, ContDiff ℝ 2 φ ∧ (∀ x ∈ frontier Ω, φ x = 0) ∧
      (∀ x ∈ Ω, Aop a φ x = ψ x) ∧
      (∀ i j, lpNorm Ω q (fun x => hess φ x i j) ≤ CW * lpNorm Ω q ψ) ∧
      (∀ x ∈ Ω, |φ x| ≤ CW * lpNorm Ω q ψ) ∧
      ∀ ε ∈ Ioo 0 ε₀, |Bε ε φ - B φ| ≤ CW * δg ε * lpNorm Ω q ψ
  /-- the boundary terms converge (`g^ε a^ε → g a` uniformly on `∂Ω`) -/
  B_tendsto : ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
    Tendsto (fun ε => Bε ε φ) (𝓝[>] 0) (𝓝 (B φ))
  Aε_tendsto : Tendsto Aε (𝓝[>] 0) (𝓝 0)
  fε_tendsto : Tendsto (fun ε => ∫ x in Ω, |fε ε x - f x|) (𝓝[>] 0) (𝓝 0)
  δg_tendsto : Tendsto δg (𝓝[>] 0) (𝓝 0)

/-- The right-hand side of (6): `R(ε) = CW (d² Aε K + ‖f^ε - f‖_{L¹(Ω)} + δg)`. -/
def rate (Ω : Set (Pt d)) (f : Pt d → ℝ) (fε : ℝ → Pt d → ℝ) (Aε δg : ℝ → ℝ) (K CW ε : ℝ) : ℝ :=
  CW * ((Fintype.card (Fin d) : ℝ) ^ 2 * Aε ε * K + (∫ x in Ω, |fε ε x - f x|) + δg ε)

namespace ExistHyp

variable {p q : ℝ} {a : Fin d → Fin d → Pt d → ℝ} {aε : ℝ → Fin d → Fin d → Pt d → ℝ}
  {f : Pt d → ℝ} {fε uε : ℝ → Pt d → ℝ} {B : (Pt d → ℝ) → ℝ} {Bε : ℝ → (Pt d → ℝ) → ℝ}
  {Aε δg : ℝ → ℝ} {ε₀ Λ K CW : ℝ}

lemma K_nonneg (H : ExistHyp Ω p q a aε f fε uε B Bε Aε δg ε₀ Λ K CW) : 0 ≤ K := by
  have hε : ε₀ / 2 ∈ Ioo 0 ε₀ := ⟨by linarith [H.ε₀_pos], by linarith [H.ε₀_pos]⟩
  exact (lpNorm_nonneg _ _ _).trans (H.uε_bound _ hε)

lemma rate_nonneg (H : ExistHyp Ω p q a aε f fε uε B Bε Aε δg ε₀ Λ K CW) {ε : ℝ}
    (hε : ε ∈ Ioo 0 ε₀) : 0 ≤ rate Ω f fε Aε δg K CW ε := by
  unfold rate
  have h3 : 0 ≤ ∫ x in Ω, |fε ε x - f x| :=
    setIntegral_nonneg_of_ae (ae_of_all _ fun _ => abs_nonneg _)
  exact mul_nonneg H.CW_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
    (H.Aε_nonneg ε hε)) H.K_nonneg) h3) (H.δg_nonneg ε hε))

lemma rate_tendsto (H : ExistHyp Ω p q a aε f fε uε B Bε Aε δg ε₀ Λ K CW) :
    Tendsto (rate Ω f fε Aε δg K CW) (𝓝[>] 0) (𝓝 0) := by
  have h := ((((H.Aε_tendsto.const_mul ((Fintype.card (Fin d) : ℝ) ^ 2)).mul_const K).add
    H.fε_tendsto).add H.δg_tendsto).const_mul CW
  have h' : Tendsto (fun ε => CW * ((Fintype.card (Fin d) : ℝ) ^ 2 * Aε ε * K
      + (∫ x in Ω, |fε ε x - f x|) + δg ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using h
  exact h'

lemma uε_int (H : ExistHyp Ω p q a aε f fε uε B Bε Aε δg ε₀ Λ K CW) {ε : ℝ}
    (hε : ε ∈ Ioo 0 ε₀) : IntegrableOn (uε ε) Ω := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr H.isBounded.measure_lt_top.ne
  exact (H.uε_memLp ε hε).integrable (ENNReal.one_le_ofReal.mpr H.conj.lt.le)

/-- The core estimate of the proof of Theorem 2 for a member of the family. -/
lemma core (H : ExistHyp Ω p q a aε f fε uε B Bε Aε δg ε₀ Λ K CW) {ε : ℝ} (hε : ε ∈ Ioo 0 ε₀)
    {ψ φ : Pt d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hφ2 : ContDiff ℝ 2 φ)
    (hφ0 : ∀ x ∈ frontier Ω, φ x = 0) (hφeq : ∀ x ∈ Ω, Aop a φ x = ψ x)
    (hφhess : ∀ i j, lpNorm Ω q (fun x => hess φ x i j) ≤ CW * lpNorm Ω q ψ)
    (hφsup : ∀ x ∈ Ω, |φ x| ≤ CW * lpNorm Ω q ψ)
    (hφB : |Bε ε φ - B φ| ≤ CW * δg ε * lpNorm Ω q ψ) :
    |(∫ x in Ω, uε ε x * ψ x) - ((∫ x in Ω, f x * φ x) + B φ)|
      ≤ rate Ω f fε Aε δg K CW ε * lpNorm Ω q ψ :=
  theorem2_core H.isOpen H.isBounded H.conj (H.Aε_nonneg ε hε) (H.moll ε hε) (H.aε_cont ε hε)
    (H.uε_memLp ε hε) (H.uε_bound ε hε) (H.uε_int hε) H.f_int (H.fε_int ε hε) hψ hφ2 hφeq
    hφhess hφsup (H.weak_uε ε hε φ hφ2 hφ0) hφB

/-- **The Cauchy property**: `‖u^ε - u^{ε'}‖_{L^p(Ω)} ≤ R(ε) + R(ε')`. -/
lemma cauchy_bound (H : ExistHyp Ω p q a aε f fε uε B Bε Aε δg ε₀ Λ K CW) {ε ε' : ℝ}
    (hε : ε ∈ Ioo 0 ε₀) (hε' : ε' ∈ Ioo 0 ε₀) :
    lpNorm Ω p (uε ε - uε ε') ≤ rate Ω f fε Aε δg K CW ε + rate Ω f fε Aε δg K CW ε' := by
  apply lpNorm_le_of_dual H.isOpen H.isBounded H.conj
    ((H.uε_memLp ε hε).sub (H.uε_memLp ε' hε')) (add_nonneg (H.rate_nonneg hε) (H.rate_nonneg hε'))
  intro ψ hψ
  obtain ⟨φ, hφ2, hφ0, hφeq, hφhess, hφsup, hφB⟩ := H.direct ψ hψ
  have c1 := H.core hε hψ hφ2 hφ0 hφeq hφhess hφsup (hφB ε hε)
  have c2 := H.core hε' hψ hφ2 hφ0 hφeq hφhess hφsup (hφB ε' hε')
  have hΩm : MeasurableSet Ω := H.isOpen.measurableSet
  have hKc : IsCompact (closure Ω) := H.isBounded.isCompact_closure
  have i1 : IntegrableOn (fun x => uε ε x * ψ x) Ω :=
    (H.uε_int hε).mul_continuousOn_of_subset hψ.continuous.continuousOn hΩm hKc subset_closure
  have i2 : IntegrableOn (fun x => uε ε' x * ψ x) Ω :=
    (H.uε_int hε').mul_continuousOn_of_subset hψ.continuous.continuousOn hΩm hKc subset_closure
  have e : ∫ x in Ω, (uε ε - uε ε') x * ψ x
      = (∫ x in Ω, uε ε x * ψ x) - ∫ x in Ω, uε ε' x * ψ x := by
    rw [← integral_sub i1 i2]
    exact setIntegral_congr_fun hΩm fun x _ => by simp only [Pi.sub_apply]; ring
  rw [e]
  set T := (∫ x in Ω, f x * φ x) + B φ
  set I1 := ∫ x in Ω, uε ε x * ψ x
  set I2 := ∫ x in Ω, uε ε' x * ψ x
  calc |I1 - I2| = |(I1 - T) - (I2 - T)| := by congr 1; ring
    _ ≤ |I1 - T| + |I2 - T| := abs_sub _ _
    _ ≤ rate Ω f fε Aε δg K CW ε * lpNorm Ω q ψ + rate Ω f fε Aε δg K CW ε' * lpNorm Ω q ψ :=
        add_le_add c1 c2
    _ = (rate Ω f fε Aε δg K CW ε + rate Ω f fε Aε δg K CW ε') * lpNorm Ω q ψ := by ring

/-- **Existence of the limit**: `u^ε → u` in `L^p(Ω)`, by completeness of `L^p(Ω)`. -/
theorem exists_limit (H : ExistHyp Ω p q a aε f fε uε B Bε Aε δg ε₀ Λ K CW) :
    ∃ u : Pt d → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
      Tendsto (fun ε => lpNorm Ω p (uε ε - u)) (𝓝[>] 0) (𝓝 0) := by
  classical
  have hp1 : 1 < p := H.conj.lt
  have hp0 : 0 < p := by linarith
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  let G : ℝ → Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω) := fun ε =>
    if hε : ε ∈ Ioo 0 ε₀ then (H.uε_memLp ε hε).toLp (uε ε) else 0
  have hG : ∀ ε (hε : ε ∈ Ioo 0 ε₀), G ε = (H.uε_memLp ε hε).toLp (uε ε) :=
    fun ε hε => dif_pos hε
  have hGae : ∀ ε (hε : ε ∈ Ioo 0 ε₀), (G ε : Pt d → ℝ) =ᵐ[volume.restrict Ω] uε ε :=
    fun ε hε => by rw [hG ε hε]; exact MemLp.coeFn_toLp _
  have hdist : ∀ ε ∈ Ioo 0 ε₀, ∀ (w : Pt d → ℝ), MemLp w (ENNReal.ofReal p) (volume.restrict Ω) →
      ∀ W : Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω),
        (W : Pt d → ℝ) =ᵐ[volume.restrict Ω] w → dist (G ε) W = lpNorm Ω p (uε ε - w) := by
    intro ε hε w hw W hW
    rw [dist_eq_norm, Lp.norm_def, lpNorm_eq_toReal hp0 ((H.uε_memLp ε hε).sub hw)]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (G ε) W, hGae ε hε, hW] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  have hcauchy : Cauchy (map G (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun η hη => ?_⟩
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), rate Ω f fε Aε δg K CW ε < η / 2 ∧ ε ∈ Ioo 0 ε₀ :=
      (H.rate_tendsto.eventually_lt_const (by positivity : (0 : ℝ) < η / 2)).and
        (Ioo_mem_nhdsGT H.ε₀_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀)
    refine ⟨G '' {ε | rate Ω f fε Aε δg K CW ε < η / 2 ∧ ε ∈ Ioo 0 ε₀}, image_mem_map hev, ?_⟩
    rintro _ ⟨ε, ⟨hεR, hε⟩, rfl⟩ _ ⟨ε', ⟨hε'R, hε'⟩, rfl⟩
    rw [hdist ε hε (uε ε') (H.uε_memLp ε' hε') (G ε') (hGae ε' hε')]
    calc lpNorm Ω p (uε ε - uε ε')
        ≤ rate Ω f fε Aε δg K CW ε + rate Ω f fε Aε δg K CW ε' := H.cauchy_bound hε hε'
      _ < η / 2 + η / 2 := add_lt_add hεR hε'R
      _ = η := by ring
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  refine ⟨(L : Pt d → ℝ), Lp.memLp L, ?_⟩
  have h1 : Tendsto (fun ε => dist (G ε) L) (𝓝[>] 0) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hL
  refine h1.congr' ?_
  filter_upwards [(Ioo_mem_nhdsGT H.ε₀_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀)] with ε hε
  exact hdist ε hε (L : Pt d → ℝ) (Lp.memLp L) L (Filter.EventuallyEq.refl _ _)

/-- **Proposition 7, Step 2**: an `L^p` limit of the `u^ε` is a weak solution of (1). -/
theorem limit_isWeakSolution (H : ExistHyp Ω p q a aε f fε uε B Bε Aε δg ε₀ Λ K CW)
    {u : Pt d → ℝ} (hu : MemLp u (ENNReal.ofReal p) (volume.restrict Ω))
    (hconv : Tendsto (fun ε => lpNorm Ω p (uε ε - u)) (𝓝[>] 0) (𝓝 0)) :
    IsWeakSolutionD Ω a f B u := by
  intro φ hφ2 hφ0
  have hΩm : MeasurableSet Ω := H.isOpen.measurableSet
  have hKc : IsCompact (closure Ω) := H.isBounded.isCompact_closure
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr H.isBounded.measure_lt_top.ne
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := H.conj.ennrealOfReal
  obtain ⟨Mh, hMh0, hMh⟩ := exists_hess_bound H.isBounded hφ2
  obtain ⟨Mφ, hMφ⟩ := hKc.exists_bound_of_continuousOn hφ2.continuous.continuousOn
  have hAopa : MemLp (Aop a φ) (ENNReal.ofReal q) (volume.restrict Ω) :=
    memLp_Aop H.isOpen H.isBounded H.a_cont H.a_bound hφ2 _
  set NA := lpNorm Ω q (Aop a φ) with hNA
  set V := (volume Ω).toReal ^ (1 / q) with hV
  have hV0 : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hdiff : ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ Ω, |Aop (aε ε) φ x - Aop a φ x|
      ≤ (Fintype.card (Fin d) : ℝ) ^ 2 * (Aε ε * Mh) := by
    intro ε hε x hx
    have e : Aop (aε ε) φ x - Aop a φ x = ∑ i, ∑ j, (aε ε i j x - a i j x) * hess φ x i j := by
      simp only [Aop, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    calc |∑ i, ∑ j, (aε ε i j x - a i j x) * hess φ x i j|
        ≤ ∑ i, ∑ j, |(aε ε i j x - a i j x) * hess φ x i j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, Aε ε * Mh :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul (H.moll ε hε x hx i j) (hMh x (subset_closure hx) i j)
              (abs_nonneg _) (H.Aε_nonneg ε hε)
      _ = (Fintype.card (Fin d) : ℝ) ^ 2 * (Aε ε * Mh) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- the left-hand sides converge
  have hlim1 : Tendsto (fun ε => ∫ x in Ω, uε ε x * Aop (aε ε) φ x) (𝓝[>] 0)
      (𝓝 (∫ x in Ω, u x * Aop a φ x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbt : Tendsto (fun ε => lpNorm Ω p (uε ε - u) * NA
        + V * K * ((Fintype.card (Fin d) : ℝ) ^ 2 * (Aε ε * Mh))) (𝓝[>] 0) (𝓝 0) := by
      have := (hconv.mul_const NA).add
        (((H.Aε_tendsto.mul_const Mh).const_mul ((Fintype.card (Fin d) : ℝ) ^ 2)).const_mul
          (V * K))
      simpa only [zero_mul, mul_zero, add_zero] using this
    refine squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg _) ?_ hbt
    filter_upwards [(Ioo_mem_nhdsGT H.ε₀_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀)] with ε hε
    have huεLp := H.uε_memLp ε hε
    have haεb : ∀ x ∈ Ω, ∀ i j, |aε ε i j x| ≤ Aε ε + Λ := fun x hx i j => by
      calc |aε ε i j x| = |(aε ε i j x - a i j x) + a i j x| := by rw [sub_add_cancel]
        _ ≤ |aε ε i j x - a i j x| + |a i j x| := abs_add_le _ _
        _ ≤ Aε ε + Λ := add_le_add (H.moll ε hε x hx i j) (H.a_bound x hx i j)
    have hAopε : MemLp (Aop (aε ε) φ) (ENNReal.ofReal q) (volume.restrict Ω) :=
      memLp_Aop H.isOpen H.isBounded (H.aε_cont ε hε) haεb hφ2 _
    have i1 : IntegrableOn (fun x => uε ε x * Aop (aε ε) φ x) Ω := huεLp.integrable_mul hAopε
    have i2 : IntegrableOn (fun x => u x * Aop a φ x) Ω := hu.integrable_mul hAopa
    have i3 : IntegrableOn (fun x => (uε ε x - u x) * Aop a φ x) Ω :=
      (huεLp.sub hu).integrable_mul hAopa
    have i4 : IntegrableOn (fun x => uε ε x * (Aop (aε ε) φ x - Aop a φ x)) Ω :=
      huεLp.integrable_mul (hAopε.sub hAopa)
    have esplit : (∫ x in Ω, uε ε x * Aop (aε ε) φ x) - ∫ x in Ω, u x * Aop a φ x
        = (∫ x in Ω, (uε ε x - u x) * Aop a φ x)
          + ∫ x in Ω, uε ε x * (Aop (aε ε) φ x - Aop a φ x) := by
      rw [← integral_sub i1 i2, ← integral_add i3 i4]
      exact setIntegral_congr_fun hΩm fun x _ => by ring
    rw [Real.norm_eq_abs, esplit]
    have t1 : |∫ x in Ω, (uε ε x - u x) * Aop a φ x| ≤ lpNorm Ω p (uε ε - u) * NA :=
      abs_integral_mul_le_lpNorm H.conj (huεLp.sub hu) hAopa
    have hc0 : 0 ≤ (Fintype.card (Fin d) : ℝ) ^ 2 * (Aε ε * Mh) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (H.Aε_nonneg ε hε) hMh0)
    have t2 : |∫ x in Ω, uε ε x * (Aop (aε ε) φ x - Aop a φ x)|
        ≤ V * K * ((Fintype.card (Fin d) : ℝ) ^ 2 * (Aε ε * Mh)) := by
      calc |∫ x in Ω, uε ε x * (Aop (aε ε) φ x - Aop a φ x)|
          ≤ ∫ x in Ω, |uε ε x| * ((Fintype.card (Fin d) : ℝ) ^ 2 * (Aε ε * Mh)) := by
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le ((H.uε_int hε).abs.mul_const _) ?_
            filter_upwards [ae_restrict_mem hΩm] with x hx
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hdiff ε hε x hx) (abs_nonneg _)
        _ = (∫ x in Ω, |uε ε x|) * ((Fintype.card (Fin d) : ℝ) ^ 2 * (Aε ε * Mh)) :=
            integral_mul_const _ _
        _ ≤ (V * K) * ((Fintype.card (Fin d) : ℝ) ^ 2 * (Aε ε * Mh)) := by
            apply mul_le_mul_of_nonneg_right _ hc0
            calc ∫ x in Ω, |uε ε x| ≤ V * lpNorm Ω p (uε ε) :=
                  integral_abs_le_lpNorm H.isBounded H.conj huεLp
              _ ≤ V * K := mul_le_mul_of_nonneg_left (H.uε_bound ε hε) hV0
    calc |(∫ x in Ω, (uε ε x - u x) * Aop a φ x)
          + ∫ x in Ω, uε ε x * (Aop (aε ε) φ x - Aop a φ x)|
        ≤ |∫ x in Ω, (uε ε x - u x) * Aop a φ x|
          + |∫ x in Ω, uε ε x * (Aop (aε ε) φ x - Aop a φ x)| := abs_add_le _ _
      _ ≤ lpNorm Ω p (uε ε - u) * NA
          + V * K * ((Fintype.card (Fin d) : ℝ) ^ 2 * (Aε ε * Mh)) := add_le_add t1 t2
  -- the right-hand sides converge
  have hlim2 : Tendsto (fun ε => (∫ x in Ω, fε ε x * φ x) + Bε ε φ) (𝓝[>] 0)
      (𝓝 ((∫ x in Ω, f x * φ x) + B φ)) := by
    refine Tendsto.add ?_ (H.B_tendsto φ hφ2 hφ0)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbt : Tendsto (fun ε => |Mφ| * ∫ x in Ω, |fε ε x - f x|) (𝓝[>] 0) (𝓝 0) := by
      have := H.fε_tendsto.const_mul |Mφ|
      simpa only [mul_zero] using this
    refine squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg _) ?_ hbt
    filter_upwards [(Ioo_mem_nhdsGT H.ε₀_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀)] with ε hε
    have i1 : IntegrableOn (fun x => fε ε x * φ x) Ω :=
      (H.fε_int ε hε).mul_continuousOn_of_subset hφ2.continuous.continuousOn hΩm hKc
        subset_closure
    have i2 : IntegrableOn (fun x => f x * φ x) Ω :=
      H.f_int.mul_continuousOn_of_subset hφ2.continuous.continuousOn hΩm hKc subset_closure
    rw [Real.norm_eq_abs, ← integral_sub i1 i2]
    calc |∫ x in Ω, (fε ε x * φ x - f x * φ x)| ≤ ∫ x in Ω, |Mφ| * |fε ε x - f x| := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (((H.fε_int ε hε).sub H.f_int).abs.const_mul _) ?_
          filter_upwards [ae_restrict_mem hΩm] with x hx
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm]
          have hφx : |φ x| ≤ |Mφ| := by
            have := hMφ x (subset_closure hx)
            rw [Real.norm_eq_abs] at this
            exact this.trans (le_abs_self _)
          exact mul_le_mul_of_nonneg_right hφx (abs_nonneg _)
      _ = |Mφ| * ∫ x in Ω, |fε ε x - f x| := integral_const_mul _ _
  have heq : (fun ε => ∫ x in Ω, uε ε x * Aop (aε ε) φ x)
      =ᶠ[𝓝[>] 0] (fun ε => (∫ x in Ω, fε ε x * φ x) + Bε ε φ) := by
    filter_upwards [(Ioo_mem_nhdsGT H.ε₀_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀)] with ε hε
    exact H.weak_uε ε hε φ hφ2 hφ0
  exact tendsto_nhds_unique (hlim1.congr' heq) hlim2

end ExistHyp

/-- **Theorem 1, second part (existence and uniqueness, with the rate of Theorem 2).**
There is a unique (a.e.) weak solution `u ∈ L^{d/(d-1)}(Ω)` of the Dirichlet problem (1), and
`‖u^ε - u‖_{L^{d/(d-1)}(Ω)} ≤ R(ε) → 0`. -/
theorem theorem1_weak_solution {p q : ℝ} {a : Fin d → Fin d → Pt d → ℝ}
    {aε : ℝ → Fin d → Fin d → Pt d → ℝ} {f : Pt d → ℝ} {fε uε : ℝ → Pt d → ℝ}
    {B : (Pt d → ℝ) → ℝ} {Bε : ℝ → (Pt d → ℝ) → ℝ} {Aε δg : ℝ → ℝ} {ε₀ Λ K CW : ℝ}
    (H : ExistHyp Ω p q a aε f fε uε B Bε Aε δg ε₀ Λ K CW) :
    ∃ u : Pt d → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ IsWeakSolutionD Ω a f B u ∧
      (∀ v : Pt d → ℝ, IntegrableOn v Ω → IsWeakSolutionD Ω a f B v →
        ∀ᵐ x ∂(volume.restrict Ω), v x = u x) ∧
      (∀ ε ∈ Ioo 0 ε₀, lpNorm Ω p (uε ε - u) ≤ rate Ω f fε Aε δg K CW ε) ∧
      Tendsto (fun ε => lpNorm Ω p (uε ε - u)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨u, hu, hconv⟩ := H.exists_limit
  have hweak := H.limit_isWeakSolution hu hconv
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr H.isBounded.measure_lt_top.ne
  have hu1 : IntegrableOn u Ω := hu.integrable (ENNReal.one_le_ofReal.mpr H.conj.lt.le)
  have hS : SchauderSolvable Ω a := fun ψ hψ => by
    obtain ⟨φ, hφ2, hφ0, hφeq, -⟩ := H.direct ψ hψ
    exact ⟨φ, hφ2, hφ0, hφeq⟩
  refine ⟨u, hu, hweak, fun v hv hvw => weak_solution_unique H.isOpen H.isBounded hS hv hu1 hvw
    hweak, fun ε hε => ?_, hconv⟩
  have H2 : Thm2Hyp Ω p q a (aε ε) f (fε ε) u (uε ε) B (Bε ε) (Aε ε) (δg ε) K CW :=
    { isOpen := H.isOpen
      isBounded := H.isBounded
      conj := H.conj
      Aε_nonneg := H.Aε_nonneg ε hε
      CW_nonneg := H.CW_nonneg
      moll := H.moll ε hε
      uε_memLp := H.uε_memLp ε hε
      uε_bound := H.uε_bound ε hε
      u_int := hu1
      f_int := H.f_int
      fε_int := H.fε_int ε hε
      weak_u := hweak
      weak_uε := H.weak_uε ε hε
      direct := fun ψ hψ => by
        obtain ⟨φ, hφ2, hφ0, hφeq, hφhess, hφsup, hφB⟩ := H.direct ψ hψ
        exact ⟨φ, hφ2, hφ0, hφeq, hφhess, hφsup, hφB ε hε⟩ }
  exact theorem2 H2 (H.aε_cont ε hε) (H.uε_int hε) hu (H.δg_nonneg ε hε)

/-- **Theorem 1, second part.** Under the inputs `ExistHyp`, the uniform interior Hölder estimate
for the `u^ε` near `K` and Proposition 1 for the weak solution (a Hölder representative near `K`),
there is a unique weak solution `u ∈ L^{d/(d-1)}(Ω)` of (1), with `‖u^ε - u‖_{L^{d/(d-1)}} ≤ R(ε)`,
and `u^ε → u` uniformly on `K`. -/
theorem theorem1_second_part {p q : ℝ} {a : Fin d → Fin d → Pt d → ℝ}
    {aε : ℝ → Fin d → Fin d → Pt d → ℝ} {f : Pt d → ℝ} {fε uε : ℝ → Pt d → ℝ}
    {B : (Pt d → ℝ) → ℝ} {Bε : ℝ → (Pt d → ℝ) → ℝ} {Aε δg : ℝ → ℝ} {ε₀ Λ K CW : ℝ}
    (H : ExistHyp Ω p q a aε f fε uε B Bε Aε δg ε₀ Λ K CW)
    {Kc : Set (Pt d)} {r0 C α : ℝ} (hr0 : 0 < r0) (hα : 0 < α)
    (hKΩ : cthickening r0 Kc ⊆ Ω)
    (hHolU : ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ cthickening r0 Kc, ∀ y ∈ cthickening r0 Kc,
      |uε ε x - uε ε y| ≤ C * dist x y ^ α)
    (hProp1 : ∀ v : Pt d → ℝ, IntegrableOn v Ω → IsWeakSolutionD Ω a f B v →
      ∃ w : Pt d → ℝ, (∀ᵐ x ∂(volume.restrict Ω), w x = v x) ∧
        ∀ x ∈ cthickening r0 Kc, ∀ y ∈ cthickening r0 Kc, |w x - w y| ≤ C * dist x y ^ α) :
    ∃ u : Pt d → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ IsWeakSolutionD Ω a f B u ∧
      (∀ v : Pt d → ℝ, IntegrableOn v Ω → IsWeakSolutionD Ω a f B v →
        ∀ᵐ x ∂(volume.restrict Ω), v x = u x) ∧
      (∀ ε ∈ Ioo 0 ε₀, lpNorm Ω p (uε ε - u) ≤ rate Ω f fε Aε δg K CW ε) ∧
      ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ Kc, |uε ε x - u x| < η := by
  obtain ⟨u, hu, hweak, huniq, hrate, hconv⟩ := theorem1_weak_solution H
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr H.isBounded.measure_lt_top.ne
  have hu1 : IntegrableOn u Ω := hu.integrable (ENNReal.one_le_ofReal.mpr H.conj.lt.le)
  obtain ⟨w, hwu, hwHol⟩ := hProp1 u hu1 hweak
  have hwu' : w =ᵐ[volume.restrict Ω] u := hwu
  have hwmem : MemLp w (ENNReal.ofReal p) (volume.restrict Ω) := hu.ae_eq hwu'.symm
  have hwweak : IsWeakSolutionD Ω a f B w := fun φ hφ2 hφ0 => by
    rw [← hweak φ hφ2 hφ0]
    exact integral_congr_ae (hwu'.mono fun x hx => by simp only [hx])
  have hlp : ∀ ε, lpNorm Ω p (uε ε - w) = lpNorm Ω p (uε ε - u) := fun ε => by
    unfold lpNorm
    congr 1
    exact integral_congr_ae (hwu'.mono fun x hx => by simp only [Pi.sub_apply, hx])
  refine ⟨w, hwmem, hwweak, fun v hv hvw =>
    Filter.EventuallyEq.trans (huniq v hv hvw) hwu'.symm,
    fun ε hε => by rw [hlp]; exact hrate ε hε, ?_⟩
  have hint : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun x => uε ε x - w x) Ω := by
    filter_upwards [(Ioo_mem_nhdsGT H.ε₀_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀)] with ε hε
    exact (H.uε_int hε).sub (hwmem.integrable (ENNReal.one_le_ofReal.mpr H.conj.lt.le))
  have hL1 : Tendsto (fun ε => ∫ x in Ω, |uε ε x - w x|) (𝓝[>] 0) (𝓝 0) := by
    have hbt : Tendsto (fun ε => (volume Ω).toReal ^ (1 / q) * lpNorm Ω p (uε ε - u))
        (𝓝[>] 0) (𝓝 0) := by
      have := hconv.const_mul ((volume Ω).toReal ^ (1 / q))
      simpa only [mul_zero] using this
    refine squeeze_zero' (Eventually.of_forall fun ε =>
      setIntegral_nonneg_of_ae (ae_of_all _ fun _ => abs_nonneg _)) ?_ hbt
    filter_upwards [(Ioo_mem_nhdsGT H.ε₀_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀)] with ε hε
    rw [← hlp ε]
    exact integral_abs_le_lpNorm H.isBounded H.conj ((H.uε_memLp ε hε).sub hwmem)
  exact tendsto_locUnif_of_L1 hr0 hα hKΩ hint hHolU hwHol hL1

end DoubleDiv
