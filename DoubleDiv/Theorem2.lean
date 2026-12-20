module

public import Mathlib
public import DoubleDiv.Theorem3

@[expose] public section

/-!
# Theorem 2: the `L^{d/(d-1)}` regularisation error, by duality

The proof of Theorem 2 tests `u^ε - u` against solutions of the direct problem
`a_{ij} ∂²_{ij} φ = ψ`, `φ = 0` on `∂Ω`, and uses
* the weak formulations (10) of `u` and of the classical solution `u^ε` (integration by parts);
* `‖D²φ‖_{L^d} + ‖φ‖_{L^∞} ≤ C ‖ψ‖_{L^d}` (Gilbarg–Trudinger Lemma 9.17 and Theorem 9.1);
* the trace estimate for the boundary terms;
* the mollifier estimate `|a^ε_{ij} - a_{ij}| ≤ [a_{ij}]_{C^α} ε^α` from (22);
* the uniform bound `‖u^ε‖_{L^{d/(d-1)}} ≤ K` (Lemma 3).

These inputs are the fields of `Thm2Hyp`. The boundary terms of (10) enter only through two
functionals `B, Bε` (the integrals `∫_{∂Ω} g a_{ij} ∂_i φ ν_j`) and the estimate for their
difference.

`theorem2_dual` is the estimate obtained in the proof before the final duality step: the pairing
of `u^ε - u` with every smooth `ψ` is bounded by the right-hand side of (6) times `‖ψ‖_{L^d}`.
`theorem2` then deduces the bound on `‖u^ε - u‖_{L^{d/(d-1)}}` itself.
-/

open Set Filter Topology Metric MeasureTheory Bornology Finset

noncomputable section

namespace DoubleDiv

variable {d : ℕ}

/-- The `L^p(Ω)` norm `(∫_Ω |f|^p)^{1/p}`. -/
def lpNorm (Ω : Set (Pt d)) (p : ℝ) (f : Pt d → ℝ) : ℝ := (∫ x in Ω, |f x| ^ p) ^ (1 / p)

lemma lpNorm_nonneg (Ω : Set (Pt d)) (p : ℝ) (f : Pt d → ℝ) : 0 ≤ lpNorm Ω p f :=
  Real.rpow_nonneg (setIntegral_nonneg_of_ae (ae_of_all _ fun _ => by positivity)) _

/-- The second-order operator `a_{ij} ∂²_{ij} φ`. -/
def Aop (a : Fin d → Fin d → Pt d → ℝ) (φ : Pt d → ℝ) (x : Pt d) : ℝ :=
  ∑ i, ∑ j, a i j x * hess φ x i j

/-- The inputs to the proof of Theorem 2. Here `p = d/(d-1)` and `q = d` are conjugate
exponents, `Aε = max [a_{ij}]_{C^α} ε^α`, `δg = ‖g^ε - g‖_{L^∞(∂Ω)} + Aε ‖g‖_{L^∞(∂Ω)}`,
`K` is the constant of Lemma 3 and `CW` the constant in the `W^{2,d}`, ABP and trace estimates. -/
structure Thm2Hyp (Ω : Set (Pt d)) (p q : ℝ) (a aε : Fin d → Fin d → Pt d → ℝ)
    (f fε u uε : Pt d → ℝ) (B Bε : (Pt d → ℝ) → ℝ) (Aε δg K CW : ℝ) : Prop where
  isOpen : IsOpen Ω
  isBounded : IsBounded Ω
  conj : p.HolderConjugate q
  Aε_nonneg : 0 ≤ Aε
  CW_nonneg : 0 ≤ CW
  /-- the mollifier estimate in (22) -/
  moll : ∀ x ∈ Ω, ∀ i j, |aε i j x - a i j x| ≤ Aε
  uε_memLp : MemLp uε (ENNReal.ofReal p) (volume.restrict Ω)
  /-- Lemma 3 -/
  uε_bound : lpNorm Ω p uε ≤ K
  u_int : IntegrableOn u Ω
  f_int : IntegrableOn f Ω
  fε_int : IntegrableOn fε Ω
  /-- the weak formulation (10) of the Dirichlet problem (1) -/
  weak_u : ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
    ∫ x in Ω, u x * Aop a φ x = (∫ x in Ω, f x * φ x) + B φ
  /-- the classical solution `u^ε` of (23) satisfies (10) (integration by parts) -/
  weak_uε : ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
    ∫ x in Ω, uε x * Aop aε φ x = (∫ x in Ω, fε x * φ x) + Bε φ
  /-- solvability of the direct problem with the `W^{2,d}`, ABP and trace estimates -/
  direct : ∀ ψ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
    ∃ φ : Pt d → ℝ, ContDiff ℝ 2 φ ∧ (∀ x ∈ frontier Ω, φ x = 0) ∧
      (∀ x ∈ Ω, Aop a φ x = ψ x) ∧
      (∀ i j, lpNorm Ω q (fun x => hess φ x i j) ≤ CW * lpNorm Ω q ψ) ∧
      (∀ x ∈ Ω, |φ x| ≤ CW * lpNorm Ω q ψ) ∧
      |Bε φ - B φ| ≤ CW * δg * lpNorm Ω q ψ

/-- A continuous function on `ℝ^d` lies in every `L^p(Ω)`, `Ω` bounded. -/
lemma memLp_of_continuous {Ω : Set (Pt d)} (hΩm : MeasurableSet Ω) (hΩb : IsBounded Ω)
    {g : Pt d → ℝ} (hg : Continuous g) (p : ENNReal) : MemLp g p (volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hΩm fun x hx => hC x (subset_closure hx))

/-- **The core estimate of the proof of Theorem 2.** Let `φ` solve the direct problem
`a_{ij} ∂²_{ij} φ = ψ` in `Ω`, `φ = 0` on `∂Ω`, with the `W^{2,d}` and ABP bounds, and let `u^ε`
satisfy the weak formulation (10) for `(a^ε, f^ε)` tested with `φ`, with boundary term `Bε`. Then
`|∫_Ω u^ε ψ - (∫_Ω f φ + B)| ≤ CW (d² Aε K + ‖f^ε - f‖_{L¹(Ω)} + δg) ‖ψ‖_{L^d(Ω)}`
whenever `|Bε - B| ≤ CW δg ‖ψ‖_{L^d(Ω)}`. No solution `u` of the limit problem is needed. -/
theorem theorem2_core {Ω : Set (Pt d)} {p q : ℝ} {a aε : Fin d → Fin d → Pt d → ℝ}
    {f fε uε : Pt d → ℝ} {Aε δg K CW B Bε : ℝ}
    (hΩo : IsOpen Ω) (hΩb : IsBounded Ω) (hpq : p.HolderConjugate q) (hAε : 0 ≤ Aε)
    (hmoll : ∀ x ∈ Ω, ∀ i j, |aε i j x - a i j x| ≤ Aε)
    (haε : ∀ i j, ContinuousOn (aε i j) Ω)
    (huεLp : MemLp uε (ENNReal.ofReal p) (volume.restrict Ω)) (huεK : lpNorm Ω p uε ≤ K)
    (huε : IntegrableOn uε Ω) (hf : IntegrableOn f Ω) (hfε : IntegrableOn fε Ω)
    {ψ φ : Pt d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hφ2 : ContDiff ℝ 2 φ)
    (hφeq : ∀ x ∈ Ω, Aop a φ x = ψ x)
    (hφhess : ∀ i j, lpNorm Ω q (fun x => hess φ x i j) ≤ CW * lpNorm Ω q ψ)
    (hφsup : ∀ x ∈ Ω, |φ x| ≤ CW * lpNorm Ω q ψ)
    (hweak : ∫ x in Ω, uε x * Aop aε φ x = (∫ x in Ω, fε x * φ x) + Bε)
    (hφB : |Bε - B| ≤ CW * δg * lpNorm Ω q ψ) :
    |(∫ x in Ω, uε x * ψ x) - ((∫ x in Ω, f x * φ x) + B)|
      ≤ CW * ((Fintype.card (Fin d) : ℝ) ^ 2 * Aε * K + (∫ x in Ω, |fε x - f x|) + δg)
        * lpNorm Ω q ψ := by
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hfin : volume Ω < ⊤ := hΩb.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hfin.ne
  have hKc : IsCompact (closure Ω) := hΩb.isCompact_closure
  set Nψ := lpNorm Ω q ψ with hNψdef
  have hNψ : 0 ≤ Nψ := lpNorm_nonneg _ _ _
  have hD2cont : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ2.fderiv_right (m := 1) le_rfl).continuous_fderiv (by norm_num)
  have hhess_cont : ∀ i j, Continuous (fun x => hess φ x i j) := fun i j =>
    (hD2cont.clm_apply continuous_const).clm_apply continuous_const
  have hψc : Continuous ψ := hψ.continuous
  have hφc : Continuous φ := hφ2.continuous
  -- integrability of the products
  have iuεψ : IntegrableOn (fun x => uε x * ψ x) Ω :=
    huε.mul_continuousOn_of_subset hψc.continuousOn hΩm hKc subset_closure
  have ifεφ : IntegrableOn (fun x => fε x * φ x) Ω :=
    hfε.mul_continuousOn_of_subset hφc.continuousOn hΩm hKc subset_closure
  have ifφ : IntegrableOn (fun x => f x * φ x) Ω :=
    hf.mul_continuousOn_of_subset hφc.continuousOn hΩm hKc subset_closure
  -- bounds for the second derivatives of `φ`
  obtain ⟨Mh, hMh⟩ : ∃ Mh, ∀ x ∈ closure Ω, ∀ i j, |hess φ x i j| ≤ Mh := by
    have : ∀ i j, ∃ M, ∀ x ∈ closure Ω, ‖hess φ x i j‖ ≤ M := fun i j =>
      hKc.exists_bound_of_continuousOn (hhess_cont i j).continuousOn
    choose M hM using this
    refine ⟨∑ i, ∑ j, |M i j|, fun x hx i j => ?_⟩
    have h1 : |hess φ x i j| ≤ |M i j| := by
      have := hM i j x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
    have h2 : |M i j| ≤ ∑ j', |M i j'| :=
      Finset.single_le_sum (f := fun j' => |M i j'|) (fun _ _ => abs_nonneg _) (mem_univ j)
    have h3 : ∑ j', |M i j'| ≤ ∑ i', ∑ j', |M i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j', |M i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    linarith
  -- the perturbation `gD = a^ε_{ij} ∂²_{ij} φ - ψ`, bounded on `Ω`
  set gD : Pt d → ℝ := fun x => Aop aε φ x - ψ x with hgD
  have hgD_eq : ∀ x ∈ Ω, gD x = ∑ i, ∑ j, (aε i j x - a i j x) * hess φ x i j := by
    intro x hx
    simp only [hgD, ← hφeq x hx, Aop, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hgD_bd : ∀ x ∈ Ω, |gD x| ≤ Aε * ∑ i, ∑ j, |hess φ x i j| := by
    intro x hx
    rw [hgD_eq x hx, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hmoll x hx i j) (abs_nonneg _)
  have hgD_meas : AEStronglyMeasurable gD (volume.restrict Ω) := by
    have hA : ContinuousOn (fun x => ∑ i, ∑ j, aε i j x * hess φ x i j) Ω :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (haε i j).mul (hhess_cont i j).continuousOn
    have : ContinuousOn gD Ω := hA.sub hψc.continuousOn
    exact this.aestronglyMeasurable hΩm
  have iuεgD : IntegrableOn (fun x => gD x * uε x) Ω := by
    refine Integrable.bdd_mul (c := Aε * ((Fintype.card (Fin d) : ℝ) ^ 2 * |Mh|)) huε hgD_meas ?_
    refine ae_restrict_of_forall_mem hΩm fun x hx => ?_
    rw [Real.norm_eq_abs]
    refine (hgD_bd x hx).trans (mul_le_mul_of_nonneg_left ?_ hAε)
    calc ∑ i, ∑ j, |hess φ x i j| ≤ ∑ _i : Fin d, ∑ _j : Fin d, |Mh| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            (hMh x (subset_closure hx) i j).trans (le_abs_self _)
      _ = (Fintype.card (Fin d) : ℝ) ^ 2 * |Mh| := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- the duality identity of the proof of Theorem 2
  have hwuε : (∫ x in Ω, uε x * ψ x) + (∫ x in Ω, gD x * uε x)
      = (∫ x in Ω, fε x * φ x) + Bε := by
    rw [← hweak, ← integral_add iuεψ iuεgD]
    refine setIntegral_congr_fun hΩm fun x _ => ?_
    simp only [hgD]; ring
  have hident : (∫ x in Ω, uε x * ψ x) - ((∫ x in Ω, f x * φ x) + B)
      = (∫ x in Ω, (fε x - f x) * φ x) + (Bε - B) - ∫ x in Ω, gD x * uε x := by
    have e2 : ∫ x in Ω, (fε x - f x) * φ x = (∫ x in Ω, fε x * φ x) - ∫ x in Ω, f x * φ x := by
      rw [← integral_sub ifεφ ifφ]
      exact setIntegral_congr_fun hΩm fun x _ => by ring
    rw [e2]
    linarith
  -- estimate of the source term
  have hT2 : |∫ x in Ω, (fε x - f x) * φ x| ≤ CW * Nψ * ∫ x in Ω, |fε x - f x| := by
    rw [← integral_const_mul]
    calc |∫ x in Ω, (fε x - f x) * φ x| ≤ ∫ x in Ω, |(fε x - f x) * φ x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in Ω, CW * Nψ * |fε x - f x| := by
          refine setIntegral_mono_on ?_ ?_ hΩm fun x hx => ?_
          · exact (ifεφ.sub ifφ).abs.congr (ae_restrict_of_forall_mem hΩm fun x _ => by
              simp only [Pi.sub_apply, sub_mul])
          · exact ((hfε.sub hf).abs.const_mul _)
          · rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hφsup x hx) (abs_nonneg _)
  -- estimate of the coefficient term, by Hölder's inequality
  have hHolder : ∀ i j, ∫ x in Ω, |uε x| * |hess φ x i j| ≤ K * (CW * Nψ) := by
    intro i j
    have hp0 : 0 ≤ ∫ x in Ω, |uε x| ^ p := setIntegral_nonneg hΩm fun x _ => by positivity
    have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict Ω) hpq
      (f := fun x => |uε x|) (g := fun x => |hess φ x i j|)
      (ae_of_all _ fun x => abs_nonneg _) (ae_of_all _ fun x => abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using huεLp.norm)
      (by simpa [Real.norm_eq_abs] using
        (memLp_of_continuous hΩm hΩb (hhess_cont i j) (ENNReal.ofReal q)).norm)
    have h2 : (∫ x in Ω, |uε x| ^ p) ^ (1 / p) = lpNorm Ω p uε := rfl
    have h3 : (∫ x in Ω, |hess φ x i j| ^ q) ^ (1 / q) = lpNorm Ω q (fun x => hess φ x i j) := rfl
    rw [h2, h3] at h1
    calc ∫ x in Ω, |uε x| * |hess φ x i j| ≤ lpNorm Ω p uε * lpNorm Ω q (fun x => hess φ x i j) := h1
      _ ≤ K * (CW * Nψ) := mul_le_mul huεK (hφhess i j) (lpNorm_nonneg _ _ _)
          ((lpNorm_nonneg _ _ _).trans huεK)
  have hT1 : |∫ x in Ω, gD x * uε x|
      ≤ CW * Nψ * ((Fintype.card (Fin d) : ℝ) ^ 2 * Aε * K) := by
    have iterm : ∀ i j, IntegrableOn (fun x => |uε x| * |hess φ x i j|) Ω := fun i j =>
      IntegrableOn.mul_continuousOn_of_subset huε.abs (hhess_cont i j).abs.continuousOn hΩm hKc
        subset_closure
    calc |∫ x in Ω, gD x * uε x| ≤ ∫ x in Ω, |gD x * uε x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Ω, Aε * ∑ i, ∑ j, |uε x| * |hess φ x i j| := by
          refine setIntegral_mono_on iuεgD.abs ?_ hΩm fun x hx => ?_
          · exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
              iterm i j).const_mul _
          · rw [abs_mul, mul_comm]
            calc |uε x| * |gD x| ≤ |uε x| * (Aε * ∑ i, ∑ j, |hess φ x i j|) :=
                  mul_le_mul_of_nonneg_left (hgD_bd x hx) (abs_nonneg _)
              _ = Aε * ∑ i, ∑ j, |uε x| * |hess φ x i j| := by
                  rw [mul_left_comm, Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
      _ = Aε * ∑ i, ∑ j, ∫ x in Ω, |uε x| * |hess φ x i j| := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ =>
            integrable_finsetSum _ fun j _ => iterm i j]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => iterm i j]
      _ ≤ Aε * ∑ _i : Fin d, ∑ _j : Fin d, K * (CW * Nψ) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hHolder i j) hAε
      _ = CW * Nψ * ((Fintype.card (Fin d) : ℝ) ^ 2 * Aε * K) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hident]
  calc |(∫ x in Ω, (fε x - f x) * φ x) + (Bε - B) - ∫ x in Ω, gD x * uε x|
      ≤ |∫ x in Ω, (fε x - f x) * φ x| + |Bε - B| + |∫ x in Ω, gD x * uε x| := by
        have := abs_sub ((∫ x in Ω, (fε x - f x) * φ x) + (Bε - B)) (∫ x in Ω, gD x * uε x)
        have := abs_add_le (∫ x in Ω, (fε x - f x) * φ x) (Bε - B)
        linarith
    _ ≤ CW * Nψ * (∫ x in Ω, |fε x - f x|) + CW * δg * Nψ
        + CW * Nψ * ((Fintype.card (Fin d) : ℝ) ^ 2 * Aε * K) := by
        gcongr
    _ = CW * ((Fintype.card (Fin d) : ℝ) ^ 2 * Aε * K + (∫ x in Ω, |fε x - f x|) + δg) * Nψ := by
        ring


/-- **Theorem 2, dual form.** For every smooth `ψ`,
`|∫_Ω (u^ε - u) ψ| ≤ CW (d² Aε K + ‖f^ε - f‖_{L¹(Ω)} + δg) ‖ψ‖_{L^d(Ω)}`.
This is the estimate obtained in the proof of Theorem 2 before the final duality step. -/
theorem theorem2_dual {Ω : Set (Pt d)} {p q : ℝ} {a aε : Fin d → Fin d → Pt d → ℝ}
    {f fε u uε : Pt d → ℝ} {B Bε : (Pt d → ℝ) → ℝ} {Aε δg K CW : ℝ}
    (H : Thm2Hyp Ω p q a aε f fε u uε B Bε Aε δg K CW)
    (haε : ∀ i j, ContinuousOn (aε i j) Ω)
    (huε : IntegrableOn uε Ω)
    {ψ : Pt d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) :
    |∫ x in Ω, (uε x - u x) * ψ x|
      ≤ CW * ((Fintype.card (Fin d) : ℝ) ^ 2 * Aε * K + (∫ x in Ω, |fε x - f x|) + δg)
        * lpNorm Ω q ψ := by
  have hΩm : MeasurableSet Ω := H.isOpen.measurableSet
  have hKc : IsCompact (closure Ω) := H.isBounded.isCompact_closure
  obtain ⟨φ, hφ2, hφ0, hφeq, hφhess, hφsup, hφB⟩ := H.direct ψ hψ
  have hcore := theorem2_core H.isOpen H.isBounded H.conj H.Aε_nonneg H.moll haε H.uε_memLp
    H.uε_bound huε H.f_int H.fε_int hψ hφ2 hφeq hφhess hφsup (H.weak_uε φ hφ2 hφ0) hφB
  have hwu : ∫ x in Ω, u x * ψ x = (∫ x in Ω, f x * φ x) + B φ := by
    rw [← H.weak_u φ hφ2 hφ0]
    exact setIntegral_congr_fun hΩm fun x hx => by simp only [hφeq x hx]
  have iuεψ : IntegrableOn (fun x => uε x * ψ x) Ω :=
    huε.mul_continuousOn_of_subset hψ.continuous.continuousOn hΩm hKc subset_closure
  have iuψ : IntegrableOn (fun x => u x * ψ x) Ω :=
    H.u_int.mul_continuousOn_of_subset hψ.continuous.continuousOn hΩm hKc subset_closure
  have e1 : ∫ x in Ω, (uε x - u x) * ψ x = (∫ x in Ω, uε x * ψ x) - ∫ x in Ω, u x * ψ x := by
    rw [← integral_sub iuεψ iuψ]
    exact setIntegral_congr_fun hΩm fun x _ => by ring
  rw [e1, hwu]
  exact hcore

end DoubleDiv
