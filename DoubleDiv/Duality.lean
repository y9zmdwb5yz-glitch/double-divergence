module

public import Mathlib
public import DoubleDiv.Defs
public import DoubleDiv.Theorem2

@[expose] public section

/-!
# The duality step of Theorem 2

`lpNorm_le_of_dual`: if `w ∈ L^p(Ω)` and `|∫_Ω w ψ| ≤ B ‖ψ‖_{L^q(Ω)}` for every smooth `ψ`
(`p`, `q` conjugate), then `‖w‖_{L^p(Ω)} ≤ B`. This is the step "since `C^α(Ω̄)` is dense in
`L^d(Ω)`, (6) follows by duality" of the proof of Theorem 2.

`theorem2` combines it with `theorem2_dual`.
-/

open Set Filter Topology Metric MeasureTheory Bornology Finset
open scoped ENNReal

noncomputable section

namespace DoubleDiv

variable {d : ℕ} {Ω : Set (Pt d)}

/-- `lpNorm` is the real value of Mathlib's `eLpNorm`. -/
lemma lpNorm_eq_toReal {q : ℝ} (hq : 0 < q) {f : Pt d → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict Ω)) :
    lpNorm Ω q f = (eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)).toReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)]
  simp only [lpNorm, Real.norm_eq_abs, one_div]

/-- Hölder's inequality for `lpNorm`. -/
lemma abs_integral_mul_le_lpNorm {p q : ℝ} (hpq : p.HolderConjugate q) {w g : Pt d → ℝ}
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict Ω))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict Ω)) :
    |∫ x in Ω, w x * g x| ≤ lpNorm Ω p w * lpNorm Ω q g := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict Ω) hpq hw hg
  simp only [Real.norm_eq_abs] at h
  calc |∫ x in Ω, w x * g x| ≤ ∫ x in Ω, |w x * g x| := abs_integral_le_integral_abs
    _ = ∫ x in Ω, |w x| * |g x| := by simp only [abs_mul]
    _ ≤ _ := h

/-- Minkowski's inequality for `lpNorm`. -/
lemma lpNorm_add_le {q : ℝ} (hq : 1 ≤ q) {f g : Pt d → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict Ω))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict Ω)) :
    lpNorm Ω q (f + g) ≤ lpNorm Ω q f + lpNorm Ω q g := by
  have hq0 : 0 < q := by linarith
  rw [lpNorm_eq_toReal hq0 (hf.add hg), lpNorm_eq_toReal hq0 hf, lpNorm_eq_toReal hq0 hg,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq))

lemma lpNorm_neg_sub (q : ℝ) (f g : Pt d → ℝ) : lpNorm Ω q (f - g) = lpNorm Ω q (g - f) := by
  simp only [lpNorm, Pi.sub_apply, abs_sub_comm]

/-- `‖c‖_{L^q(Ω)}` for a constant bound. -/
lemma lpNorm_le_of_bound {q : ℝ} (hq : 0 < q) (hΩm : MeasurableSet Ω) (hΩb : IsBounded Ω)
    {f : Pt d → ℝ} {η : ℝ} (hη : 0 ≤ η) (hf : ∀ x ∈ Ω, |f x| ≤ η)
    (hfm : AEStronglyMeasurable f (volume.restrict Ω)) :
    lpNorm Ω q f ≤ η * (volume Ω).toReal ^ (1 / q) := by
  have hconst : IntegrableOn (fun _ : Pt d => η ^ q) Ω :=
    integrableOn_const hΩb.measure_lt_top.ne
  have hmeas : AEStronglyMeasurable (fun x => |f x| ^ q) (volume.restrict Ω) :=
    (hfm.norm.aemeasurable.pow_const q).aestronglyMeasurable.congr
      (ae_of_all _ fun x => by simp only [Real.norm_eq_abs])
  have hfq : IntegrableOn (fun x => |f x| ^ q) Ω := by
    refine Integrable.mono' hconst hmeas (ae_restrict_of_forall_mem hΩm fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hf x hx) hq.le
  have hint : ∫ x in Ω, |f x| ^ q ≤ ∫ _ in Ω, η ^ q :=
    setIntegral_mono_on hfq hconst hΩm fun x hx =>
      Real.rpow_le_rpow (abs_nonneg _) (hf x hx) hq.le
  rw [setIntegral_const, smul_eq_mul, Measure.real] at hint
  unfold lpNorm
  calc (∫ x in Ω, |f x| ^ q) ^ (1 / q) ≤ ((volume Ω).toReal * η ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (setIntegral_nonneg hΩm fun _ _ => by positivity) hint (by positivity)
    _ = η * (volume Ω).toReal ^ (1 / q) := by
        rw [Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hη _),
          ← Real.rpow_mul hη, mul_one_div_cancel hq.ne', Real.rpow_one, mul_comm]

/-- **Density of smooth functions in `L^q(Ω)`.** -/
lemma exists_smooth_lpNorm_sub_le (hΩo : IsOpen Ω) (hΩb : IsBounded Ω) {q : ℝ} (hq : 1 ≤ q)
    {g : Pt d → ℝ} (hg : MemLp g (ENNReal.ofReal q) (volume.restrict Ω)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      MemLp ψ (ENNReal.ofReal q) (volume.restrict Ω) ∧ lpNorm Ω q (g - ψ) ≤ δ := by
  have hq0 : 0 < q := by linarith
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  -- a bounded continuous approximation
  obtain ⟨b, hb, hbmem⟩ := hg.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofReal_ne_top
    (ε := ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hgb : lpNorm Ω q (g - b) ≤ δ / 2 := by
    rw [lpNorm_eq_toReal hq0 (hg.sub hbmem)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb
  -- a smooth uniform approximation of `b` on `Ω̄`
  set V := (volume Ω).toReal ^ (1 / q) with hV
  have hV0 : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set η := δ / (2 * (V + 1)) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨ψ, hψ, hψb⟩ := exists_smooth_approx hΩb.isCompact_closure
    (b.continuous.continuousOn) hηpos
  have hψmem : MemLp ψ (ENNReal.ofReal q) (volume.restrict Ω) :=
    memLp_of_continuous hΩm hΩb hψ.continuous _
  have hbψ : lpNorm Ω q ((b : Pt d → ℝ) - ψ) ≤ η * V :=
    lpNorm_le_of_bound hq0 hΩm hΩb hηpos.le
      (fun x hx => by simpa using (hψb x (subset_closure hx)).le)
      ((b.continuous.sub hψ.continuous).aestronglyMeasurable)
  refine ⟨ψ, hψ, hψmem, ?_⟩
  have hsplit : g - ψ = (g - b) + ((b : Pt d → ℝ) - ψ) := by abel
  rw [hsplit]
  calc lpNorm Ω q ((g - b) + ((b : Pt d → ℝ) - ψ))
      ≤ lpNorm Ω q (g - b) + lpNorm Ω q ((b : Pt d → ℝ) - ψ) :=
        lpNorm_add_le hq (hg.sub hbmem) (hbmem.sub hψmem)
    _ ≤ δ / 2 + η * V := add_le_add hgb hbψ
    _ ≤ δ / 2 + δ / 2 := by
        gcongr
        rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    _ = δ := by ring

/-- **The duality step.** If `w ∈ L^p(Ω)` and `|∫_Ω w ψ| ≤ B ‖ψ‖_{L^q(Ω)}` for all smooth `ψ`,
then `‖w‖_{L^p(Ω)} ≤ B`. -/
theorem lpNorm_le_of_dual (hΩo : IsOpen Ω) (hΩb : IsBounded Ω) {p q : ℝ}
    (hpq : p.HolderConjugate q) {w : Pt d → ℝ}
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict Ω)) {B : ℝ} (hB : 0 ≤ B)
    (hdual : ∀ ψ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      |∫ x in Ω, w x * ψ x| ≤ B * lpNorm Ω q ψ) :
    lpNorm Ω p w ≤ B := by
  have hp1 : 1 < p := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hconj : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hpq' : (p - 1) * q = p := hpq.sub_one_mul_conj
  -- the extremal test function `sgn(w) |w|^{p-1}`
  set F : ℝ → ℝ := fun t => if 0 ≤ t then |t| ^ (p - 1) else -(|t| ^ (p - 1)) with hF
  have hFmeas : Measurable F := by
    refine Measurable.ite measurableSet_Ici ?_ ?_
    · exact continuous_abs.measurable.pow_const _
    · show Measurable (-fun t : ℝ => |t| ^ (p - 1))
      exact (continuous_abs.measurable.pow_const (p - 1)).neg
  set ψs : Pt d → ℝ := fun x => F (w x) with hψs
  have hwψ : ∀ x, w x * ψs x = |w x| ^ p := by
    intro x
    simp only [hψs, hF]
    have e : |w x| ^ p = |w x| * |w x| ^ (p - 1) := by
      rw [← Real.rpow_one_add' (abs_nonneg _) (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]
      congr 1; ring
    split_ifs with h0
    · rw [e, abs_of_nonneg h0]
    · rw [e, abs_of_neg (not_le.mp h0)]; ring
  have habsψ : ∀ x, |ψs x| = |w x| ^ (p - 1) := by
    intro x
    simp only [hψs, hF]
    split_ifs
    · exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [abs_neg]; exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have hψq : ∀ x, |ψs x| ^ q = |w x| ^ p := by
    intro x
    rw [habsψ, ← Real.rpow_mul (abs_nonneg _), hpq']
  -- `ψs ∈ L^q(Ω)`
  have hψmem : MemLp ψs (ENNReal.ofReal q) (volume.restrict Ω) := by
    have h1 := hw.norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (Or.inl (ENNReal.ofReal_pos.mpr hp0).ne') ENNReal.ofReal_ne_top
    have h2 : ENNReal.ofReal p / ENNReal.ofReal (p - 1) = ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_div_of_pos (by linarith)]
      congr 1
      rw [div_eq_iff (by linarith : p - 1 ≠ 0)]
      linear_combination (-1 : ℝ) * hpq'
    rw [h2, ENNReal.toReal_ofReal (by linarith)] at h1
    refine h1.of_le ((hFmeas.comp_aemeasurable hw.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs]
    rw [habsψ, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  set I := ∫ x in Ω, |w x| ^ p with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg_of_ae (ae_of_all _ fun _ => by positivity)
  have hψnorm : lpNorm Ω q ψs = I ^ (1 / q) := by
    simp only [lpNorm, hψq, hI]
  -- `I ≤ B ‖ψs‖_q`, by approximating `ψs` with smooth functions
  have hkey : I ≤ B * I ^ (1 / q) := by
    rw [← hψnorm]
    have hIψ : I = ∫ x in Ω, w x * ψs x := by simp only [hI, hwψ]
    apply le_of_forall_pos_le_add
    intro ε hε
    set δ := ε / (B + lpNorm Ω p w + 1) with hδ
    have hδpos : 0 < δ := by
      have := lpNorm_nonneg Ω p w; positivity
    obtain ⟨ψ, hψ, hψmem', hψclose⟩ := exists_smooth_lpNorm_sub_le hΩo hΩb hq1.le hψmem hδpos
    have h1 : |∫ x in Ω, w x * ψ x| ≤ B * lpNorm Ω q ψ := hdual ψ hψ
    have h2 : |∫ x in Ω, w x * (ψs - ψ) x| ≤ lpNorm Ω p w * lpNorm Ω q (ψs - ψ) :=
      abs_integral_mul_le_lpNorm hpq hw (hψmem.sub hψmem')
    have h3 : lpNorm Ω q ψ ≤ lpNorm Ω q ψs + δ := by
      have := lpNorm_add_le (Ω := Ω) hq1.le hψmem (hψmem'.sub hψmem)
      have hs : ψs + (ψ - ψs) = ψ := by abel
      rw [hs] at this
      rw [lpNorm_neg_sub] at hψclose
      linarith
    have hwint : IntegrableOn w Ω := hw.integrable (ENNReal.one_le_ofReal.mpr hp1.le)
    have hint1 : IntegrableOn (fun x => w x * ψ x) Ω :=
      hwint.mul_continuousOn_of_subset hψ.continuous.continuousOn hΩo.measurableSet
        hΩb.isCompact_closure subset_closure
    have hint2 : IntegrableOn (fun x => w x * ψs x) Ω := by
      have h := hw.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h
      refine h.congr (ae_of_all _ fun x => ?_)
      simp only [Real.norm_eq_abs, hwψ]
    have hsplit : ∫ x in Ω, w x * ψs x
        = (∫ x in Ω, w x * ψ x) + ∫ x in Ω, w x * (ψs - ψ) x := by
      rw [← integral_add hint1 (by
        have := hint2.sub hint1
        refine this.congr (ae_of_all _ fun x => ?_)
        simp only [Pi.sub_apply]; ring)]
      exact setIntegral_congr_fun hΩo.measurableSet fun x _ => by simp only [Pi.sub_apply]; ring
    rw [hIψ, hsplit]
    have hwn := lpNorm_nonneg Ω p w
    calc (∫ x in Ω, w x * ψ x) + ∫ x in Ω, w x * (ψs - ψ) x
        ≤ |∫ x in Ω, w x * ψ x| + |∫ x in Ω, w x * (ψs - ψ) x| :=
          add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ B * lpNorm Ω q ψ + lpNorm Ω p w * lpNorm Ω q (ψs - ψ) := add_le_add h1 h2
      _ ≤ B * (lpNorm Ω q ψs + δ) + lpNorm Ω p w * δ := by gcongr
      _ = B * lpNorm Ω q ψs + δ * (B + lpNorm Ω p w) := by ring
      _ ≤ B * lpNorm Ω q ψs + ε := by
          gcongr
          rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  -- conclude: `I^{1/p} I^{1/q} = I ≤ B I^{1/q}`
  show I ^ (1 / p) ≤ B
  rcases hI0.lt_or_eq with hIpos | hIzero
  · have hsplitI : I = I ^ (1 / p) * I ^ (1 / q) := by
      rw [← Real.rpow_add hIpos, one_div, one_div, hconj, Real.rpow_one]
    have hq_pos : 0 < I ^ (1 / q) := Real.rpow_pos_of_pos hIpos _
    have h2 : I ^ (1 / p) * I ^ (1 / q) ≤ B * I ^ (1 / q) :=
      calc I ^ (1 / p) * I ^ (1 / q) = I := hsplitI.symm
        _ ≤ B * I ^ (1 / q) := hkey
    exact le_of_mul_le_mul_right h2 hq_pos
  · rw [← hIzero, Real.zero_rpow (by positivity)]
    exact hB

/-- **Theorem 2.** Under the inputs `Thm2Hyp`,
`‖u^ε - u‖_{L^{d/(d-1)}(Ω)} ≤ CW (d² Aε K + ‖f^ε - f‖_{L¹(Ω)} + δg)`, which is (6). -/
theorem theorem2 {p q : ℝ} {a aε : Fin d → Fin d → Pt d → ℝ}
    {f fε u uε : Pt d → ℝ} {B Bε : (Pt d → ℝ) → ℝ} {Aε δg K CW : ℝ}
    (H : Thm2Hyp Ω p q a aε f fε u uε B Bε Aε δg K CW)
    (haε : ∀ i j, ContinuousOn (aε i j) Ω)
    (huε : IntegrableOn uε Ω) (hu : MemLp u (ENNReal.ofReal p) (volume.restrict Ω))
    (hδg : 0 ≤ δg) :
    lpNorm Ω p (uε - u)
      ≤ CW * ((Fintype.card (Fin d) : ℝ) ^ 2 * Aε * K + (∫ x in Ω, |fε x - f x|) + δg) := by
  have hK : 0 ≤ K := (lpNorm_nonneg _ _ _).trans H.uε_bound
  have hL1 : 0 ≤ ∫ x in Ω, |fε x - f x| := setIntegral_nonneg_of_ae (ae_of_all _ fun _ => abs_nonneg _)
  apply lpNorm_le_of_dual H.isOpen H.isBounded H.conj (H.uε_memLp.sub hu)
  · have := H.CW_nonneg; have := H.Aε_nonneg; positivity
  · intro ψ hψ
    have := theorem2_dual H haε huε hψ
    simpa only [Pi.sub_apply] using this

end DoubleDiv
