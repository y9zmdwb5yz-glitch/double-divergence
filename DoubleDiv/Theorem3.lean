module

public import Mathlib
public import DoubleDiv.Consistency

@[expose] public section

/-!
# Theorem 3: convergence of the mollification-free (discrete adjoint) scheme

We prove the first assertion of Theorem 3: the solutions `u_h` of the discrete adjoint scheme (32)
satisfy `h^d ∑_{x ∈ N_h} u_h(x) θ(x) → ∫_Ω u θ` for every `θ ∈ C(Ω̄)`.

Classical elliptic theory enters through a single hypothesis, `SchauderSolvable`: the direct
Dirichlet problem `a_{ij} ∂²_{ij} φ = ψ` in `Ω`, `φ = 0` on `∂Ω`, has a `C²` solution for smooth
`ψ`. Under the assumptions of Theorem 3 (`∂Ω ∈ C^{2,α}`, `a_{ij} ∈ C^α`, uniform ellipticity) this
is Gilbarg–Trudinger, Theorem 6.14, combined with the extension Lemma 6.37. It is the only place
where the regularity of `∂Ω` and the Hölder continuity of `A` are used (cf. Remark 7).

The paper identifies the limit through weak-* compactness of the measures `μ_h`; here we argue
directly: the convergence holds for test functions of the form `a_{ij} ∂²_{ij} φ`, which are dense
by `SchauderSolvable` and Stone–Weierstrass, and the uniform `ℓ¹` bound (34) does the rest.
-/

open Set Filter Topology Metric MeasureTheory Bornology Finset
open scoped ENNReal

noncomputable section

namespace DoubleDiv

variable {d : ℕ}

/-! ### Cells (Definition 2) -/

/-- The cell `Q_h(x) = x + [-h/2, h/2)^d` of the node `k`. -/
def cell (h : ℝ) (k : Node d) : Set (Pt d) :=
  Set.pi Set.univ (fun i => Set.Ico (pos h k i - h / 2) (pos h k i + h / 2))

/-- The node whose cell contains `z`. -/
def nodeOf (h : ℝ) (z : Pt d) : Node d := fun i => ⌊z i / h + 1 / 2⌋

lemma mem_cell_iff {h : ℝ} (hh : 0 < h) (z : Pt d) (k : Node d) :
    z ∈ cell h k ↔ k = nodeOf h z := by
  simp only [cell, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
  constructor
  · intro hz
    funext i
    obtain ⟨h1, h2⟩ := hz i
    simp only [nodeOf, pos] at h1 h2 ⊢
    symm
    rw [Int.floor_eq_iff]
    have e1 : (k i : ℝ) - 1 / 2 ≤ z i / h := by rw [le_div_iff₀ hh]; nlinarith
    have e2 : z i / h < (k i : ℝ) + 1 / 2 := by rw [div_lt_iff₀ hh]; nlinarith
    exact ⟨by linarith, by linarith⟩
  · rintro rfl i
    simp only [nodeOf, pos]
    have h1 := Int.floor_le (z i / h + 1 / 2)
    have h2 := Int.lt_floor_add_one (z i / h + 1 / 2)
    set n := ⌊z i / h + 1 / 2⌋
    have h1' : ((n : ℝ) - 1 / 2) * h ≤ z i := by
      rw [← le_div_iff₀ hh]; linarith
    have h2' : z i < ((n : ℝ) + 1 / 2) * h := by
      rw [← div_lt_iff₀ hh]; linarith
    constructor <;> nlinarith

lemma mem_cell_nodeOf {h : ℝ} (hh : 0 < h) (z : Pt d) : z ∈ cell h (nodeOf h z) :=
  (mem_cell_iff hh z _).mpr rfl

lemma dist_pos_nodeOf_le {h : ℝ} (hh : 0 < h) (z : Pt d) : dist (pos h (nodeOf h z)) z ≤ h / 2 := by
  have hz := mem_cell_nodeOf hh z
  simp only [cell, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at hz
  rw [dist_pi_le_iff (by positivity)]
  intro i
  obtain ⟨h1, h2⟩ := hz i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

lemma measurableSet_cell (h : ℝ) (k : Node d) : MeasurableSet (cell h k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_cell {h : ℝ} (hh : 0 ≤ h) (k : Node d) :
    volume (cell h k) = ENNReal.ofReal h ^ d := by
  rw [cell, Real.volume_pi_Ico]
  have : ∀ i, pos h k i + h / 2 - (pos h k i - h / 2) = h := fun i => by ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma cell_disjoint {h : ℝ} (hh : 0 < h) {k k' : Node d} (hkk : k ≠ k') :
    Disjoint (cell h k) (cell h k') :=
  Set.disjoint_left.mpr fun z hz hz' =>
    hkk (((mem_cell_iff hh z k).mp hz).trans ((mem_cell_iff hh z k').mp hz').symm)

lemma cell_subset {Ω : Set (Pt d)} (hΩb : IsBounded Ω) {h : ℝ} (hh : 0 < h) {k : Node d}
    (hk : k ∈ intF Ω h) : cell h k ⊆ Ω := by
  intro z hz
  apply mem_of_intF hΩb hh hk
  intro i
  simp only [cell, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at hz
  obtain ⟨h1, h2⟩ := hz i
  rw [abs_le]
  constructor <;> linarith

/-- At most one cell contains a given point. -/
lemma sum_indicator_cell {h : ℝ} (hh : 0 < h) (S : Finset (Node d)) (g : Node d → Pt d → ℝ)
    (z : Pt d) :
    ∑ k ∈ S, (cell h k).indicator (g k) z = if nodeOf h z ∈ S then g (nodeOf h z) z else 0 := by
  have : ∀ k, (cell h k).indicator (g k) z = if k = nodeOf h z then g k z else 0 := by
    intro k
    by_cases hk : k = nodeOf h z
    · rw [if_pos hk, Set.indicator_of_mem ((mem_cell_iff hh z k).mpr hk)]
    · rw [if_neg hk, Set.indicator_of_notMem (fun hz => hk ((mem_cell_iff hh z k).mp hz))]
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_ite_eq']

/-- `#Ω°_h · h^d ≤ |Ω|`: the cells of the interior nodes are disjoint subsets of `Ω`. -/
lemma card_intF_mul_le {Ω : Set (Pt d)} (hΩb : IsBounded Ω) {h : ℝ} (hh : 0 < h) :
    ((intF Ω h).card : ℝ) * h ^ d ≤ (volume Ω).toReal := by
  have hfin : volume Ω < ∞ := hΩb.measure_lt_top
  have hU : volume (⋃ k ∈ intF Ω h, cell h k) = ∑ k ∈ intF Ω h, volume (cell h k) :=
    measure_biUnion_finset (fun k _ k' _ hkk => cell_disjoint hh hkk)
      (fun k _ => measurableSet_cell h k)
  have hsub : (⋃ k ∈ intF Ω h, cell h k) ⊆ Ω :=
    Set.iUnion₂_subset fun k hk => cell_subset hΩb hh hk
  have hle : ∑ k ∈ intF Ω h, volume (cell h k) ≤ volume Ω := hU ▸ measure_mono hsub
  have := ENNReal.toReal_mono hfin.ne hle
  rw [ENNReal.toReal_sum (fun k _ => by
    rw [volume_cell hh.le]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)] at this
  simp only [volume_cell hh.le, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le,
    Finset.sum_const, nsmul_eq_mul] at this
  exact this

/-! ### Cell averages of the source term -/

/-- The cell averages `f_h(x) = h^{-d} ∫_{Q_h(x)} f̃` of Section 4 (`f̃` = extension by zero). -/
def cellAvg (Ω : Set (Pt d)) (f : Pt d → ℝ) (h : ℝ) (k : Node d) : ℝ :=
  (∫ z in cell h k, Ω.indicator f z) / h ^ d

lemma abs_indicator_le {Ω : Set (Pt d)} {f : Pt d → ℝ} {F : ℝ} (hF : 0 ≤ F)
    (hfb : ∀ x ∈ Ω, |f x| ≤ F) (z : Pt d) : |Ω.indicator f z| ≤ F := by
  by_cases hz : z ∈ Ω
  · rw [Set.indicator_of_mem hz]; exact hfb z hz
  · rw [Set.indicator_of_notMem hz, abs_zero]; exact hF

lemma abs_cellAvg_le {Ω : Set (Pt d)} {f : Pt d → ℝ} {F : ℝ} (hF : 0 ≤ F)
    (hfb : ∀ x ∈ Ω, |f x| ≤ F) {h : ℝ} (hh : 0 < h) (k : Node d) : |cellAvg Ω f h k| ≤ F := by
  unfold cellAvg
  have hint := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cell h k)
    (f := Ω.indicator f) (C := F)
    (by rw [volume_cell hh.le]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (fun z _ => by rw [Real.norm_eq_abs]; exact abs_indicator_le hF hfb z)
  simp only [Measure.real, volume_cell hh.le, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le,
    Real.norm_eq_abs] at hint
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < h ^ d), div_le_iff₀ (by positivity)]
  exact hint

/-- `‖f_h‖_{ℓ¹_h} ≤ |Ω| ‖f‖_∞` (second inequality in (34)). -/
lemma sum_abs_cellAvg_le {Ω : Set (Pt d)} (hΩb : IsBounded Ω) {f : Pt d → ℝ} {F : ℝ}
    (hF : 0 ≤ F) (hfb : ∀ x ∈ Ω, |f x| ≤ F) {h : ℝ} (hh : 0 < h) :
    h ^ d * ∑ k ∈ intF Ω h, |cellAvg Ω f h k| ≤ F * (volume Ω).toReal := by
  calc h ^ d * ∑ k ∈ intF Ω h, |cellAvg Ω f h k| ≤ h ^ d * ∑ _k ∈ intF Ω h, F :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => abs_cellAvg_le hF hfb hh k)
          (by positivity)
    _ = F * (((intF Ω h).card : ℝ) * h ^ d) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ F * (volume Ω).toReal := mul_le_mul_of_nonneg_left (card_intF_mul_le hΩb hh) hF

/-- Near any point of `Ω`, the node of its cell is eventually an interior node. -/
lemma eventually_nodeOf_mem_intF {Ω : Set (Pt d)} (hΩo : IsOpen Ω) (hΩb : IsBounded Ω)
    {z : Pt d} (hz : z ∈ Ω) : ∀ᶠ h in 𝓝[>] (0 : ℝ), nodeOf h z ∈ intF Ω h := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩo z hz
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < r / 2 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (half_pos hr))
  filter_upwards [h1, eventually_mem_nhdsWithin] with h hlt hpos
  have hpos' : (0 : ℝ) < h := hpos
  rw [mem_intF hΩb hpos']
  intro y hy
  apply hball
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  have hd := dist_pos_nodeOf_le hpos' z
  rw [dist_pi_le_iff (by positivity)] at hd
  have hdi := hd i
  rw [Real.dist_eq] at hdi ⊢
  calc |y i - z i| ≤ |y i - pos h (nodeOf h z) i| + |pos h (nodeOf h z) i - z i| := abs_sub_le _ _ _
    _ ≤ h + h / 2 := add_le_add (hy i) hdi
    _ < r := by linarith

lemma tendsto_pos_nodeOf (z : Pt d) :
    Tendsto (fun h => pos h (nodeOf h z)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hε)]
    with h hpos hlt
  have hpos' : (0 : ℝ) < h := hpos
  calc dist (pos h (nodeOf h z)) z ≤ h / 2 := dist_pos_nodeOf_le hpos' z
    _ < ε := by linarith

/-- A bounded measurable function, extended by zero outside a set of finite measure, is
integrable. -/
lemma integrable_indicator_of_bound {Ω : Set (Pt d)} (hΩm : MeasurableSet Ω)
    (hfin : volume Ω < ⊤) {f : Pt d → ℝ} (hf : Measurable f) {F : ℝ}
    (hfb : ∀ x ∈ Ω, |f x| ≤ F) : Integrable (Ω.indicator f) := by
  have h1 : IntegrableOn f Ω := by
    refine Integrable.mono' (g := fun _ => F) ?_ hf.aestronglyMeasurable ?_
    · exact integrableOn_const hfin.ne
    · exact ae_restrict_of_forall_mem hΩm fun x hx => by
        rw [Real.norm_eq_abs]; exact hfb x hx
  exact h1.integrable_indicator hΩm

set_option maxHeartbeats 600000 in
/-- **Convergence of the source term** in (35): `h^d ∑ φ(x) f_h(x) → ∫_Ω f φ`. -/
lemma source_tendsto {Ω : Set (Pt d)} (hΩo : IsOpen Ω) (hΩb : IsBounded Ω) {f : Pt d → ℝ}
    (hf : Measurable f) {F : ℝ} (hfb : ∀ x ∈ Ω, |f x| ≤ F) {φ : Pt d → ℝ} (hφ : Continuous φ) :
    Tendsto (fun h => h ^ d * ∑ k ∈ intF Ω h, φ (pos h k) * cellAvg Ω f h k) (𝓝[>] 0)
      (𝓝 (∫ x in Ω, f x * φ x)) := by
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hfin : volume Ω < ∞ := hΩb.measure_lt_top
  set fe := Ω.indicator f with hfe
  have hF0 : 0 ≤ |F| := abs_nonneg F
  have hfb' : ∀ x ∈ Ω, |f x| ≤ |F| := fun x hx => (hfb x hx).trans (le_abs_self F)
  have hfe_meas : Measurable fe := hf.indicator hΩm
  have hfe_int : Integrable fe := integrable_indicator_of_bound hΩm hfin hf hfb'
  -- the integrands
  set Φ : ℝ → Pt d → ℝ := fun h z =>
    ∑ k ∈ intF Ω h, (cell h k).indicator (fun z => φ (pos h k) * fe z) z with hΦ
  have hrepr : ∀ h : ℝ, 0 < h →
      h ^ d * ∑ k ∈ intF Ω h, φ (pos h k) * cellAvg Ω f h k = ∫ z, Φ h z := by
    intro h hh
    simp only [hΦ]
    rw [integral_finsetSum _ (fun k _ =>
      (hfe_int.const_mul (φ (pos h k))).indicator (measurableSet_cell h k))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator (measurableSet_cell h k), integral_const_mul]
    unfold cellAvg
    rw [← hfe]
    have : (h ^ d) ≠ 0 := by positivity
    field_simp
  -- a bound for `φ` on `Ω̄`
  obtain ⟨Cφ, hCφ⟩ := (hΩb.isCompact_closure).exists_bound_of_continuousOn hφ.continuousOn
  have hbound : ∀ h : ℝ, 0 < h → ∀ z, ‖Φ h z‖ ≤ |Cφ| * |fe z| := by
    intro h hh z
    simp only [hΦ]
    rw [sum_indicator_cell hh]
    split_ifs with hz
    · rw [Real.norm_eq_abs, abs_mul]
      have := hCφ (pos h (nodeOf h z))
        (subset_closure (intSet_pos_mem hh.le ((mem_intF hΩb hh).mp hz)))
      rw [Real.norm_eq_abs] at this
      exact mul_le_mul_of_nonneg_right (this.trans (le_abs_self _)) (abs_nonneg _)
    · simp only [norm_zero]; positivity
  -- pointwise limit
  have hlim : ∀ z, Tendsto (fun h => Φ h z) (𝓝[>] 0) (𝓝 (φ z * fe z)) := by
    intro z
    by_cases hz : z ∈ Ω
    · have hev := eventually_nodeOf_mem_intF hΩo hΩb hz
      have heq : (fun h => Φ h z) =ᶠ[𝓝[>] (0 : ℝ)] fun h => φ (pos h (nodeOf h z)) * fe z := by
        filter_upwards [hev, eventually_mem_nhdsWithin] with h h1 h2
        have h2' : (0 : ℝ) < h := h2
        simp only [hΦ]
        rw [sum_indicator_cell h2', if_pos h1]
      rw [tendsto_congr' heq]
      exact ((hφ.tendsto z).comp (tendsto_pos_nodeOf z)).mul_const _
    · have h0 : fe z = 0 := Set.indicator_of_notMem hz f
      have : ∀ h, Φ h z = 0 := by
        intro h
        simp only [hΦ]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hzk : z ∈ cell h k
        · rw [Set.indicator_of_mem hzk, h0, mul_zero]
        · rw [Set.indicator_of_notMem hzk]
      simp only [this, h0, mul_zero]
      exact tendsto_const_nhds
  have hmeas : ∀ h, AEStronglyMeasurable (Φ h) volume := by
    intro h
    apply Measurable.aestronglyMeasurable
    simp only [hΦ]
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_const.mul hfe_meas).indicator (measurableSet_cell h k)
  have hDCT := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := 𝓝[>] (0 : ℝ)) (F := Φ) (f := fun z => φ z * fe z) (fun z => |Cφ| * |fe z|)
    (Eventually.of_forall hmeas)
    (eventually_mem_nhdsWithin.mono fun h hh => ae_of_all _ (hbound h hh))
    (hfe_int.abs.const_mul _) (ae_of_all _ hlim)
  have hlimit : ∫ z, φ z * fe z = ∫ x in Ω, f x * φ x := by
    rw [← integral_indicator hΩm]
    congr 1
    funext z
    by_cases hz : z ∈ Ω
    · simp [hfe, Set.indicator_of_mem hz, mul_comm]
    · simp [hfe, Set.indicator_of_notMem hz]
  rw [← hlimit]
  refine (tendsto_congr' ?_).mpr hDCT
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  exact hrepr h hh

/-! ### Density of smooth functions (Stone–Weierstrass) -/

/-- Restrictions to `K` of smooth functions on `ℝ^d`, as a subalgebra of `C(K, ℝ)`. -/
def smoothSubalg (K : Set (Pt d)) : Subalgebra ℝ C(K, ℝ) where
  carrier := {g | ∃ G : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ ∀ x : K, g x = G x}
  mul_mem' := by
    rintro g g' ⟨G, hG, hgG⟩ ⟨G', hG', hgG'⟩
    exact ⟨fun x => G x * G' x, hG.mul hG', fun x => by simp [hgG, hgG']⟩
  one_mem' := ⟨fun _ => 1, contDiff_const, fun x => by simp⟩
  add_mem' := by
    rintro g g' ⟨G, hG, hgG⟩ ⟨G', hG', hgG'⟩
    exact ⟨fun x => G x + G' x, hG.add hG', fun x => by simp [hgG, hgG']⟩
  zero_mem' := ⟨fun _ => 0, contDiff_const, fun x => by simp⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiff_const, fun x => by simp [Algebra.algebraMap_eq_smul_one]⟩

lemma smoothSubalg_separatesPoints (K : Set (Pt d)) : (smoothSubalg K).SeparatesPoints := by
  intro x y hxy
  have : ∃ i, (x : Pt d) i ≠ (y : Pt d) i := by
    by_contra hcon
    push_neg at hcon
    exact hxy (Subtype.ext (funext hcon))
  obtain ⟨i, hi⟩ := this
  refine ⟨fun z => (z : Pt d) i, ⟨⟨fun z => (z : Pt d) i,
    (continuous_apply i).comp continuous_subtype_val⟩,
    ⟨fun z => z i, contDiff_apply ℝ (fun _ : Fin d => ℝ) i, fun z => rfl⟩, rfl⟩, hi⟩

/-- Continuous functions on a compact set are uniform limits of smooth functions. -/
lemma exists_smooth_approx {K : Set (Pt d)} (hK : IsCompact K) {θ : Pt d → ℝ}
    (hθ : ContinuousOn θ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ ∀ x ∈ K, |θ x - ψ x| < ε := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  set θK : C(K, ℝ) := ⟨K.restrict θ, hθ.restrict⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (smoothSubalg K) (smoothSubalg_separatesPoints K)
  have hmem : θK ∈ (smoothSubalg K).topologicalClosure := by rw [hdense]; trivial
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨g, ⟨G, hG, hgG⟩, hdist⟩ := hmem ε hε
  refine ⟨G, hG, fun x hx => ?_⟩
  have := ContinuousMap.dist_apply_le_dist (f := θK) (g := g) ⟨x, hx⟩
  rw [hgG ⟨x, hx⟩, Real.dist_eq] at this
  exact lt_of_le_of_lt this hdist

/-! ### Hypotheses and statement of Theorem 3 -/

/-- Weak solution of the Dirichlet problem (1) with `g ≡ 0` (Definition 1(b)), tested against
`C²` functions on `ℝ^d` that vanish on `∂Ω`. -/
def IsWeakSolution (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (f u : Pt d → ℝ) : Prop :=
  ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
    ∫ x in Ω, u x * ∑ i, ∑ j, a i j x * hess φ x i j = ∫ x in Ω, f x * φ x

/-- **Classical solvability of the direct problem.** For every smooth `ψ` there is `φ ∈ C²(ℝ^d)`
with `a_{ij} ∂²_{ij} φ = ψ` in `Ω` and `φ = 0` on `∂Ω`. Under the hypotheses of Theorem 3
(`∂Ω ∈ C^{2,α}`, `a_{ij} ∈ C^α(Ω̄)` uniformly elliptic) this follows from Gilbarg–Trudinger,
Theorem 6.14 (existence in `C^{2,α}(Ω̄)`) and Lemma 6.37 (extension to `ℝ^d`). -/
def SchauderSolvable (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) : Prop :=
  ∀ ψ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
    ∃ φ : Pt d → ℝ, ContDiff ℝ 2 φ ∧ (∀ x ∈ frontier Ω, φ x = 0) ∧
      ∀ x ∈ Ω, ∑ i, ∑ j, a i j x * hess φ x i j = ψ x

/-- Standing assumptions on `Ω` and `A` in Theorem 3: Assumption A2 without the sign
condition (9), restricted to `Ω`. -/
structure Thm3Hyp (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (lam Lam : ℝ) : Prop where
  isOpen : IsOpen Ω
  isBounded : IsBounded Ω
  lam_pos : 0 < lam
  symm : ∀ x ∈ Ω, ∀ i j, a i j x = a j i x
  ell : ∀ x ∈ Ω, ∀ ξ : Pt d, lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j ∧
    ∑ i, ∑ j, a i j x * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2
  diagDom : ∀ x ∈ Ω, ∀ i, ∑ j ∈ univ.erase i, |a i j x| ≤ a i i x

/-- The quadratic form at a coordinate vector. -/
lemma quadForm_single (A : Fin d → Fin d → ℝ) (i : Fin d) :
    ∑ l, ∑ m, A l m * (Pi.single i (1 : ℝ) : Pt d) l * (Pi.single i (1 : ℝ) : Pt d) m = A i i ∧
    ∑ l, (Pi.single i (1 : ℝ) : Pt d) l ^ 2 = 1 := by
  constructor
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hm; simp [Pi.single_apply, hm]
      · simp
    · intro l _ hl; apply Finset.sum_eq_zero; intro m _; simp [Pi.single_apply, hl]
    · simp
  · rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl; simp [Pi.single_apply, hl]
    · simp

lemma Thm3Hyp.diag_ge {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) {x : Pt d} (hx : x ∈ Ω) (i : Fin d) : lam ≤ a i i x := by
  have := (H.ell x hx (Pi.single i 1)).1
  rw [(quadForm_single (fun l m => a l m x) i).1, (quadForm_single (fun l m => a l m x) i).2,
    mul_one] at this
  exact this

lemma Thm3Hyp.diag_le {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) {x : Pt d} (hx : x ∈ Ω) (i : Fin d) : a i i x ≤ Lam := by
  have := (H.ell x hx (Pi.single i 1)).2
  rw [(quadForm_single (fun l m => a l m x) i).1, (quadForm_single (fun l m => a l m x) i).2,
    mul_one] at this
  exact this

/-- Coefficients are bounded by `Λ` (from ellipticity and diagonal dominance). -/
lemma Thm3Hyp.abs_le {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) {x : Pt d} (hx : x ∈ Ω) (i j : Fin d) : |a i j x| ≤ Lam := by
  by_cases hij : i = j
  · subst hij
    rw [abs_of_pos (lt_of_lt_of_le H.lam_pos (H.diag_ge hx i))]
    exact H.diag_le hx i
  · calc |a i j x| ≤ ∑ j' ∈ univ.erase i, |a i j' x| :=
          Finset.single_le_sum (f := fun j' => |a i j' x|) (fun _ _ => abs_nonneg _)
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      _ ≤ a i i x := H.diagDom x hx i
      _ ≤ Lam := H.diag_le hx i

/-- The hypotheses of Proposition 3 hold on the concrete grid, for `L⁰ = a_{ij} ∂²_{ij}`. -/
lemma Thm3Hyp.stabHyp {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) {i₀ : Fin d} {m M : ℝ}
    (hslab : ∀ x ∈ Ω, m ≤ x i₀ ∧ x i₀ ≤ m + M) {h : ℝ} (hh : 0 < h) :
    StabHyp (gridOf Ω H.isBounded h hh) (C0 a) h lam 0 m M i₀ where
  hh := hh
  hlam := H.lam_pos
  hB := le_rfl
  slab := fun k hk => hslab _ ((mem_nodesF H.isBounded hh).mp hk)
  adm := fun k hk => by
    have hx : pos h k ∈ Ω := intSet_pos_mem hh.le ((mem_intF H.isBounded hh).mp hk)
    exact ⟨fun i j => H.symm _ hx i j, H.diagDom _ hx, le_rfl⟩
  ell := fun k hk =>
    H.diag_ge (intSet_pos_mem hh.le ((mem_intF H.isBounded hh).mp hk)) i₀
  drift := fun k _ => by simp [C0]

/-- The adjoint scheme (32) on the concrete grid, with homogeneous boundary data. -/
def IsAdjointSolution (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (f : Pt d → ℝ) (h : ℝ)
    (u : GridFn d) : Prop :=
  (∀ k, k ∉ intF Ω h → u k = 0) ∧
    ∀ y ∈ intF Ω h, ∑ x ∈ intF Ω h, Lmat (C0 a) h x y * u x = cellAvg Ω f h y

/-- **Existence and uniqueness for the scheme (32)** (Lemma 4). -/
theorem exists_unique_adjointSolution {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ}
    {lam Lam : ℝ} (H : Thm3Hyp Ω a lam Lam) (hd : 0 < d) (f : Pt d → ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ u, IsAdjointSolution Ω a f h u ∧
      ∀ u', IsAdjointSolution Ω a f h u' → u' = u := by
  set i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨m, M, _, hslab⟩ := exists_slab H.isBounded i₀
  have HS := H.stabHyp hslab hh
  obtain ⟨u, hu0, hu⟩ := exists_adjoint_solution HS (cellAvg Ω f h)
  refine ⟨u, ⟨hu0, hu⟩, fun u' hu' => ?_⟩
  funext k
  by_cases hk : k ∈ intF Ω h
  · exact adjoint_solution_unique HS hu'.2 hu k hk
  · rw [hu'.1 k hk, hu0 k hk]

/-- **Lemma 4, (34)**: uniform `ℓ¹` bound for the adjoint scheme. -/
theorem adjoint_l1_bound {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) {i₀ : Fin d} {m M : ℝ}
    (hslab : ∀ x ∈ Ω, m ≤ x i₀ ∧ x i₀ ≤ m + M) {f : Pt d → ℝ} {F : ℝ} (hF : 0 ≤ F)
    (hfb : ∀ x ∈ Ω, |f x| ≤ F) {h : ℝ} (hh : 0 < h) {u : GridFn d}
    (hu : IsAdjointSolution Ω a f h u) :
    h ^ d * ∑ k ∈ intF Ω h, |u k| ≤ stabConst lam 0 M * (F * (volume Ω).toReal) := by
  have HS := H.stabHyp hslab hh
  have hb := l1_bound HS (u := u) (f := cellAvg Ω f h) hu.2
  calc h ^ d * ∑ k ∈ intF Ω h, |u k|
      ≤ h ^ d * (stabConst lam 0 M * ∑ k ∈ intF Ω h, |cellAvg Ω f h k|) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = stabConst lam 0 M * (h ^ d * ∑ k ∈ intF Ω h, |cellAvg Ω f h k|) := by ring
    _ ≤ stabConst lam 0 M * (F * (volume Ω).toReal) :=
        mul_le_mul_of_nonneg_left (sum_abs_cellAvg_le H.isBounded hF hfb hh)
          (stabConst_pos H.lam_pos le_rfl).le

/-- Values of a `C²` function vanishing on `∂Ω` are `O(h)` at the boundary layer. -/
lemma boundary_layer_bound {Ω : Set (Pt d)} (hΩb : IsBounded Ω) {φ : Pt d → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ0 : ∀ x ∈ frontier Ω, φ x = 0) :
    ∃ L, 0 ≤ L ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k ∈ nodesF Ω h, k ∉ intF Ω h →
      |φ (pos h k)| ≤ L * h := by
  have hK : IsCompact (cthickening 1 (closure Ω)) := hΩb.isCompact_closure.cthickening
  have hcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨|L|, abs_nonneg L, fun h hh hh1 k hkN hkI => ?_⟩
  obtain ⟨q, hq, hqd⟩ := exists_frontier_near hΩb hh hkN hkI
  have hx : pos h k ∈ Ω := (mem_nodesF hΩb hh).mp hkN
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (C := |L|)
    (s := closedBall (pos h k) h) (x := pos h k) (y := q)
    (fun y _ => hdiff y)
    (fun y hy => by
      have hyK : y ∈ cthickening 1 (closure Ω) :=
        mem_cthickening_of_dist_le y (pos h k) 1 (closure Ω) (subset_closure hx)
          ((mem_closedBall.mp hy).trans hh1)
      exact (hL y hyK).trans (le_abs_self L))
    (convex_closedBall _ _) (mem_closedBall_self hh.le)
    (by rw [mem_closedBall, dist_comm]; exact hqd)
  rw [hφ0 q hq, zero_sub, norm_neg, Real.norm_eq_abs] at hmvt
  calc |φ (pos h k)| ≤ |L| * ‖q - pos h k‖ := hmvt
    _ ≤ |L| * h := by
        gcongr
        rw [← dist_eq_norm, dist_comm]; exact hqd

/-- **Theorem 3 for smooth test functions**: `h^d ∑ u_h ψ → ∫_Ω u ψ` when `ψ` is smooth. This is
where the scheme, the duality (33), the consistency of `L⁰_h` and the boundary-layer estimate for
`T_h` are combined, following the proof of Theorem 3. -/
theorem theorem3_smooth {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 0 < d) (hS : SchauderSolvable Ω a)
    {f : Pt d → ℝ} (hf : Measurable f) {F : ℝ} (hfb : ∀ x ∈ Ω, |f x| ≤ F)
    {u : Pt d → ℝ} (hweak : IsWeakSolution Ω a f u)
    {U : ℝ → GridFn d} (hU : ∀ h > 0, IsAdjointSolution Ω a f h (U h))
    {ψ : Pt d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) :
    Tendsto (fun h => h ^ d * ∑ k ∈ intF Ω h, U h k * ψ (pos h k)) (𝓝[>] 0)
      (𝓝 (∫ x in Ω, u x * ψ x)) := by
  set i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨m, M, _, hslab⟩ := exists_slab H.isBounded i₀
  have hF : 0 ≤ |F| := abs_nonneg F
  have hfb' : ∀ x ∈ Ω, |f x| ≤ |F| := fun x hx => (hfb x hx).trans (le_abs_self F)
  set Vol := (volume Ω).toReal with hVol
  have hVol0 : 0 ≤ Vol := ENNReal.toReal_nonneg
  set K := stabConst lam 0 M with hKdef
  have hK0 : 0 < K := stabConst_pos H.lam_pos le_rfl
  set C1 := K * (|F| * Vol) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  have hl1 : ∀ h > 0, h ^ d * ∑ k ∈ intF Ω h, |U h k| ≤ C1 := fun h hh =>
    adjoint_l1_bound H hslab hF hfb' hh (hU h hh)
  -- the test function
  obtain ⟨φ, hφ2, hφ0, hφeq⟩ := hS ψ hψ
  have hlimit : ∫ x in Ω, f x * φ x = ∫ x in Ω, u x * ψ x := by
    rw [← hweak φ hφ2 hφ0]
    exact setIntegral_congr_fun H.isOpen.measurableSet (fun x hx => by simp only [hφeq x hx])
  rw [← hlimit]
  have hsrc := source_tendsto H.isOpen H.isBounded hf hfb hφ2.continuous (φ := φ)
  obtain ⟨Lφ, hLφ0, hLφ⟩ := boundary_layer_bound H.isBounded (hφ2.of_le one_le_two) hφ0
  have hcons := consistency hφ2 H.isBounded.isCompact_closure a Lam
  rw [Metric.tendsto_nhds] at hsrc ⊢
  intro ε hε
  -- consistency to precision `ε / (3 (C1 + 1))`
  obtain ⟨δ1, hδ1, hcons'⟩ := hcons (ε / (3 * (C1 + 1))) (by positivity)
  -- boundary-layer term small for `h < δ2`
  set δ2 := ε / (3 * (Lφ * (|F| * Vol) + 1)) with hδ2
  have hδ2pos : 0 < δ2 := by positivity
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < min (min δ1 δ2) 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (lt_min (lt_min hδ1 hδ2pos) one_pos))
  filter_upwards [hsrc (ε / 3) (by positivity), hsmall, eventually_mem_nhdsWithin]
    with h hsrc_h hh_small hpos
  have hh : (0 : ℝ) < h := hpos
  have hhδ1 : h < δ1 := lt_of_lt_of_le hh_small (le_trans (min_le_left _ _) (min_le_left _ _))
  have hhδ2 : h < δ2 := lt_of_lt_of_le hh_small (le_trans (min_le_left _ _) (min_le_right _ _))
  have hh1 : h ≤ 1 := (lt_of_lt_of_le hh_small (min_le_right _ _)).le
  set G := gridOf Ω H.isBounded h hh with hG
  have HS : StabHyp G (C0 a) h lam 0 m M i₀ := H.stabHyp hslab hh
  set u_h := U h with hu_h
  have hUsol := hU h hh
  -- `φ̂`, `ρ = φ̂ - R_h φ`
  set φhat : GridFn d := fun k => if k ∈ intF Ω h then φ (pos h k) else 0 with hφhat
  set ρ : GridFn d := φhat - restrict φ h with hρ
  have hφhatB : ∀ k ∈ G.N, k ∉ G.I → φhat k = 0 := fun k _ hk => by
    simp only [hφhat, hG, gridOf_I] at hk ⊢; simp [hk]
  -- duality (35): `∑ (L φ̂) u_h = ∑ φ f_h`
  have hdual := duality G (C0 a) h hφhatB u_h
  have hLstar : ∀ y ∈ G.I, Lstar G (C0 a) h u_h y = cellAvg Ω f h y := hUsol.2
  have hA : ∑ k ∈ intF Ω h, Lh (C0 a) h φhat k * u_h k
      = ∑ k ∈ intF Ω h, φ (pos h k) * cellAvg Ω f h k := by
    rw [show intF Ω h = G.I from rfl, hdual]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hLstar y hy]
    simp only [hφhat, show y ∈ intF Ω h from hy, if_true]
  -- `ζ`: `L ζ = L ρ`, `ζ = 0` on the boundary layer; then `∑ (L ρ) u_h = ∑ ζ f_h`
  obtain ⟨ζ, hζI, hζB⟩ := exists_solution HS (fun k => Lh (C0 a) h ρ k) 0
  have hζdual := duality G (C0 a) h (φ := ζ) (fun k hk hkI => hζB k hk hkI) u_h
  have hB : ∑ k ∈ intF Ω h, Lh (C0 a) h ρ k * u_h k
      = ∑ k ∈ intF Ω h, ζ k * cellAvg Ω f h k := by
    calc ∑ k ∈ intF Ω h, Lh (C0 a) h ρ k * u_h k
        = ∑ k ∈ G.I, Lh (C0 a) h ζ k * u_h k :=
          Finset.sum_congr rfl fun k hk => by rw [hζI k hk]
      _ = ∑ m ∈ G.I, ζ m * Lstar G (C0 a) h u_h m := hζdual
      _ = ∑ k ∈ intF Ω h, ζ k * cellAvg Ω f h k :=
          Finset.sum_congr rfl fun y hy => by rw [hLstar y hy]
  -- `|ζ| ≤ Lφ h` on interior nodes, by the maximum principle applied to `ζ - ρ`
  have hζbd : ∀ k ∈ intF Ω h, |ζ k| ≤ Lφ * h := by
    intro k hk
    have hst := stability HS (v := ζ - ρ) (Fb := 0) (Gb := Lφ * h) le_rfl (by positivity)
      (fun k' hk' => by simp [Lh_sub, hζI k' hk'])
      (fun k' hk' hk'I => by
        have h1 := hζB k' hk' hk'I
        have h2 := hφhatB k' hk' hk'I
        simp only [Pi.sub_apply, hρ, h1, h2, Pi.zero_apply, restrict, sub_zero, zero_sub,
          neg_neg, abs_neg]
        exact hLφ h hh hh1 k' hk' hk'I)
      k (G.I_sub hk)
    have hρk : ρ k = 0 := by
      simp only [hρ, Pi.sub_apply, hφhat, restrict, show k ∈ intF Ω h from hk, if_true, sub_self]
    simp only [Pi.sub_apply, hρk, sub_zero, mul_zero, add_zero] at hst
    exact hst
  -- consistency at interior nodes
  have hconsk : ∀ k ∈ intF Ω h,
      |Lh (C0 a) h (restrict φ h) k - ψ (pos h k)| ≤ ε / (3 * (C1 + 1)) := by
    intro k hk
    have hx : pos h k ∈ Ω := intSet_pos_mem hh.le ((mem_intF H.isBounded hh).mp hk)
    have := hcons' h hh hhδ1 k (subset_closure hx) (fun i j => H.abs_le hx i j)
    rwa [hφeq _ hx] at this
  -- the decomposition `∑ u_h ψ = ∑ φ f_h - ∑ (Lρ) u_h + ∑ (ψ - L R_h φ) u_h`
  have hlin : ∀ k, Lh (C0 a) h (restrict φ h) k = Lh (C0 a) h φhat k - Lh (C0 a) h ρ k := by
    intro k; rw [hρ, Lh_sub]; ring
  have hdecomp : ∑ k ∈ intF Ω h, u_h k * ψ (pos h k)
      = ∑ k ∈ intF Ω h, φ (pos h k) * cellAvg Ω f h k
        - ∑ k ∈ intF Ω h, ζ k * cellAvg Ω f h k
        + ∑ k ∈ intF Ω h, (ψ (pos h k) - Lh (C0 a) h (restrict φ h) k) * u_h k := by
    rw [← hA, ← hB, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hlin]; ring
  -- estimates
  have hf_l1 := sum_abs_cellAvg_le H.isBounded hF hfb' hh
  have hT : |h ^ d * ∑ k ∈ intF Ω h, ζ k * cellAvg Ω f h k| ≤ Lφ * h * (|F| * Vol) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h ^ d)]
    calc h ^ d * |∑ k ∈ intF Ω h, ζ k * cellAvg Ω f h k|
        ≤ h ^ d * ∑ k ∈ intF Ω h, Lφ * h * |cellAvg Ω f h k| := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hζbd k hk) (abs_nonneg _)
      _ = Lφ * h * (h ^ d * ∑ k ∈ intF Ω h, |cellAvg Ω f h k|) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ Lφ * h * (|F| * Vol) := by gcongr
  have hC : |h ^ d * ∑ k ∈ intF Ω h, (ψ (pos h k) - Lh (C0 a) h (restrict φ h) k) * u_h k|
      ≤ ε / (3 * (C1 + 1)) * C1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h ^ d)]
    calc h ^ d * |∑ k ∈ intF Ω h, (ψ (pos h k) - Lh (C0 a) h (restrict φ h) k) * u_h k|
        ≤ h ^ d * ∑ k ∈ intF Ω h, ε / (3 * (C1 + 1)) * |u_h k| := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hconsk k hk) (abs_nonneg _)
      _ = ε / (3 * (C1 + 1)) * (h ^ d * ∑ k ∈ intF Ω h, |u_h k|) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ε / (3 * (C1 + 1)) * C1 := by gcongr; exact hl1 h hh
  -- conclude
  have hsrc' : |h ^ d * ∑ k ∈ intF Ω h, φ (pos h k) * cellAvg Ω f h k - ∫ x in Ω, f x * φ x|
      < ε / 3 := by rw [← Real.dist_eq]; exact hsrc_h
  have hT' : Lφ * h * (|F| * Vol) ≤ ε / 3 := by
    have hLFV : 0 ≤ Lφ * (|F| * Vol) := by positivity
    calc Lφ * h * (|F| * Vol) = (Lφ * (|F| * Vol)) * h := by ring
      _ ≤ (Lφ * (|F| * Vol) + 1) * δ2 :=
          mul_le_mul (by linarith) hhδ2.le hh.le (by positivity)
      _ = ε / 3 := by rw [hδ2]; field_simp; try ring
  have hC' : ε / (3 * (C1 + 1)) * C1 ≤ ε / 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [Real.dist_eq, hdecomp, mul_add, mul_sub]
  set A := h ^ d * ∑ k ∈ intF Ω h, φ (pos h k) * cellAvg Ω f h k with hAdef
  set T := h ^ d * ∑ k ∈ intF Ω h, ζ k * cellAvg Ω f h k with hTdef
  set Cc := h ^ d * ∑ k ∈ intF Ω h, (ψ (pos h k) - Lh (C0 a) h (restrict φ h) k) * u_h k
    with hCcdef
  set L := ∫ x in Ω, f x * φ x with hLdef
  have e : A - T + Cc - L = ((A - L) + -T) + Cc := by ring
  rw [e]
  calc |((A - L) + -T) + Cc| ≤ |(A - L) + -T| + |Cc| := abs_add_le _ _
    _ ≤ |A - L| + |-T| + |Cc| := by gcongr; exact abs_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by rw [abs_neg]; linarith
    _ = ε := by ring

/-- **Theorem 3** (first assertion). Let `Ω` be open and bounded, `A` symmetric, uniformly
elliptic and diagonally dominant on `Ω` (no sign condition), and assume the classical
solvability of the direct Dirichlet problem (`SchauderSolvable`, i.e. GT 6.14). Let `f` be
bounded and measurable and let `u ∈ L¹(Ω)` be a weak solution of (1) with `g ≡ 0`. If `u_h`
solves the discrete adjoint scheme (32), then for every `θ ∈ C(Ω̄)`
`h^d ∑_{x ∈ N_h} u_h(x) θ(x) → ∫_Ω u θ` as `h → 0⁺`. -/
theorem theorem3 {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 0 < d) (hS : SchauderSolvable Ω a)
    {f : Pt d → ℝ} (hf : Measurable f) {F : ℝ} (hfb : ∀ x ∈ Ω, |f x| ≤ F)
    {u : Pt d → ℝ} (hu : IntegrableOn u Ω) (hweak : IsWeakSolution Ω a f u)
    {U : ℝ → GridFn d} (hU : ∀ h > 0, IsAdjointSolution Ω a f h (U h))
    {θ : Pt d → ℝ} (hθ : ContinuousOn θ (closure Ω)) :
    Tendsto (fun h => h ^ d * ∑ k ∈ nodesF Ω h, U h k * θ (pos h k)) (𝓝[>] 0)
      (𝓝 (∫ x in Ω, u x * θ x)) := by
  set i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨m, M, _, hslab⟩ := exists_slab H.isBounded i₀
  have hΩm : MeasurableSet Ω := H.isOpen.measurableSet
  have hF : 0 ≤ |F| := abs_nonneg F
  have hfb' : ∀ x ∈ Ω, |f x| ≤ |F| := fun x hx => (hfb x hx).trans (le_abs_self F)
  set C1 := stabConst lam 0 M * (|F| * (volume Ω).toReal) with hC1
  have hC10 : 0 ≤ C1 := by
    have := stabConst_pos (M := M) H.lam_pos le_rfl
    have : 0 ≤ (volume Ω).toReal := ENNReal.toReal_nonneg
    positivity
  have hl1 : ∀ h > 0, h ^ d * ∑ k ∈ intF Ω h, |U h k| ≤ C1 := fun h hh =>
    adjoint_l1_bound H hslab hF hfb' hh (hU h hh)
  set Lu := ∫ x in Ω, |u x| with hLu
  have hLu0 : 0 ≤ Lu := setIntegral_nonneg hΩm fun x _ => abs_nonneg _
  -- reduce the sum over `N_h` to the interior nodes
  have hsumN : ∀ h > 0, ∑ k ∈ nodesF Ω h, U h k * θ (pos h k)
      = ∑ k ∈ intF Ω h, U h k * θ (pos h k) := by
    intro h hh
    symm
    apply Finset.sum_subset (intF_subset_nodesF Ω h)
    intro k _ hk
    rw [(hU h hh).1 k hk, zero_mul]
  have hKc : IsCompact (closure Ω) := H.isBounded.isCompact_closure
  have hint_θ : IntegrableOn (fun x => u x * θ x) Ω :=
    hu.mul_continuousOn_of_subset hθ hΩm hKc subset_closure
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := ε / (3 * (C1 + Lu + 1)) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨ψ, hψ, hψθ⟩ := exists_smooth_approx hKc hθ hε'pos
  have hint_ψ : IntegrableOn (fun x => u x * ψ x) Ω :=
    hu.mul_continuousOn_of_subset hψ.continuous.continuousOn hΩm hKc subset_closure
  have hsm := theorem3_smooth H hd hS hf hfb hweak hU hψ
  rw [Metric.tendsto_nhds] at hsm
  filter_upwards [hsm (ε / 3) (by positivity), eventually_mem_nhdsWithin] with h hsm_h hpos
  have hh : (0 : ℝ) < h := hpos
  rw [hsumN h hh, Real.dist_eq]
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
      _ ≤ ε' * C1 := by gcongr; exact hl1 h hh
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
  have h3 : |h ^ d * ∑ k ∈ intF Ω h, U h k * ψ (pos h k) - ∫ x in Ω, u x * ψ x| < ε / 3 := by
    rw [← Real.dist_eq]; exact hsm_h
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
    _ < ε' * C1 + ε / 3 + ε' * Lu := by linarith
    _ ≤ ε := by linarith

end DoubleDiv
