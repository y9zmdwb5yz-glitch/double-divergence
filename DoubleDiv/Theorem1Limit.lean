module

public import Mathlib
public import DoubleDiv.Defs
public import DoubleDiv.Duality
public import DoubleDiv.Theorem1

@[expose] public section

/-!
# Lemma 1 and Theorem 1 (second part): the limit `ε → 0`

* `weak_solution_unique` (Lemma 1): two `L¹(Ω)` weak solutions of the Dirichlet problem (with the
  same data, in the sense of (10)) coincide a.e., assuming the solvability of the direct problem.
* `tendsto_locUnif_of_L1`: functions that are uniformly Hölder continuous near a compact set and
  converge in `L¹(Ω)` converge uniformly on that compact set.
* `theorem1_limit`: `u^ε → u` locally uniformly. The paper argues by compactness (Arzelà–Ascoli)
  and uniqueness; here we combine the rate of Theorem 2 with the uniform interior Hölder estimate
  of Proposition 1 (Sjögren), which is taken as a hypothesis.
-/

open Set Filter Topology Metric MeasureTheory Bornology Finset
open scoped ENNReal ContDiff

noncomputable section

namespace DoubleDiv

variable {d : ℕ} {Ω : Set (Pt d)}

/-- **Lemma 1 (uniqueness of weak solutions).** If `u₁, u₂ ∈ L¹(Ω)` satisfy (10) with the same
data, then `u₁ = u₂` a.e. in `Ω`. -/
theorem weak_solution_unique (hΩo : IsOpen Ω) (hΩb : IsBounded Ω)
    {a : Fin d → Fin d → Pt d → ℝ} (hS : SchauderSolvable Ω a) {f u₁ u₂ : Pt d → ℝ}
    {B : (Pt d → ℝ) → ℝ} (hu₁ : IntegrableOn u₁ Ω) (hu₂ : IntegrableOn u₂ Ω)
    (h₁ : ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
      ∫ x in Ω, u₁ x * Aop a φ x = (∫ x in Ω, f x * φ x) + B φ)
    (h₂ : ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
      ∫ x in Ω, u₂ x * Aop a φ x = (∫ x in Ω, f x * φ x) + B φ) :
    ∀ᵐ x ∂(volume.restrict Ω), u₁ x = u₂ x := by
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hKc : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hloc : LocallyIntegrableOn (fun x => u₁ x - u₂ x) Ω volume :=
    IntegrableOn.locallyIntegrableOn (hu₁.sub hu₂)
  have key := hΩo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun g hg _ hgU => by
    obtain ⟨φ, hφ2, hφ0, hφeq⟩ := hS g hg
    have hsupp : ∀ x, x ∉ Ω → g x • (u₁ x - u₂ x) = 0 := by
      intro x hx
      have : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hgU h))
      simp [this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have e₁ : ∫ x in Ω, u₁ x * Aop a φ x = ∫ x in Ω, u₁ x * g x :=
      setIntegral_congr_fun hΩm fun x hx => by simp only [Aop, hφeq x hx]
    have e₂ : ∫ x in Ω, u₂ x * Aop a φ x = ∫ x in Ω, u₂ x * g x :=
      setIntegral_congr_fun hΩm fun x hx => by simp only [Aop, hφeq x hx]
    have i₁ : IntegrableOn (fun x => u₁ x * g x) Ω :=
      hu₁.mul_continuousOn_of_subset hg.continuous.continuousOn hΩm hKc subset_closure
    have i₂ : IntegrableOn (fun x => u₂ x * g x) Ω :=
      hu₂.mul_continuousOn_of_subset hg.continuous.continuousOn hΩm hKc subset_closure
    have e₃ : ∫ x in Ω, g x • (u₁ x - u₂ x) = (∫ x in Ω, u₁ x * g x) - ∫ x in Ω, u₂ x * g x := by
      rw [← integral_sub i₁ i₂]
      exact setIntegral_congr_fun hΩm fun x _ => by simp only [smul_eq_mul]; ring
    rw [e₃, ← e₁, ← e₂, h₁ φ hφ2 hφ0, h₂ φ hφ2 hφ0, sub_self])
  rw [ae_restrict_iff' hΩm]
  filter_upwards [key] with x hx hxΩ
  exact sub_eq_zero.mp (hx hxΩ)

/-- `‖w‖_{L¹(Ω)} ≤ |Ω|^{1/q} ‖w‖_{L^p(Ω)}`. -/
lemma integral_abs_le_lpNorm (hΩb : IsBounded Ω) {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : Pt d → ℝ} (hw : MemLp w (ENNReal.ofReal p) (volume.restrict Ω)) :
    ∫ x in Ω, |w x| ≤ (volume Ω).toReal ^ (1 / q) * lpNorm Ω p w := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  have h1 : MemLp (fun x => |w x|) (ENNReal.ofReal p) (volume.restrict Ω) := by
    simpa [Real.norm_eq_abs] using hw.norm
  have h2 : MemLp (fun _ : Pt d => (1 : ℝ)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    memLp_const 1
  have h3 := abs_integral_mul_le_lpNorm (Ω := Ω) hpq h1 h2
  have e1 : lpNorm Ω p (fun x => |w x|) = lpNorm Ω p w := by simp [lpNorm, abs_abs]
  have e2 : lpNorm Ω q (fun _ => (1 : ℝ)) = (volume Ω).toReal ^ (1 / q) := by
    simp [lpNorm, setIntegral_const, Measure.real]
  rw [e1, e2] at h3
  have e3 : ∫ x in Ω, |w x| * 1 = ∫ x in Ω, |w x| := by simp only [mul_one]
  rw [e3, abs_of_nonneg (setIntegral_nonneg_of_ae (ae_of_all _ fun _ => abs_nonneg _))] at h3
  linarith

/-- Uniform Hölder bounds near a compact set `K` plus `L¹(Ω)` convergence give uniform
convergence on `K`. -/
theorem tendsto_locUnif_of_L1 {K : Set (Pt d)} {r0 C α : ℝ} (hr0 : 0 < r0) (hα : 0 < α)
    (hKΩ : cthickening r0 K ⊆ Ω) {U : ℝ → Pt d → ℝ} {u : Pt d → ℝ} {l : Filter ℝ}
    (hint : ∀ᶠ ε in l, IntegrableOn (fun x => U ε x - u x) Ω)
    (hHolU : ∀ᶠ ε in l, ∀ x ∈ cthickening r0 K, ∀ y ∈ cthickening r0 K,
      |U ε x - U ε y| ≤ C * dist x y ^ α)
    (hHolu : ∀ x ∈ cthickening r0 K, ∀ y ∈ cthickening r0 K, |u x - u y| ≤ C * dist x y ^ α)
    (hL1 : Tendsto (fun ε => ∫ x in Ω, |U ε x - u x|) l (𝓝 0)) :
    ∀ η > 0, ∀ᶠ ε in l, ∀ x ∈ K, |U ε x - u x| < η := by
  intro η hη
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
  have hev : ∀ᶠ ε in l, ∫ x in Ω, |U ε x - u x| < V * η / 2 :=
    (tendsto_order.1 hL1).2 _ (by positivity)
  filter_upwards [hev, hint, hHolU] with ε hε1 hε2 hε3
  intro x hx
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
  have hintB : IntegrableOn (fun y => |U ε y - u y|) Bx := (hε2.mono_set hBΩ).abs
  have hpt : ∀ y ∈ Bx, |U ε x - u x| ≤ 2 * (|C| * r ^ α) + |U ε y - u y| := by
    intro y hy
    have hd : dist x y ≤ r := by rw [dist_comm]; exact mem_closedBall.mp hy
    have h1 := hε3 x (hBK hxB) y (hBK hy)
    have h2 := hHolu y (hBK hy) x (hBK hxB)
    have h1' := hbound (t := 0) dist_nonneg hd
    have h2' := hbound (t := 0) (dist_nonneg (x := y) (y := x)) (by rw [dist_comm]; exact hd)
    calc |U ε x - u x| ≤ |U ε x - U ε y| + |U ε y - u y| + |u y - u x| := by
          have := abs_sub_le (U ε x - U ε y + (U ε y - u y)) 0 (u x - u y)
          have e : U ε x - u x = (U ε x - U ε y) + (U ε y - u y) + (u y - u x) := by ring
          rw [e]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ |C| * r ^ α + |U ε y - u y| + |C| * r ^ α := by linarith
      _ = 2 * (|C| * r ^ α) + |U ε y - u y| := by ring
  have hmono : ∫ y in Bx, |U ε x - u x| ≤ ∫ y in Bx, (2 * (|C| * r ^ α) + |U ε y - u y|) :=
    setIntegral_mono_on (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
      ((integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)).add hintB)
      measurableSet_closedBall hpt
  rw [setIntegral_const, hvolr, smul_eq_mul,
    integral_add (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
      hintB, setIntegral_const, hvolr, smul_eq_mul] at hmono
  have hsub : ∫ y in Bx, |U ε y - u y| ≤ ∫ y in Ω, |U ε y - u y| :=
    setIntegral_mono_set hε2.abs (ae_of_all _ fun _ => abs_nonneg _) (Filter.Eventually.of_forall fun y hy => hBΩ hy)
  have hfinal : V * |U ε x - u x| < V * η := by
    calc V * |U ε x - u x| ≤ V * (2 * (|C| * r ^ α)) + ∫ y in Bx, |U ε y - u y| := hmono
      _ < V * (2 * (η / 4)) + V * η / 2 := by
          have : V * (2 * (|C| * r ^ α)) ≤ V * (2 * (η / 4)) := by gcongr
          linarith
      _ = V * η := by ring
  exact lt_of_mul_lt_mul_left hfinal hVpos.le

/-- **Theorem 1, second part.** `u^ε → u` uniformly on every compact `K` with `K_{r₀} ⊆ Ω`, as
`ε → 0`. Hypotheses: for small `ε`, the inputs of Theorem 2 (`Thm2Hyp`), with
`Aε, ‖f^ε - f‖_{L¹}, δg → 0` (properties of the mollification), and the uniform interior Hölder
estimate of Proposition 1 for `u^ε` and `u` near `K`. -/
theorem theorem1_limit (hΩb : IsBounded Ω) {p q : ℝ}
    {a : Fin d → Fin d → Pt d → ℝ} {f u : Pt d → ℝ} {B : (Pt d → ℝ) → ℝ}
    {aε : ℝ → Fin d → Fin d → Pt d → ℝ} {fε uε : ℝ → Pt d → ℝ} {Bε : ℝ → (Pt d → ℝ) → ℝ}
    {Aε δg : ℝ → ℝ} {K CW : ℝ}
    (H : ∀ᶠ ε in 𝓝[>] 0, Thm2Hyp Ω p q a (aε ε) f (fε ε) u (uε ε) B (Bε ε) (Aε ε) (δg ε) K CW)
    (hpq : p.HolderConjugate q)
    (haε : ∀ᶠ ε in 𝓝[>] 0, ∀ i j, ContinuousOn (aε ε i j) Ω)
    (huε : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (uε ε) Ω)
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict Ω))
    (hδg : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ δg ε)
    (hAε : Tendsto Aε (𝓝[>] 0) (𝓝 0))
    (hfε : Tendsto (fun ε => ∫ x in Ω, |fε ε x - f x|) (𝓝[>] 0) (𝓝 0))
    (hδg0 : Tendsto δg (𝓝[>] 0) (𝓝 0))
    {Kc : Set (Pt d)} {r0 C α : ℝ} (hr0 : 0 < r0) (hα : 0 < α)
    (hKΩ : cthickening r0 Kc ⊆ Ω)
    (hHolU : ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ cthickening r0 Kc, ∀ y ∈ cthickening r0 Kc,
      |uε ε x - uε ε y| ≤ C * dist x y ^ α)
    (hHolu : ∀ x ∈ cthickening r0 Kc, ∀ y ∈ cthickening r0 Kc, |u x - u y| ≤ C * dist x y ^ α) :
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ Kc, |uε ε x - u x| < η := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hp1 : 1 ≤ p := hpq.lt.le
  set R : ℝ → ℝ := fun ε =>
    CW * ((Fintype.card (Fin d) : ℝ) ^ 2 * Aε ε * K + (∫ x in Ω, |fε ε x - f x|) + δg ε) with hR
  have hR0 : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have := ((((hAε.const_mul ((Fintype.card (Fin d) : ℝ) ^ 2)).mul_const K).add hfε).add
      hδg0).const_mul CW
    simpa [hR, mul_assoc] using this
  have hrate : ∀ᶠ ε in 𝓝[>] 0, lpNorm Ω p (uε ε - u) ≤ R ε := by
    filter_upwards [H, haε, huε, hδg] with ε hH hha hhu hhδ
    exact theorem2 hH hha hhu hu hhδ
  set c := (volume Ω).toReal ^ (1 / q) with hc
  have hL1 : Tendsto (fun ε => ∫ x in Ω, |uε ε x - u x|) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun ε => c * R ε) (𝓝[>] 0) (𝓝 0) := by
      have := hR0.const_mul c
      rwa [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · exact Eventually.of_forall fun ε =>
        setIntegral_nonneg_of_ae (ae_of_all _ fun _ => abs_nonneg _)
    · filter_upwards [hrate, H] with ε hε hH
      have hmem : MemLp (uε ε - u) (ENNReal.ofReal p) (volume.restrict Ω) := hH.uε_memLp.sub hu
      calc ∫ x in Ω, |uε ε x - u x| ≤ c * lpNorm Ω p (uε ε - u) :=
            integral_abs_le_lpNorm hΩb hpq hmem
        _ ≤ c * R ε := mul_le_mul_of_nonneg_left hε (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hint : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun x => uε ε x - u x) Ω := by
    filter_upwards [huε] with ε hε
    exact hε.sub (hu.integrable (ENNReal.one_le_ofReal.mpr hp1))
  exact tendsto_locUnif_of_L1 hr0 hα hKΩ hint hHolU hHolu hL1

end DoubleDiv
