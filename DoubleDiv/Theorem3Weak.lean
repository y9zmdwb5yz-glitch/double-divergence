module

public import Mathlib
public import DoubleDiv.Duality

@[expose] public section

/-!
# Theorem 3, second part: weak convergence in `L^{d/(d-1)}(Ω)`

* `DiscreteABPAt`, `DiscreteABP`: the discrete Aleksandrov–Bakelman–Pucci estimate of Lemma 4
  for `L⁰_h`, `‖φ_h‖_{ℓ^∞} ≤ C_ABP ‖L⁰_h φ_h‖_{ℓ^d_h}`, with `C_ABP` independent of `h`. As in the
  paper, this is an assumption on the scheme.
* `adjoint_lp_bound` (Lemma 4, second part): `‖u_h‖_{ℓ^{d/(d-1)}_h} ≤ C_ABP ‖f_h‖_{ℓ¹_h}`.
* `pwConst`: the piecewise-constant function `U_h = ∑_{x ∈ N_h} u_h(x) χ_{Q_h(x)}`, and
  `lpNorm_pwConst`: `‖U_h‖_{L^p(Ω)} = ‖u_h‖_{ℓ^p_h}`.
* `pwConst_tendsto_continuous`: `∫_Ω U_h θ → ∫_Ω u θ` for continuous `θ` (no ABP needed).
* `theorem3_weak`: if `L⁰_h` satisfies the discrete ABP estimate, `U_h ⇀ u` weakly in
  `L^{d/(d-1)}(Ω)`, that is `∫_Ω U_h θ → ∫_Ω u θ` for every `θ ∈ L^d(Ω)`.
-/

open Set Filter Topology Metric MeasureTheory Bornology Finset
open scoped ENNReal

noncomputable section

namespace DoubleDiv

variable {d : ℕ}

/-- The exponent `d/(d-1)`. -/
def pExp (d : ℕ) : ℝ := (d : ℝ) / ((d : ℝ) - 1)

lemma pExp_conj (hd : 1 < d) : (pExp d).HolderConjugate (d : ℝ) := by
  have hD : (1 : ℝ) < d := by exact_mod_cast hd
  exact (Real.HolderConjugate.conjExponent hD).symm

/-- The discrete ABP estimate of Lemma 4 for `L⁰_h = a_{ij} δ_{ij}` at mesh size `h`:
`max |φ_h| ≤ C_ABP (h^d ∑_{Ω°_h} |L⁰_h φ_h|^d)^{1/d}` for grid functions vanishing off `Ω°_h`. -/
def DiscreteABPAt (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (CABP h : ℝ) : Prop :=
  ∀ φ : GridFn d, (∀ k, k ∉ intF Ω h → φ k = 0) →
    ∀ k, |φ k| ≤ CABP * (h ^ d * ∑ j ∈ intF Ω h, |Lh (C0 a) h φ j| ^ (d : ℝ)) ^ (1 / (d : ℝ))

/-- The discrete ABP estimate with a constant `C_ABP` independent of `h` (for all small `h`). -/
def DiscreteABP (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ) (CABP : ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), DiscreteABPAt Ω a CABP h

/-- **Lemma 4, second part**: under the discrete ABP estimate,
`‖u_h‖_{ℓ^{d/(d-1)}_h} ≤ C_ABP ‖f_h‖_{ℓ¹_h}`. -/
theorem adjoint_lp_bound {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 1 < d) {f : Pt d → ℝ} {h : ℝ} (hh : 0 < h)
    {u : GridFn d} (hu : IsAdjointSolution Ω a f h u) {CABP : ℝ} (hC : 0 ≤ CABP)
    (hABP : DiscreteABPAt Ω a CABP h) :
    (h ^ d * ∑ k ∈ intF Ω h, |u k| ^ pExp d) ^ (1 / pExp d)
      ≤ CABP * (h ^ d * ∑ k ∈ intF Ω h, |cellAvg Ω f h k|) := by
  have hpq : (pExp d).HolderConjugate (d : ℝ) := pExp_conj hd
  set p := pExp d with hp
  set D : ℝ := (d : ℝ) with hDdef
  have hp1 : 1 < p := hpq.lt
  have hpD : (p - 1) * D = p := hpq.sub_one_mul_conj
  have hinv : 1 / p = 1 - 1 / D := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]; linarith
  set i₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨m, M, _, hslab⟩ := exists_slab H.isBounded i₀
  have HS := H.stabHyp hslab hh
  set G := gridOf Ω H.isBounded h hh with hG
  set S := intF Ω h with hS
  set N := ∑ k ∈ S, |u k| ^ p with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _
  set T := h ^ d * N with hT
  have hT0 : 0 ≤ T := by positivity
  set Φ := h ^ d * ∑ k ∈ S, |cellAvg Ω f h k| with hΦ
  have hΦ0 : 0 ≤ Φ := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rcases hT0.lt_or_eq with hTpos | hTzero
  swap
  · rw [← hTzero, Real.zero_rpow (by positivity)]
    exact mul_nonneg hC hΦ0
  -- the test function `ψ = sgn(u) |u|^{p-1}` and the solution of `L⁰_h φ = ψ`, `φ = 0` off `Ω°_h`
  set ψ : GridFn d := fun k => if 0 ≤ u k then |u k| ^ (p - 1) else -(|u k| ^ (p - 1)) with hψ
  obtain ⟨φ, hφI, hφB⟩ := exists_solution HS ψ 0
  set φ' : GridFn d := fun k => if k ∈ S then φ k else 0 with hφ'
  have hφ'0 : ∀ k, k ∉ S → φ' k = 0 := fun k hk => by simp [hφ', hk]
  have hLφ' : ∀ k ∈ S, Lh (C0 a) h φ' k = ψ k := by
    intro k hk
    rw [← hφI k hk]
    apply Lh_local
    intro e he
    have hmem : k + e ∈ nodesF Ω h := G.stencil k hk e he
    by_cases hke : k + e ∈ S
    · simp [hφ', hke]
    · rw [hφB (k + e) hmem hke]; simp [hφ', hke]
  have habsψ : ∀ k, |ψ k| = |u k| ^ (p - 1) := by
    intro k
    simp only [hψ]
    split_ifs
    · exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [abs_neg]; exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have hψD : ∀ k, |ψ k| ^ D = |u k| ^ p := by
    intro k
    rw [habsψ, ← Real.rpow_mul (abs_nonneg _), hpD]
  have hψu : ∀ k, ψ k * u k = |u k| ^ p := by
    intro k
    have e : |u k| ^ p = |u k| * |u k| ^ (p - 1) := by
      rw [← Real.rpow_one_add' (abs_nonneg _) (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]
      congr 1; ring
    simp only [hψ]
    split_ifs with h0
    · rw [e, abs_of_nonneg h0]; ring
    · rw [e, abs_of_neg (not_le.mp h0)]; ring
  -- duality: `∑ |u|^p = ∑ ψ u = ∑ (L⁰_h φ') u = ∑ φ' f_h`
  have hdual : N = ∑ y ∈ S, φ' y * cellAvg Ω f h y := by
    calc N = ∑ k ∈ S, Lh (C0 a) h φ' k * u k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hLφ' k hk, hψu]
      _ = ∑ y ∈ S, φ' y * Lstar G (C0 a) h u y :=
          duality G (C0 a) h (fun m _ hmI => hφ'0 m hmI) u
      _ = ∑ y ∈ S, φ' y * cellAvg Ω f h y :=
          Finset.sum_congr rfl fun y hy => by
            rw [show Lstar G (C0 a) h u y = cellAvg Ω f h y from hu.2 y hy]
  -- the ABP estimate for `φ'`
  have hφbd : ∀ k, |φ' k| ≤ CABP * T ^ (1 / D) := by
    intro k
    have hA := hABP φ' hφ'0 k
    have hsum : ∑ j ∈ S, |Lh (C0 a) h φ' j| ^ D = N :=
      Finset.sum_congr rfl fun j hj => by rw [hLφ' j hj, hψD]
    rw [hsum] at hA
    exact hA
  have hkey : T ≤ CABP * T ^ (1 / D) * Φ := by
    have h1 : N ≤ CABP * T ^ (1 / D) * ∑ y ∈ S, |cellAvg Ω f h y| := by
      rw [hdual, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      calc φ' y * cellAvg Ω f h y ≤ |φ' y| * |cellAvg Ω f h y| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ CABP * T ^ (1 / D) * |cellAvg Ω f h y| :=
            mul_le_mul_of_nonneg_right (hφbd y) (abs_nonneg _)
    calc T = h ^ d * N := rfl
      _ ≤ h ^ d * (CABP * T ^ (1 / D) * ∑ y ∈ S, |cellAvg Ω f h y|) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = CABP * T ^ (1 / D) * Φ := by rw [hΦ]; ring
  -- `T = T^{1/D} T^{1/p}`, divide by `T^{1/D} > 0`
  have hTD : 0 < T ^ (1 / D) := Real.rpow_pos_of_pos hTpos _
  have hsplit : T = T ^ (1 / D) * T ^ (1 / p) := by
    rw [← Real.rpow_add hTpos, hinv, show 1 / D + (1 - 1 / D) = (1 : ℝ) by ring, Real.rpow_one]
  have h3 : T ^ (1 / D) * T ^ (1 / p) ≤ T ^ (1 / D) * (CABP * Φ) := by
    calc T ^ (1 / D) * T ^ (1 / p) = T := hsplit.symm
      _ ≤ CABP * T ^ (1 / D) * Φ := hkey
      _ = T ^ (1 / D) * (CABP * Φ) := by ring
  exact le_of_mul_le_mul_left h3 hTD

/-! ### The piecewise-constant extension `U_h` -/

/-- The piecewise-constant function `U_h = ∑_{x ∈ N_h} u_h(x) χ_{Q_h(x)}` (the values on `∂Ω_h`
vanish, so the sum runs over `Ω°_h`). -/
def pwConst (Ω : Set (Pt d)) (h : ℝ) (u : GridFn d) : Pt d → ℝ :=
  fun z => ∑ k ∈ intF Ω h, (cell h k).indicator (fun _ => u k) z

lemma pwConst_eq {Ω : Set (Pt d)} {h : ℝ} (hh : 0 < h) (u : GridFn d) (z : Pt d) :
    pwConst Ω h u z = if nodeOf h z ∈ intF Ω h then u (nodeOf h z) else 0 :=
  sum_indicator_cell hh (intF Ω h) (fun k _ => u k) z

lemma measurable_pwConst (Ω : Set (Pt d)) (h : ℝ) (u : GridFn d) :
    Measurable (pwConst Ω h u) :=
  Finset.measurable_sum _ fun k _ => measurable_const.indicator (measurableSet_cell h k)

lemma abs_pwConst_le {Ω : Set (Pt d)} {h : ℝ} (hh : 0 < h) (u : GridFn d) (z : Pt d) :
    |pwConst Ω h u z| ≤ ∑ k ∈ intF Ω h, |u k| := by
  rw [pwConst_eq hh]
  split_ifs with hz
  · exact Finset.single_le_sum (f := fun k => |u k|) (fun _ _ => abs_nonneg _) hz
  · rw [abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma pwConst_memLp {Ω : Set (Pt d)} (hΩb : IsBounded Ω) {h : ℝ} (hh : 0 < h) (u : GridFn d)
    (r : ℝ≥0∞) : MemLp (pwConst Ω h u) r (volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  exact MemLp.of_bound (measurable_pwConst Ω h u).aestronglyMeasurable (∑ k ∈ intF Ω h, |u k|)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact abs_pwConst_le hh u z)

/-- `∫_Ω U_h θ = ∑_{x ∈ Ω°_h} u_h(x) ∫_{Q_h(x)} θ`. -/
lemma integral_pwConst_mul {Ω : Set (Pt d)} (hΩb : IsBounded Ω) {h : ℝ} (hh : 0 < h)
    (u : GridFn d) {θ : Pt d → ℝ} (hθ : IntegrableOn θ Ω) :
    ∫ x in Ω, pwConst Ω h u x * θ x = ∑ k ∈ intF Ω h, u k * ∫ x in cell h k, θ x := by
  have e : ∀ x, pwConst Ω h u x * θ x
      = ∑ k ∈ intF Ω h, (cell h k).indicator (fun x => u k * θ x) x := by
    intro x
    simp only [pwConst, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hx : x ∈ cell h k
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => (hθ.const_mul (u k)).indicator (measurableSet_cell h k)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [setIntegral_indicator (measurableSet_cell h k),
    Set.inter_eq_right.mpr (cell_subset hΩb hh hk), integral_const_mul]

/-- `‖U_h‖_{L^p(Ω)} = ‖u_h‖_{ℓ^p_h}`. -/
lemma lpNorm_pwConst {Ω : Set (Pt d)} (hΩb : IsBounded Ω) {h : ℝ} (hh : 0 < h) (u : GridFn d)
    {p : ℝ} (hp : 0 < p) :
    lpNorm Ω p (pwConst Ω h u) = (h ^ d * ∑ k ∈ intF Ω h, |u k| ^ p) ^ (1 / p) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  unfold lpNorm
  congr 1
  have e : ∀ x, |pwConst Ω h u x| ^ p
      = ∑ k ∈ intF Ω h, (cell h k).indicator (fun _ => |u k| ^ p) x := by
    intro x
    rw [pwConst_eq hh, sum_indicator_cell hh (intF Ω h) (fun k _ => |u k| ^ p) x]
    split_ifs
    · rfl
    · rw [abs_zero, Real.zero_rpow hp.ne']
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => (integrable_const _).indicator (measurableSet_cell h k)]
  have hk : ∀ k ∈ intF Ω h,
      ∫ x in Ω, (cell h k).indicator (fun _ => |u k| ^ p) x = h ^ d * |u k| ^ p := by
    intro k hk
    rw [integral_indicator_const _ (measurableSet_cell h k), Measure.real,
      Measure.restrict_apply (measurableSet_cell h k),
      Set.inter_eq_left.mpr (cell_subset hΩb hh hk), volume_cell hh.le, smul_eq_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le]
  rw [Finset.sum_congr rfl hk, Finset.mul_sum]

/-! ### Convergence against continuous test functions -/

/-- `∫_Ω U_h θ → ∫_Ω u θ` for continuous `θ`, a consequence of the first part of Theorem 3 and
of the uniform `ℓ¹` bound (34). -/
theorem pwConst_tendsto_continuous {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 0 < d) (hS : SchauderSolvable Ω a)
    {f : Pt d → ℝ} (hf : Measurable f) {F : ℝ} (hfb : ∀ x ∈ Ω, |f x| ≤ F)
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
  have hF : 0 ≤ |F| := abs_nonneg F
  have hfb' : ∀ x ∈ Ω, |f x| ≤ |F| := fun x hx => (hfb x hx).trans (le_abs_self F)
  set C1 := stabConst lam 0 M * (|F| * (volume Ω).toReal) with hC1
  have hC10 : 0 ≤ C1 := by
    have := stabConst_pos (M := M) H.lam_pos le_rfl
    have : 0 ≤ (volume Ω).toReal := ENNReal.toReal_nonneg
    positivity
  have hl1 : ∀ h > 0, h ^ d * ∑ k ∈ intF Ω h, |U h k| ≤ C1 := fun h hh =>
    adjoint_l1_bound H hslab hF hfb' hh (hU h hh)
  have main := theorem3 H hd hS hf hfb hu hweak hU hθ.continuousOn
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

/-! ### Weak convergence in `L^{d/(d-1)}(Ω)` -/

/-- The uniform bound `‖U_h‖_{L^{d/(d-1)}(Ω)} ≤ C_ABP |Ω| ‖f‖_{L^∞}` of the proof of Theorem 3. -/
theorem pwConst_lpNorm_bound {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 1 < d) {f : Pt d → ℝ} {F : ℝ} (hfb : ∀ x ∈ Ω, |f x| ≤ F)
    {U : ℝ → GridFn d} (hU : ∀ h > 0, IsAdjointSolution Ω a f h (U h))
    {CABP : ℝ} (hC : 0 ≤ CABP) (hABP : DiscreteABP Ω a CABP) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      lpNorm Ω (pExp d) (pwConst Ω h (U h)) ≤ CABP * (|F| * (volume Ω).toReal) := by
  have hp0 : 0 < pExp d := by linarith [(pExp_conj hd).lt]
  filter_upwards [hABP, eventually_mem_nhdsWithin] with h hA hpos
  have hh : (0 : ℝ) < h := hpos
  rw [lpNorm_pwConst H.isBounded hh (U h) hp0]
  calc _ ≤ CABP * (h ^ d * ∑ k ∈ intF Ω h, |cellAvg Ω f h k|) :=
        adjoint_lp_bound H hd hh (hU h hh) hC hA
    _ ≤ CABP * (|F| * (volume Ω).toReal) :=
        mul_le_mul_of_nonneg_left (sum_abs_cellAvg_le H.isBounded (abs_nonneg F)
          (fun x hx => (hfb x hx).trans (le_abs_self F)) hh) hC

/-- **Theorem 3, second part.** If, in addition, `L⁰_h` satisfies the discrete ABP estimate
(with a constant independent of `h`) and `u ∈ L^{d/(d-1)}(Ω)`, then
`U_h = ∑_{x ∈ N_h} u_h(x) χ_{Q_h(x)} ⇀ u` weakly in `L^{d/(d-1)}(Ω)`:
`∫_Ω U_h θ → ∫_Ω u θ` for every `θ ∈ L^d(Ω)`. -/
theorem theorem3_weak {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ} {lam Lam : ℝ}
    (H : Thm3Hyp Ω a lam Lam) (hd : 1 < d) (hS : SchauderSolvable Ω a)
    {f : Pt d → ℝ} (hf : Measurable f) {F : ℝ} (hfb : ∀ x ∈ Ω, |f x| ≤ F)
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
  set Mb := CABP * (|F| * (volume Ω).toReal) with hMb
  have hMb0 : 0 ≤ Mb := by
    have : 0 ≤ (volume Ω).toReal := ENNReal.toReal_nonneg
    positivity
  have hbound := pwConst_lpNorm_bound H hd hfb hU hC hABP
  rw [Metric.tendsto_nhds]
  intro ε hε
  set Nu := lpNorm Ω (pExp d) u with hNu
  have hNu0 : 0 ≤ Nu := lpNorm_nonneg _ _ _
  set δ := ε / (4 * (Mb + Nu + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨ψ, hψ, hψmem, hψclose⟩ := exists_smooth_lpNorm_sub_le H.isOpen H.isBounded hD1 hθ hδpos
  have hcont := pwConst_tendsto_continuous H hd0 hS hf hfb hu1 hweak hU hψ.continuous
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
