module

public import Mathlib
public import DoubleDiv.Theorem3

@[expose] public section

/-!
# Theorem 1 (first part): first-order convergence of the regularised scheme for fixed `ε`

We prove Propositions 4–6 for a general operator `L = Tr(A D²·) + b·D· + c` whose coefficients
satisfy the hypotheses of Proposition 3 on `Ω` (symmetry, diagonal dominance, `a_{i₀i₀} ≥ λ`,
bounded drift, `c ≤ 0`): if `v ∈ C³` solves `L v = f` in `Ω` with `v = g` on `∂Ω`, then the
scheme (18) satisfies `‖v_h - R_h v‖_{ℓ^∞} ≤ C h`.

Applied to the regularised operator `L^ε` of (25) (whose coefficients satisfy these hypotheses
by (22)), this is the first assertion of Theorem 1. We assume `v ∈ C³` instead of `C^{4,α}`:
this suffices for the first-order rate, the paper's sharper bound (28) on the second-order part
being dominated by the `O(h)` upwind term.
-/

open Set Filter Topology Metric MeasureTheory Bornology Finset

noncomputable section

namespace DoubleDiv

variable {d : ℕ}

/-- The partial derivative `∂_{x_i} v(x)`. -/
def grad (v : Pt d → ℝ) (x : Pt d) (i : Fin d) : ℝ := fderiv ℝ v x (Pi.single i 1)

/-- The continuous operator `L v = Tr(A D²v) + b · Dv + c v` of (11). -/
def Lop (C : Coeffs d) (v : Pt d → ℝ) (x : Pt d) : ℝ :=
  (∑ i, ∑ j, C.a i j x * hess v x i j) + (∑ i, C.b i x * grad v x i) + C.c x * v x

lemma norm_single_le (i : Fin d) : ‖(Pi.single i (1 : ℝ) : Pt d)‖ ≤ 1 := by
  rw [← castV_unit]; exact norm_castV_le (isStencil_unit i)

/-- First-order difference estimate. -/
lemma first_diff_bound {v : Pt d → ℝ} (hv : Differentiable ℝ v) (x w : Pt d) {h η : ℝ}
    (hh : 0 ≤ h) (hη : ∀ s, 0 ≤ s → s ≤ h → ‖fderiv ℝ v (x + s • w) - fderiv ℝ v x‖ ≤ η) :
    |v (x + h • w) - v x - h * fderiv ℝ v x w| ≤ η * ‖w‖ * h := by
  set g : ℝ → ℝ := fun t => v (x + t • w) - t * fderiv ℝ v x w with hgdef
  have hg : ∀ t, HasDerivAt g (fderiv ℝ v (x + t • w) w - fderiv ℝ v x w) t := by
    intro t
    have h1 := hasDerivAt_line hv x w t
    have h2 : HasDerivAt (fun t : ℝ => t * fderiv ℝ v x w) (fderiv ℝ v x w) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ v x w)
    exact h1.sub h2
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := fun t => fderiv ℝ v (x + t • w) w - fderiv ℝ v x w) (s := Icc 0 h) (x := 0) (y := h)
    (C := η * ‖w‖) (fun t _ => (hg t).hasDerivWithinAt)
    (fun t ht => by
      show ‖fderiv ℝ v (x + t • w) w - fderiv ℝ v x w‖ ≤ η * ‖w‖
      show ‖(fderiv ℝ v (x + t • w) - fderiv ℝ v x) w‖ ≤ η * ‖w‖
      calc ‖(fderiv ℝ v (x + t • w) - fderiv ℝ v x) w‖
          ≤ ‖fderiv ℝ v (x + t • w) - fderiv ℝ v x‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * ‖w‖ := by gcongr; exact hη t ht.1 ht.2)
    (convex_Icc 0 h) (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh)
  simp only [hgdef, zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg hh] at this
  have e : v (x + h • w) - v x - h * fderiv ℝ v x w = v (x + h • w) - h * fderiv ℝ v x w - v x := by
    ring
  rw [e]
  exact this

/-- Lipschitz bound for `F` on a convex neighbourhood, from a bound on its derivative. -/
lemma lipschitz_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Pt d → E}
    (hF : Differentiable ℝ F) {K : Set (Pt d)} {M : ℝ}
    (hM : ∀ y ∈ cthickening 1 K, ‖fderiv ℝ F y‖ ≤ M) {x : Pt d} (hx : x ∈ K) {y : Pt d}
    {r : ℝ} (hr : r ≤ 1) (hy : dist y x ≤ r) : ‖F y - F x‖ ≤ M * r := by
  have hr0 : 0 ≤ r := le_trans dist_nonneg hy
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F) (C := M)
    (s := closedBall x r) (x := x) (y := y) (fun z _ => hF z)
    (fun z hz => hM z (mem_cthickening_of_dist_le z x 1 K hx ((mem_closedBall.mp hz).trans hr)))
    (convex_closedBall _ _) (mem_closedBall_self hr0) (mem_closedBall.mpr hy)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM x (self_subset_cthickening K hx))
  calc ‖F y - F x‖ ≤ M * ‖y - x‖ := this
    _ ≤ M * r := by gcongr; rw [← dist_eq_norm]; exact hy

/-- **Consistency with rate (Proposition 5).** For `v ∈ C³` and nodes in a compact set `K`,
`|L_h(R_h v) - L v| ≤ C h` with `C` depending only on bounds of `D²v`, `D³v` near `K` and on the
coefficient bounds. -/
theorem consistency_rate {v : Pt d → ℝ} (hv : ContDiff ℝ 3 v) {K : Set (Pt d)}
    (hK : IsCompact K) :
    ∃ M2 M3 : ℝ, 0 ≤ M2 ∧ 0 ≤ M3 ∧ ∀ (C : Coeffs d) (Λ B h : ℝ), 0 < h → h ≤ 1 →
      ∀ k : Node d, pos h k ∈ K → (∀ i j, |C.a i j (pos h k)| ≤ Λ) →
      (∀ i, |C.b i (pos h k)| ≤ B) →
      |Lh C h (restrict v h) k - Lop C v (pos h k)|
        ≤ ((Fintype.card (Fin d) : ℝ) ^ 2 * |Λ| * (3 * M3) + (Fintype.card (Fin d) : ℝ) * |B| * M2) * h := by
  have hK1 : IsCompact (cthickening 1 K) := hK.cthickening
  have hd1 : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (m := 2) le_rfl
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ v)) := hd1.fderiv_right (m := 1) le_rfl
  obtain ⟨M2', hM2⟩ := hK1.exists_bound_of_continuousOn
    (hd1.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M3', hM3⟩ := hK1.exists_bound_of_continuousOn
    (hd2.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨|M2'|, |M3'|, abs_nonneg _, abs_nonneg _, fun C Λ B h hh hh1 k hk ha hb => ?_⟩
  set x := pos h k with hx
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_cast)
  have hvd : Differentiable ℝ v := hv.differentiable (by norm_num)
  -- second derivatives are `M3 h`-close on the stencil
  have hη2 : ∀ y, dist y x ≤ h →
      ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) x‖ ≤ |M3'| * h :=
    fun y hy => lipschitz_near (hd2.differentiable (by norm_num))
      (fun z hz => (hM3 z hz).trans (le_abs_self _)) hk hh1 hy
  have hη1 : ∀ y, dist y x ≤ h → ‖fderiv ℝ v y - fderiv ℝ v x‖ ≤ |M2'| * h :=
    fun y hy => lipschitz_near (hd1.differentiable (by norm_num))
      (fun z hz => (hM2 z hz).trans (le_abs_self _)) hk hh1 hy
  -- second-order part
  have hsec : ∀ i j, |C.a i j x * D2 (C.a i j x) h (restrict v h) k i j
      - C.a i j x * hess v x i j| ≤ |Λ| * (3 * (|M3'| * h)) := by
    intro i j
    rw [← mul_sub, abs_mul]
    exact mul_le_mul ((ha i j).trans (le_abs_self _)) (D2_restrict_error hv2 hh hη2 _ i j)
      (abs_nonneg _) (abs_nonneg _)
  -- upwind part
  have hfirst : ∀ i, |C.b i x * Dup (C.b i x) h (restrict v h) k i - C.b i x * grad v x i|
      ≤ |B| * (|M2'| * h) := by
    intro i
    set s := C.b i x
    have hs : |s| ≤ |B| := (hb i).trans (le_abs_self _)
    set e : Pt d := Pi.single i (1 : ℝ) with he
    have hen : ‖e‖ ≤ 1 := norm_single_le i
    have hstep : ∀ w : Pt d, ‖w‖ ≤ 1 → ∀ t : ℝ, 0 ≤ t → t ≤ h →
        ‖fderiv ℝ v (x + t • w) - fderiv ℝ v x‖ ≤ |M2'| * h := by
      intro w hw t ht0 ht
      apply hη1
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      calc t * ‖w‖ ≤ h * 1 := mul_le_mul ht hw (norm_nonneg _) hh.le
        _ = h := mul_one h
    have hfwd := first_diff_bound hvd x e hh.le (hstep e hen)
    have hbwd := first_diff_bound hvd x (-e) hh.le (hstep (-e) (by rw [norm_neg]; exact hen))
    rw [norm_neg] at hbwd
    have hpos1 : restrict v h (k + unit i) = v (x + h • e) := by
      simp [restrict, pos_add_eq, castV_unit, hx, he]
    have hpos2 : restrict v h (k - unit i) = v (x + h • -e) := by
      show v (pos h (k - unit i)) = v (x + h • -e)
      rw [pos_sub_eq, castV_unit, ← hx, he, smul_neg, sub_eq_add_neg]
    have hrk : restrict v h k = v x := by simp [restrict, hx]
    have hgrad : grad v x i = fderiv ℝ v x e := rfl
    have hM2h : 0 ≤ |M2'| * h := by positivity
    have hbound_e : ∀ c : ℝ, |c| ≤ |M2'| * h * ‖e‖ * h → |c| ≤ |M2'| * h * h := fun c hc =>
      hc.trans (by
        calc |M2'| * h * ‖e‖ * h ≤ |M2'| * h * 1 * h := by gcongr
          _ = |M2'| * h * h := by ring)
    unfold Dup
    rw [hgrad]
    split_ifs with hs1 hs2
    · rw [← mul_sub, abs_mul]
      apply mul_le_mul hs _ (abs_nonneg _) (abs_nonneg _)
      rw [hpos1, hrk]
      have : (v (x + h • e) - v x) / h - fderiv ℝ v x e
          = (v (x + h • e) - v x - h * fderiv ℝ v x e) / h := by
        rw [sub_div (v (x + h • e) - v x), mul_div_cancel_left₀ _ hh.ne']
      rw [this, abs_div, abs_of_pos hh, div_le_iff₀ hh]
      exact hbound_e _ hfwd
    · rw [← mul_sub, abs_mul]
      apply mul_le_mul hs _ (abs_nonneg _) (abs_nonneg _)
      rw [hpos2, hrk]
      have : (v x - v (x + h • -e)) / h - fderiv ℝ v x e
          = -(v (x + h • -e) - v x - h * fderiv ℝ v x (-e)) / h := by
        rw [map_neg, show -(v (x + h • -e) - v x - h * -(fderiv ℝ v x e))
            = (v x - v (x + h • -e)) - h * fderiv ℝ v x e by ring,
          sub_div (v x - v (x + h • -e)), mul_div_cancel_left₀ _ hh.ne']
      rw [this, abs_div, abs_neg, abs_of_pos hh, div_le_iff₀ hh]
      exact hbound_e _ hbwd
    · have : s = 0 := le_antisymm (not_lt.mp hs1) (not_lt.mp hs2)
      rw [this]; simp only [zero_mul, sub_zero, abs_zero]; positivity
  -- assemble
  unfold Lh Lop
  have hzero : C.c (pos h k) * restrict v h k = C.c x * v x := by simp [restrict, hx]
  rw [hzero]
  have hsplit : (∑ i, ∑ j, C.a i j x * D2 (C.a i j x) h (restrict v h) k i j)
      + (∑ i, C.b i x * Dup (C.b i x) h (restrict v h) k i) + C.c x * v x
      - ((∑ i, ∑ j, C.a i j x * hess v x i j) + (∑ i, C.b i x * grad v x i) + C.c x * v x)
      = (∑ i, ∑ j, (C.a i j x * D2 (C.a i j x) h (restrict v h) k i j
          - C.a i j x * hess v x i j))
        + ∑ i, (C.b i x * Dup (C.b i x) h (restrict v h) k i - C.b i x * grad v x i) := by
    simp only [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  calc _ ≤ |∑ i, ∑ j, (C.a i j x * D2 (C.a i j x) h (restrict v h) k i j
          - C.a i j x * hess v x i j)|
        + |∑ i, (C.b i x * Dup (C.b i x) h (restrict v h) k i - C.b i x * grad v x i)| :=
        abs_add_le _ _
    _ ≤ (∑ i : Fin d, ∑ j : Fin d, |Λ| * (3 * (|M3'| * h))) + ∑ i : Fin d, |B| * (|M2'| * h) := by
        gcongr
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hsec i j)
        · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hfirst i)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Proposition 6 (and Proposition 4)**, for a general operator satisfying the hypotheses of
Proposition 3 on `Ω`: if `v ∈ C³(ℝ^d)` solves `L v = f` in `Ω` and `v = g` on `∂Ω` with
`g ∈ C¹(ℝ^d)`, then every solution of the scheme (18) satisfies `|v_h - R_h v| ≤ C h` on the
nodes, for `0 < h ≤ 1`. -/
theorem prop6 {Ω : Set (Pt d)} (hΩb : IsBounded Ω) (C : Coeffs d) {lam Λ B : ℝ} {i₀ : Fin d}
    (hlam : 0 < lam) (hB : 0 ≤ B)
    (hadm : ∀ x ∈ Ω, Admissible C x) (hell : ∀ x ∈ Ω, lam ≤ C.a i₀ i₀ x)
    (ha : ∀ x ∈ Ω, ∀ i j, |C.a i j x| ≤ Λ) (hb : ∀ x ∈ Ω, ∀ i, |C.b i x| ≤ B)
    {v g f : Pt d → ℝ} (hv : ContDiff ℝ 3 v) (hg : ContDiff ℝ 1 g)
    (hvg : ∀ x ∈ frontier Ω, v x = g x) (hLv : ∀ x ∈ Ω, Lop C v x = f x) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ vh : GridFn d,
      (∀ k ∈ intF Ω h, Lh C h vh k = f (pos h k)) →
      (∀ k ∈ nodesF Ω h, k ∉ intF Ω h → vh k = g (pos h k)) →
      ∀ k ∈ nodesF Ω h, |vh k - v (pos h k)| ≤ Cst * h := by
  obtain ⟨m, M, _, hslab⟩ := exists_slab hΩb i₀
  obtain ⟨M2, M3, hM2, hM3, hcons⟩ := consistency_rate hv hΩb.isCompact_closure
  set Ccons := (Fintype.card (Fin d) : ℝ) ^ 2 * |Λ| * (3 * M3) + (Fintype.card (Fin d) : ℝ) * |B| * M2
  have hCcons : 0 ≤ Ccons := by positivity
  -- boundary layer: `w = g - v` vanishes on `∂Ω`
  obtain ⟨Lw, hLw0, hLw⟩ := boundary_layer_bound hΩb (φ := fun x => g x - v x)
    (hg.sub (hv.of_le (by norm_cast))) (fun x hx => by simp [hvg x hx])
  set K := stabConst lam B M
  have hK : 0 < K := stabConst_pos hlam hB
  refine ⟨Lw + K * Ccons, by positivity, fun h hh hh1 vh hvh hbd k hk => ?_⟩
  set G := gridOf Ω hΩb h hh
  have HS : StabHyp G C h lam B m M i₀ :=
    { hh := hh, hlam := hlam, hB := hB
      slab := fun k hk => hslab _ ((mem_nodesF hΩb hh).mp hk)
      adm := fun k hk => hadm _ (intSet_pos_mem hh.le ((mem_intF hΩb hh).mp hk))
      ell := fun k hk => hell _ (intSet_pos_mem hh.le ((mem_intF hΩb hh).mp hk))
      drift := fun k hk => hb _ (intSet_pos_mem hh.le ((mem_intF hΩb hh).mp hk)) i₀ }
  have hst := stability HS (v := vh - restrict v h) (Fb := Ccons * h) (Gb := Lw * h)
    (by positivity) (by positivity)
    (fun k' hk' => by
      have hx : pos h k' ∈ Ω := intSet_pos_mem hh.le ((mem_intF hΩb hh).mp hk')
      rw [Lh_sub, hvh k' hk', ← hLv _ hx, abs_sub_comm]
      exact hcons C Λ B h hh hh1 k' (subset_closure hx) (ha _ hx) (hb _ hx))
    (fun k' hk' hk'I => by
      simp only [Pi.sub_apply, restrict, hbd k' hk' hk'I]
      exact hLw h hh hh1 k' hk' hk'I)
    k hk
  simp only [Pi.sub_apply, restrict] at hst
  calc |vh k - v (pos h k)| ≤ Lw * h + K * (Ccons * h) := hst
    _ = (Lw + K * Ccons) * h := by ring

/-- **Unique solvability of the scheme (18)** on the concrete grid (Proposition 3). -/
theorem exists_unique_scheme_solution {Ω : Set (Pt d)} (hΩb : IsBounded Ω) (C : Coeffs d)
    {lam B : ℝ} {i₀ : Fin d} (hlam : 0 < lam) (hB : 0 ≤ B)
    (hadm : ∀ x ∈ Ω, Admissible C x) (hell : ∀ x ∈ Ω, lam ≤ C.a i₀ i₀ x)
    (hb : ∀ x ∈ Ω, |C.b i₀ x| ≤ B) (f g : Pt d → ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ vh : GridFn d, (∀ k ∈ intF Ω h, Lh C h vh k = f (pos h k)) ∧
      (∀ k ∈ nodesF Ω h, k ∉ intF Ω h → vh k = g (pos h k)) ∧
      ∀ wh : GridFn d, (∀ k ∈ intF Ω h, Lh C h wh k = f (pos h k)) →
        (∀ k ∈ nodesF Ω h, k ∉ intF Ω h → wh k = g (pos h k)) →
        ∀ k ∈ nodesF Ω h, wh k = vh k := by
  obtain ⟨m, M, _, hslab⟩ := exists_slab hΩb i₀
  set G := gridOf Ω hΩb h hh
  have HS : StabHyp G C h lam B m M i₀ :=
    { hh := hh, hlam := hlam, hB := hB
      slab := fun k hk => hslab _ ((mem_nodesF hΩb hh).mp hk)
      adm := fun k hk => hadm _ (intSet_pos_mem hh.le ((mem_intF hΩb hh).mp hk))
      ell := fun k hk => hell _ (intSet_pos_mem hh.le ((mem_intF hΩb hh).mp hk))
      drift := fun k hk => hb _ (intSet_pos_mem hh.le ((mem_intF hΩb hh).mp hk)) }
  obtain ⟨vh, hvI, hvB⟩ := exists_solution HS (fun k => f (pos h k)) (fun k => g (pos h k))
  refine ⟨vh, hvI, hvB, fun wh hwI hwB => solution_unique HS
    (fun k hk => by rw [hwI k hk, hvI k hk])
    (fun k hk hkI => by rw [hwB k hk hkI, hvB k hk hkI])⟩

end DoubleDiv
