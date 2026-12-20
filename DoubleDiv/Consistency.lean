module

public import Mathlib
public import DoubleDiv.Grid

@[expose] public section

/-!
# Consistency of the sign-adapted stencil for `C²` functions

`consistency`: for `φ ∈ C²(ℝ^d)`, bounded coefficients and a compact set `K`,
`L⁰_h (R_h φ) - a_{ij} ∂²_{ij} φ → 0` uniformly at the nodes lying in `K`
(used in the proof of Theorem 3; only boundedness of the coefficients is needed).

The key estimate is the second-difference bound `second_diff_bound`, proved with the mean value
inequality applied twice.
-/

open Set Filter Topology Metric Finset

noncomputable section

namespace DoubleDiv

variable {d : ℕ}

/-- The second derivative `∂²_{x_i x_j} φ(x)`. -/
def hess (φ : Pt d → ℝ) (x : Pt d) (i j : Fin d) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single j 1)

/-- The coefficients `(A, b, c) = (a, 0, 0)` of the operator `L⁰ = a_{ij} ∂²_{ij}`. -/
def C0 (a : Fin d → Fin d → Pt d → ℝ) : Coeffs d := ⟨a, fun _ _ => 0, fun _ => 0⟩

lemma Lh_C0 (a : Fin d → Fin d → Pt d → ℝ) (h : ℝ) (v : GridFn d) (k : Node d) :
    Lh (C0 a) h v k = ∑ i, ∑ j, a i j (pos h k) * D2 (a i j (pos h k)) h v k i j := by
  simp [Lh, C0]

section SecondDiff

variable {φ : Pt d → ℝ}

lemma hasDerivAt_line (hφ : Differentiable ℝ φ) (x w : Pt d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => φ (x + t • w)) (fderiv ℝ φ (x + t • w) w) t := by
  have hl : HasDerivAt (fun t : ℝ => x + t • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  exact (hφ (x + t • w)).hasFDerivAt.comp_hasDerivAt t hl

lemma hasDerivAt_line_fderiv (hφ : Differentiable ℝ (fderiv ℝ φ)) (x w : Pt d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ φ (x + t • w) w)
      (fderiv ℝ (fderiv ℝ φ) (x + t • w) w w) t := by
  have hl : HasDerivAt (fun t : ℝ => x + t • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ φ (x + t • w))
      (fderiv ℝ (fderiv ℝ φ) (x + t • w) w) t :=
    (hφ (x + t • w)).hasFDerivAt.comp_hasDerivAt t hl
  have := h1.clm_apply (hasDerivAt_const t w)
  simpa using this

/-- **Second-difference estimate.** If the second derivative of `φ ∈ C²` varies by at most `η`
on the segment `x + [-h, h] v`, then
`|φ(x + h v) + φ(x - h v) - 2 φ(x) - h² D²φ(x)(v, v)| ≤ 2 η ‖v‖² h²`. -/
lemma second_diff_bound (hφ : ContDiff ℝ 2 φ) (x v : Pt d) {h η : ℝ} (hh : 0 ≤ h)
    (hη : ∀ s : ℝ, |s| ≤ h →
      ‖fderiv ℝ (fderiv ℝ φ) (x + s • v) - fderiv ℝ (fderiv ℝ φ) x‖ ≤ η) :
    |φ (x + h • v) + φ (x - h • v) - 2 * φ x - h ^ 2 * fderiv ℝ (fderiv ℝ φ) x v v|
      ≤ 2 * η * ‖v‖ ^ 2 * h ^ 2 := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  set D := fderiv ℝ (fderiv ℝ φ) with hD
  set Q := D x v v with hQ
  -- `G(t) = Dφ(x+tv) v + Dφ(x - tv)(-v) - 2tQ`
  set G : ℝ → ℝ := fun t =>
    fderiv ℝ φ (x + t • v) v + fderiv ℝ φ (x + t • (-v)) (-v) - 2 * t * Q with hGdef
  set G' : ℝ → ℝ := fun t => D (x + t • v) v v + D (x + t • (-v)) (-v) (-v) - 2 * Q
    with hG'def
  have hG : ∀ t, HasDerivAt G (G' t) t := by
    intro t
    have h1 := hasDerivAt_line_fderiv hd2 x v t
    have h2 := hasDerivAt_line_fderiv hd2 x (-v) t
    have h3 : HasDerivAt (fun t : ℝ => 2 * t * Q) (2 * Q) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).mul_const Q
    exact (h1.add h2).sub h3
  have hG'bd : ∀ t, |t| ≤ h → |G' t| ≤ 2 * η * ‖v‖ ^ 2 := by
    intro t ht
    have e1 : |(D (x + t • v) - D x) v v| ≤ η * ‖v‖ ^ 2 := by
      calc |(D (x + t • v) - D x) v v| = ‖(D (x + t • v) - D x) v v‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖D (x + t • v) - D x‖ * ‖v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ η * ‖v‖ * ‖v‖ := by gcongr; exact hη t ht
        _ = η * ‖v‖ ^ 2 := by ring
    have e2 : |(D (x + t • (-v)) - D x) (-v) (-v)| ≤ η * ‖v‖ ^ 2 := by
      have hs : x + t • (-v) = x + (-t) • v := by rw [smul_neg, neg_smul]
      calc |(D (x + t • (-v)) - D x) (-v) (-v)| = ‖(D (x + t • (-v)) - D x) (-v) (-v)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖D (x + t • (-v)) - D x‖ * ‖-v‖ * ‖-v‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ η * ‖v‖ * ‖v‖ := by
            rw [norm_neg, hs]; gcongr; exact hη (-t) (by rwa [abs_neg])
        _ = η * ‖v‖ ^ 2 := by ring
    have hsplit : G' t = (D (x + t • v) - D x) v v + (D (x + t • (-v)) - D x) (-v) (-v) := by
      simp only [hG'def, sub_apply, map_neg, neg_apply,
        neg_neg, hQ]
      ring
    rw [hsplit]
    calc _ ≤ |(D (x + t • v) - D x) v v| + |(D (x + t • (-v)) - D x) (-v) (-v)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hG0 : G 0 = 0 := by simp [hGdef]
  have hGbd : ∀ t ∈ Icc 0 h, |G t| ≤ 2 * η * ‖v‖ ^ 2 * h := by
    intro t ht
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := G) (f' := G') (s := Icc 0 h) (x := 0) (y := t) (C := 2 * η * ‖v‖ ^ 2)
      (fun s _ => (hG s).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs]; exact hG'bd s (by rw [abs_of_nonneg hs.1]; exact hs.2))
      (convex_Icc 0 h) (left_mem_Icc.mpr hh) ht
    rw [hG0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
    have hη0 : 0 ≤ 2 * η * ‖v‖ ^ 2 := by
      have := hG'bd 0 (by simp [hh]); linarith [abs_nonneg (G' 0)]
    calc |G t| ≤ 2 * η * ‖v‖ ^ 2 * t := this
      _ ≤ 2 * η * ‖v‖ ^ 2 * h := by gcongr; exact ht.2
  -- `F(t) = φ(x+tv) + φ(x-tv) - 2φ(x) - t² Q`, with `F' = G`
  set F : ℝ → ℝ := fun t => φ (x + t • v) + φ (x + t • (-v)) - 2 * φ x - t ^ 2 * Q with hFdef
  have hF : ∀ t, HasDerivAt F (G t) t := by
    intro t
    have h1 := hasDerivAt_line hd1 x v t
    have h2 := hasDerivAt_line hd1 x (-v) t
    have h3 : HasDerivAt (fun t : ℝ => t ^ 2 * Q) (2 * t * Q) t := by
      simpa using (hasDerivAt_pow 2 t).mul_const Q
    have := ((h1.add h2).sub_const (2 * φ x)).sub h3
    convert this using 1
  have hF0 : F 0 = 0 := by simp [hFdef]; ring
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := G) (s := Icc 0 h) (x := 0) (y := h) (C := 2 * η * ‖v‖ ^ 2 * h)
    (fun s _ => (hF s).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hGbd s hs)
    (convex_Icc 0 h) (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh)
  rw [hF0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh] at this
  have hFh : F h = φ (x + h • v) + φ (x - h • v) - 2 * φ x - h ^ 2 * Q := by
    simp only [hFdef, smul_neg, ← sub_eq_add_neg]
  rw [← hFh]
  calc |F h| ≤ 2 * η * ‖v‖ ^ 2 * h * h := this
    _ = 2 * η * ‖v‖ ^ 2 * h ^ 2 := by ring

end SecondDiff

/-! ### Grid restrictions -/

/-- An integer vector, viewed in `ℝ^d`. -/
def castV (e : Node d) : Pt d := fun l => (e l : ℝ)

lemma pos_add_eq (h : ℝ) (k e : Node d) : pos h (k + e) = pos h k + h • castV e := by
  funext i; simp [pos, castV, mul_add]

lemma pos_sub_eq (h : ℝ) (k e : Node d) : pos h (k - e) = pos h k - h • castV e := by
  funext i; simp [pos, castV, mul_sub]

lemma castV_unit (i : Fin d) : castV (unit i) = Pi.single i 1 := by
  funext l; by_cases hl : l = i <;> simp [castV, unit, Pi.single_apply, hl]

lemma castV_sub (e e' : Node d) : castV (e - e') = castV e - castV e' := by
  funext l; simp [castV]

lemma castV_add (e e' : Node d) : castV (e + e') = castV e + castV e' := by
  funext l; simp [castV]

lemma norm_castV_le {e : Node d} (he : IsStencil e) : ‖castV e‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro l
  rw [Real.norm_eq_abs]
  simp only [castV]
  exact_mod_cast he l

/-- The grid restriction `R_h φ`. -/
def restrict (φ : Pt d → ℝ) (h : ℝ) : GridFn d := fun k => φ (pos h k)

lemma d2_restrict (φ : Pt d → ℝ) (h : ℝ) (k e : Node d) :
    d2 (restrict φ h) k e
      = φ (pos h k + h • castV e) + φ (pos h k - h • castV e) - 2 * φ (pos h k) := by
  simp [d2, restrict, pos_add_eq, pos_sub_eq]

/-- Error of a single discrete second derivative of (13), for `φ ∈ C²`. -/
lemma D2_restrict_error {φ : Pt d → ℝ} (hφ : ContDiff ℝ 2 φ) {h η : ℝ} (hh : 0 < h)
    {k : Node d}
    (hη : ∀ y, dist y (pos h k) ≤ h →
      ‖fderiv ℝ (fderiv ℝ φ) y - fderiv ℝ (fderiv ℝ φ) (pos h k)‖ ≤ η)
    (s : ℝ) (i j : Fin d) :
    |D2 s h (restrict φ h) k i j - hess φ (pos h k) i j| ≤ 3 * η := by
  set x := pos h k with hx
  set D := fderiv ℝ (fderiv ℝ φ) x with hD
  have hη0 : 0 ≤ η :=
    le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ φ) x - D)) (hη x (by simp [hh.le]))
  have hh2 : 0 < h ^ 2 := by positivity
  -- the error in one direction
  have herr : ∀ e : Node d, IsStencil e →
      |d2 (restrict φ h) k e / h ^ 2 - D (castV e) (castV e)| ≤ 2 * η := by
    intro e he
    have hb := second_diff_bound hφ x (castV e) hh.le (η := η) (fun s hs => by
      apply hη
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |s| * ‖castV e‖ ≤ h * 1 := by
            gcongr
            exact norm_castV_le he
        _ = h := mul_one h)
    rw [d2_restrict]
    have hn : ‖castV e‖ ^ 2 ≤ 1 := by
      have := norm_castV_le he
      nlinarith [norm_nonneg (castV e)]
    rw [show φ (x + h • castV e) + φ (x - h • castV e) - 2 * φ x
        = (φ (x + h • castV e) + φ (x - h • castV e) - 2 * φ x
            - h ^ 2 * D (castV e) (castV e)) + h ^ 2 * D (castV e) (castV e) by ring,
      add_div, mul_div_cancel_left₀ _ hh2.ne', add_sub_cancel_right, abs_div,
      abs_of_pos hh2, div_le_iff₀ hh2]
    calc _ ≤ 2 * η * ‖castV e‖ ^ 2 * h ^ 2 := hb
      _ ≤ 2 * η * 1 * h ^ 2 := by gcongr
      _ = 2 * η * h ^ 2 := by ring
  have hsymm : ∀ v w : Pt d, D v w = D w v := by
    have := (hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    exact fun v w => this v w
  unfold D2
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have := herr (unit i) (isStencil_unit i)
    rw [castV_unit] at this
    unfold hess
    linarith
  · rw [if_neg hij]
    have ei := herr (unit i) (isStencil_unit i)
    have ej := herr (unit j) (isStencil_unit j)
    rw [castV_unit] at ei ej
    have hDij : hess φ x i j = D (Pi.single i 1) (Pi.single j 1) := rfl
    split_ifs with hs
    · have em := herr (unit i - unit j) (isStencil_sub hij)
      rw [castV_sub, castV_unit, castV_unit] at em
      have hexp : D (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 - Pi.single j 1)
          = D (Pi.single i 1) (Pi.single i 1) + D (Pi.single j 1) (Pi.single j 1)
            - 2 * D (Pi.single i 1) (Pi.single j 1) := by
        simp only [map_sub, sub_apply]
        rw [hsymm (Pi.single j 1) (Pi.single i 1)]
        ring
      rw [hDij]
      have hfrac : (d2 (restrict φ h) k (unit i) + d2 (restrict φ h) k (unit j)
          - d2 (restrict φ h) k (unit i - unit j)) / (2 * h ^ 2)
          = (d2 (restrict φ h) k (unit i) / h ^ 2 + d2 (restrict φ h) k (unit j) / h ^ 2
            - d2 (restrict φ h) k (unit i - unit j) / h ^ 2) / 2 := by
        ring
      rw [hfrac]
      rw [abs_le] at ei ej em ⊢
      constructor <;> linarith [ei.1, ei.2, ej.1, ej.2, em.1, em.2]
    · have em := herr (unit i + unit j) (isStencil_add hij)
      rw [castV_add, castV_unit, castV_unit] at em
      have hexp : D (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j 1)
          = D (Pi.single i 1) (Pi.single i 1) + D (Pi.single j 1) (Pi.single j 1)
            + 2 * D (Pi.single i 1) (Pi.single j 1) := by
        simp only [map_add, add_apply]
        rw [hsymm (Pi.single j 1) (Pi.single i 1)]
        ring
      rw [hDij]
      have hfrac : (d2 (restrict φ h) k (unit i + unit j) - d2 (restrict φ h) k (unit i)
          - d2 (restrict φ h) k (unit j)) / (2 * h ^ 2)
          = (d2 (restrict φ h) k (unit i + unit j) / h ^ 2 - d2 (restrict φ h) k (unit i) / h ^ 2
            - d2 (restrict φ h) k (unit j) / h ^ 2) / 2 := by
        ring
      rw [hfrac]
      rw [abs_le] at ei ej em ⊢
      constructor <;> linarith [ei.1, ei.2, ej.1, ej.2, em.1, em.2]

/-- **Consistency of `L⁰_h` for `C²` functions** (used in the proof of Theorem 3): uniformly over
the nodes in a compact set `K`, `L⁰_h(R_h φ) - a_{ij} ∂²_{ij} φ → 0`. Only boundedness of the
coefficients on `K` is used. -/
theorem consistency {φ : Pt d → ℝ} (hφ : ContDiff ℝ 2 φ) {K : Set (Pt d)} (hK : IsCompact K)
    (a : Fin d → Fin d → Pt d → ℝ) (Λ : ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ h, 0 < h → h < δ → ∀ k : Node d, pos h k ∈ K →
      (∀ i j, |a i j (pos h k)| ≤ Λ) →
      |Lh (C0 a) h (restrict φ h) k - ∑ i, ∑ j, a i j (pos h k) * hess φ (pos h k) i j| ≤ ε := by
  intro ε hε
  have hK1 : IsCompact (cthickening 1 K) := hK.cthickening
  have hcont : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have huc : UniformContinuousOn (fderiv ℝ (fderiv ℝ φ)) (cthickening 1 K) :=
    hK1.uniformContinuousOn_of_continuous hcont.continuousOn
  replace huc :=
    (Metric.uniformContinuousOn_iff_le (α := Pt d) (β := Pt d →L[ℝ] Pt d →L[ℝ] ℝ)).mp huc
  set Q := ((Fintype.card (Fin d) : ℝ) ^ 2 + 1) * (|Λ| + 1) with hQdef
  have hQ : 0 < Q := by rw [hQdef]; positivity
  set η := ε / (3 * Q) with hηdef
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ0, hδ0, hδ0'⟩ := huc η hη
  refine ⟨min δ0 1, lt_min hδ0 one_pos, fun h hh hδ k hk ha => ?_⟩
  have hhδ0 : h ≤ δ0 := le_trans hδ.le (min_le_left _ _)
  have hh1 : h ≤ 1 := le_trans hδ.le (min_le_right _ _)
  have hloc : ∀ y, dist y (pos h k) ≤ h →
      ‖fderiv ℝ (fderiv ℝ φ) y - fderiv ℝ (fderiv ℝ φ) (pos h k)‖ ≤ η := by
    intro y hy
    have h1 := hδ0' y (mem_cthickening_of_dist_le y (pos h k) 1 K hk (hy.trans hh1)) (pos h k)
      (self_subset_cthickening K hk) (hy.trans hhδ0)
    exact (le_of_eq (dist_eq_norm (fderiv ℝ (fderiv ℝ φ) y)
      (fderiv ℝ (fderiv ℝ φ) (pos h k))).symm).trans h1
  rw [Lh_C0, ← Finset.sum_sub_distrib]
  calc |∑ i, (∑ j, a i j (pos h k) * D2 (a i j (pos h k)) h (restrict φ h) k i j
          - ∑ j, a i j (pos h k) * hess φ (pos h k) i j)|
      = |∑ i, ∑ j, a i j (pos h k) *
          (D2 (a i j (pos h k)) h (restrict φ h) k i j - hess φ (pos h k) i j)| := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ ∑ i, ∑ j, |Λ| * (3 * η) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul ((ha i j).trans (le_abs_self Λ))
          (D2_restrict_error hφ hh hloc _ i j) (abs_nonneg _) (abs_nonneg _)
    _ = (Fintype.card (Fin d) : ℝ) ^ 2 * |Λ| * (3 * η) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ε := by
        have key : (Fintype.card (Fin d) : ℝ) ^ 2 * |Λ| ≤ Q := by
          rw [hQdef]; nlinarith [abs_nonneg Λ]
        calc (Fintype.card (Fin d) : ℝ) ^ 2 * |Λ| * (3 * η)
            = (Fintype.card (Fin d) : ℝ) ^ 2 * |Λ| * (ε / Q) := by
              rw [hηdef]; field_simp; try ring
          _ ≤ Q * (ε / Q) := mul_le_mul_of_nonneg_right key (div_pos hε hQ).le
          _ = ε := by field_simp

end DoubleDiv
