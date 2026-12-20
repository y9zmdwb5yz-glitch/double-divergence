module

public import Mathlib

@[expose] public section

/-!
# The discrete setting (Sections 2 and 4)

Formalization of: E. A. Pimentel, *Numerical methods for elliptic equations in
double-divergence form* (November 2026).

Grid nodes are integer vectors `k : Fin d → ℤ`; for a mesh size `h` the node `k` sits at
`pos h k = h k ∈ ℝ^d`. Grid functions are arbitrary functions `ℤ^d → ℝ`: only their values on a
finite set of nodes matter.

The results here are purely discrete and are stated for an abstract `Grid`: finite sets of nodes
`N ⊇ I` such that the stencil of each interior node lies in `N`. The concrete grid
`Ω ∩ hℤ^d` is built in `DoubleDiv.Grid`.

* `secondOrder_nonpos`, `firstOrder_nonpos`: the scheme (12)–(14) is of positive type (15)
  under symmetry and diagonal dominance (8).
* `maxPrinciple`: Step 2 of Proposition 3.
* `barrier_bound`: Step 1 of Proposition 3.
* `stability`: the estimate (20).
* `exists_solution`, `solution_unique`: Step 3 of Proposition 3.
* `duality`: identity (33).
* `l1_bound`: the first inequality in (34) (Lemma 4).
* `exists_adjoint_solution`: unique solvability of the adjoint scheme (32).
-/

open Finset

noncomputable section

namespace DoubleDiv

/-- Points of `ℝ^d` (with the sup norm and Lebesgue measure). -/
abbrev Pt (d : ℕ) := Fin d → ℝ

/-- Grid nodes are integer vectors. -/
abbrev Node (d : ℕ) := Fin d → ℤ

/-- Grid functions. -/
abbrev GridFn (d : ℕ) := Node d → ℝ

variable {d : ℕ}

lemma sum_div_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- The position `h k ∈ ℝ^d` of the node `k`. -/
def pos (h : ℝ) (k : Node d) : Pt d := fun i => h * (k i : ℝ)

/-- The unit integer vector `e_i`. -/
def unit (i : Fin d) : Node d := Pi.single i 1

/-- The unscaled centred second difference `v(k+e) + v(k-e) - 2 v(k)`. -/
def d2 (v : GridFn d) (k e : Node d) : ℝ := v (k + e) + v (k - e) - 2 * v k

/-- The discrete second derivative `∂²_{x_i x_j}` of (13). For `i ≠ j` the stencil depends on the
sign of `s = a_{ij}(x)`. -/
def D2 (s h : ℝ) (v : GridFn d) (k : Node d) (i j : Fin d) : ℝ :=
  if i = j then d2 v k (unit i) / h ^ 2
  else if s ≤ 0 then
    (d2 v k (unit i) + d2 v k (unit j) - d2 v k (unit i - unit j)) / (2 * h ^ 2)
  else (d2 v k (unit i + unit j) - d2 v k (unit i) - d2 v k (unit j)) / (2 * h ^ 2)

/-- The upwind difference (14), where `s = b_i(x)`. -/
def Dup (s h : ℝ) (v : GridFn d) (k : Node d) (i : Fin d) : ℝ :=
  if 0 < s then (v (k + unit i) - v k) / h
  else if s < 0 then (v k - v (k - unit i)) / h
  else 0

/-- Coefficients of a second-order operator `Tr (A D²u) + b · Du + c u`, see (11). -/
structure Coeffs (d : ℕ) where
  a : Fin d → Fin d → Pt d → ℝ
  b : Fin d → Pt d → ℝ
  c : Pt d → ℝ

/-- The discrete operator `L_h` of (12), with the Hessian (13) and the upwind gradient (14). -/
def Lh (C : Coeffs d) (h : ℝ) (v : GridFn d) (k : Node d) : ℝ :=
  (∑ i, ∑ j, C.a i j (pos h k) * D2 (C.a i j (pos h k)) h v k i j)
    + (∑ i, C.b i (pos h k) * Dup (C.b i (pos h k)) h v k i)
    + C.c (pos h k) * v k

/-! ### Linearity -/

section Linearity

variable (v w : GridFn d) (r : ℝ) (k e : Node d)

lemma d2_add : d2 (v + w) k e = d2 v k e + d2 w k e := by
  simp only [d2, Pi.add_apply]; ring

lemma d2_smul : d2 (r • v) k e = r * d2 v k e := by
  simp only [d2, Pi.smul_apply, smul_eq_mul]; ring

lemma d2_const : d2 (fun _ => r) k e = 0 := by
  simp only [d2]; ring

variable (s h : ℝ) (i j : Fin d)

lemma D2_add : D2 s h (v + w) k i j = D2 s h v k i j + D2 s h w k i j := by
  unfold D2; split_ifs <;> simp only [d2_add] <;> ring

lemma D2_smul : D2 s h (r • v) k i j = r * D2 s h v k i j := by
  unfold D2; split_ifs <;> simp only [d2_smul] <;> ring

lemma D2_const : D2 s h (fun _ => r) k i j = 0 := by
  unfold D2; split_ifs <;> simp only [d2_const] <;> ring

lemma Dup_add : Dup s h (v + w) k i = Dup s h v k i + Dup s h w k i := by
  unfold Dup; split_ifs <;> (try simp only [Pi.add_apply]) <;> ring

lemma Dup_smul : Dup s h (r • v) k i = r * Dup s h v k i := by
  unfold Dup; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring

lemma Dup_const : Dup s h (fun _ => r) k i = 0 := by
  unfold Dup; split_ifs <;> ring

variable (C : Coeffs d)

lemma Lh_add : Lh C h (v + w) k = Lh C h v k + Lh C h w k := by
  simp only [Lh, D2_add, Dup_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

lemma Lh_smul : Lh C h (r • v) k = r * Lh C h v k := by
  simp only [Lh, D2_smul, Dup_smul, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
  · refine Finset.sum_congr rfl fun i _ => ?_; ring
  · ring

lemma Lh_const : Lh C h (fun _ => r) k = C.c (pos h k) * r := by
  simp [Lh, D2_const, Dup_const]

/-- `L_h` at a fixed node, as a linear functional on grid functions. -/
def LhL (h : ℝ) (k : Node d) : GridFn d →ₗ[ℝ] ℝ where
  toFun v := Lh C h v k
  map_add' v w := Lh_add v w k h C
  map_smul' r v := Lh_smul v r k h C

lemma LhL_apply : LhL C h k v = Lh C h v k := rfl

lemma Lh_sub : Lh C h (v - w) k = Lh C h v k - Lh C h w k :=
  map_sub (LhL C h k) v w

lemma Lh_neg : Lh C h (-v) k = -Lh C h v k :=
  map_neg (LhL C h k) v

end Linearity

/-! ### Stencils and positive type -/

/-- A stencil direction: an integer vector with entries in `{-1, 0, 1}`. -/
def IsStencil (e : Node d) : Prop := ∀ l, |e l| ≤ 1

lemma isStencil_zero : IsStencil (0 : Node d) := fun l => by simp

lemma isStencil_neg {e : Node d} (he : IsStencil e) : IsStencil (-e) := fun l => by
  simpa [abs_neg] using he l

lemma isStencil_unit (i : Fin d) : IsStencil (unit i) := fun l => by
  by_cases h : l = i <;> simp [unit, Pi.single_apply, h]

lemma isStencil_sub {i j : Fin d} (hij : i ≠ j) : IsStencil (unit i - unit j) := fun l => by
  by_cases hi : l = i
  · simp [unit, Pi.single_apply, hi, hij]
  · by_cases hj : l = j <;> simp [unit, Pi.single_apply, hi, hj, Ne.symm hij]

lemma isStencil_add {i j : Fin d} (hij : i ≠ j) : IsStencil (unit i + unit j) := fun l => by
  by_cases hi : l = i
  · simp [unit, Pi.single_apply, hi, hij]
  · by_cases hj : l = j <;> simp [unit, Pi.single_apply, hi, hj, Ne.symm hij]

/-- At a discrete local maximum every centred second difference is nonpositive. -/
lemma d2_nonpos_of_max {v : GridFn d} {k : Node d}
    (hmax : ∀ e, IsStencil e → v (k + e) ≤ v k) {e : Node d} (he : IsStencil e) :
    d2 v k e ≤ 0 := by
  have h1 := hmax e he
  have h2 := hmax (-e) (isStencil_neg he)
  rw [← sub_eq_add_neg] at h2
  unfold d2; linarith

/-- The unscaled second-order part: `D2 s h v k i j = D2u s v k i j / h ^ 2`. -/
def D2u (s : ℝ) (v : GridFn d) (k : Node d) (i j : Fin d) : ℝ :=
  if i = j then d2 v k (unit i)
  else if s ≤ 0 then (d2 v k (unit i) + d2 v k (unit j) - d2 v k (unit i - unit j)) / 2
  else (d2 v k (unit i + unit j) - d2 v k (unit i) - d2 v k (unit j)) / 2

lemma D2_eq_D2u (s h : ℝ) (v : GridFn d) (k : Node d) (i j : Fin d) :
    D2 s h v k i j = D2u s v k i j / h ^ 2 := by
  unfold D2 D2u; split_ifs <;> field_simp <;> ring

/-- **Positive type, second-order part.** Under symmetry and diagonal dominance (8), the
second-order part of `L_h` is nonpositive at a discrete local maximum. -/
lemma secondOrder_nonpos (a : Fin d → Fin d → ℝ) (hsymm : ∀ i j, a i j = a j i)
    (hdd : ∀ i, ∑ j ∈ univ.erase i, |a i j| ≤ a i i) {h : ℝ} (hh : 0 < h)
    {v : GridFn d} {k : Node d} (hmax : ∀ e, IsStencil e → v (k + e) ≤ v k) :
    ∑ i, ∑ j, a i j * D2 (a i j) h v k i j ≤ 0 := by
  set δ : Fin d → ℝ := fun i => d2 v k (unit i) with hδ
  have hδ0 : ∀ i, δ i ≤ 0 := fun i => d2_nonpos_of_max hmax (isStencil_unit i)
  -- reduce to the unscaled operator
  have hscale : ∑ i, ∑ j, a i j * D2 (a i j) h v k i j
      = (∑ i, ∑ j, a i j * D2u (a i j) v k i j) / h ^ 2 := by
    rw [sum_div_aux]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_div_aux]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [D2_eq_D2u]; ring
  rw [hscale]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg h)
  -- termwise bound
  have hterm : ∀ i j, a i j * D2u (a i j) v k i j ≤
      if i = j then a i i * δ i else -(|a i j| * (δ i + δ j)) / 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [D2u, δ]
    · rw [if_neg hij]
      have hm1 : d2 v k (unit i - unit j) ≤ 0 := d2_nonpos_of_max hmax (isStencil_sub hij)
      have hm2 : d2 v k (unit i + unit j) ≤ 0 := d2_nonpos_of_max hmax (isStencil_add hij)
      simp only [D2u, if_neg hij]
      split_ifs with ha
      · rw [abs_of_nonpos ha]
        nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hm1]
      · push_neg at ha
        rw [abs_of_pos ha]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hm2]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ univ) => hterm i j
  refine hsum.trans ?_
  -- split off the diagonal
  have hsplit : ∀ i, (∑ j, if i = j then a i i * δ i else -(|a i j| * (δ i + δ j)) / 2)
      = a i i * δ i - ∑ j ∈ univ.erase i, |a i j| * (δ i + δ j) / 2 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (mem_univ i), if_pos rfl, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hj))]
    ring
  simp only [hsplit]
  -- symmetrize the off-diagonal part
  have hswap : ∑ i, ∑ j ∈ univ.erase i, |a i j| * δ j
      = ∑ i, ∑ j ∈ univ.erase i, |a i j| * δ i := by
    rw [Finset.sum_comm' (t' := univ) (s' := fun j => univ.erase j)]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hsymm]
    · intro i j
      simp [Finset.mem_erase, ne_comm]
  have hsum2 : ∑ i, ∑ j ∈ univ.erase i, |a i j| * (δ i + δ j) / 2
      = ∑ i, (∑ j ∈ univ.erase i, |a i j|) * δ i := by
    have e1 : ∀ i, ∑ j ∈ univ.erase i, |a i j| * (δ i + δ j) / 2
        = (∑ j ∈ univ.erase i, |a i j| * δ i) / 2 + (∑ j ∈ univ.erase i, |a i j| * δ j) / 2 := by
      intro i
      rw [sum_div_aux, sum_div_aux, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, ← sum_div_aux,
      ← sum_div_aux, hswap]
    rw [← add_div, ← Finset.sum_add_distrib]
    rw [sum_div_aux]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    ring
  rw [Finset.sum_sub_distrib, hsum2, ← Finset.sum_sub_distrib]
  apply Finset.sum_nonpos
  intro i _
  have hdd' := hdd i
  have := hδ0 i
  nlinarith

/-- **Positive type, first-order part.** The upwind term is nonpositive at a local maximum. -/
lemma firstOrder_nonpos (b : Fin d → ℝ) {h : ℝ} (hh : 0 < h) {v : GridFn d} {k : Node d}
    (hmax : ∀ e, IsStencil e → v (k + e) ≤ v k) : ∑ i, b i * Dup (b i) h v k i ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  have h1 := hmax (unit i) (isStencil_unit i)
  have h2 := hmax (-unit i) (isStencil_neg (isStencil_unit i))
  rw [← sub_eq_add_neg] at h2
  unfold Dup
  split_ifs with hb1 hb2
  · exact mul_nonpos_of_nonneg_of_nonpos hb1.le
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
  · exact mul_nonpos_of_nonpos_of_nonneg hb2.le (div_nonneg (by linarith) hh.le)
  · simp

/-! ### Grids and the maximum principle -/

/-- An abstract grid: finite node sets `N ⊇ I` (`I` = interior nodes) such that the stencil of
every interior node lies in `N`. -/
structure Grid (d : ℕ) where
  N : Finset (Node d)
  I : Finset (Node d)
  I_sub : I ⊆ N
  stencil : ∀ k ∈ I, ∀ e, IsStencil e → k + e ∈ N

/-- Symmetry, diagonal dominance (8) and `c ≤ 0`, at a point. -/
structure Admissible (C : Coeffs d) (x : Pt d) : Prop where
  symm : ∀ i j, C.a i j x = C.a j i x
  diagDom : ∀ i, ∑ j ∈ univ.erase i, |C.a i j x| ≤ C.a i i x
  c_nonpos : C.c x ≤ 0

/-- The operator is nonpositive at an interior node where `z` attains its maximum over `N` with a
positive value. -/
lemma Lh_nonpos_of_max (G : Grid d) (C : Coeffs d) {h : ℝ} (hh : 0 < h) {k : Node d}
    (hk : k ∈ G.I) (hC : Admissible C (pos h k)) {z : GridFn d}
    (hmaxN : ∀ k' ∈ G.N, z k' ≤ z k) (hz : 0 ≤ z k) : Lh C h z k ≤ 0 := by
  have hmax : ∀ e, IsStencil e → z (k + e) ≤ z k := fun e he => hmaxN _ (G.stencil k hk e he)
  have h1 := secondOrder_nonpos (fun i j => C.a i j (pos h k)) (fun i j => hC.symm i j)
    hC.diagDom hh hmax
  have h2 := firstOrder_nonpos (fun i => C.b i (pos h k)) hh hmax
  have h3 : C.c (pos h k) * z k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC.c_nonpos hz
  unfold Lh
  linarith

/-- **Discrete comparison principle** (Step 2 of Proposition 3). -/
theorem maxPrinciple (G : Grid d) (C : Coeffs d) {h : ℝ} (hh : 0 < h)
    (hC : ∀ k ∈ G.I, Admissible C (pos h k)) {z : GridFn d}
    (hL : ∀ k ∈ G.I, 0 < Lh C h z k) (hbd : ∀ k ∈ G.N, k ∉ G.I → z k ≤ 0) :
    ∀ k ∈ G.N, z k ≤ 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨k1, hk1N, hk1⟩ := hcon
  obtain ⟨k0, hk0N, hk0max⟩ := G.N.exists_max_image z ⟨k1, hk1N⟩
  have hz0 : 0 < z k0 := lt_of_lt_of_le hk1 (hk0max k1 hk1N)
  have hk0I : k0 ∈ G.I := by
    by_contra hnot
    exact absurd (hbd k0 hk0N hnot) (not_le.mpr hz0)
  have := Lh_nonpos_of_max G C hh hk0I (hC k0 hk0I) hk0max hz0.le
  linarith [hL k0 hk0I]

/-! ### The barrier (Step 1 of Proposition 3) -/

/-- An elementary inequality: `e^s + e^{-s} - 2 ≥ s²` (i.e. `2 cosh s - 2 ≥ s²`). -/
lemma sq_le_exp_add_exp_neg_sub_two {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 ≤ Real.exp s + Real.exp (-s) - 2 := by
  set x := s / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx0
  set E := Real.exp x with hE
  have hEpos : 0 < E := Real.exp_pos x
  have hEinv : Real.exp (-x) = E⁻¹ := by rw [Real.exp_neg]
  -- `E - E⁻¹ ≥ 2x`
  have key : 2 * x ≤ E - E⁻¹ := by
    have h1 : 2 * x * E ≤ E * E - 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (by nlinarith [sq_nonneg x] : (0:ℝ) ≤ E + (1 + x + x ^ 2 / 2) - 2 * x),
        sq_nonneg (x ^ 2)]
    have h2 : E⁻¹ * E = 1 := inv_mul_cancel₀ hEpos.ne'
    have h3 : 0 < E⁻¹ := inv_pos.mpr hEpos
    nlinarith
  have hs2 : Real.exp s = E * E := by rw [hE, ← Real.exp_add]; congr 1; rw [hx]; ring
  have hs3 : Real.exp (-s) = E⁻¹ * E⁻¹ := by
    rw [← hEinv, ← Real.exp_add]; congr 1; rw [hx]; ring
  have h4 : E * E⁻¹ = 1 := mul_inv_cancel₀ hEpos.ne'
  rw [hs2, hs3]
  have h5 : 0 ≤ E - E⁻¹ - 2 * x := by linarith
  have h6 : s = 2 * x := by rw [hx]; ring
  rw [h6]
  nlinarith [mul_nonneg h5 (by linarith : (0:ℝ) ≤ E - E⁻¹ + 2 * x)]

/-- The barrier `ψ(k) = β⁻¹ (e^{βM} - e^{β (x_{i₀} - m)})`, `x = pos h k`, of Proposition 3
(written without the translation used in the paper: the slab is `m ≤ x_{i₀} ≤ m + M`). -/
def barrier (β M m h : ℝ) (i₀ : Fin d) : GridFn d :=
  fun k => (Real.exp (β * M) - Real.exp (β * (pos h k i₀ - m))) / β

lemma pos_add (h : ℝ) (k e : Node d) (i : Fin d) : pos h (k + e) i = pos h k i + h * e i := by
  simp only [pos, Pi.add_apply, Int.cast_add]; ring

lemma pos_sub (h : ℝ) (k e : Node d) (i : Fin d) : pos h (k - e) i = pos h k i - h * e i := by
  simp only [pos, Pi.sub_apply, Int.cast_sub]; ring

lemma unit_apply (i l : Fin d) : (unit i) l = if l = i then 1 else 0 := by
  simp [unit, Pi.single_apply]

/-- The barrier depends on the node only through the coordinate `i₀`. -/
lemma barrier_shift (β M m h : ℝ) (i₀ : Fin d) (k e : Node d) :
    barrier β M m h i₀ (k + e) =
      (Real.exp (β * M) - Real.exp (β * (pos h k i₀ - m)) * Real.exp (β * h * e i₀)) / β ∧
    barrier β M m h i₀ (k - e) =
      (Real.exp (β * M) - Real.exp (β * (pos h k i₀ - m)) * Real.exp (-(β * h * e i₀))) / β := by
  constructor
  · simp only [barrier, pos_add, ← Real.exp_add]; congr 3; ring
  · simp only [barrier, pos_sub, ← Real.exp_add]; congr 3; ring

/-- Second differences of the barrier: only the `i₀`-component of the direction matters. -/
lemma d2_barrier (β M m h : ℝ) (hβ : β ≠ 0) (i₀ : Fin d) (k e : Node d) :
    d2 (barrier β M m h i₀) k e =
      -(Real.exp (β * (pos h k i₀ - m)) *
        (Real.exp (β * h * e i₀) + Real.exp (-(β * h * e i₀)) - 2)) / β := by
  obtain ⟨h1, h2⟩ := barrier_shift β M m h i₀ k e
  unfold d2
  rw [h1, h2]
  simp only [barrier]
  field_simp
  ring

/-- The barrier is nonnegative and bounded by `β⁻¹ e^{βM}` on the slab. -/
lemma barrier_bounds {β M m h : ℝ} (hβ : 0 < β) {i₀ : Fin d} {k : Node d}
    (hk : m ≤ pos h k i₀ ∧ pos h k i₀ ≤ m + M) :
    0 ≤ barrier β M m h i₀ k ∧ barrier β M m h i₀ k ≤ Real.exp (β * M) / β := by
  constructor
  · apply div_nonneg _ hβ.le
    rw [sub_nonneg]
    apply Real.exp_le_exp.mpr
    nlinarith [hk.2]
  · apply div_le_div_of_nonneg_right _ hβ.le
    linarith [Real.exp_pos (β * (pos h k i₀ - m))]

/-- Second differences of the barrier in a stencil direction: zero unless the direction has a
nonzero `i₀`-component, in which case the value is `-X (e^{βh} + e^{-βh} - 2) / β`. -/
lemma d2_barrier_stencil {β M m h : ℝ} (hβ : β ≠ 0) {i₀ : Fin d} {k e : Node d}
    (he : IsStencil e) :
    d2 (barrier β M m h i₀) k e = if e i₀ = 0 then 0 else
      -(Real.exp (β * (pos h k i₀ - m)) *
        (Real.exp (β * h) + Real.exp (-(β * h)) - 2)) / β := by
  rw [d2_barrier β M m h hβ i₀ k e]
  have h1 : -1 ≤ e i₀ ∧ e i₀ ≤ 1 := abs_le.mp (he i₀)
  have h3 : e i₀ = 0 ∨ e i₀ = 1 ∨ e i₀ = -1 := by omega
  rcases h3 with h0 | h1 | h1
  · rw [if_pos h0, h0]; norm_num
  · rw [if_neg (by omega), h1]; norm_num
  · rw [if_neg (by omega), h1]; push_cast; ring_nf

/-- The discrete Hessian of the barrier: only the `(i₀, i₀)` entry survives. -/
lemma D2_barrier {β M m h : ℝ} (hβ : β ≠ 0) {i₀ : Fin d} (k : Node d) (s : ℝ) (i j : Fin d) :
    D2 s h (barrier β M m h i₀) k i j = if i = i₀ ∧ j = i₀ then
      -(Real.exp (β * (pos h k i₀ - m)) *
        (Real.exp (β * h) + Real.exp (-(β * h)) - 2)) / β / h ^ 2 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [D2, if_pos rfl, and_self]
    rw [d2_barrier_stencil hβ (isStencil_unit i), unit_apply]
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  · have hR : ¬(i = i₀ ∧ j = i₀) := fun h' => hij (h'.1.trans h'.2.symm)
    rw [if_neg hR]
    simp only [D2, if_neg hij]
    rw [d2_barrier_stencil hβ (isStencil_unit i), d2_barrier_stencil hβ (isStencil_unit j),
      d2_barrier_stencil hβ (isStencil_sub hij), d2_barrier_stencil hβ (isStencil_add hij)]
    simp only [Pi.sub_apply, Pi.add_apply, unit_apply]
    by_cases hi : i₀ = i
    · subst hi
      have hj : i₀ ≠ j := hij
      simp [hj]
    · by_cases hj : i₀ = j
      · subst hj; simp [hi]
      · simp [hi, hj]

set_option maxHeartbeats 400000 in
/-- **Step 1 of Proposition 3.** With `β = (B+1)/λ`, the barrier satisfies `L_h ψ ≤ -1` at every
interior node. -/
lemma barrier_bound (C : Coeffs d) {h lam B M m : ℝ} {i₀ : Fin d} (hh : 0 < h)
    (hlam : 0 < lam) (hB : 0 ≤ B) {k : Node d}
    (hk : m ≤ pos h k i₀ ∧ pos h k i₀ ≤ m + M)
    (hC : Admissible C (pos h k)) (hell : lam ≤ C.a i₀ i₀ (pos h k))
    (hb : |C.b i₀ (pos h k)| ≤ B) :
    Lh C h (barrier ((B + 1) / lam) M m h i₀) k ≤ -1 := by
  have hβ : 0 < (B + 1) / lam := by positivity
  have hlb : lam * ((B + 1) / lam) = B + 1 := by field_simp
  generalize (B + 1) / lam = β at hβ hlb ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (β * (pos h k i₀ - m)) := ⟨_, rfl⟩
  have hXpos : 0 < X := hX ▸ Real.exp_pos _
  have hX1 : 1 ≤ X := hX ▸ Real.one_le_exp (mul_nonneg hβ.le (by linarith [hk.1]))
  obtain ⟨E1, hE1⟩ : ∃ E, E = Real.exp (β * h) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E, E = Real.exp (-(β * h)) := ⟨_, rfl⟩
  have hE1ge : 1 ≤ E1 := hE1 ▸ Real.one_le_exp (by positivity)
  have hE2le : 1 - E2 ≤ β * h := by rw [hE2]; linarith [Real.add_one_le_exp (-(β * h))]
  have hE2le1 : E2 ≤ 1 := hE2 ▸ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hcosh : (β * h) ^ 2 ≤ E1 + E2 - 2 := by
    rw [hE1, hE2]; exact sq_le_exp_add_exp_neg_sub_two (by positivity)
  -- second-order part
  have hsecond : ∑ i, ∑ j, C.a i j (pos h k) * D2 (C.a i j (pos h k)) h
      (barrier β M m h i₀) k i j = C.a i₀ i₀ (pos h k) * (-(X * (E1 + E2 - 2)) / β / h ^ 2) := by
    simp only [D2_barrier hβ.ne', mul_ite, mul_zero, ← hX, ← hE1, ← hE2]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [hi]
    · simp
  have hq : -(X * (E1 + E2 - 2)) / β / h ^ 2 ≤ -(β * X) := by
    have h1 : X * (β * h) ^ 2 ≤ X * (E1 + E2 - 2) := mul_le_mul_of_nonneg_left hcosh hXpos.le
    rw [div_div, div_le_iff₀ (by positivity)]
    have : -(β * X) * (β * h ^ 2) = -(X * (β * h) ^ 2) := by ring
    rw [this]
    linarith
  have hsecond_le : C.a i₀ i₀ (pos h k) * (-(X * (E1 + E2 - 2)) / β / h ^ 2)
      ≤ -(lam * β * X) := by
    have hq0 : -(X * (E1 + E2 - 2)) / β / h ^ 2 ≤ 0 :=
      hq.trans (neg_nonpos.mpr (mul_nonneg hβ.le hXpos.le))
    calc C.a i₀ i₀ (pos h k) * (-(X * (E1 + E2 - 2)) / β / h ^ 2)
        ≤ lam * (-(X * (E1 + E2 - 2)) / β / h ^ 2) := mul_le_mul_of_nonpos_right hell hq0
      _ ≤ lam * (-(β * X)) := mul_le_mul_of_nonneg_left hq hlam.le
      _ = -(lam * β * X) := by ring
  -- barrier values
  have hψk : barrier β M m h i₀ k = (Real.exp (β * M) - X) / β := by
    simp only [barrier, ← hX]
  have hψp : barrier β M m h i₀ (k + unit i₀) = (Real.exp (β * M) - X * E1) / β := by
    rw [(barrier_shift β M m h i₀ k (unit i₀)).1]
    simp [unit_apply, ← hX, ← hE1]
  have hψm : barrier β M m h i₀ (k - unit i₀) = (Real.exp (β * M) - X * E2) / β := by
    rw [(barrier_shift β M m h i₀ k (unit i₀)).2]
    simp [unit_apply, ← hX, ← hE2]
  -- first-order part
  have hDup : ∀ i, i ≠ i₀ → Dup (C.b i (pos h k)) h (barrier β M m h i₀) k i = 0 := by
    intro i hi
    have h1 : barrier β M m h i₀ (k + unit i) = barrier β M m h i₀ k := by
      rw [(barrier_shift β M m h i₀ k (unit i)).1]
      simp [unit_apply, Ne.symm hi, barrier]
    have h2 : barrier β M m h i₀ (k - unit i) = barrier β M m h i₀ k := by
      rw [(barrier_shift β M m h i₀ k (unit i)).2]
      simp [unit_apply, Ne.symm hi, barrier]
    unfold Dup; split_ifs <;> simp [h1, h2]
  have hfirst : ∑ i, C.b i (pos h k) * Dup (C.b i (pos h k)) h (barrier β M m h i₀) k i
      = C.b i₀ (pos h k) * Dup (C.b i₀ (pos h k)) h (barrier β M m h i₀) k i₀ := by
    rw [Finset.sum_eq_single i₀]
    · intro i _ hi; rw [hDup i hi, mul_zero]
    · simp
  have hfirst_le : C.b i₀ (pos h k) * Dup (C.b i₀ (pos h k)) h (barrier β M m h i₀) k i₀
      ≤ B * X := by
    obtain ⟨bb, hbb⟩ : ∃ bb, bb = C.b i₀ (pos h k) := ⟨_, rfl⟩
    rw [← hbb] at hb ⊢
    unfold Dup
    split_ifs with hb1 hb2
    · rw [hψp, hψk]
      have : ((Real.exp (β * M) - X * E1) / β - (Real.exp (β * M) - X) / β) / h
          = -(X * (E1 - 1)) / (β * h) := by field_simp; try ring
      rw [this]
      have hnum : -(X * (E1 - 1)) / (β * h) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hXpos.le (by linarith)))
          (by positivity)
      have : bb * (-(X * (E1 - 1)) / (β * h)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb1.le hnum
      exact this.trans (mul_nonneg hB hXpos.le)
    · rw [hψk, hψm]
      have : ((Real.exp (β * M) - X) / β - (Real.exp (β * M) - X * E2) / β) / h
          = -(X * (1 - E2)) / (β * h) := by field_simp; try ring
      rw [this]
      have habs : |bb| = -bb := abs_of_neg hb2
      have hquot : X * (1 - E2) / (β * h) ≤ X := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hE2le hXpos.le
      calc bb * (-(X * (1 - E2)) / (β * h)) = (-bb) * (X * (1 - E2) / (β * h)) := by ring
        _ ≤ (-bb) * X := mul_le_mul_of_nonneg_left hquot (by linarith)
        _ ≤ B * X := mul_le_mul_of_nonneg_right (by rw [← habs]; exact hb) hXpos.le
    · simp only [mul_zero]; positivity
  -- zero-order part
  have hzero : C.c (pos h k) * barrier β M m h i₀ k ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hC.c_nonpos (barrier_bounds hβ hk).1
  -- conclusion: `L_h ψ ≤ -λβX + BX = -X ≤ -1`
  unfold Lh
  rw [hsecond, hfirst]
  have : -(lam * β * X) + B * X = -X := by rw [hlb]; ring
  linarith

/-! ### Stability (Proposition 3) -/

/-- The stability constant `β⁻¹ e^{βM}` with `β = (B+1)/λ`. -/
def stabConst (lam B M : ℝ) : ℝ := Real.exp ((B + 1) / lam * M) / ((B + 1) / lam)

/-- Standing hypotheses of Proposition 3 for the grid `G`, coefficients `C` and mesh size `h`:
the nodes lie in the slab `m ≤ x_{i₀} ≤ m + M`; at interior nodes the coefficients are admissible,
`a_{i₀ i₀} ≥ λ` and `|b_{i₀}| ≤ B`. -/
structure StabHyp (G : Grid d) (C : Coeffs d) (h lam B m M : ℝ) (i₀ : Fin d) : Prop where
  hh : 0 < h
  hlam : 0 < lam
  hB : 0 ≤ B
  slab : ∀ k ∈ G.N, m ≤ pos h k i₀ ∧ pos h k i₀ ≤ m + M
  adm : ∀ k ∈ G.I, Admissible C (pos h k)
  ell : ∀ k ∈ G.I, lam ≤ C.a i₀ i₀ (pos h k)
  drift : ∀ k ∈ G.I, |C.b i₀ (pos h k)| ≤ B

lemma stabConst_pos {lam B M : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B) : 0 < stabConst lam B M := by
  unfold stabConst; positivity

/-- One-sided version of the stability estimate. -/
lemma stability_upper {G : Grid d} {C : Coeffs d} {h lam B m M : ℝ} {i₀ : Fin d}
    (H : StabHyp G C h lam B m M i₀) {v : GridFn d} {Fb Gb : ℝ} (hFb : 0 ≤ Fb) (hGb : 0 ≤ Gb)
    (hF : ∀ k ∈ G.I, -Fb ≤ Lh C h v k) (hG : ∀ k ∈ G.N, k ∉ G.I → v k ≤ Gb) :
    ∀ k ∈ G.N, v k ≤ Gb + stabConst lam B M * Fb := by
  set β := (B + 1) / lam with hβdef
  have hβ : 0 < β := by have := H.hlam; have := H.hB; positivity
  set ψ := barrier β M m h i₀ with hψ
  have hK : stabConst lam B M = Real.exp (β * M) / β := rfl
  intro k hk
  -- for every `θ > 0`, `v ≤ Gb + (Fb + θ) ψ`
  have hθ : ∀ θ : ℝ, 0 < θ → v k ≤ Gb + (Fb + θ) * ψ k := by
    intro θ hθ
    set z : GridFn d := v - (fun _ => Gb) - (Fb + θ) • ψ with hz
    have hLz : ∀ k' ∈ G.I, 0 < Lh C h z k' := by
      intro k' hk'
      have hlin : Lh C h z k' = Lh C h v k' - C.c (pos h k') * Gb - (Fb + θ) * Lh C h ψ k' := by
        rw [hz, Lh_sub, Lh_sub, Lh_const, Lh_smul]
      rw [hlin]
      have h1 := hF k' hk'
      have h2 : Lh C h ψ k' ≤ -1 :=
        barrier_bound C H.hh H.hlam H.hB (H.slab k' (G.I_sub hk')) (H.adm k' hk')
          (H.ell k' hk') (H.drift k' hk')
      have h3 : C.c (pos h k') * Gb ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (H.adm k' hk').c_nonpos hGb
      nlinarith
    have hbz : ∀ k' ∈ G.N, k' ∉ G.I → z k' ≤ 0 := by
      intro k' hk' hk'I
      have h1 := hG k' hk' hk'I
      have h2 := (barrier_bounds hβ (H.slab k' hk')).1
      simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    have := maxPrinciple G C H.hh H.adm hLz hbz k hk
    simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hψk := (barrier_bounds hβ (H.slab k hk)).2
  rw [hK]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hKpos : 0 < Real.exp (β * M) / β := by positivity
  have := hθ (ε / (Real.exp (β * M) / β)) (by positivity)
  have h2 : (Fb + ε / (Real.exp (β * M) / β)) * ψ k
      ≤ (Fb + ε / (Real.exp (β * M) / β)) * (Real.exp (β * M) / β) :=
    mul_le_mul_of_nonneg_left hψk (by positivity)
  have h3 : (Fb + ε / (Real.exp (β * M) / β)) * (Real.exp (β * M) / β)
      = Real.exp (β * M) / β * Fb + ε := by
    field_simp; try ring
  linarith

/-- **Stability estimate (20)** of Proposition 3. -/
theorem stability {G : Grid d} {C : Coeffs d} {h lam B m M : ℝ} {i₀ : Fin d}
    (H : StabHyp G C h lam B m M i₀) {v : GridFn d} {Fb Gb : ℝ} (hFb : 0 ≤ Fb) (hGb : 0 ≤ Gb)
    (hF : ∀ k ∈ G.I, |Lh C h v k| ≤ Fb) (hG : ∀ k ∈ G.N, k ∉ G.I → |v k| ≤ Gb) :
    ∀ k ∈ G.N, |v k| ≤ Gb + stabConst lam B M * Fb := by
  intro k hk
  rw [abs_le]
  constructor
  · have := stability_upper H (v := -v) hFb hGb
      (fun k' hk' => by rw [Lh_neg]; linarith [abs_le.mp (hF k' hk')])
      (fun k' hk' hk'I => by simp only [Pi.neg_apply]; linarith [abs_le.mp (hG k' hk' hk'I)])
      k hk
    simp only [Pi.neg_apply] at this
    linarith
  · exact stability_upper H hFb hGb (fun k' hk' => by linarith [abs_le.mp (hF k' hk')])
      (fun k' hk' hk'I => by linarith [abs_le.mp (hG k' hk' hk'I)]) k hk

/-! ### Unique solvability (Step 3 of Proposition 3) -/

/-- Extension by zero of a function defined on the interior nodes. -/
def extI (I : Finset (Node d)) (w : I → ℝ) : GridFn d :=
  fun k => if hk : k ∈ I then w ⟨k, hk⟩ else 0

lemma extI_add (I : Finset (Node d)) (w w' : I → ℝ) : extI I (w + w') = extI I w + extI I w' := by
  funext k; simp only [extI, Pi.add_apply]; split_ifs <;> simp

lemma extI_smul (I : Finset (Node d)) (r : ℝ) (w : I → ℝ) : extI I (r • w) = r • extI I w := by
  funext k; simp only [extI, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- The square linear system of Step 3: unknowns on `I`, homogeneous data on `N \ I`. -/
def Tlin (G : Grid d) (C : Coeffs d) (h : ℝ) : (G.I → ℝ) →ₗ[ℝ] (G.I → ℝ) where
  toFun w := fun k => Lh C h (extI G.I w) k.1
  map_add' w w' := by funext k; simp only [Pi.add_apply]; rw [extI_add, Lh_add]
  map_smul' r w := by
    funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [extI_smul, Lh_smul]

lemma Tlin_injective {G : Grid d} {C : Coeffs d} {h lam B m M : ℝ} {i₀ : Fin d}
    (H : StabHyp G C h lam B m M i₀) : Function.Injective (Tlin G C h) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have hstab := stability H (v := extI G.I w) (Fb := 0) (Gb := 0) le_rfl le_rfl
    (fun k hk => by
      have := congr_fun hw ⟨k, hk⟩
      simp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rw [this, abs_zero])
    (fun k _ hkI => by simp [extI, hkI])
  funext k
  have := hstab k.1 (G.I_sub k.2)
  simp only [extI, dif_pos k.2, mul_zero, add_zero, abs_nonpos_iff] at this
  simpa using this

/-- **Existence** for the scheme `L_h v = F` in `I`, `v = B₀` on `N \ I` (Proposition 3). -/
theorem exists_solution {G : Grid d} {C : Coeffs d} {h lam B m M : ℝ} {i₀ : Fin d}
    (H : StabHyp G C h lam B m M i₀) (F B₀ : GridFn d) :
    ∃ v : GridFn d, (∀ k ∈ G.I, Lh C h v k = F k) ∧ (∀ k ∈ G.N, k ∉ G.I → v k = B₀ k) := by
  have hsurj : Function.Surjective (Tlin G C h) :=
    LinearMap.injective_iff_surjective.mp (Tlin_injective H)
  set g : GridFn d := fun k => if k ∈ G.I then 0 else B₀ k with hg
  obtain ⟨w, hw⟩ := hsurj (fun k => F k.1 - Lh C h g k.1)
  refine ⟨extI G.I w + g, fun k hk => ?_, fun k _ hkI => ?_⟩
  · have := congr_fun hw ⟨k, hk⟩
    simp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [Lh_add, this]; ring
  · simp [extI, hg, hkI]

/-- **Uniqueness**: two solutions with the same data agree on the nodes. -/
theorem solution_unique {G : Grid d} {C : Coeffs d} {h lam B m M : ℝ} {i₀ : Fin d}
    (H : StabHyp G C h lam B m M i₀) {v w : GridFn d}
    (hL : ∀ k ∈ G.I, Lh C h v k = Lh C h w k) (hB : ∀ k ∈ G.N, k ∉ G.I → v k = w k) :
    ∀ k ∈ G.N, v k = w k := by
  intro k hk
  have := stability H (v := v - w) (Fb := 0) (Gb := 0) le_rfl le_rfl
    (fun k' hk' => by rw [Lh_sub, hL k' hk', sub_self, abs_zero])
    (fun k' hk' hk'I => by simp [hB k' hk' hk'I]) k hk
  simp only [mul_zero, add_zero, abs_nonpos_iff, Pi.sub_apply] at this
  linarith

/-! ### The discrete adjoint (Section 4) -/

/-- Matrix entries `L_h(x, y)` of the operator, see (31). -/
def Lmat (C : Coeffs d) (h : ℝ) (k m : Node d) : ℝ := Lh C h (Pi.single m 1) k

/-- `L_h v` at `k` only depends on the values of `v` on the stencil of `k`. -/
lemma Lh_local (C : Coeffs d) (h : ℝ) {v w : GridFn d} {k : Node d}
    (hvw : ∀ e, IsStencil e → v (k + e) = w (k + e)) : Lh C h v k = Lh C h w k := by
  have h0 : v k = w k := by simpa using hvw 0 isStencil_zero
  have hd2 : ∀ e, IsStencil e → d2 v k e = d2 w k e := by
    intro e he
    have h1 := hvw e he
    have h2 := hvw (-e) (isStencil_neg he)
    rw [← sub_eq_add_neg] at h2
    simp only [d2, h1, h2, h0]
  have hD2 : ∀ s i j, D2 s h v k i j = D2 s h w k i j := by
    intro s i j
    unfold D2
    split_ifs with hij
    · rw [hd2 _ (isStencil_unit i)]
    · rw [hd2 _ (isStencil_unit i), hd2 _ (isStencil_unit j), hd2 _ (isStencil_sub hij)]
    · rw [hd2 _ (isStencil_unit i), hd2 _ (isStencil_unit j), hd2 _ (isStencil_add hij)]
  have hDup : ∀ s i, Dup s h v k i = Dup s h w k i := by
    intro s i
    have h1 := hvw (unit i) (isStencil_unit i)
    have h2 := hvw (-unit i) (isStencil_neg (isStencil_unit i))
    rw [← sub_eq_add_neg] at h2
    simp only [Dup, h1, h2, h0]
  simp only [Lh, hD2, hDup, h0]

/-- Matrix representation of `L_h` at interior nodes. -/
lemma Lh_eq_sum_Lmat (G : Grid d) (C : Coeffs d) (h : ℝ) {k : Node d} (hk : k ∈ G.I)
    (v : GridFn d) : Lh C h v k = ∑ m ∈ G.N, Lmat C h k m * v m := by
  set w : GridFn d := ∑ m ∈ G.N, v m • (Pi.single m (1 : ℝ) : GridFn d) with hw
  have hvw : ∀ e, IsStencil e → v (k + e) = w (k + e) := by
    intro e he
    have hmem := G.stencil k hk e he
    simp only [hw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [hmem]
  rw [Lh_local C h hvw, ← LhL_apply, hw, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul, LhL_apply, Lmat, mul_comm]

/-- The discrete adjoint operator `(L_h^* u)(y) = ∑_{x ∈ I} L_h(x,y) u(x)`, see (32). -/
def Lstar (G : Grid d) (C : Coeffs d) (h : ℝ) (u : GridFn d) (m : Node d) : ℝ :=
  ∑ k ∈ G.I, Lmat C h k m * u k

/-- **Discrete duality (33).** -/
theorem duality (G : Grid d) (C : Coeffs d) (h : ℝ) {φ : GridFn d}
    (hφ : ∀ m ∈ G.N, m ∉ G.I → φ m = 0) (u : GridFn d) :
    ∑ k ∈ G.I, Lh C h φ k * u k = ∑ m ∈ G.I, φ m * Lstar G C h u m := by
  calc ∑ k ∈ G.I, Lh C h φ k * u k = ∑ k ∈ G.I, ∑ m ∈ G.N, Lmat C h k m * φ m * u k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Lh_eq_sum_Lmat G C h hk, Finset.sum_mul]
    _ = ∑ m ∈ G.N, ∑ k ∈ G.I, φ m * (Lmat C h k m * u k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ∑ m ∈ G.N, φ m * Lstar G C h u m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Lstar, Finset.mul_sum]
    _ = ∑ m ∈ G.I, φ m * Lstar G C h u m := by
        symm
        apply Finset.sum_subset G.I_sub
        intro m hmN hmI
        rw [hφ m hmN hmI, zero_mul]

/-- **Lemma 4, first inequality in (34)**: the `ℓ¹` bound for the adjoint scheme, by duality and
the discrete maximum principle. -/
theorem l1_bound {G : Grid d} {C : Coeffs d} {h lam B m M : ℝ} {i₀ : Fin d}
    (H : StabHyp G C h lam B m M i₀) {u f : GridFn d}
    (hu : ∀ y ∈ G.I, Lstar G C h u y = f y) :
    ∑ k ∈ G.I, |u k| ≤ stabConst lam B M * ∑ k ∈ G.I, |f k| := by
  set K := stabConst lam B M
  set ψ : GridFn d := fun k => if 0 ≤ u k then 1 else -1 with hψ
  obtain ⟨φ, hφI, hφB⟩ := exists_solution H ψ 0
  have hφbd : ∀ k ∈ G.N, |φ k| ≤ K := by
    intro k hk
    have := stability H (v := φ) (Fb := 1) (Gb := 0) zero_le_one le_rfl
      (fun k' hk' => by rw [hφI k' hk']; simp only [hψ]; split_ifs <;> simp)
      (fun k' hk' hk'I => by rw [hφB k' hk' hk'I]; simp) k hk
    simpa using this
  calc ∑ k ∈ G.I, |u k| = ∑ k ∈ G.I, Lh C h φ k * u k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hφI k hk]
        simp only [hψ]
        split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · rw [abs_of_neg (not_le.mp h0)]; ring
    _ = ∑ y ∈ G.I, φ y * Lstar G C h u y :=
        duality G C h (fun m hm hmI => by rw [hφB m hm hmI]; rfl) u
    _ = ∑ y ∈ G.I, φ y * f y := Finset.sum_congr rfl fun y hy => by rw [hu y hy]
    _ ≤ ∑ y ∈ G.I, K * |f y| := Finset.sum_le_sum fun y hy => by
        calc φ y * f y ≤ |φ y * f y| := le_abs_self _
          _ = |φ y| * |f y| := abs_mul _ _
          _ ≤ K * |f y| := mul_le_mul_of_nonneg_right (hφbd y (G.I_sub hy)) (abs_nonneg _)
    _ = K * ∑ y ∈ G.I, |f y| := (Finset.mul_sum _ _ _).symm

/-- The adjoint system as a linear map on functions on the interior nodes. -/
def Slin (G : Grid d) (C : Coeffs d) (h : ℝ) : (G.I → ℝ) →ₗ[ℝ] (G.I → ℝ) where
  toFun u := fun m => Lstar G C h (extI G.I u) m.1
  map_add' u u' := by
    funext m; simp only [Pi.add_apply, Lstar, extI_add, ← Finset.sum_add_distrib, mul_add]
  map_smul' r u := by
    funext m
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Lstar, extI_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- **Unique solvability of the adjoint scheme (32)** (proof of Lemma 4). -/
theorem exists_adjoint_solution {G : Grid d} {C : Coeffs d} {h lam B m M : ℝ} {i₀ : Fin d}
    (H : StabHyp G C h lam B m M i₀) (f : GridFn d) :
    ∃ u : GridFn d, (∀ k, k ∉ G.I → u k = 0) ∧ ∀ y ∈ G.I, Lstar G C h u y = f y := by
  have hinj : Function.Injective (Slin G C h) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hb := l1_bound H (u := extI G.I u) (f := 0) (fun y hy => by
      have := congr_fun hu ⟨y, hy⟩
      simpa [Slin] using this)
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero] at hb
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (extI G.I u k))).mp
      (le_antisymm hb (Finset.sum_nonneg fun k _ => abs_nonneg _))
    funext k
    have := hz k.1 k.2
    simpa [extI, k.2] using this
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) (fun y => f y.1)
  refine ⟨extI G.I u, fun k hk => by simp [extI, hk], fun y hy => ?_⟩
  have := congr_fun hu ⟨y, hy⟩
  simpa [Slin] using this

/-- Uniqueness of the adjoint solution on the interior nodes. -/
theorem adjoint_solution_unique {G : Grid d} {C : Coeffs d} {h lam B m M : ℝ} {i₀ : Fin d}
    (H : StabHyp G C h lam B m M i₀) {u u' f : GridFn d}
    (hu : ∀ y ∈ G.I, Lstar G C h u y = f y) (hu' : ∀ y ∈ G.I, Lstar G C h u' y = f y) :
    ∀ k ∈ G.I, u k = u' k := by
  have hb := l1_bound H (u := u - u') (f := 0) (fun y hy => by
    simp only [Lstar, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
    have h1 := hu y hy
    have h2 := hu' y hy
    simp only [Lstar] at h1 h2
    rw [h1, h2, sub_self])
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero] at hb
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg ((u - u') k))).mp
    (le_antisymm hb (Finset.sum_nonneg fun k _ => abs_nonneg _))
  intro k hk
  have := hz k hk
  simp only [Pi.sub_apply, abs_eq_zero] at this
  linarith

end DoubleDiv
