module

public import Mathlib
public import DoubleDiv.Discrete

@[expose] public section

/-!
# The concrete grid `Ω ∩ hℤ^d` (Definition 2)

For a bounded set `Ω ⊆ ℝ^d` and `h > 0`:
* `nodesF Ω h` is the finite set of nodes `k` with `h k ∈ Ω`;
* `intF Ω h` is the set of interior nodes, those whose closed cube `h k + [-h, h]^d` lies in `Ω`;
* `gridOf Ω hΩ h hh` packages them as a `Grid`.

We also prove that every node of the boundary layer lies within distance `h` (in the sup norm)
of `∂Ω` (`exists_frontier_near`), and that bounded sets lie in a slab (`exists_slab`).
-/

open Finset Bornology

noncomputable section

namespace DoubleDiv

open Classical

variable {d : ℕ}

/-- The nodes `Ω ∩ hℤ^d`, as integer vectors. -/
def nodeSet (Ω : Set (Pt d)) (h : ℝ) : Set (Node d) := {k | pos h k ∈ Ω}

/-- The interior nodes of Definition 2: the closed cube `x + [-h, h]^d` lies in `Ω`. -/
def intSet (Ω : Set (Pt d)) (h : ℝ) : Set (Node d) :=
  {k | ∀ y : Pt d, (∀ i, |y i - pos h k i| ≤ h) → y ∈ Ω}

lemma nodeSet_finite {Ω : Set (Pt d)} (hΩ : IsBounded Ω) {h : ℝ} (hh : 0 < h) :
    (nodeSet Ω h).Finite := by
  obtain ⟨R, hR⟩ := hΩ.exists_norm_le
  set n : ℤ := ⌈R / h⌉ with hn
  apply Set.Finite.subset
    (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-n) n) (fun _ => Set.finite_Icc _ _))
  intro k hk
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i
  have hx := hR _ hk
  have hi : |h * (k i : ℝ)| ≤ R := by
    have := norm_le_pi_norm (pos h k) i
    simp only [Real.norm_eq_abs, pos] at this
    linarith
  rw [abs_mul, abs_of_pos hh] at hi
  have hki : |(k i : ℝ)| ≤ R / h := by rw [le_div_iff₀ hh]; linarith
  have hceil : R / h ≤ (n : ℝ) := Int.le_ceil _
  have h1 : ((k i : ℤ) : ℝ) ≤ n := le_trans (le_abs_self _) (hki.trans hceil)
  have h2 : -(n : ℝ) ≤ ((k i : ℤ) : ℝ) := by
    have := neg_abs_le ((k i : ℤ) : ℝ); linarith
  constructor
  · exact_mod_cast h2
  · exact_mod_cast h1

/-- The finite set of grid nodes (by convention empty if `Ω ∩ hℤ^d` is infinite). -/
def nodesF (Ω : Set (Pt d)) (h : ℝ) : Finset (Node d) :=
  if hfin : (nodeSet Ω h).Finite then hfin.toFinset else ∅

/-- The finite set of interior nodes. -/
def intF (Ω : Set (Pt d)) (h : ℝ) : Finset (Node d) :=
  (nodesF Ω h).filter (fun k => k ∈ intSet Ω h)

lemma mem_nodesF {Ω : Set (Pt d)} (hΩ : IsBounded Ω) {h : ℝ} (hh : 0 < h) {k : Node d} :
    k ∈ nodesF Ω h ↔ pos h k ∈ Ω := by
  unfold nodesF
  rw [dif_pos (nodeSet_finite hΩ hh), Set.Finite.mem_toFinset]
  rfl

lemma intSet_pos_mem {Ω : Set (Pt d)} {h : ℝ} (hh : 0 ≤ h) {k : Node d} (hk : k ∈ intSet Ω h) :
    pos h k ∈ Ω :=
  hk _ (fun i => by simp [hh])

lemma mem_intF {Ω : Set (Pt d)} (hΩ : IsBounded Ω) {h : ℝ} (hh : 0 < h) {k : Node d} :
    k ∈ intF Ω h ↔ k ∈ intSet Ω h := by
  unfold intF
  rw [Finset.mem_filter, mem_nodesF hΩ hh]
  exact ⟨fun hk => hk.2, fun hk => ⟨intSet_pos_mem hh.le hk, hk⟩⟩

lemma intF_subset_nodesF (Ω : Set (Pt d)) (h : ℝ) : intF Ω h ⊆ nodesF Ω h :=
  Finset.filter_subset _ _

/-- Points within (sup-)distance `h` of an interior node lie in `Ω`. -/
lemma mem_of_intF {Ω : Set (Pt d)} (hΩ : IsBounded Ω) {h : ℝ} (hh : 0 < h) {k : Node d}
    (hk : k ∈ intF Ω h) {y : Pt d} (hy : ∀ i, |y i - pos h k i| ≤ h) : y ∈ Ω :=
  (mem_intF hΩ hh).mp hk y hy

/-- The concrete grid of Definition 2. -/
def gridOf (Ω : Set (Pt d)) (hΩ : IsBounded Ω) (h : ℝ) (hh : 0 < h) : Grid d where
  N := nodesF Ω h
  I := intF Ω h
  I_sub := Finset.filter_subset _ _
  stencil := by
    intro k hk e he
    rw [mem_nodesF hΩ hh]
    apply mem_of_intF hΩ hh hk
    intro i
    rw [pos_add, add_sub_cancel_left, abs_mul, abs_of_pos hh]
    have h1 : |(e i : ℝ)| ≤ 1 := by exact_mod_cast he i
    nlinarith [abs_nonneg ((e i : ℝ))]

@[simp] lemma gridOf_N (Ω : Set (Pt d)) (hΩ : IsBounded Ω) (h : ℝ) (hh : 0 < h) :
    (gridOf Ω hΩ h hh).N = nodesF Ω h := rfl

@[simp] lemma gridOf_I (Ω : Set (Pt d)) (hΩ : IsBounded Ω) (h : ℝ) (hh : 0 < h) :
    (gridOf Ω hΩ h hh).I = intF Ω h := rfl

/-- Every node of the boundary layer `∂Ω_h = N_h \ Ω°_h` lies within distance `h` of `∂Ω`
(the paper has `√d h` for the Euclidean norm; we use the sup norm). -/
lemma exists_frontier_near {Ω : Set (Pt d)} (hΩ : IsBounded Ω) {h : ℝ} (hh : 0 < h)
    {k : Node d} (hkN : k ∈ nodesF Ω h) (hkI : k ∉ intF Ω h) :
    ∃ q ∈ frontier Ω, dist (pos h k) q ≤ h := by
  rw [mem_nodesF hΩ hh] at hkN
  rw [mem_intF hΩ hh] at hkI
  simp only [intSet, Set.mem_setOf_eq, not_forall, exists_prop] at hkI
  obtain ⟨y, hy, hyΩ⟩ := hkI
  have hne : Ω ≠ Set.univ := fun h' => hyΩ (h' ▸ Set.mem_univ y)
  obtain ⟨q, hq, hqd⟩ := exists_mem_frontier_infDist_compl_eq_dist hkN hne
  refine ⟨q, hq, ?_⟩
  rw [← hqd]
  calc Metric.infDist (pos h k) Ωᶜ ≤ dist (pos h k) y := Metric.infDist_le_dist_of_mem hyΩ
    _ ≤ h := by
      rw [dist_pi_le_iff hh.le]
      intro i
      rw [Real.dist_eq, abs_sub_comm]
      exact hy i

/-- A bounded set lies in a slab `m ≤ x_{i₀} ≤ m + M`. -/
lemma exists_slab {Ω : Set (Pt d)} (hΩ : IsBounded Ω) (i₀ : Fin d) :
    ∃ m M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ω, m ≤ x i₀ ∧ x i₀ ≤ m + M := by
  obtain ⟨R, hR⟩ := hΩ.exists_norm_le
  refine ⟨-|R|, 2 * |R|, by positivity, fun x hx => ?_⟩
  have h1 : |x i₀| ≤ R := by
    have := norm_le_pi_norm x i₀
    rw [Real.norm_eq_abs] at this
    linarith [hR x hx]
  have h2 := abs_le.mp h1
  constructor <;> linarith [le_abs_self R]

end DoubleDiv
