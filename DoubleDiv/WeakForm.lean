module

public import Mathlib
public import DoubleDiv.Revised

@[expose] public section

/-!
# The weak formulations as ordinary integral identities

`IsWeakSolution` and `IsWeakSolutionD` are stated with Bochner integrals, which are `0` for
non-integrable integrands. This file shows that, under the hypotheses of the main theorems, each
predicate is equivalent to the same identity together with the integrability of both volume
integrands, for every admissible test function (`C²` on `ℝ^d`, vanishing on `∂Ω`).

The equivalences use neither the Schauder hypothesis nor the discrete ABP estimate. The boundary
functional `B` of Theorems 1 and 2 keeps its meaning; only the two volume integrals are concerned.
-/

open Set Filter Topology Metric MeasureTheory Bornology Finset
open scoped ENNReal

namespace DoubleDiv

namespace WeakForm

variable {d : ℕ} {Ω : Set (Pt d)} {a : Fin d → Fin d → Pt d → ℝ}
  {lam Lam : ℝ} {u f : Pt d → ℝ}

/-- The weak identity of `IsWeakSolution` with explicit integrability of both sides. -/
def WeakWithIntegrability (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ)
    (f u : Pt d → ℝ) : Prop :=
  ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
    IntegrableOn (fun x => u x * Aop a φ x) Ω ∧
    IntegrableOn (fun x => f x * φ x) Ω ∧
    (∫ x in Ω, u x * Aop a φ x) = ∫ x in Ω, f x * φ x

/-- Under the hypotheses shared by `theorem3_rate` and `theorem3`, `IsWeakSolution` is the usual
weak formulation. -/
theorem weak_iff_integrable (H : Thm3Hyp Ω a lam Lam)
    (hf : IntegrableOn f Ω) (hu : IntegrableOn u Ω) :
    IsWeakSolution Ω a f u ↔ WeakWithIntegrability Ω a f u := by
  constructor
  · intro hw φ hφ hb
    have h1 := H.integrableOn_pairing hu hφ
    have h2 := integrableOn_source_mul H.isOpen H.isBounded hf hφ.continuous
    exact ⟨h1, h2, hw φ hφ hb⟩
  · intro hw φ hφ hb
    exact (hw φ hφ hb).2.2

/-- The same under the hypotheses of `theorem3_weak`: on the bounded set `Ω`, with `d > 1`,
`u ∈ L^{d/(d-1)}(Ω)` is integrable. -/
theorem weak_iff_integrable_pExp (H : Thm3Hyp Ω a lam Lam) (hd : 1 < d)
    (hf : IntegrableOn f Ω)
    (hu : MemLp u (ENNReal.ofReal (pExp d)) (volume.restrict Ω)) :
    IsWeakSolution Ω a f u ↔ WeakWithIntegrability Ω a f u := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr H.isBounded.measure_lt_top.ne
  have hu₁ : IntegrableOn u Ω :=
    hu.integrable (ENNReal.one_le_ofReal.mpr (pExp_conj hd).lt.le)
  exact weak_iff_integrable H hf hu₁

/-- The weak identity of `IsWeakSolutionD` with explicit integrability of both volume
integrands. -/
def WeakDWithIntegrability (Ω : Set (Pt d)) (a : Fin d → Fin d → Pt d → ℝ)
    (f : Pt d → ℝ) (B : (Pt d → ℝ) → ℝ) (u : Pt d → ℝ) : Prop :=
  ∀ φ : Pt d → ℝ, ContDiff ℝ 2 φ → (∀ x ∈ frontier Ω, φ x = 0) →
    IntegrableOn (fun x => u x * Aop a φ x) Ω ∧
    IntegrableOn (fun x => f x * φ x) Ω ∧
    (∫ x in Ω, u x * Aop a φ x) = (∫ x in Ω, f x * φ x) + B φ

variable {p q : ℝ} {aε : ℝ → Fin d → Fin d → Pt d → ℝ}
  {fε : ℝ → Pt d → ℝ} {g : Pt d → ℝ} {gε uε : ℝ → Pt d → ℝ}
  {B : (Pt d → ℝ) → ℝ} {Aε δg : ℝ → ℝ} {ε₀ Λ K CW : ℝ}

/-- For a regularised family and an integrable `u` (the competitors in the uniqueness clause of
`theorem1_limit`), `IsWeakSolutionD` is the usual weak formulation. -/
theorem weakD_iff_integrable
    (H : RegFamily Ω p q a aε f fε g gε uε B Aε δg ε₀ Λ K CW)
    (hu : IntegrableOn u Ω) :
    IsWeakSolutionD Ω a f B u ↔ WeakDWithIntegrability Ω a f B u := by
  constructor
  · intro hw φ hφ hb
    have h1 : IntegrableOn (fun x => u x * Aop a φ x) Ω :=
      integrableOn_pairing H.isOpen H.isBounded (fun i j => (H.a_cont i j).mono subset_closure)
        (fun x hx i j => H.a_bound x (subset_closure hx) i j) hu hφ
    have h2 := integrableOn_source_mul H.isOpen H.isBounded H.f_int hφ.continuous
    exact ⟨h1, h2, hw φ hφ hb⟩
  · intro hw φ hφ hb
    exact (hw φ hφ hb).2.2

/-- The same for `u ∈ L^p(Ω)`, which covers the solution produced by `theorem1_limit`. -/
theorem weakD_iff_integrable_memLp
    (H : RegFamily Ω p q a aε f fε g gε uε B Aε δg ε₀ Λ K CW)
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict Ω)) :
    IsWeakSolutionD Ω a f B u ↔ WeakDWithIntegrability Ω a f B u := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr H.isBounded.measure_lt_top.ne
  have hu₁ : IntegrableOn u Ω :=
    hu.integrable (ENNReal.one_le_ofReal.mpr H.conj.lt.le)
  exact weakD_iff_integrable H hu₁

end WeakForm

end DoubleDiv
