module

public import Intrexagon.FixedReturn.Conclusion
public import Comparator
public import IntrinsicEndpoint

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Tactic.NormNum

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace PalomarAnalytic
open Set
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Time := Set.Icc (0 : ℝ) 1

/-- Ambient isotopy requires joint continuity of both the forward and inverse maps. -/
def AmbientIsotopic (S T : Set Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    (∀ x, H ⟨0, by constructor <;> norm_num⟩ x = x) ∧
    (H ⟨1, by constructor <;> norm_num⟩) '' S = T

def roundCircle : Set Space :=
  range (fun t : ℝ => !₂[Real.cos t, Real.sin t, (0 : ℝ)])

def torusTrefoil (mirror : Bool) : Set Space :=
  range (fun t : ℝ => !₂[(2 + Real.cos (3*t))*Real.cos (2*t),
    (2 + Real.cos (3*t))*Real.sin (2*t),
    if mirror then -(Real.sin (3*t)) else Real.sin (3*t)])

def edge (p q : Space) (s : ℝ) : Space := (1-s) • p + s • q

/-- Half-open edge parameters count each vertex once; addition in Fin 6 closes the polygon. -/
def polygonMap (v : Fin 6 → Space) (a : Fin 6 × Ico (0 : ℝ) 1) : Space :=
  edge (v a.1) (v (a.1+1)) a.2

/-- A regular real-analytic nontrivial knot has six distinct original vertices
in cyclic order forming an embedded trefoil of either handedness. -/
theorem analytic_intrexagon
    (K : ℝ → Space)
    (periodic : Function.Periodic K 1)
    (analytic : AnalyticOnNhd ℝ K univ)
    (regular : ∀ t, deriv K t ≠ 0)
    (embedded : Set.InjOn K (Ico 0 1))
    (knotted : ¬ AmbientIsotopic (range K) roundCircle) :
    ∃ t : Fin 6 → ℝ,
      StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      Function.Injective (K ∘ t) ∧
      Function.Injective (polygonMap (K ∘ t)) ∧
      ∃ m : Bool, AmbientIsotopic (range (polygonMap (K ∘ t))) (torusTrefoil m) := by
  let knot : Trefoil.AnalyticKnot := ⟨K, periodic, analytic, regular, embedded⟩
  have h : ¬ Trefoil.IsUnknot (range knot.curve) := knotted
  obtain ⟨t, ordered, inTurn, polygonEmbedded, mirror, isotopy⟩ :=
    Trefoil.FixedReturn.hasTrefoilHexagon_of_knotted knot h
  refine ⟨t, ordered, inTurn, ?_, polygonEmbedded, mirror, isotopy⟩
  intro i j eq
  exact ordered.injective (embedded (inTurn i) (inTurn j) eq)

end
end PalomarAnalytic

namespace PalomarRemanence
open Set Filter Topology Function KnotRemanence KnotRemanence.Oriented
  KnotRemanence.Oriented.SpatialOrderAudit KnotRemanence.Matched
open scoped ContDiff
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {G : Type*} [AddCommGroup G] {d : ℕ}

/-- At most 4d vertices suffice to retain detection by the given invariant;
compatible one-vertex insertions preserve the resulting oriented knot type. -/
theorem four_d {G : Type*} [AddCommGroup G] {d : ℕ} (degree : 1≤d)
    (v : Curve → G) (inv : Invariant v) (finiteType : PositiveImmersionOrder d v)
    (γ : ℝ → Point3) (periodic : Function.Periodic γ 1) (embedded : InjOn γ (Ico 0 1))
    (analytic : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (regular : ∀ t, (fun i => deriv (fun s => γ s i) t) ≠ 0)
    (detects : v (closedSource 1 0 γ) ≠ v unknot) :
    ∃ (n : ℕ) (hn : 3≤n), n≤4*d ∧ ∃ u : (k : ℕ) → Fin (n+k) → ℝ,
      (∀ k, StrictMono (u k) ∧ ∀ i, u k i ∈ Ioo 0 1) ∧
      (∀ k, ∃ p : Point3, p ∉ range (γ ∘ u k) ∧ range (γ ∘ u (k+1)) = insert p (range (γ ∘ u k))) ∧
      (∀ k, IsEmbedding (polygon (by omega) (γ ∘ u k))) ∧
      (∀ k, SameOrientedType (polygon hn (γ ∘ u 0)) (polygon (by omega) (γ ∘ u k))) ∧
      (∀ k, v (polygon (by omega) (γ ∘ u k)) ≠ v unknot ∧
        ¬SameOrientedType (polygon (by omega) (γ ∘ u k)) unknot) ∧
      (∀ N : ℕ, n≤N → ∃ k, n+k=N) := by
  exact KnotRemanence.Oriented.SpatialOrderAudit.manuscript_from_immersions degree v inv finiteType γ periodic embedded analytic regular detects

/-- Exactly 4d corresponding vertices retain the distinction by the same
finite-type invariant, for a fixed orientation-preserving circle homeomorphism. -/
theorem comparator (hd : 1 ≤ d) (A B : Source)
    (e : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ)) (pos : PositiveClock e)
    (v : Curve → G) (inv : Invariant v) (order : PositiveImmersionOrder d v)
    (neq : v A.knot ≠ v B.knot) :
    ∃ u : Fin (4*d) → ℝ, StrictMono u ∧ (∀ i, u i ∈ Ioo 0 1) ∧
      let P := polygon (by omega : 3 ≤ 4*d) (fun i => A.knot (u i : AddCircle (1:ℝ)))
      let Q := polygon (by omega : 3 ≤ 4*d) (fun i => B.knot (e (u i : AddCircle (1:ℝ))))
      IsEmbedding P ∧ IsEmbedding Q ∧ v P ≠ v Q := by
  exact KnotRemanence.Matched.comparator hd A B e pos v inv order neq

end
end PalomarRemanence
end
