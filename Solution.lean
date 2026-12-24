module

public import Intrexagon.FixedReturn.Conclusion

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Tactic.NormNum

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
end
