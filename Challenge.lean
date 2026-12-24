module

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
  sorry

end
end PalomarAnalytic


namespace KnotRemanence
open Set Topology Filter
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Point3 := Fin 3 → ℝ
abbrev PullSpace := Fin 3 → ℝ
abbrev pullPoint (x y z : ℝ) : PullSpace := ![x,y,z]

structure AmbientIsotopy (Y : Type*) [TopologicalSpace Y] where
  homeomorph : unitInterval → Y ≃ₜ Y
  continuous : Continuous (fun z : unitInterval × Y => homeomorph z.1 z.2)
  continuous_symm : Continuous (fun z : unitInterval × Y => (homeomorph z.1).symm z.2)
  start : homeomorph 0 = Homeomorph.refl Y

variable {X Y : Type*} [TopologicalSpace Y]
def AmbientRelated (f g : X → Y) : Prop :=
  ∃ H : AmbientIsotopy Y, ∀ x, H.homeomorph 1 (f x) = g x

def closedSource {E : Type*} (L a : ℝ) [Fact (0 < L)] (γ : ℝ → E) : AddCircle L → E :=
  AddCircle.liftIco L a γ

abbrev Cube (r : ℕ) := Fin r → Bool

def zeroCube (r : ℕ) : Cube r := fun _ => false

def cubeCons {r : ℕ} (b : Bool) (x : Cube r) : Cube (r + 1) := Fin.cases b x

def altSum {G : Type*} [AddCommGroup G] : (r : ℕ) → (Cube r → G) → G
  | 0, f => f (zeroCube 0)
  | r + 1, f => altSum r (fun x => f (cubeCons false x)) -
      altSum r (fun x => f (cubeCons true x))

def sourceVelocity (γ : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i => deriv (fun s => γ s i) t

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def gridPolyline (p : ℕ → E) (h t : ℝ) : E :=
  let k := ⌊t/h⌋₊
  AffineMap.lineMap (p k) (p (k+1)) ((t-(k:ℝ)*h)/h)

end
def cyclicSamples {n : ℕ} [NeZero n] {E : Type*} (p : Fin n → E) (k : ℕ) : E :=
  p (Fin.ofNat n k)

namespace Oriented
abbrev Curve := AddCircle (1 : ℝ) → Point3

/-- A positive change of clock has an increasing degree-one lift. -/
def PositiveClock (e : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ)) : Prop :=
  ∃ f : ℝ → ℝ, StrictMono f ∧ (∀ t, f (t+1) = f t+1) ∧
    ∀ t : ℝ, e (t : AddCircle (1:ℝ)) = (f t : AddCircle (1:ℝ))

def SameOrientedType (K J : Curve) : Prop :=
  ∃ e : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ), PositiveClock e ∧ AmbientRelated K (J ∘ e)

def Invariant {G : Type*} (v : Curve → G) : Prop :=
  ∀ K J, IsEmbedding K → SameOrientedType K J → v K = v J

def polygon {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Point3) : Curve :=
  letI : NeZero n := ⟨by omega⟩
  closedSource 1 0 (gridPolyline (cyclicSamples p) (1/(n:ℝ)))
def unknot : Curve := closedSource 1 0 (fun t =>
  pullPoint (Real.cos (2*Real.pi*t)) (Real.sin (2*Real.pi*t)) 0)

namespace SpatialOrderAudit
open scoped ContDiff
def gap (s t : ℝ) := 1 - Real.cos ((t-s)*(2*Real.pi))
def bump (s δ t : ℝ) := Real.smoothTransition (2 - 2 * gap s t / δ)

def triple (a b n : Point3) : ℝ :=
  (a 0*b 1-a 1*b 0)*n 2 + (a 1*b 2-a 2*b 1)*n 0 + (a 2*b 0-a 0*b 2)*n 1

/-- Resolve the first branch at each labeled double point by a small
positive or negative displacement in a chosen transverse direction. -/
def resolveAt {m : ℕ} (K : ℝ → Point3) (q : Fin m × Bool → ℝ)
    (N : Fin m → Point3) (b : Cube m) (δ ε : ℝ) : Curve :=
  closedSource 1 0 (fun t k => K t k +
    ∑ i, ((if b i then ε else -ε) * bump (q (i,false)) δ t) * N i k)

/-- The singular-knot order test with actual space curves. It quantifies over
smooth immersions with exactly d+1 ordinary double points. Neither a planar
diagram nor a Gauss formula appears. The directions on the two sides may
be named independently: reversing an axis only changes the sign of the
alternating sum. -/
def ImmersionOrderWith (allowed : ℝ → Prop) {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) : Prop :=
  ∀ (K : ℝ → Point3) (q : Fin (d+1) × Bool → ℝ) (N : Fin (d+1) → Point3),
    Function.Periodic K 1 → ContDiff ℝ ∞ K → (∀ t, sourceVelocity K t ≠ 0) →
    (∀ a, q a ∈ Ico 0 1) → Function.Injective q →
    (∀ i, K (q (i,false)) = K (q (i,true))) →
    (∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, s ≠ t → K s = K t →
      ∃ i e, s=q (i,e) ∧ t=q (i,!e)) →
    (∀ i, allowed (triple (sourceVelocity K (q (i,false))) (sourceVelocity K (q (i,true))) (N i))) →
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∀ b, IsEmbedding (resolveAt K q N b δ ε)) →
      altSum (d+1) (fun b => v (resolveAt K q N b δ ε)) = 0

/-- Positive and negative resolutions use the oriented choices of signs. -/
abbrev PositiveImmersionOrder {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) := ImmersionOrderWith (fun x => 0 < x) d v

end SpatialOrderAudit
end Oriented
namespace Matched
open Oriented Function
structure Source where
  γ : ℝ → Point3
  analytic : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t
  spatial : ¬ Coplanar ℝ (range γ)
  regular : ∀ t, sourceVelocity γ t ≠ 0
  inj : InjOn γ (Ico 0 1)
  per : Periodic γ 1
def Source.knot (A : Source) : Curve := closedSource 1 0 A.γ

end Matched
end
end KnotRemanence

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
  sorry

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
  sorry

end
end PalomarRemanence
end
