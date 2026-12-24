module

public import Approximation
public import IntrinsicEndpoint
public import OrientedRemanence

@[expose] public section

namespace KnotRemanence.Matched
open Set Filter Topology Function Oriented Oriented.SpatialOrderAudit Oriented.Progress
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {G : Type*} [AddCommGroup G] {d : ℕ}

/-- Comparator with a common base point on the two parameter circles. -/
theorem based_comparator (hd : 1 ≤ d) (A B : Source) (h : ℝ ≃o ℝ)
    (h0 : h 0 = 0) (h1 : h 1 = 1)
    (v : Curve → G) (inv : Invariant v) (order : PositiveImmersionOrder d v)
    (neq : v A.knot ≠ v B.knot) :
    ∃ u : Params (4*d), Ready A B h u ∧
      IsEmbedding (polygon (by omega) (A.γ ∘ u)) ∧
      IsEmbedding (polygon (by omega) (B.γ ∘ sync h (4*d) u)) ∧
      v (polygon (by omega) (A.γ ∘ u)) ≠ v (polygon (by omega) (B.γ ∘ sync h (4*d) u)) := by
  let c := fun J => v J - v unknot
  let f := extended c
  have ci : Invariant c := fun K J he h => congrArg (fun z => z - v unknot) (inv K J he h)
  have fi : ∀ K J, SameOrientedType K J → f K = f J := fun _ _ => extended_same c ci
  obtain ⟨wt,formula⟩ := finiteType_to_oriented_polygon_weights hd v inv
    (order_from_immersions inv (independent_sign_conventions order))
  let L : Law d f := ⟨fun _ _ e => fi _ _ (same_of_ambient e),fi,wt,formula⟩
  obtain ⟨n,hn,u,ok,ea,eb⟩ := matched_approx A B h h0 h1
  have init : ∃ n, Witness A B h f n := by
    refine ⟨n,hn,u,ok,?_⟩
    unfold diffAt valAt
    rw [fi _ _ ea,fi _ _ eb]
    simpa [f,extended,c,A.emb,B.emb] using sub_ne_zero.mpr neq
  obtain ⟨hm,w,ready,ne⟩ := compress hd A B h f L fi init
  have embed (C : Source) (z : Params (4*d)) (hw : z ∉ coplanarityWalls C.γ (4*d)) :
      IsEmbedding (polygon (by omega) (C.γ ∘ z)) :=
    EndpointAudit.polygon_embedding _ _
      ((numberedPolygon (by omega : 3 ≤ 4*d) (C.γ ∘ z)).simple_edges_of_off_walls C.γ z rfl hm hw)
  have wa := embed A w ready.2.2.1
  have wb := embed B _ ready.2.2.2
  refine ⟨w,ready,wa,wb,?_⟩
  intro eq
  apply ne
  simp [diffAt,valAt,f,extended,c,wa,wb,eq]

/-- Any positive circle clock admits an increasing bijective lift. -/
theorem lift_clock (e : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ)) (pos : PositiveClock e) :
    ∃ g : ℝ ≃o ℝ, (∀ t, g (t+1) = g t + 1) ∧
      ∀ t : ℝ, e (t : AddCircle (1:ℝ)) = (g t : AddCircle (1:ℝ)) := by
  obtain ⟨f,mono,step,eq⟩ := pos
  have per : Periodic (fun x => f x - x) 1 := fun x => by dsimp only; rw [step]; ring
  have sur : Surjective f := by
    intro y
    obtain ⟨a,ha⟩ := e.surjective (y : AddCircle (1:ℝ))
    let t := (AddCircle.equivIco (1:ℝ) 0 a).val
    have et : (t : AddCircle (1:ℝ)) = a := AddCircle.coe_equivIco
    have same : ((y-f t : ℝ) : AddCircle (1:ℝ)) = 0 := by
      rw [AddCircle.coe_sub,←eq,et,ha,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp same
    have he := per.zsmul k t
    change f (t+k • (1:ℝ)) - (t+k • (1:ℝ)) = f t - t at he
    exact ⟨t+k • (1:ℝ),by linarith⟩
  exact ⟨StrictMono.orderIsoOfSurjective f mono sur,step,eq⟩

def shift (B : Source) (c : ℝ) : Source where
  γ t := B.γ (c+t)
  analytic i t := (B.analytic i (c+t)).comp (f := fun t : ℝ => c+t)
    (analyticAt_const.add analyticAt_id)
  spatial := by
    have eq : range (fun t => B.γ (c+t)) = range B.γ := by
      ext y
      exact ⟨fun ⟨t,ht⟩ => ⟨_,ht⟩,fun ⟨t,ht⟩ => ⟨t-c,by simpa [add_sub_cancel] using ht⟩⟩
    rw [eq]; exact B.spatial
  regular t := by
    have eq : sourceVelocity (fun s => B.γ (c+s)) t = sourceVelocity B.γ (c+t) := by
      funext i
      have co := ((B.analytic i (c+t)).differentiableAt.hasDerivAt).comp t
        ((hasDerivAt_id' t).const_add c)
      simpa [sourceVelocity,Function.comp_def] using co.deriv
    rw [eq]; exact B.regular _
  inj := by
    intro x hx y hy eq
    have eq' : B.knot ((c+x : ℝ) : AddCircle (1:ℝ)) = B.knot ((c+y : ℝ) : AddCircle (1:ℝ)) := by
      unfold Source.knot
      rw [closedSource_periodic_coe _ B.per,closedSource_periodic_coe _ B.per]; exact eq
    have e := B.emb.injective eq'
    rw [AddCircle.coe_add,AddCircle.coe_add] at e
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hx)
      (by simpa using hy)).mp (add_left_cancel e)
  per := fun t => by dsimp only; rw [← add_assoc]; exact B.per _

theorem shift_same (B : Source) (c : ℝ) : SameOrientedType (shift B c).knot B.knot := by
  let e := Homeomorph.addLeft (c : AddCircle (1:ℝ))
  refine ⟨e,⟨fun t => c+t,fun _ _ h => add_lt_add_right h _,fun _ => (add_assoc ..).symm,
    fun _ => (AddCircle.coe_add ..).symm⟩,?_⟩
  have eq : (shift B c).knot = B.knot ∘ e := by
    funext x
    let t := (AddCircle.equivIco (1:ℝ) 0 x).val
    have ex : (t : AddCircle (1:ℝ)) = x := AddCircle.coe_equivIco
    change B.γ (c+t) = closedSource 1 0 B.γ ((c : AddCircle (1:ℝ))+x)
    rw [← ex,← AddCircle.coe_add,closedSource_periodic_coe _ B.per]
  rw [eq]; exact ambientRelated_refl _

#print axioms based_comparator


/-- The comparator theorem. The orientation-preserving homeomorphism is fixed
before the marks are chosen. The vertices of both embedded polygons occur at
the corresponding parameters of the original knots. -/
theorem comparator (hd : 1 ≤ d) (A B : Source)
    (e : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ)) (pos : PositiveClock e)
    (v : Curve → G) (inv : Invariant v) (order : PositiveImmersionOrder d v)
    (neq : v A.knot ≠ v B.knot) :
    ∃ u : Fin (4*d) → ℝ, StrictMono u ∧ (∀ i, u i ∈ Ioo 0 1) ∧
      let P := polygon (by omega : 3 ≤ 4*d) (fun i => A.knot (u i : AddCircle (1:ℝ)))
      let Q := polygon (by omega : 3 ≤ 4*d) (fun i => B.knot (e (u i : AddCircle (1:ℝ))))
      IsEmbedding P ∧ IsEmbedding Q ∧ v P ≠ v Q := by
  obtain ⟨g,step,acts⟩ := lift_clock e pos
  let c := g 0
  let h := g.trans (OrderIso.addRight (-c))
  have he (t) : h t = g t + -c := rfl
  have h0 : h 0 = 0 := by rw [he]; exact add_neg_cancel _
  have h1 : h 1 = 1 := by
    have h' := step 0
    rw [zero_add] at h'
    rw [he,h']
    unfold c
    ring
  have ne : v A.knot ≠ v (shift B c).knot :=
    fun heq => neq (heq.trans (inv _ _ (shift B c).emb (shift_same B c)))
  obtain ⟨u,ok,pa,pb,dist⟩ := based_comparator hd A (shift B c) h h0 h1 v inv order ne
  refine ⟨u,ok.1.1,ok.1.2,?_⟩
  have ea : (fun i => A.knot (u i : AddCircle (1:ℝ))) = A.γ ∘ u :=
    funext fun i => closedSource_periodic_coe A.γ A.per (u i)
  have eb : (fun i => B.knot (e (u i : AddCircle (1:ℝ)))) = (shift B c).γ ∘ sync h (4*d) u := by
    funext i
    rw [acts]
    change closedSource 1 0 B.γ (g (u i) : AddCircle (1:ℝ)) = B.γ (c + h (u i))
    rw [closedSource_periodic_coe _ B.per,he]
    congr 1
    abel
  rw [ea,eb]
  exact ⟨pa,pb,dist⟩

#print axioms comparator
end
end KnotRemanence.Matched

end
