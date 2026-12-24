module

public import Deletion

@[expose] public section
namespace KnotRemanence.Matched
open Set Filter Topology Function Oriented
noncomputable section
theorem split4 {k : ℕ} (small : k = 2) (splitMid : MidpointSubdivision) (hn : 3 ≤ k+1) (p : Fin (k+1) → Point3)
    (hs : (numberedPolygon hn p).HasSimpleEdges) :
    ∀ c : Point3,
      (∀ i : Fin (k+1), i ≠ Fin.last k → i ≠ 0 →
        trianglePlaneValue (p (Fin.last k)) (p 0) c (p i) ≠ 0) →
      (numberedPolygon (show 3 ≤ k+2 by omega) (Fin.snoc p c)).HasSimpleEdges ∧
      SameOrientedType (polygon hn p) (polygon (by omega) (Fin.snoc p c)) := by
  intro c hplane
  let a := Fin.last k
  let A := p a
  let B := p 0
  let M := AffineMap.lineMap A B (1/2 : ℝ)
  let C (s : unitInterval) := AffineMap.lineMap M c (s:ℝ)
  let q (s : unitInterval) : Fin (k+2) → Point3 := Fin.snoc p (C s)
  let N := numberedPolygon (show 3 ≤ k+2 by omega) (q 0)
  have hA0 : a ≠ (0 : Fin (k+1)) := by
    intro h
    have h₂ := congrArg Fin.val h
    simp [a] at h₂
    omega
  have hNext0 : finRotate (k+1) 0 ≠ a := by
    intro h
    have h' := congrArg Fin.val h
    have h01 : (finRotate (k+1) 0).val = 1 := by simp [Nat.mod_eq_of_lt (show 1<k+1 by omega)]
    rw [h01] at h'
    change 1 = k at h'
    omega
  have hNextNe0 (i : Fin (k+1)) (hi : i ≠ a) : finRotate (k+1) i ≠ 0 := by
    intro h
    exact hi ((finRotate _).injective (h.trans (finRotate_old_last k).symm))
  have hB0 : A ≠ B := hs.1.ne hA0
  have hother := hplane _ hNext0 (hNextNe0 0 hA0.symm)
  have allsimple (s : unitInterval) : (N.withPoints (q s)).HasSimpleEdges := by
    let H := C s
    obtain ⟨hH,_⟩ := closingTriangle_controlled A B c s
    have hp : ProperEdgeSplit A H B := closingTriangle_split A B c _ hB0 hother s
    have hzv := trianglePlaneValue_vertices A B c
    have hh (i : Fin (k+1)) (hi : i ≠ a) (z : Point3)
        (hz : z ∈ segment ℝ A H ∪ segment ℝ H B)
        (hz' : z ∈ segment ℝ (p i) (p (finRotate (k+1) i))) :
        (finRotate (k+1) i = a ∧ z = A) ∨ (i = 0 ∧ z = B) := by
      have heq : trianglePlaneValue A B c z = 0 := by
        rcases hz with h | h
        · exact trianglePlaneValue_on_segment hzv.1 hH h
        · exact trianglePlaneValue_on_segment hH hzv.2.1 h
      by_cases hi0 : i = 0
      · subst i
        exact Or.inr ⟨rfl,trianglePlaneValue_segment_hits_endpoint hzv.2.1 hother hz' heq⟩
      by_cases hin : finRotate (k+1) i = a
      · rw [hin,segment_symm] at hz'
        exact Or.inl ⟨hin,trianglePlaneValue_segment_hits_endpoint hzv.1
          (hplane i hi hi0) hz' heq⟩
      subst k
      fin_cases i <;> first
        | exact (hi (by decide)).elim
        | exact (hi0 (by decide)).elim
        | exact (hin (by decide)).elim
    change (numberedPolygon (show 3 ≤ k+2 by omega) (Fin.snoc p H)).HasSimpleEdges
    refine numberedPolygon_snoc_simple hn p H hs ?_ hp.intersection ?_ ?_
    · intro i he
      by_cases hi : i = a
      · exact hp.left_ne (he.trans (congrArg p hi))
      by_cases hi0 : i = 0
      · exact hp.right_ne (he.trans (congrArg p hi0))
      have hz : p i ∈ segment ℝ A H := he ▸ right_mem_segment ℝ A H
      rcases hh i hi (p i) (Or.inl hz) (left_mem_segment ℝ _ _) with h | h
      · exact hi (hs.1 h.2)
      · exact hi0 h.1
    · intro i hi z hz hz'
      rcases hh i hi z (Or.inl hz) hz' with h | h
      · exact h
      · exact (hp.left_avoids (h.2 ▸ hz)).elim
    · intro i hi z hz hz'
      rcases hh i hi z (Or.inr hz) hz' with h | h
      · exact (hp.right_avoids (h.2 ▸ hz)).elim
      · exact h
  have hq (i : Fin (k+2)) : Continuous (fun s => q s i) := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [q,Fin.snoc_last,C]
      exact (AffineMap.lineMap_continuous : Continuous (AffineMap.lineMap M c : ℝ → Point3)).comp
        (continuous_subtype_val : Continuous (fun t : unitInterval => t.val))
    · simp only [q,Fin.snoc_castSucc]
      exact continuous_const
  have hone : C 1 = c := AffineMap.lineMap_apply_one _ _
  have hzero : C 0 = M := AffineMap.lineMap_apply_zero _ _
  obtain ⟨F,hF⟩ := N.simple_motion_extends_ambient q hq allsimple
  have hrel : AmbientRelated ((N.withPoints (q 0)).realization)
      ((N.withPoints (q 1)).realization) := ⟨F,hF 1⟩
  have hdir := ambient_polygon (by omega : 3 ≤ k+2) (q 0) (q 1) hrel
  have startEq : q 0 = Fin.snoc p M := by simp [q,hzero]
  have endEq : q 1 = Fin.snoc p c := by simp [q,hone]
  have simple := allsimple 1
  change (numberedPolygon (by omega) (q 1)).HasSimpleEdges at simple
  rw [endEq] at simple
  rw [startEq,endEq] at hdir
  exact ⟨simple,same_trans (splitMid hn p hs) (same_of_ambient hdir)⟩


theorem shrink4 (A : Source) (u : Params 4) (hw : u ∉ coplanarityWalls A.γ 4) :
    SameOrientedType (polygon (by decide : 3 ≤ 3) (A.γ ∘ u ∘ Fin.castSucc))
      (polygon (by decide : 3 ≤ 4) (A.γ ∘ u)) := by
  let p : Fin 3 → Point3 := A.γ ∘ u ∘ Fin.castSucc
  have gp := (vertexGeneralPosition_of_off_walls _ _ (by decide : 4 ≤ 4) hw).restrict
    Fin.castSucc (Fin.castSucc_injective 3)
  have sim := (numberedPolygon (by decide : 3 ≤ 3) p).simple_edges_of_general_position gp
  have htri (i : Fin 3) (hi : i ≠ Fin.last 2) (h0 : i ≠ 0) :
      trianglePlaneValue (p (Fin.last 2)) (p 0) (A.γ (u (Fin.last 3))) (p i) ≠ 0 := by
    have eq : i = 1 := by fin_cases i <;> first | rfl | exact (hi (by decide)).elim | exact (h0 (by decide)).elim
    subst i
    exact fun e => hw ⟨![2,0,3,1],by decide,e⟩
  have rel := (split4 rfl midpoint_subdivision (by decide) p sim (A.γ (u (Fin.last 3))) htri).2
  have eq : (Fin.snoc p (A.γ (u (Fin.last 3))) : Fin 4 → Point3) = (A.γ ∘ u) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last,comp_apply]
    · simp only [Fin.snoc_castSucc,p,comp_apply]
  rw [eq] at rel
  exact rel

#print axioms shrink4
end
end KnotRemanence.Matched

end
