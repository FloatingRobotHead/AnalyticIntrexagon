module

public import Four

@[expose] public section
namespace KnotRemanence.Matched
open Set Filter Topology Function Oriented
noncomputable section
variable {n d r : ℕ} {G : Type*} [AddCommGroup G]


theorem four_kept (hn : 5 ≤ n) (i j : Fin n) (a : Apart i j)
    (D : IndependentDeletion (Fin n) r) (keep : Protect D i j) (x : Cube r) :
    4 ≤ (D.vertices x).card := by
  let P := numberedPolygon (by omega : 3 ≤ n) (fun _ => (0 : Point3))
  have inj : Injective (support4 i j) := P.nonadjacent_indices_injective a
  let e (k : Fin 4) : D.Retained x :=
    ⟨support4 i j k,by simp [IndependentDeletion.removed,keep _ ⟨k,rfl⟩]⟩
  have ei : Injective e := fun _ _ eq => inj (congrArg Subtype.val eq)
  simpa using Fintype.card_le_of_injective _ ((D.retainedIndexOrder x).symm.injective.comp ei)

theorem small_motion {m : ℕ} (hm : 3 ≤ m) (four : m = 4)
    (A : Source) (p : ℝ → Params n) (fixed : ∀ z w i j, i < j → p z i = p w i)
    (e : Fin m → Fin n) (mono : StrictMono e)
    (z w : ℝ) (wz : p z ∉ coplanarityWalls A.γ n) (ww : p w ∉ coplanarityWalls A.γ n)
    (v : Curve → G) (L : Law d v) :
    v (polygon hm ((A.γ ∘ p z) ∘ e)) = v (polygon hm ((A.γ ∘ p w) ∘ e)) := by
  subst m
  have good (t : ℝ) (ok : p t ∉ coplanarityWalls A.γ n) :
      p t ∘ e ∉ coplanarityWalls A.γ 4 := by
    rintro ⟨q,iq,hq⟩
    exact ok ⟨e ∘ q,mono.injective.comp iq,hq⟩
  have same : (p z ∘ e) ∘ (@Fin.castSucc 3) = (p w ∘ e) ∘ (@Fin.castSucc 3) := by
    funext i
    exact fixed z w _ _ (mono (Fin.castSucc_lt_last i))
  have az := L.oriented _ _ (shrink4 A _ (good z wz))
  have aw := L.oriented _ _ (shrink4 A _ (good w ww))
  rw [same] at az
  exact az.symm.trans aw

set_option maxHeartbeats 450000 in
theorem cancelAt (hd : 1 ≤ d) (bound : 4*d < n) (hn : 5 ≤ n) (A : Source) (p : ℝ → Params n) (t : ℝ)
    (s : Slice A p t) (fixed : ∀ z w i j, i < j → p z i = p w i) (i j : Fin n) (apart : Apart i j)
    (only : ∀ q : QuadrupleIndex n, configurationVolume A.γ q.val (p t) = 0 →
      range q.val = range (support4 i j))
    (D : IndependentDeletion (Fin n) r) (rot : D.next = finRotate n)
    (keep : Protect D i j) (hr : r > 2*d-2)
    (v : Curve → G) (L : Law d v) :
    ∃ U ∈ 𝓝 t, ∀ z ∈ U, ∀ w ∈ U,
      p z ∉ coplanarityWalls A.γ n → p w ∉ coplanarityWalls A.γ n →
      altSum r (fun x => v (deletionCurve (by omega) D (A.γ ∘ p z) x) -
        v (deletionCurve (by omega) D (A.γ ∘ p w) x)) = 0 := by
  let hn5 : 5 ≤ n := by omega
  let P := numberedPolygon (by omega : 3 ≤ n) (A.γ ∘ p t)
  have hp (k : Fin n) : Continuous (fun z => A.γ (p z k)) :=
    A.cont.comp ((continuous_apply k).comp s.cont)
  have cl := classify P (by omega) _ _ _ A.analytic s.cont s.inj s.clean s.deriv
  dsimp only at cl
  rcases cl with sim | ee
  · have stable (x : Cube r) : ∀ᶠ z in 𝓝 t, 5 ≤ (D.vertices x).card →
        v (deletionCurve hn5 D (A.γ ∘ p t) x) = v (deletionCurve hn5 D (A.γ ∘ p z) x) := by
      by_cases five : 5 ≤ (D.vertices x).card
      · apply Eventually.mono _ (fun _ he _ => he)
        by_cases hx : x = zeroCube r
        · simp only [deletionCurve,ite_eq_left hx]
          exact localValue (by omega) (fun z => A.γ ∘ p z) hp sim v L.ambient
        · simp only [deletionCurve,ite_eq_right hx]
          exact localValue _ (fun z k => A.γ (p z (D.retainedIndexOrder x k).val))
            (fun k => hp _) (deletion_simple hn A _ s.inj s.clean sim i j apart only D rot keep x five) v L.ambient
      · exact Eventually.of_forall (fun _ h => (five h).elim)
    refine ⟨_,eventually_all.mpr stable,?_⟩
    intro z hz w hw wz ww
    convert altSum_zero (G := G) r using 2
    funext x
    apply sub_eq_zero.mpr
    by_cases five : 5 ≤ (D.vertices x).card
    · exact (hz x five).symm.trans (hw x five)
    have four := four_kept hn i j apart D keep x
    have ne : x ≠ zeroCube r := by
      intro e
      subst x
      have eq := D.vertices_card_exact (zeroCube r)
      simp [zeroCube] at eq
      omega
    simp only [deletionCurve,ite_eq_right ne]
    exact small_motion _ (by omega : (D.vertices x).card = 4) A p fixed _
      (D.retainedIndexOrder_strictMono x) z w wz ww v L
  · obtain ⟨e⟩ := ee
    have off := eventual_off_walls_of_transverse_zeros _ _ _ (fun q =>
      ((continuous_configurationVolume A.γ A.analytic q).comp s.cont).continuousAt) s.deriv
    have support : range (support4 e.left e.right) = range (support4 i j) := by
      apply only ⟨_,(P.withPoints (A.γ ∘ p t)).nonadjacent_indices_injective e.nonadjacent⟩
      obtain ⟨x,hx,hy⟩ := e.collision
      exact intersecting_edges_zero_volume ((A.γ ∘ p t) ∘ support4 e.left e.right) x hx hy
    have ke : Protect D e.left e.right := by unfold Protect; rw [support]; exact keep
    exact Oriented.protected_cancellation (by omega : 1 ≤ d) bound A.γ p t hp
      s.inj s.clean off P rfl e v L.weight L.formula hr D rot
      (ke _ ⟨0,rfl⟩) (ke _ ⟨1,rfl⟩) (ke _ ⟨2,rfl⟩) (ke _ ⟨3,rfl⟩)

#print axioms cancelAt
end
end KnotRemanence.Matched

end
