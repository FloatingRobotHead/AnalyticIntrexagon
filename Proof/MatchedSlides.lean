module

public import KnotRemanence.OrderedSourcePaths
public import KnotRemanence.CrossingCoordinates
public import KnotRemanence.StaircaseEvents

@[expose] public section

namespace KnotRemanence.Matched
open Set Filter Topology Function
noncomputable section
variable {n : ℕ}

structure Source where
  γ : ℝ → Point3
  analytic : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t
  spatial : ¬ Coplanar ℝ (range γ)
  regular : ∀ t, sourceVelocity γ t ≠ 0
  inj : InjOn γ (Ico 0 1)
  per : Periodic γ 1

abbrev Params (n : ℕ) := Fin n → ℝ

def sync (h : ℝ ≃o ℝ) (n : ℕ) : Params n ≃ₜ Params n :=
  Homeomorph.piCongrRight (fun _ => h.toHomeomorph)

@[simp] theorem sync_update (h : ℝ ≃o ℝ) (u : Params n) (i : Fin n) (t : ℝ) :
    sync h n (update u i t) = update (sync h n u) i (h t) := by
  funext k
  change h (update u i t k) = _
  by_cases e : k = i
  · subst k; simp
  · simp [update_of_ne e]; rfl

theorem Source.walls (A : Source) (n : ℕ) :
    IsOpen (coplanarityWalls A.γ n)ᶜ ∧ Dense (coplanarityWalls A.γ n)ᶜ :=
  let p := nonplanar_coplanarityWalls_closed_dense_compl A.γ A.analytic A.spatial n
  ⟨p.1.isOpen_compl,p.2⟩

theorem Source.stationary (A : Source) (hn : 4 ≤ n) (j : Fin n)
    (K : Set (Params n)) (hc : IsCompact K) (hs : K ⊆ orderedParameterChamber n 0 1) :
    ∃ U : Set (Params n), IsOpen U ∧ Dense U ∧
      ∀ u ∈ U, ∀ t : ℝ, update u j t ∈ K → update u j t ∉ badConfigurations A.γ n := by
  have dim := localized_badConfigurations_dimH_le A.γ A.analytic A.spatial K
    (fun u hu i k e => (hs hu).1.injective
      ((A.inj.mono Ioo_subset_Ico_self) ((hs hu).2 i) ((hs hu).2 k) e))
    (fun _ _ _ => A.regular _)
  have cp := localizedBadConfigurations_compact A.γ A.analytic K hc
  have de := compact_badStationary_dense_of_codim_two (by omega : 2 ≤ n) _ cp dim j
  rw [badStationary_eq_image_of_compact _ cp j] at de
  have op : IsOpenMap (forgetCoordinate j) := coordinateProjection_isOpenMap _
  refine ⟨_, ((cp.image (forgetCoordinate j).continuous).isClosed.isOpen_compl.preimage
    (forgetCoordinate j).continuous), de.preimage op, ?_⟩
  intro u hu t ht hb
  apply hu
  refine ⟨update u j t, ⟨ht,hb⟩, ?_⟩
  funext k
  exact update_of_ne k.property t u

theorem Source.finiteWalls (A : Source) (u : Params n) (j : Fin n)
    (hw : u ∉ coplanarityWalls A.γ n) (I : Set ℝ) (hc : IsCompact I) :
    {t ∈ I | update u j t ∈ coplanarityWalls A.γ n}.Finite := by
  have f (q : QuadrupleIndex n) :
      {t ∈ I | configurationVolume A.γ q.val (update u j t) = 0}.Finite := by
    apply analytic_finite_zeros _ _ (u j) _ _ hc
    · intro t _
      apply (analytic_configurationVolume A.γ A.analytic q.val _ (mem_univ _)).comp
        (f := fun s : ℝ => update u j s)
      apply analyticAt_pi_iff.mpr
      intro i
      by_cases e : i = j
      · subst i; simp only [update_self]; exact analyticAt_id
      · simp only [update_of_ne e]; exact analyticAt_const
    · rw [update_eq_self]; exact fun e => hw ⟨_,q.property,e⟩
  apply (finite_iUnion f).subset
  rintro t ⟨ht,q,hq,hz⟩
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,ht,hz⟩

/-- Choose a coordinate unique to the first wall. Freeze all others. The second
wall then has only finitely many possible times, even for a nonsmooth clock. -/
def separated (A B : Source) (h : ℝ ≃o ℝ) (j : Fin n) (I : Set ℝ)
    (q r : QuadrupleIndex n) : Set (Params n) :=
  {u | ∀ t ∈ I, configurationVolume A.γ q.val (update u j t) = 0 →
    configurationVolume B.γ r.val (sync h n (update u j t)) ≠ 0}

theorem separated_open (A B : Source) (h : ℝ ≃o ℝ) (j : Fin n) (I : Set ℝ)
    (hc : IsCompact I) (q r : QuadrupleIndex n) : IsOpen (separated A B h j I q r) := by
  let : CompactSpace I := isCompact_iff_compactSpace.mp hc
  let f (x : Params n × I) := update x.1 j (x.2 : ℝ)
  have cf : Continuous f := (continuous_update j).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have cl := isClosedMap_fst_of_compactSpace _
    ((isClosed_eq ((continuous_configurationVolume A.γ A.analytic q.val).comp cf) continuous_const
      (g := fun _ => (0:ℝ))).inter
    (isClosed_eq ((continuous_configurationVolume B.γ B.analytic r.val).comp
      ((sync h n).continuous.comp cf)) (continuous_const (y := (0:ℝ)))))
  convert cl.isOpen_compl using 1
  ext u
  simp [separated, Set.mem_image, f, ne_eq, Subtype.exists, and_assoc]
  exact ⟨fun p x a b c => p x c a b, fun p x c a b => p x a b c⟩


theorem avoidOne (A B : Source) (h : ℝ ≃o ℝ) (j : Fin n) {I : Set ℝ}
    (hc : IsCompact I) (q r : QuadrupleIndex n) (diff : range q.val ≠ range r.val)
    (U : Set (Params n)) (op : IsOpen U) (u : Params n) (hu : u ∈ U)
    (hb : sync h n u ∉ coplanarityWalls B.γ n)
    (good : ∀ t ∈ I, update u j t ∉ badConfigurations A.γ n) :
    ∃ w ∈ U, w ∈ separated A B h j I q r := by
  classical
  by_cases ok : u ∈ separated A B h j I q r
  · exact ⟨u,hu,ok⟩
  unfold separated at ok
  simp only [mem_ofPred_eq,not_forall, not_not] at ok
  obtain ⟨s,_,_,es⟩ := ok
  have jr : j ∈ range r.val := by
    by_contra out
    rw [sync_update,configurationVolume_update_of_not_mem _ _ _ out] at es
    exact hb ⟨_,r.property,es⟩
  obtain ⟨k,hk,hkr⟩ : ∃ k ∈ range q.val, k ∉ range r.val := by
    by_contra! incl
    apply diff
    apply Set.eq_of_subset_of_card_le incl
    simp [Set.card_range_of_injective q.property,Set.card_range_of_injective r.property]
  have kj : k ≠ j := fun e => hkr (e.symm ▸ jr)
  let T := {t ∈ I | configurationVolume B.γ r.val (sync h n (update u j t)) = 0}
  have ft : T.Finite := by
    apply ((B.finiteWalls (sync h n u) j hb _ (hc.image h.continuous)).preimage
      h.injective.injOn).subset
    intro t ht
    exact ⟨mem_image_of_mem h ht.1, r.val,r.property,by rw [← sync_update]; exact ht.2⟩
  have each (t : ℝ) (ht : t ∈ T) : ∀ᶠ z in 𝓝[≠] (u k),
      configurationVolume A.γ q.val (update (update u j t) k z) ≠ 0 := by
    let v := update u j t
    have ek : v k = u k := update_of_ne kj _ _
    by_cases hz : configurationVolume A.γ q.val v = 0
    · have he := off_bad_coordinate_crossing A.γ A.analytic v (good t ht.1)
        q.val q.property k hk hz
      rw [ek] at he
      filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz' ne
      exact fun eq => ne (hz'.2.2.mp eq)
    · have co : Continuous (fun z : ℝ => configurationVolume A.γ q.val (update v k z)) :=
        (continuous_configurationVolume A.γ A.analytic _).comp
          ((continuous_update (A := fun _ : Fin n => ℝ) k).comp (continuous_const.prodMk continuous_id))
      exact (co.continuousAt.eventually_ne (by rw [← ek,update_eq_self]; exact hz)).filter_mono
        nhdsWithin_le_nhds
  have cu : Continuous (fun z : ℝ => update u k z) :=
    (continuous_update (A := fun _ : Fin n => ℝ) k).comp (continuous_const.prodMk continuous_id)
  have keep : ∀ᶠ z in 𝓝[≠] (u k), update u k z ∈ U :=
    nhdsWithin_le_nhds (cu.continuousAt (x := u k) (op.mem_nhds (show update u k (u k) ∈ U by simpa using hu)))
  obtain ⟨z,hz,avoid⟩ := (keep.and ((eventually_all_finite ft).mpr each)).exists
  refine ⟨_,hz,?_⟩
  intro t ht eq eq'
  rw [update_comm kj] at eq eq'
  rw [sync_update,configurationVolume_update_of_not_mem _ _ _ hkr] at eq'
  exact avoid t ⟨ht,eq'⟩ eq




structure Slide (A B : Source) (h : ℝ ≃o ℝ) (u : Params n) (j : Fin n) (I : Set ℝ) : Prop where
  startA : u ∉ coplanarityWalls A.γ n
  startB : sync h n u ∉ coplanarityWalls B.γ n
  cleanA : ∀ t ∈ I, update u j t ∉ badConfigurations A.γ n
  cleanB : ∀ t ∈ I, sync h n (update u j t) ∉ badConfigurations B.γ n
  same : ∀ t ∈ I, ∀ q r : QuadrupleIndex n,
    configurationVolume A.γ q.val (update u j t) = 0 →
    configurationVolume B.γ r.val (sync h n (update u j t)) = 0 → range q.val = range r.val

/-- Any open family of slides in a compact subregion of the two ordered
chambers admits a single set of stationary marks good for both curves. -/
theorem matched_slide (A B : Source) (h : ℝ ≃o ℝ) (hn : 4 ≤ n)
    (j : Fin n) (I : Set ℝ) (hc : IsCompact I) (K : Set (Params n)) (ck : IsCompact K)
    (ka : K ⊆ orderedParameterChamber n 0 1)
    (kb : sync h n '' K ⊆ orderedParameterChamber n 0 1)
    (U : Set (Params n)) (op : IsOpen U) (ne : U.Nonempty)
    (inside : ∀ u ∈ U, ∀ t ∈ I, update u j t ∈ K) :
    ∃ u ∈ U, Slide A B h u j I := by
  classical
  obtain ⟨X,ox,dx,fx⟩ := A.stationary hn j K ck ka
  obtain ⟨Y,oy,dy,fy⟩ := B.stationary hn j _ (ck.image (sync h n).continuous) kb
  let W := (coplanarityWalls A.γ n)ᶜ ∩ X
  let V := (coplanarityWalls B.γ n)ᶜ ∩ Y
  have ow := (A.walls n).1.inter ox
  have ov := (B.walls n).1.inter oy
  have dw := (A.walls n).2.inter_of_isOpen_left dx (A.walls n).1
  have dv := (B.walls n).2.inter_of_isOpen_left dy (B.walls n).1
  let O := U ∩ (W ∩ sync h n ⁻¹' V)
  have oo : IsOpen O := op.inter (ow.inter (ov.preimage (sync h n).continuous))
  have no : O.Nonempty := (dw.inter_of_isOpen_left (dv.preimage (sync h n).isOpenMap) ow).inter_open_nonempty U op ne
  have ca (u : Params n) (hu : u ∈ O) (t) (ht : t ∈ I) :=
    fx _ hu.2.1.2 t (inside u hu.1 t ht)
  let S (p : DistinctWallPair n) := separated A B h j I p.val.1 p.val.2
  have step (s : Finset (DistinctWallPair n)) :
      ∃ R : Set (Params n), IsOpen R ∧ R.Nonempty ∧ R ⊆ O ∧ ∀ p ∈ s, R ⊆ S p := by
    induction s using Finset.induction_on with
    | empty => exact ⟨O,oo,no,Subset.rfl,by simp⟩
    | @insert p s _ ih =>
      obtain ⟨R,oR,⟨u,hu⟩,sub,prev⟩ := ih
      obtain ⟨w,hw,hs⟩ := avoidOne A B h j hc _ _ p.property R oR u hu
        (sub hu).2.2.1 (ca u (sub hu))
      refine ⟨R ∩ S p,oR.inter (separated_open _ _ _ _ _ hc _ _),⟨w,hw,hs⟩,
        fun _ h => sub h.1,?_⟩
      intro q hq z hz
      rcases Finset.mem_insert.mp hq with rfl|h
      · exact hz.2
      · exact prev q h hz.1
  obtain ⟨R,_,⟨u,hu⟩,sub,all⟩ := step Finset.univ
  have m := sub hu
  refine ⟨u,m.1,m.2.1.1,m.2.2.1,ca u m,?_,?_⟩
  · intro t ht
    rw [sync_update]
    exact fy _ m.2.2.2 _ ⟨_,inside u m.1 t ht,sync_update _ _ _ _⟩
  · intro t ht q r e f
    by_contra diff
    exact all ⟨(q,r),diff⟩ (Finset.mem_univ _) hu t ht e f

#print axioms matched_slide
end
end KnotRemanence.Matched

end
