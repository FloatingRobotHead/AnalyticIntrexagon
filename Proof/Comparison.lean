module

public import LocalJump

@[expose] public section
namespace KnotRemanence.Matched
open Set Filter Topology Function Oriented
noncomputable section
variable {n d r : ℕ} {G : Type*} [AddCommGroup G]

def Ready (A B : Source) (h : ℝ ≃o ℝ) (u : Params n) : Prop :=
  u ∈ orderedParameterChamber n 0 1 ∧ sync h n u ∈ orderedParameterChamber n 0 1 ∧
  u ∉ coplanarityWalls A.γ n ∧ sync h n u ∉ coplanarityWalls B.γ n

def valAt (A : Source) (v : Curve → G) (hn : 3 ≤ n) (u : Params n) :=
  v (polygon hn (A.γ ∘ u))

def Smaller (A B : Source) (h : ℝ ≃o ℝ) (v : Curve → G) (n : ℕ) : Prop :=
  ∀ m, ∀ hm : 4 ≤ m, m < n → ∀ u : Params m, Ready A B h u →
    valAt A v (by omega) u = valAt B v (by omega) (sync h m u)

omit [AddCommGroup G] in
theorem smaller_delete (hn : 5 ≤ n) (A B : Source) (h : ℝ ≃o ℝ) (v : Curve → G)
    (small : Smaller A B h v n) (u : Params n) (ok : Ready A B h u)
    (D : IndependentDeletion (Fin n) r) (kept : ∀ x, 4 ≤ (D.vertices x).card) (x : Cube r) (hx : x ≠ zeroCube r) :
    v (deletionCurve (by omega) D (A.γ ∘ u) x) =
    v (deletionCurve (by omega) D (B.γ ∘ sync h n u) x) := by
  simp only [deletionCurve,ite_eq_right hx]
  let e := fun k => (D.retainedIndexOrder x k).val
  have mono : StrictMono e := D.retainedIndexOrder_strictMono x
  have count := kept x
  apply small _ (by omega) (by simpa using D.vertices_strictly_smaller x hx) (u ∘ e)
  refine ⟨⟨ok.1.1.comp mono,fun i => ok.1.2 (e i)⟩,
    ⟨ok.2.1.1.comp mono,fun i => ok.2.1.2 (e i)⟩,?_,?_⟩
  · rintro ⟨q,hq,hz⟩
    exact ok.2.2.1 ⟨e ∘ q,mono.injective.comp hq,hz⟩
  · rintro ⟨q,hq,hz⟩
    exact ok.2.2.2 ⟨e ∘ q,mono.injective.comp hq,hz⟩

theorem support_or_simple (hn : 5 ≤ n) (A : Source) (p : ℝ → Params n) (t : ℝ)
    (s : Slice A p t) :
    (numberedPolygon (by omega : 3 ≤ n) (A.γ ∘ p t)).HasSimpleEdges ∨
    ∃ i j : Fin n, Apart i j ∧ Injective (support4 i j) ∧
      configurationVolume A.γ (support4 i j) (p t) = 0 := by
  let P := numberedPolygon (by omega : 3 ≤ n) (A.γ ∘ p t)
  rw [P.simple_iff_no_collision s.inj (off_bad_affineIndependent_triples _ _ s.clean)]
  by_cases z : ∃ i j, P.Nonadjacent i j ∧ P.EdgeCollision i j
  · obtain ⟨i,j,a,x,hx,hy⟩ := z
    exact Or.inr ⟨i,j,a,P.nonadjacent_indices_injective a,P.collision_zero_volume _ _ rfl i j x hx hy⟩
  · exact Or.inl fun i j ha hc => z ⟨i,j,ha,hc⟩

theorem common_selection (hd : 1 ≤ d) (hn : 4*d < n) (i j : Fin n) (a : Apart i j) :
    ∃ r > 2*d-2, ∃ D : IndependentDeletion (Fin n) r, D.next = finRotate n ∧ Protect D i j := by
  let P := numberedPolygon (by omega : 3 ≤ n) (fun _ => (0 : Point3))
  obtain ⟨r,hr,D,rot,hi,hi',hj,hj'⟩ := arbitrary_protected_selection (by omega : 1 ≤ d) hn P rfl
    (i := i) (j := j) a
  refine ⟨r,hr,D,rot,?_⟩
  rintro k ⟨z,rfl⟩
  fin_cases z
  · exact hi
  · exact hi'
  · exact hj
  · exact hj'


theorem paired_local (hd : 1 ≤ d) (hn : 4*d < n) (A B : Source) (h : ℝ ≃o ℝ)
    (u : Params n) (j : Fin n) (last : ∀ i, i ≤ j) (t : ℝ)
    (a : Slice A (update u j) t) (b : Slice B (update (sync h n u) j) (h t))
    (same : ∀ q r : QuadrupleIndex n,
      configurationVolume A.γ q.val (update u j t) = 0 →
      configurationVolume B.γ r.val (sync h n (update u j t)) = 0 → range q.val = range r.val)
    (v : Curve → G) (L : Law d v) (small : Smaller A B h v n) :
    let delta := fun z => valAt A v (by omega) (update u j z) -
      valAt B v (by omega) (sync h n (update u j z))
    ∃ U ∈ 𝓝 t, ∀ z ∈ U, ∀ w ∈ U, Ready A B h (update u j z) →
      Ready A B h (update u j w) → delta z = delta w := by
  classical
  have big : 5 ≤ n := by omega
  let p := update u j
  let q := update (sync h n u) j
  have eq (z) : sync h n (p z) = q (h z) := sync_update _ _ _ _
  simp only [sync_update] at same
  have common : ((numberedPolygon (by omega : 3 ≤ n) (A.γ ∘ p t)).HasSimpleEdges ∧
      (numberedPolygon (by omega : 3 ≤ n) (B.γ ∘ q (h t))).HasSimpleEdges) ∨
      ∃ i k : Fin n, Apart i k ∧
        (∀ f : QuadrupleIndex n, configurationVolume A.γ f.val (p t) = 0 →
          range f.val = range (support4 i k)) ∧
        (∀ f : QuadrupleIndex n, configurationVolume B.γ f.val (q (h t)) = 0 →
          range f.val = range (support4 i k)) := by
    rcases support_or_simple big _ _ _ a with sa | ⟨i,k,ap,inj,e⟩
    · rcases support_or_simple big _ _ _ b with sb | ⟨i,k,ap,inj,e⟩
      · exact Or.inl ⟨sa,sb⟩
      · exact Or.inr ⟨i,k,ap,fun f hf => same f ⟨_,inj⟩ hf e,
          fun f hf => off_bad_unique_geometric_wall _ _ b.clean _ _ f.property inj hf e⟩
    · exact Or.inr ⟨i,k,ap,fun f hf => off_bad_unique_geometric_wall _ _ a.clean _ _ f.property inj hf e,
        fun f hf => (same ⟨_,inj⟩ f e hf).symm⟩
  dsimp only
  rcases common with ⟨sa,sb⟩ | ⟨i,k,ap,oa,ob⟩
  · have ca := localValue (by omega : 3 ≤ n) (fun z => A.γ ∘ p z)
      (fun l => A.cont.comp ((continuous_apply l).comp a.cont)) sa v L.ambient
    have cb := localValue (by omega : 3 ≤ n) (fun z => B.γ ∘ q z)
      (fun l => B.cont.comp ((continuous_apply l).comp b.cont)) sb v L.ambient
    have both := ca.and (h.continuous.continuousAt (x := t) |>.eventually cb)
    refine ⟨_,both,?_⟩
    intro z hz w hw _ _
    rw [sync_update,sync_update]
    exact congrArg₂ (· - ·) (hz.1.symm.trans hw.1) (hz.2.symm.trans hw.2)
  obtain ⟨r,hr,D,rot,keep⟩ := common_selection hd hn i k ap
  have fixed (l : Params n) (s t : ℝ) (a b : Fin n) (ab : a < b) : update l j s a = update l j t a := by
    rw [update_of_ne (ab.trans_le (last b)).ne,update_of_ne (ab.trans_le (last b)).ne]
  obtain ⟨U,hU,ax⟩ := cancelAt hd hn big _ _ _ a (fixed u) i k ap oa D rot keep hr v L
  obtain ⟨V,hV,bx⟩ := cancelAt hd hn big _ _ _ b (fixed (sync h n u)) i k ap ob D rot keep hr v L
  refine ⟨U ∩ h ⁻¹' V,inter_mem hU (h.continuous.continuousAt hV),?_⟩
  intro z hz w hw rz rw'
  let va (s : ℝ) (x : Cube r) := v (deletionCurve (by omega) D (A.γ ∘ p s) x)
  let vb (s : ℝ) (x : Cube r) := v (deletionCurve (by omega) D (B.γ ∘ sync h n (p s)) x)
  have za : altSum r (fun x => va z x - va w x) = 0 := ax z hz.1 w hw.1 rz.2.2.1 rw'.2.2.1
  have zb : altSum r (fun x => vb z x - vb w x) = 0 := by
    unfold vb
    rw [eq,eq]
    exact bx _ hz.2 _ hw.2 (by rw [← sync_update]; exact rz.2.2.2)
      (by rw [← sync_update]; exact rw'.2.2.2)
  have zero : altSum r (fun x => (va z x - va w x) - (vb z x - vb w x)) = 0 := by
    rw [altSum_sub,za,zb,sub_self]
  have origin := origin_eq_zero_of_cancellation _ zero (by
    intro x hx
    have ez : va z x = vb z x := smaller_delete big _ _ _ _ small _ rz D (four_kept big i k ap D keep) x hx
    have ew : va w x = vb w x := smaller_delete big _ _ _ _ small _ rw' D (four_kept big i k ap D keep) x hx
    rw [ez,ew,sub_self])
  have diff := sub_eq_zero.mp origin
  rw [sub_eq_sub_iff_sub_eq_sub] at diff
  simpa only [va,vb,deletionCurve,ite_true,p,valAt] using diff
#print axioms paired_local


theorem slide_equality (hd : 1 ≤ d) (hn : 4*d < n) (A B : Source) (h : ℝ ≃o ℝ)
    (u : Params n) (j : Fin n) (last : ∀ i, i ≤ j) (a b : ℝ) (sl : Slide A B h u j (Icc a b))
    (ch : ∀ t ∈ Ioo a b, update u j t ∈ orderedParameterChamber n 0 1 ∧
      sync h n (update u j t) ∈ orderedParameterChamber n 0 1)
    (v : Curve → G) (L : Law d v) (small : Smaller A B h v n)
    (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (rx : Ready A B h (update u j x)) (ry : Ready A B h (update u j y)) :
    valAt A v (by omega) (update u j x) - valAt B v (by omega) (sync h n (update u j x)) =
    valAt A v (by omega) (update u j y) - valAt B v (by omega) (sync h n (update u j y)) := by
  let I := Icc a b
  have wa := A.finiteWalls u j sl.startA I isCompact_Icc
  have wb := B.finiteWalls (sync h n u) j sl.startB _ ((isCompact_Icc (a:=a) (b:=b)).image h.continuous)
  have fin := wa.union (wb.preimage h.injective.injOn)
  let f (z : ℝ) := valAt A v (by omega) (update u j z) -
    valAt B v (by omega) (sync h n (update u j z))
  apply connected_dense_local_relation (Ioo a b) _ isPreconnected_Ioo
    (finite_complement_dense_connected _ fin) (fun s t => f s = f t) Eq.trans _ x y hx hy
  · rintro (e|e)
    · exact rx.2.2.1 e.2
    · exact rx.2.2.2 (by rw [sync_update]; exact e.2)
  · rintro (e|e)
    · exact ry.2.2.1 e.2
    · exact ry.2.2.2 (by rw [sync_update]; exact e.2)
  intro t ht
  have sa := makeSlice A u j t sl.startA (ch t ht).1 (sl.cleanA t (Ioo_subset_Icc_self ht))
  have sb := makeSlice B (sync h n u) j (h t) sl.startB
    (by rw [← sync_update]; exact (ch t ht).2)
    (by rw [← sync_update]; exact sl.cleanB t (Ioo_subset_Icc_self ht))
  obtain ⟨U,hU,he⟩ := paired_local hd hn A B h u j last t sa sb (sl.same t (Ioo_subset_Icc_self ht)) v L small
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp hU
  refine ⟨Ioo a b ∩ V,isOpen_Ioo.inter op,⟨ht,mem⟩,inter_subset_left,?_⟩
  intro s hs ws z hz wz
  apply he s (sub hs.2) z (sub hz.2)
  · exact ⟨(ch s hs.1).1,(ch s hs.1).2,fun e => ws (Or.inl ⟨Ioo_subset_Icc_self hs.1,e⟩),
      fun e => ws (Or.inr ⟨mem_image_of_mem h (Ioo_subset_Icc_self hs.1),by rwa [← sync_update]⟩)⟩
  · exact ⟨(ch z hz.1).1,(ch z hz.1).2,fun e => wz (Or.inl ⟨Ioo_subset_Icc_self hz.1,e⟩),
      fun e => wz (Or.inr ⟨mem_image_of_mem h (Ioo_subset_Icc_self hz.1),by rwa [← sync_update]⟩)⟩

#print axioms slide_equality
end
end KnotRemanence.Matched

end
