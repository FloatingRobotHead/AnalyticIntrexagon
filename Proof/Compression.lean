module

public import Padding

@[expose] public section
namespace KnotRemanence.Matched
open Set Filter Topology Function Oriented
noncomputable section
variable {n d : ℕ} {G : Type*} [AddCommGroup G]

def chamber (h : ℝ ≃o ℝ) (n : ℕ) :=
  orderedParameterChamber n 0 1 ∩ (sync h n ⁻¹' orderedParameterChamber n 0 1)

theorem chamber_open (h : ℝ ≃o ℝ) (n : ℕ) : IsOpen (chamber h n) :=
  (orderedParameterChamber_open n 0 1).inter
    ((orderedParameterChamber_open n 0 1).preimage (sync h n).continuous)

theorem ready_open (A B : Source) (h : ℝ ≃o ℝ) (n : ℕ) :
    IsOpen {u : Params n | Ready A B h u} :=
  (orderedParameterChamber_open n 0 1).inter
    (((orderedParameterChamber_open n 0 1).preimage (sync h n).continuous).inter
    ((A.walls n).1.inter ((B.walls n).1.preimage (sync h n).continuous)))

def diffAt (A B : Source) (h : ℝ ≃o ℝ) (v : Curve → G) (hn : 3 ≤ n) (u : Params n) :=
  valAt A v hn u - valAt B v hn (sync h n u)

theorem nearReady (A B : Source) (h : ℝ ≃o ℝ) (v : Curve → G) (L : Law d v)
    (hn : 4 ≤ n) (u : Params n) (ru : Ready A B h u) :
    ∀ᶠ w in 𝓝 u, Ready A B h w ∧ diffAt A B h v (by omega) u = diffAt A B h v (by omega) w := by
  have a := localValue (by omega : 3 ≤ n) (fun w => A.γ ∘ w)
    (fun i => A.cont.comp (continuous_apply i))
    ((numberedPolygon (by omega : 3 ≤ n) (A.γ ∘ u)).simple_edges_of_off_walls
      A.γ u rfl hn ru.2.2.1) v L.ambient
  have b := localValue (by omega : 3 ≤ n) (fun w => B.γ ∘ sync h n w)
    (fun i => B.cont.comp ((continuous_apply i).comp (sync h n).continuous))
    ((numberedPolygon (by omega : 3 ≤ n) (B.γ ∘ sync h n u)).simple_edges_of_off_walls
      B.γ _ rfl hn ru.2.2.2) v L.ambient
  filter_upwards [(ready_open A B h n).mem_nhds ru,a,b] with w hw ha hb
  exact ⟨hw,congrArg₂ (· - ·) ha hb⟩

theorem slide_any (hd : 1 ≤ d) (hn : 4*d < n) (A B : Source) (h : ℝ ≃o ℝ)
    (v : Curve → G) (L : Law d v) (small : Smaller A B h v n)
    (u : Params n) (j : Fin n) (last : ∀ i, i ≤ j) (a b x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (ch : ∀ t ∈ Icc a b, update u j t ∈ chamber h n)
    (rx : Ready A B h (update u j x)) (ry : Ready A B h (update u j y)) :
    diffAt A B h v (by omega) (update u j x) = diffAt A B h v (by omega) (update u j y) := by
  let T := Icc a b
  let : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (z : Params n × T) := update z.1 j (z.2 : ℝ)
  have cf : Continuous f := (continuous_update j).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let F := Prod.fst '' (f ⁻¹' (chamber h n)ᶜ)
  have cl : IsClosed F := isClosedMap_fst_of_compactSpace _
    ((chamber_open h n).isClosed_compl.preimage cf)
  have outside : u ∈ Fᶜ := by
    rintro ⟨⟨w,t⟩,hw,e⟩
    change w = u at e
    subst w
    exact hw (ch t.val t.property)
  obtain ⟨C,cp,mem,sub⟩ := exists_compact_subset cl.isOpen_compl outside
  let K := f '' (C ×ˢ (univ : Set T))
  have ck : IsCompact K := (cp.prod isCompact_univ).image cf
  have both : K ⊆ chamber h n := by
    rintro _ ⟨⟨w,t⟩,hw,rfl⟩
    by_contra e
    exact sub hw.1 ⟨(w,t),e,rfl⟩
  have local' (z) (rz : Ready A B h (update u j z)) :
      ∀ᶠ w in 𝓝 u, Ready A B h (update w j z) ∧
      diffAt A B h v (by omega) (update u j z) = diffAt A B h v (by omega) (update w j z) := by
    have cu : Continuous (fun w : Params n => update w j z) :=
      (continuous_update (A := fun _ : Fin n => ℝ) j).comp (continuous_id.prodMk continuous_const)
    exact cu.continuousAt.eventually (nearReady A B h v L (by omega) _ rz)
  obtain ⟨U,hU,op,mu⟩ := mem_nhds_iff.mp
    (inter_mem (isOpen_interior.mem_nhds mem) ((local' x rx).and (local' y ry)))
  have inside (w) (hw : w ∈ U) (t) (ht : t ∈ T) : update w j t ∈ K :=
    ⟨(w,⟨t,ht⟩),⟨interior_subset (hU hw).1,mem_univ _⟩,rfl⟩
  obtain ⟨w,hw,sl⟩ := matched_slide A B h (by omega) j T isCompact_Icc K ck
    (fun _ m => (both m).1) (by rintro _ ⟨z,hz,rfl⟩; exact (both hz).2)
    U op ⟨_,mu⟩ inside
  obtain ⟨_,⟨r1,e1⟩,⟨r2,e2⟩⟩ := hU hw
  exact e1.trans ((slide_equality hd hn A B h w j last a b sl
    (fun t ht => both (inside w hw t (Ioo_subset_Icc_self ht))) v L small x y hx hy r1 r2).trans e2.symm)

#print axioms slide_any

theorem reduce_last {k : ℕ} (hd : 1 ≤ d) (hn : 4*d < k+2) (A B : Source) (h : ℝ ≃o ℝ)
    (v : Curve → G) (L : Law d v) (inv : ∀ K J, SameOrientedType K J → v K = v J)
    (small : Smaller A B h v (k+2))
    (u : Params (k+2)) (ok : Ready A B h u) : diffAt A B h v (by omega) u = 0 := by
  let w : Params (k+1) := fun i => u i.castSucc
  let j := Fin.last (k+1)
  let z := w (Fin.last k)
  let y := u j
  have rw' : Ready A B h w := by
    have mono : StrictMono (@Fin.castSucc (k+1)) := fun _ _ e => Fin.castSucc_lt_castSucc_iff.mpr e
    refine ⟨⟨ok.1.1.comp mono,fun i => ok.1.2 i.castSucc⟩,
      ⟨ok.2.1.1.comp mono, fun i => ok.2.1.2 i.castSucc⟩,?_,?_⟩
    · rintro ⟨q,hq,hz⟩
      exact ok.2.2.1 ⟨Fin.castSucc ∘ q,mono.injective.comp hq,hz⟩
    · rintro ⟨q,hq,hz⟩
      exact ok.2.2.2 ⟨Fin.castSucc ∘ q,mono.injective.comp hq,hz⟩
  have zy : z < y := ok.1.1 (Fin.castSucc_lt_last (Fin.last k))
  have right : y < min 1 (h.symm 1) := lt_min (ok.1.2 j).2
    (h.lt_symm_apply.mpr (ok.2.1.2 j).2)
  have pad := matched_pad A B h (by omega) w rw' v inv
  change ∀ᶠ x in 𝓝[>] z, _ at pad
  obtain ⟨x,⟨rx,ea,eb⟩,zx,xy⟩ := (pad.and
    ((show ∀ᶠ x in 𝓝[>] z, z < x from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zy)))).exists
  change x < y at xy
  obtain ⟨a,za,ax⟩ := exists_between zx
  obtain ⟨b,yb,br⟩ := exists_between right
  have up (t : ℝ) : update u j t = Fin.snoc w t := by
    funext i
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simp [j]
    · simp [j,w]
  have ch (t : ℝ) (ht : t ∈ Icc a b) : update u j t ∈ chamber h (k+2) := by
    rw [up]
    have zt := za.trans_le ht.1
    have tr := ht.2.trans_lt br
    refine ⟨ordered_snoc_in_chamber _ _ _ _ rw'.1 ⟨zt,tr.trans_le (min_le_left _ _)⟩,?_⟩
    change sync h _ _ ∈ orderedParameterChamber (k+2) 0 1
    rw [sync_snoc]
    exact ordered_snoc_in_chamber _ _ _ _ rw'.2.1
      ⟨h.strictMono zt,h.lt_symm_apply.mp (tr.trans_le (min_le_right _ _))⟩
  have endpt : update u j y = u := update_eq_self _ _
  have result := slide_any hd hn A B h v L small u j Fin.le_last a b x y
    ⟨ax,xy.trans yb⟩ ⟨ax.trans xy,yb⟩ ch (by rw [up]; exact rx) (by rwa [endpt])
  rw [endpt,up] at result
  rw [← result,diffAt,← ea,← eb,small _ (by omega) (by omega) w rw',sub_self]

def Witness (A B : Source) (h : ℝ ≃o ℝ) (v : Curve → G) (n : ℕ) :=
  ∃ hn : 4 ≤ n, ∃ u : Params n, Ready A B h u ∧ diffAt A B h v (by omega) u ≠ 0

theorem compress (hd : 1 ≤ d) (A B : Source) (h : ℝ ≃o ℝ)
    (v : Curve → G) (L : Law d v) (inv : ∀ K J, SameOrientedType K J → v K = v J)
    (exists_pair : ∃ n, Witness A B h v n) : Witness A B h v (4*d) := by
  classical
  let n := Nat.find exists_pair
  have w : Witness A B h v n := Nat.find_spec exists_pair
  have bound : n ≤ 4*d := by
    by_contra! big
    have sm : Smaller A B h v n := by
      intro m hm lt u ok
      by_contra ne
      exact Nat.find_min exists_pair lt ⟨hm,u,ok,sub_ne_zero.mpr ne⟩
    obtain ⟨hn,u,ok,ne⟩ := w
    have aux (m) (lm : 4*d < m) (sm' : Smaller A B h v m) (wm : Witness A B h v m) : False := by
      match m with
      | 0 | 1 => omega
      | k+2 =>
        obtain ⟨_,z,hz,nz⟩ := wm
        exact nz (reduce_last hd lm A B h v L inv sm' z hz)
    exact aux n big sm ⟨hn,u,ok,ne⟩
  have grow (m : ℕ) (wm : Witness A B h v m) : Witness A B h v (m+1) := by
    obtain ⟨hm,u,ok,ne⟩ := wm
    obtain ⟨t,rt,ea,eb⟩ := (matched_pad A B h hm u ok v inv).exists
    refine ⟨by omega,Fin.snoc u t,rt,?_⟩
    rw [diffAt,← ea,← eb]
    exact ne
  exact Nat.le_induction w (fun m _ wm => grow m wm) (4*d) bound

#print axioms compress
end
end KnotRemanence.Matched

end
