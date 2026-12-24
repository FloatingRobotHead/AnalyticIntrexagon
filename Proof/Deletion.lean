module

public import OrientedRemanenceCore
public import MatchedSlides

@[expose] public section
namespace KnotRemanence.Matched
open Set Filter Topology Function Oriented
noncomputable section
variable {n d r : ℕ} {G : Type*} [AddCommGroup G]

def support4 (i j : Fin n) : Fin 4 → Fin n := ![i,finRotate n i,j,finRotate n j]
def Apart (i j : Fin n) : Prop := i ≠ j ∧ finRotate n i ≠ j ∧ finRotate n j ≠ i
def Protect (D : IndependentDeletion (Fin n) r) (i j : Fin n) : Prop :=
  ∀ k ∈ range (support4 i j), D.label k = none

omit [AddCommGroup G] in
theorem localValue {X : Type*} [TopologicalSpace X] {t : X} (hn : 3 ≤ n)
    (p : X → Fin n → Point3) (hp : ∀ i, Continuous (fun s => p s i))
    (hs : (numberedPolygon hn (p t)).HasSimpleEdges)
    (v : Curve → G) (hv : ∀ K J, AmbientRelated K J → v K = v J) :
    ∀ᶠ s in 𝓝 t, v (polygon hn (p t)) = v (polygon hn (p s)) := by
  obtain ⟨ε,hε,h⟩ := (numberedPolygon hn (p t)).ambientRelated_of_nearby_vertices hs
  have near (i : Fin n) : ∀ᶠ s in 𝓝 t, ‖p s i-p t i‖ ≤ ε := by
    have hc : Continuous (fun s => ‖p s i-p t i‖) := ((hp i).sub continuous_const).norm
    have he : ‖p t i-p t i‖ < ε := by simpa
    exact (hc.continuousAt.eventually_lt continuousAt_const he).mono (fun _ h => h.le)
  filter_upwards [eventually_all.mpr near] with s hs'
  exact hv _ _ (ambient_polygon hn _ _ (h _ hs'))

/-- At a wall supported by two protected edges, a simple full polygon
remains simple after any allowed deletion, provided five vertices survive. -/
theorem deletion_simple (hn : 5 ≤ n) (A : Source) (u : Params n)
    (inj : Injective (A.γ ∘ u)) (good : u ∉ badConfigurations A.γ n)
    (simple : (numberedPolygon (by omega : 3 ≤ n) (A.γ ∘ u)).HasSimpleEdges)
    (i j : Fin n) (apart : Apart i j)
    (only : ∀ q : QuadrupleIndex n, configurationVolume A.γ q.val u = 0 →
      range q.val = range (support4 i j))
    (D : IndependentDeletion (Fin n) r) (rot : D.next = finRotate n)
    (keep : Protect D i j) (x : Cube r) (five : 5 ≤ (D.vertices x).card) :
    (numberedPolygon (D.three_vertices_remain (by simpa using (show 5 ≤ n by omega)) x)
      (fun k => A.γ (u (D.retainedIndexOrder x k).val))).HasSimpleEdges := by
  let m := (D.vertices x).card
  have hm : 5 ≤ m := five
  let e : Fin m → Fin n := fun k => (D.retainedIndexOrder x k).val
  have ei : Injective e := (D.retainedIndexOrder_strictMono x).injective
  let P := numberedPolygon (by omega : 3 ≤ m) ((A.γ ∘ u) ∘ e)
  have tri : ∀ q : Fin 3 → Fin m, Injective q → AffineIndependent ℝ (P.point ∘ q) :=
    fun q hq => off_bad_affineIndependent_triples _ _ good (e ∘ q) (ei.comp hq)
  apply (P.simple_iff_no_collision (inj.comp ei) tri).mpr
  intro k l hkl col
  have saved (a : Fin n) (ha : a ∈ range (support4 i j)) : D.removed x a = false := by
    simp [IndependentDeletion.removed,keep _ ha]
  have lift (a : Fin n) (ha : a ∈ range (support4 i j))
      (hb : finRotate n a ∈ range (support4 i j)) : ∃ b, e b = a ∧ e (P.next b) = finRotate n a := by
    obtain ⟨b,he⟩ := (D.retainedIndexOrder x).surjective ⟨a,saved _ ha⟩
    refine ⟨b,congrArg Subtype.val he,?_⟩
    change (D.retainedIndexOrder x (finRotate _ b)).val = _
    rw [D.retainedIndexOrder_next (by omega) rot,he]
    change D.nextIndex x a = _
    rw [IndependentDeletion.nextIndex,rot,saved _ hb]; rfl
  obtain ⟨a,ea,ena⟩ := lift i ⟨0,rfl⟩ ⟨1,rfl⟩
  obtain ⟨b,eb,enb⟩ := lift j ⟨2,rfl⟩ ⟨3,rfl⟩
  have ab : P.Nonadjacent a b := by
    unfold Apart at apart
    exact ⟨fun h => apart.1 (ea.symm.trans ((congrArg e h).trans eb)),
      fun h => apart.2.1 (ena.symm.trans ((congrArg e h).trans eb)),
      fun h => apart.2.2 (enb.symm.trans ((congrArg e h).trans ea))⟩
  have sup : range (![k,P.next k,l,P.next l] : Fin 4 → Fin m) =
      range (![a,P.next a,b,P.next b] : Fin 4 → Fin m) := by
    apply ei.image_injective
    rw [← range_comp,← range_comp]
    have eq : e ∘ (![a,P.next a,b,P.next b] : Fin 4 → Fin m) = support4 i j := by
      funext z; fin_cases z
      · exact ea
      · exact ena
      · exact eb
      · exact enb
    rw [eq]
    apply only ⟨_,ei.comp (P.nonadjacent_indices_injective hkl)⟩
    obtain ⟨z,hz,hz'⟩ := col
    exact intersecting_edges_zero_volume (P.point ∘ ![k,P.next k,l,P.next l]) z hz hz'
  have orig := ((numberedPolygon (by omega : 3 ≤ n) (A.γ ∘ u)).simple_iff_no_collision
    inj (off_bad_affineIndependent_triples _ _ good)).mp simple i j apart
  apply orig
  obtain ⟨z,hz,hz'⟩ := col
  have he (s : Fin m) : P.point s = (A.γ ∘ u) (e s) := rfl
  rcases P.nonadjacent_pair_of_support_eq (by simpa using hm) ab hkl sup with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [he,ea,eb,ena,enb] at hz hz'
    exact ⟨z,hz,hz'⟩
  · simp only [he,ea,eb,ena,enb] at hz hz'
    exact ⟨z,hz',hz⟩


-- Adapted from regular_polygon_event, keeping simplicity in the first branch.
set_option maxHeartbeats 1200000 in
theorem classify {n : ℕ} (P : CyclicPolygon (Fin n) Point3) (hn : 4 ≤ n)
    (γ : ℝ → Point3) (u : ℝ → Fin n → ℝ) (τ : ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hu : Continuous u)
    (hinj : Function.Injective (fun i => γ (u τ i)))
    (hb : u τ ∉ badConfigurations γ n)
    (hd : ∀ q : Fin 4 → Fin n, Function.Injective q → configurationVolume γ q (u τ) = 0 →
      ∃ b : ℝ, b ≠ 0 ∧ HasDerivAt (fun t => configurationVolume γ q (u t)) b τ) :
    let p := fun t i => γ (u t i)
    (P.withPoints (p τ)).HasSimpleEdges ∨ Nonempty (PolygonCrossingEvent P p τ) := by
  classical
  let p (t : ℝ) (i : Fin n) := γ (u t i)
  let Q (t : ℝ) := P.withPoints (p t)
  change (Q τ).HasSimpleEdges ∨ Nonempty (PolygonCrossingEvent P p τ)
  have hp (i : Fin n) : Continuous (fun t => p t i) := by
    have hγ₀ : Continuous γ := continuous_pi (fun j =>
      continuous_iff_continuousAt.mpr (fun t => (hγ j t).continuousAt))
    exact hγ₀.comp ((continuous_apply i).comp hu)
  have htr : ∀ q : Fin 3 → Fin n, Function.Injective q → AffineIndependent ℝ ((Q τ).point ∘ q) :=
    off_bad_affineIndependent_triples γ (u τ) hb
  by_cases hs : (Q τ).HasSimpleEdges
  · exact Or.inl hs
  · right
    have hbad : ∃ i j, (Q τ).Nonadjacent i j ∧ (Q τ).EdgeCollision i j := by
      by_contra! hh
      exact hs (((Q τ).simple_iff_no_collision hinj htr).2 hh)
    obtain ⟨i,j,hij,hcol⟩ := hbad
    let q : Fin 4 → Fin n := ![i,P.next i,j,P.next j]
    have hq : Function.Injective q := (Q τ).nonadjacent_indices_injective hij
    obtain ⟨s₀,t₀,hs₀,ht₀,he⟩ := (Q τ).collision_in_edge_interiors htr hij hcol
    have htr' : crossProduct (p τ (P.next i)-p τ i) (p τ j-p τ i) ≠ 0 :=
      off_bad_triple_normal_ne_zero γ (u τ) hb _ (hq.comp (Fin.castSucc_injective 3))
    have hcross : crossProduct (p τ (P.next i)-p τ i) (p τ (P.next j)-p τ j) ≠ 0 :=
      crossing_directions_independent _ _ _ _ s₀ t₀ he ht₀.1.ne' htr'
    have hz : configurationVolume γ q (u τ) = 0 := by
      obtain ⟨z,hzi,hzj⟩ := hcol
      exact (Q τ).collision_zero_volume γ (u τ) rfl i j z hzi hzj
    obtain ⟨b,hb',hder⟩ := hd q hq hz
    obtain ⟨N,s,t,h,δ,hN,hNe,_,_,_,_,_,_,hcoord⟩ := local_projected_crossing
      (fun t => p t i) (fun t => p t (P.next i)) (fun t => p t j)
      (fun t => p t (P.next j)) τ (hp i) (hp _) (hp j) (hp _) s₀ t₀ hs₀ ht₀ he hcross
    have hsigned : ∀ᶠ w in 𝓝 τ, (τ < w → 0 < b*h w) ∧
        (w < τ → b*h w < 0) ∧ (h w = 0 ↔ w = τ) := by
      filter_upwards [hcoord,nonzero_derivative_crossing hder hb' hz] with w hw hs
      have hvol : h w * δ w = configurationVolume γ q (u w) := hw.2.2.2.2
      have hrel : (b*h w)*δ w = b*configurationVolume γ q (u w) := by
        rw [mul_assoc,hvol]
      refine ⟨fun ht => ?_,fun ht => ?_,?_⟩
      · rw [← mul_pos_iff_of_pos_right hw.2.2.1,hrel]
        exact hs.1 ht
      · have hh : (b*h w)*δ w < 0 := hrel ▸ hs.2.1 ht
        by_contra! hn
        exact (not_lt_of_ge (mul_nonneg hn hw.2.2.1.le)) hh
      · rw [← hs.2.2,← hvol,mul_eq_zero]
        simp [hw.2.2.1.ne']
    refine ⟨{ left := i
              right := j
              nonadjacent := hij
              collision := hcol
              uniqueEdges := ?_
              transverseDirections := hcross
              normal := N
              normal_ne := hN
              normal_eq_cross := hNe
              leftPosition := s
              rightPosition := t
              height := h
              slope := b
              slope_ne := hb'
              height_zero := (hsigned.self_of_nhds.2.2).mpr rfl
              localModel := hcoord.mono (fun _ hw => ⟨hw.1,hw.2.1,hw.2.2.2.1⟩)
              changesSign := hsigned
              regularNearby := ?_ }⟩
    · intro k l hkl hkl'
      exact polygon_collision_pair_unique_of_off_bad (Q τ) γ (u τ) rfl hb hij hkl hcol hkl'
    · have hoff := eventual_off_walls_of_transverse_zeros γ u τ
        (fun q => ((continuous_configurationVolume γ hγ q).comp hu).continuousAt) hd
      exact hoff.mono (fun w hw hne => (Q w).simple_edges_of_off_walls γ (u w)
        rfl (by omega) (hw hne))


structure Law (d : ℕ) (v : Curve → G) where
  ambient : ∀ K J, AmbientRelated K J → v K = v J
  oriented : ∀ K J, SameOrientedType K J → v K = v J
  weight : ArrowShape → G
  formula : Oriented.BoundedPolygonGaussFormula d v weight

structure Slice (A : Source) (p : ℝ → Params n) (t : ℝ) : Prop where
  cont : Continuous p
  inj : Injective (A.γ ∘ p t)
  clean : p t ∉ badConfigurations A.γ n
  deriv : ∀ q : Fin 4 → Fin n, Injective q → configurationVolume A.γ q (p t) = 0 →
    ∃ b : ℝ, b ≠ 0 ∧ HasDerivAt (fun z => configurationVolume A.γ q (p z)) b t

theorem makeSlice (A : Source) (u : Params n) (j : Fin n) (t : ℝ)
    (init : u ∉ coplanarityWalls A.γ n)
    (ch : update u j t ∈ orderedParameterChamber n 0 1)
    (ok : update u j t ∉ badConfigurations A.γ n) : Slice A (update u j) t := by
  refine ⟨(continuous_update (A := fun _ : Fin n => ℝ) j).comp
    (continuous_const.prodMk continuous_id),fun i k e => ch.1.injective
    ((A.inj.mono Ioo_subset_Ico_self) (ch.2 i) (ch.2 k) e),ok,?_⟩
  intro q hq eq
  have m : j ∈ range q := by
    by_contra out
    rw [configurationVolume_update_of_not_mem _ _ _ out] at eq
    exact init ⟨_,hq,eq⟩
  exact ⟨_,off_bad_coordinate_derivative_ne_zero _ _ ok _ hq _ m eq,
    coordinateVolumeDerivative_hasDerivAt _ A.analytic q j u t⟩

theorem Source.cont (A : Source) : Continuous A.γ :=
  continuous_pi fun i => continuous_iff_continuousAt.mpr fun t => (A.analytic i t).continuousAt


end
end KnotRemanence.Matched

end
