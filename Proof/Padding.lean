module

public import Comparison

@[expose] public section
namespace KnotRemanence.Matched
open Set Filter Topology Function Oriented
noncomputable section
variable {n d : ℕ} {G : Type*} [AddCommGroup G]
theorem eventually_pad (splitMid : MidpointSubdivision) {n : ℕ} (hn : 3 ≤ n) (γ : ℝ → Point3)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hplane : ¬ Coplanar ℝ (range γ))
    (a b : ℝ) (u : Fin n → ℝ) (hu : u ∈ orderedParameterChamber n a b)
    (hw : u ∉ coplanarityWalls γ n)
    (gp : VertexGeneralPosition (fun i => γ (u i))) :
    ∀ᶠ t in 𝓝[>] (u ⟨n-1,by omega⟩),
      let w : Params (n+1) := Fin.snoc u t
      w ∈ orderedParameterChamber (n+1) a b ∧ w ∉ coplanarityWalls γ (n+1) ∧
      SameOrientedType (polygon hn (γ ∘ u)) (polygon (by omega) (γ ∘ w)) := by
  classical
  cases n with
  | zero => omega
  | succ k =>
    let p : Fin (k+1) → Point3 := γ ∘ u
    let t₀ := u (Fin.last k)
    have htc : t₀ < b := (hu.2 _).2
    let P := numberedPolygon hn p
    obtain ⟨ε,hε,hmove⟩ := oriented_padding_radius splitMid hn p (P.simple_edges_of_general_position gp)
    let Q := {q : Fin 3 → Fin (k+1) // Function.Injective q}
    let bad (q : Q) := {t ∈ Icc a b |
      scalarTriple (p (q.val 1)-p (q.val 0)) (p (q.val 2)-p (q.val 0)) (γ t-p (q.val 0)) = 0}
    have hb (q : Q) : (bad q).Finite := by
      apply finite_coplanarity_parameters γ hγ hplane _ _ _ _ _ isCompact_Icc
      have he := gp.triples q.val q.property
      convert he using 1
      funext i
      fin_cases i <;> rfl
    let Bad := ⋃ q : Q, bad q
    have hBad : Bad.Finite := finite_iUnion hb
    have hgc : Continuous γ := continuous_pi (fun i =>
      continuous_iff_continuousAt.mpr (fun t => (hγ i t).continuousAt))
    let U := Ioo t₀ b ∩ {t | ‖γ t-γ t₀‖ < ε}
    have inside : ∀ᶠ t in 𝓝[>] t₀, t ∈ U := by
      have he : ∀ᶠ t in 𝓝 t₀, ‖γ t-γ t₀‖ < ε :=
        ((hgc.sub continuous_const).norm).continuousAt (Iio_mem_nhds (by simpa using hε))
      filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds htc)] with t h1 h2 h3
      exact ⟨⟨h1,h3⟩,h2⟩
    have avoid : ∀ᶠ t in 𝓝[>] t₀, t ∉ Bad := by
      have closed := (hBad.sdiff (t := {t₀})).isClosed
      have ev := closed.isOpen_compl.mem_nhds (show t₀ ∈ (Bad \ {t₀})ᶜ by simp)
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds ev] with t ht hn
      exact fun hb => hn ⟨hb,(show t₀ < t from ht).ne'⟩
    change ∀ᶠ t in 𝓝[>] t₀, _
    filter_upwards [inside,avoid] with t ht htbad
    have havoid (q : Fin 3 → Fin (k+1)) (hq : Function.Injective q) :
        scalarTriple (p (q 1)-p (q 0)) (p (q 2)-p (q 0)) (γ t-p (q 0)) ≠ 0 := by
      intro h
      exact htbad (mem_iUnion.mpr ⟨⟨q,hq⟩,⟨⟨((hu.2 _).1.trans ht.1.1).le,ht.1.2.le⟩,h⟩⟩)
    have htri (i : Fin (k+1)) (hi : i ≠ Fin.last k) (hi₀ : i ≠ 0) :
        trianglePlaneValue (p (Fin.last k)) (p 0) (γ t) (p i) ≠ 0 := by
      have hl : Fin.last k ≠ (0 : Fin (k+1)) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      have h := havoid ![Fin.last k,0,i] (three_indices_injective _ _ _ hl hi.symm hi₀.symm)
      intro he
      apply h
      change scalarTriple (p 0-p (Fin.last k)) (p i-p (Fin.last k)) (γ t-p (Fin.last k)) = 0
      unfold trianglePlaneValue at he
      simp only [scalarTriple] at he ⊢
      linear_combination -he
    let w : Fin (k+2) → ℝ := Fin.snoc u t
    have hw' : w ∉ coplanarityWalls γ (k+2) := snoc_avoids_walls γ u t hw havoid
    have hrel := (hmove (γ t) ht.2 htri).2
    have hpw : (fun i => γ (w i)) = Fin.snoc p (γ t) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [w]
      · simp [w,p]
    rw [← hpw] at hrel
    exact ⟨ordered_snoc_in_chamber a b u t hu ht.1,hw',hrel⟩

theorem sync_snoc (h : ℝ ≃o ℝ) (u : Params n) (t : ℝ) :
    sync h (n+1) (Fin.snoc u t) = Fin.snoc (sync h n u) (h t) := by
  funext i
  change h ((Fin.snoc u t : Params (n+1)) i) = _
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp
  · simp; rfl

omit [AddCommGroup G] in
theorem matched_pad (A B : Source) (h : ℝ ≃o ℝ) (hn : 4 ≤ n) (u : Params n)
    (ok : Ready A B h u) (v : Curve → G) (inv : ∀ K J, SameOrientedType K J → v K = v J) :
    ∀ᶠ t in 𝓝[>] (u ⟨n-1,by omega⟩), let w : Params (n+1) := Fin.snoc u t
      Ready A B h w ∧ valAt A v (by omega) u = valAt A v (by omega) w ∧
      valAt B v (by omega) (sync h n u) = valAt B v (by omega) (sync h (n+1) w) := by
  have a := eventually_pad midpoint_subdivision (by omega : 3 ≤ n) _ A.analytic A.spatial _ _ _
    ok.1 ok.2.2.1 (vertexGeneralPosition_of_off_walls _ _ hn ok.2.2.1)
  have b := eventually_pad midpoint_subdivision (by omega : 3 ≤ n) _ B.analytic B.spatial _ _ _
    ok.2.1 ok.2.2.2 (vertexGeneralPosition_of_off_walls _ _ hn ok.2.2.2)
  let z := u ⟨n-1,by omega⟩
  have th : Tendsto h (𝓝[>] z) (𝓝[>] (h z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.continuous.continuousAt.continuousWithinAt,
      (show ∀ᶠ x in 𝓝[>] z, z < x from self_mem_nhdsWithin).mono (fun _ e => h.strictMono e)⟩
  filter_upwards [a,th.eventually b] with t ht ht'
  dsimp only [Ready]
  rw [sync_snoc]
  exact ⟨⟨ht.1,ht'.1,ht.2.1,ht'.2.1⟩,inv _ _ ht.2.2,inv _ _ ht'.2.2⟩
#print axioms matched_pad
end
end KnotRemanence.Matched

end
