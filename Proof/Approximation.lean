module

public import Mesh

@[expose] public section
namespace KnotRemanence.Matched
open Set Filter Topology Function Oriented
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
theorem matched_approx (A B : Source) (h : ℝ ≃o ℝ) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    ∃ (n : ℕ) (hn : 4 ≤ n) (u : Params n), Ready A B h u ∧
      SameOrientedType (polygon (by omega) (A.γ ∘ u)) A.knot ∧
      SameOrientedType (polygon (by omega) (B.γ ∘ sync h n u)) B.knot := by
  obtain ⟨a,ha,fa⟩ := A.fine
  obtain ⟨b,hb,fb⟩ := B.fine
  obtain ⟨c,hc,osc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous h.continuous.continuousOn) b hb
  let δ := min a c
  have pos : 0 < δ := lt_min ha hc
  obtain ⟨n,big⟩ := exists_nat_gt (1/δ+4)
  have hn : 4 ≤ n := by
    have gt : (4:ℝ) < n := by linarith [one_div_pos.mpr pos]
    exact_mod_cast gt.le
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let l := 1/(n:ℝ)
  have hl : 0 < l := one_div_pos.mpr hn0
  have len : (n:ℝ)*l = 1 := by unfold l; field_simp
  have gap : l < δ := by
    apply (div_lt_iff₀ hn0).mpr
    have g := (div_lt_iff₀ pos).mp (show 1/δ < (n:ℝ) by linarith)
    linarith
  let p (i : ℕ) := (i:ℝ)*l
  have p0 : p 0 = 0 := by simp [p]
  have pc (i : ℕ) (hi : i ≤ n) : p i ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hl.le,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ n) hl.le).trans_eq len⟩
  have pc' (i : ℕ) (hi : i ≤ n) : (h ∘ p) i ∈ Icc (0:ℝ) 1 :=
    ⟨h0 ▸ h.monotone (pc i hi).1,h1 ▸ h.monotone (pc i hi).2⟩
  have len' : p n = 1 := len
  have inc (i : ℕ) : p (i+1)-p i = l := by simp [p,add_mul]
  have step (i : ℕ) (hi : i < n) : p i < p (i+1) ∧ p (i+1)-p i < a :=
    ⟨sub_pos.mp ((inc i).symm ▸ hl), by rw [inc]; exact gap.trans_le (min_le_left _ _)⟩
  have step' (i : ℕ) (hi : i < n) : (h ∘ p) i < (h ∘ p) (i+1) ∧
      (h ∘ p) (i+1)-(h ∘ p) i < b := by
    refine ⟨h.strictMono (step i hi).1,?_⟩
    have bound := osc _ (pc (i+1) hi) _ (pc i hi.le)
      (by rw [Real.dist_eq,inc,abs_of_pos hl]; exact gap.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at bound
    exact (le_abs_self _).trans_lt bound
  let m := fun i : Fin n => p i.val
  have ap := fa n hn p p0 len pc step
  have bp := fb n hn (h ∘ p) (by simp [p0,h0]) (by simp [len',h1]) pc' step'
  have both := ap.and ((sync h n).continuous.continuousAt (x := m) |>.eventually bp)
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp both
  let shift (t : ℝ) (i : Fin n) := m i + t
  have co : Continuous shift := continuous_pi fun i => continuous_const.add continuous_id
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), shift t ∈ U :=
    nhdsWithin_le_nhds (co.continuousAt (x := 0) (op.mem_nhds
      (show shift 0 ∈ U by simpa [shift, show (fun i => m i) = m from rfl] using mem)))
  obtain ⟨t,mt,ht,lt⟩ := (near.and ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hl)))).exists
  change t < l at lt
  have ord : shift t ∈ orderedParameterChamber n 0 1 := by
    constructor
    · intro i j ij
      exact add_lt_add_left (mul_lt_mul_of_pos_right
        (by exact_mod_cast (show i.val < j.val from ij) : (i.val:ℝ) < j.val) hl) _
    · intro i
      have lim := mul_le_mul_of_nonneg_right
        (by exact_mod_cast i.isLt : (i.val:ℝ)+1 ≤ n) hl.le
      unfold shift m p
      exact ⟨by positivity,by linarith⟩
  have de := (A.walls n).2.inter_of_isOpen_left
    ((B.walls n).2.preimage (sync h n).isOpenMap) (A.walls n).1
  obtain ⟨u,⟨mu,ord'⟩,wa,wb⟩ := de.inter_open_nonempty (U ∩ orderedParameterChamber n 0 1)
    (op.inter (orderedParameterChamber_open n 0 1)) ⟨_,mt,ord⟩
  have oo : sync h n u ∈ orderedParameterChamber n 0 1 :=
    ⟨h.strictMono.comp ord'.1, fun i => ⟨h0 ▸ h.strictMono (ord'.2 i).1,h1 ▸ h.strictMono (ord'.2 i).2⟩⟩
  exact ⟨n,hn,u,⟨ord',oo,wa,wb⟩,sub mu⟩
#print axioms matched_approx
end
end KnotRemanence.Matched

end
