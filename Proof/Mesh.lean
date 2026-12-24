module

public import Clock

@[expose] public section
namespace KnotRemanence.Matched
open Set Filter Topology Function Oriented
open scoped NNReal
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem chord_error (γ v : ℝ → Point3) (hd : ∀ t, HasDerivAt γ (v t) t)
    (p : ℕ → ℝ) (q : ℕ → Point3) (h η : ℝ) (hh : 0 < h) (k : ℕ)
    (step : p k < p (k+1))
    (hclose : ∀ z ∈ Icc (p k) (p (k+1)), ‖v z-v (p k)‖ ≤ η)
    (left : ‖q k - γ (p k)‖ ≤ η * (p (k+1)-p k))
    (right : ‖q (k+1) - γ (p (k+1))‖ ≤ η * (p (k+1)-p k))
    (s t : ℝ) (hs : s ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h))
    (ht : t ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h)) :
    let g := gridPolyline p h
    let Q := gridPolyline q h
    ‖(Q t-γ (g t))-(Q s-γ (g s))‖ ≤ (4*η)*|g t-g s| := by
  let a := p k
  let b := p (k+1)
  let g := gridPolyline p h
  let Q := gridPolyline q h
  have gap : 0 < b-a := sub_pos.mpr step
  let w := (b-a)⁻¹ • (q (k+1)-q k)
  have hsec : ‖w-v a‖ ≤ 3*η := by
    have he := chord_sub_velocity_bound γ v (v a) hd (s := a) (t := b)
      (by rw [uIcc_of_le step.le]; exact hclose)
    rw [abs_of_pos gap] at he
    have err : ‖(q (k+1)-q k)-(b-a) • v a‖ ≤ 3*η*(b-a) := by
      have eq : (q (k+1)-q k)-(b-a) • v a =
          ((q (k+1)-γ b)-(q k-γ a))+((γ b-γ a)-(b-a) • v a) := by abel
      rw [eq]
      apply (norm_add_le _ _).trans
      apply (add_le_add (norm_sub_le _ _) he).trans
      change ‖q k - γ a‖ ≤ η*(b-a) at left
      change ‖q (k+1) - γ b‖ ≤ η*(b-a) at right
      linarith
    have hw : w-v a = (b-a)⁻¹ • ((q (k+1)-q k)-(b-a) • v a) := by
      simp only [w,smul_sub,smul_smul,inv_mul_cancel₀ gap.ne',one_smul]
    rw [hw,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr gap.le)]
    exact (mul_le_mul_of_nonneg_left err (inv_nonneg.mpr gap.le)).trans_eq (by field_simp)
  let f := fun x : ℝ => q k+(x-a) • w
  have hf (x : ℝ) : HasDerivAt f w x := by
    have h₁ : HasDerivAt (fun t : ℝ => t-a) 1 x := by simpa using (hasDerivAt_id x).sub_const a
    simpa only [one_smul,f] using (h₁.smul_const w).const_add (q k)
  have oncell (x : ℝ) (hx : x ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h)) :
      Q x = f (g x) ∧ g x ∈ Icc a b := by
    have eg : g x = ((x-(k:ℝ)*h)/h)*(b-a)+a := by
      rw [show g x = _ from gridPolyline_on_cell p hh k hx,AffineMap.lineMap_apply_module',smul_eq_mul]
    rw [eg]
    constructor
    · rw [show Q x = _ from gridPolyline_on_cell q hh k hx,AffineMap.lineMap_apply_module']
      simp only [f,w,add_sub_cancel_right,smul_smul,mul_inv_cancel_right₀ gap.ne']
      exact add_comm _ _
    · have hl := div_nonneg (sub_nonneg.mpr hx.1) hh.le
      have hr : (x-(k:ℝ)*h)/h ≤ 1 := by
        rw [div_le_iff₀ hh]
        have he := hx.2
        push_cast at he
        linarith
      exact ⟨by linarith [mul_nonneg hl gap.le],by linarith [mul_le_mul_of_nonneg_right hr gap.le]⟩
  have hg (x : ℝ) : HasDerivAt (f-γ) (w-v x) x := (hf x).sub (hd x)
  have hbound (x : ℝ) (hx : x ∈ Icc a b) : ‖w-v x‖ ≤ 4*η := by
    have he : ‖v x-v a‖ ≤ η := hclose x hx
    calc
      _ = ‖(w-v a)+(v a-v x)‖ := by congr 1; abel
      _ ≤ ‖w-v a‖+‖v a-v x‖ := norm_add_le _ _
      _ ≤ 4*η := by rw [norm_sub_rev (v a) (v x)]; linarith
  change ‖(Q t-γ (g t))-(Q s-γ (g s))‖ ≤ (4*η)*|g t-g s|
  rw [(oncell t ht).1,(oncell s hs).1,← Real.norm_eq_abs]
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hg x).hasDerivWithinAt) hbound (oncell s hs).2 (oncell t ht).2


def Source.knot (A : Source) : Curve := closedSource 1 0 A.γ

theorem Source.emb (A : Source) : IsEmbedding A.knot :=
  (closedSource_isClosedEmbedding 1 0 A.γ A.cont.continuousOn
    (by simpa using (A.per 0).symm) (by simpa using A.inj)).isEmbedding

theorem Source.fine (A : Source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (hn : 4 ≤ n) (p : ℕ → ℝ),
      p 0 = 0 → p n = 1 → (∀ k ≤ n, p k ∈ Icc (0:ℝ) 1) →
      (∀ k < n, p k < p (k+1) ∧ p (k+1)-p k < δ) →
      ∀ᶠ u in 𝓝 (fun i : Fin n => p i.val),
        SameOrientedType (polygon (by omega) (A.γ ∘ u)) A.knot := by
  let v := sourceVelocity A.γ
  have hd (t : ℝ) : HasDerivAt A.γ (v t) t :=
    hasDerivAt_pi.mpr fun i => (A.analytic i t).differentiableAt.hasDerivAt
  have hv : Continuous v := continuous_pi (fun i => continuous_iff_continuousAt.mpr
    (fun t => (A.analytic i t).deriv.continuousAt))
  obtain ⟨c,hc,low⟩ := periodic_chord_lower_bound zero_lt_one A.γ v A.per A.inj hd hv A.regular
  let η := c/16
  have he : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,_,hδv⟩ := exists_uniform_chord_velocity (L := 1) zero_lt_one v hv he
  refine ⟨δ,hδ,?_⟩
  intro n hn p p0 p1 bounds step
  let : NeZero n := ⟨by omega⟩
  let h := 1/(n:ℝ)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hh : 0 < h := one_div_pos.mpr hn0
  have len : (n:ℝ)*h = 1 := by unfold h; field_simp
  let g := gridPolyline p h
  obtain ⟨cg,mg⟩ := gridClock p h hh n (fun k hk => (step k hk).1)
  rw [len] at cg mg
  have g0 : g 0 = 0 := by simpa [g,p0] using gridPolyline_at_mesh p hh 0
  have g1 : g 1 = 1 := by simpa [g,len,p1] using gridPolyline_at_mesh p hh n
  obtain ⟨e,pos,ee⟩ := clockOn g cg mg g0 g1
  let base := fun i : Fin n => p i.val
  let q (u : Params n) := cyclicSamples (A.γ ∘ u)
  have atbase (k : ℕ) (hk : k ≤ n) : q base k = A.γ (p k) := by
    rcases hk.eq_or_lt with eq|lt
    · subst k
      rw [p1,show A.γ 1 = A.γ 0 by simpa using A.per 0]
      unfold q
      rw [cyclicSamples_period_end]
      simp [cyclicSamples,base,p0]
    · exact cyclicSamples_value (A.γ ∘ base) ⟨k,lt⟩
  have near (k : ℕ) (hk : k ≤ n) (z : ℝ) (hz : 0 < z) :
      ∀ᶠ u in 𝓝 base, ‖q u k - A.γ (p k)‖ ≤ z := by
    have co : Continuous (fun u => q u k) := A.cont.comp (continuous_apply (Fin.ofNat n k))
    have small : ‖q base k - A.γ (p k)‖ < z := by simpa [atbase k hk]
    exact (((co.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const)
      small).mono (fun _ h => h.le)
  have pair (i : Fin n) : ∀ᶠ u in 𝓝 base,
      ‖q u i.val - A.γ (p i.val)‖ ≤ η*(p (i.val+1)-p i.val) ∧
      ‖q u (i.val+1) - A.γ (p (i.val+1))‖ ≤ η*(p (i.val+1)-p i.val) := by
    have hp := mul_pos he (sub_pos.mpr (step _ i.isLt).1)
    exact (near _ i.isLt.le _ hp).and (near _ i.isLt _ hp)
  filter_upwards [eventually_all.mpr pair] with u close
  let Q := gridPolyline (q u) h
  let F (s : ℝ) := Q s - A.γ (g s)
  have err : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖F t-F s‖ ≤ 4*η*|g t-g s| := by
    have m : StrictMonoOn g (Icc 0 ((n:ℝ)*h)) := by rwa [len]
    rw [← len]
    apply grid_error F g h hh n (4*η) m
    intro k hk s hs t ht
    have cl := close ⟨k,hk⟩
    apply chord_error A.γ v hd p (q u) h η hh k (step k hk).1 _ cl.1 cl.2 s t hs ht
    intro z hz
    have left := bounds k hk.le
    have right := bounds (k+1) hk
    apply hδv z ⟨by linarith [left.1,hz.1],by linarith [right.2,hz.2]⟩ (p k)
      ⟨by linarith [left.1],by linarith [left.2]⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]
    linarith [hz.2,(step k hk).2]
  have loop : F 0 = F 1 := by
    have q0 : Q 0 = q u 0 := by simpa [Q] using gridPolyline_at_mesh (q u) hh 0
    have q1 : Q 1 = q u n := by simpa [Q,len] using gridPolyline_at_mesh (q u) hh n
    unfold F
    rw [q0,q1,g0,g1,show A.γ 1 = A.γ 0 by simpa using A.per 0]
    exact congrArg (· - A.γ 0) (cyclicSamples_period_end _).symm
  let K := A.knot ∘ e
  let P := polygon (by omega : 3 ≤ n) (A.γ ∘ u)
  refine ⟨e,pos,ambientRelated_symm ?_⟩
  let κ : ℝ≥0 := ⟨1/2,by norm_num⟩
  apply ambientRelated_of_relative_displacement K P (A.emb.injective.comp e.injective)
    (k := κ) (by change (1/2:ℝ) < 1; norm_num)
  have eval (x : AddCircle (1:ℝ)) :
      ∃ s ∈ Icc (0:ℝ) 1, K x = A.γ (g s) ∧ P x = Q s ∧ g s ∈ Icc (0:ℝ) 1 := by
    let s := (AddCircle.equivIco (1:ℝ) 0 x).val
    have hs : s ∈ Ico (0:ℝ) 1 := by simpa [s] using (AddCircle.equivIco (1:ℝ) 0 x).property
    have hs' := Ico_subset_Icc_self hs
    have gs : g s ∈ Ico (0:ℝ) 1 :=
      ⟨by rw [← g0]; exact mg.monotoneOn (left_mem_Icc.mpr zero_le_one) hs' hs.1,
        by rw [← g1]; exact mg hs' (right_mem_Icc.mpr zero_le_one) hs.2⟩
    refine ⟨s,hs',?_,rfl,Ico_subset_Icc_self gs⟩
    change A.knot (e x) = _
    have eq : (s : AddCircle (1:ℝ)) = x := AddCircle.coe_equivIco
    rw [← eq,ee s hs]
    exact AddCircle.liftIco_zero_coe_apply gs
  intro x y
  obtain ⟨s,hs,kx,px,gs⟩ := eval x
  obtain ⟨t,ht,ky,py,gt⟩ := eval y
  rw [kx,ky,px,py]
  change ‖F s-F t‖ ≤ (1/2:ℝ)*‖A.γ (g s)-A.γ (g t)‖
  apply (wrap_error F g g0 g1 mg loop err (by positivity) s hs t ht).trans
  unfold η
  linarith [low _ gs _ gt,norm_nonneg (A.γ (g s)-A.γ (g t))]
#print axioms Source.fine
end
end KnotRemanence.Matched

end
