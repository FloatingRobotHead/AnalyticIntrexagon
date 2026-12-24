module

public import Compression
public import Mathlib.Order.Monotone.Union

@[expose] public section
namespace KnotRemanence.Matched
open Set Filter Topology Function Oriented
open scoped NNReal
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
theorem clockOn (g : ℝ → ℝ) (hc : ContinuousOn g (Icc 0 1)) (hm : StrictMonoOn g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 1) :
    ∃ e : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ), PositiveClock e ∧
      ∀ x : ℝ, x ∈ Ico 0 1 → e (x : AddCircle (1:ℝ)) = (g x : AddCircle (1:ℝ)) := by
  let A := AddCircle (1:ℝ)
  let f : A → A := AddCircle.liftIco 1 0 (fun t => (g t : A))
  have eval (x : ℝ) (hx : x ∈ Ico 0 1) : f (x : A) = (g x : A) :=
    AddCircle.liftIco_zero_coe_apply hx
  have c : Continuous f := AddCircle.liftIco_zero_continuous (by rw [h0,h1]; exact (AddCircle.coe_period (1:ℝ)).symm)
    ((AddCircle.continuous_mk' (1:ℝ)).comp_continuousOn hc)
  have mem {x : ℝ} (hx : x ∈ Ico 0 1) : g x ∈ Ico 0 1 :=
    ⟨by rw [← h0]; exact hm.monotoneOn (left_mem_Icc.mpr zero_le_one) (Ico_subset_Icc_self hx) hx.1,by rw [← h1]; exact hm (Ico_subset_Icc_self hx) (right_mem_Icc.mpr zero_le_one) hx.2⟩
  have inj : Function.Injective f := by
    intro x y he
    let a := AddCircle.equivIco (1:ℝ) 0 x
    let b := AddCircle.equivIco (1:ℝ) 0 y
    have ha : a.val ∈ Ico 0 1 := by simpa using a.property
    have hb : b.val ∈ Ico 0 1 := by simpa using b.property
    have ea : (a.val : A) = x := AddCircle.coe_equivIco
    have eb : (b.val : A) = y := AddCircle.coe_equivIco
    rw [← ea,← eb,eval _ ha,eval _ hb] at he
    have eq := hm.injOn (Ico_subset_Icc_self ha) (Ico_subset_Icc_self hb) ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (a := 0) (by simpa using mem ha) (by simpa using mem hb)).mp he)
    exact ea.symm.trans ((congrArg (fun t : ℝ => (t : A)) eq).trans eb)
  have sur : Function.Surjective f := by
    intro y
    let a := AddCircle.equivIco (1:ℝ) 0 y
    have ha : a.val ∈ Ico 0 1 := by simpa using a.property
    have has : a.val ∈ Icc (g 0) (g 1) := by rw [h0,h1]; exact Ico_subset_Icc_self ha
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc has
    have ht' : t < 1 := (hm.lt_iff_lt ht (right_mem_Icc.mpr zero_le_one)).mp (by rw [eq,h1]; exact ha.2)
    exact ⟨(t : A), (eval _ ⟨ht.1,ht'⟩).trans ((congrArg (fun x : ℝ => (x : A)) eq).trans AddCircle.coe_equivIco)⟩
  let e := c.isClosedEmbedding inj |>.isEmbedding.toHomeomorphOfSurjective sur
  refine ⟨e,?_,eval⟩
  let lift := fun t : ℝ => (⌊t⌋ : ℝ) + g (Int.fract t)
  have fr (t : ℝ) : Int.fract t ∈ Ico 0 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  refine ⟨lift,?_,?_,?_⟩
  · intro a b hab
    by_cases eq : ⌊a⌋ = ⌊b⌋
    · have lt : Int.fract a < Int.fract b := by
        rw [← Int.self_sub_floor,← Int.self_sub_floor,eq]
        linarith
      simp only [lift,eq,add_lt_add_iff_left]
      exact hm (Ico_subset_Icc_self (fr a)) (Ico_subset_Icc_self (fr b)) lt
    · have le : ⌊a⌋ + 1 ≤ ⌊b⌋ := by have := Int.floor_mono hab.le; omega
      have lr : (⌊a⌋ : ℝ) + 1 ≤ ⌊b⌋ := by exact_mod_cast le
      dsimp [lift]
      linarith [(mem (fr a)).2,(mem (fr b)).1]
  · intro t
    simp [lift,Int.floor_add_one,Int.fract_add_one]
    ring
  · intro t
    change f (t : A) = (lift t : A)
    rw [← AddCircle.coe_fract t,eval _ (fr t)]
    have hz : (((⌊t⌋ : ℤ) : ℝ) : AddCircle (1:ℝ)) = 0 := by
      have h := AddCircle.coe_zsmul (p := (1:ℝ)) (n := ⌊t⌋) (x := (1:ℝ))
      simp
    simp [lift,hz]

theorem gridClock (p : ℕ → ℝ) (h : ℝ) (hh : 0 < h) (n : ℕ)
    (step : ∀ k < n, p k < p (k+1)) :
    ContinuousOn (gridPolyline p h) (Icc 0 ((n:ℝ)*h)) ∧
    StrictMonoOn (gridPolyline p h) (Icc 0 ((n:ℝ)*h)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Icc_self]
    exact ⟨continuousOn_singleton _ _,fun x hx y hy lt => by simp at hx hy; linarith⟩
  | succ n ih =>
    obtain ⟨co,mo⟩ := ih (fun k hk => step k (by omega))
    have hb : 0 ≤ (n:ℝ)*h := by positivity
    have he : (n:ℝ)*h ≤ ((n+1:ℕ):ℝ)*h := by push_cast; linarith
    let I := Icc ((n:ℝ)*h) ((n+1:ℕ)*h)
    have eq (x : ℝ) (hx : x ∈ I) : gridPolyline p h x =
        ((x-(n:ℝ)*h)/h)*(p (n+1) - p n) + p n := by
      rw [gridPolyline_on_cell p hh n hx,AffineMap.lineMap_apply_module',smul_eq_mul]
    have co' : ContinuousOn (gridPolyline p h) I :=
      (show Continuous (fun x : ℝ => ((x-(n:ℝ)*h)/h)*(p (n+1) - p n) + p n) by
        fun_prop).continuousOn.congr eq
    have mo' : StrictMonoOn (gridPolyline p h) I := by
      intro x hx y hy lt
      rw [eq _ hx,eq _ hy]
      exact add_lt_add_left (mul_lt_mul_of_pos_right
        (div_lt_div_of_pos_right (sub_lt_sub_right lt _) hh) (sub_pos.mpr (step n (by omega)))) _
    rw [← Icc_union_Icc_eq_Icc hb he]
    exact ⟨co.union_of_isClosed co' isClosed_Icc isClosed_Icc,
      mo.union mo' (isGreatest_Icc hb) (isLeast_Icc he)⟩

theorem grid_error (f : ℝ → Point3) (g : ℝ → ℝ) (h : ℝ) (hh : 0 < h) (n : ℕ) (C : ℝ)
    (mono : StrictMonoOn g (Icc 0 ((n:ℝ)*h)))
    (hcell : ∀ k < n, ∀ s ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h),
      ∀ t ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h), ‖f t-f s‖ ≤ C*|g t-g s|) :
    ∀ s ∈ Icc 0 ((n:ℝ)*h), ∀ t ∈ Icc 0 ((n:ℝ)*h), ‖f t-f s‖ ≤ C*|g t-g s| := by
  induction n with
  | zero =>
    intro s hs t ht
    have h₀ : s = 0 := by simpa using hs
    have h₁ : t = 0 := by simpa using ht
    simp [h₀,h₁]
  | succ n ih =>
    let b := (n:ℝ)*h
    have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hbn : b ≤ ((n+1:ℕ):ℝ)*h := by push_cast; nlinarith
    have hsub (k : ℕ) (hk : k < n) := hcell k (by omega)
    have hpiece := ih (mono.mono (Icc_subset_Icc_right hbn)) hsub
    have forward (s t : ℝ) (hs : s ∈ Icc 0 (((n+1:ℕ):ℝ)*h))
        (ht : t ∈ Icc 0 (((n+1:ℕ):ℝ)*h)) (he : s ≤ t) :
        ‖f t-f s‖ ≤ C*|g t-g s| := by
      by_cases ht' : t ≤ b
      · exact hpiece s ⟨hs.1,he.trans ht'⟩ t ⟨ht.1,ht'⟩
      by_cases hs' : b ≤ s
      · exact hcell n (by omega) s ⟨hs',hs.2⟩ t ⟨hs'.trans he,ht.2⟩
      have hs₀ := le_of_not_ge hs'
      have ht₀ := le_of_not_ge ht'
      have h₁ := hpiece s ⟨hs.1,hs₀⟩ b ⟨hb,le_rfl⟩
      have h₂ := hcell n (by omega) b ⟨le_rfl,hbn⟩ t ⟨ht₀,ht.2⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (mono.monotoneOn hs ⟨hb,hbn⟩ hs₀))] at h₁
      rw [abs_of_nonneg (sub_nonneg.mpr (mono.monotoneOn ⟨hb,hbn⟩ ht ht₀))] at h₂
      rw [abs_of_nonneg (sub_nonneg.mpr (mono.monotoneOn hs ht he))]
      have heq : f t-f s = (f t-f b)+(f b-f s) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith)
    intro s hs t ht
    rcases le_total s t with h | h
    · exact forward s t hs ht h
    · simpa only [norm_sub_rev (f s) (f t),abs_sub_comm (g s) (g t)] using forward t s ht hs h

theorem wrap_error {L : ℝ} (f : ℝ → Point3) (g : ℝ → ℝ) (g0 : g 0 = 0) (g1 : g L = L) (mono : StrictMonoOn g (Icc 0 L)) (hf : f 0 = f L) {C : ℝ}
    (h : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, ‖f t-f s‖ ≤ C*|g t-g s|) (hC : 0 ≤ C)
    (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 L) :
    ‖f s-f t‖ ≤ C * shortParameterDistance L (g s) (g t) := by
  have hL : 0 ≤ L := hs.1.trans hs.2
  have forward (s t : ℝ) (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hle : s ≤ t) :
      ‖f s-f t‖ ≤ C*shortParameterDistance L (g s) (g t) := by
    unfold shortParameterDistance
    rw [abs_of_nonpos (sub_nonpos.mpr (mono.monotoneOn hs ht hle)),neg_sub,mul_min_of_nonneg _ _ hC]
    apply le_min
    · simpa only [abs_of_nonneg (sub_nonneg.mpr (mono.monotoneOn hs ht hle)),norm_sub_rev (f t) (f s)] using h s hs t ht
    · have h₀ := h 0 ⟨le_rfl,hL⟩ s hs
      have h₁ := h t ht L ⟨hL,le_rfl⟩
      rw [g0,sub_zero,abs_of_nonneg (show 0 ≤ g s by rw [← g0]; exact mono.monotoneOn ⟨le_rfl,hL⟩ hs hs.1)] at h₀
      rw [abs_of_nonneg (sub_nonneg.mpr (mono.monotoneOn ht ⟨hL,le_rfl⟩ ht.2)),g1,← hf] at h₁
      have he : f s-f t = (f s-f 0)+(f 0-f t) := by abel
      rw [he]
      exact (norm_add_le _ _).trans (by linarith)
  rcases le_total s t with he | he
  · exact forward s t hs ht he
  · simpa only [shortParameterDistance,abs_sub_comm (g t) (g s),norm_sub_rev (f t) (f s)] using
      forward t s ht hs he


end
end KnotRemanence.Matched

end
