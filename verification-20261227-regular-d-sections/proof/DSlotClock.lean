import DSlotTrace

/-! Invert the unsigned mass clock towards a more distant endpoint. The two
signs record the orientation of the omitted coordinate and the choice of side. -/
noncomputable section
open Set PaperI PaperI.ShellAssembly PaperI.OriginalPiecePacking

namespace PaperII.DChart
variable {X : Type} [MeasurableSpace X] {M : ℝ} (arc : Arc X M) (x : X)

private theorem oriented_time (g : ℝ → ℝ) (z : ℝ) (hz : z ∈ Ioo (arc.a x) (arc.b x))
    (hg : ∀ s ∈ Ioo (arc.a x) (arc.b x), HasDerivAt g (arc.v (x,s)) s) :
    ∃ ε : ℝ, ε*ε = 1 ∧ ∀ s ∈ Ioo (arc.a x) (arc.b x),
      g s - g z = ε * (time arc x s - time arc x z) := by
  let J := Ioo (arc.a x) (arc.b x)
  have hsign : ∃ ε : ℝ, ε*ε = 1 ∧ ∀ s ∈ J, ε*|arc.v (x,s)| = arc.v (x,s) := by
    rcases (RegularIntrinsicPrimitive.signed_primitive _ (arc.cont x) (arc.nz x)
      (arc.bound x)).2.2.2.1 with ⟨h,_⟩|⟨h,_⟩
    · exact ⟨1,one_mul _,fun s hs => by rw [one_mul,abs_of_pos (h s hs)]⟩
    · exact ⟨-1,by norm_num,fun s hs => by rw [neg_one_mul,abs_of_neg (h s hs),neg_neg]⟩
  obtain ⟨ε,hε,hs⟩ := hsign
  let u := fun s => g s - g z
  let v := fun s => ε * (time arc x s - time arc x z)
  have hu (s : ℝ) (h : s ∈ J) : HasDerivAt u (arc.v (x,s)) s := (hg s h).sub_const _
  have hv (s : ℝ) (h : s ∈ J) : HasDerivAt v (arc.v (x,s)) s := by
    rw [← hs s h]
    exact ((time_deriv arc x h).sub_const _).const_mul _
  have he : EqOn u v J :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      (fun s h => (hu s h).differentiableAt.differentiableWithinAt)
      (fun s h => (hv s h).differentiableAt.differentiableWithinAt)
      (fun s h => (hu s h).deriv.trans (hv s h).deriv.symm) hz (by simp [u,v])
  exact ⟨ε,hε,fun _ h => he h⟩

private theorem closed_side {a b z H : ℝ} (hz : z ∈ Icc a b) (he : b - a = H) :
    ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ y ∈ Icc 0 (H/2), z + d*y ∈ Icc a b := by
  rcases le_total z ((a+b)/2) with h|h
  · refine ⟨1,Or.inl rfl,?_⟩
    intro y hy
    rw [one_mul]
    exact ⟨by linarith [hz.1,hy.1],by linarith [hy.2]⟩
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro y hy
    rw [neg_one_mul]
    exact ⟨by linarith [hy.2],by linarith [hz.2,hy.1]⟩

theorem signed_half_slot (g : ℝ → ℝ) {a b z H : ℝ}
    (hg : ∀ s ∈ Ioo (arc.a x) (arc.b x), HasDerivAt g (arc.v (x,s)) s)
    (hz : z ∈ Icc a b) (hi : Icc a b ⊆ Ioo (arc.a x) (arc.b x)) (hh : arc.mass x a b = H) :
    ∃ (σ : ℝ) (ψ : ℝ → ℝ), σ*σ = 1 ∧ ψ 0 = z ∧
      (StrictMonoOn ψ (Icc 0 (H/2)) ∨ StrictAntiOn ψ (Icc 0 (H/2))) ∧
      ∀ y ∈ Icc 0 (H/2), ψ y ∈ Icc a b ∧ g (ψ y) - g z = σ*y := by
  let T := time arc x
  have hab : a ≤ b := hz.1.trans hz.2
  have hs := hi.trans Ioo_subset_Icc_self
  have hm : MonotoneOn T (Icc a b) := (time_mono arc x).mono hs
  have hc : ContinuousOn T (Icc a b) :=
    fun _ h => (time_deriv arc x (hi h)).continuousAt.continuousWithinAt
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have htz : T z ∈ Icc (T a) (T b) := ⟨hm ha hz hz.1,hm hz hb hz.2⟩
  have ht : T b - T a = H := (time_span arc x (hs ha) (hs hb) hab).trans hh
  obtain ⟨d,hd,hside⟩ := closed_side htz ht
  obtain ⟨ε,hε,he⟩ := oriented_time arc x g z (hi hz) hg
  have choose_at (y : ℝ) :
      ∃ s ∈ Icc a b, (y = 0 → s = z) ∧ (y ∈ Icc 0 (H/2) → T s = T z + d*y) := by
    by_cases hy : y = 0
    · subst y
      exact ⟨z,hz,fun _ => rfl,fun _ => by rw [mul_zero,add_zero]⟩
    by_cases h : y ∈ Icc 0 (H/2)
    · obtain ⟨s,hs',hs''⟩ := intermediate_value_Icc hab hc (hside y h)
      exact ⟨s,hs',fun h' => (hy h').elim,fun _ => hs''⟩
    exact ⟨z,hz,fun _ => rfl,fun h' => (h h').elim⟩
  choose ψ hψ hψ0 hT using choose_at
  refine ⟨ε*d,ψ,?_,hψ0 0 rfl,?_,?_⟩
  · rcases hd with rfl|rfl <;> simpa using hε
  · rcases hd with rfl|rfl
    · left
      intro u hu v hv huv
      apply hm.reflect_lt (hψ u) (hψ v)
      rw [hT u hu,hT v hv,one_mul,one_mul]
      exact add_lt_add_left huv _
    · right
      intro u hu v hv huv
      apply hm.reflect_lt (hψ v) (hψ u)
      rw [hT v hv,hT u hu,neg_one_mul,neg_one_mul]
      exact add_lt_add_left (neg_lt_neg huv) _
  · intro y hy
    refine ⟨hψ y,(he _ (hi (hψ y))).trans ?_⟩
    change ε * (T (ψ y) - T z) = _
    rw [hT y hy, add_sub_cancel_left, mul_assoc]

#print axioms signed_half_slot
end PaperII.DChart
