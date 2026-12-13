import PaperILean.Nov18CollarPrepared

/-! Coordinate and coefficient normalization preserve the scalar budget of the
actual good point. The fixed rounded seed is the tag used for the graph map. -/
noncomputable section
namespace PaperI.CollarScalar
open CommonNullAssignment CollarNet WideRibbon Preparation ParabolicCollar Filter Set
open scoped ContDiff Topology

theorem parameterLoss_le_power {N p b : ℕ} {P L len width : ℝ}
    (hP : 2≤P) (hl : 0<len) (hw : 0<width)
    (hLong : L≤P^p*len) (hWidth : (P^b)⁻¹≤width) :
    parameterLoss N L len width ≤ P^(p*N+b*N) := by
  have hP₁ : 1 ≤ P := by linarith
  have hB : width⁻¹ ≤ P^b := by
    have h := inv_anti₀ (inv_pos.mpr (pow_pos (by linarith : 0 < P) b)) hWidth
    simpa using h
  unfold parameterLoss
  rw [pow_add,pow_mul,pow_mul]
  exact mul_le_mul
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
      (max_le (one_le_pow₀ hP₁) ((div_le_iff₀ hl).mpr hLong)) _)
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
      (max_le (one_le_pow₀ hP₁) hB) _) (by positivity) (by positivity)

private theorem axis_shift {g : CollarPlane→ℝ} {q : CollarPlane} {n : ℕ}
    (v : Fin n → Bool) (c : ℝ) (hf : ContDiffAt ℝ n g q) (hc : n ≠ 0 ∨ c=0) :
    axisJet (fun x => g (q+x)-c) n v =
      mixedJet g (horizontalCount v) (verticalCount v) q := by
  let a := horizontalCount v
  let b := verticalCount v
  have hn : n=a+b := (axisCounts_total v).symm
  have h : ContDiffAt ℝ n g (q+0) := by simpa using hf
  let ft := fun x : CollarPlane => g (q+x)
  let C := fun _ : CollarPlane => -c
  have hft : ContDiffAt ℝ n ft 0 := h.comp 0 (contDiffAt_const.add contDiffAt_id)
  have hsum : (fun x => g (q+x)-c)=ft+C := by funext x; simp [ft,C,sub_eq_add_neg]
  have hc' : iteratedFDeriv ℝ n C 0=0 := by
    rcases hc with hc | rfl
    · exact congrFun (iteratedFDeriv_const_of_ne hc (-c)) 0
    · simp [C,iteratedFDeriv_zero_fun]
  have hEq : axisJet (fun x => g (q+x)-c) n v=axisJet ft n v := by
    rw [hsum]
    unfold axisJet
    change iteratedFDeriv ℝ n (fun x => ft x+C x) 0 _ = _
    rw [iteratedFDeriv_add_apply' hft (show ContDiffAt ℝ n C 0 from contDiffAt_const),hc',add_zero]
  rw [hEq,axisJet_eq_mixedJet_of_counts hn hft v rfl rfl]
  have hg : ContDiffAt ℝ (a+b : ℕ) g q := hn ▸ hf
  have ht : ContDiffAt ℝ (a+b : ℕ) ft 0 := hn ▸ hft
  rw [mixedJet_eq_axisTensor ft a b 0 ht,mixedJet_eq_axisTensor g a b q hg]
  dsimp only [ft]
  rw [iteratedFDeriv_comp_add_left,add_zero]

theorem centered_bounded_axes {N : ℕ} {g : CollarPlane→ℝ} {q : CollarPlane}
    {L A : ℝ} (hf : ContDiffAt ℝ N g q)
    (hb : ∀ i j, i+j≤N → |mixedJet g i j q| * L^i ≤ A) :
    boundedWidth N (fun x => g (q+x)) L A := by
  intro n hn v
  have h := axis_shift v 0 (hf.of_le (coe_order_le hn)) (Or.inr rfl)
  simp only [sub_zero] at h
  rw [h]
  exact hb _ _ ((axisCounts_total v).trans_le hn)

theorem centered_critical_axes {N : ℕ} {g : CollarPlane→ℝ} {q : CollarPlane}
    {L A : ℝ} (c : ℝ) (hf : ContDiffAt ℝ N g q)
    (hp : ∀ i, 0 < i → i≤N → |mixedJet g i 0 q| * L^(i-1) ≤ A)
    (hm : ∀ i j, i+(j+1)≤N → |mixedJet g i (j+1) q| * L^i ≤ A) :
    criticalWidth N (fun x => g (q+x)-c) L A := by
  intro n hn hpos v
  rw [axis_shift v c (hf.of_le (coe_order_le hn)) (Or.inl (by omega))]
  have hc := axisCounts_total v
  by_cases hpure : ∀ t, v t=false
  · have he : v=fun _ => false := funext hpure
    have hz : verticalCount v=0 := by rw [he]; simp [verticalCount]
    have hh : horizontalCount v=n := by omega
    rw [if_pos hpure,hh,hz]
    exact hp n (by omega) hn
  · obtain ⟨t,ht⟩ := not_forall.mp hpure
    have ht' : v t=true := by cases h : v t <;> simp_all
    have hv : 0 < verticalCount v :=
      Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht'⟩⟩
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
    rw [if_neg hpure,hj]
    exact hm _ _ (by omega)

end PaperI.CollarScalar
