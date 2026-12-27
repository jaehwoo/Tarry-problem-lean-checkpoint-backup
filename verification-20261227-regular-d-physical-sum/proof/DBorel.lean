import DFamily

/-! II796–801. At each label the assigned regular d predicate is Borel
on the entire coefficient space. Its mode already imposes the fifth
singular-value test through the domain of the universal allocation. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical ENNReal
namespace PaperII.DChart

variable {r N : ℕ} {K M U L : ℝ} {G : ∀ b : Five 4, Family b K M r N U}

theorem branch_high {A : Universal G L} {ℓ : Fin 3 → ℝ} {z : Gp} {Y : CoefficientSpace 4}
    (h : dBranch A ℓ z Y) :
    L⁻¹ ≤ augmentedOrbitSingularValues 4
      (augmentedPullback (FollowLabel.diagonalState ℓ Y) z) 4 := by
  obtain ⟨b,_,hb⟩ := h
  have ht := (A.legal _ _ hb).1.2.2
  simpa only [input,current,state,LinearEquiv.symm_apply_apply] using ht

theorem branch_measurable (A : Universal G L) (ℓ : Fin 3 → ℝ) (z : Gp) :
    MeasurableSet {Y | dBranch A ℓ z Y} := by
  have hc : Continuous (fun Y : CoefficientSpace 4 =>
      augmentedStateCoordinates 4 (FollowLabel.diagonalState ℓ Y)) := by
    refine continuous_pi ?_
    rintro (i|i|i)
    · exact (continuous_apply i).comp
        (affineCoefficientMap 4 0 (Matrix.diagonal ℓ)).continuous_of_finiteDimensional
    · exact (continuous_const : Continuous (fun _ : CoefficientSpace 4 => (0:ℝ)))
    · exact (continuous_const : Continuous (fun _ : CoefficientSpace 4 => Matrix.diagonal ℓ i.1 i.2))
  have hm : Measurable (fun Y : CoefficientSpace 4 => input (FollowLabel.diagonalState ℓ Y) z) :=
    hc.measurable.prodMk measurable_const
  unfold dBranch
  rw [Set.setOf_exists]
  refine MeasurableSet.iUnion fun b => ?_
  by_cases h : b.1.index = 3
  · simp only [h,true_and]
    exact (A.meas (.inr b)).preimage hm
  · simp [h]

theorem allocation_measurable {p U V Z η : ℝ} {T : Parameters 4} {m r a b v l E s : ℕ}
    {τ β : ℝ} {D : MainAssemblyDecember.Family 4 p U V Z}
    {K : Set PhysicalSpace} {hK : IsCompact K} {C W B R : ℝ} {hR : 2 ≤ R}
    {e : Rule D K hK R hR}
    (he : PhysicalAllocation T m r a b v l E s τ β η D K hK C W B R hR e) :
    ∀ d j, MeasurableSet {Y | e d Y j} := by
  intro d j
  obtain ⟨F,A,q,g,H,_,_,_,_,_,_,_,heq⟩ := (he d).1
  let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
  have hhigh (Y : CoefficientSpace 4) := and_iff_right_of_imp
    (fun h : dBranch A (ℓ (q j)) (g j) Y => branch_high h)
  simp_rw [fun Y => (heq Y j).trans (and_congr_right' (hhigh Y))]
  rw [Set.setOf_and]
  exact (measurableSet_coarseLowLinearSelected _ _ _ _ _ _ _ _ _ _ _ _ _ _).inter
    (branch_measurable A _ _)

#print axioms branch_high
#print axioms branch_measurable
#print axioms allocation_measurable
end PaperII.DChart
