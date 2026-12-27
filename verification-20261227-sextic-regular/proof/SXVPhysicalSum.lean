import SXVSum

/-! II1285–1301 and II1407. The positive and complex sums use exactly the same
original indices on every coarse physical shape. Inactive shapes contribute
zero even when the catalogue itself is nonempty. -/
noncomputable section
open PaperI PaperII.Anchors MeasureTheory
open scoped Classical ENNReal
namespace PaperII.SVChart

variable (L θ : ℝ) (hL : 0 < L) (N : CoarseOrientationFamily L θ hL)
  (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)

def physicalSum (ρ lam : ℝ) (hlam : 0 < lam) (K : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (e : ∀ d : CoarseShapeIndex L hL, CoefficientSpace 6 →
      ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX) → Prop)
    (F : CoefficientSpace 6) : ℂ :=
  ∑ d : CoarseShapeIndex L hL, ∑ j : ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX),
    if e d F j then coarseIndexIntegral 25 26 (by norm_num) (by norm_num)
      L θ hL N γ hγ X hX ρ 1 lam hlam K a F ⟨d,j.val⟩ else 0

def positiveSum (ρ : ℝ) (a : PhysicalSpace → ℂ) (C : ℝ)
    (e : ∀ d : CoarseShapeIndex L hL, CoefficientSpace 6 →
      ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX) → Prop)
    (F : CoefficientSpace 6) : ℝ :=
  ∑ d : CoarseShapeIndex L hL, ∑ j : ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX),
    if e d F j then coarseIndexMassWeight C a 25 26 (by norm_num) (by norm_num)
      L θ hL γ ρ ⟨d,j.val⟩ * |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det| else 0

theorem physical_sum (ρ lam : ℝ) (hlam : 0 < lam) (K : Set PhysicalSpace)
    (a : PhysicalSpace → ℂ) (R T C p : ℝ) (hp : 1 < p) (hC : 1 ≤ C)
    (ha : SmoothCompactAmplitude a)
    (hcov : ∀ F ∈ coefficientAnnulus 6 R, ∀ x ∈ K, CoarseGreedyBumpCover 25 26
      (by norm_num) (by norm_num) L θ hL N γ hγ X hX ρ 1 lam hlam F x)
    (cost : CoarseShapeIndex L hL → ℝ) (hc : ∀ d, 0 ≤ cost d)
    (e : ∀ d : CoarseShapeIndex L hL, CoefficientSpace 6 →
      ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX) → Prop)
    (he : ∀ d Y j, e d Y j → CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam Y T ⟨d,j.val⟩)
    (hd : ∀ d, Dominated (fun j => |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det|)
      (e d) (coefficientAnnulus 6 R) p (cost d)) :
    let b := coarseIndexMassWeight C a 25 26 (by norm_num) (by norm_num) L θ hL γ ρ
    let active := fun d : CoarseShapeIndex L hL =>
      ∃ F ∈ coefficientAnnulus 6 R, ∃ j : ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX),
        CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam F T ⟨d,j.val⟩
    let rhs := ENNReal.ofReal (∑ d : CoarseShapeIndex L hL, if active d then
      (cost d * coarseIncidenceMass L θ hL N γ hγ X hX 6 p b d)^(p⁻¹) else 0)
    eLpNorm (positiveSum L θ hL N γ hγ X hX ρ a C e) (ENNReal.ofReal p)
      ((coefficientMeasure 6).restrict (coefficientAnnulus 6 R)) ≤ rhs ∧
    eLpNorm (physicalSum L θ hL N γ hγ X hX ρ lam hlam K a e) (ENNReal.ofReal p)
      ((coefficientMeasure 6).restrict (coefficientAnnulus 6 R)) ≤ rhs := by
  intro b active rhs
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb : ∀ j, 0 ≤ b j :=
    coarseIndexMassWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ (zero_le_one.trans hC)
  let J (d : CoarseShapeIndex L hL) := fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX
  let g (d : CoarseShapeIndex L hL) (F : CoefficientSpace 6) :=
    ∑ j : ↥(J d), if e d F j then b ⟨d,j.val⟩ * |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det| else 0
  let W (d : CoarseShapeIndex L hL) :=
    if active d then cost d * coarseIncidenceMass L θ hL N γ hγ X hX 6 p b d else 0
  have hg (d F) : 0 ≤ g d F := by
    apply Finset.sum_nonneg
    intro j _
    split
    · exact mul_nonneg (hb _) (abs_nonneg _)
    · exact le_rfl
  have hW (d) : 0 ≤ W d := by
    unfold W
    split
    · exact mul_nonneg (hc d) (coarseIncidenceMass_nonneg _ _ _ _ _ _ _ _ p b hb d)
    · exact le_rfl
  have hpos : eLpNorm (positiveSum L θ hL N γ hγ X hX ρ a C e) (ENNReal.ofReal p)
      ((coefficientMeasure 6).restrict (coefficientAnnulus 6 R)) ≤ rhs := by
    refine (sum_majorants hp (coefficientAnnulus 6 R) g hg W ?_ hW).trans_eq ?_
    · intro d
      by_cases hact : active d
      · have hm : coarseIncidenceMass L θ hL N γ hγ X hX 6 p b d =
            ∑ j : ↥(J d), b ⟨d,j.val⟩^p * |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det|^(p-(chi 6:ℝ)) :=
          ((J d).sum_coe_sort (fun j => b ⟨d,j⟩^p *
            |(coarseIndexFrame L θ hL ⟨d,j⟩).val.det|^(p-(chi 6:ℝ)))).symm
        unfold W
        rw [if_pos hact,hm]
        exact hd d (fun j => b ⟨d,j.val⟩) (fun j => hb _)
      · refine ⟨fun _ => 0,measurable_const,?_,by simp⟩
        intro F hF
        have hnone (j : ↥(J d)) : ¬ e d F j := fun hj => hact ⟨F,hF,j,he d F j hj⟩
        simp [g,hnone,ENNReal.zero_rpow_of_pos hp0]
    · apply congrArg ENNReal.ofReal
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold W
      split <;> simp [*,Real.zero_rpow (inv_pos.mpr hp0).ne']
  refine ⟨hpos, le_trans (eLpNorm_mono_ae_real ?_) hpos⟩
  refine (ae_restrict_mem (measurableSet_coefficientAnnulus 6 R)).mono ?_
  intro F hF
  unfold physicalSum positiveSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  by_cases hj : e d F j
  · rw [if_pos hj,if_pos hj,mul_comm]
    exact coarseIndexMassWeight_dominates C hC a ha 25 26 (by norm_num) (by norm_num)
      L θ hL N γ hγ X hX ρ 1 lam hlam K F (hcov F hF) ⟨d,j.val⟩
  · rw [if_neg hj,if_neg hj,norm_zero]

#print axioms positiveSum
#print axioms physicalSum
#print axioms physical_sum
end PaperII.SVChart
