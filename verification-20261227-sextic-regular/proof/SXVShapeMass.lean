import SXVHeight
import PaidPhysical

/-! II1285–1301 and II1407. On a bounded support class the physical weights need only be
bounded by a fixed constant. Apply the unit-weight estimate after rescaling
and restore the original weights. This uses no smallness assumption on c₀. -/
noncomputable section
open PaperI PaperI.MainAssemblyDecember PaperII.LowDegrees MeasureTheory
open scoped Classical
namespace PaperII.SVChart

theorem shape_mass {p C Cnet A θ ρ₀ : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hnet : 0 ≤ Cnet) (hA : 0 ≤ A) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hρ₀ : 0 ≤ ρ₀) (K : Set PhysicalSpace) (hK : IsCompact K) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (a : PhysicalSpace → ℂ), SmoothCompactAmplitude a →
      tsupport a ⊆ K → (∀ x, ‖a x‖ ≤ A) →
      ∀ (L : ℝ) (hL : 0 < L) (N : CoarseOrientationFamily L θ hL)
        (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ ρ₀ →
      ∀ (X : Set PhysicalSpace) (hX : Bornology.IsBounded X) (d : CoarseShapeIndex L hL),
      FineShapeOrientationData Cnet L 1 θ d.val hL (N d) →
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos hθ) hρ
      let b := coarseIndexMassWeight C a 25 26 (by norm_num) (by norm_num) L θ hL γ ρ
      coarseIncidenceMass L θ hL N γ hγ X hX 6 p b d ≤
        W * (d.val 0)^(p-(chi 6:ℝ)-3) * (d.val 1)^(p-(chi 6:ℝ)-1) * (d.val 2)^(p-(chi 6:ℝ)+1) := by
  let Z := 1 + C*A*26^3*volume.real physicalUnitBall*ρ₀^3
  have hZ : 0 < Z := by unfold Z; positivity
  have hCZ := div_nonneg hC hZ.le
  let B := weightedMassClassConstant Cnet (C/Z) A K 1 26 6 p / θ^9
  have hB : 0 ≤ B := div_nonneg
    (weightedMassClassConstant_nonneg _ _ _ K hnet hCZ hA 1 26 one_pos (by norm_num) 6 p)
    (pow_nonneg hθ.le _)
  refine ⟨Z^p * B, by positivity, ?_⟩
  intro a ha haK haA L hL N ρ hρ hρ' X hX d hN γ hγ b
  let b' := coarseIndexMassWeight (C/Z) a 25 26 (by norm_num) (by norm_num) L θ hL γ ρ
  have hb' : ∀ j, 0 ≤ b' j := coarseIndexMassWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ hCZ
  have hscale (j) : b j = Z * b' j := by
    dsimp only [b,b',coarseIndexMassWeight,affineMassWeight]
    rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel₀ _ hZ.ne']
  have hbound (j) : b' j ≤ 1 := by
    apply le_of_mul_le_mul_left _ hZ
    rw [← hscale, mul_one]
    have he : b j ≤ C*A*26^3*volume.real physicalUnitBall*ρ^3 :=
      affineMassWeight_le_volume C hC a A haA
        (fixedPhysicalBump 25 26 (by norm_num) (by norm_num))
        (fun u => ⟨fixedPhysicalBump_nonneg _ _ _ _ u, fixedPhysicalBump_le_one _ _ _ _ u⟩)
        26 (by norm_num) (fixedPhysicalBump_tsupport_subset _ _ _ _) _ ρ hρ _
    exact he.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρ' 3)
      (by positivity)).trans (le_add_of_nonneg_left zero_le_one))
  have heq : coarseIncidenceMass L θ hL N γ hγ X hX 6 p b d =
      Z^p * coarseIncidenceMass L θ hL N γ hγ X hX 6 p b' d := by
    unfold coarseIncidenceMass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hscale, Real.mul_rpow hZ.le (hb' _), mul_assoc]
  have hm : coarseIncidenceMass L θ hL N γ hγ X hX 6 p b' d ≤
      (weightedMassBoundConstant Cnet (C/Z) a 1 26 6 p / θ^9) *
        (d.val 0)^(p-(chi 6:ℝ)-3) * (d.val 1)^(p-(chi 6:ℝ)-1) * (d.val 2)^(p-(chi 6:ℝ)+1) :=
    coarseWeightedMass_le 6 p (C/Z) Cnet hp hCZ hnet a ha 25 26 (by norm_num) (by norm_num)
      L θ hL N 1 ρ one_pos hθ hθ1 hρ X hX d hN (fun j => hbound ⟨d,j⟩)
  have hd (i) := ((coarseDyadicShapes_admissible L hL d.val d.property).2.2 i).1
  rw [heq, mul_assoc (Z^p), mul_assoc (Z^p), mul_assoc (Z^p)]
  refine mul_le_mul_of_nonneg_left (hm.trans ?_) (Real.rpow_nonneg hZ.le _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hd 2).le _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hd 1).le _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hd 0).le _)
  exact div_le_div_of_nonneg_right
    (weightedMassBoundConstant_le_class Cnet _ A hnet hCZ K hK a haK haA 1 26 one_pos
      (by norm_num) 6 p) (pow_nonneg hθ.le _)

#print axioms shape_mass
end PaperII.SVChart
