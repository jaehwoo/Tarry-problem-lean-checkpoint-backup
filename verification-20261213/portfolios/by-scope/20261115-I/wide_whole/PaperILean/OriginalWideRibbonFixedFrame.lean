import PaperILean.OriginalWideRibbonPhysicalEndpoint
import PaperILean.OriginalGaussCoefficientPerturbation
import PaperILean.UpperAffineCoefficientDetOne
import PaperILean.CoefficientChange
import PaperILean.ModerateCorridorPhysicalArea

/-! Convert from the original $(y,z)$ chart to the single fixed anchor for
phase integration. Its area-preserving physical coordinates differ from
the joint Haar numerator. -/

noncomputable section
namespace PaperI.WideRibbon
open Set MeasureTheory ModerateCorridor PaperII.EndpointRangesWhole
open scoped Matrix ENNReal

theorem chosen_fixed_graph_pullback_comp (a g : Fin 6 → ℝ) (c : (Fin 2→ℝ)→ℝ) :
    originalGaussGraphPullback g (originalGaussGraphPullback a c) =
      originalGaussGraphPullback (originalUpperAffineComp a g) c := by
  funext v
  have hb : originalGaussGraphBaseChange a (originalGaussGraphBaseChange g v) =
      originalGaussGraphBaseChange (originalUpperAffineComp a g) v := by
    funext i
    fin_cases i <;> simp [originalGaussGraphBaseChange,originalUpperAffineComp] <;> ring
  simp only [originalGaussGraphPullback,hb]
  simp [originalUpperAffineComp,originalGaussGraphBaseChange]
  ring

theorem chosen_fixed_graph_pullback_relative (a g : Fin 6 → ℝ) (c : (Fin 2→ℝ)→ℝ) :
    originalGaussGraphPullback (originalUpperRelativeFrame a g) (originalGaussGraphPullback a c) =
      originalGaussGraphPullback g c := by
  rw [chosen_fixed_graph_pullback_comp,originalUpperRelativeFrame,← originalUpperAffineComp_assoc,
    (originalUpperAffineComp_inv a).2]
  have h0 : originalUpperAffineComp 0 g = g := by
    funext i
    fin_cases i <;> simp [originalUpperAffineComp]
  rw [h0]

def fixedFrameRibbonSeed (a : Fin 6 → ℝ) (Γ : ℝ → ℝ) (z : ℝ) : ℝ :=
  Γ (z+a 5)-a 3*z-a 4

theorem chosen_fixed_seed_relative (a g : Fin 6 → ℝ) (Γ : ℝ → ℝ) :
    centeredSeed (fixedFrameRibbonSeed a Γ) (originalUpperRelativeFrame a g) = centeredSeed Γ g := by
  funext t
  have h5 : originalUpperRelativeFrame a g 5=g 5-a 5 := by
    simp [originalUpperRelativeFrame,originalUpperAffineComp,originalUpperAffineInv]
    ring
  have h3 : originalUpperRelativeFrame a g 3=g 3-a 3 := by
    simp [originalUpperRelativeFrame,originalUpperAffineComp,originalUpperAffineInv]
    ring
  simp only [centeredSeed,fixedFrameRibbonSeed,h5,h3]
  rw [show g 5-a 5+t+a 5=g 5+t by ring,sub_add_cancel]
  ring

theorem endpoint_fixed_relative (a : Fin 6 → ℝ) (c d : Plane → ℝ) (q : Plane) :
    fixedEndpointFrame a c d q=originalUpperRelativeFrame a (endpointFrame c d q) := rfl

theorem original_upper_pullback_volume {k : ℕ} (a : Fin 6 → ℝ) (E : Set (CoefficientSpace k)) :
    volume ((fun F => originalUpperCoefficientPullback F a) '' E)=volume E := by
  have hB : (originalUpperLinearMatrix a).det≠0 := by
    simp [originalUpperLinearMatrix,Matrix.det_fin_three]
  let L := affineCoefficientMap k ![a 2,a 4,a 5] (originalUpperLinearMatrix a)
  let e := (affineCoefficientEquiv k ![a 2,a 4,a 5] (originalUpperLinearMatrix a) hB).toContinuousLinearEquiv
  have h : MeasurePreserving e (volume : Measure (CoefficientSpace k)) volume := by
    refine ⟨e.continuous.measurable,?_⟩
    change Measure.map L (coefficientMeasure k) = coefficientMeasure k
    have hd : LinearMap.det L=1 := originalUpperAffineCoefficient_det_one k a
    rw [map_affineCoefficientMeasure _ _ _ hB,hd,abs_one,inv_one,ENNReal.ofReal_one,one_smul]
  have hh := e.toHomeomorph.measurableEmbedding.map_apply (volume : Measure (CoefficientSpace k)) (e '' E)
  change (Measure.map (e : CoefficientSpace k → CoefficientSpace k) volume) (e '' E) = volume (e ⁻¹' (e '' E)) at hh
  rw [h.map_eq,Set.preimage_image_eq _ e.injective] at hh
  exact hh

def centerOfPlane (q : Plane) : OrderMIncidence.Center := ![q.1,q.2]

theorem volume_centerOfPlane_image (U : Set Plane) :
    volume (centerOfPlane '' U)=volume U := by
  let e := MeasurableEquiv.finTwoArrow (α:=ℝ)
  have h := volume_preserving_finTwoArrow ℝ
  have hEq : centerOfPlane = e.symm := by
    funext u
    rfl
  rw [hEq]
  have hV : e.symm '' U=e ⁻¹' U := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      change e (e.symm v)∈U
      simpa using hv
    · intro hu
      exact ⟨e u,hu,e.symm_apply_apply u⟩
  rw [hV]
  have hh := e.measurableEmbedding.map_apply (volume : Measure (OrderMIncidence.Center)) U
  rw [h.map_eq] at hh
  exact hh.symm

end PaperI.WideRibbon
