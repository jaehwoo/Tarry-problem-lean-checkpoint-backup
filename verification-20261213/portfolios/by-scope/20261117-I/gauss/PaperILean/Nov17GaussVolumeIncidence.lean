import PaperILean.OriginalWideRibbonTagMeasure
import PaperILean.OriginalWideRibbonFixedFrame
import PaperILean.OriginalGaussRQEndpointProjection

/-! Fixed seeds in the original coefficient and Gauss-point coordinates.
The two chart classes use the same good-endpoint lower bound. -/

noncomputable section
namespace PaperI.GaussVolume

open MeasureTheory Set OrderMSlice OrderMIncidence OriginalHaarWindowMeasures
open scoped ENNReal

theorem relativeGauss_frame_pullback {k : ℕ} (F : CoefficientSpace k) (g₀ g : Fin 6 → ℝ) :
    originalUpperCoefficientPullback (originalUpperCoefficientPullback F g₀)
      (originalUpperAffineComp (originalUpperAffineInv g₀) g) =
    originalUpperCoefficientPullback F g := by
  have hzero : originalUpperAffineComp 0 g = g := by
    ext i
    fin_cases i <;> simp [originalUpperAffineComp]
  rw [originalUpperCoefficientPullback_comp,← originalUpperAffineComp_assoc,(originalUpperAffineComp_inv g₀).2,hzero]

def relativeGaussPoint (g₀ : Fin 6 → ℝ) : OriginalGaussEuclideanPlane ≃ᵐ Center :=
  (MeasurableEquiv.addRight (-originalGaussProjection g₀)).trans (EuclideanSpace.measurableEquiv (Fin 2))

theorem relativeGaussPoint_apply (g₀ g : Fin 6 → ℝ) :
    relativeGaussPoint g₀ (originalGaussProjection g) =
      ![(originalUpperAffineComp (originalUpperAffineInv g₀) g) 0,
        (originalUpperAffineComp (originalUpperAffineInv g₀) g) 5] := by
  change (WithLp.equiv 2 (Fin 2 → ℝ)) (originalGaussProjection g + -originalGaussProjection g₀) = _
  rw [← sub_eq_add_neg,← originalGaussProjection_relative]
  rfl

theorem relativeGaussPoint_preserves_volume (g₀ : Fin 6 → ℝ) :
    MeasurePreserving (relativeGaussPoint g₀) :=
  (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).comp
    (measurePreserving_add_right volume (-originalGaussProjection g₀))

theorem relativeGaussPoint_image_volume (g₀ : Fin 6 → ℝ)
    (U : Set OriginalGaussEuclideanPlane) : volume (relativeGaussPoint g₀ '' U)=volume U := by
  have h := (relativeGaussPoint g₀).measurableEmbedding.map_apply volume (relativeGaussPoint g₀ '' U)
  rw [(relativeGaussPoint_preserves_volume g₀).map_eq,Set.preimage_image_eq _ (relativeGaussPoint g₀).injective] at h
  exact h

def gaussIncidenceCandidate (R : ℝ) : Set Center :=
  EuclideanSpace.measurableEquiv (Fin 2) '' Metric.closedBall (0 : OriginalGaussEuclideanPlane) R

theorem gaussIncidenceCandidate_measurable (R : ℝ) : MeasurableSet (gaussIncidenceCandidate R) :=
  (EuclideanSpace.measurableEquiv (Fin 2)).measurableSet_image.mpr Metric.isClosed_closedBall.measurableSet

theorem gaussIncidenceCandidate_volume {R : ℝ} (hR : 0≤R) :
    volume (gaussIncidenceCandidate R)=ENNReal.ofReal (Real.pi*R^2) := by
  let e := EuclideanSpace.measurableEquiv (Fin 2)
  let U := Metric.closedBall (0 : OriginalGaussEuclideanPlane) R
  have h := e.measurableEmbedding.map_apply volume (e '' U)
  rw [(EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).map_eq,
    Set.preimage_image_eq _ e.injective] at h
  change volume (gaussIncidenceCandidate R)=volume U at h
  rw [h, EuclideanSpace.volume_closedBall_fin_two, mul_comm Real.pi (R^2),
    ENNReal.ofReal_mul (sq_nonneg R), ENNReal.ofReal_pow hR]

theorem relativeGaussPoint_mem_candidate (g₀ : Fin 6 → ℝ) {R : ℝ}
    {U : Set OriginalGaussEuclideanPlane}
    (h : originalGaussCandidateProjection (fun _ : Unit => g₀)
      (fun _ => {g | originalGaussProjection g ∈ U})⊆Metric.closedBall 0 R)
    {v : OriginalGaussEuclideanPlane} (hv : v∈U) :
    relativeGaussPoint g₀ v∈gaussIncidenceCandidate R := by
  rw [gauss_candidate_preimage_projection_translate] at h
  exact ⟨v-originalGaussProjection g₀,h ⟨v,hv,rfl⟩,rfl⟩

def gaussHaarPair (g : Fin 6 → ℝ) : NormalFibers.FrameSpace × Center :=
  (![g 2 - g 0 * g 4, g 4, g 1 - g 0 * g 3, g 3], ![g 0,g 5])

theorem gaussHaarPair_frame (g : Fin 6 → ℝ) :
    haarFrame .gauss (gaussHaarPair g).1 (gaussHaarPair g).2 = g := by
  change frame .gauss (gaussHaarPair g).1 (gaussHaarPair g).2 = g
  rw [frame_gauss]
  ext i
  fin_cases i <;> simp [gaussHaarPair]

def gaussIncidenceParameter {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    (F : CoefficientSpace k) (g : Fin 6 → ℝ) : Parameters r :=
  (((splitCoefficients r (originalUpperCoefficientPullback F g)).1, (gaussHaarPair g).1),
    (gaussHaarPair g).2)

theorem gaussIncidenceParameter_selected {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    (F : CoefficientSpace k) (g : Fin 6 → ℝ)
    (hrows : ∀ i, originalUpperCoefficientPullback F g (r i) = 0) :
    SelectedFrame .gauss r (F, ![g 0,g 5]) (gaussIncidenceParameter r F g) := by
  change originalUpperCoefficientPullback F (haarFrame .gauss (gaussHaarPair g).1 (gaussHaarPair g).2) =
      zeroNormal r (splitCoefficients r (originalUpperCoefficientPullback F g)).1 ∧
    ![g 0,g 5] = ![(haarFrame .gauss (gaussHaarPair g).1 (gaussHaarPair g).2) 0,
      (haarFrame .gauss (gaussHaarPair g).1 (gaussHaarPair g).2) 5]
  rw [gaussHaarPair_frame]
  let J := originalUpperCoefficientPullback F g
  have hJ : (splitCoefficients r J).2 = 0 := by
    funext i
    rw [splitCoefficients_normal]
    exact hrows i
  refine ⟨?_, rfl⟩
  change J = (splitCoefficients r).symm ((splitCoefficients r J).1,0)
  rw [← hJ, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

def gaussTagIncidence {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    (U : Set (FreeCoordinates r)) (candidate : Set Center) (window : Set (CoefficientSpace k)) :
    Set (Parameters r) :=
  {p | p.1.1∈U ∧ p.2∈candidate ∧ (haarIncidence .gauss r p).1∈window}

theorem gaussTagIncidence_measurable {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    {U : Set (FreeCoordinates r)} {candidate : Set Center} {window : Set (CoefficientSpace k)}
    (hU : MeasurableSet U) (hC : MeasurableSet candidate) (hW : MeasurableSet window) :
    MeasurableSet (gaussTagIncidence r U candidate window) := by
  have hM : Measurable (haarIncidence .gauss r) := by
    rw [haarIncidence_eq_comp]
    exact (smooth_incidenceMap .gauss r).continuous.measurable.comp
      (smooth_haarChange .gauss r).continuous.measurable
  change MeasurableSet (((fun p : Parameters r => p.1.1) ⁻¹' U) ∩
    (((fun p : Parameters r => p.2) ⁻¹' candidate) ∩ {p | (haarIncidence .gauss r p).1∈window}))
  exact (measurable_fst.fst hU).inter ((measurable_snd hC).inter (hM.fst hW))

theorem gaussTagIncidence_forward {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    (F : CoefficientSpace k) (g : Fin 6 → ℝ) (U : Set (FreeCoordinates r))
    (candidate : Set Center) (window : Set (CoefficientSpace k))
    (hrows : ∀ i, originalUpperCoefficientPullback F g (r i) = 0)
    (hU : (splitCoefficients r (originalUpperCoefficientPullback F g)).1∈U)
    (hC : ![g 0,g 5]∈candidate) (hW : F∈window) :
    (F, ![g 0,g 5]) ∈ haarIncidence .gauss r '' gaussTagIncidence r U candidate window := by
  let p := gaussIncidenceParameter r F g
  have he := selectedFrame_reconstruction .gauss r _ p (gaussIncidenceParameter_selected r F g hrows)
  refine ⟨p, ⟨hU, hC, ?_⟩, he⟩
  rwa [he]

def gaussTagSheet {k m : ℕ} {hm : 2≤m} {hk : m+1≤k}
    (U : Set (FreeCoordinates (rowIndex .gauss hm hk))) (hU : MeasurableSet U)
    (candidate : Set Center) (hC : MeasurableSet candidate)
    (window : Set (CoefficientSpace k)) (hW : MeasurableSet window) (area : ℝ≥0∞)
    (hArea : volume candidate≤area)
    (hReg : ∀ u∈U, RegularGraph .gauss m (zeroNormal _ u)) :
    CoefficientPointSheet k m .gauss hm hk where
  S := gaussTagIncidence (rowIndex .gauss hm hk) U candidate window
  candidate := candidate
  phaseSet := ∅
  good := ∅
  originalWindow := window
  goodArea := 1
  candidateArea := area
  measurableS := gaussTagIncidence_measurable _ hU hC hW
  measurableCandidate := hC
  measurablePhaseSet := MeasurableSet.empty
  measurableGood := MeasurableSet.empty
  goodArea_pos := one_ne_zero
  goodArea_finite := ENNReal.one_ne_top
  goodArea_lower := fun _ h => False.elim h
  candidateArea_upper := hArea
  selectedFrames := fun _ h => False.elim h
  pointsInCandidate := fun _ h => h.2.1
  originalAdmissible := fun _ h => h.2.2
  regularGraph := fun _ h => hReg _ h.1

theorem gaussTagIncidence_joint_measure {k m : ℕ} {hm : 2≤m} {hk : m+1≤k}
    (U : Set (FreeCoordinates (rowIndex .gauss hm hk))) (hU : MeasurableSet U)
    (candidate : Set Center) (hC : MeasurableSet candidate)
    (window : Set (CoefficientSpace k)) (hW : MeasurableSet window)
    (area : ℝ≥0∞) (hArea : volume candidate≤area)
    (hReg : ∀ u∈U, RegularGraph .gauss m (zeroNormal _ u))
    (T : FreeCoordinates (rowIndex .gauss hm hk) → FreeCoordinates (rowIndex .gauss hm hk))
    (box : Set (FreeCoordinates (rowIndex .gauss hm hk))) (hBox : MeasurableSet box)
    (hOutput : T '' U⊆box) (hSmooth : ∀ u∈U, ContDiffAt ℝ 1 T u)
    (δ : ℝ) (hδ : 0<δ) (hDet : ∀ u∈U, δ≤|(fderiv ℝ T u).det|)
    (N : ℕ) (hFib : ∀ y, (U∩T⁻¹' {y}).encard≤N)
    (B : ℝ) (hB : 0≤B) (hBound : ∀ u∈U, coefficientEuclideanNorm (zeroNormal _ u)≤B)
    (C : ℝ≥0∞) (hHaar : ∀ J g₀, subgroupHaar .H (orbitCosetWindow .H window J g₀ true)≤C) :
    volume (haarIncidence .gauss (rowIndex .gauss hm hk) ''
        gaussTagIncidence (rowIndex .gauss hm hk) U candidate window) ≤
      (ENNReal.ofReal (4*(k.factorial : ℝ)^4*B^4)*C*(N:ℝ≥0∞)*ENNReal.ofReal δ⁻¹)*volume box*area := by
  let X : PointFactorInputs k m .gauss hm hk := {
    gaussTagSheet U hU candidate hC window hW area hArea hReg with
    freeSet := U
    output := T
    outputBox := box
    lowerJacobian := δ
    multiplicity := N
    measurableFreeSet := hU
    measurableOutputBox := hBox
    fullSliceBound := fun _ h => h.1
    outputBoxContains := hOutput
    outputSmooth := hSmooth
    lowerJacobian_pos := hδ
    determinantBound := hDet
    multiplicityBound := hFib }
  have h := joint_point_factor_image X hW B hB (fun p hp => hBound p.1.1 hp.1) C hHaar
  refine h.trans_eq ?_
  simp only [jointPointFactorOutput,X,gaussTagSheet]
  ac_rfl

def phaseGoodArea {k : ℕ} (A : Set (PhysicalCoordinates k)) (F : CoefficientSpace k) : ℝ≥0∞ :=
  (volume : Measure Center) {v | (F,v)∈A}

/-- Pointwise grid and weighted coverage yields a single denominator in each
coefficient estimate. No separate tag is required to carry positive area. -/
theorem gauss_majority_cover {k : ℕ} (E : Set (CoefficientSpace k))
    (G grid weighted : Set (PhysicalCoordinates k)) (a₀ : ℝ≥0∞)
    (hG : ∀ F∈E, a₀≤phaseGoodArea G F) (hCover : G⊆grid∪weighted) :
    let E₁ := E∩{F | a₀/2≤phaseGoodArea grid F}
    let E₂ := E∩{F | a₀/2≤phaseGoodArea weighted F}
    E₁∪E₂=E := by
  intro E₁ E₂
  refine subset_antisymm (union_subset inter_subset_left inter_subset_left) ?_
  intro F hF
  by_cases hg : a₀/2 ≤ phaseGoodArea grid F
  · exact Or.inl ⟨hF,hg⟩
  by_cases hw : a₀/2 ≤ phaseGoodArea weighted F
  · exact Or.inr ⟨hF,hw⟩
  have hg' := lt_of_not_ge hg
  have hw' := lt_of_not_ge hw
  have hsub : {v : Center | (F,v)∈G} ⊆ {v : Center | (F,v)∈grid} ∪
      {v : Center | (F,v)∈weighted} := fun v hv => hCover hv
  have hl : a₀ ≤ phaseGoodArea grid F + phaseGoodArea weighted F :=
    (hG F hF).trans ((measure_mono hsub).trans (measure_union_le _ _))
  have hu := ENNReal.add_lt_add hg' hw'
  rw [ENNReal.add_halves] at hu
  exact (not_lt_of_ge hl hu).elim

end PaperI.GaussVolume
