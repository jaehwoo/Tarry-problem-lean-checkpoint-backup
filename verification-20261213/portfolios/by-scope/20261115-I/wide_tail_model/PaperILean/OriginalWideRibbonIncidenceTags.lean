import PaperILean.OriginalWideRibbonTagMeasure

/-! Distribute the one original joint good set into fixed incidence
envelopes. The center variables are the exact Haar pair (eta,f). -/

noncomputable section
namespace PaperI.WideRibbon

open Set MeasureTheory OrderMSlice OrderMIncidence NormalFibers
open scoped ENNReal Matrix

def endpointHaarPair (g : Fin 6 → ℝ) : FrameSpace × Center :=
  nullCoordinatesInv (![g 2,g 0,g 1,g 3],![g 4,g 5])

theorem endpointHaarPair_frame (g : Fin 6 → ℝ) :
    haarFrame .null (endpointHaarPair g).1 (endpointHaarPair g).2 = g := by
  rw [haarFrame,← frame_nullCoordinates]
  change frame .null (nullCoordinates (endpointHaarPair g)).1 (nullCoordinates (endpointHaarPair g)).2 = g
  unfold endpointHaarPair
  rw [nullCoordinates_rightInverse]
  rw [frame_null]
  funext i
  fin_cases i <;> rfl

theorem endpointHaarPair_center (g : Fin 6 → ℝ) :
    (endpointHaarPair g).2 = ![g 4-g 3*g 5,g 5] := by
  unfold endpointHaarPair nullCoordinatesInv
  simp

def originalWideIncidenceParameter {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    (q : PhysicalCoordinates k) (g : Fin 6 → ℝ) : Parameters r :=
  (((splitCoefficients r (originalUpperCoefficientPullback q.1 g)).1,(endpointHaarPair g).1),
    (endpointHaarPair g).2)

theorem originalWideIncidenceParameter_selected {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    (q : PhysicalCoordinates k) (g : Fin 6 → ℝ)
    (hpoint : q.2=![g 4,g 5]) (hrows : ∀ i, originalUpperCoefficientPullback q.1 g (r i)=0) :
    SelectedFrame .null r q (originalWideIncidenceParameter r q g) := by
  let J := originalUpperCoefficientPullback q.1 g
  have hJ : (splitCoefficients r J).2=0 := by funext i; rw [splitCoefficients_normal]; exact hrows i
  have hZero : zeroNormal r (splitCoefficients r J).1=J := by
    change (splitCoefficients r).symm ((splitCoefficients r J).1,0)=J
    rw [← hJ,Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply]
  change originalUpperCoefficientPullback q.1 (haarFrame .null (endpointHaarPair g).1 (endpointHaarPair g).2) =
    zeroNormal r (splitCoefficients r J).1 ∧
      q.2 = ![(haarFrame .null (endpointHaarPair g).1 (endpointHaarPair g).2) 4,
        (haarFrame .null (endpointHaarPair g).1 (endpointHaarPair g).2) 5]
  rw [endpointHaarPair_frame,hZero]
  exact ⟨rfl,hpoint⟩

def wideTagIncidence {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    (U : Set (FreeCoordinates r)) (candidate : Set Center)
    (window : Set (CoefficientSpace k)) : Set (Parameters r) :=
  {p | p.1.1∈U ∧ p.2∈candidate ∧ (haarIncidence .null r p).1∈window}

theorem wideTagIncidence_measurable {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    {U : Set (FreeCoordinates r)} {candidate : Set Center} {window : Set (CoefficientSpace k)}
    (hU : MeasurableSet U) (hC : MeasurableSet candidate) (hW : MeasurableSet window) :
    MeasurableSet (wideTagIncidence r U candidate window) := by
  have hM : Measurable (haarIncidence .null r) := by
    rw [haarIncidence_eq_comp]
    exact (smooth_incidenceMap .null r).continuous.measurable.comp
      (smooth_haarChange .null r).continuous.measurable
  change MeasurableSet (((fun p : Parameters r => p.1.1) ⁻¹' U) ∩
    (((fun p : Parameters r => p.2) ⁻¹' candidate) ∩ {p | (haarIncidence .null r p).1∈window}))
  exact (measurable_fst.fst hU).inter ((measurable_snd hC).inter (hM.fst hW))

def wideTagPointSheet {k m : ℕ} {hm : 2≤m} {hk : m+1≤k}
    (U : Set (FreeCoordinates (rowIndex .null hm hk))) (hU : MeasurableSet U)
    (candidate : Set Center) (hC : MeasurableSet candidate)
    (window : Set (CoefficientSpace k)) (hW : MeasurableSet window) (A : ℝ≥0∞)
    (hA : volume candidate≤A)
    (hReg : ∀ u∈U, RegularGraph .null m (zeroNormal _ u)) :
    CoefficientPointSheet k m .null hm hk where
  S := wideTagIncidence (rowIndex .null hm hk) U candidate window
  candidate := candidate
  phaseSet := ∅
  good := ∅
  originalWindow := window
  goodArea := 1
  candidateArea := A
  measurableS := wideTagIncidence_measurable _ hU hC hW
  measurableCandidate := hC
  measurablePhaseSet := MeasurableSet.empty
  measurableGood := MeasurableSet.empty
  goodArea_pos := one_ne_zero
  goodArea_finite := ENNReal.one_ne_top
  goodArea_lower := fun _ h => False.elim h
  candidateArea_upper := hA
  selectedFrames := fun _ h => False.elim h
  pointsInCandidate := fun _ h => h.2.1
  originalAdmissible := fun _ h => h.2.2
  regularGraph := fun _ h => hReg _ h.1

theorem originalGood_subset_wideTagIncidence_images {ι : Type} {k : ℕ}
    (r : Fin 4 ↪ MonomialIndex k) (G : Set (PhysicalCoordinates k))
    (U : ι → Set (FreeCoordinates r)) (candidate : Set Center) (window : Set (CoefficientSpace k))
    (h : ∀ q∈G, ∃ g : Fin 6 → ℝ, q.2=![g 4,g 5] ∧
      (∀ i, originalUpperCoefficientPullback q.1 g (r i)=0) ∧
      (endpointHaarPair g).2∈candidate ∧ q.1∈window ∧
      ∃ i : ι, (splitCoefficients r (originalUpperCoefficientPullback q.1 g)).1∈U i) :
    G ⊆ ⋃ i, haarIncidence .null r '' wideTagIncidence r (U i) candidate window := by
  intro q hq
  obtain ⟨g,hxy,hRows,hCand,hWin,i,hU⟩ := h q hq
  let p := originalWideIncidenceParameter r q g
  have hSel := originalWideIncidenceParameter_selected r q g hxy hRows
  have hInc : haarIncidence .null r p=q := selectedFrame_reconstruction .null r q p hSel
  refine Set.mem_iUnion.mpr ⟨i,p,?_,hInc⟩
  refine ⟨hU,hCand,?_⟩
  rwa [hInc]

end PaperI.WideRibbon
