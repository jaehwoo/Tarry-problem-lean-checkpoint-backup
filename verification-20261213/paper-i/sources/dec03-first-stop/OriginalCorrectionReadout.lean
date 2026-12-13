import RegularCorrectionActualSlice
import RegularCorrectionPacking
import RegularActualSheetPartition
import RegularPieceOwnership

open Set Matrix
noncomputable section

namespace PaperI.RegularOriginalReadout
open RegularSectionDifferential RegularCorrectionDerivative RegularCorrectionActualSlice
open RegularJointOrbit RegularOrdinarySheets RegularPieceOwnership

private def tr (g : Fin 6 → ℝ) : PhysicalSpace := ![g 2,g 4,g 5]

private theorem tr_comp (g r : Fin 6 → ℝ) :
    tr (originalUpperAffineComp g r) = tr g + originalUpperLinearMatrix g *ᵥ tr r := by
  ext i
  fin_cases i <;> simp [tr,originalUpperAffineComp,originalUpperLinearMatrix,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

private theorem lin_comp (g r : Fin 6 → ℝ) :
    originalUpperLinearMatrix (originalUpperAffineComp g r) =
      originalUpperLinearMatrix g * originalUpperLinearMatrix r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [originalUpperAffineComp,originalUpperLinearMatrix,
    Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

/-- The correction multiplies the original group coordinate on the right. -/
theorem augmentedPullback_comp {k : ℕ} (S : AugmentedState k) (g r : Fin 6 → ℝ) :
    augmentedPullback (augmentedPullback S g) r = augmentedPullback S (originalUpperAffineComp g r) := by
  apply Prod.ext
  · change affineCoefficientMap k (tr r) (originalUpperLinearMatrix r)
      (affineCoefficientMap k (tr g) (originalUpperLinearMatrix g) S.1) =
      affineCoefficientMap k (tr (originalUpperAffineComp g r)) (originalUpperLinearMatrix (originalUpperAffineComp g r)) S.1
    rw [affineCoefficientMap_comp, tr_comp, lin_comp]
  · apply Prod.ext
    · change S.2.1 + S.2.2 *ᵥ tr g + (S.2.2 * originalUpperLinearMatrix g) *ᵥ tr r =
        S.2.1 + S.2.2 *ᵥ tr (originalUpperAffineComp g r)
      rw [tr_comp,Matrix.mulVec_add, Matrix.mulVec_mulVec,add_assoc]
    · change (S.2.2 * originalUpperLinearMatrix g) * originalUpperLinearMatrix r =
        S.2.2 * originalUpperLinearMatrix (originalUpperAffineComp g r)
      rw [lin_comp,mul_assoc]

def correctionFrame {s : ℕ} (columns : Fin s → Fin 6) (u : Slice s) : Fin 6 → ℝ :=
  sliceInclusion columns (fun i => u i)

theorem absolute_level_of_slice {k s : ℕ} (S : AugmentedState k) (g : Fin 6 → ℝ)
    (rows : Fin s → AugmentedCoordinateIndex k) (columns : Fin s → Fin 6)
    (u q : Slice s) (hit : euclideanOutputMap (augmentedPullback S g) rows columns u = q) :
    orbitOutputMap S rows (originalUpperAffineComp g (correctionFrame columns u)) = fun i => q i := by
  unfold orbitOutputMap
  rw [← augmentedPullback_comp]
  exact congrArg (fun v : Slice s => fun i => v i) hit

/-- Continuity of the full absolute frame and unchanged base-state coordinates
as required by the first-eligible correction-assignment theorem. -/
theorem continuous_slice_readout {X : Type*} [TopologicalSpace X] {k s : ℕ}
    (w : X → AugmentedCoordinateIndex k → ℝ) (g : X → Fin 6 → ℝ)
    (hw : Continuous w) (hg : Continuous g) (columns : Fin s → Fin 6)
    {U : Set (Slice s)} :
    Continuous (fun p : X × U => Sum.elim (w p.1)
      (originalUpperAffineComp (g p.1) (correctionFrame columns p.2.val))) := by
  have hu : Continuous (fun p : X × U => correctionFrame columns p.2.val) :=
    (sliceInclusion columns).continuous.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin s => ℝ)).continuous.comp
        (continuous_subtype_val.comp continuous_snd))
  apply continuous_pi
  rintro (a | i)
  · exact (continuous_apply a).comp (hw.comp continuous_fst)
  · have h₁ (j : Fin 6) : Continuous (fun p : X × U => g p.1 j) := (continuous_apply j).comp (hg.comp continuous_fst)
    have h₂ (j : Fin 6) : Continuous (fun p : X × U => correctionFrame columns p.2.val j) := (continuous_apply j).comp hu
    fin_cases i <;> simp [originalUpperAffineComp] <;> fun_prop

set_option maxRecDepth 8000 in
/-- Once the local slice solves the five selected output equations, the
absolute corrected frame lies on the retained joint patch. -/
theorem correction_mem_actual_patch {k : ℕ} (S : AugmentedState k) (g : Fin 6 → ℝ)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (columns : Fin 5 → Fin 6)
    (u q : Slice 5) (B : Set (Variables k → ℝ))
    (hit : euclideanOutputMap (augmentedPullback S g) rows columns u = q)
    (retain : Sum.elim (augmentedStateCoordinates k S) (originalUpperAffineComp g (correctionFrame columns u)) ∈ B)
    (pivot : ((augmentedOrbitMatrix k (augmentedPullback (augmentedPullback S g) (correctionFrame columns u))).submatrix rows columns).det ≠ 0) :
    Sum.elim (augmentedStateCoordinates k S) (originalUpperAffineComp g (correctionFrame columns u)) ∈
      actualRegularPatch rows columns (fun i => q i) B := by
  rw [augmentedPullback_comp] at pivot
  refine ⟨retain, ?_, ?_⟩
  · simpa only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply] using absolute_level_of_slice S g rows columns u q hit
  · simpa only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply] using pivot

/-- A sorted list containing both ends of the physical window spans
every ordinary coordinate in that window, including ties at the ends. -/
theorem sorted_cuts_span {n : ℕ} (u : Fin (n+2) → ℝ) (M s : ℝ) (h : Monotone u)
    (hl : ∃ i, u i = -M) (hr : ∃ i, u i = M) (hs : |s| ≤ M) :
    s ∈ Icc (u 0) (u (Fin.last (n+1))) := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨(h (Fin.zero_le l)).trans (hl ▸ (abs_le.mp hs).1),
    ((abs_le.mp hs).2.trans (hr ▸ h (Fin.le_last r)))⟩

/-- Pull the sheet and gap-or-point owners back through the literal original-frame
readout on an eligible correction branch. The joint-graph pullback is the one
provided by the archived Borel correction theorem with its identity readout. -/
theorem original_label_ownership {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {k : ℕ} {D : Set X} {U : Set (Slice 5)}
    (w : X → AugmentedCoordinateIndex k → ℝ) (g : X → Fin 6 → ℝ)
    (hw : Continuous w) (hg : Continuous g) (columns : Fin 5 → Fin 6)
    (u : D → U)
    (hgraph : ∀ T : Set (X × U), MeasurableSet T →
      MeasurableSet {x | ∃ h : x ∈ D, (x,u ⟨x,h⟩) ∈ T})
    {W : Set (Variables k → ℝ)} {j : Fin 6}
    (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j))
    (hQE : PublishedRealSemialgebraicity) (n : Fin C.count → ℕ)
    (cuts : (i : Fin C.count) → Fin (n i + 2) → (AugmentedCoordinateIndex k → ℝ) → ℝ)
    (hc : ∀ i l, Measurable (cuts i l)) (ho : ∀ i p, Monotone (fun l => cuts i l p))
    (M : ℝ) (ends : ∀ i p, (∃ l, cuts i l p = -M) ∧ ∃ l, cuts i l p = M)
    (hwin : ∀ z ∈ W, |z (Sum.inr j)| ≤ M)
    (hin : ∀ x : D, Sum.elim (w x.val) (originalUpperAffineComp (g x.val)
      (correctionFrame columns (u x).val)) ∈ W) :
    let R := fun x : D => Sum.elim (w x.val) (originalUpperAffineComp (g x.val)
      (correctionFrame columns (u x).val))
    ∃ owner : (Σ i, CutLabel (n i)) → Set X,
      (∀ l, MeasurableSet (owner l)) ∧ (∀ x, x ∈ D ↔ ∃! l, x ∈ owner l) ∧
      ∀ l x, x ∈ owner l ↔ ∃ h : x ∈ D, R ⟨x,h⟩ ∈ ownedSheet C l.1 ∧
        R ⟨x,h⟩ ∈ ownedCut (fun a z => cuts l.1 a (z ∘ Sum.inl))
          (fun z => z (Sum.inr j)) l.2 := by
  let full := fun p : X × U => Sum.elim (w p.1)
    (originalUpperAffineComp (g p.1) (correctionFrame columns p.2.val))
  let R := fun x : D => full (x.val, u x)
  apply corrected_sheet_and_cut_ownership C hQE n cuts hc ho D R
  · intro B hB
    exact hgraph (full ⁻¹' B) ((continuous_slice_readout w g hw hg columns).measurable hB)
  · exact hin
  · intro x i _
    exact sorted_cuts_span _ M _ (ho i _) (ends i _).1 (ends i _).2 (hwin _ (hin x))

#print axioms original_label_ownership
#print axioms augmentedPullback_comp
#print axioms absolute_level_of_slice
#print axioms continuous_slice_readout
#print axioms correction_mem_actual_patch
#print axioms sorted_cuts_span
end PaperI.RegularOriginalReadout
