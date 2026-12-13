import RegularActualSheetPartition

/-! Uniformity across grid targets and external windows. The graph covers
are selected once, with all real coefficients and the grid outputs in the base. -/

noncomputable section
namespace PaperI.RegularOrdinarySheets

open FirstOrder Set Matrix MvPolynomial RegularCorrectionDerivative RegularSectionDifferential RegularJointOrbit
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The five grid values may vary in the parameters of one and the same cover. -/
theorem joint_ordinary_sheet_cover_varying_target
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hQE : PublishedRealSemialgebraicity) (hCells : PublishedFiniteConnectedCover)
    {ρ : Type} [Fintype ρ] {k : ℕ} (S : (ρ → ℝ) → AugmentedState k)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (q : (ρ → ℝ) → Fin 5 → ℝ) (j : Fin 6)
    (W : Set ((ρ ⊕ Fin 6) → ℝ)) (hW : HasPolynomialSignDescription W)
    (hlevel : ∀ x g, Sum.elim x g ∈ W → orbitOutputMap (S x) rows g = q x)
    (htan : ∀ x g, Sum.elim x g ∈ W →
      IsLargestKernelCoordinate (fderiv ℝ (orbitOutputMap (S x) rows) g) j) :
    Nonempty (CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j)) := by
  have hR := ordinarySheetRelation_sign hQE W hW j
  apply published_cylindrical_finite_graph_cover hCAD hQE 6 univ _ (hQE.finite_sign_description _ definable_univ) hR
  intro p _
  let x := p ∘ Sum.inl
  have mem_iff (g : Fin 6 → ℝ) : g ∈ projectionFiber (ordinarySheetRelation W j) p ↔
      Sum.elim x g ∈ W ∧ g j = p (Sum.inr ()) := by
    change (Sum.elim p g ∘ _) ∈ W ∧ _ ↔ _
    have he : Sum.elim p g ∘ Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr = Sum.elim x g := by
      funext i; cases i <;> rfl
    rw [he]; rfl
  exact ordinary_fiber_finite hCells (S x) rows (q x) j (p (Sum.inr ())) _
    (projectionFiber_hasPolynomialSignDescription _ hR p)
    (fun g hg => ⟨hlevel x g ((mem_iff g).mp hg).1, ((mem_iff g).mp hg).2⟩)
    (fun g hg => htan x g ((mem_iff g).mp hg).1)

/-- All retained states, targets and any additional window parameters lie
in one finite coordinate space. These two maps select the initial state and the
grid value from a parameter tuple. They need not exhaust the parameters. -/
def uniformRegularPatch {ρ : Type} {k : ℕ} (state : AugmentedCoordinateIndex k → ρ)
    (target : Fin 5 → ρ) (rows : Fin 5 → AugmentedCoordinateIndex k) (columns : Fin 5 → Fin 6)
    (B : Set ((ρ ⊕ Fin 6) → ℝ)) : Set ((ρ ⊕ Fin 6) → ℝ) :=
  {z | z ∈ B ∧ let w := z ∘ Sum.inl ∘ state
                let g := z ∘ Sum.inr
                orbitOutputMap ((augmentedStateCoordinates k).symm w) rows g = z ∘ Sum.inl ∘ target ∧
                  ((augmentedOrbitMatrix k (augmentedPullback ((augmentedStateCoordinates k).symm w) g)).submatrix
                    rows columns).det ≠ 0}

private def baseIndex {ρ : Type} {k : ℕ} (state : AugmentedCoordinateIndex k → ρ) :
    Variables k → ρ ⊕ Fin 6 := Sum.elim (Sum.inl ∘ state) Sum.inr

theorem definable_uniformRegularPatch {ρ : Type} [Fintype ρ] {k : ℕ}
    (state : AugmentedCoordinateIndex k → ρ) (target : Fin 5 → ρ)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (columns : Fin 5 → Fin 6)
    (B : Set ((ρ ⊕ Fin 6) → ℝ)) (hB : (univ : Set ℝ).Definable Language.ring B) :
    (univ : Set ℝ).Definable Language.ring (uniformRegularPatch state target rows columns B) := by
  let ix := baseIndex state
  let Q (i : Fin 5) : MvPolynomial (ρ ⊕ Fin 6) ℝ :=
    rename ix (jointOutputPoly (rows i)) - X (Sum.inl (target i))
  have hlev := realDefinable_finite_all (fun i => realPolynomial_zero_definable (Q i))
  have hpiv := (realPolynomial_zero_definable (rename ix (jointBodyMinor rows columns))).compl
  convert hB.inter (hlev.inter hpiv) using 1
  ext z
  have hp : z ∘ ix = Sum.elim (z ∘ Sum.inl ∘ state) (z ∘ Sum.inr) := by
    funext i; cases i <;> rfl
  simp only [uniformRegularPatch, mem_setOf_eq, mem_inter_iff, mem_compl_iff, Q, map_sub,
    eval_rename, hp, eval_X, sub_eq_zero, eval_jointBodyMinor, eval_jointOutputPoly, funext_iff]
  rfl

set_option maxRecDepth 8000 in
/-- A finite family of sheet indices is fixed before *all* coefficients,
five grid values, additional window parameters, and the ordinary variable.
The remaining assumptions are the named external semialgebraic theorems and
one definable window on the complete joint coordinate space. -/
theorem uniform_actual_regular_sheet_partition
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hQE : PublishedRealSemialgebraicity) (hCells : PublishedFiniteConnectedCover)
    {ρ : Type} [Fintype ρ] {k : ℕ}
    (state : AugmentedCoordinateIndex k → ρ) (target : Fin 5 → ρ)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (columns : Fin 5 → Fin 6)
    (B : Set ((ρ ⊕ Fin 6) → ℝ)) (hB : (univ : Set ℝ).Definable Language.ring B) :
    ∃ W : Fin 6 → Set ((ρ ⊕ Fin 6) → ℝ),
      (∀ z ∈ uniformRegularPatch state target rows columns B, ∃! j, z ∈ W j) ∧
      ∀ j, W j ⊆ uniformRegularPatch state target rows columns B ∧ HasPolynomialSignDescription (W j) ∧
        (∀ (x : ρ → ℝ) g, Sum.elim x g ∈ W j → IsLargestKernelCoordinate
          (fderiv ℝ (orbitOutputMap ((augmentedStateCoordinates k).symm (x ∘ state)) rows) g) j) ∧
        Nonempty (CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation (W j) j)) := by
  let U := uniformRegularPatch state target rows columns B
  let S (x : ρ → ℝ) := (augmentedStateCoordinates k).symm (x ∘ state)
  let D (z : (ρ ⊕ Fin 6) → ℝ) := fderiv ℝ (orbitOutputMap (S (z ∘ Sum.inl)) rows) (z ∘ Sum.inr)
  let Q (r : Fin 5) (i : Fin 6) := rename (baseIndex state) (jointJacobian (rows r) i)
  have hD (j : Fin 6) : (univ : Set ℝ).Definable Language.ring (largestChartSet D j) := by
    apply largestChartSet_definable D Q _ j
    intro z u r
    have he : z ∘ baseIndex state = Sum.elim (z ∘ Sum.inl ∘ state) (z ∘ Sum.inr) := by
      funext i; cases i <;> rfl
    simpa only [Q,eval_rename,he] using eval_jointJacobian (z ∘ Sum.inl ∘ state) (z ∘ Sum.inr) rows u r
  let W (j : Fin 6) := U ∩ firstFiniteEligible (largestChartSet D) Fin.val j
  have hsign (j : Fin 6) : HasPolynomialSignDescription (W j) :=
    hQE.finite_sign_description _ ((definable_uniformRegularPatch state target rows columns B hB).inter
      (firstFiniteEligible_definable _ _ hD j))
  refine ⟨W, ?_, fun j => ?_⟩
  · intro z hz
    have hx : ∃ j, z ∈ largestChartSet D j := exists_largest_coordinate _ _ _ _ hz.2.2
    obtain ⟨j,hj⟩ := firstFiniteEligible_exists (largestChartSet D) Fin.val hx
    exact ⟨j, ⟨hz,hj⟩, fun i hi => firstFiniteEligible_unique Fin.val_injective hi.2 hj⟩
  · have ht (x : ρ → ℝ) (g : Fin 6 → ℝ) (hg : Sum.elim x g ∈ W j) :
        IsLargestKernelCoordinate (fderiv ℝ (orbitOutputMap (S x) rows) g) j := hg.2.1
    exact ⟨inter_subset_left, hsign j, ht, joint_ordinary_sheet_cover_varying_target
      hCAD hQE hCells S rows (fun x => x ∘ target) j (W j) (hsign j)
      (fun _ _ h => h.1.2.1) ht⟩

#print axioms definable_uniformRegularPatch
#print axioms uniform_actual_regular_sheet_partition

end PaperI.RegularOrdinarySheets
