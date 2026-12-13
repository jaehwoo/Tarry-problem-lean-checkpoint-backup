import PaperILean.OriginalGaussRQWhole

/-! The original centered quadratic comparator with the complete phase-only
stop. Its numerical coefficient, normal, curvature and Hessian bounds enter
one fixed formula as parameters. -/
noncomputable section
namespace PaperI
open Set FirstOrder FullParentCore MeasureTheory SectionIntervalTransport FixedDRelativeStage
open scoped BigOperators
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

universe u v

abbrev GaussModelBoundCoordinates := Fin 9

-- Bounds are coefficient norm, representation, stop, then three pivot minima and maxima.
def gaussStoppedModelWindow {k : ℕ} (n : ℕ)
    (bound : GaussModelBoundCoordinates → MvPolynomial (GaussCutPhaseParam k) ℝ) :
    Set (GaussQuadraticWindowVariables k → ℝ) :=
  {x | let p := x ∘ Sum.inl ∘ Sum.inl
       let M := x ∘ Sum.inl ∘ Sum.inr
       let v := x ∘ Sum.inr
       let s (i : GaussModelBoundCoordinates) := MvPolynomial.eval p (bound i)
       let κ := originalNormalPhase M (n+1) 0
       0 ≤ s 0 ∧ (∑ i, (M i)^2) ≤ (s 0)^2 ∧
       (∀ i, |v i| ≤ s 1) ∧
       v 1 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ originalNormalPhase M n 0 = 0 ∧
       gaussPivotWindow false (Sum.elim ![κ,v 0,v 0*v 2-v 1^2]
         (Sum.elim ![s 3,s 4,s 5] ![s 6,s 7,s 8])) ∧
       originalGaussStopWindow (Sum.elim (fun _ => s 2) (augmentedStateCoordinates k (M,(0,0))))}

theorem gauss_stoppedModelWindow_definable {k : ℕ} (n : ℕ)
    (bound : GaussModelBoundCoordinates → MvPolynomial (GaussCutPhaseParam k) ℝ) :
    (univ : Set ℝ).Definable Language.ring (gaussStoppedModelWindow n bound) := by
  let α := GaussQuadraticWindowVariables k
  let i : GaussCutPhaseParam k → α := Sum.inl ∘ Sum.inl
  let M (j : MonomialIndex k) : MvPolynomial α ℝ := .X (.inl (.inr j))
  let v (j : Fin 7) : MvPolynomial α ℝ := .X (.inr j)
  let s (j : GaussModelBoundCoordinates) : MvPolynomial α ℝ := MvPolynomial.rename i (bound j)
  let κ := originalNormalValuePolynomial M (fun _ => 0) (n+1)
  let Z := originalNormalValuePolynomial M (fun _ => 0) n
  let Q : GaussPivotWindows → MvPolynomial α ℝ := Sum.elim ![κ,v 0,v 0*v 2-v 1^2]
    (Sum.elim ![s 3,s 4,s 5] ![s 6,s 7,s 8])
  let T : OriginalGaussStopVariable k → MvPolynomial α ℝ :=
    Sum.elim (fun _ => s 2) (Sum.elim M (fun _ => 0))
  have hA := (realPolynomial_le_definable (0 : MvPolynomial α ℝ) (s 0)).inter
    (realPolynomial_le_definable (∑ j, M j^2) ((s 0)^2))
  have hB := realDefinable_finite_all (fun j =>
    (realPolynomial_le_definable (v j) (s 1)).inter (realPolynomial_le_definable (-v j) (s 1)))
  have hR := (realPolynomial_zero_definable (v 1)).inter
    ((realPolynomial_zero_definable (v 3)).inter ((realPolynomial_zero_definable (v 4)).inter
    (realPolynomial_zero_definable Z)))
  have hP := cad_selectedGraph_preimage (cad_selectedGraph_polynomial Set.definable_univ Q)
    (gauss_pivotWindow_definable false)
  have hS := cad_selectedGraph_preimage (cad_selectedGraph_polynomial Set.definable_univ T)
    (originalGaussStopWindow_definable k)
  convert hA.inter (hB.inter (hR.inter (hP.inter hS))) using 1
  ext x
  have hRead (j : GaussModelBoundCoordinates) : MvPolynomial.eval x (s j) =
      MvPolynomial.eval (x ∘ Sum.inl ∘ Sum.inl) (bound j) := by
    change MvPolynomial.eval x (MvPolynomial.rename i (bound j)) = MvPolynomial.eval (x ∘ i) (bound j)
    exact MvPolynomial.eval_rename i x (bound j)
  have hQ : (fun j => MvPolynomial.eval x (Q j)) =
      Sum.elim ![originalNormalPhase (x ∘ Sum.inl ∘ Sum.inr) (n+1) 0, x (.inr 0),
        x (.inr 0)*x (.inr 2)-x (.inr 1)^2]
      (Sum.elim ![MvPolynomial.eval (x ∘ Sum.inl ∘ Sum.inl) (bound 3),MvPolynomial.eval (x ∘ Sum.inl ∘ Sum.inl) (bound 4),
        MvPolynomial.eval (x ∘ Sum.inl ∘ Sum.inl) (bound 5)]
        ![MvPolynomial.eval (x ∘ Sum.inl ∘ Sum.inl) (bound 6),MvPolynomial.eval (x ∘ Sum.inl ∘ Sum.inl) (bound 7),
          MvPolynomial.eval (x ∘ Sum.inl ∘ Sum.inl) (bound 8)]) := by
    ext j
    rcases j with j | (j|j) <;> fin_cases j <;>
      simp [Q,κ,M,v,hRead,originalNormalValuePolynomial_eval,Function.comp_def]
    rfl
  have hT : (fun j => MvPolynomial.eval x (T j)) =
      Sum.elim (fun _ => MvPolynomial.eval (x ∘ Sum.inl ∘ Sum.inl) (bound 2))
        (augmentedStateCoordinates k ((x ∘ Sum.inl ∘ Sum.inr),(0,0))) := by
    ext j
    rcases j with j | (j|(j|j)) <;> simp [T,hRead,M,augmentedStateCoordinates]
    try rfl
  simp only [gaussStoppedModelWindow,mem_inter_iff,mem_setOf_eq,mem_univ,true_and,hQ,hT,M,v,Z,
    MvPolynomial.eval_X,map_zero,map_neg,map_sum,map_pow,originalNormalValuePolynomial_eval,hRead,
    Function.comp_def,abs_le]
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔
    (_ ∧ _) ∧ _ ∧ (_ ∧ _ ∧ _ ∧ _) ∧ gaussPivotWindow false (fun j => MvPolynomial.eval x (Q j)) ∧
      originalGaussStopWindow (fun j => MvPolynomial.eval x (T j))
  rw [hQ,hT]
  simp only [mem_setOf_eq,hRead,Function.comp_def]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
    refine ⟨⟨?_,?_⟩,?_,⟨h3,h4,h5,h6⟩,h7,h8⟩
    · change 0 ≤ MvPolynomial.eval x (s 0)
      rw [hRead]
      exact h0
    · change (∑ j : MonomialIndex k, (x (.inl (.inr j)))^2) ≤ (MvPolynomial.eval x (s 0))^2
      rw [hRead]
      exact h1
    · intro j
      change x (.inr j) ≤ MvPolynomial.eval x (s 1) ∧ -x (.inr j) ≤ MvPolynomial.eval x (s 1)
      rw [hRead]
      exact ⟨(h2 j).2,by simpa only [neg_neg] using neg_le_neg (h2 j).1⟩
  · rintro ⟨⟨h0,h1⟩,h2,⟨h3,h4,h5,h6⟩,h7,h8⟩
    change 0 ≤ MvPolynomial.eval x (s 0) at h0
    change (∑ j : MonomialIndex k, (x (.inl (.inr j)))^2) ≤ (MvPolynomial.eval x (s 0))^2 at h1
    rw [hRead] at h0 h1
    refine ⟨h0,h1,?_,h3,h4,h5,h6,h7,h8⟩
    intro j
    have hx := h2 j
    change x (.inr j) ≤ MvPolynomial.eval x (s 1) ∧ -x (.inr j) ≤ MvPolynomial.eval x (s 1) at hx
    rw [hRead] at hx
    exact ⟨by simpa only [neg_neg] using neg_le_neg hx.2,hx.1⟩

def gaussStoppedQuadraticFamily (k n : ℕ)
    (bound : GaussModelBoundCoordinates → MvPolynomial (GaussCutPhaseParam k) ℝ) : GaussRQModelFamily k :=
  gaussQuadraticFamilyWithWindow k (gaussStoppedModelWindow n bound)

theorem gauss_stoppedQuadraticFamily_definable (k n : ℕ)
    (bound : GaussModelBoundCoordinates → MvPolynomial (GaussCutPhaseParam k) ℝ) :
    (univ : Set ℝ).Definable Language.ring (gaussStoppedQuadraticFamily k n bound) :=
  gauss_quadratic_family_definable k _ (gauss_stoppedModelWindow_definable n bound)

/-- The closed centered stopped comparator realization of I845. -/
theorem published_paperI_gauss_stopped_assignment {k m : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (hBez : PublishedBivariateNonsingularBezout)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition) (hCover : PublishedFiniteConnectedCover)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hPlain : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) (N B₀ e E : ℕ)
    (bounds : GaussModelBoundCoordinates → MvPolynomial (GaussCutPhaseParam k) ℝ) :
    let Wref := gaussStoppedModelWindow (m-1) bounds
    let family := gaussQuadraticFamilyWithWindow k Wref
    ∃ C : ℕ, 0 < C ∧
    ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Fintype ι]
      (F : Ω → CoefficientSpace k) (B : PositiveFrame) (D d : Fin 3 → ℝ)
      (s : OriginalGaussWindowBounds) (δ P Λ d₁ : ℝ)
      (point root : Ω → ι → OriginalGaussPlane) (active : Ω → ι → Prop) (fixed : ι → Fin 6 → ℝ),
    2 ≤ P → 0 ≤ Λ → (∀ i, 0 < d i) → 0 < δ →
    OriginalGaussWindowMargins s δ → s.launchNorm ≤ P^B₀ → (P^B₀)⁻¹ ≤ δ →
    0 < d₁ → d₁ ≤ 1 → (∀ i, 0 < D i) → (∀ i, (D i)⁻¹ ≤ 2*d₁⁻¹) → B.val = Matrix.diagonal D →
    let T := P^(B₀+5)*d₁⁻¹
    Measurable F → (∀ i, Measurable (fun ω => point ω i)) → (∀ i, Measurable (fun ω => root ω i)) →
    (∀ i, MeasurableSet {ω | active ω i}) →
    (∀ ω i, active ω i → gaussOriginalInner (F ω) (m-1) 0 B d s
        (gaussModelsAt family (gaussCutPhaseParams (F ω) 0 B s d 0 0 0 T)) (point ω i) (root ω i) ∧
      relativeMatrixSize
        (originalGaussLiftFrame (n := m-1) (F ω) (point ω i) (root ω i)) (fixed i) ≤ P^e) →
    (∀ i S, (2:ℝ) ≤ S → ((Finset.univ.filter (fun j =>
      ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ S)).card : ℝ) ≤ Λ*S^E) →
    ∃ (Piece : Type) (Assign : Ω → ι → Piece → Prop) (data : Piece → GaussCommonPieceData Ω),
      (∀ i p, MeasurableSet {ω | Assign ω i p}) ∧
      (∀ ω i, active ω i → ∃! p, Assign ω i p) ∧
      (∀ ω i p, Assign ω i p → active ω i) ∧
      ∀ ω, {p : Piece | ∃ i, Assign ω i p}.Finite ∧
        ({p : Piece | ∃ i, Assign ω i p}.ncard : ℝ) ≤ P^C*(planarLogSize T)^C ∧
        ∀ p i, Assign ω i p →
          let D := data p
          let L := D.L ω
          let W := D.W ω
          let strip := D.strip.strip ω D.stripWidth
          1 ≤ W ∧ W ≤ L ∧ MeasurableSet strip ∧ D.S ω/P^C ≤ volume.real strip ∧
          D.strip.PhysicalPreparedAt N (P^C) L ω ∧
          {j | Assign ω j p}.Finite ∧ ({j | Assign ω j p}.ncard : ℝ) ≤ P^C*Λ*D.S ω ∧
          IsOpen (D.chartDomain ω) ∧ ContinuousOn (D.root ω) (D.chartDomain ω) ∧
          D.root ω (point ω i) = root ω i ∧
          strip ⊆ (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' (D.chartDomain ω) ∧ strip ⊆ D.endpointRegion ω ∧
          (∀ z ∈ strip, let a := (WithLp.equiv 2 (Fin 2 → ℝ)) z
            D.root ω a ∈ originalGaussRegularRootSet (F ω) (m-1) (a 0) (a 1) ∧
            gaussOriginalOuter (F ω) (m-1) 0 B d s
              (gaussModelsAt family (gaussCutPhaseParams (F ω) 0 B s d 0 0 0 T)) a (D.root ω a)) ∧
          let S := originalGaussCandidateProjection (fun _ : Unit => fixed i)
            (fun _ => {g | originalGaussProjection g ∈ D.endpointRegion ω})
          volume S ≤ ENNReal.ofReal (P^C*L^2) ∧ volume S ≠ ⊤ ∧ volume.real S ≤ P^C*L^2 :=
  published_paperI_gauss_assignment hm hmk hBez hDD hCAD hCell hCover hHardt hPlain hQE hPiece hMono N B₀ e E
    (gaussStoppedModelWindow (m-1) bounds) (gauss_stoppedModelWindow_definable (m-1) bounds)

end PaperI
