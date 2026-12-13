import PaperILean.VerticalRibbonTagMatrix
import PaperILean.VerticalRibbonBoxes
import PaperILean.VerticalRibbonNativeFibers

noncomputable section
namespace PaperI.VerticalRibbon

open Set MeasureTheory Filter NullSlice OrderMSlice OrderMIncidence MvPolynomial WideRibbon
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open ParentLift DerivativeAtlasClosure
open scoped Topology ENNReal Matrix

structure VerticalTagContext (k m : ℕ) (hm : 2≤m) (hk : m+2≤k) where
  W : ℝ
  L : ℝ
  K : ℝ
  candidate : Set Center
  candidate_measurable : MeasurableSet candidate
  candidateArea : ℝ≥0∞
  candidateArea_upper : volume candidate≤candidateArea
  window : Set (CoefficientSpace k)
  window_measurable : MeasurableSet window
  η : ℝ
  δ : ℝ
  Bstar : ℝ
  η_pos : 0<η
  δ_pos : 0<δ
  Nfib : ℕ

structure VerticalNativeAtlas (k D : ℕ) (w : Bool) where
  raw : CoefficientSpace k → CoefficientSpace k
  graph : CoefficientSpace k × Tangent → ℝ
  slots : GraphRows w D ↪ MonomialIndex k
  rowWidth : MonomialIndex k → ℝ
  seed : SeedPolynomial
  seed_center : coeff 0 seed=0
  matrix : Matrix (GraphRows w D) (GraphRows w D) ℝ
  matrix_det : matrix.det=1
  graph_rows : ∀ F, ContDiffAt ℝ (2*D : ℕ) (fun v => graph (F,v)) 0 →
    ∀ a : GraphRows w D, restoreVerticalLowerRow a=true →
      (matrix *ᵥ fun b => raw F (slots b)) a =
        spatialTaylorCoeff a.val.val.2.2 a.val.val.2.1 (fun v => graph (F,v))

def baseVerticalNativeAtlas {k J : ℕ} (hD : 6≤k) (w : Bool) (hJ : 1≤J) (W L : ℝ)
    (a : SeedOrder J → ℤ) (t : ℝ) : VerticalNativeAtlas k k w where
  raw := baseAtlas k hD w (verticalCoordinates (fixedWideSeedPolynomial 1 W L a t)) (centeredGraphRoot k)
  graph := centeredGraphRoot k ∘ baseParentParameters k
  slots := baseVerticalGraphSlots w k hD
  rowWidth := baseVerticalRowWidth w k hD L W (rounded 1 W L a (.inl ()) + t*W/L)
  seed := fixedWideSeedPolynomial 1 W L a t
  seed_center := fixedWideSeedPolynomial_center 1 W L a t
  matrix := verticalTagMatrix k w (fixedWideSeedPolynomial 1 W L a t) (rounded 1 W L a (.inl ()) + t*W/L)
  matrix_det := verticalTagMatrix_det _ _ _ _
  graph_rows := by
    intro F hc a' hRest
    rw [funext (baseAtlas_vertical_graph_slots hD w _ F)]
    have h := congrFun (verticalTagMatrix_readout hD w hJ 1 W L a t _ hc) a'
    simpa only [hRest,if_true] using h

def liftedVerticalNativeAtlas {k r J : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (w : Bool) (hJ : 1≤J) (W L : ℝ) (a : SeedOrder J → ℤ) (t : ℝ) : VerticalNativeAtlas k (k-r) w where
  raw := let ψ := verticalCoordinates (fixedWideSeedPolynomial 1 W L a t)
    parentAtlas k r hr (derivativeAtlas k r hrk hD w ψ (centeredGraphRoot (k-r)))
      (centeredGraphRoot (k-r) ∘ graphParameters k r hrk) ψ
  graph := centeredGraphRoot (k-r) ∘ liftedParentParameters k r hr hrk
  slots := liftedVerticalGraphSlots w k r hr hrk hD
  rowWidth := liftedVerticalRowWidth w k r hr hrk hD L W (rounded 1 W L a (.inl ()) + t*W/L)
  seed := fixedWideSeedPolynomial 1 W L a t
  seed_center := fixedWideSeedPolynomial_center 1 W L a t
  matrix := verticalTagMatrix (k-r) w (fixedWideSeedPolynomial 1 W L a t) (rounded 1 W L a (.inl ()) + t*W/L)
  matrix_det := verticalTagMatrix_det _ _ _ _
  graph_rows := by
    intro F hc a' hRest
    rw [funext (liftedAtlas_vertical_graph_slots hr hrk hD w _ F)]
    have h := congrFun (verticalTagMatrix_readout hD w hJ 1 W L a t _ hc) a'
    simpa only [hRest,if_true] using h

def VerticalNativeAtlas.box {k m D : ℕ} {w : Bool} {hm : 2≤m} {hk : m+2≤k}
    (T : VerticalTagContext k m hm hk) (hD : 6≤D) (A : VerticalNativeAtlas k D w) :
    Set (FreeCoordinates (rowIndex .null hm (by omega : m+1≤k))) :=
  verticalOutputBox (rowIndex .null hm (by omega : m+1≤k)) hD A.slots T.K A.rowWidth

def VerticalNativeAtlas.domain {k m D : ℕ} {w : Bool} {hm : 2≤m} {hk : m+2≤k}
    (T : VerticalTagContext k m hm hk) (hD : 6≤D) (A : VerticalNativeAtlas k D w) :
    Set (FreeCoordinates (rowIndex .null hm (by omega : m+1≤k))) :=
  tagPositiveDetDomain (rowIndex .null hm (by omega : m+1≤k)) m (2*D+1) A.raw A.graph (A.box T hD)
    (verticalTagSlicedOutput hm (by omega : m+1≤k) hD A.raw A.slots A.matrix) T.η T.δ T.Bstar

theorem VerticalNativeAtlas.regular {k m D : ℕ} {w : Bool} {hm : 2≤m} {hk : m+2≤k}
    (T : VerticalTagContext k m hm hk) (hD : 6≤D) (A : VerticalNativeAtlas k D w)
    (u) (hu : u∈A.domain T hD) :
    let F := zeroNormal (rowIndex .null hm (by omega : m+1≤k)) u
    WideRegularPoint m F ∧ (fderiv ℝ A.raw F).det≠0 := by
  let F := zeroNormal (rowIndex .null hm (by omega : m+1≤k)) u
  let c := fun v : Tangent => A.graph (F,v)
  have hp : 0 < |originalNormalPhase F m 0| := T.η_pos.trans_le hu.2.2.1
  have hκ := abs_pos.mp hp
  have hΓ : ContDiffAt ℝ 3 A.graph (F,0) :=
    hu.1.2.1.of_le (by exact_mod_cast (show 3≤2*D+1 by omega))
  obtain ⟨hc,hc1,hzz⟩ := widePhysical_flat_graph hm (by omega) A.graph u hΓ hu.2.1 hu.1.2.2 hκ
  have hC : Tendsto (fun v : Tangent => (F,v)) (𝓝 0) (𝓝 (F,0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hEq : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1]=0 :=
    hC.eventually hu.1.2.2
  exact ⟨⟨c,hc.of_le (by norm_num),hu.2.1,hc1,hzz,hEq,hκ⟩,
    abs_pos.mp (T.δ_pos.trans_le hu.2.2.2.1)⟩

def VerticalNativeAtlas.pointFactor {k m D : ℕ} {w : Bool} {hm : 2≤m} {hk : m+2≤k}
    (T : VerticalTagContext k m hm hk) (hD : 6≤D) (A : VerticalNativeAtlas k D w)
    (hFib : ∀ y, ((zeroNormal (rowIndex .null hm (by omega : m+1≤k)) '' A.domain T hD) ∩
      A.raw ⁻¹' {y}).encard≤T.Nfib) : PointFactorInputs k m .null hm (by omega) :=
  actualVerticalFixedTag hm hk hD A.raw A.graph A.slots A.matrix A.matrix_det (A.box T hD)
    (symmetricOutputBox_measurable _)
    T.candidate T.candidate_measurable T.candidateArea T.candidateArea_upper
    T.window T.window_measurable T.η T.δ T.Bstar T.η_pos T.δ_pos T.Nfib A.graph_rows hFib

theorem VerticalNativeAtlas.pointFactor_data {k m D : ℕ} {w : Bool} {hm : 2≤m} {hk : m+2≤k}
    (T : VerticalTagContext k m hm hk) (hD : 6≤D) (A : VerticalNativeAtlas k D w)
    (hFib : ∀ y, ((zeroNormal (rowIndex .null hm (by omega : m+1≤k)) '' A.domain T hD) ∩
      A.raw ⁻¹' {y}).encard≤T.Nfib) :
    let X := A.pointFactor T hD hFib
    X.S = wideTagIncidence (rowIndex .null hm (by omega : m+1≤k)) (A.domain T hD) T.candidate T.window ∧
    X.outputBox = A.box T hD ∧ X.originalWindow = T.window ∧ X.candidateArea = T.candidateArea ∧
    X.lowerJacobian = T.δ / (((m-1).factorial:ℝ)/T.η)^4 ∧ X.multiplicity = T.Nfib := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem base_vertical_atlas_fibers {k J : ℕ} (hD : 6≤k) (hk : 2+2≤k) (w : Bool) (hJ : 1≤J)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (T : VerticalTagContext k 2 (by decide) hk) (a : SeedOrder J → ℤ) (t : ℝ),
      let A := baseVerticalNativeAtlas hD w hJ T.W T.L a t
      ∀ y, ((zeroNormal (rowIndex .null (by decide : 2≤2) (by omega : 2+1≤k)) '' A.domain T hD) ∩
        A.raw ⁻¹' {y}).encard≤N := by
  obtain ⟨N,hN⟩ := base_vertical_fixed_fibers hD w hJ hCells hHardt hQE
  refine ⟨N,?_⟩
  intro T a t
  dsimp only
  let A := baseVerticalNativeAtlas hD w hJ T.W T.L a t
  exact hN 1 T.W T.L a t _ (by rintro _ ⟨u,hu,rfl⟩; exact A.regular T hD u hu)

theorem lifted_vertical_atlas_fibers {k r J : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) (hk : r+2+2≤k) (w : Bool) (hJ : 1≤J)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (T : VerticalTagContext k (r+2) (by omega) hk) (a : SeedOrder J → ℤ) (t : ℝ),
      let A := liftedVerticalNativeAtlas hr hrk hD w hJ T.W T.L a t
      ∀ y, ((zeroNormal (rowIndex .null (by omega : 2≤r+2) (by omega : r+2+1≤k)) '' A.domain T hD) ∩
        A.raw ⁻¹' {y}).encard≤N := by
  obtain ⟨N,hN⟩ := lifted_vertical_fixed_fibers hr hrk hD hord w hJ hCells hHardt hQE
  refine ⟨N,?_⟩
  intro T a t
  dsimp only
  let A := liftedVerticalNativeAtlas hr hrk hD w hJ T.W T.L a t
  exact hN 1 T.W T.L a t _ (by rintro _ ⟨u,hu,rfl⟩; exact A.regular T hD u hu)

end PaperI.VerticalRibbon
