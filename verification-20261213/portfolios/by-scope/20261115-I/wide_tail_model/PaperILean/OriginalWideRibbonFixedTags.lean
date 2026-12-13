import PaperILean.OriginalWideRibbonNativeBoxes
import PaperILean.OriginalWideRibbonNativeFibers

/-! The fixed tagged atlas consists of its polynomial, native coefficient
map, canonical graph and exact physical output box. The fiber bound applies
to the very domain used for the tagged Haar image. -/

noncomputable section
namespace PaperI.WideRibbon
open Set MeasureTheory Filter NullSlice OrderMSlice OrderMIncidence MvPolynomial
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open ParentLift DerivativeAtlasClosure
open scoped Topology ENNReal Matrix

structure WideTagContext (k m : ℕ) (hm : 2≤m) (hk : m+2≤k) where
  w : ℝ
  H : ℝ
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

structure WideNativeAtlas (k D : ℕ) where
  raw : CoefficientSpace k → CoefficientSpace k
  graph : CoefficientSpace k × Tangent → ℝ
  slots : GraphRows false D ↪ MonomialIndex k
  rowWidth : MonomialIndex k → ℝ
  seed : SeedPolynomial
  seed_center : coeff 0 seed=0
  graph_rows : ∀ F a, raw F (slots a) =
    graphTaylorReadout ((fun v => graph (F,v)) ∘ shearCoordinates seed) a

def baseWideNativeAtlas {k : ℕ} (hD : 6≤k) (w H : ℝ)
    (a : SeedOrder k → ℤ) (t : ℝ) : WideNativeAtlas k k where
  raw := baseAtlas k hD false (shearCoordinates (fixedWideSeedPolynomial 1 w H a t)) (centeredGraphRoot k)
  graph := centeredGraphRoot k ∘ baseParentParameters k
  slots := baseWideGraphSlots k hD
  rowWidth := baseWideRowWidth k hD w H
  seed := fixedWideSeedPolynomial 1 w H a t
  seed_center := fixedWideSeedPolynomial_center 1 w H a t
  graph_rows := baseAtlas_graph_slots hD _

def liftedWideNativeAtlas {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) (w H : ℝ)
    (a : SeedOrder k → ℤ) (t : ℝ) : WideNativeAtlas k (k-r) where
  raw := let ψ := shearCoordinates (fixedWideSeedPolynomial 1 w H a t)
    parentAtlas k r hr (derivativeAtlas k r hrk hD false ψ (centeredGraphRoot (k-r)))
      (centeredGraphRoot (k-r) ∘ graphParameters k r hrk) ψ
  graph := centeredGraphRoot (k-r) ∘ liftedParentParameters k r hr hrk
  slots := liftedWideGraphSlots k r hr hrk hD
  rowWidth := liftedWideRowWidth k r hr hrk hD w H
  seed := fixedWideSeedPolynomial 1 w H a t
  seed_center := fixedWideSeedPolynomial_center 1 w H a t
  graph_rows := liftedAtlas_graph_slots hr hrk hD _

def WideNativeAtlas.box {k m D : ℕ} {hm : 2≤m} {hk : m+2≤k}
    (T : WideTagContext k m hm hk) (hD : 6≤D) (A : WideNativeAtlas k D) :
    Set (FreeCoordinates (rowIndex .null hm (by omega : m+1≤k))) :=
  wideOutputBox (rowIndex .null hm (by omega : m+1≤k)) hD A.slots T.K A.rowWidth

def WideNativeAtlas.domain {k m D : ℕ} {hm : 2≤m} {hk : m+2≤k}
    (T : WideTagContext k m hm hk) (hD : 6≤D) (A : WideNativeAtlas k D) :
    Set (FreeCoordinates (rowIndex .null hm (by omega : m+1≤k))) :=
  tagPositiveDetDomain (rowIndex .null hm (by omega : m+1≤k)) m (2*D+1) A.raw A.graph (A.box T hD)
    (tagSlicedOutput hm (by omega : m+1≤k) hD A.raw A.slots A.seed) T.η T.δ T.Bstar

theorem WideNativeAtlas.regular {k m D : ℕ} {hm : 2≤m} {hk : m+2≤k}
    (T : WideTagContext k m hm hk) (hD : 6≤D) (A : WideNativeAtlas k D)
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

def WideNativeAtlas.pointFactor {k m D : ℕ} {hm : 2≤m} {hk : m+2≤k}
    (T : WideTagContext k m hm hk) (hD : 6≤D) (A : WideNativeAtlas k D)
    (hFib : ∀ y, ((zeroNormal (rowIndex .null hm (by omega : m+1≤k)) '' A.domain T hD) ∩
      A.raw ⁻¹' {y}).encard≤T.Nfib) : PointFactorInputs k m .null hm (by omega) :=
  actualWideFixedTag hm hk hD A.raw A.graph A.slots A.seed A.seed_center (A.box T hD)
    (wideOutputBox_measurable _ hD A.slots T.K A.rowWidth)
    T.candidate T.candidate_measurable T.candidateArea T.candidateArea_upper
    T.window T.window_measurable T.η T.δ T.Bstar T.η_pos T.δ_pos T.Nfib A.graph_rows hFib

theorem WideNativeAtlas.pointFactor_data {k m D : ℕ} {hm : 2≤m} {hk : m+2≤k}
    (T : WideTagContext k m hm hk) (hD : 6≤D) (A : WideNativeAtlas k D)
    (hFib : ∀ y, ((zeroNormal (rowIndex .null hm (by omega : m+1≤k)) '' A.domain T hD) ∩
      A.raw ⁻¹' {y}).encard≤T.Nfib) :
    let X := A.pointFactor T hD hFib
    X.S = wideTagIncidence (rowIndex .null hm (by omega : m+1≤k)) (A.domain T hD) T.candidate T.window ∧
    X.outputBox = A.box T hD ∧ X.originalWindow = T.window ∧ X.candidateArea = T.candidateArea ∧
    X.lowerJacobian = T.δ / (((m-1).factorial:ℝ)/T.η)^4 ∧ X.multiplicity = T.Nfib := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem base_native_atlas_fibers {k : ℕ} (hD : 6≤k) (hk : 2+2≤k)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (T : WideTagContext k 2 (by decide) hk) (a : SeedOrder k → ℤ) (t : ℝ),
      let A := baseWideNativeAtlas hD T.w T.H a t
      ∀ y, ((zeroNormal (rowIndex .null (by decide : 2≤2) (by omega : 2+1≤k)) '' A.domain T hD) ∩
        A.raw ⁻¹' {y}).encard≤N := by
  obtain ⟨N,hN⟩ := base_wide_fixed_fibers hD hCells hHardt hQE
  refine ⟨N,?_⟩
  intro T a t
  dsimp only
  let A := baseWideNativeAtlas hD T.w T.H a t
  exact hN 1 T.w T.H a t _ (by rintro _ ⟨u,hu,rfl⟩; exact A.regular T hD u hu)

theorem lifted_native_atlas_fibers {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) (hk : r+2+2≤k)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (T : WideTagContext k (r+2) (by omega) hk) (a : SeedOrder k → ℤ) (t : ℝ),
      let A := liftedWideNativeAtlas hr hrk hD T.w T.H a t
      ∀ y, ((zeroNormal (rowIndex .null (by omega : 2≤r+2) (by omega : r+2+1≤k)) '' A.domain T hD) ∩
        A.raw ⁻¹' {y}).encard≤N := by
  obtain ⟨N,hN⟩ := lifted_wide_fixed_fibers hr hrk hD hord hCells hHardt hQE
  refine ⟨N,?_⟩
  intro T a t
  dsimp only
  let A := liftedWideNativeAtlas hr hrk hD T.w T.H a t
  exact hN 1 T.w T.H a t _ (by rintro _ ⟨u,hu,rfl⟩; exact A.regular T hD u hu)

end PaperI.WideRibbon
