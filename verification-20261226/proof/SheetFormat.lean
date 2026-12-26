import CapScale
import ActualTangents
import ThinNullCore
import ThinSplit

/-! Fixed format before the requested defect. For a key in the marked
branch, the very same selected representative lies in the active core
and has the required normalization in its original frame. -/
noncomputable section
namespace PaperI.Incidence
open Set FullParentCore FullParentCore.Planar BoundedCharacteristic OriginalNets
open CommonNullAssignment PhysicalFiber ThinSource SurfaceAssembly
open PaperII.QuarticConnection (tangentFrame)
open PaperII.EndpointRangesWhole (fixedEndpointFrame)
open scoped Classical Matrix.L2OpNorm
variable {k m : ℕ} (S : SheetPlan k m)

def SheetPlan.format (c : S.Color) (hQE : PublishedRealSemialgebraicity)
    (hm : 2 ≤ m ∧ m ≤ k/2) (a C : ℕ) : NullChartFormat k where
  σ := Aux
  finite := Fintype.ofFinite _
  family := S.family c hQE
  order := m
  order_low := hm.1
  order_high := hm.2
  K := 1
  mPow := 1
  scalePow := 0
  ratePow := max (S.K+4) (S.L+8)
  widthPow := 2
  sizePow := 1
  physPow := a
  qPow := 0
  compPow := S.L
  Cf := capPower S.L
  normPow := 7+S.L*3
  radiusPow := 0
  areaPow := (capPower S.L+3)+(capPower S.L+3)
  framePow := (7+S.L*3)+capPower S.L+(7+S.L*3)
  packPow := 24
  C₀ := 0
  cutPow := 3
  cutoff_nonneg := le_rfl
  amplitudePow := S.bound
  pivotPow := S.bound
  slopePow := S.bound
  windowPow := C

variable (c : S.Color) (hQE : PublishedRealSemialgebraicity)
    {fixed : ℕ → Gp} (Y : KeySelection S.colors fixed)
    {d ℓ : Fin 3 → ℝ} {P : ℝ} {labels : Finset ℕ} {t : ℕ}

def SheetPlan.regionAt (t : ℕ) (d ℓ : Fin 3 → ℝ) (P : ℝ) :=
  slice k (S.specialize t d ℓ P 0 ∘ Sum.inr)

theorem SheetPlan.in_region (F : CoefficientSpace k) :
    S.specialize t d ℓ P F ∈ (S.regionAt t d ℓ P).region := fun _ => rfl

theorem SheetPlan.region_eq {p : Params k} (hp : p ∈ (S.regionAt t d ℓ P).region) :
    S.specialize t d ℓ P (p ∘ Sum.inl) = p := by
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact (hp i).symm

theorem SheetPlan.height {p : Params k} (hp : p ∈ (S.regionAt t d ℓ P).region) :
    seedHeight (seedAt p) = P^S.L := by
  conv => lhs; rw [← S.region_eq hp]
  rfl

theorem SheetPlan.active_normalize {p : Params k} (hp : p ∈ (S.regionAt t d ℓ P).region)
    (hP : 2 ≤ P) (i : ℕ)
    (hi : i ∈ originalActiveNullLabels (S.family c hQE) labels (Y.rep c)
      (fun p i => keyActive S.colors c p (fixed i)) p) :
    let A := S.family c hQE
    let R := originalAffineHomogeneousMatrix (Y.r c p i)
    (∀ j, |fixedEndpointFrame (fixed i) (A.root p) (A.slope p) (Y.rep c p i) j| ≤ P^S.L) ∧
    (IsUnit (originalAffineHomogeneousMatrix (fixed i)).det ∧ IsUnit R.det) ∧
    (‖R‖ ≤ P^(7+S.L*3) ∧ ‖R⁻¹‖ ≤ P^(7+S.L*3)) ∧
    originalAffineHomogeneousMatrix (tangentFrame (A.root p) (A.slope p) (Y.rep c p i)) =
      originalAffineHomogeneousMatrix (fixed i)*R := by
  have ha : keyActive S.colors c p (fixed i) := (Finset.mem_filter.mp hi).2.1
  have h := Y.normalize c p i ha hP (S.height hp)
  dsimp only at h
  rw [tag_tangent S.colors c p (center_inside _ _ _ (Y.center c p i ha))] at h
  exact h

theorem SheetPlan.mark_active {p : Params k} (hp : p ∈ (S.regionAt t d ℓ P).region)
    {i : ℕ} (hi : i ∈ labels) (ha : keyActive S.colors c p (fixed i)) :
    i ∈ originalActiveNullLabels (chart hQE (S.family c hQE) (S.regionAt t d ℓ P))
      labels (Y.rep c) (fun p i => keyActive S.colors c p (fixed i)) p := by
  apply (active_iff hQE).mpr
  refine ⟨Finset.mem_filter.mpr ⟨hi,ha,?_⟩,hp⟩
  rw [(S.family_read c hQE p).1]
  exact Y.center c p i ha

#print axioms SheetPlan.active_normalize
#print axioms SheetPlan.mark_active
end PaperI.Incidence
