import PaperILean.Nov18CollarAssignmentWidth
import PaperILean.Nov18OriginalNullEvents

noncomputable section
namespace PaperI.SurfaceAssembly

open Set MeasureTheory CommonNullAssignment BoundedCharacteristic
open scoped ENNReal BigOperators

/-- A fixed real isotropic chart, with its original joint polynomial family,
normal order, and conditioning powers chosen before the stopping scale. -/
structure NullChartFormat (k : ℕ) where
  σ : Type
  finite : Fintype σ
  family : OriginalNullFamily k σ
  order : ℕ
  order_low : 2≤order
  order_high : order≤k/2
  K : ℕ
  mPow : ℕ
  scalePow : ℕ
  ratePow : ℕ
  widthPow : ℕ
  sizePow : ℕ
  physPow : ℕ
  qPow : ℕ
  compPow : ℕ
  Cf : ℕ
  normPow : ℕ
  radiusPow : ℕ
  areaPow : ℕ
  framePow : ℕ
  packPow : ℕ
  C₀ : ℝ
  cutPow : ℝ
  cutoff_nonneg : 0≤C₀
  amplitudePow : ℕ
  pivotPow : ℕ
  slopePow : ℕ
  windowPow : ℕ

abbrev NullChartFormat.parameters {k : ℕ} (C : NullChartFormat k) :=
  NullScalarParameters k C.σ → ℝ

/-- Physical data precede the entire assignment and selection of a fixed label. -/
structure NullChartInput {k : ℕ} (C : NullChartFormat k) (ι : Type) [DecidableEq ι]
    (P : ℝ) (fixed : ι→Fin 6→ℝ) where
  m₀ : ℝ
  τ : ℝ
  M : ℝ
  δ : ℝ
  c : ℝ
  CP : ℝ
  cR : ℝ
  d₁ : ℝ
  D : Fin 3→ℝ
  Λ : ℝ
  U : ℝ
  B : ℝ
  localScale : OriginalNullLocalScaleInput P m₀ τ M δ c CP cR C.C₀ C.cutPow
    C.K C.mPow C.scalePow C.ratePow C.widthPow C.sizePow
  rq : OriginalNullRQInput C.family P d₁ D C.physPow C.qPow
  labels : Finset ι
  rep : C.parameters→ι→Plane
  core : OriginalNullCoreInput C.family P δ M Λ U B C.ratePow C.compPow C.Cf C.normPow
    C.radiusPow C.areaPow C.framePow C.packPow labels rep fixed
  amplitude_bound : U≤P^C.amplitudePow
  curvature_bound : B≤P^C.amplitudePow

namespace NullChartInput
variable {k : ℕ} {C : NullChartFormat k} {ι : Type} [DecidableEq ι] {P : ℝ}
    {fixed : ι→Fin 6→ℝ} (X : NullChartInput C ι P fixed)

abbrev coordPow := C.physPow+C.qPow+5
abbrev RQassignment (z : ℕ) :=
  OriginalCommonNullAssignment C.family P X.δ X.M (P^(coordPow (C:=C))*X.d₁⁻¹) X.Λ X.U X.B X.d₁
    (2*k+1) z C.ratePow C.compPow C.Cf C.normPow C.radiusPow C.areaPow C.framePow C.packPow
    (coordPow (C:=C)) X.labels X.rep fixed (X.rq.model X.localScale.P_ge X.core)

def sheet (_X : NullChartInput C ι P fixed) (p : C.parameters) : Prop :=
  CollarH3.NullSheetData C.order (p ∘ Sum.inl) (C.family.E p) (C.family.root p)
    (C.family.slope p) P C.pivotPow C.slopePow

def pointBounds (_X : NullChartInput C ι P fixed) (J : CoefficientSpace k) (i : ι) : Prop :=
  let F := originalUpperCoefficientPullback J (fixed i)
  coefficientEuclideanNorm F≤P^C.windowPow ∧
  (P^C.windowPow)⁻¹≤originalHaarPhysicalLeastSingularValue .H0 F ∧
  (P^C.windowPow)⁻¹≤originalHaarPhysicalLeastSingularValue .H3 F

end NullChartInput

structure NullChartAssignment {k : ℕ} {C : NullChartFormat k} {ι : Type} [DecidableEq ι]
    {P : ℝ} {fixed : ι→Fin 6→ℝ} (X : NullChartInput C ι P fixed) where
  budget : ℕ
  run : X.RQassignment budget
  readout : AssignmentHasUniformParabolicReadout run C.sizePow C.K
  local_width : ∀ p j,(run.piece p j).Nonempty →
    (run.route j p=.cap ∨ run.route j p=.transverseCollar) → (run.tag j p).2=roundedDyadicScale X.m₀

def NullChartAssignment.phases {k : ℕ} {C : NullChartFormat k} {ι : Type} [DecidableEq ι]
    {P : ℝ} {fixed : ι→Fin 6→ℝ} {X : NullChartInput C ι P fixed} (R : NullChartAssignment X)
    (source : Set C.parameters) (i : ι) (A : NullScale) : Set (CoefficientSpace k) :=
  originalNullEvent R.run source i A (fun _ => True)

end PaperI.SurfaceAssembly
