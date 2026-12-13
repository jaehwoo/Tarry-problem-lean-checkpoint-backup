import PaperILean.CommonNullPrecutReindex
import PaperILean.CommonNullCenteredRoutes

/-! The supplied original null chart and its geometric comparison windows.
All objects are given on the full parent coefficient space. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory Filter MvPolynomial
open scoped ContDiff Matrix.L2OpNorm ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar PaperII.EndpointRangesWhole
open PaperII.QuarticConnection (tangentFrame)
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

abbrev NullDefinable {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

structure OriginalNullFamily (k : ℕ) (σ : Type) where
  core : SideGraph (NullScalarParameters k σ)
  outer : SideGraph (NullScalarParameters k σ)
  root : (NullScalarParameters k σ → ℝ) → Plane → ℝ
  slope : (NullScalarParameters k σ → ℝ) → Plane → ℝ
  rate : (NullScalarParameters k σ → ℝ) → Plane → ℝ
  retains : (NullScalarParameters k σ → ℝ) → Plane → Prop
  rootGraph : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)
  rateGraph : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ)
  core_format : HasPolynomialSignDescription core
  outer_definable : NullDefinable outer
  slope_format : HasPolynomialSignDescription (CorridorBands.fieldGraph slope)
  rate_definable : NullDefinable rateGraph
  root_definable : NullDefinable rootGraph
  cap_slope_definable : NullDefinable (selectedFunctionGraph (capOrderedCell outer)
    (fun x => fun _ : Unit => slope (x ∘ Sum.inl) (ShortProjectionCaps.planarPoint (x ∘ Sum.inr))))
  joint_field_format : HasPolynomialSignDescription (ShortProjectionCaps.jointFieldGraph (capOrderedCell outer) slope rate)
  root_exact : ∀ p, RealizesOn rootGraph p (root p) (CorridorBands.planeFiber outer p)
  rate_exact : ∀ p, RealizesOn rateGraph p (rate p) (CorridorBands.planeFiber outer p)

namespace OriginalNullFamily

abbrev A {k : ℕ} {σ : Type} (F : OriginalNullFamily k σ) (p : NullScalarParameters k σ → ℝ) : Set Plane :=
  CorridorBands.planeFiber F.core p

abbrev E {k : ℕ} {σ : Type} (F : OriginalNullFamily k σ) (p : NullScalarParameters k σ → ℝ) : Set Plane :=
  CorridorBands.planeFiber F.outer p

def precutField {k : ℕ} {σ : Type} (F : OriginalNullFamily k σ) :
    Set (((NullScalarParameters k σ ⊕ Unit) ⊕ Fin 4) → ℝ) :=
  {q | q ∘ Sum.map Sum.inl id ∈ ShortProjectionCaps.jointFieldGraph (capOrderedCell F.outer) F.slope F.rate}

theorem precutField_definable {k : ℕ} {σ : Type} [Finite σ] (F : OriginalNullFamily k σ) :
    NullDefinable F.precutField :=
  (hasPolynomialSignDescription_definable F.joint_field_format).preimage_comp _

theorem precutField_exact {k : ℕ} {σ : Type} (F : OriginalNullFamily k σ)
    (p : NullScalarParameters k σ → ℝ) (T : ℝ) (q : Fin 4 → ℝ) :
    Sum.elim (Sum.elim p (fun _ : Unit => T)) q∈F.precutField ↔
      q∈ShortProjectionCaps.fieldGraph (F.E p) (F.slope p) (F.rate p) := by
  have he : Sum.elim (Sum.elim p (fun _ : Unit => T)) q ∘ Sum.map Sum.inl id=Sum.elim p q := by
    funext i
    cases i <;> rfl
  change (_ ∘ Sum.map Sum.inl id)∈ShortProjectionCaps.jointFieldGraph (capOrderedCell F.outer) F.slope F.rate ↔ _
  rw [he]
  have h := capOrderedCell_fiber F.outer p
  change (q 0,q 1)∈ShortProjectionCaps.planeFiber (capOrderedCell F.outer) p ∧
      q 2=F.slope p (q 0,q 1) ∧ q 3=F.rate p (q 0,q 1) ↔
    (q 0,q 1)∈F.E p ∧ q 2=F.slope p (q 0,q 1) ∧ q 3=F.rate p (q 0,q 1)
  rw [h]

def slopeReadoutGraph {k : ℕ} {σ : Type} (F : OriginalNullFamily k σ) :
    Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ) :=
  {q | q ∘ Sum.elim Sum.inl ![Sum.inr 1,Sum.inr 0,Sum.inr 2] ∈ CorridorBands.fieldGraph F.slope}

theorem slopeReadout_definable {k : ℕ} {σ : Type} [Finite σ] (F : OriginalNullFamily k σ) :
    NullDefinable F.slopeReadoutGraph := (hasPolynomialSignDescription_definable F.slope_format).preimage_comp _

theorem slope_exact {k : ℕ} {σ : Type} (F : OriginalNullFamily k σ) (p : NullScalarParameters k σ → ℝ) :
    RealizesOn F.slopeReadoutGraph p (F.slope p) (F.E p) := by
  intro x hx y
  rfl

end OriginalNullFamily

def originalActiveNullLabels {k : ℕ} {σ ι : Type} [DecidableEq ι]
    (F : OriginalNullFamily k σ) (labels : Finset ι)
    (rep : (NullScalarParameters k σ → ℝ) → ι → Plane)
    (selected : (NullScalarParameters k σ → ℝ) → ι → Prop) (p : NullScalarParameters k σ → ℝ) : Finset ι := by
  classical
  exact labels.filter (fun i => selected p i ∧ rep p i∈F.A p)

structure OriginalNullLocalScaleInput
    (P m τ M δ c CP cR : ℝ) (C₀ cutPow : ℝ)
    (K mPow scalePow ratePow widthPow sizePow : ℕ) : Prop where
  P_ge : 2≤P
  m_upper : m≤P^mPow
  cutoff_lower : P^scalePow≤τ
  cutoff_le : τ≤m
  wpos : 0<cR
  wupper : cR≤1/4
  wInv : cR⁻¹≤P^widthPow
  ws_bound : 2*widthCutoff P τ C₀≤m
  ws_scale : τ/widthCutoff P τ C₀≤P^scalePow
  high_scale : CP/2≤P^scalePow
  size_comparison : m/τ≤P^sizePow
  cap_width : (P^K)⁻¹*m≤τ
  buffer : τ+6*m+1<M
  δ_nonneg : 0≤δ
  δ_le : δ≤1
  flow_defect : P^ratePow*δ*(2*m)≤Real.log 2
  cubic_defect : P^ratePow*δ*m^3≤1/16
  low_pos : 0<c
  low_upper : c≤1/4
  high_lower : 2≤CP
  cuts : c⁻¹+CP≤P^cutPow

structure OriginalNullScaleInput
    (P m τ M δ T d₁ c CP cR : ℝ) (C₀ cutPow : ℝ)
    (K mPow scalePow ratePow widthPow sizePow coordPow : ℕ) : Prop
    extends OriginalNullLocalScaleInput P m τ M δ c CP cR C₀ cutPow K mPow scalePow ratePow widthPow sizePow where
  T_lower : 2≤T
  d1_pos : 0<d₁
  d1_le : d₁≤1
  rq_bound : T≤P^coordPow*d₁⁻¹

structure OriginalNullCoreInput {k : ℕ} {σ : Type} {ι : Type} [DecidableEq ι]
    (F : OriginalNullFamily k σ) (P δ M Λ U B : ℝ)
    (ratePow compPow Cf normPow rPow aPow fPow packPow : ℕ)
    (labels : Finset ι) (rep : (NullScalarParameters k σ → ℝ) → ι → Plane)
    (fixed : ι → Fin 6 → ℝ) where
  outer_open : ∀ p,IsOpen (F.E p)
  root_smooth : ∀ p,ContDiffOn ℝ ∞ (F.root p) (F.E p)
  slope_smooth : ∀ p,ContDiffOn ℝ ∞ (F.slope p) (F.E p)
  rate_smooth : ∀ p,ContDiffOn ℝ ∞ (F.rate p) (F.E p)
  original_window : ∀ p q,q∈F.E p → coefficientEuclideanNorm
    (originalUpperCoefficientPullback (p ∘ Sum.inl) (tangentFrame (F.root p) (F.slope p) q))≤U
  curvature_window : ∀ p q,q∈F.E p → |derivX (derivX (F.root p)) q|≤B
  U_nonnegative : 0≤U
  B_nonnegative : 0≤B
  core_buffer : ∀ p q,q∈closure (F.A p) → HasACBuffer (F.E p) (F.slope p) q M
  boxes : ∀ p q,q∈F.A p → ShortProjectionCaps.CertifiedBox P δ M ratePow Cf
    (F.E p) (F.slope p) (F.rate p) (tangentFrame (F.root p) (F.slope p)) q
  retains : ∀ p q,q∈F.E p → F.retains p q
  rep_measurable : ∀ i,Measurable (fun p => rep p i)
  branchSelected : (NullScalarParameters k σ → ℝ) → ι → Prop
  branch_borel : ∀ i,MeasurableSet {p | branchSelected p i}
  fixed_comparison : ∀ p i,i∈originalActiveNullLabels F labels rep branchSelected p →
    ∀ j,|fixedEndpointFrame (fixed i) (F.root p) (F.slope p) (rep p i) j|≤P^compPow
  normalize : (NullScalarParameters k σ → ℝ) → ι → ShortProjectionCaps.AffineMatrix
  normalization_inv : ∀ p i,i∈originalActiveNullLabels F labels rep branchSelected p →
    IsUnit (originalAffineHomogeneousMatrix (fixed i)).det ∧ IsUnit (normalize p i).det
  normalization_norm : ∀ p i,i∈originalActiveNullLabels F labels rep branchSelected p →
    ‖normalize p i‖≤P^normPow ∧ ‖(normalize p i)⁻¹‖≤P^normPow
  normalization_eq : ∀ p i,i∈originalActiveNullLabels F labels rep branchSelected p →
    originalAffineHomogeneousMatrix (tangentFrame (F.root p) (F.slope p) (rep p i)) =
      originalAffineHomogeneousMatrix (fixed i)*normalize p i
  original_model : ∀ p,BandModelNeighborhoods (originalActiveNullLabels F labels rep branchSelected p)
    (rep p) (originalAffineHomogeneousMatrix ∘ fixed)
    (F.E p) (F.slope p) P rPow aPow fPow
  packing : ShortProjectionCaps.OriginalPacking labels (originalAffineHomogeneousMatrix ∘ fixed) Λ packPow

structure OriginalNullModelInput {k : ℕ} {σ : Type} {ι : Type} [DecidableEq ι]
    (F : OriginalNullFamily k σ) (P δ M T Λ U B : ℝ)
    (ratePow compPow Cf normPow rPow aPow fPow packPow : ℕ)
    (labels : Finset ι) (rep : (NullScalarParameters k σ → ℝ) → ι → Plane) (fixed : ι → Fin 6 → ℝ)
    extends OriginalNullCoreInput F P δ M Λ U B ratePow compPow Cf normPow rPow aPow fPow packPow labels rep fixed where
  outer_bounds : ∀ p q,q∈F.E p → |q.1|+|q.2|+|F.slope p q|≤T

namespace OriginalNullModelInput

variable {k : ℕ} {σ : Type} {ι : Type} [DecidableEq ι]
variable {F : OriginalNullFamily k σ} {P δ M T Λ U B : ℝ}
variable {ratePow compPow Cf normPow rPow aPow fPow packPow : ℕ}
variable {labels : Finset ι} {rep : (NullScalarParameters k σ → ℝ) → ι → Plane} {fixed : ι → Fin 6 → ℝ}
variable (X : OriginalNullModelInput F P δ M T Λ U B ratePow compPow Cf normPow rPow aPow fPow packPow labels rep fixed)
include X

abbrev active (p : NullScalarParameters k σ → ℝ) : Finset ι :=
  originalActiveNullLabels F labels rep X.branchSelected p

theorem active_exact (p : NullScalarParameters k σ → ℝ) (i : ι) :
    i∈X.active p ↔ i∈labels ∧ X.branchSelected p i ∧ rep p i∈F.A p := by
  classical
  unfold active originalActiveNullLabels
  exact Finset.mem_filter

theorem active_subset (p : NullScalarParameters k σ → ℝ) : X.active p⊆labels := fun i hi =>
  ((X.active_exact p i).mp hi).1

theorem active_borel [Finite σ] (i : ι) : MeasurableSet {p | i∈X.active p} := by
  have hA : MeasurableSet F.core := by
    simpa only [← BorelSpace.measurable_eq] using hasPolynomialSignDescription_borel F.core_format
  let f (p : NullScalarParameters k σ → ℝ) :=
    Sum.elim (Sum.elim p (fun _ : Unit => (rep p i).2)) (fun _ : Unit => (rep p i).1)
  have hf : Measurable f := by
    apply measurable_pi_lambda
    rintro ((j | j) | j)
    · exact measurable_pi_apply j
    · exact (X.rep_measurable i).snd
    · exact (X.rep_measurable i).fst
  have hRep : MeasurableSet {p | rep p i∈F.A p} := hf hA
  by_cases hi : i∈labels
  · simpa only [Set.setOf_mem_eq,active_exact,hi,true_and] using (X.branch_borel i).inter hRep
  · simp only [active_exact,hi,false_and,Set.setOf_false,MeasurableSet.empty]

theorem closure_outer (hM : 0<M) (p : NullScalarParameters k σ → ℝ) : closure (F.A p)⊆F.E p :=
  closure_subset_outer_of_ACBuffer hM (X.core_buffer p)

theorem buffer_one (hM : 1≤M) (p : NullScalarParameters k σ → ℝ) :
    ∀ q∈closure (F.A p),HasACBuffer (F.E p) (F.slope p) q 1 := by
  intro q hq t γ h
  exact (ENNReal.ofReal_le_ofReal hM).trans (X.core_buffer p q hq t γ h)

theorem slope_at (p : NullScalarParameters k σ → ℝ) (q : Plane) (hq : q∈F.E p) :
    ContDiffAt ℝ 1 (F.slope p) q :=
  ((X.slope_smooth p).contDiffAt ((X.outer_open p).mem_nhds hq)).of_le (by simp)

theorem original_rates (hP : 1≤P) (hδ : δ≤1) (p : NullScalarParameters k σ → ℝ) (q : Plane) (hq : q∈F.A p) :
    DifferentiableAt ℝ (F.slope p) q ∧ |uRate (F.slope p) q|≤P^ratePow ∧ |vRate (F.slope p) q|≤P^ratePow := by
  let C := X.boxes p q hq
  obtain ⟨hd,_,hZ,hY,_,_,hU⟩ := C.small_rates q C.mem_carrier
  exact ⟨hd.differentiableAt (by simp),hY.trans (mul_le_of_le_one_right (by positivity) hδ),
    (show |vRate (F.slope p) q|≤P^ratePow by unfold vRate; rw [hZ]; exact hU)⟩

end OriginalNullModelInput

end

end PaperI.CommonNullAssignment
