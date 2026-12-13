import PaperILean.OriginalWideRibbonFixedFrame
import PaperILean.OriginalWideJointPreparation
import PaperILean.OriginalWidePhysicalRows
import PaperILean.OrderMHaarFibers

/-! The fixed physical candidate window and the one common good-area
lower bound. Original dimensions are literal $w,H$. -/

noncomputable section
namespace PaperI.WideRibbon
open Set Filter MeasureTheory ModerateCorridor OrderMIncidence OriginalHaarWindowMeasures
open CommonNullAssignment PaperII.EndpointRangesWhole CorridorBands
open scoped ENNReal

def wideCandidateWindow (P w H : ℝ) (ratePow comparePow : ℕ) : Set Center :=
  centerOfPlane '' candidateBox (P^(max ratePow comparePow)) H (3*w*H)

def wideCandidateArea (P w H : ℝ) (ratePow comparePow : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (720*(P^(max ratePow comparePow))^3*w*H^3)

def wideOriginalGoodArea (P w H : ℝ) (e : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((P^e)⁻¹*w*H/2)

theorem wideCandidateWindow_measurable (P w H : ℝ) (ratePow comparePow : ℕ) :
    MeasurableSet (wideCandidateWindow P w H ratePow comparePow) := by
  have he : centerOfPlane = (MeasurableEquiv.finTwoArrow (α:=ℝ)).symm := by funext p; rfl
  rw [wideCandidateWindow,he]
  exact MeasurableEquiv.measurableSet_image _ |>.mpr (measurableSet_Icc.prod measurableSet_Icc)

theorem wideCandidateWindow_volume {P w H : ℝ} (ratePow comparePow : ℕ)
    (hP : 0≤P) (hw : 0≤w) (hH : 0≤H) :
    volume (wideCandidateWindow P w H ratePow comparePow) = wideCandidateArea P w H ratePow comparePow := by
  rw [wideCandidateWindow,volume_centerOfPlane_image,candidateBox_volume (by positivity) hH (by positivity)]
  unfold wideCandidateArea
  congr 1
  ring

theorem wideCandidateArea_ratio {P w H : ℝ} (ratePow comparePow e : ℕ)
    (hP : 2≤P) (hw : 0≤w) (hH : 0≤H) :
    wideCandidateArea P w H ratePow comparePow≤wideOriginalGoodArea P w H e *
      ENNReal.ofReal (P^(3*(max ratePow comparePow)+e+11)*H^(2:ℝ)) := by
  have hp : 0<P := by linarith
  have hC : (1440:ℝ)≤P^11 :=
    (by norm_num : (1440:ℝ)≤(2:ℝ)^11).trans (pow_le_pow_left₀ (by norm_num) hP _)
  have hFactor : 0≤(P^e)⁻¹*w*H/2 := by positivity
  rw [wideCandidateArea,wideOriginalGoodArea,← ENNReal.ofReal_mul hFactor]
  apply ENNReal.ofReal_le_ofReal
  let R := max ratePow comparePow
  change (720:ℝ)*(P^R)^3*w*H^3≤(P^e)⁻¹*w*H/2*(P^(3*R+e+11)*H^(2:ℝ))
  rw [Real.rpow_two,pow_add P (3*R+e) 11,pow_add P (3*R) e,Nat.mul_comm 3 R,pow_mul,
    show (P^e)⁻¹*w*H/2*((P^R)^3*P^e*P^11*H^2)=(P^11/2)*(P^R)^3*w*H^3 by
        field_simp [hp.ne']; ring]
  have h₀ : 0≤(P^R)^3 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hC] : (720:ℝ)≤P^11/2) h₀) hw) (pow_nonneg hH _)

/-- The same literal prepared ribbon bound supplies an anchor-independent
lower area and the correct full candidate window. -/
theorem wide_original_certificate_geometry {ι : Type} [DecidableEq ι] {k : ℕ}
    {F : CoefficientSpace k} {P Λ U B : ℝ} {e ratePow comparePow fmtSize fmtDegree : ℕ}
    {E : Set Plane} {c d v : Plane → ℝ} {retain : Plane → Prop} {labels : Finset ι}
    {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ} {tag : ℝ × ℝ}
    (Q : OriginalRibbonBandResult F P Λ U B (2*k) e ratePow comparePow fmtSize fmtDegree
      E c d v retain labels rep fixed .moderateRibbon tag)
    (hP : 2≤P) (hw : 1≤Q.w) (hH : 1≤Q.b-Q.a) (hWide : Q.b-Q.a≤Q.w)
    (i : ι) (hi : i∈labels) :
    let Γ := corridorMid Q.l Q.r
    let G := Q.certificate.prepared.goodParam
    let H := Q.b-Q.a
    let hA := wideOriginalGoodArea P Q.w H e
    (MeasurableSet (point Γ '' G) ∧ hA≤volume (point Γ '' G)) ∧
    ∀ q∈G, point Γ q∈E ∧ (endpointHaarPair (fixedEndpointFrame (fixed i) c d (point Γ q))).2
      ∈wideCandidateWindow P Q.w H ratePow comparePow := by
  let Γ := corridorMid Q.l Q.r
  let G := Q.certificate.prepared.goodParam
  let H := Q.b-Q.a
  have hQ : Q.certificate.prepared.goodPhysical = point Γ '' G := by
    rw [Q.certificate.prepared.goodPhysical_eq,Q.certificate.actual_patch]
    rfl
  have hA := (Q.certificate.fixed_area i hi).2
  rw [(physical_fixed_area (fixed i) c d Q.certificate.prepared.goodPhysical_measurable).2,hQ] at hA
  have hGeom := (Q.certificate.original.wide hWide).2.2.1 i hi
  have hNorm : (P^e)⁻¹ * (Q.w*H) ≤ 2*Q.cR*Q.w*H := by
    have h := Q.certificate.original.area_comparison.1
    have hPos : 0 < Q.cR*Q.w*H := Q.certificate.original.area_lower_pos
    have hR : 0≤2*Q.cR*Q.w*H := by nlinarith only [hPos]
    rwa [measureReal_def,Q.certificate.original.area,ENNReal.toReal_ofReal hR] at h
  refine ⟨⟨hQ ▸ Q.certificate.prepared.goodPhysical_measurable,?_⟩,?_⟩
  · exact (ENNReal.ofReal_le_ofReal (by dsimp [H] at hNorm; nlinarith only [hNorm])).trans hA
  · intro q hq
    have hq' : q∈ribbonParams Q.a Q.b (Q.cR*Q.w) := by
      have ht := Q.certificate.prepared.goodParam_subset hq
      rw [Q.certificate.actual_patch] at ht
      exact ht
    have hh : point Γ q∈ribbon Γ Q.a Q.b (Q.cR*Q.w) := ⟨q,hq',rfl⟩
    refine ⟨Q.certificate.original.in_outer hh,?_⟩
    refine ⟨fixedEndpointProjection (fixed i) c d (point Γ q), hGeom ⟨_,hh,rfl⟩,?_⟩
    rw [endpointHaarPair_center]
    rfl

theorem wide_haar_window_uniform (k s D c : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions) :
    ∃ hp : ℕ, ∀ {P : ℝ}, 2≤P → ∀ (A : Finset (MvPolynomial (MonomialIndex k) ℝ))
      (W : Set (CoefficientSpace k)), A.card≤s → (∀ q∈A,q.totalDegree≤D) → PolynomialSignDetermined A W →
      (∀ F∈W, coefficientEuclideanNorm F≤P^(c:ℝ)) →
      (∀ F∈W, P^(-(c:ℝ))≤originalHaarPhysicalLeastSingularValue .H0 F) →
      ∀ J g₀, subgroupHaar (activeSubgroup .null) (orbitCosetWindow (activeSubgroup .null) W J g₀ false)≤
        ENNReal.ofReal (P^hp) := by
  obtain ⟨A₀,b,_,hb,h⟩ := exact_haar_window_bounds hCell hPath hHardt hQE hNash hPiece k s D c
  obtain ⟨e,hA⟩ := uniform_constant_le_power A₀
  obtain ⟨l,hl⟩ := exists_nat_ge b
  refine ⟨e+l,?_⟩
  intro P hP A W hS hD hW hF hB J g₀
  have hW₀ := h .H0 A W hS hD hW P hP hF hB J g₀ false (by simp)
  exact hW₀.trans (ENNReal.ofReal_le_ofReal (by
    rw [pow_add]
    exact mul_le_mul (hA P hP) (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hl)
      (by positivity) (by positivity)))

end PaperI.WideRibbon
