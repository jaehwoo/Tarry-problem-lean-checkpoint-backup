import PaperILean.CommonNullCenteredCertificate
import PaperILean.CommonNullLiteralNarrowInputs
import PaperILean.CommonNullLiteralFluxInputs
import PaperILean.CommonNullPrecutFormats

/-! Literal certificate records for the common assignment. Both sorts
retain the original labels, fixed frames, and the measured scale tag. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory MvPolynomial
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
open PaperI.ParabolicCollar PaperI.ShortProjectionCaps PaperI.Preparation PaperII.EndpointRangesWhole

noncomputable section

structure OriginalRibbonBandResult {ι : Type} [DecidableEq ι] {k : ℕ}
    (F : CoefficientSpace k) (P Λ U B : ℝ) (N exponent ratePow comparePow fmtSize fmtDegree : ℕ)
    (E : Set Plane) (c d v : Plane → ℝ) (retain : Plane → Prop)
    (labels : Finset ι) (rep : ι → Plane) (fixed : ι → Fin 6 → ℝ)
    (route : CertificateRoute) (tag : ℝ × ℝ) where
  a : ℝ
  b : ℝ
  l : ℝ → ℝ
  r : ℝ → ℝ
  core : Set Plane
  w : ℝ
  h : ℝ
  cR : ℝ
  certificate : JointRibbonCertificate P Λ (P^(max ratePow comparePow)) exponent N
    (a:=a) (b:=b) (w:=w) (h:=h) (cP:=cR) l r E core c d v retain labels rep fixed
    (ribbonScalarRoster F c d (corridorMid l r)
      (nullNormalScalar F c 0 (ModerateCorridor.point (corridorMid l r) ((a+b)/2,0))))
    (ribbonScalarBudgets k ratePow P w U (geomLength w (b-a) h) B)
  tag_eq : (certificate.original.L,certificate.original.W)=tag
  longitudinal_eq : certificate.prepared.longitudinal=b-a
  transverse_eq : certificate.prepared.transverse=2*(cR*w)
  path_inside : graphCorridor a b l r ⊆ E
  path_admissible : ∀ p∈graphCorridor a b l r,retain p
  format : ∃ Sg : Finset (MvPolynomial (Fin 2) ℝ), Sg.card≤fmtSize ∧
    (∀ q∈Sg,q.totalDegree≤fmtDegree) ∧
    PolynomialSignDetermined Sg {q : Fin 2→ℝ | (q 0,q 1)∈certificate.prepared.patch.region}
  actual_route : route=.moderateRibbon ∨
    route=.verticalRibbon ∧ w≤b-a ∧ (certificate.prepared.asVertical.patch).route=route

def OriginalRibbonBandResult.scale {ι : Type} [DecidableEq ι] {k : ℕ}
    {F : CoefficientSpace k} {P Λ U B : ℝ} {N exponent ratePow comparePow fmtSize fmtDegree : ℕ}
    {E : Set Plane} {c d v : Plane → ℝ} {retain : Plane → Prop}
    {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {route : CertificateRoute} {tag : ℝ × ℝ}
    (Q : OriginalRibbonBandResult F P Λ U B N exponent ratePow comparePow fmtSize fmtDegree
      E c d v retain labels rep fixed route tag) :
    NullScale :=
  ⟨Q.certificate.original.L,Q.certificate.original.W,⟨Q.certificate.original.p,rfl⟩,
    ⟨Q.certificate.original.q,rfl⟩,Q.certificate.original.ordered.2⟩

structure OriginalParabolicBandResult {ι : Type} [DecidableEq ι] {k : ℕ}
    (F : CoefficientSpace k) (P Λ δ U B : ℝ) (N exponent seedPow ratePow fmtSize fmtDegree : ℕ)
    (E : Set Plane) (c d v : Plane → ℝ) (retain : Plane → Prop)
    (labels : Finset ι) (rep : ι → Plane) (fixed : ι → Fin 6 → ℝ)
    (route : CertificateRoute) (tag : ℝ × ℝ) where
  scale : NullScale
  a : ℝ
  b : ℝ
  w : ℝ
  γ : ℝ → Plane
  C : ℝ
  n : ℕ
  det : Coordinates → ℝ
  patch : NullPatch d v
  actual_route : (∃ z : ℝ, route=.cap ∧ γ=horizontalSeed z ∧ patch=.cap a b z w) ∨
    route=.transverseCollar ∧ patch=.transverseCollar γ a b w
  unit_flux : ∀ s∈Ioo a b,
    deriv (fun p => (γ p).1) s-d (γ s)*deriv (fun p => (γ p).2) s=1 ∧
      |deriv (fun p => (γ p).2) s|≤1
  jacobian_exact : ∀ x∈fluxRectangle a b w,det x=(fderiv ℝ (collarMap γ d v) x).det
  format : ∃ a₀ b₀ : ℝ, ∃ γ₀ : ℝ → Plane, ∃ Sg : Finset (MvPolynomial (Fin 2 ⊕ Fin 2) ℝ),
    Sg.card≤fmtSize ∧ (∀ q∈Sg,q.totalDegree≤fmtDegree) ∧
    PolynomialSignDetermined Sg (originalCollarGraph a₀ b₀ w γ₀ d v) ∧
    (fun u => (u (Sum.inl 0),u (Sum.inl 1))) '' originalCollarGraph a₀ b₀ w γ₀ d v = patch.region
  referenceClock : ℝ
  referenceClock_eq : referenceClock=(a+b)/2
  certificate :
    let q₀ := γ referenceClock
    let f := nullScalarRoster F c (nullNormalScalar F c 0 q₀)
    let amps := parabolicScalarBudgets k U scale.L B
    ActualPreparedParabolic N exponent n γ d v c a b w C P Λ E retain scale patch f amps
      (preparedSeedAmplitudes amps (P^ratePow) scale.L) det (d q₀) (q₀.1-d q₀*q₀.2) q₀.2
      (Sum.inr 0) (2*U) labels rep fixed
  centered : ∀ q∈certificate.certificate.prepared.goodParam,
    CenteredGermBounds (fun s => (γ s).1) (fun s => (γ s).2) (d ∘ γ) (v ∘ γ)
      (fun x : Plane => (det ![x.1,x.2])⁻¹) q.1 q.2 (d (parabolicEval γ d v q)) P scale.L δ seedPow N
  tag_eq : (scale.L,scale.W)=tag

/-- A complete active-piece certificate at exponents bounded before the
quantitative scale choices. All route-specific proofs are retained. -/
structure OriginalNullBandResult {ι : Type} [DecidableEq ι] {k : ℕ}
    (F : CoefficientSpace k) (P Λ δ U B : ℝ) (N maxPow ratePow comparePow : ℕ)
    (E : Set Plane) (c d v : Plane → ℝ) (retain : Plane → Prop)
    (labels : Finset ι) (rep : ι → Plane) (fixed : ι → Fin 6 → ℝ)
    (route : CertificateRoute) (tag : ℝ × ℝ) where
  scale : NullScale
  tag_eq : (scale.L,scale.W)=tag
  count : (labels.card : ℝ)≤P^maxPow*Λ*scale.S
  certificate :
    (∃ e≤maxPow, ∃ s≤maxPow, ∃ D≤maxPow, ∃ Q : OriginalRibbonBandResult F P Λ U B N e ratePow comparePow s D
      E c d v retain labels rep fixed route tag, Q.scale=scale) ∨
    (∃ e≤maxPow, ∃ es≤maxPow, ∃ s≤maxPow, ∃ D≤maxPow, ∃ Q : OriginalParabolicBandResult F P Λ δ U B N e es ratePow s D
      E c d v retain labels rep fixed route tag, Q.scale=scale)

def OriginalRibbonBandResult.common {ι : Type} [DecidableEq ι] {k : ℕ}
    {F : CoefficientSpace k} {P Λ δ U B : ℝ} {N e maxPow ratePow comparePow fmtSize fmtDegree : ℕ}
    {E : Set Plane} {c d v : Plane → ℝ} {retain : Plane → Prop}
    {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {route : CertificateRoute} {tag : ℝ × ℝ}
    (Q : OriginalRibbonBandResult F P Λ U B N e ratePow comparePow fmtSize fmtDegree
      E c d v retain labels rep fixed route tag)
    (hP : 1≤P) (hΛ : 0≤Λ) (he : e≤maxPow) (hs : fmtSize≤maxPow) (hD : fmtDegree≤maxPow) :
    OriginalNullBandResult F P Λ δ U B N maxPow ratePow comparePow E c d v retain labels rep fixed route tag :=
  ⟨Q.scale,Q.tag_eq,Q.certificate.original.label_count.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP he) hΛ)
      (zero_le_one.trans Q.scale.S_one)),Or.inl ⟨e,he,fmtSize,hs,fmtDegree,hD,Q,rfl⟩⟩

def OriginalParabolicBandResult.common {ι : Type} [DecidableEq ι] {k : ℕ}
    {F : CoefficientSpace k} {P Λ δ U B : ℝ} {N e es maxPow ratePow comparePow fmtSize fmtDegree : ℕ}
    {E : Set Plane} {c d v : Plane → ℝ} {retain : Plane → Prop}
    {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {route : CertificateRoute} {tag : ℝ × ℝ}
    (Q : OriginalParabolicBandResult F P Λ δ U B N e es ratePow fmtSize fmtDegree
      E c d v retain labels rep fixed route tag)
    (hP : 1≤P) (hΛ : 0≤Λ) (he : e≤maxPow) (hs : es≤maxPow) (hf : fmtSize≤maxPow) (hD : fmtDegree≤maxPow) :
    OriginalNullBandResult F P Λ δ U B N maxPow ratePow comparePow E c d v retain labels rep fixed route tag :=
  ⟨Q.scale,Q.tag_eq,Q.certificate.certificate.count.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP he) hΛ)
      (zero_le_one.trans Q.scale.S_one)),Or.inr ⟨e,he,es,hs,fmtSize,hf,fmtDegree,hD,Q,rfl⟩⟩

theorem original_collar_format_projection (a b w : ℝ) (γ : ℝ → Plane) (d v : Plane → ℝ) :
    (fun u => (u (Sum.inl 0),u (Sum.inl 1))) '' originalCollarGraph a b w γ d v =
      collarImage γ d v a b w := by
  ext q
  constructor
  · rintro ⟨x,⟨hx,hEq⟩,rfl⟩
    refine ⟨x ∘ Sum.inr,hx,?_⟩
    exact Prod.ext (congrFun hEq 0) (congrFun hEq 1)
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Sum.elim (collarMap γ d v x) x,⟨hx,rfl⟩,rfl⟩

theorem signed_collar_format_projection {Γ : ℝ → ℝ} {d v : Plane → ℝ} {a b w : ℝ} {pos : Bool}
    (S : TransverseSeed Γ d a b pos) :
    (fun u => (u (Sum.inl 0),u (Sum.inl 1))) '' originalCollarGraph a b w (fun z => (Γ z,z)) d v =
      collarImage S.point d v 0 (flux (transverseResidual Γ d) a b) w := by
  rw [original_collar_format_projection]
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    let z := x 0
    have hz : z∈Ioo a b := hx.1
    have hsz := S.clock.val.map_source (show z∈S.clock.val.source by rw [S.clock.property.1];exact hz)
    have hs : S.clock.val z∈Ioo 0 (flux (transverseResidual Γ d) a b) := by
      simpa only [S.clock.property.2.1] using hsz
    refine ⟨![S.clock.val z,x 1],⟨hs,hx.2⟩,?_⟩
    simp only [collarPoint,collarMap,Matrix.cons_val_zero,Matrix.cons_val_one,S.graph z hz,z]
  · rintro ⟨x,hx,rfl⟩
    let s := x 0
    let z := S.clock.val.symm s
    have hst : s∈S.clock.val.target := by rw [S.clock.property.2.1]; exact hx.1
    have hzs := S.clock.val.map_target hst
    have hz : z∈Ioo a b := by simpa only [S.clock.property.1] using hzs
    refine ⟨![z,x 1],⟨hz,hx.2⟩,?_⟩
    simp only [collarPoint,collarMap,Matrix.cons_val_zero,Matrix.cons_val_one,S.original_height s hx.1,z,s]

end

end PaperI.CommonNullAssignment
