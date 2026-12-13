import PaperILean.VerticalRibbonOriginalPhase
import PaperILean.CommonNullWholeAssignment

noncomputable section
namespace PaperI.CommonTail
open Set FirstOrder MeasureTheory CommonNullAssignment
open WideRibbon ModerateCorridor CorridorBands MvPolynomial
open scoped ContDiff ENNReal
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
private abbrev Plane := BoundedCharacteristic.Plane

private theorem ribbon_mem_iff {Γ : ℝ → ℝ} {a b R y z : ℝ} :
    (y,z)∈ribbon Γ a b R ↔ z∈Ioo a b ∧ y-Γ z∈Ioo (-R) R := by
  constructor
  · rintro ⟨⟨z',t⟩,⟨hz,ht⟩,he⟩
    change (Γ z'+t,z')=(y,z) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simpa using And.intro hz ht
  · rintro ⟨hz,ht⟩
    refine ⟨(z,y-Γ z),⟨hz,ht⟩,?_⟩
    change (Γ z+(y-Γ z),z)=(y,z)
    simp

/-- A symmetric open interval identifies its exact midpoint using three
horizontal translates of membership in the same physical ribbon. -/
theorem original_ribbon_midpoint_sign (hQE : PublishedRealSemialgebraicity)
    {Γ : ℝ → ℝ} {a b R : ℝ} (hR : 0<R)
    (h : HasPolynomialSignDescription {v : Fin 2 → ℝ | (v 0,v 1)∈ribbon Γ a b R}) :
    HasPolynomialSignDescription (openScalarGraph Γ a b) := by
  let B := {v : Fin 2 → ℝ | (v 0,v 1)∈ribbon Γ a b R}
  let A (u : ℝ) := {v : Fin 2 → ℝ | (v 1+u,v 0)∈ribbon Γ a b R}
  have hA (u : ℝ) : (univ : Set ℝ).Definable Language.ring (A u) := by
    let p : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 1+C u,X 0]
    have hp := hasPolynomialSignDescription_definable (hasPolynomialSignDescription_polynomial_preimage h p)
    convert hp using 1
    ext v
    change (v 1+u,v 0)∈ribbon Γ a b R ↔
      (MvPolynomial.eval v (p 0),MvPolynomial.eval v (p 1))∈ribbon Γ a b R
    simp [p]
  apply hQE.finite_sign_description
  convert (hA 0).inter (((hA (-R)).compl).inter ((hA R).compl)) using 1
  ext v
  change (a<v 0 ∧ v 0<b ∧ v 1=Γ (v 0)) ↔ ((v 1+0,v 0)∈ribbon Γ a b R ∧
    (v 1+(-R),v 0)∉ribbon Γ a b R ∧ (v 1+R,v 0)∉ribbon Γ a b R)
  simp only [ribbon_mem_iff,mem_Ioo,add_zero]
  constructor
  · rintro ⟨hza,hzb,hy⟩
    have hz := And.intro hza hzb
    rw [hy]
    refine ⟨⟨hz,by constructor <;> linarith⟩,?_,?_⟩ <;> rintro ⟨_,u,v'⟩ <;> linarith
  · rintro ⟨⟨hz,h1,h2⟩,hu,hv⟩
    refine ⟨hz.1,hz.2,le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
    · intro hlt
      exact hu ⟨hz,by constructor <;> linarith⟩
    · intro hlt
      exact hv ⟨hz,by constructor <;> linarith⟩

section
variable {ι : Type} [DecidableEq ι] {k N e ratePow comparePow fmtSize fmtDegree : ℕ}
    {F : CoefficientSpace k} {P Λ U B : ℝ} {E : Set Plane}
    {c d v : Plane → ℝ} {retain : Plane → Prop} {labels : Finset ι} {rep : ι → Plane}
    {fixed : ι → Fin 6 → ℝ} {route : CertificateRoute} {tag : ℝ × ℝ}
    (Q : OriginalRibbonBandResult F P Λ U B N e ratePow comparePow fmtSize fmtDegree
      E c d v retain labels rep fixed route tag)

/-- Both original band dimensions dominate one independently of the smaller
aperture of the prepared ribbon. -/
theorem original_ribbon_scales : 1≤Q.w ∧ 1≤Q.b-Q.a := by
  let H := Q.b-Q.a
  let L := geomLength Q.w H Q.h
  have hH : 0<H := by simpa only [Q.longitudinal_eq] using Q.certificate.prepared.pos_long
  have hLH : H≤L := (le_max_left _ _).trans (le_max_right _ _)
  have hL : 0<L := hH.trans_le hLH
  have hLw : Q.w≤L := le_max_left _ _
  have hW : (2:ℝ)^Q.certificate.original.q ≤ geomWidth Q.w H Q.h :=
    by simpa only [dyadicWindow,one_mul,mul_one] using Q.certificate.original.short_dyadic.1
  have h := (one_le_pow₀ (show (1:ℝ)≤2 by norm_num) : 1≤(2:ℝ)^Q.certificate.original.q).trans hW
  have hprod : L≤Q.w*H := by simpa only [one_mul] using (le_div_iff₀ hL).mp h
  have hw : 1≤Q.w := (le_of_mul_le_mul_right ((one_mul H).trans_le (hLH.trans hprod)) hH)
  have hh : 1≤H :=
    le_of_mul_le_mul_left ((mul_one Q.w).trans_le (hLw.trans hprod)) (zero_lt_one.trans_le hw)
  exact ⟨hw,hh⟩

/-- Discard the inverse image of a finite set of heights detected from the
original patch format. This preserves every original common physical area. -/
theorem original_ribbon_regular_good (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) :
    let Γ := corridorMid Q.l Q.r
    let G := Q.certificate.prepared.goodParam
    ∃ G' : Set Plane, MeasurableSet G' ∧ G'⊆G ∧ MeasurableSet (point Γ '' G') ∧
      volume (point Γ '' G')=volume (point Γ '' G) ∧ ∀ q∈G',ContDiffAt ℝ ∞ Γ q.1 := by
  intro Γ G
  have hH : 0<Q.b-Q.a := Q.longitudinal_eq ▸ Q.certificate.prepared.pos_long
  have hR : 0<Q.cR*Q.w := (pos_of_mul_pos_left Q.certificate.original.area_lower_pos hH.le)
  obtain ⟨sg,_,_,hs⟩ := Q.format
  rw [Q.certificate.actual_patch] at hs
  have hfmt := original_ribbon_midpoint_sign (Γ:=Γ) hQE hR ⟨sg,hs⟩
  obtain ⟨cuts,_,hAnalytic⟩ := hNash.finite_nonanalytic_locus Γ Q.a Q.b (by linarith) hfmt
  let G' := G \ (Prod.fst ⁻¹' (cuts : Set ℝ))
  let Bad := (univ : Set ℝ) ×ˢ (cuts : Set ℝ)
  have hEq : point Γ '' G' = point Γ '' G \ Bad := by
    ext p
    constructor
    · rintro ⟨q,⟨hq,hz⟩,rfl⟩
      exact ⟨⟨q,hq,rfl⟩,fun he => hz he.2⟩
    · rintro ⟨⟨q,hq,rfl⟩,hz⟩
      exact ⟨q,⟨hq,fun he => hz ⟨mem_univ _,he⟩⟩,rfl⟩
  have hBad : volume Bad=0 := by
    change (volume.prod volume) ((univ : Set ℝ) ×ˢ (cuts : Set ℝ))=0
    rw [Measure.prod_prod,cuts.finite_toSet.countable.measure_zero volume,mul_zero]
  have hGm : MeasurableSet (point Γ '' G) := by
    have h := Q.certificate.prepared.goodPhysical_measurable
    rw [Q.certificate.prepared.goodPhysical_eq,Q.certificate.actual_patch] at h
    exact h
  refine ⟨G',Q.certificate.prepared.goodParam_measurable.diff
    (measurable_fst cuts.finite_toSet.measurableSet),diff_subset,?_,?_,?_⟩
  · rw [hEq]
    exact hGm.diff (MeasurableSet.univ.prod cuts.finite_toSet.measurableSet)
  · rw [hEq,measure_diff_null hBad]
  · intro q hq
    have hSub := Q.certificate.prepared.goodParam_subset hq.1
    rw [Q.certificate.actual_patch] at hSub
    exact (hAnalytic q.1 hSub.1 hq.2).contDiffAt

end
end PaperI.CommonTail
