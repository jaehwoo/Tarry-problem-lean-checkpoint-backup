import PaperILean.CommonNullWholeAssignment
import PaperILean.VerticalRibbonOriginalPhase
import PaperILean.Nov18CollarGoodEndpoint

noncomputable section
namespace PaperI.CollarVolume

open Set Filter MeasureTheory CommonNullAssignment WideRibbon OrderMSlice OrderMIncidence
open ModerateCorridor BoundedCharacteristic PaperII.EndpointRangesWhole PaperII.QuarticConnection
open scoped ContDiff ENNReal Topology

private abbrev Plane := BoundedCharacteristic.Plane

/-- Original fixed-label parabolic certificate. The scale and smoothness readouts
are given on its actual flux or cap seed, with the unrounded original fields. -/
structure OriginalCollarPhase {ι : Type} [DecidableEq ι] {k : ℕ} (m : ℕ)
    (F : CoefficientSpace k) (anchor : Fin 6 → ℝ) (P L δ : ℝ)
    (e seedPow ratePow fmtSize fmtDegree u pp sp : ℕ) where
  Λ : ℝ
  U : ℝ
  Cyy : ℝ
  E : Set Plane
  c : Plane → ℝ
  d : Plane → ℝ
  v : Plane → ℝ
  retain : Plane → Prop
  labels : Finset ι
  rep : ι → Plane
  fixed : ι → Fin 6 → ℝ
  index : ι
  index_mem : index∈labels
  index_frame : fixed index=anchor
  route : CertificateRoute
  tag : ℝ × ℝ
  Q : OriginalParabolicBandResult F P Λ δ U Cyy (2*k+1) e seedPow ratePow fmtSize fmtDegree
    E c d v retain labels rep fixed route tag
  length_eq : Q.scale.L=L
  prep_bound : Q.C≤P^u
  genuine_length : L≤P^u*(Q.b-Q.a)
  width_lower : (P^u)⁻¹≤2*Q.w
  seed_smooth : ContDiffOn ℝ ∞ Q.γ (Ioo Q.a Q.b)
  slope_smooth : ContDiffOn ℝ ∞ (d ∘ Q.γ) (Ioo Q.a Q.b)
  rate_smooth : ContDiffOn ℝ ∞ (v ∘ Q.γ) (Ioo Q.a Q.b)
  openE : IsOpen E
  smooth : ContDiffOn ℝ ∞ c E
  U_nonneg : 0≤U
  Cyy_nonneg : 0≤Cyy
  U_bound : U≤P^u
  Cyy_bound : Cyy≤P^u
  root : ∀ p∈E, originalNormalPhase F (m-1) ![c p,p.1,p.2]=0
  null : ∀ p∈E,graphZZ c p+2*d p*graphYZ c p+(d p)^2*graphYY c p=0
  pivot_lower : ∀ p∈E,(P^pp)⁻¹≤|originalNormalPhase F m ![c p,p.1,p.2]|
  pivot_upper : ∀ p∈E,|originalNormalPhase F m ![c p,p.1,p.2]|≤P^pp
  coefficient_bound : ∀ p∈E,coefficientEuclideanNorm (originalUpperCoefficientPullback F (endpointFrame c d p))≤P^pp
  curvature_upper : ∀ p∈E,|graphYY c p|+|mixedCurvature c d p|≤P^sp
  mixed_lower : ∀ p∈E,(P^sp)⁻¹≤|mixedCurvature c d p|

def collarGoodArea (P L : ℝ) (e : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((P^e)⁻¹*L)

def collarShearWindow (P L : ℝ) (e : ℕ) : Set ℝ := Icc (-(P^e*L)) (P^e*L)

def collarCandidateWindow (P L : ℝ) (e : ℕ) : Set Center :=
  centerOfPlane '' (Icc (-(P^e*L^2)) (P^e*L^2) ×ˢ collarShearWindow P L e)

theorem collar_physical_windows (P L : ℝ) (e : ℕ) (hP : 0<P) (hL : 0<L) :
    MeasurableSet (collarShearWindow P L e) ∧ MeasurableSet (collarCandidateWindow P L e) ∧
    volume (collarShearWindow P L e)=ENNReal.ofReal (2*P^e*L) ∧
    volume (collarCandidateWindow P L e)=ENNReal.ofReal (4*(P^e)^2*L^3) := by
  have he : centerOfPlane=(MeasurableEquiv.finTwoArrow (α:=ℝ)).symm := by funext p; rfl
  refine ⟨measurableSet_Icc,?_,?_,?_⟩
  · rw [collarCandidateWindow,he]
    exact (MeasurableEquiv.measurableSet_image _).mpr (measurableSet_Icc.prod measurableSet_Icc)
  · rw [collarShearWindow,Real.volume_Icc]; congr 1; ring
  · rw [collarCandidateWindow,volume_centerOfPlane_image,Measure.volume_eq_prod,Measure.prod_prod,
      collarShearWindow,Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_mul (by apply sub_nonneg.mpr; exact neg_le_self (by positivity))]
    congr 1; ring

variable {ι : Type} [DecidableEq ι] {k m : ℕ} {F : CoefficientSpace k} {anchor : Fin 6→ℝ}
variable {P L δ : ℝ} {e seedPow ratePow fmtSize fmtDegree u pp sp : ℕ}
variable (X : OriginalCollarPhase (ι:=ι) m F anchor P L δ e seedPow ratePow fmtSize fmtDegree u pp sp)

def OriginalCollarPhase.eval (q : Plane) : Plane := parabolicEval X.Q.γ X.d X.v q

def OriginalCollarPhase.physicalPoint (q : Plane) : Center :=
  centerOfPlane (physicalFixedProjection anchor X.c X.d (X.eval q))

theorem OriginalCollarPhase.eval_eq : X.Q.certificate.certificate.prepared.patch.evalAt = X.eval := CollarH3.parabolic_eval_eq X.Q

theorem OriginalCollarPhase.eval_mem (q : Plane) (hq : q∈X.Q.certificate.certificate.prepared.goodParam) :
    X.eval q∈X.Q.patch.region ∧ X.eval q∈X.E := by
  have hG : X.eval q∈X.Q.certificate.certificate.prepared.goodPhysical := by
    rw [X.Q.certificate.certificate.prepared.goodPhysical_eq,X.eval_eq]
    exact ⟨q,hq,rfl⟩
  have hreg := X.Q.certificate.certificate.prepared.goodPhysical_subset hG
  exact ⟨X.Q.certificate.patch_eq ▸ hreg, X.Q.certificate.certificate.prepared.inside hreg⟩

theorem OriginalCollarPhase.good_area (hP : 0<P) :
    collarGoodArea P L e ≤ volume (X.physicalPoint '' X.Q.certificate.certificate.prepared.goodParam) := by
  let Z := X.Q.certificate.certificate.prepared
  have ha := X.Q.certificate.certificate.fixed_area X.index X.index_mem
  rw [X.index_frame] at ha
  have h := X.Q.certificate.certificate.prepared.area
  have hscale : L≤X.Q.scale.S := by
    exact X.length_eq.symm.le.trans (le_mul_of_one_le_right (zero_le_one.trans X.Q.scale.L_one) X.Q.scale.W_one)
  have hV : (P^e)⁻¹*L ≤ volume.real (physicalFixedProjection anchor X.c X.d '' Z.goodPhysical) :=
    ha.2.symm ▸ ((mul_le_mul_of_nonneg_left hscale (by positivity)).trans h)
  have heq : X.physicalPoint '' Z.goodParam = centerOfPlane '' (physicalFixedProjection anchor X.c X.d '' Z.goodPhysical) := by
    change (centerOfPlane ∘ physicalFixedProjection anchor X.c X.d ∘ X.eval) '' Z.goodParam = _
    rw [Set.image_comp,Set.image_comp,← X.eval_eq,← Z.goodPhysical_eq]
  rw [heq,volume_centerOfPlane_image]
  exact (ENNReal.ofReal_le_ofReal hV).trans ENNReal.ofReal_toReal_le

theorem OriginalCollarPhase.physical_endpoint (hP : 2≤P) (hm : 2≤m) (hk : m+1≤k)
    (q : Plane) (hq : q∈X.Q.certificate.certificate.prepared.goodParam) :
    let p := X.eval q
    let g := fixedEndpointFrame anchor X.c X.d p
    let J := originalUpperCoefficientPullback (originalUpperCoefficientPullback F anchor) g
    let c' := originalGaussGraphPullback g (originalGaussGraphPullback anchor (fun z : Fin 2 → ℝ => X.c (z 0,z 1)))
    X.physicalPoint q=![g 4,g 5] ∧ g 3∈collarShearWindow P L e ∧ (endpointHaarPair g).2∈collarCandidateWindow P L e ∧
      (∀ i,J (rowIndex .null hm hk i)=0) ∧ CollarH3.PhysicalEndpoint m J c' P pp sp := by
  have sheet : CollarH3.NullSheetData m F X.E X.c X.d P pp sp :=
    ⟨X.openE,X.smooth,X.root,X.null,X.pivot_lower,X.pivot_upper,X.coefficient_bound,
      X.curvature_upper,X.mixed_lower⟩
  have h := CollarH3.parabolic_good_endpoint X.Q hm hk hP pp sp sheet X.index X.index_mem q hq
  dsimp only at h
  rw [X.index_frame] at h
  exact ⟨rfl,by simpa only [collarShearWindow,X.length_eq] using h.2.2.2.1,
    by simpa only [collarCandidateWindow,collarShearWindow,parabolicEndpointCandidate,X.length_eq] using h.2.2.2.2,
    h.2.1,h.2.2.1⟩

/-- The good set is formed simultaneously over all original phases at a fixed
label. Every point in it retains the actual certificate parameter. -/
def originalCollarGood {k m : ℕ} {ι : Type} [DecidableEq ι]
    {anchor : Fin 6→ℝ} {P L δ : ℝ} {e seedPow ratePow fmtSize fmtDegree u pp sp : ℕ}
    (phases : Set (CoefficientSpace k))
    (data : ∀ f : phases, OriginalCollarPhase (ι:=ι) m f.val anchor P L δ e seedPow ratePow fmtSize fmtDegree u pp sp) :
    Set (PhysicalCoordinates k) := {x | ∃ f : phases, ∃ q∈(data f).Q.certificate.certificate.prepared.goodParam,
      x=(originalUpperCoefficientPullback f.val anchor,(data f).physicalPoint q)}

theorem originalCollarGood_fibers {k m : ℕ} {ι : Type} [DecidableEq ι]
    {anchor : Fin 6→ℝ} {P L δ : ℝ} {e seedPow ratePow fmtSize fmtDegree u pp sp : ℕ}
    (phases : Set (CoefficientSpace k))
    (data : ∀ f : phases, OriginalCollarPhase (ι:=ι) m f.val anchor P L δ e seedPow ratePow fmtSize fmtDegree u pp sp)
    (hP : 0<P) : ∀ F∈(fun f => originalUpperCoefficientPullback f anchor) '' phases,
      collarGoodArea P L e≤(volume : Measure Center) {v | (F,v)∈originalCollarGood phases data} := by
  rintro _ ⟨f,hf,rfl⟩
  let f' : phases := ⟨f,hf⟩
  apply ((data f').good_area hP).trans (measure_mono ?_)
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨f',q,hq,rfl⟩

end PaperI.CollarVolume
