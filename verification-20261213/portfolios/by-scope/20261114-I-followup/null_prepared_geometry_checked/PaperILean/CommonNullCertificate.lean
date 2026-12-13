import PaperILean.CommonNullFormats
import PaperILean.CommonNullFixedFrame

/-! The four actual geometric certificate types at I1210. The common
physical good set is part of the output of a certificate construction. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory FirstOrder
open scoped ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.Preparation PaperI.ParabolicCollar
open PaperI.ModerateCorridor PaperII.EndpointRangesWhole

noncomputable section

def collarImage (seed : ℝ → Plane) (d v : Plane → ℝ) (a b w : ℝ) : Set Plane :=
  collarPoint seed d v '' fluxRectangle a b w

inductive NullPatch (d v : Plane → ℝ)
  | moderateRibbon (Γ : ℝ → ℝ) (a b halfWidth : ℝ)
  | verticalRibbon (Γ : ℝ → ℝ) (a b halfWidth : ℝ)
  | transverseCollar (seed : ℝ → Plane) (lo hi width : ℝ)
  | cap (lo hi z width : ℝ)

def NullPatch.region {d v : Plane → ℝ} : NullPatch d v → Set Plane
  | .moderateRibbon Γ a b R | .verticalRibbon Γ a b R => ribbon Γ a b R
  | .transverseCollar seed a b w => collarImage seed d v a b w
  | .cap a b z w => collarImage (ShortProjectionCaps.horizontalSeed z) d v a b w

def NullPatch.paramDomain {d v : Plane → ℝ} : NullPatch d v → Set Plane
  | .moderateRibbon _ a b R | .verticalRibbon _ a b R => ribbonParams a b R
  | .transverseCollar _ a b R | .cap a b _ R => Ioo a b ×ˢ Ioo (-R) R

def NullPatch.evalAt {d v : Plane → ℝ} : NullPatch d v → Plane → Plane
  | .moderateRibbon Γ _ _ _ | .verticalRibbon Γ _ _ _ => point Γ
  | .transverseCollar seed _ _ _ => fun p => collarPoint seed d v ![p.1,p.2]
  | .cap _ _ z _ => fun p => collarPoint (ShortProjectionCaps.horizontalSeed z) d v ![p.1,p.2]

def NullPatch.route {d v : Plane → ℝ} : NullPatch d v → CertificateRoute
  | .moderateRibbon .. => .moderateRibbon
  | .verticalRibbon .. => .verticalRibbon
  | .transverseCollar .. => .transverseCollar
  | .cap .. => .cap

structure PreparedPhysicalPatch {ι : Type} [Fintype ι] (d v : Plane → ℝ)
    (N : ℕ) (P : ℝ) (e : ℕ) (E : Set Plane) (Retain : Plane → Prop)
    (X : NullScale) (F : ι → Plane → ℝ) (B : ι → ℝ) where
  patch : NullPatch d v
  inside : patch.region ⊆ E
  admissible : ∀ p ∈ patch.region, Retain p
  goodParam : Set Plane
  goodParam_measurable : MeasurableSet goodParam
  goodParam_subset : goodParam ⊆ patch.paramDomain
  goodPhysical : Set Plane
  goodPhysical_eq : goodPhysical = patch.evalAt '' goodParam
  goodPhysical_measurable : MeasurableSet goodPhysical
  goodPhysical_subset : goodPhysical ⊆ patch.region
  area : (P^e)⁻¹*X.S ≤ volume.real goodPhysical
  longitudinal : ℝ
  transverse : ℝ
  pos_long : 0<longitudinal
  pos_short : 0<transverse
  scalar_jets : ∀ q ∈ goodParam, ∀ i j k, j+k≤N →
    |mixedJet (F i ∘ patch.evalAt) j k q| ≤ P^e*B i/(longitudinal^j*transverse^k)

/-- Good-area and scalar-width output common to the original indexed
certificate; polynomial readout, range and seed data belong to its branch. -/
structure IndexedPreparedPatch {ι κ : Type} [Fintype κ] [DecidableEq ι]
    (d v c : Plane → ℝ) (N : ℕ) (P Λ : ℝ) (e : ℕ) (E : Set Plane)
    (Retain : Plane → Prop) (X : NullScale) (F : κ → Plane → ℝ) (B : κ → ℝ)
    (labels : Finset ι) (rep : ι → Plane) (fixed : ι → Fin 6 → ℝ) where
  prepared : PreparedPhysicalPatch d v N P e E Retain X F B
  count : (labels.card : ℝ) ≤ P^e*Λ*X.S
  path : ∀ i∈labels,∀ q∈prepared.patch.region,IntrinsicReach E d (rep i) q (P^e*X.L)
  fixed_area : ∀ i∈labels,
    let G := physicalFixedProjection (fixed i) c d '' prepared.goodPhysical
    MeasurableSet G ∧ volume.real G = volume.real prepared.goodPhysical

end

end PaperI.CommonNullAssignment
