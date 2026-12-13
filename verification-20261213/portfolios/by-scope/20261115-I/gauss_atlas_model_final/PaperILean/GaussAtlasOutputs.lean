import PaperILean.GaussAtlasRows
import PaperILean.GaussAtlasVariations

/-! The actual selected graph and Gauss inverse both vary with the
coefficient. The external strip seed and the physical graph directions
are separate fixed inputs. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology

def graphPhysicalPoint {k : ℕ} (C : FullCoefficients k × Tangent → ℝ)
    (q : FullCoefficients k × Tangent) : Fin 3 → ℝ :=
  ![C q,q.2 0,q.2 1]

def physicalScalar {k : ℕ} (r : ℕ) (C : FullCoefficients k × Tangent → ℝ)
    (q : FullCoefficients k × Tangent) : ℝ :=
  normalValue k q.1 r (graphPhysicalPoint C q)

def gaussScalarInSeed {k : ℕ} (r : ℕ) (C Y : FullCoefficients k × Tangent → ℝ)
    (ψ : Tangent → Tangent) (q : FullCoefficients k × Tangent) : ℝ :=
  physicalScalar r C (q.1,sectionGaussY Y q.1 (ψ q.2))

def graphInReference {k : ℕ} (C : FullCoefficients k × Tangent → ℝ)
    (G : Tangent →L[ℝ] Tangent) (q : FullCoefficients k × Tangent) : ℝ :=
  C (q.1,G q.2)

def rowGerm {k : ℕ} (m : ℕ) (C Y : FullCoefficients k × Tangent → ℝ)
    (ψ : Tangent → Tangent) (G : Tangent →L[ℝ] Tangent) (a : Rows k) :
    FullCoefficients k × Tangent → ℝ :=
  if a.1.val = m-1 then graphInReference C G else gaussScalarInSeed a.1.val C Y ψ

def fullGaussAtlas (k m : ℕ) (w : Bool) (C Y : FullCoefficients k × Tangent → ℝ)
    (ψ : Tangent → Tangent) (G : Tangent →L[ℝ] Tangent) (F : FullCoefficients k) (a : Rows k) : ℝ :=
  spatialTaylorCoeff (rowPair w a).1 (rowPair w a).2 (fun u => rowGerm m C Y ψ G a (F,u))

def gaussAtlas (k m : ℕ) (w : Bool) (C Y : FullCoefficients k × Tangent → ℝ)
    (ψ : Tangent → Tangent) (G : Tangent →L[ℝ] Tangent) (F : NonconstantCoefficients k)
    (a : RetainedRows k w) : ℝ :=
  fullGaussAtlas k m w C Y ψ G (StrongAtlasFixedQuotientAlgebra.zeroInsert
    (StrongAtlasFixedQuotientInterfaces.zeroIndex k) F) a.val

theorem graphPhysicalPoint_contDiffAt {k : ℕ} {n : WithTop ℕ∞}
    (C : FullCoefficients k × Tangent → ℝ) (q : FullCoefficients k × Tangent)
    (hC : ContDiffAt ℝ n C q) : ContDiffAt ℝ n (graphPhysicalPoint C) q := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hC
  · exact (contDiff_apply ℝ ℝ 0).contDiffAt.comp _ contDiffAt_snd
  · exact (contDiff_apply ℝ ℝ 1).contDiffAt.comp _ contDiffAt_snd

theorem physicalScalar_contDiffAt {k : ℕ} {n : WithTop ℕ∞}
    (r : ℕ) (C : FullCoefficients k × Tangent → ℝ) (q : FullCoefficients k × Tangent)
    (hC : ContDiffAt ℝ n C q) : ContDiffAt ℝ n (physicalScalar r C) q := by
  let f : FullCoefficients k × Tangent → FullCoefficients k × (Fin 3 → ℝ) :=
    fun u => (u.1,graphPhysicalPoint C u)
  let g : FullCoefficients k × (Fin 3 → ℝ) → ℝ := fun p => normalValue k p.1 r p.2
  have hp : ContDiffAt ℝ n f q := contDiffAt_fst.prodMk (graphPhysicalPoint_contDiffAt C q hC)
  have hg : ContDiffAt ℝ n g (f q) := (normalValue_joint_contDiff k r n).contDiffAt
  change ContDiffAt ℝ n (g ∘ f) q
  exact hg.comp q hp

theorem sectionGaussY_joint_contDiffAt {k : ℕ} {n : WithTop ℕ∞}
    (Y : FullCoefficients k × Tangent → ℝ) (ψ : Tangent → Tangent) (F : FullCoefficients k)
    (hψ : ContDiffAt ℝ n ψ 0) (hY : ContDiffAt ℝ n Y (F,ψ 0)) :
    ContDiffAt ℝ n (fun q : FullCoefficients k × Tangent => sectionGaussY Y q.1 (ψ q.2)) (F,0) := by
  have hψ' : ContDiffAt ℝ n (fun q : FullCoefficients k × Tangent => ψ q.2) (F,0) :=
    hψ.comp (F, (0 : Tangent)) contDiffAt_snd
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ n (fun q : FullCoefficients k × Tangent => Y (q.1,ψ q.2)) (F,0)
    exact hY.comp (F,(0:Tangent)) (contDiffAt_fst.prodMk hψ')
  · change ContDiffAt ℝ n (fun q : FullCoefficients k × Tangent => ψ q.2 1) (F,0)
    exact ((contDiffAt_pi.mp hψ) 1).comp (F,(0:Tangent)) contDiffAt_snd

theorem gaussScalarInSeed_contDiffAt {k : ℕ} {n : WithTop ℕ∞}
    (r : ℕ) (C Y : FullCoefficients k × Tangent → ℝ) (ψ : Tangent → Tangent)
    (F : FullCoefficients k) (hψ : ContDiffAt ℝ n ψ 0) (hY : ContDiffAt ℝ n Y (F,ψ 0))
    (hC : ContDiffAt ℝ n C (F,sectionGaussY Y F (ψ 0))) :
    ContDiffAt ℝ n (gaussScalarInSeed r C Y ψ) (F,0) := by
  exact (physicalScalar_contDiffAt r C _ hC).comp (F,0)
    (contDiffAt_fst.prodMk (sectionGaussY_joint_contDiffAt Y ψ F hψ hY))

theorem graphInReference_contDiffAt {k : ℕ} {n : WithTop ℕ∞}
    (C : FullCoefficients k × Tangent → ℝ) (G : Tangent →L[ℝ] Tangent)
    (F : FullCoefficients k) (hC : ContDiffAt ℝ n C (F,0)) :
    ContDiffAt ℝ n (graphInReference C G) (F,0) := by
  have h : ContDiffAt ℝ n C (F,G 0) := by simpa using hC
  exact h.comp (F,0) (contDiffAt_fst.prodMk (G.contDiff.contDiffAt.comp _ contDiffAt_snd))

theorem rowGerm_contDiffAt {k m : ℕ} {n : WithTop ℕ∞}
    (C Y : FullCoefficients k × Tangent → ℝ) (ψ : Tangent → Tangent) (G : Tangent →L[ℝ] Tangent)
    (F : FullCoefficients k) (a : Rows k) (hψ : ContDiffAt ℝ n ψ 0)
    (hY : ContDiffAt ℝ n Y (F,ψ 0)) (hC : ContDiffAt ℝ n C (F,0))
    (hCY : ContDiffAt ℝ n C (F,sectionGaussY Y F (ψ 0))) :
    ContDiffAt ℝ n (rowGerm m C Y ψ G a) (F,0) := by
  unfold rowGerm
  split
  · exact graphInReference_contDiffAt C G F hC
  · exact gaussScalarInSeed_contDiffAt _ C Y ψ F hψ hY hCY

theorem fullGaussAtlas_row_fderiv {k m : ℕ}
    (w : Bool) (C Y : FullCoefficients k × Tangent → ℝ)
    (ψ : Tangent → Tangent) (G : Tangent →L[ℝ] Tangent)
    (F R : FullCoefficients k) (a : Rows k)
    (hψ : ContDiffAt ℝ (2*k+1 : ℕ) ψ 0) (hY : ContDiffAt ℝ (2*k+1 : ℕ) Y (F,ψ 0))
    (hC : ContDiffAt ℝ (2*k+1 : ℕ) C (F,0))
    (hCY : ContDiffAt ℝ (2*k+1 : ℕ) C (F,sectionGaussY Y F (ψ 0))) :
    fderiv ℝ (fun P => fullGaussAtlas k m w C Y ψ G P a) F R =
      spatialTaylorCoeff (rowPair w a).1 (rowPair w a).2
        (fun u => fderiv ℝ (fun P => rowGerm m C Y ψ G a (P,u)) F R) := by
  exact fderiv_parameter_spatialTaylorCoeff _ _ _ _ _
    ((rowGerm_contDiffAt C Y ψ G F a hψ hY hC hCY).of_le
      (by exact_mod_cast Nat.add_le_add_right (rowPair_totalOrder w a) 1))

end PaperI.GaussAtlas
