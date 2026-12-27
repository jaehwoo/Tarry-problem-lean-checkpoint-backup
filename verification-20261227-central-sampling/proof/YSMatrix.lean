import YSSlot

/-! II1037–1039. The physical linear part and translation are obtained
from the first three homogeneous rows, before axis normalization. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span ScaledSlot)
open PaperII.FChart (firstRate)
namespace PaperII.YChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 4} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 4} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

open PaperI.SamplingScaling PaperII.AChart

def basisRow (i : Fin 3) : Row := fun j => if i.castSucc = j then 1 else 0

theorem basis_bound (i : Fin 3) : ‖basisRow i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro j
  unfold basisRow
  split <;> simp

def physicalLinear (g : Row → Row) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i k => g (basisRow i) k.castSucc
def physicalShift (g : Row → Row) : PhysicalSpace := fun i => g (basisRow i) 3
def invScale (X Y Z : ℝ) : Fin 3 → ℝ := ![X⁻¹,Y⁻¹,Z⁻¹]

theorem homogeneous {r₀ r : ℝ} {g : Gp} (s : ℝ) (p : Row) :
    full r₀ r g (s • p) = s • full r₀ r g p := by
  ext i
  fin_cases i <;> simp [full,image] <;> ring

theorem basis_inverse (X Y Z : ℝ) (i : Fin 3) :
    scale X⁻¹ Y⁻¹ Z⁻¹ (basisRow i) = invScale X Y Z i • basisRow i := by
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [basisRow,scale,invScale,Fin.castSucc,Fin.ext_iff] <;> decide

theorem basis_forward (X Y Z : ℝ) (p : Row) (i : Fin 3) :
    scale X Y Z p i.castSucc = p i.castSucc * (invScale X Y Z i)⁻¹ := by
  fin_cases i <;> simp [scale,invScale,Fin.castSucc,mul_comm]

theorem matrix_identity (X Y Z s : ℝ) (i : Fin 3) :
    let g := fun p => swPath A j h x f ψ δ p s
    let n := normalized A j h x f ψ δ X Y Z (basisRow i) s
    (∀ k : Fin 3, n k.castSucc = conjugateLinear (invScale X Y Z) (physicalLinear g) i k) ∧
      n 3 = conjugateShift (invScale X Y Z) (physicalShift g) i := by
  intro g n
  have he : n = scale X Y Z (invScale X Y Z i • g (basisRow i)) := by
    unfold n normalized
    rw [basis_inverse]
    simp only [g,swPath,homogeneous]
  rw [he]
  constructor
  · intro k
    rw [basis_forward,conjugateLinear,Matrix.mul_diagonal,Matrix.diagonal_mul]
    rfl
  · simp [conjugateShift,physicalShift,scale,Matrix.mulVec_diagonal]

#print axioms basis_bound
#print axioms homogeneous
#print axioms basis_inverse
#print axioms basis_forward
#print axioms matrix_identity
end PaperII.YChart.Swap

