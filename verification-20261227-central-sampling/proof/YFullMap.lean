import YExchange
import AScale

/-! I1631–1635. The full interchange as an affine pullback on the
nonconstant coefficient space. The last shear acts on the output
and its parameter has the opposite sign. -/
noncomputable section
open PaperI PaperI.OriginalNets
open scoped Classical
namespace PaperII.YChart.Swap

def fullLinear (r₀ r : ℝ) (g : Gp) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1-r₀*g 0, -r₀ + r*(1-r₀*g 0), g 3 - r₀*g 1;
     g 0, 1+r*g 0, g 1;
     0, 0, 1]

def fullShift (r₀ : ℝ) (g : Gp) : PhysicalSpace :=
  ![g 4-r₀*g 2,g 2,g 5]

def shearGp (r : ℝ) : Gp := ![-r,0,0,0,0,0]

theorem full_row (r₀ r : ℝ) (g : Gp) (x : Row) :
    let y := ![x 0,x 1,x 2]
    let v := Matrix.vecMul y (fullLinear r₀ r g)
    full r₀ r g x = ![v 0,v 1,v 2,x 3+dotProduct y (fullShift r₀ g)] := by
  intro y v
  funext i
  fin_cases i <;> simp [v,y,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,
    fullLinear,fullShift,full,image] <;> ring

theorem full_point (r₀ r : ℝ) (g : Gp) (x : PhysicalSpace) :
    affinePoint (fullShift r₀ g) (fullLinear r₀ r g) x =
      originalUpperAffineEval (shearGp r₀) (affinePoint 0 exchangeMatrix
        (originalUpperAffineEval g (affinePoint 0 exchangeMatrix
          (originalUpperAffineEval (shearGp (-r)) x)))) := by
  funext i
  fin_cases i <;> simp [affinePoint,fullLinear,fullShift,originalUpperAffineEval,shearGp,
    exchangeMatrix,Fin.sum_univ_succ] <;> ring

theorem full_factor {k : ℕ} (r₀ r : ℝ) (g : Gp) (F : CoefficientSpace k) :
    affineCoefficientMap k (fullShift r₀ g) (fullLinear r₀ r g) F =
      originalUpperCoefficientPullback (exchangeMap k
        (originalUpperCoefficientPullback (exchangeMap k
          (originalUpperCoefficientPullback F (shearGp r₀))) g)) (shearGp (-r)) := by
  apply coefficient_ext
  intro x
  have hu (s : ℝ) : (![shearGp s 2,shearGp s 4,shearGp s 5] : PhysicalSpace) = 0 := by
    funext i
    fin_cases i <;> rfl
  have hv : fullShift r₀ g = originalUpperAffineEval (shearGp r₀)
      (affinePoint 0 exchangeMatrix ![g 2,g 4,g 5]) := by
    funext i
    fin_cases i <;> simp [fullShift,originalUpperAffineEval,shearGp,affinePoint,
      exchangeMatrix,Fin.sum_univ_succ]
    ring
  rw [phase_affineCoefficientMap,full_point,hv]
  rw [originalUpperCoefficientPullback_phase,hu,phase_zero,sub_zero]
  rw [exchangeMap,phase_affineCoefficientMap,phase_zero,sub_zero]
  rw [originalUpperCoefficientPullback_phase]
  simp only [exchangeMap,phase_affineCoefficientMap,phase_zero,sub_zero,
    originalUpperCoefficientPullback_phase,hu]

theorem full_entry {k : ℕ} (r₀ r : ℝ) (g : Gp) (ν μ : MonomialIndex k) :
    SamplingScaling.entry k (fullShift r₀ g) (fullLinear r₀ r g) ν μ =
      originalUpperCoefficientPullback (exchangeMap k
        (originalUpperCoefficientPullback (exchangeMap k
          (originalUpperCoefficientPullback (Pi.single μ 1) (shearGp r₀))) g)) (shearGp (-r)) ν := by
  rw [SamplingScaling.entry_eq_coefficientMap,full_factor]

#print axioms full_row
#print axioms full_point
#print axioms full_factor
#print axioms full_entry

end PaperII.YChart.Swap
