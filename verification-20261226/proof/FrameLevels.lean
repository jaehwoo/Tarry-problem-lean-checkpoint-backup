import ThinNullPhysicalSet
import ThinGaussBands
import PaperILean.OriginalFullParentCoreAbsoluteFrames

/-! The lifted regular locus is defined before introducing any physical
parameters. Each height is fixed by an equation in the same family. -/
noncomputable section
namespace PaperI.ThinSource
open Set MvPolynomial FirstOrder FullParentCore
open FullParentCore.Planar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def regularRows {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (g : Frame) : Prop :=
  originalNullFrameRows F n g ∧
  originalNormalPhase F (n+1) (frameCenter g) ≠ 0 ∧
  normalSecondForm F n (frameCenter g) (frameZ g) (frameY g) ≠ 0

abbrev Coords (k : ℕ) := (MonomialIndex k ⊕ Unit) ⊕ Fin 6

def frameLevels (k n : ℕ) : Set (Coords k → ℝ) :=
  {v | v (.inr 5) = v (.inl (.inr ())) ∧
    regularRows (fun i => v (.inl (.inl i))) n (fun j => v (.inr j))}

theorem frameLevels_definable (k n : ℕ) :
    (univ : Set ℝ).Definable Language.ring (frameLevels k n) := by
  let F : MonomialIndex k → MvPolynomial (Coords k) ℝ := fun i => X (.inl (.inl i))
  let g : Fin 6 → MvPolynomial (Coords k) ℝ := fun i => X (.inr i)
  let x := ![g 2,g 4,g 5]
  let y := ![g 0,1,0]
  let z := ![g 1,g 3,1]
  have h := (realPolynomial_eq_definable (g 5) (X (.inl (.inr ())))).inter
    ((originalNullFrameRows_definable F g n).inter
      ((realPolynomial_zero_definable (originalNormalValuePolynomial F x (n+1))).compl.inter
        (realPolynomial_zero_definable (originalNormalSecondPolynomial F x z y n)).compl))
  have hx (v : Coords k → ℝ) : (fun i => eval v (x i)) = frameCenter (fun j => v (.inr j)) := by
    funext i
    fin_cases i <;> simp [x,g,frameCenter]
  have hy (v : Coords k → ℝ) : (fun i => eval v (y i)) = frameY (fun j => v (.inr j)) := by
    funext i
    fin_cases i <;> simp [y,g,frameY]
  have hz (v : Coords k → ℝ) : (fun i => eval v (z i)) = frameZ (fun j => v (.inr j)) := by
    funext i
    fin_cases i <;> simp [z,g,frameZ]
  simp only [originalNormalValuePolynomial_eval,originalNormalSecondPolynomial_eval,hx,hy,hz,
    F,g,eval_X] at h
  exact h

#print axioms regularRows
#print axioms frameLevels
#print axioms frameLevels_definable
end PaperI.ThinSource
