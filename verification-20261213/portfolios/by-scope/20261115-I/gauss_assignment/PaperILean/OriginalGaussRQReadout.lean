import PaperILean.OriginalGaussJointReadout
import PaperILean.OriginalGaussShapeWindowFormat

/-! The exact augmented state over the original RQ orbit. The coefficient
readout and physical center/matrix use the same absolute lifted Gauss
frame. The physical data are parameters, not integration variables. -/

noncomputable section
namespace PaperI
open FirstOrder Set
open scoped BigOperators Matrix
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev GaussPhysicalCoordinates := Fin 3 ⊕ (Fin 3 × Fin 3)
abbrev GaussAugmentedPullbackInput (k : ℕ) := (MonomialIndex k ⊕ Fin 6) ⊕ GaussPhysicalCoordinates
abbrev GaussRQLiftInput (k : ℕ) := OriginalGaussLiftCoordinates k ⊕ GaussPhysicalCoordinates

def gaussRQCenter (x : GaussPhysicalCoordinates → ℝ) : PhysicalSpace :=
  x ∘ Sum.inl

def gaussRQMatrix (x : GaussPhysicalCoordinates → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => x (.inr (i,j))

def gaussRQLiftPhase {k : ℕ} (x : GaussRQLiftInput k → ℝ) : CoefficientSpace k :=
  x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl

def gaussRQLiftPoint {k : ℕ} (x : GaussRQLiftInput k → ℝ) : OriginalGaussPlane :=
  x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr

def gaussRQLiftRoot {k : ℕ} (x : GaussRQLiftInput k → ℝ) : OriginalGaussPlane :=
  x ∘ Sum.inl ∘ Sum.inr

def gaussRQLiftFrame {k : ℕ} (n : ℕ) (x : GaussRQLiftInput k → ℝ) : Fin 6 → ℝ :=
  originalGaussLiftFrame (n := n) (gaussRQLiftPhase x) (gaussRQLiftPoint x) (gaussRQLiftRoot x)

def gaussRQStateAt {k : ℕ} (n : ℕ) (x : GaussRQLiftInput k → ℝ) : AugmentedState k :=
  originalGaussAugmentedPullback (gaussRQLiftPhase x) (gaussRQCenter (x ∘ Sum.inr))
    (gaussRQMatrix (x ∘ Sum.inr)) (gaussRQLiftFrame n x)

theorem gauss_augmented_pullback_joint_polynomial (k : ℕ) :
    ∃ Q : AugmentedCoordinateIndex k → MvPolynomial (GaussAugmentedPullbackInput k) ℝ,
      ∀ (x : GaussAugmentedPullbackInput k → ℝ),
        (fun i => MvPolynomial.eval x (Q i)) = augmentedStateCoordinates k
          (originalGaussAugmentedPullback (fun j => x (.inl (.inl j)))
            (gaussRQCenter (x ∘ Sum.inr)) (gaussRQMatrix (x ∘ Sum.inr))
            (fun j => x (.inl (.inr j)))) := by
  obtain ⟨C,hC⟩ := originalGauss_joint_coefficient_pullback_polynomial k
  let p (i : Fin 3) : MvPolynomial (GaussAugmentedPullbackInput k) ℝ :=
    MvPolynomial.X (.inr (.inl i))
  let M (i j : Fin 3) : MvPolynomial (GaussAugmentedPullbackInput k) ℝ :=
    MvPolynomial.X (.inr (.inr (i,j)))
  let a (j : Fin 6) : MvPolynomial (GaussAugmentedPullbackInput k) ℝ :=
    MvPolynomial.X (.inl (.inr j))
  let t : Fin 3 → MvPolynomial (GaussAugmentedPullbackInput k) ℝ := ![a 2,a 4,a 5]
  let L : Matrix (Fin 3) (Fin 3) (MvPolynomial (GaussAugmentedPullbackInput k) ℝ) :=
    !![1,a 0,a 1;0,1,a 3;0,0,1]
  refine ⟨Sum.elim (fun j => MvPolynomial.rename Sum.inl (C j))
    (Sum.elim (fun i => p i + ∑ j, M i j * t j)
      (fun ij => ∑ l, M ij.1 l * L l ij.2)),?_⟩
  intro x
  have ht (j : Fin 3) : MvPolynomial.eval x (t j) =
      (![x (.inl (.inr 2)),x (.inl (.inr 4)),x (.inl (.inr 5))] : PhysicalSpace) j := by
    fin_cases j <;> simp [t,a]
  have hL (i j : Fin 3) : MvPolynomial.eval x (L i j) =
      originalUpperLinearMatrix (fun i => x (.inl (.inr i))) i j := by
    fin_cases i <;> fin_cases j <;> simp [L,a,originalUpperLinearMatrix]
  ext i
  rcases i with i | (i | ⟨i,j⟩)
  · change MvPolynomial.eval x (MvPolynomial.rename Sum.inl (C i)) =
      originalUpperCoefficientPullback (fun j => x (.inl (.inl j))) (fun j => x (.inl (.inr j))) i
    rw [MvPolynomial.eval_rename]
    have hc : x ∘ Sum.inl = Sum.elim (fun j => x (.inl (.inl j))) (fun j => x (.inl (.inr j))) := by
      ext j
      cases j <;> rfl
    rw [hc]
    exact hC _ _ i
  · change MvPolynomial.eval x (p i + ∑ j, M i j * t j) =
      (gaussRQCenter (x ∘ Sum.inr) + gaussRQMatrix (x ∘ Sum.inr) *ᵥ
        ![x (.inl (.inr 2)),x (.inl (.inr 4)),x (.inl (.inr 5))]) i
    simp only [map_add,map_sum,map_mul,Pi.add_apply,p,M,MvPolynomial.eval_X,ht,
      Matrix.mulVec,dotProduct,gaussRQCenter,gaussRQMatrix,Function.comp_apply]
  · change MvPolynomial.eval x (∑ l, M i l * L l j) =
      (gaussRQMatrix (x ∘ Sum.inr) * originalUpperLinearMatrix (fun i => x (.inl (.inr i)))) i j
    simp only [Matrix.mul_apply,map_sum,map_mul,M,MvPolynomial.eval_X,hL,
      gaussRQMatrix,Function.comp_apply]

theorem gauss_selectedGraph_precompose_coordinates {α β γ : Type}
    (j : α → β) (f : (α → ℝ) → γ → ℝ)
    (h : (univ : Set ℝ).Definable Language.ring (selectedFunctionGraph univ f)) :
    (univ : Set ℝ).Definable Language.ring
      (selectedFunctionGraph univ (fun x : β → ℝ => f (x ∘ j))) := by
  exact h.preimage_comp (Sum.elim (Sum.inl ∘ j) Sum.inr)

theorem gauss_selectedGraph_coordinates {α β : Type} [Finite α] [Fintype β]
    (j : β → α) : (univ : Set ℝ).Definable Language.ring
      (selectedFunctionGraph univ (fun x : α → ℝ => x ∘ j)) := by
  simpa only [MvPolynomial.eval_X] using
    cad_selectedGraph_polynomial (Set.definable_univ : (univ : Set ℝ).Definable Language.ring
      (univ : Set (α → ℝ))) (fun i => MvPolynomial.X (j i))

theorem gauss_rq_augmented_state_definable (k n : ℕ) :
    (univ : Set ℝ).Definable Language.ring
      (selectedFunctionGraph univ (fun x : GaussRQLiftInput k → ℝ =>
        augmentedStateCoordinates k (gaussRQStateAt n x))) := by
  let iF : MonomialIndex k → GaussRQLiftInput k := Sum.inl ∘ Sum.inl ∘ Sum.inl
  let f : (GaussRQLiftInput k → ℝ) → GaussAugmentedPullbackInput k → ℝ :=
    fun x => Sum.elim (Sum.elim (x ∘ iF) (gaussRQLiftFrame n x)) (x ∘ Sum.inr)
  have hf₀ := gauss_selectedGraph_coordinates iF
  have hf₁ := gauss_selectedGraph_precompose_coordinates
    (Sum.inl : OriginalGaussLiftCoordinates k → GaussRQLiftInput k) _
    (originalGauss_joint_lift_frame_definable k n)
  have hf₂ := gauss_selectedGraph_coordinates
    (Sum.inr : GaussPhysicalCoordinates → GaussRQLiftInput k)
  have hf : (univ : Set ℝ).Definable Language.ring (selectedFunctionGraph univ f) :=
    cad_selectedGraph_pair (cad_selectedGraph_pair hf₀ hf₁) hf₂
  obtain ⟨Q,hQ⟩ := gauss_augmented_pullback_joint_polynomial k
  have hg := cad_selectedGraph_polynomial (Set.definable_univ :
    (univ : Set ℝ).Definable Language.ring (univ : Set (GaussAugmentedPullbackInput k → ℝ))) Q
  have heq : (fun (x : GaussRQLiftInput k → ℝ) i => MvPolynomial.eval (f x) (Q i)) =
      fun x => augmentedStateCoordinates k (gaussRQStateAt n x) := by
    funext x
    exact hQ (f x)
  have h := cad_selectedGraph_comp hf hg (fun _ _ => mem_univ _)
  change (univ : Set ℝ).Definable Language.ring
    (selectedFunctionGraph univ (fun (x : GaussRQLiftInput k → ℝ) i => MvPolynomial.eval (f x) (Q i))) at h
  rwa [heq] at h

end PaperI
