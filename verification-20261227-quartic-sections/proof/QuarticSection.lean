import CurveLength
import PaidFourDyadic
import IncPackCatalogue

/-! II777, II870–879, II5150–5163. Finite regular assignment before
anchoring. Level 0 includes short intervals and constant corrected
representatives. A positive level has a genuine prepared section,
with no assumed middle-side bound or coefficient moment. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.RegularSectionDifferential
open PaperII.CurveSection PaperII.LowDegrees Finset MeasureTheory
open scoped Classical ENNReal
namespace PaperII.Quartic
variable {κ : Type} [Fintype κ]

def Piece (P δ : ℝ) (w : ℕ) (S : AugmentedState 4) (x : κ → Gp)
    (J : Finset κ) (n : ℤ) : Prop :=
  0 ≤ n ∧ ∃ (a b : ℝ) (g : ℝ → Gp),
    a ≤ b ∧ b-a ≤ shell n ∧
    (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ g t) ∧
    ContinuousOn (deriv g) (Set.Icc a b) ∧
    (∀ t ∈ Set.Icc a b, ‖originalAffineBodyCoordinates (g t) (deriv g t)‖ ≤ P^w) ∧
    (∀ j ∈ J, ∃ s ∈ Set.Icc a b, ∃ r : Gp, ‖r‖ ≤ 1 ∧ originalUpperAffineComp (x j) r = g s) ∧
    (0 < n → shell n ≤ 2*(b-a) ∧ Prepared P δ w S g a b)

omit [Fintype κ] in
theorem piece_cutoff {w r : ℕ} {P δ L θ : ℝ} {hL : 0 < L}
    {d : CoarseShapeIndex L hL} {x : κ → Gp} {J : Finset κ} {n : ℤ} {ℓ : Fin 3 → ℝ}
    {F : CoefficientSpace 4}
    (hc : LengthBound w r δ) (hP : 2 ≤ P) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hf : ∀ j ∈ J, ∃ (u : AffineIndex (FineShapeIndex L 1 θ d.val)) (c : PhysicalSpace)
        (A : Matrix (Fin 3) (Fin 3) ℝ),
      IncFrame.Data ℓ c (coarseIndexFrame L θ hL ⟨d,u⟩).val (x j) A)
    (hj : J.Nonempty)
    (hp : Piece P δ w (FollowLabel.diagonalState ℓ F) x J n) :
    shell n ≤ P^r/d.val 1 := by
  obtain ⟨hn,a,b,g,_,_,_,_,hv,ho,hreg⟩ := hp
  rcases hn.eq_or_lt with h|h
  · have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2 1
    rw [← h,show shell 0 = 1 by norm_num [shell]]
    exact (one_le_div hd.1).mpr (hd.2.2.trans (one_le_pow₀ (by linarith)))
  obtain ⟨j,hj⟩ := hj
  obtain ⟨u,c,A,hd⟩ := hf j hj
  exact hc hd hθ hθ' hP F g (hreg h).2 hv (ho j hj) (hreg h).1

def ChartTail (P d₁ d₂ : ℝ) (w r : ℕ)
    (E : κ → ℤ → Set (CoefficientSpace 4)) : Prop :=
  ∀ j n, 0 < n → shell n ≤ P^r/d₂ →
    coefficientMeasure 4 (E j n) ≤
    ENNReal.ofReal (P^w * (1+Real.log P+Real.log d₁⁻¹)^w * shell n^(-(36:ℝ)))

def Curves (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (sel : CoefficientSpace 4 → κ → Prop) (U : Set (CoefficientSpace 4))
    (x : κ → Gp) (ℓ : Fin 3 → ℝ) (P d₁ d₂ δ : ℝ) (w r : ℕ) : Prop :=
  ∃ Ed Er : κ → ℤ → Set (CoefficientSpace 4),
    ChartTail P d₁ d₂ w r Ed ∧ ChartTail P d₁ d₂ w r Er ∧
    ∀ F ∈ U, ∃ (f : κ → ℕ) (level : ℕ → ℤ),
      let J := univ.filter (sel F)
      (∀ i ∈ J.image f, Piece P δ w (FollowLabel.diagonalState ℓ F) x
        (J.filter (fun j => f j = i)) (level i)) ∧
      (∀ m, (((J.image f).filter (fun i => level i = m)).card : ℝ) ≤
        P^w * (1+Real.log P+Real.log d₁⁻¹)^w) ∧
      (∀ j ∈ J, 0 < level (f j) →
        affineCoefficientMap 4 (c j) (B j) F ∈ Ed j (level (f j)) ∪ Er j (level (f j)))

#print axioms piece_cutoff
end PaperII.Quartic
