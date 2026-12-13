import PaperILean.OriginalGaussRQReadout
import PaperILean.OriginalGaussCommonRootCover

/-! A joint first-order description of the actual lifted Gauss windows, using
the same complete coefficient vector, augmented translation test and all
three ordered shape ratios. -/

noncomputable section
namespace PaperI
open FirstOrder Set
open scoped Matrix
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev GaussPivotWindows := Fin 3 ⊕ (Fin 3 ⊕ Fin 3)

def gaussPivotWindow (strict : Bool) (x : GaussPivotWindows → ℝ) : Prop :=
  let le := if strict then (· < ·) else (· ≤ ·)
  ∀ i : Fin 3, le (x (.inr (.inl i))) |x (.inl i)| ∧
    le |x (.inl i)| (x (.inr (.inr i)))

theorem gauss_pivotWindow_definable (strict : Bool) :
    (univ : Set ℝ).Definable Language.ring {x | gaussPivotWindow strict x} := by
  let a (i : Fin 3) : MvPolynomial GaussPivotWindows ℝ := .X (.inl i)
  let l (i : Fin 3) : MvPolynomial GaussPivotWindows ℝ := .X (.inr (.inl i))
  let u (i : Fin 3) : MvPolynomial GaussPivotWindows ℝ := .X (.inr (.inr i))
  cases strict
  · have hL := fun i => (realPolynomial_le_definable (l i) (a i)).union
      (realPolynomial_le_definable (l i) (-(a i)))
    have hU := fun i => (realPolynomial_le_definable (a i) (u i)).inter
      (realPolynomial_le_definable (-(a i)) (u i))
    convert realDefinable_finite_all (fun i => (hL i).inter (hU i)) using 1
    ext x
    simp only [gaussPivotWindow,Bool.false_eq_true,if_false,abs_eq_max_neg,max_le_iff,le_max_iff,
      mem_setOf_eq,mem_union,mem_inter_iff,a,l,u,map_neg,MvPolynomial.eval_X]
  · have hL := fun i => ((realPolynomial_le_definable (a i) (l i)).compl).union
      ((realPolynomial_le_definable (-(a i)) (l i)).compl)
    have hU := fun i => ((realPolynomial_le_definable (u i) (a i)).compl).inter
      ((realPolynomial_le_definable (u i) (-(a i))).compl)
    convert realDefinable_finite_all (fun i => (hL i).inter (hU i)) using 1
    ext x
    simp only [gaussPivotWindow,if_true,abs_eq_max_neg,max_lt_iff,lt_max_iff,mem_setOf_eq,
      mem_union,mem_inter_iff,mem_compl_iff,not_le,a,l,u,map_neg,MvPolynomial.eval_X]

def gauss_stopWindow (strict : Bool) {k : ℕ} (x : OriginalGaussStopVariable k → ℝ) : Prop :=
  if strict then ∃ a : ℝ, x (.inl ()) < a ∧
    originalGaussStopWindow (Sum.elim (fun _ => a) (x ∘ Sum.inr))
  else originalGaussStopWindow x

theorem gauss_stopWindow_definable (k : ℕ) (strict : Bool) :
    (univ : Set ℝ).Definable Language.ring
      {x : OriginalGaussStopVariable k → ℝ | gauss_stopWindow strict x} := by
  cases strict
  · exact originalGaussStopWindow_definable k
  · let ι : OriginalGaussStopVariable k → OriginalGaussStopVariable k ⊕ Unit :=
      Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    have hs := (originalGaussStopWindow_definable k).preimage_comp ι
    have hl := (realPolynomial_le_definable
      (MvPolynomial.X (Sum.inr () : OriginalGaussStopVariable k ⊕ Unit))
      (MvPolynomial.X (Sum.inl (Sum.inl ())))).compl
    convert realDefinable_exists (hl.inter hs) using 1
    ext x
    simp only [gauss_stopWindow,if_true,mem_setOf_eq,mem_inter_iff,mem_compl_iff,
      not_le,MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr,mem_preimage]
    have he (v : Unit → ℝ) : Sum.elim x v ∘ ι = Sum.elim (fun _ : Unit => v ()) (x ∘ Sum.inr) := by
      ext i
      rcases i with i|i
      · cases i
        rfl
      · rfl
    constructor
    · rintro ⟨a,ha,h⟩
      exact ⟨fun _ => a,ha,by rw [he]; exact h⟩
    · rintro ⟨v,hv,hs⟩
      exact ⟨v (),hv,by rwa [he] at hs⟩

theorem gauss_physical_det_definable :
    (univ : Set ℝ).Definable Language.ring
      {x : ((Fin 3 × Fin 3) ⊕ Unit) → ℝ |
        (Matrix.of fun (i j : Fin 3) => x (.inl (i,j))).det = x (.inr ())} := by
  let A : Matrix (Fin 3) (Fin 3) (MvPolynomial ((Fin 3 × Fin 3) ⊕ Unit) ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (.inl (i,j))
  convert realPolynomial_zero_definable (A.det-MvPolynomial.X (.inr ())) using 1
  ext x
  simp only [mem_setOf_eq,map_sub,MvPolynomial.eval_X,sub_eq_zero,RingHom.map_det]
  have hM : (MvPolynomial.eval x).mapMatrix A =
      (Matrix.of fun (i j : Fin 3) => x (.inl (i,j))) := by
    ext i j
    simp [A, RingHom.mapMatrix_apply, MvPolynomial.eval_X]
  rw [hM]

abbrev GaussWindowSize := Fin 8 ⊕ (Fin 3 ⊕ (Fin 3 ⊕ Fin 3))
abbrev GaussWindowActualVariables (k : ℕ) :=
  ((AugmentedCoordinateIndex k ⊕ Fin 3) ⊕ MonomialIndex k) ⊕ GaussWindowSize

-- Variable indices 0..7: augmented, defect, position, matrix, shape lo/hi, stop and det.
def gauss_windowTests {k : ℕ} (strict : Bool) (x : GaussWindowActualVariables k → ℝ) : Prop :=
  let s := x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
  let p := x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr
  let model := x ∘ Sum.inl ∘ Sum.inr
  let ω := x ∘ Sum.inr ∘ Sum.inl
  let d := x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let lo := x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let hi := x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr
  let A := fun (ij : Fin 3 × Fin 3) => s (.inr (.inr ij))
  originalGaussUpperWindows (k := k) strict (Sum.elim s (Sum.elim model ![ω 0,ω 1,ω 2,ω 3])) ∧
  originalGaussPhysicalShape strict (Sum.elim (Sum.elim A d)
    (Sum.elim (fun _ => ω 4) (fun _ => ω 5))) ∧
  gauss_stopWindow (k := k) strict (Sum.elim (fun _ => ω 6) s) ∧
  (Matrix.of fun (i j : Fin 3) => A (i,j)).det = ω 7 ∧
  gaussPivotWindow strict (Sum.elim p (Sum.elim lo hi))

theorem gauss_windowTests_definable (k : ℕ) (strict : Bool) :
    (univ : Set ℝ).Definable Language.ring
      {x : GaussWindowActualVariables k → ℝ | gauss_windowTests strict x} := by
  let X := GaussWindowActualVariables k
  let s : AugmentedCoordinateIndex k → X := Sum.inl ∘ Sum.inl ∘ Sum.inl
  let p : Fin 3 → X := Sum.inl ∘ Sum.inl ∘ Sum.inr
  let model : MonomialIndex k → X := Sum.inl ∘ Sum.inr
  let ω : Fin 8 → X := Sum.inr ∘ Sum.inl
  let d : Fin 3 → X := Sum.inr ∘ Sum.inr ∘ Sum.inl
  let lo : Fin 3 → X := Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let hi : Fin 3 → X := Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr
  let A : Fin 3 × Fin 3 → X := fun ij => s (.inr (.inr ij))
  let up : OriginalGaussUpperWindowsVariable k → X :=
    Sum.elim s (Sum.elim model (fun i => ω (i.castLE (by decide))))
  let sh : OriginalGaussShapeVariables → X :=
    Sum.elim (Sum.elim A d) (Sum.elim (fun _ => ω 4) (fun _ => ω 5))
  let st : OriginalGaussStopVariable k → X := Sum.elim (fun _ => ω 6) s
  let det : ((Fin 3 × Fin 3) ⊕ Unit) → X := Sum.elim A (fun _ => ω 7)
  let pi : GaussPivotWindows → X := Sum.elim p (Sum.elim lo hi)
  convert ((originalGaussUpperWindows_definable k strict).preimage_comp up).inter
    (((originalGaussPhysicalShape_definable strict).preimage_comp sh).inter
      (((gauss_stopWindow_definable k strict).preimage_comp st).inter
        ((gauss_physical_det_definable.preimage_comp det).inter
          ((gauss_pivotWindow_definable strict).preimage_comp pi)))) using 1

end PaperI
