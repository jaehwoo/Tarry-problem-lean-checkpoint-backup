import PaperILean.OriginalGaussPhysicalWindowFormat
import PaperILean.PolynomialSingularValueDefinability

/-! The physical shape uses all three ordered singular values of the
actual RQ frame, with multiplicities and with the original dyadic lengths. -/
noncomputable section
open scoped Matrix
namespace PaperI
open FirstOrder Set
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev OriginalGaussShapeVariables :=
  ((Fin 3 × Fin 3) ⊕ Fin 3) ⊕ (Unit ⊕ Unit)

def originalGaussPhysicalShape (strict : Bool) (x : OriginalGaussShapeVariables → ℝ) : Prop :=
  let B : Matrix (Fin 3) (Fin 3) ℝ := fun i j => x (.inl (.inl (i,j)))
  let d : Fin 3 → ℝ := fun i => x (.inl (.inr i))
  let L := x (Sum.inr (Sum.inl ()))
  let U := x (Sum.inr (Sum.inr ()))
  let le := if strict then (· < ·) else (· ≤ ·)
  (∀ i, 0 < d i) ∧
  ∀ i : Fin 3, le (L*d i) (descendingSingularValues B (Fin.rev i)) ∧
    le (descendingSingularValues B (Fin.rev i)) (U*d i)

theorem originalGaussPhysicalShape_definable (strict : Bool) :
    (univ : Set ℝ).Definable Language.ring
      {x : OriginalGaussShapeVariables → ℝ | originalGaussPhysicalShape strict x} := by
  let V := OriginalGaussShapeVariables
  let Q (i j : Fin 3) : MvPolynomial (V ⊕ Fin 3) ℝ :=
    MvPolynomial.X (.inl (.inl (.inl (i,j))))
  let s (i : Fin 3) : MvPolynomial (V ⊕ Fin 3) ℝ := MvPolynomial.X (.inr i)
  let d (i : Fin 3) : MvPolynomial (V ⊕ Fin 3) ℝ := MvPolynomial.X (.inl (.inl (.inr i)))
  let L : MvPolynomial (V ⊕ Fin 3) ℝ := MvPolynomial.X (.inl (.inr (.inl ())))
  let U : MvPolynomial (V ⊕ Fin 3) ℝ := MvPolynomial.X (.inl (.inr (.inr ())))
  have hD := realDefinable_finite_all (fun i : Fin 3 => (realPolynomial_le_definable (d i) 0).compl)
  have hGram := polynomialOrderedGramCertificate_definable Q s
  cases strict
  · have hLow := realDefinable_finite_all (fun i : Fin 3 => realPolynomial_le_definable (L*d i) (s (Fin.rev i)))
    have hUp := realDefinable_finite_all (fun i : Fin 3 => realPolynomial_le_definable (s (Fin.rev i)) (U*d i))
    convert realDefinable_exists (hGram.inter (hD.inter (hLow.inter hUp))) using 1
    ext x
    simp only [originalGaussPhysicalShape,Bool.false_eq_true,if_false,mem_setOf_eq,
      mem_inter_iff,mem_compl_iff,not_le,Q,s,d,L,U,MvPolynomial.eval_X,map_zero,map_mul,
      Sum.elim_inl,Sum.elim_inr,orderedGramCertificate_iff]
    constructor
    · rintro ⟨hp,h⟩
      exact ⟨_,rfl,hp,(fun i => (h i).1),fun i => (h i).2⟩
    · rintro ⟨w,hw,hp,hL,hU⟩
      exact ⟨hp,fun i => by rw [← hw]; exact ⟨hL i,hU i⟩⟩
  · have hLow := realDefinable_finite_all
      (fun i : Fin 3 => (realPolynomial_le_definable (s (Fin.rev i)) (L*d i)).compl)
    have hUp := realDefinable_finite_all
      (fun i : Fin 3 => (realPolynomial_le_definable (U*d i) (s (Fin.rev i))).compl)
    convert realDefinable_exists (hGram.inter (hD.inter (hLow.inter hUp))) using 1
    ext x
    simp only [originalGaussPhysicalShape,if_true,mem_setOf_eq,
      mem_inter_iff,mem_compl_iff,not_le,Q,s,d,L,U,MvPolynomial.eval_X,map_zero,map_mul,
      Sum.elim_inl,Sum.elim_inr,orderedGramCertificate_iff]
    constructor
    · rintro ⟨hp,h⟩
      exact ⟨_,rfl,hp,(fun i => (h i).1),fun i => (h i).2⟩
    · rintro ⟨w,hw,hp,hL,hU⟩
      exact ⟨hp,fun i => by rw [← hw]; exact ⟨hL i,hU i⟩⟩

theorem originalGauss_frame_shape_exact (B : PositiveFrame) (e : Fin 3 → ℝ)
    (he : HasFrameSingularValues B e) (he₀ : e 0 ≤ e 1) (he₁ : e 1 ≤ e 2) :
    ∀ i, descendingSingularValues B.val (Fin.rev i) = e i := by
  obtain ⟨σ,hσ⟩ := he
  have hperm : e ∘ Fin.rev = rectangularSingularValues B.val ∘ (Fin.revPerm.trans σ) := by
    ext i
    exact hσ (Fin.rev i)
  have hmo : Monotone e := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first | exact le_rfl | exact he₀ | exact he₁ | exact he₀.trans he₁ |
        exact ((by decide : ¬ (1 : Fin 3) ≤ 0) hij).elim |
        exact ((by decide : ¬ (2 : Fin 3) ≤ 0) hij).elim |
        exact ((by decide : ¬ (2 : Fin 3) ≤ 1) hij).elim
  have hanti : Antitone (e ∘ Fin.rev) := fun i j hij => hmo (Fin.rev_le_rev.mpr hij)
  have heq := descendingSingularValues_unique B.val (Fin.revPerm.trans σ) (hperm ▸ hanti)
  rw [← hperm] at heq
  intro i
  rw [← heq]
  simp [Function.comp_def]

end PaperI
