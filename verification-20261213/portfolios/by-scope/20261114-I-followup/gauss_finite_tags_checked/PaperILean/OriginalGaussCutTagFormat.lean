import PaperILean.OriginalGaussCutCatalogue
import PaperILean.OriginalGaussCutSkeleton
import PaperILean.PublishedHardtTriviality

/-! Eligibility of an unchanged actual lift to a given lifted cut tag is a
joint first-order relation. The same selected root is tested at the cut. -/
noncomputable section
namespace PaperI
open Set FirstOrder Metric
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev GaussCutTagInput (α : Type) (k : ℕ) := α ⊕ OriginalGaussCutWitness k

def originalGaussCutTagEligible {α : Type} {k : ℕ} (n : ℕ)
    (ri η ρ : α)
    (tag : Set (OriginalGaussCutVariables α → ℝ)) : Set (GaussCutTagInput α k → ℝ) :=
  {x | ∃ s v : OriginalGaussPlane, Sum.elim (Sum.elim (x ∘ Sum.inl) s) v ∈ tag ∧
    dist (x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) s ≤ x (.inl ri)/4 ∧
    originalGaussCutLocalInput (x ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl)
      (x ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr) (x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) s v
      (x (.inl η)) (x (.inl ρ)) ∈ originalGaussCutLocalTransport k n}

theorem originalGaussCutTagEligible_definable {α : Type} [Finite α] {k n : ℕ}
    (ri η ρ : α) (tag : Set (OriginalGaussCutVariables α → ℝ))
    (htag : (univ : Set ℝ).Definable Language.ring tag) :
    (univ : Set ℝ).Definable Language.ring (originalGaussCutTagEligible (k := k) n ri η ρ tag) := by
  let X := GaussCutTagInput α k
  let T := X ⊕ (Fin 2 ⊕ Fin 2)
  let ι₁ : OriginalGaussCutVariables α → T := Sum.elim
    (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
  let iA : Fin 2 → T := Sum.inl ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
  let iS : Fin 2 → T := Sum.inr ∘ Sum.inl
  let ι₂ : OriginalGaussCutLocalInputs k → T := Sum.elim
    (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl)
      (Sum.inl ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr))
      (Sum.elim (Sum.elim iA iS) (Sum.inr ∘ Sum.inr)))
    (Sum.elim (fun _ => .inl (.inl η)) (fun _ => .inl (.inl ρ)))
  let R : MvPolynomial T ℝ := MvPolynomial.C (1/4) * MvPolynomial.X (.inl (.inl ri))
  let D (j : Fin 2) : MvPolynomial T ℝ := MvPolynomial.X (iA j)-MvPolynomial.X (iS j)
  have hnear : (univ : Set ℝ).Definable Language.ring
      {x : T → ℝ | dist (x ∘ iA) (x ∘ iS) ≤ x (.inl (.inl ri))/4} := by
    have H := realDefinable_finite_all
      (fun j => (realPolynomial_le_definable (D j) R).inter (realPolynomial_le_definable (-D j) R))
    convert H using 1
    ext x
    simp only [mem_setOf_eq,mem_inter_iff,D,R,map_sub,map_neg,map_mul,
      MvPolynomial.eval_C,MvPolynomial.eval_X,Function.comp_apply]
    rw [show (1/4:ℝ)*x (.inl (.inl ri))=x (.inl (.inl ri))/4 by ring]
    constructor
    · intro h
      have h' := (dist_pi_le_iff (dist_nonneg.trans h)).mp h
      intro j
      have hh : |x (iA j)-x (iS j)| ≤ x (.inl (.inl ri))/4 := by simpa only [Real.dist_eq] using h' j
      exact ⟨(abs_le.mp hh).2,by linarith only [(abs_le.mp hh).1]⟩
    · intro h
      have H j : |x (iA j)-x (iS j)| ≤ x (.inl (.inl ri))/4 :=
        abs_le.mpr ⟨by linarith only [(h j).2],(h j).1⟩
      exact (dist_pi_le_iff ((abs_nonneg _).trans (H 0))).mpr
        (fun j => by simpa only [Real.dist_eq] using H j)
  have ht : (univ : Set ℝ).Definable Language.ring {x : T → ℝ | x ∘ ι₁ ∈ tag} :=
    htag.preimage_comp ι₁
  have hl : (univ : Set ℝ).Definable Language.ring
      {x : T → ℝ | x ∘ ι₂ ∈ originalGaussCutLocalTransport k n} :=
    (originalGaussCutLocalTransport_definable k n).preimage_comp ι₂
  convert realDefinable_exists (ht.inter (hnear.inter hl)) using 1
  ext x
  have hp₁ (w : (Fin 2 ⊕ Fin 2) → ℝ) :
      Sum.elim x w ∘ ι₁ = Sum.elim (Sum.elim (x ∘ Sum.inl) (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
    ext i
    rcases i with (i|i)|i <;> rfl
  have hp₁' (s v : OriginalGaussPlane) :
      Sum.elim x (Sum.elim s v) ∘ ι₁ = Sum.elim (Sum.elim (x ∘ Sum.inl) s) v := by
    rw [hp₁]
    rfl
  have hp₂ (s v : OriginalGaussPlane) : Sum.elim x (Sum.elim s v) ∘ ι₂ =
      originalGaussCutLocalInput (x ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl)
        (x ∘ Sum.inr ∘ Sum.inl ∘ Sum.inr) (x ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) s v
        (x (.inl η)) (x (.inl ρ)) := by
    ext i
    rcases i with ((i|i)|((i|i)|i))|(i|i) <;> rfl
  change (∃ s v : OriginalGaussPlane, _ ∧ _ ∧ _) ↔
    ∃ w : (Fin 2 ⊕ Fin 2) → ℝ, (Sum.elim x w ∘ ι₁) ∈ tag ∧
      dist (Sum.elim x w ∘ iA) (Sum.elim x w ∘ iS) ≤ Sum.elim x w (.inl (.inl ri))/4 ∧
      (Sum.elim x w ∘ ι₂) ∈ originalGaussCutLocalTransport k n
  constructor
  · rintro ⟨s,v,hs,hn,hg⟩
    exact ⟨Sum.elim s v,by rwa [hp₁'],hn,by rwa [hp₂]⟩
  · rintro ⟨w,hs,hn,hg⟩
    have he : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
      ext i
      cases i <;> rfl
    have htag' : Sum.elim (Sum.elim (x ∘ Sum.inl) (w ∘ Sum.inl)) (w ∘ Sum.inr) ∈ tag :=
      hp₁ w ▸ hs
    rw [← he] at hn hg
    rw [hp₂] at hg
    exact ⟨w ∘ Sum.inl,w ∘ Sum.inr,htag',hn,hg⟩

theorem published_originalGauss_cut_tag_eligibility_borel {α : Type} [Fintype α]
    {k n : ℕ} (hQE : PublishedRealSemialgebraicity) (ri η ρ : α)
    (tag : Set (OriginalGaussCutVariables α → ℝ))
    (htag : HasPolynomialSignDescription tag) :
    MeasurableSet (originalGaussCutTagEligible (k := k) n ri η ρ tag) := by
  have hF := hQE.finite_sign_description _
    (originalGaussCutTagEligible_definable (k := k) (n := n) ri η ρ tag
      (hasPolynomialSignDescription_definable htag))
  convert hasPolynomialSignDescription_borel hF
  exact BorelSpace.measurable_eq

end PaperI
