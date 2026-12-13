import PaperILean.OriginalGaussRQBufferedCuts

/-! Borel first-eligible decisions are obtained from original joint lift
relations, using the same root through its launch disc at a cut. -/
noncomputable section
namespace PaperI
open Set Metric FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private theorem gauss_cut_proximity_definable {α : Type} [Finite α] (ri : α)
    (cuts : Set ((α ⊕ Fin 2) → ℝ)) (hCuts : (univ : Set ℝ).Definable Language.ring cuts) :
    (univ : Set ℝ).Definable Language.ring {x : (α ⊕ Fin 2) → ℝ |
      ∃ z ∈ projectionFiber cuts (x ∘ Sum.inl), dist (x ∘ Sum.inr) z ≤ x (.inl ri)/4} := by
  let U := (α ⊕ Fin 2) ⊕ Fin 2
  let ι : α ⊕ Fin 2 → U := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let R : MvPolynomial U ℝ := MvPolynomial.C (1/4) * MvPolynomial.X (.inl (.inl ri))
  let D (j : Fin 2) : MvPolynomial U ℝ := MvPolynomial.X (.inl (.inr j)) - MvPolynomial.X (.inr j)
  have hA := realDefinable_finite_all (fun j => (realPolynomial_le_definable (D j) R).inter
    (realPolynomial_le_definable (-D j) R))
  have hB : (univ : Set ℝ).Definable Language.ring
      {x : U → ℝ | dist (x ∘ Sum.inl ∘ Sum.inr) (x ∘ Sum.inr) ≤ x (.inl (.inl ri))/4} := by
    convert hA using 1
    ext x
    simp only [mem_setOf_eq,mem_inter_iff,D,R,map_sub,map_neg,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,
      Function.comp_apply,show ∀ x : ℝ, 1/4*x=x/4 by intro x; ring]
    constructor
    · intro h j
      have hj : |x (.inl (.inr j)) - x (.inr j)| ≤ x (.inl (.inl ri))/4 := by
        simpa only [Real.dist_eq] using (dist_pi_le_iff (dist_nonneg.trans h)).mp h j
      exact ⟨(abs_le.mp hj).2,by linarith only [(abs_le.mp hj).1]⟩
    · intro h
      have H j : |x (.inl (.inr j)) - x (.inr j)| ≤ x (.inl (.inl ri))/4 :=
        abs_le.mpr ⟨by linarith only [(h j).2],(h j).1⟩
      exact (dist_pi_le_iff ((abs_nonneg _).trans (H 0))).mpr (fun j => by simpa only [Real.dist_eq] using H j)
  have he (x : (α ⊕ Fin 2) → ℝ) (z : Fin 2 → ℝ) : Sum.elim x z ∘ ι = Sum.elim (x ∘ Sum.inl) z := by
    ext j
    cases j <;> rfl
  convert realDefinable_exists ((hCuts.preimage_comp ι).inter hB) using 1
  ext x
  change (∃ z : OriginalGaussPlane, Sum.elim (x ∘ Sum.inl) z ∈ cuts ∧ dist (x ∘ Sum.inr) z ≤ x (.inl ri)/4) ↔
    ∃ z : OriginalGaussPlane, (Sum.elim x z ∘ ι) ∈ cuts ∧ dist (x ∘ Sum.inr) z ≤ x (.inl ri)/4
  simp only [he]

def gaussJointInteriorEligible {α : Type} {P : Set ((α ⊕ Fin 2) → ℝ)}
    {S : Set (OriginalGaussCutVariables α → ℝ)} (C : CylindricalFiniteGraphCover 2 P S) (i : Fin C.count)
    (ri : α) (cuts : Set ((α ⊕ Fin 2) → ℝ)) : Set (OriginalGaussCutVariables α → ℝ) :=
  {x | x ∈ selectedFunctionGraph (C.domain i) (C.sectionMap i) ∧
    ¬∃ z ∈ projectionFiber cuts (x ∘ Sum.inl ∘ Sum.inl), dist (x ∘ Sum.inl ∘ Sum.inr) z ≤ x (.inl (.inl ri))/4}

theorem gauss_jointInteriorEligible_definable {α : Type} [Finite α] {P : Set ((α ⊕ Fin 2) → ℝ)}
    {S : Set (OriginalGaussCutVariables α → ℝ)} (C : CylindricalFiniteGraphCover 2 P S) (i : Fin C.count)
    (ri : α) (cuts : Set ((α ⊕ Fin 2) → ℝ)) (hC : (univ : Set ℝ).Definable Language.ring cuts) :
    (univ : Set ℝ).Definable Language.ring (gaussJointInteriorEligible C i ri cuts) :=
  (hasPolynomialSignDescription_definable (C.graph_sign i)).inter ((gauss_cut_proximity_definable ri cuts hC).compl.preimage_comp Sum.inl)

theorem gauss_tag_eligible_exact {α : Type} {k n : ℕ} (J : CoefficientSpace k)
    (p : α → ℝ) (ri η ρ : α) (a w : OriginalGaussPlane) (g : Fin 6 → ℝ) (T : Set (OriginalGaussCutVariables α → ℝ))
    (hr : 0 < p ri) (hR : 5*p ri ≤ p η) (hρ : 0 ≤ p ρ)
    (b : OriginalGaussPlane → OriginalGaussPlane)
    (hLocal : ∀ q ∈ ball (0 : OriginalGaussPlane) (p η),
      b q ∈ closedBall 0 (p ρ) ∧ originalGaussParameterEquations J n (q,b q) = 0 ∧
      ∀ v ∈ closedBall (0 : OriginalGaussPlane) (p ρ), originalGaussParameterEquations J n (q,v) = 0 → v = b q) :
    Sum.elim p (Sum.elim (Sum.elim J g) (Sum.elim a w)) ∈ originalGaussCutTagEligible n ri η ρ T ↔
      ∃ z, dist a z ≤ p ri/4 ∧ Sum.elim (Sum.elim p z) (originalGaussRootTransport g (z-a) (b (z-a))) ∈ T := by
  have pos : 0 < p η := by linarith only [hr,hR]
  have sat (z : OriginalGaussPlane) (hn : dist a z ≤ p ri/4) : z-a ∈ ball 0 (p η) := by
    rw [mem_ball,dist_zero_right,← dist_eq_norm,dist_comm z a]
    linarith only [hn,hr,hR]
  have ext {z v : OriginalGaussPlane} (hn : dist a z ≤ p ri/4) := by
    have h := hLocal (z-a) (sat z hn)
    exact originalGaussCutLocalTransport_eq_continued_root J g a z v (p η) (p ρ) pos hρ b
      (sat z hn) h.1 h.2.1 h.2.2
  constructor
  · rintro ⟨z,v,hz,hn,ht⟩
    have he := (ext hn).mp ht
    exact ⟨z,hn,he ▸ hz⟩
  · rintro ⟨z,hn,hz⟩
    exact ⟨z,_,hz,hn,(ext hn).mpr rfl⟩

end PaperI
