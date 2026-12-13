import PaperILean.CommonNullCollarJets
import PaperILean.CommonNullCapCore
import PaperILean.CommonNullJointScales

/-! Exact fixed-format readouts built by polynomial evaluation and finite
first-order projections. The result of substituting dependent fields uses
actual input graphs, which are tested on the selected regular domain. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MvPolynomial Filter
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ParabolicCollar
open PaperI.GoodStrips
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (G : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem definable_polynomial_pullback {α β : Type} [Finite α] [Finite β]
    {S : Set (α → ℝ)} (hS : RD S) (Q : α → MvPolynomial β ℝ) :
    RD {v : β → ℝ | (fun i => eval v (Q i)) ∈ S} := by
  classical
  let E (i : α) : MvPolynomial (β ⊕ α) ℝ := X (Sum.inr i)-rename Sum.inl (Q i)
  have hE : RD {x : β ⊕ α → ℝ | ∀ i, eval x (E i)=0} := by
    letI : Fintype α := Fintype.ofFinite α
    exact realDefinable_finite_all (fun _ => realPolynomial_zero_definable _)
  have h := realDefinable_exists ((hS.preimage_comp Sum.inr).inter hE)
  convert h using 1
  ext v
  change (fun i => eval v (Q i)) ∈ S ↔ _
  simp only [mem_setOf_eq,mem_inter_iff,mem_preimage]
  have he (w : α → ℝ) : (∀ i, eval (Sum.elim v w) (E i)=0) ↔ w = fun i => eval v (Q i) := by
    dsimp only [E]
    simp only [map_sub,eval_X,eval_rename,Sum.elim_comp_inl,Sum.elim_inr,sub_eq_zero]
    exact funext_iff.symm
  simp only [he,Sum.elim_comp_inr,exists_eq_right]

def seedFamilyGraph {α : Type} (M : Set ((α ⊕ Fin 2) → ℝ)) (U : Set ((α ⊕ Fin 4) → ℝ)) :
    Set (((α ⊕ Fin 2) ⊕ (Unit ⊕ Fin 4)) → ℝ) :=
  {x | let p := fun i => x (Sum.inl (Sum.inl i))
       let lo := x (Sum.inl (Sum.inr 0))
       let hi := x (Sum.inl (Sum.inr 1))
       let z := x (Sum.inr (Sum.inl ()))
       let E := fun i => x (Sum.inr (Sum.inr i))
       z∈Ioo lo hi ∧ E 1=z ∧ Sum.elim p ![z,E 0] ∈ M ∧ Sum.elim p E ∈ U}

theorem seedFamilyGraph_definable {α : Type} [Finite α]
    {M : Set ((α ⊕ Fin 2) → ℝ)} {U : Set ((α ⊕ Fin 4) → ℝ)} (hM : RD M) (hU : RD U) :
    RD (seedFamilyGraph M U) := by
  let β := (α ⊕ Fin 2) ⊕ (Unit ⊕ Fin 4)
  let p : α → β := Sum.inl ∘ Sum.inl
  let z : β := Sum.inr (Sum.inl ())
  let lo : β := Sum.inl (Sum.inr 0)
  let hi : β := Sum.inl (Sum.inr 1)
  let E : Fin 4 → β := Sum.inr ∘ Sum.inr
  have hz : RD {x : β → ℝ | x z∈Ioo (x lo) (x hi)} := by
    simpa only [mem_Ioo,mem_inter_iff,mem_setOf_eq,eval_X] using
      (realPolynomial_lt_definable (X lo) (X z)).inter (realPolynomial_lt_definable (X z) (X hi))
  have hEq : RD {x : β → ℝ | x (E 1) = x z} := by
    convert realPolynomial_zero_definable (X (E 1) - X z) using 1
    ext x
    simp only [mem_setOf_eq,map_sub,eval_X,sub_eq_zero]
  have heM := hM.preimage_comp (Sum.elim p ![z,E 0])
  have heU := hU.preimage_comp (Sum.elim p E)
  convert hz.inter (hEq.inter (heM.inter heU)) using 1
  ext x
  have h1 : x ∘ Sum.elim p ![z,E 0] = Sum.elim (x ∘ p) ![x z,x (E 0)] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  have h2 : x ∘ Sum.elim p E = Sum.elim (x ∘ p) (x ∘ E) := by
    funext i
    cases i <;> rfl
  change (x z∈Ioo (x lo) (x hi) ∧ x (E 1)=x z ∧
    Sum.elim (x ∘ p) ![x z,x (E 0)]∈M ∧ Sum.elim (x ∘ p) (x ∘ E)∈U) ↔
    (x z∈Ioo (x lo) (x hi) ∧ x (E 1)=x z ∧
      x ∘ Sum.elim p ![z,E 0]∈M ∧ x ∘ Sum.elim p E∈U)
  rw [h1,h2]

/-- A fixed sign budget for the original-coordinate seed graph is obtained
before the actual cell endpoints and phase are fixed. -/
theorem seed_graph_sign_budget (hQE : PublishedRealSemialgebraicity)
    {α : Type} [Finite α] {M : Set ((α ⊕ Fin 2) → ℝ)}
    {U : Set ((α ⊕ Fin 4) → ℝ)} (hM : RD M) (hU : RD U) :
    ∃ S D : ℕ, ∀ (p : α → ℝ) (a b : ℝ) (Γ : ℝ → ℝ) (d v : Plane → ℝ)
      (A : Set Plane), graphArc a b Γ ⊆ A →
      (∀ z ∈ Ioo a b, ∀ y, Sum.elim p ![z,y] ∈ M ↔ y = Γ z) →
      (∀ w : Fin 4 → ℝ, Sum.elim p w ∈ U ↔ w ∈ ShortProjectionCaps.fieldGraph A d v) →
      ∃ B : Finset (MvPolynomial (Unit ⊕ Fin 4) ℝ), B.card≤S ∧
        (∀ q ∈ B,q.totalDegree≤D) ∧ PolynomialSignDetermined B (originalSeedGraph a b (fun z => (Γ z,z)) d v) := by
  obtain ⟨W,hW⟩ := hQE.finite_sign_description _ (seedFamilyGraph_definable hM hU)
  classical
  let D := W.sup MvPolynomial.totalDegree
  refine ⟨W.card,D,?_⟩
  intro p a b Γ d v A hA hM' hU'
  have hSpecial : projectionFiber (seedFamilyGraph M U) (Sum.elim p ![a,b]) =
      originalSeedGraph a b (fun z => (Γ z,z)) d v := by
    ext q
    let z := q (Sum.inl ())
    let E := q ∘ Sum.inr
    change (z∈Ioo a b ∧ E 1=z ∧ Sum.elim p ![z,E 0] ∈ M ∧ Sum.elim p E ∈ U) ↔
      (z∈Ioo a b ∧ E = ![Γ z,z,d (Γ z,z),v (Γ z,z)])
    constructor
    · rintro ⟨hz,hEq,hg,hf⟩
      have hy := (hM' z hz (E 0)).mp hg
      have h := (hU' E).mp hf
      change (E 0,E 1)∈A ∧ E 2=d (E 0,E 1) ∧ E 3=v (E 0,E 1) at h
      rw [hy,hEq] at h
      refine ⟨hz,?_⟩
      funext i
      fin_cases i
      · exact hy
      · exact hEq
      · exact h.2.1
      · exact h.2.2
    · rintro ⟨hz,h⟩
      rw [h]
      refine ⟨hz,rfl,(hM' z hz _).mpr rfl,(hU' _).mpr ?_⟩
      exact ⟨hA ⟨hz,rfl⟩,rfl,rfl⟩
  rw [← hSpecial]
  exact projectionFiber_has_bounded_sign_format _ W _ W.card D le_rfl
    (fun q hq => Finset.le_sup hq) hW

end

end PaperI.CommonNullAssignment
