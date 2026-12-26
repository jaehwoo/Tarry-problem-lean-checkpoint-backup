import UpperCompRestore
import ThinNullPhysicalSet
import ThinGaussBands
import PaperILean.PublishedSemialgebraicSelection

/-! I917 and I924. At a fixed original label f, choose both the relative
normalization r and the model gamma in a prescribed semialgebraic set.
An optional cut on the whole-box color can be included in this set. -/
noncomputable section
namespace PaperI.FullParentCore
open Set FirstOrder MvPolynomial MeasureTheory
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {σ : Type} [Finite σ] (A : Set ((σ ⊕ (Fin 6 ⊕ Unit)) → ℝ))
  (j : σ) (f : Fin 6 → ℝ)

def seedCut : Set ((σ ⊕ (Fin 6 ⊕ Unit)) → ℝ) :=
  {x | ‖fun i : Fin 6 => x (.inr (.inl i))‖ ≤ x (.inl j) ∧
    Sum.elim (x ∘ Sum.inl) (Sum.elim (originalUpperAffineComp f (fun i => x (.inr (.inl i))))
      (fun _ => x (.inr (.inr ())))) ∈ A}

theorem seedCut_definable (hA : (univ : Set ℝ).Definable Language.ring A) :
    (univ : Set ℝ).Definable Language.ring (seedCut A j f) := by
  let α := σ ⊕ (Fin 6 ⊕ Unit)
  let V : Fin 6 → MvPolynomial α ℝ := fun i => X (.inr (.inl i))
  let H : MvPolynomial α ℝ := X (.inl j)
  let W := polynomialUpperComp (fun i => C (f i)) V
  let P : α → MvPolynomial α ℝ :=
    Sum.elim (fun i => X (.inl i)) (Sum.elim W (fun _ => X (.inr (.inr ()))))
  have he (x : α → ℝ) : (fun i => eval x (P i)) =
      Sum.elim (x ∘ Sum.inl) (Sum.elim (originalUpperAffineComp f (fun i => x (.inr (.inl i))))
        (fun _ => x (.inr (.inr ())))) := by
    have hw : (fun i => eval x (W i)) =
        originalUpperAffineComp f (fun i => x (.inr (.inl i))) := by
      simp only [W,polynomialUpperComp_eval,V,eval_X,eval_C]
    rw [← hw]
    funext i
    rcases i with (i|i|i) <;> simp only [P,Sum.elim_inl,Sum.elim_inr,eval_X,Function.comp_apply]
  have hn : (univ : Set ℝ).Definable Language.ring
      {x : α → ℝ | ‖fun i : Fin 6 => x (.inr (.inl i))‖ ≤ x (.inl j)} := by
    have hh : (univ : Set ℝ).Definable Language.ring
        {x : α → ℝ | ∀ i : Fin 6, |x (.inr (.inl i))| ≤ x (.inl j)} := by
      apply realDefinable_finite_all (s:=fun i : Fin 6 => {x : α → ℝ | |x (.inr (.inl i))| ≤ x (.inl j)})
      intro i
      have hi := (realPolynomial_le_definable (-H) (V i)).inter
        (realPolynomial_le_definable (V i) H)
      simp only [V,H,eval_X,map_neg] at hi
      convert hi using 1
      ext x
      exact (show |x (.inr (.inl i))| ≤ x (.inl j) ↔
        -x (.inl j) ≤ x (.inr (.inl i)) ∧ x (.inr (.inl i)) ≤ x (.inl j) from abs_le)
    convert (realPolynomial_nonneg_definable H).inter hh using 1
    ext x
    simp only [mem_setOf_eq,mem_inter_iff,H,eval_X]
    constructor
    · intro hx
      have hx₀ := (norm_nonneg _).trans hx
      refine ⟨hx₀,fun i => ?_⟩
      simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hx₀).mp hx i
    · exact fun h => (pi_norm_le_iff_of_nonneg h.1).mpr (fun i => by simpa using h.2 i)
  have h := polynomialMap_preimage_definable P hA
  simp only [he] at h
  exact hn.inter h

omit [Finite σ] in
theorem seedCut_domain (p : σ → ℝ) :
    p ∈ projectionDomain (seedCut A j f) ↔
    ∃ (r : Fin 6 → ℝ) (γ : ℝ), ‖r‖ ≤ p j ∧
      Sum.elim p (Sum.elim (originalUpperAffineComp f r) (fun _ => γ)) ∈ A := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x ∘ Sum.inl,x (.inr ()),hx⟩
  · rintro ⟨r,γ,hr,hx⟩
    exact ⟨Sum.elim r (fun _ => γ),hr,hx⟩

theorem seed_select (hQE : PublishedRealSemialgebraicity)
    (hPlain : PublishedSemialgebraicHardtTriviality)
    (A : Set ((σ ⊕ (Fin 6 ⊕ Unit)) → ℝ))
    (hA : (univ : Set ℝ).Definable Language.ring A) (j : σ) (f : Fin 6 → ℝ) :
    MeasurableSet {p : σ → ℝ | ∃ (r : Fin 6 → ℝ) (γ : ℝ), ‖r‖ ≤ p j ∧
      Sum.elim p (Sum.elim (originalUpperAffineComp f r) (fun _ => γ)) ∈ A} ∧
    ∃ (r : (σ → ℝ) → Fin 6 → ℝ) (γ : (σ → ℝ) → ℝ), Measurable r ∧ Measurable γ ∧
      ∀ p : σ → ℝ, (∃ (t : Fin 6 → ℝ) (b : ℝ), ‖t‖ ≤ p j ∧
        Sum.elim p (Sum.elim (originalUpperAffineComp f t) (fun _ => b)) ∈ A) →
        ‖r p‖ ≤ p j ∧ Sum.elim p (Sum.elim (originalUpperAffineComp f (r p)) (fun _ => γ p)) ∈ A := by
  let U := projectionDomain (seedCut A j f)
  have h := seedCut_definable A j f hA
  have hU : MeasurableSet U := by
    have hu := hasPolynomialSignDescription_borel
      (hQE.finite_sign_description U (realDefinable_exists h))
    rw [← BorelSpace.measurable_eq] at hu
    exact hu
  obtain ⟨s,hs,hspec⟩ := published_semialgebraic_borel_selection hQE hPlain (seedCut A j f)
    (hQE.finite_sign_description _ h)
  let y (p : σ → ℝ) : (Fin 6 ⊕ Unit) → ℝ := if hp : p ∈ U then s ⟨p,hp⟩ else 0
  have hy : Measurable y :=
    hs.dite (g:=fun _ : ↥(Uᶜ) => 0) measurable_const hU
  refine ⟨?_,fun p => (y p) ∘ Sum.inl,fun p => y p (.inr ()),?_,?_,?_⟩
  · convert hU using 1
    ext p
    exact (seedCut_domain A j f p).symm
  · exact measurable_pi_lambda _ (fun i => (measurable_pi_apply _).comp hy)
  · exact (measurable_pi_apply _).comp hy
  · intro p hp
    have hu : p ∈ U := (seedCut_domain A j f p).mpr hp
    change Sum.elim p (y p) ∈ seedCut A j f
    unfold y
    rw [dif_pos hu]
    exact hspec ⟨_,hu⟩

open BoundedCharacteristic

omit [Finite σ] in
theorem seed_rep (f : Fin 6 → ℝ) {r : (σ → ℝ) → Fin 6 → ℝ}
    (hr : Measurable r) :
    Measurable (fun p => tangentPoint (originalUpperAffineComp f (r p))) := by
  have h4 : Measurable fun p => r p 4 := (measurable_pi_apply _).comp hr
  have h5 : Measurable fun p => r p 5 := (measurable_pi_apply _).comp hr
  change Measurable fun p => (f 4 + r p 4 + f 3 * r p 5, f 5 + r p 5)
  exact ((measurable_const.add h4).add (measurable_const.mul h5)).prodMk
    (measurable_const.add h5)

#print axioms seed_select
#print axioms seed_rep
end PaperI.FullParentCore
