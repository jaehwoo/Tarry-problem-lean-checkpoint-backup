import PaperILean.OriginalGaussJointMonotoneCutDomains
import PaperILean.CylindricalFiniteGraphCover

/-! Adjacent monotonicity cuts form a finite jointly semialgebraic family.
The pairs with equal entries encode genuine point cells after intersection
with the original domain. This gives fixed joint tags without pointwise
ordinal choices. -/
noncomputable section
namespace PaperI
open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev GaussCutPair (α : Type) := α ⊕ Fin 2

def originalGaussAdjacentCuts {α : Type} (C : Set ((α ⊕ Unit) → ℝ)) :
    Set (GaussCutPair α → ℝ) :=
  {x | let c := scalarProjectionFiber C (x ∘ Sum.inl)
       x (.inr 0) ∈ c ∧ x (.inr 1) ∈ c ∧ x (.inr 0) ≤ x (.inr 1) ∧
         ∀ t ∈ Ioo (x (.inr 0)) (x (.inr 1)), t ∉ c}

theorem originalGaussAdjacentCuts_definable {α : Type} [Finite α]
    {C : Set ((α ⊕ Unit) → ℝ)} (hC : (univ : Set ℝ).Definable Language.ring C) :
    (univ : Set ℝ).Definable Language.ring (originalGaussAdjacentCuts C) := by
  let A := GaussCutPair α
  let T := A ⊕ Unit
  let e (j : Fin 2) : α ⊕ Unit → A := Sum.map id (fun _ => j)
  let i : α ⊕ Unit → T := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let L : MvPolynomial T ℝ := MvPolynomial.X (.inl (.inr 0))
  let R : MvPolynomial T ℝ := MvPolynomial.X (.inl (.inr 1))
  let X : MvPolynomial T ℝ := MvPolynomial.X (.inr ())
  have hNo := (realDefinable_exists ((realPolynomial_lt_definable L X).inter
    ((realPolynomial_lt_definable X R).inter (hC.preimage_comp i)))).compl
  have hLe := realPolynomial_le_definable (MvPolynomial.X (.inr 0 : A)) (MvPolynomial.X (.inr 1))
  convert (hC.preimage_comp (e 0)).inter ((hC.preimage_comp (e 1)).inter (hLe.inter hNo)) using 1
  ext x
  have he (j : Fin 2) : x ∘ e j = Sum.elim (x ∘ Sum.inl) (fun _ => x (.inr j)) := by
    funext z
    cases z <;> rfl
  have hi (v : Unit → ℝ) : Sum.elim x v ∘ i = Sum.elim (x ∘ Sum.inl) (fun _ => v ()) := by
    funext z
    rcases z with z | ⟨⟩ <;> rfl
  simp only [originalGaussAdjacentCuts,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_compl_iff,
    he,hi,L,R,X,MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr,not_exists]
  exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => by
    change (∀ t ∈ Ioo (x (.inr 0)) (x (.inr 1)), t ∉ scalarProjectionFiber C (x ∘ Sum.inl)) ↔
      ¬ ∃ v : Unit → ℝ, x (.inr 0) < v () ∧ v () < x (.inr 1) ∧
        Sum.elim x v ∘ i ∈ C
    simp only [hi,not_exists]
    constructor
    · rintro h v ⟨ha,hb,hv⟩
      exact h _ ⟨ha,hb⟩ hv
    · intro h t ht hc
      exact h (fun _ => t) ⟨ht.1,ht.2,hc⟩)))

theorem originalGauss_adjacent_cuts_finite {α : Type} {C : Set ((α ⊕ Unit) → ℝ)}
    (p : α → ℝ) (hf : (scalarProjectionFiber C p).Finite) :
    (projectionFiber (originalGaussAdjacentCuts C) p).Finite := by
  letI : Finite (scalarProjectionFiber C p) := hf
  have hh : (Set.pi univ (fun _ : Fin 2 => scalarProjectionFiber C p)).Finite :=
    Set.Finite.pi (fun _ => hf)
  refine hh.subset ?_
  intro x hx
  change x 0 ∈ scalarProjectionFiber C p ∧ x 1 ∈ scalarProjectionFiber C p ∧ _ at hx
  intro j _
  fin_cases j
  · exact hx.1
  · exact hx.2.1

theorem originalGauss_adjacent_cuts_cover {α : Type} {C : Set ((α ⊕ Unit) → ℝ)}
    (p : α → ℝ) (hf : (scalarProjectionFiber C p).Finite) {a b t : ℝ}
    (ha : a ∈ scalarProjectionFiber C p) (hb : b ∈ scalarProjectionFiber C p)
    (ht : t ∈ Ioo a b) :
    ∃ x ∈ projectionFiber (originalGaussAdjacentCuts C) p,
      (x 0 = t ∧ x 1 = t) ∨ t ∈ Ioo (x 0) (x 1) := by
  classical
  have h := originalGauss_monotone_arc_point_cases hf.toFinset
    (hf.mem_toFinset.mpr ha) (hf.mem_toFinset.mpr hb) ht
  rcases h with h | ⟨u,hu,v,hv,ht',hgap⟩
  · have hc := hf.mem_toFinset.mp h
    refine ⟨![t,t],?_,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨hc,hc,le_rfl,fun _ hz => ((lt_asymm hz.1 hz.2).elim)⟩
  · refine ⟨![u,v],?_,Or.inr ht'⟩
    exact ⟨hf.mem_toFinset.mp hu,hf.mem_toFinset.mp hv,(ht'.1.trans ht'.2).le,
      fun _ hz hc => hgap _ hz (hf.mem_toFinset.mpr hc)⟩

theorem published_originalGauss_joint_adjacent_cut_tags {α : Type} [Finite α]
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hQE : PublishedRealSemialgebraicity)
    {P : Set (α → ℝ)} {C : Set ((α ⊕ Unit) → ℝ)}
    (hP : HasPolynomialSignDescription P) (hC : HasPolynomialSignDescription C)
    (hfin : ∀ p ∈ P, (scalarProjectionFiber C p).Finite) :
    Nonempty (CylindricalFiniteGraphCover 2 P (originalGaussAdjacentCuts C)) :=
  published_cylindrical_finite_graph_cover hCAD hQE 2 P _ hP
    (hQE.finite_sign_description _
      (originalGaussAdjacentCuts_definable (hasPolynomialSignDescription_definable hC)))
    (fun p hp => originalGauss_adjacent_cuts_finite p (hfin p hp))

end PaperI
