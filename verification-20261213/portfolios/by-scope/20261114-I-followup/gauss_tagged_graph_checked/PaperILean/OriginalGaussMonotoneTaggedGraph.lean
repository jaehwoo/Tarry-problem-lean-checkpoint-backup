import PaperILean.OriginalGaussMonotoneTagEndpoints

/-! Restrict literal lifted graph cells to fixed semialgebraic cut tags. The
same root coordinates are retained, including at every genuine point cut. -/
noncomputable section
namespace PaperI
open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def originalGaussTaggedGraph {α : Type}
    (S : Set (OriginalGaussCutVariables α → ℝ)) (dir : Fin 2)
    (P : Set (α → ℝ)) (cuts : (α → ℝ) → Fin 2 → ℝ) :
    Set (OriginalGaussCutVariables α → ℝ) :=
  {q | q ∈ S ∧ (q ∘ Sum.inl ∘ Sum.inl) ∈ P ∧
    let x := q (.inl (.inr dir))
    let c := cuts (q ∘ Sum.inl ∘ Sum.inl)
    x ∈ Ioo (c 0) (c 1) ∨ (x = c 0 ∧ x = c 1)}

theorem originalGaussTaggedGraph_definable {α : Type} [Finite α]
    {S : Set (OriginalGaussCutVariables α → ℝ)} (dir : Fin 2)
    {P : Set (α → ℝ)} {cuts : (α → ℝ) → Fin 2 → ℝ}
    (hS : (univ : Set ℝ).Definable Language.ring S)
    (hcuts : (univ : Set ℝ).Definable Language.ring (selectedFunctionGraph P cuts)) :
    (univ : Set ℝ).Definable Language.ring (originalGaussTaggedGraph S dir P cuts) := by
  let Q := OriginalGaussCutVariables α
  let T := Q ⊕ Fin 2
  let i : α ⊕ Fin 2 → T := Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr
  let X : MvPolynomial T ℝ := MvPolynomial.X (.inl (.inl (.inr dir)))
  let L : MvPolynomial T ℝ := MvPolynomial.X (.inr 0)
  let R : MvPolynomial T ℝ := MvPolynomial.X (.inr 1)
  have ht := (realPolynomial_lt_definable L X).inter (realPolynomial_lt_definable X R)
  have hs := (realPolynomial_zero_definable (X-L)).inter (realPolynomial_zero_definable (X-R))
  have hr := realDefinable_exists ((hcuts.preimage_comp i).inter (ht.union hs))
  convert hS.inter hr using 1
  ext q
  have hi (c : Fin 2 → ℝ) : Sum.elim q c ∘ i = Sum.elim (q ∘ Sum.inl ∘ Sum.inl) c := by
    funext j
    cases j <;> rfl
  change (_ ∧ _ ∧ _) ↔ q ∈ S ∧ ∃ c : Fin 2 → ℝ, _
  apply and_congr_right
  intro _
  simp only [mem_inter_iff,mem_setOf_eq,mem_preimage,hi,selectedFunctionGraph,mem_union,
    X,L,R,MvPolynomial.eval_X,map_sub,Sum.elim_inl,Sum.elim_inr,sub_eq_zero]
  constructor
  · rintro ⟨hp,ha⟩
    exact ⟨_,⟨hp,rfl⟩,ha⟩
  · rintro ⟨c,⟨hp,hc⟩,ha⟩
    exact ⟨hp,hc ▸ ha⟩

theorem originalGauss_cut_pair_monotone_restriction {a b : ℝ}
    (f : ℝ → ℝ) (hf : ContinuousOn f (Ioo a b))
    (C : Set ℝ) (hC : C ⊆ Icc a b)
    (hmono : ∀ u ∈ C, ∀ v ∈ C, (∀ x ∈ Ioo u v, x ∉ C) →
      MonotoneOn f (Ioo u v) ∨ AntitoneOn f (Ioo u v))
    (c : Fin 2 → ℝ) (h0 : c 0 ∈ C) (h1 : c 1 ∈ C)
    (hgap : ∀ x ∈ Ioo (c 0) (c 1), x ∉ C) (dir : Fin 2) :
    let I := (Ioo (c 0) (c 1) ∪ {x | x = c 0 ∧ x = c 1}) ∩ Ioo a b
    let γ : ℝ → OriginalGaussPlane := fun x => if dir = 0 then ![x,f x] else ![f x,x]
    OrdConnected I ∧ ContinuousOn γ I ∧ (∀ x, γ x dir = x) ∧
      ∀ j, MonotoneOn (fun x => γ x j) I ∨ AntitoneOn (fun x => γ x j) I := by
  intro I γ
  have hI : I ⊆ Ioo a b := inter_subset_right
  have hm : MonotoneOn f I ∨ AntitoneOn f I := by
    by_cases he : c 0 = c 1
    · left
      intro x hx y hy _
      have hE (x) (h : x ∈ I) : x = c 0 := by
        rcases h.1 with h | h
        · exact ((not_lt_of_ge (he.ge)) (h.1.trans h.2)).elim
        · exact h.1
      rw [hE x hx,hE y hy]
    · have hsub : I ⊆ Ioo (c 0) (c 1) := fun x hx => hx.1.resolve_right
        (fun h => he (h.1.symm.trans h.2))
      exact (hmono _ h0 _ h1 hgap).imp (fun h => h.mono hsub) (fun h => h.mono hsub)
  have ho : OrdConnected I := by
    by_cases he : c 0 = c 1
    · have he' : I = ({c 0} : Set ℝ) ∩ Ioo a b := by
        ext x
        simp [I, ← he]
      rw [he']
      infer_instance
    · have he' : I = Ioo (c 0) (c 1) := by
        ext x
        constructor
        · intro hx
          exact hx.1.resolve_right (fun h => he (h.1.symm.trans h.2))
        · intro hx
          exact ⟨Or.inl hx,⟨(hC h0).1.trans_lt hx.1,hx.2.trans_le (hC h1).2⟩⟩
      rw [he']
      infer_instance
  have hcont := hf.mono hI
  refine ⟨ho,?_,?_,?_⟩
  · apply continuousOn_pi.mpr
    intro j
    fin_cases dir <;> fin_cases j
    · exact continuous_id.continuousOn
    · exact hcont
    · exact hcont
    · exact continuous_id.continuousOn
  · intro x
    fin_cases dir <;> rfl
  · intro j
    fin_cases dir <;> fin_cases j
    · exact Or.inl fun _ _ _ _ h => h
    · exact hm
    · exact hm
    · exact Or.inl fun _ _ _ _ h => h

theorem published_originalGauss_lifted_graph_tag_cover {α : Type} [Finite α]
    {P : Set ((α ⊕ Fin 2) → ℝ)}
    {S : Set (OriginalGaussCutVariables (α ⊕ Fin 2) → ℝ)}
    {G : Set ((α ⊕ Fin 2) → ℝ)} (dir : Fin 2)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hMono : PublishedOneVariableMonotonicity)
    (hP : HasPolynomialSignDescription P) (hS : HasPolynomialSignDescription S)
    (hG : (univ : Set ℝ).Definable Language.ring G)
    (hData : ∀ (p : α → ℝ) (ab : Fin 2 → ℝ), Sum.elim p ab ∈ P →
      ab 0 ≤ ab 1 ∧ ∃ f : ℝ → ℝ, ContinuousOn f (Ioo (ab 0) (ab 1)) ∧
        ∀ t ∈ Ioo (ab 0) (ab 1), ∀ y, Sum.elim p ![t,y] ∈ G ↔ y=f t)
    (hInside : ∀ q ∈ S,
      (q ∘ Sum.inl ∘ Sum.inl) ∈ P ∧
      q (.inl (.inr dir)) ∈ Ioo (q (.inl (.inl (.inr 0)))) (q (.inl (.inl (.inr 1))))) :
    ∃ C : CylindricalFiniteGraphCover 2 P (originalGaussAdjacentCuts (originalGaussMonotoneCuts G)),
      (∀ i, HasPolynomialSignDescription (originalGaussTaggedGraph S dir (C.domain i) (C.sectionMap i))) ∧
      ∀ q, q ∈ S ↔ ∃ i, q ∈ originalGaussTaggedGraph S dir (C.domain i) (C.sectionMap i) := by
  obtain ⟨_,hEvents⟩ := published_originalGauss_finite_monotone_events hCell hHardt hQE hMono hG
  have hPEvents (p : (α ⊕ Fin 2) → ℝ) (hp : p ∈ P) :
      (scalarProjectionFiber (originalGaussMonotoneCuts G) p).Finite ∧
      p (.inr 0) ∈ scalarProjectionFiber (originalGaussMonotoneCuts G) p ∧
      p (.inr 1) ∈ scalarProjectionFiber (originalGaussMonotoneCuts G) p := by
    have he : Sum.elim (p ∘ Sum.inl) (p ∘ Sum.inr) = p := by
      funext j
      cases j <;> rfl
    obtain ⟨hord,f,hf,hrep⟩ := hData (p ∘ Sum.inl) (p ∘ Sum.inr) (he.symm ▸ hp)
    have hef : Sum.elim (p ∘ Sum.inl) ![(p ∘ Sum.inr) 0,(p ∘ Sum.inr) 1] = p := by
      ext j
      rcases j with j|j
      · rfl
      · fin_cases j <;> rfl
    have h := hEvents (p ∘ Sum.inl) f _ _ hord hf hrep
    dsimp only at h
    rw [hef] at h
    exact ⟨h.1,h.2.2.1,h.2.2.2.1⟩
  obtain ⟨C⟩ := published_originalGauss_joint_adjacent_cut_tags hCAD hQE hP
    (hQE.finite_sign_description _ (originalGaussMonotoneCuts_definable hG)) (fun p hp => (hPEvents p hp).1)
  refine ⟨C,fun i => hQE.finite_sign_description _ (originalGaussTaggedGraph_definable dir
    (hasPolynomialSignDescription_definable hS) (hasPolynomialSignDescription_definable (C.graph_sign i))),?_⟩
  intro q
  constructor
  · intro hq
    let p := q ∘ Sum.inl ∘ Sum.inl
    obtain ⟨hp,hx⟩ := hInside q hq
    obtain ⟨c,hc,hcut⟩ := originalGauss_adjacent_cuts_cover p (hPEvents p hp).1
      (hPEvents p hp).2.1 (hPEvents p hp).2.2 hx
    obtain ⟨i,hi,he⟩ := (C.cover p hp c).mp hc
    refine ⟨i,hq,hi,?_⟩
    change q (.inl (.inr dir)) ∈ Ioo (C.sectionMap i p 0) (C.sectionMap i p 1) ∨ _
    rw [← he]
    exact hcut.elim (fun h => Or.inr ⟨h.1.symm,h.2.symm⟩) Or.inl
  · rintro ⟨i,hq,_,_⟩
    exact hq

end PaperI
