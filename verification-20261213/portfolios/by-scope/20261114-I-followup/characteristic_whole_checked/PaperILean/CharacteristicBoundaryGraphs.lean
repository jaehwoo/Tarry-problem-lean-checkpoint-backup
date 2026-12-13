import PaperILean.JointPlanarCellCover
import PaperILean.CorridorBandCuts

noncomputable section

namespace PaperI.Characteristic

open Set FirstOrder CorridorBands
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev RealDefinable {α : Type*} (S : Set (α → ℝ)) :=
  (univ : Set ℝ).Definable Language.ring S

/-- Input coordinates are ordered as height then time in the existing planar CAD. -/
def planeFamilyFiber {α : Type} (A : Set (α ⊕ Fin 2 → ℝ))
    (p : α → ℝ) : Set (ℝ × ℝ) :=
  {x | Sum.elim p ![x.1,x.2] ∈ A}

/-- Freeze the time coordinate and let the height coordinate vary. -/
def verticalFamily {α : Type} (A : Set (α ⊕ Fin 2 → ℝ)) :
    Set (((α ⊕ Unit) ⊕ Unit) → ℝ) :=
  {v | Sum.elim (fun i => v (Sum.inl (Sum.inl i)))
    ![v (Sum.inr ()),v (Sum.inl (Sum.inr ()))] ∈ A}

theorem verticalFamily_definable {α : Type} {A : Set (α ⊕ Fin 2 → ℝ)}
    (hA : RealDefinable A) : RealDefinable (verticalFamily A) := by
  let e : α ⊕ Fin 2 → (α ⊕ Unit) ⊕ Unit :=
    Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inr (),Sum.inl (Sum.inr ())]
  convert hA.preimage_comp e using 1
  ext v
  have he : v ∘ e = Sum.elim (fun i => v (Sum.inl (Sum.inl i)))
      ![v (Sum.inr ()),v (Sum.inl (Sum.inr ()))] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  change _ ∈ A ↔ (v ∘ e) ∈ A
  rw [he]

theorem verticalFamily_fiber {α : Type} (A : Set (α ⊕ Fin 2 → ℝ))
    (p : α → ℝ) (t : ℝ) :
    scalarProjectionFiber (verticalFamily A) (Sum.elim p (fun _ => t)) =
      {y | (y,t) ∈ planeFamilyFiber A p} := by
  ext y
  rfl

/-- At each time, this is the graph of the specified finite frontier rank. -/
def verticalBoundaryGraph {α : Type} (A : Set (α ⊕ Fin 2 → ℝ)) (rank : ℕ) :
    Set (α ⊕ Fin 2 → ℝ) :=
  asScalarGraph (FrontierRank (verticalFamily A) rank)

theorem verticalBoundaryGraph_definable {α : Type} [Finite α]
    {A : Set (α ⊕ Fin 2 → ℝ)} (hA : RealDefinable A) (rank : ℕ) :
    RealDefinable (verticalBoundaryGraph A rank) :=
  asScalarGraph_definable (frontierRank_definable (verticalFamily_definable hA) rank)

theorem verticalBoundaryGraph_realize {α : Type}
    (A : Set (α ⊕ Fin 2 → ℝ)) (p : α → ℝ) (t x : ℝ) (rank : ℕ)
    {F : Set ℝ} (hF : F.Finite)
    (he : frontier {y | (y,t) ∈ planeFamilyFiber A p} = F) :
    Sum.elim p ![t,x] ∈ verticalBoundaryGraph A rank ↔
      x ∈ F ∧ (hF.toFinset.filter (· < x)).card = rank := by
  have he' : frontier (scalarProjectionFiber (verticalFamily A) (Sum.elim p (fun _ => t))) = F :=
    (congrArg frontier (verticalFamily_fiber A p t)).trans he
  have hf' := he'.symm ▸ hF
  have h := frontierRank_realize (x := x) hf' rank
  change Sum.elim (Sum.elim p (fun _ : Unit => t)) (fun _ : Unit => x) ∈
    FrontierRank (verticalFamily A) rank ↔ _
  rw [h]
  have hfin : hf'.toFinset = hF.toFinset := by
    ext z
    simpa only [Set.Finite.mem_toFinset] using (show (z ∈ _) ↔ z ∈ F by rw [he'])
  rw [hfin]
  exact and_congr_left (fun _ => by rw [he'])

theorem verticalBoundaryGraph_realize_singleton {α : Type}
    (A : Set (α ⊕ Fin 2 → ℝ)) (p : α → ℝ) {t l : ℝ}
    (h : frontier {y | (y,t) ∈ planeFamilyFiber A p} = {l}) (x : ℝ) :
    Sum.elim p ![t,x] ∈ verticalBoundaryGraph A 0 ↔ x = l := by
  classical
  rw [verticalBoundaryGraph_realize A p t x 0 (finite_singleton l) h]
  have he : (finite_singleton l).toFinset = {l} := by
    ext z
    simp
  rw [he]
  constructor
  · exact fun h => h.1
  · rintro rfl
    rw [Finset.filter_false_of_mem]
    · simp
    · intro z hz
      simp only [Finset.mem_singleton] at hz
      exact hz ▸ lt_irrefl x

theorem verticalBoundaryGraph_realize_pair {α : Type}
    (A : Set (α ⊕ Fin 2 → ℝ)) (p : α → ℝ) {t l r : ℝ} (hlr : l < r)
    (h : frontier {y | (y,t) ∈ planeFamilyFiber A p} = {l,r}) (x : ℝ) :
    (Sum.elim p ![t,x] ∈ verticalBoundaryGraph A 0 ↔ x = l) ∧
    (Sum.elim p ![t,x] ∈ verticalBoundaryGraph A 1 ↔ x = r) := by
  classical
  have hf : ({l,r} : Set ℝ).Finite := (finite_singleton r).insert l
  have he : hf.toFinset = {l,r} := by
    ext z
    simp
  have hl : (hf.toFinset.filter (· < l)).card = 0 := by
    rw [he]
    have hzero : ({l,r} : Finset ℝ).filter (· < l) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.not_mem_empty, iff_false]
      rintro ⟨rfl | rfl,hz⟩
      · exact (lt_irrefl z) hz
      · exact (not_lt_of_ge hlr.le) hz
    rw [hzero,Finset.card_empty]
  have hr : (hf.toFinset.filter (· < r)).card = 1 := by
    rw [he]
    have hone : ({l,r} : Finset ℝ).filter (· < r) = {l} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | rfl,hz⟩
        · exact h
        · exact ((lt_irrefl z) hz).elim
      · rintro rfl
        exact ⟨Or.inl rfl,hlr⟩
    rw [hone,Finset.card_singleton]
  constructor
  · rw [verticalBoundaryGraph_realize A p t x 0 hf h]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl,hcard⟩
      · rfl
      · rw [hr] at hcard
        omega
    · rintro rfl
      exact ⟨Or.inl rfl,hl⟩
  · rw [verticalBoundaryGraph_realize A p t x 1 hf h]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl,hcard⟩
      · rw [hl] at hcard
        omega
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl,hr⟩

/-- Extend the unique-output relation with the value zero outside its domain. -/
def totalUniqueGraph {α : Type} (G : Set (α ⊕ Fin 2 → ℝ)) :
    Set (α ⊕ Fin 2 → ℝ) :=
  asScalarGraph (uniqueGraphRelation (scalarGraphAsUnit G) ∪
    {v | v ∘ Sum.inl ∉ uniqueGraphDomain (scalarGraphAsUnit G) ∧ v (Sum.inr ()) = 0})

def scalarGraphValue {α : Type} (G : Set (α ⊕ Fin 2 → ℝ))
    (p : α → ℝ) (t : ℝ) : ℝ :=
  uniqueGraphValue (scalarGraphAsUnit G) (Sum.elim p (fun _ : Unit => t))

theorem totalUniqueGraph_definable {α : Type} [Finite α]
    {G : Set (α ⊕ Fin 2 → ℝ)} (hG : RealDefinable G) :
    RealDefinable (totalUniqueGraph G) := by
  have hD := uniqueGraphDomain_definable (scalarGraphAsUnit_definable hG)
  exact asScalarGraph_definable
    ((uniqueGraphRelation_definable (scalarGraphAsUnit_definable hG)).union
      ((hD.preimage_comp Sum.inl).compl.inter
      (by simpa only [MvPolynomial.eval_X] using
        (realPolynomial_zero_definable
          (MvPolynomial.X (Sum.inr () : (α ⊕ Unit) ⊕ Unit))))))

theorem totalUniqueGraph_realize {α : Type}
    (G : Set (α ⊕ Fin 2 → ℝ)) (p : α → ℝ) (t x : ℝ) :
    Sum.elim p ![t,x] ∈ totalUniqueGraph G ↔ x = scalarGraphValue G p t := by
  classical
  change Sum.elim (Sum.elim p (fun _ : Unit => t)) (fun _ : Unit => x) ∈
    uniqueGraphRelation (scalarGraphAsUnit G) ∪ _ ↔ _
  rw [uniqueGraphRelation_eq_graph]
  simp only [scalarGraphValue, mem_union, mem_setOf_eq, Sum.elim_comp_inl, Sum.elim_inr]
  by_cases h : Sum.elim p (fun _ : Unit => t) ∈ uniqueGraphDomain (scalarGraphAsUnit G)
  · simp [h]
  · simp [h,uniqueGraphValue]

theorem scalarGraphValue_eq {α : Type}
    (G : Set (α ⊕ Fin 2 → ℝ)) (p : α → ℝ) (t x : ℝ)
    (h : ∀ z, Sum.elim p ![t,z] ∈ G ↔ z = x) :
    scalarGraphValue G p t = x :=
  (uniqueGraphValue_scalar_eq G p t x h).2

/-- Pull back a planar truth set to the graph of a scalar relation. -/
def onScalarGraph {α : Type} (A : Set (α ⊕ Fin 2 → ℝ))
    (G : Set (α ⊕ Fin 2 → ℝ)) : Set (α ⊕ Unit → ℝ) :=
  {v | ∃ x : Unit → ℝ, Sum.elim (v ∘ Sum.inl) ![x (),v (Sum.inr ())] ∈ A ∧
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr ()),x ()] ∈ G}

theorem onScalarGraph_definable {α : Type} [Finite α]
    {A G : Set (α ⊕ Fin 2 → ℝ)} (hA : RealDefinable A) (hG : RealDefinable G) :
    RealDefinable (onScalarGraph A G) := by
  let plane : α ⊕ Fin 2 → (α ⊕ Unit) ⊕ Unit :=
    Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inr (),Sum.inl (Sum.inr ())]
  let graph : α ⊕ Fin 2 → (α ⊕ Unit) ⊕ Unit :=
    Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inl (Sum.inr ()),Sum.inr ()]
  convert realDefinable_exists ((hA.preimage_comp plane).inter (hG.preimage_comp graph)) using 1
  ext v
  change (∃ x : Unit → ℝ, _ ∧ _) ↔ ∃ x : Unit → ℝ,
    Sum.elim v x ∘ plane ∈ A ∧ Sum.elim v x ∘ graph ∈ G
  apply exists_congr
  intro x
  have he : Sum.elim v x ∘ plane = Sum.elim (v ∘ Sum.inl) ![x (),v (Sum.inr ())] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  have hf : Sum.elim v x ∘ graph = Sum.elim (v ∘ Sum.inl) ![v (Sum.inr ()),x ()] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  rw [he,hf]

theorem onScalarGraph_realize {α : Type}
    (A G : Set (α ⊕ Fin 2 → ℝ)) (p : α → ℝ) (t : ℝ) :
    t ∈ scalarProjectionFiber (onScalarGraph A (totalUniqueGraph G)) p ↔
      (scalarGraphValue G p t,t) ∈ planeFamilyFiber A p := by
  change (∃ x : Unit → ℝ, Sum.elim p ![x (),t] ∈ A ∧
    Sum.elim p ![t,x ()] ∈ totalUniqueGraph G) ↔ _
  simp only [totalUniqueGraph_realize]
  exact ⟨fun ⟨_,hx,he⟩ => he ▸ hx,fun h => ⟨fun _ => scalarGraphValue G p t,h,rfl⟩⟩

end PaperI.Characteristic
