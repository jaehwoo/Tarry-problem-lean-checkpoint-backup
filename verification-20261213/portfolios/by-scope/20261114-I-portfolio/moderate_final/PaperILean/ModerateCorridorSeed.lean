import PaperILean.ModerateCorridorPreparation
import PaperILean.IteratedDerivativeLoci

/-! Actual positive seed jets are read from the fixed definable midpoint graph. -/
noncomputable section
open Set Filter FirstOrder MeasureTheory
open scoped ContDiff Topology
namespace PaperI.ModerateCorridor
open PaperI.Preparation PaperI.BoundedCharacteristic PaperI.CorridorBands
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def seedSlope (Γ : ℝ → ℝ) (d₀ : ℝ) (q : Plane) : ℝ := deriv Γ q.1 - d₀

def augmentedRibbonFields {ι : Type} (Γ : ℝ → ℝ) (d₀ : ℝ) (f : ι → Plane → ℝ) :
    Option ι → Plane → ℝ := Option.elim' (seedSlope Γ d₀) f

private theorem positive_seed_jet_longitudinal (Γ : ℝ → ℝ) (d₀ : ℝ) :
    ∀ n : ℕ, mixedJet (seedSlope Γ d₀) (n+1) 0 =
      fun q => iteratedDeriv (n+2) Γ q.1 := by
  intro n
  induction n with
  | zero =>
    funext q
    simp only [seedSlope,mixedJet_zero_right,horizontalJet_succ,horizontalJet_zero,derivX]
    rw [deriv_sub_const,iteratedDeriv_succ',iteratedDeriv_one]
  | succ n ih =>
    funext q
    rw [mixedJet_zero_right,horizontalJet_succ,← mixedJet_zero_right,ih]
    simp only [derivX,iteratedDeriv_succ]

private theorem seed_jet_transverse (Γ : ℝ → ℝ) (d₀ : ℝ) (a b : ℕ) :
    mixedJet (seedSlope Γ d₀) a (b+1) = 0 := by
  have ha (a : ℕ) : ∃ g : ℝ → ℝ,
      horizontalJet (seedSlope Γ d₀) a = fun q => g q.1 := by
    induction a with
    | zero => exact ⟨fun z => deriv Γ z-d₀,rfl⟩
    | succ a ih =>
      obtain ⟨g,hg⟩ := ih
      refine ⟨deriv g,?_⟩
      rw [horizontalJet_succ,hg]
      rfl
  obtain ⟨g,hg⟩ := ha a
  have h0 : derivY (fun q : Plane => g q.1) = 0 := by
    funext q
    simp [derivY]
  have h1 : derivY (0 : Plane → ℝ) = 0 := by
    funext q
    simp [derivY]
  unfold mixedJet
  rw [Function.iterate_succ_apply,hg,h0]
  exact Function.iterate_fixed h1 b

private def seedJetRelation {α : Type*} (M : Set ((α ⊕ Fin 2) → ℝ)) (a b : ℕ) :
    Set ((α ⊕ Fin 3) → ℝ) :=
  if b = 0 then {v | Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 2)] ∈
    iteratedGraphDerivativeRelation M (a+1)} else {v | v (Sum.inr 2) = 0}

private theorem seedJetRelation_definable {α : Type*} [Finite α] {M : Set ((α ⊕ Fin 2) → ℝ)}
    (hM : (univ : Set ℝ).Definable Language.ring M) (a b : ℕ) :
    (univ : Set ℝ).Definable Language.ring (seedJetRelation M a b) := by
  classical
  unfold seedJetRelation
  split_ifs with hb
  · let e : α ⊕ Fin 2 → α ⊕ Fin 3 := Sum.elim Sum.inl ![Sum.inr 0,Sum.inr 2]
    have h := (iteratedGraphDerivativeRelation_definable hM (a+1)).preimage_comp e
    exact h
  · simpa only [MvPolynomial.eval_X] using realPolynomial_zero_definable
      (MvPolynomial.X (Sum.inr 2) : MvPolynomial (α ⊕ Fin 3) ℝ)

private theorem seedJetRelation_readout {α : Type*} (M : Set ((α ⊕ Fin 2) → ℝ))
    (p : α → ℝ) (Γ : ℝ → ℝ) (d₀ u v : ℝ) {N a b : ℕ}
    (hM : ∀ t ∈ Ioo u v, ∀ y, Sum.elim p ![t,y] ∈ M ↔ y = Γ t)
    (hΓ : ContDiffOn ℝ (N+1 : ℕ) Γ (Ioo u v)) (hpos : 0 < a+b) (hN : a+b ≤ N)
    (q : Plane) (hq : q.1 ∈ Ioo u v) (z : ℝ) :
    Sum.elim p ![q.1,q.2,z] ∈ seedJetRelation M a b ↔
      z = mixedJet (seedSlope Γ d₀) a b q := by
  cases b with
  | zero =>
    have ha : a ≠ 0 := by omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    change Sum.elim p ![q.1,z] ∈ iteratedGraphDerivativeRelation M (m+1+1) ↔ _
    rw [positive_seed_jet_longitudinal]
    exact iteratedGraphDerivativeRelation_realize_iff_on_Ioo M p Γ u v (N+1)
      hM hΓ _ (by omega) q.1 hq z
  | succ b =>
    change z = 0 ↔ _
    rw [seed_jet_transverse]
    rfl

private def joinedFieldRelations {α ι : Type} (M : Set ((α ⊕ Fin 2) → ℝ)) (N : ℕ)
    (J : PositiveJetIndex ι N → Set ((α ⊕ Fin 3) → ℝ))
    (k : PositiveJetIndex (Option ι) N) : Set ((α ⊕ Fin 3) → ℝ) :=
  match k.val.1 with
  | none => seedJetRelation M k.val.2.1.val k.val.2.2.val
  | some i => J ⟨(i,k.val.2),k.property⟩

private theorem joinedFieldRelations_definable {α ι : Type} [Finite α]
    {M : Set ((α ⊕ Fin 2) → ℝ)} (N : ℕ)
    (hM : (univ : Set ℝ).Definable Language.ring M)
    (J : PositiveJetIndex ι N → Set ((α ⊕ Fin 3) → ℝ))
    (hJ : ∀ k, (univ : Set ℝ).Definable Language.ring (J k)) :
    ∀ k, (univ : Set ℝ).Definable Language.ring (joinedFieldRelations M N J k) := by
  rintro ⟨⟨(_ | i),k⟩,hk⟩
  · exact seedJetRelation_definable hM _ _
  · exact hJ ⟨(i,k),hk⟩

/-- On one common measurable set, all requested scalar fields and the actual
higher seed derivatives are prepared together. The seed's jet format comes
from the midpoint graph and is not an extra input. -/
theorem prepare_actual_seed_and_fields
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {α ι : Type} [Finite α] [Fintype ι]
    (N K : ℕ) (M : Set ((α ⊕ Fin 2) → ℝ)) (hM : (univ : Set ℝ).Definable Language.ring M)
    (J : PositiveJetIndex ι N → Set ((α ⊕ Fin 3) → ℝ))
    (hJ : ∀ k, (univ : Set ℝ).Definable Language.ring (J k)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b R : ℝ} {l r : ℝ → ℝ} (S : RegularSubdivision a b l r K),
      a < b → 0 < R → ∀ (p : α → ℝ) (f : ι → Plane → ℝ) (B : ι → ℝ) (d₀ D : ℝ),
      (∀ i, 0 ≤ B i) → 0 ≤ D →
      (∀ t ∈ Ioo a b, ∀ y, Sum.elim p ![t,y] ∈ M ↔ y = corridorMid l r t) →
      (∀ t ∈ Ioo a b, |deriv (corridorMid l r) t-d₀| ≤ D) →
      (∀ j < S.n, ∀ i, ContDiffOn ℝ ∞ (f i) (ribbonParams (S.cut j) (S.cut (j+1)) R)) →
      (∀ i, ∀ q ∈ ribbonParams a b R, |f i q| ≤ B i) →
      (∀ j < S.n, ∀ k, ∀ q ∈ ribbonParams (S.cut j) (S.cut (j+1)) R, ∀ z : ℝ,
        Sum.elim p ![q.1,q.2,z] ∈ J k ↔ z = positiveJet f k q) →
      ∃ G : Set Plane, MeasurableSet G ∧ G ⊆ ribbonParams a b R ∧
        ENNReal.ofReal (R*(b-a)) ≤ volume G ∧
        ∀ q ∈ G,
          (∀ j : ℕ, 2 ≤ j → j ≤ N+1 →
            |iteratedDeriv j (corridorMid l r) q.1| ≤ C*D/(b-a)^(j-1)) ∧
          ∀ i x y, x+y ≤ N → |mixedJet (f i) x y q| ≤ C*B i/((b-a)^x*(2*R)^y) := by
  obtain ⟨C,hC,hh⟩ := common_rectangular_preparation hDD hCell hHardt hQE N K
    (joinedFieldRelations M N J) (joinedFieldRelations_definable N hM J hJ)
  refine ⟨C,hC,?_⟩
  intro a b R l r S hab hR p f B d₀ D hB hD hgraph hSlope hSmooth hAmpl hRead
  let g := augmentedRibbonFields (corridorMid l r) d₀ f
  let B' : Option ι → ℝ := Option.elim' D B
  have hMid (j : ℕ) (hj : j < S.n) :
      ContDiffOn ℝ ∞ (corridorMid l r) (Ioo (S.cut j) (S.cut (j+1))) := by
    exact ((S.left_analytic j hj).contDiffOn_of_completeSpace.add
      (S.right_analytic j hj).contDiffOn_of_completeSpace).div_const 2
  obtain ⟨G,hGm,hGR,hGa,hGp⟩ := hh S hab hR p g B'
    (fun i => by cases i with | none => exact hD | some i => exact hB i)
    (by
      intro j hj i
      cases i with
      | some i => exact hSmooth j hj i
      | none =>
        have hder : ContDiffOn ℝ ∞ (deriv (corridorMid l r)) (Ioo (S.cut j) (S.cut (j+1))) :=
          (hMid j hj).deriv_of_isOpen isOpen_Ioo (by simp)
        exact (hder.comp contDiff_fst.contDiffOn (fun q hq => hq.1)).sub contDiffOn_const)
    (fun i q hq => by cases i with | none => exact hSlope q.1 hq.1 | some i => exact hAmpl i q hq)
    (by
      rintro j hj ⟨⟨(_ | i),x,y⟩,hs⟩ q hq z
      · exact seedJetRelation_readout M p _ d₀ _ _
          (fun t ht => hgraph t (S.interval_subset hj ht)) ((hMid j hj).of_le (WithTop.coe_le_coe.mpr le_top))
          hs.1 hs.2 q hq.1 z
      · exact hRead j hj ⟨(i,x,y),hs⟩ q hq z)
  refine ⟨G,hGm,hGR,hGa,?_⟩
  intro q hq
  constructor
  · intro j hj hjN
    obtain ⟨m,hm⟩ : ∃ m : ℕ, j = m+2 := ⟨j-2,by omega⟩
    subst j
    have h := hGp q hq none (m+1) 0 (by omega)
    change |mixedJet (seedSlope (corridorMid l r) d₀) (m+1) 0 q| ≤ C*D/((b-a)^(m+1)*(2*R)^0) at h
    rw [positive_seed_jet_longitudinal, pow_zero, mul_one] at h
    have he : m+2-1 = m+1 := by omega
    rwa [he]
  · exact fun i x y hxy => hGp q hq (some i) x y hxy

end PaperI.ModerateCorridor
