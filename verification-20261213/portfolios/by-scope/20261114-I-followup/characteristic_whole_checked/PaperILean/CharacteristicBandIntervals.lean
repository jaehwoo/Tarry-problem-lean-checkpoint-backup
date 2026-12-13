import PaperILean.CharacteristicThresholds

noncomputable section

namespace PaperI.Characteristic

open Set BoundedCharacteristic GoodStrips

private theorem finite_and_card_le_iff_no_embedding (X : Type) (K : ℕ)
    (h : ¬ Nonempty (Fin (K+1) ↪ X)) : Finite X ∧ Nat.card X ≤ K := by
  classical
  have hFin : Finite X := by
    by_contra hn
    letI : Infinite X := not_finite_iff_infinite.mp hn
    exact h ⟨(Fin.valEmbedding).trans (Infinite.natEmbedding X)⟩
  letI : Fintype X := Fintype.ofFinite X
  refine ⟨hFin,?_⟩
  by_contra hn
  have hle : K+1 ≤ Fintype.card X := by
    rw [← Nat.card_eq_fintype_card]
    omega
  exact h ⟨(Fin.castLEEmb hle).trans (Fintype.equivFin X).symm.toEmbedding⟩

/-- A uniform component bound on finite closed restrictions also bounds
the whole trajectory interval. A finite set of distinct components has time
representatives in one such closed restriction. -/
theorem components_le_of_all_closed_restrictions {S I : Set ℝ} (hS : S ⊆ I)
    (hI : OrdConnected I) (K : ℕ)
    (h : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ I →
      Finite (ConnectedComponents (S ∩ Icc a b : Set ℝ)) ∧
      Nat.card (ConnectedComponents (S ∩ Icc a b : Set ℝ)) ≤ K) :
    Finite (ConnectedComponents S) ∧ Nat.card (ConnectedComponents S) ≤ K := by
  classical
  apply finite_and_card_le_iff_no_embedding
  rintro ⟨e⟩
  choose x hx using (fun i => ConnectedComponents.surjective_coe (e i))
  let T := Finset.univ.image (fun i => (x i : ℝ))
  have hT : T.Nonempty := ⟨x 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  let a := T.min' hT
  let b := T.max' hT
  have hTi (i : Fin (K+1)) : (x i : ℝ) ∈ T :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hsub (t : ℝ) (ht : t ∈ T) : t ∈ I := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact hS (x i).property
  have hab : a ≤ b := (T.min'_le _ (hTi 0)).trans (T.le_max' _ (hTi 0))
  have hIcc := hI.out (hsub _ (T.min'_mem hT)) (hsub _ (T.max'_mem hT))
  have hcount := h a b hab hIcc
  let U : Set ℝ := S ∩ Icc a b
  let inc : U → S := fun t => ⟨t,t.property.1⟩
  have hc : Continuous inc := continuous_subtype_val.subtype_mk _
  let z : Fin (K+1) → U := fun i => ⟨x i,(x i).property,T.min'_le _ (hTi i),T.le_max' _ (hTi i)⟩
  have hinj : Function.Injective (ConnectedComponents.mk ∘ z) := by
    intro i j hij
    apply e.injective
    have he := congrArg hc.connectedComponentsMap hij
    change ConnectedComponents.mk (x i) = ConnectedComponents.mk (x j) at he
    rwa [hx i,hx j] at he
  letI : Finite (ConnectedComponents U) := hcount.1
  have hle := (Nat.card_le_card_of_injective _ hinj).trans hcount.2
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at hle
  omega

/-- Band counts on a whole connected characteristic, including an unbounded
time interval. The path equation is needed on its interior, and its actual
values at any included endpoints are retained. -/
theorem published_characteristic_band_components_on_interval
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    {α : Type} [Finite α] (D : Set (α ⊕ Fin 2 → ℝ))
    (L G : Set (α ⊕ Fin 3 → ℝ))
    (hD : RealDefinable D) (hL : RealDefinable L) (hG : RealDefinable G) :
    ∃ K : ℕ, ∀ (p : α → ℝ) (d v : Plane → ℝ) (y : ℝ → ℝ)
      (I : Set ℝ) (ν : ℝ), OrdConnected I →
      RealizesOn G p v (planeFamilyFiber D p) →
      (∀ x ∈ planeFamilyFiber D p, ∀ z, Sum.elim p ![x.2,x.1,z] ∈ L ↔ z = d x) →
      (∀ x ∈ planeFamilyFiber D p, ContDiffAt ℝ 1 d x) →
      (∀ t ∈ interior I, (y t,t) ∈ planeFamilyFiber D p ∧ HasDerivAt y (d (y t,t)) t) →
      Finite (ConnectedComponents {t ∈ I | ν/2 < |v (y t,t)| ∧ |v (y t,t)| < ν}) ∧
      Nat.card (ConnectedComponents {t ∈ I | ν/2 < |v (y t,t)| ∧ |v (y t,t)| < ν}) ≤ K := by
  obtain ⟨K,hK⟩ := published_characteristic_band_components hCAD hCell hHardt hQE hNash D L G
    hD hL hG
  refine ⟨K,?_⟩
  intro p d v y I ν hI hRep hField hReg hODE
  let S : Set ℝ := {t ∈ I | ν/2 < |v (y t,t)| ∧ |v (y t,t)| < ν}
  apply components_le_of_all_closed_restrictions (S := S) (I := I) (fun t ht => ht.1) hI K
  intro a b hab hsub
  have hInt : Ioo a b ⊆ interior I := interior_maximal (Ioo_subset_Icc_self.trans hsub) isOpen_Ioo
  have h := hK p d v y (Icc a b) a b ν hab Ioo_subset_Icc_self subset_rfl hRep hField hReg
    (fun t ht => hODE t (hInt ht))
  have he : {t ∈ Icc a b | ν/2 < |v (y t,t)| ∧ |v (y t,t)| < ν} = S ∩ Icc a b := by
    ext t
    exact ⟨fun ht => ⟨⟨hsub ht.1,ht.2⟩,ht.1⟩,fun ht => ⟨ht.2,ht.1.2⟩⟩
  rwa [he] at h

end PaperI.Characteristic
