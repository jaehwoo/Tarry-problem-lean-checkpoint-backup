import AMesh
import DBandDisplacement

/-! Use one representative per occupied pair of dyadic indices, case
and sign. The chosen representative always belongs to the original relation. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

open PaperII.DChart (index)

private theorem clock_pair {σ : ℝ} (hs : σ*σ = 1) : σ ∈ ({1,-1} : Finset ℝ) := by
  have he : (σ-1)*(σ+1) = 0 := by nlinarith only [hs]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linarith only [h])

theorem finite_grouping {α : Type} {H B : ℝ} (Y : Set (CoefficientSpace 4))
    (A : α → ℝ → CoefficientSpace 4 → Prop) (large : α → Bool) (U W : α → ℝ)
    (hY : ∀ J ∈ Y, ∃ p σ, A p σ J)
    (ha : ∀ p σ J, A p σ J → σ*σ = 1 ∧ U p ≤ B*H ∧ W p ≤ B*H) :
    ∃ (n : ℕ) (g : Fin n → α) (s : Fin n → ℝ),
      (∀ i, ∃ J, A (g i) (s i) J) ∧
      (∀ z, ((Finset.univ.filter fun i => (index (U (g i)),index (W (g i))) = z).card : ℝ) ≤ 4) ∧
      Y ⊆ ⋃ i, {J | ∃ p, A p (s i) J ∧ large p = large (g i) ∧
        index (U p) = index (U (g i)) ∧ index (W p) = index (W (g i))} := by
  let tag := fun p => (large p,index (U p),index (W p))
  let S : Set ((Bool × ℕ × ℕ) × ℝ) :=
    {z | ∃ p, tag p = z.1 ∧ ∃ J ∈ Y, A p z.2 J}
  let R := Finset.range (index (B*H) + 1)
  let T : Finset ((Bool × ℕ × ℕ) × ℝ) :=
    (Finset.univ ×ˢ (R ×ˢ R)) ×ˢ {1,-1}
  have hfin : S.Finite := by
    refine T.finite_toSet.subset ?_
    rintro ⟨z,σ⟩ ⟨p,hp,J,_,hJ⟩
    change tag p = z at hp
    subst z
    obtain ⟨hs,hq⟩ := ha p σ J hJ
    have h1 : index (U p) ≤ index (B*H) := Nat.log_mono_right (Nat.floor_mono hq.1)
    have h2 : index (W p) ≤ index (B*H) := Nat.log_mono_right (Nat.floor_mono hq.2)
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1),
        Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩⟩,clock_pair hs⟩
  letI := hfin.fintype
  let n := Fintype.card S
  let φ : Fin n ≃ S := (Fintype.equivFin S).symm
  let s (i : Fin n) := (φ i).val.2
  have rep (i : Fin n) : ∃ p, tag p = (φ i).val.1 ∧ ∃ J, A p (s i) J := by
    obtain ⟨p,hp,J,_,hJ⟩ := (φ i).property
    exact ⟨p,hp,J,hJ⟩
  choose g hg hA using rep
  refine ⟨n,g,s,hA,?_,?_⟩
  · intro b
    let I := Finset.univ.filter fun i => (index (U (g i)),index (W (g i))) = b
    let X : Finset (Bool × ℝ) := Finset.univ ×ˢ {1,-1}
    have hin : I.card ≤ X.card := by
      apply Finset.card_le_card_of_injOn (fun i => (large (g i),s i))
      · intro i _
        obtain ⟨J,hJ⟩ := hA i
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,clock_pair (ha _ _ _ hJ).1⟩
      · intro i hi j hj he
        apply φ.injective
        apply Subtype.ext
        have ks := congrArg Prod.snd he
        have kl := congrArg Prod.fst he
        refine Prod.ext ?_ ks
        rw [← hg,← hg]
        exact Prod.ext kl
          ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    have h4 : I.card ≤ 4 := hin.trans (by norm_num [X])
    exact_mod_cast h4
  · intro J hJ
    obtain ⟨p,σ,hp⟩ := hY J hJ
    have hz : (tag p,σ) ∈ S := ⟨p,rfl,J,hJ,hp⟩
    obtain ⟨i,hi⟩ := φ.surjective ⟨(tag p,σ),hz⟩
    have hs : s i = σ := congrArg (fun z : S => z.val.2) hi
    have ht : (φ i).val.1 = tag p := congrArg (fun z : S => z.val.1) hi
    have he := ht.symm.trans (hg i).symm
    exact Set.mem_iUnion.mpr ⟨i,p,hs.symm ▸ hp,congrArg Prod.fst he,
      congrArg (fun z => z.2.1) he,congrArg (fun z => z.2.2) he⟩

#print axioms clock_pair
#print axioms finite_grouping
end PaperII.AChart
