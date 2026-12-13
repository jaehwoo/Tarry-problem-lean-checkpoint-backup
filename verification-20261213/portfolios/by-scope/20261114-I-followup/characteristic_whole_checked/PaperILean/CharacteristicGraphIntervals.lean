import PaperILean.CharacteristicIntervalCuts

noncomputable section

namespace PaperI.Characteristic

open Set BoundedCharacteristic
open scoped Topology

/-- The three possible constant comparisons of the solution with a graph. -/
def ConstantComparisonOn (y ψ : ℝ → ℝ) (J : Set ℝ) : Prop :=
  (∀ t ∈ J, y t < ψ t) ∨ (∀ t ∈ J, y t = ψ t) ∨ (∀ t ∈ J, ψ t < y t)

theorem constantComparisonOn_mono {y ψ : ℝ → ℝ} {J J' : Set ℝ}
    (h : ConstantComparisonOn y ψ J) (hsub : J' ⊆ J) :
    ConstantComparisonOn y ψ J' := by
  rcases h with h | h | h
  · exact Or.inl (fun t ht => h t (hsub ht))
  · exact Or.inr (Or.inl (fun t ht => h t (hsub ht)))
  · exact Or.inr (Or.inr (fun t ht => h t (hsub ht)))

theorem constantComparisonOn_of_no_contact {J : Set ℝ} (hJ : IsPreconnected J)
    {y ψ : ℝ → ℝ} (hy : ContinuousOn y J) (hψ : ContinuousOn ψ J)
    (hno : ∀ t ∈ J, y t ≠ ψ t) : ConstantComparisonOn y ψ J := by
  by_cases hneg : ∀ t ∈ J, y t < ψ t
  · exact Or.inl hneg
  · push_neg at hneg
    obtain ⟨t,ht,hte⟩ := hneg
    have htp : ψ t < y t := lt_of_le_of_ne hte (Ne.symm (hno t ht))
    refine Or.inr (Or.inr (fun s hs => ?_))
    by_contra hsp
    have hsn : y s < ψ s := lt_of_le_of_ne (le_of_not_gt hsp) (hno s hs)
    have hsneg : y s - ψ s ≤ 0 := sub_nonpos.mpr hsn.le
    have htpos : 0 ≤ y t - ψ t := sub_nonneg.mpr htp.le
    obtain ⟨w,hw,he⟩ := hJ.intermediate_value hs ht (hy.sub hψ)
      (show (0 : ℝ) ∈ Icc (y s - ψ s) (y t - ψ t) from ⟨hsneg,htpos⟩)
    exact hno w hw (sub_eq_zero.mp he)

/-- On a smooth graph interval, this lists cases before the possible single
transverse contact is removed. Domain membership is required on a zero
residual interval, where both paths must solve the same equation. -/
def GraphComparisonCase (D : Set Plane) (d : Plane → ℝ) (ψ : ℝ → ℝ)
    (J : Set ℝ) : Prop :=
  (∀ t ∈ J, (ψ t,t) ∉ D) ∨
  (∀ t ∈ J, 0 < d (ψ t,t) - deriv ψ t) ∨
  (∀ t ∈ J, d (ψ t,t) - deriv ψ t < 0) ∨
  (∀ t ∈ J, (ψ t,t) ∈ D ∧ HasDerivAt ψ (d (ψ t,t)) t)

private theorem graphComparisonOn_or_one_contact {D : Set Plane} {d : Plane → ℝ}
    (hd : ∀ p ∈ D, ContDiffAt ℝ 1 d p)
    {y ψ : ℝ → ℝ} {u v : ℝ}
    (hy : ∀ t ∈ Ioo u v, (y t,t) ∈ D ∧ HasDerivAt y (d (y t,t)) t)
    (hψ : DifferentiableOn ℝ ψ (Ioo u v))
    (hCase : GraphComparisonCase D d ψ (Ioo u v)) :
    ConstantComparisonOn y ψ (Ioo u v) ∨
      ({t ∈ Ioo u v | y t = ψ t} : Set ℝ).Subsingleton := by
  rcases hCase with hOut | hPos | hNeg | hSol
  · exact Or.inl <| constantComparisonOn_of_no_contact isPreconnected_Ioo
      (fun t ht => (hy t ht).2.continuousAt.continuousWithinAt) hψ.continuousOn
      (fun t ht he => hOut t ht (he ▸ (hy t ht).1))
  · exact Or.inr (characteristic_transverse_contact ordConnected_Ioo
      (fun t ht => (hy t ht).2) hψ isOpen_Ioo (Or.inl hPos))
  · exact Or.inr (characteristic_transverse_contact ordConnected_Ioo
      (fun t ht => (hy t ht).2) hψ isOpen_Ioo (Or.inr hNeg))
  · by_cases hmeet : ∃ t ∈ Ioo u v, y t = ψ t
    · obtain ⟨t,ht,he⟩ := hmeet
      exact Or.inl (Or.inr (Or.inl (fun s hs =>
        characteristic_coincident_contact hd ordConnected_Ioo hy hSol ht he hs)))
    · exact Or.inl <| constantComparisonOn_of_no_contact isPreconnected_Ioo
        (fun t ht => (hy t ht).2.continuousAt.continuousWithinAt) hψ.continuousOn
        (fun t ht he => hmeet ⟨t,ht,he⟩)

/-- At most one point is added for each original gap. Every refined gap
either misses the graph base or has one of the three constant comparisons. -/
theorem refine_graph_comparison_cuts {D : Set Plane} {d : Plane → ℝ}
    (hd : ∀ p ∈ D, ContDiffAt ℝ 1 d p) {B : Set ℝ} {y ψ : ℝ → ℝ}
    {a b : ℝ} {C : Finset ℝ}
    (ha : a ∈ C) (hb : b ∈ C) (hC : ∀ c ∈ C, c ∈ Icc a b)
    (hy : ∀ t ∈ Ioo a b, (y t,t) ∈ D ∧ HasDerivAt y (d (y t,t)) t)
    (hg : ∀ u ∈ C, ∀ v ∈ C, u < v → (∀ c ∈ C, c ∉ Ioo u v) →
      Ioo u v ⊆ Bᶜ ∨ (Ioo u v ⊆ B ∧ DifferentiableOn ℝ ψ (Ioo u v) ∧
        GraphComparisonCase D d ψ (Ioo u v))) :
    ∃ E : Finset ℝ, C ⊆ E ∧ (∀ c ∈ E, c ∈ Icc a b) ∧ E.card ≤ 2 * C.card ∧
      ∀ u ∈ E, ∀ v ∈ E, u < v → (∀ c ∈ E, c ∉ Ioo u v) →
        Ioo u v ⊆ Bᶜ ∨ (Ioo u v ⊆ B ∧ ConstantComparisonOn y ψ (Ioo u v)) := by
  classical
  have hgapChoice (u : C) : ∃ T : Finset ℝ, (↑T : Set ℝ) ⊆ gapAfter C u ∧ T.card ≤ 1 ∧
      ∀ J : Set ℝ, IsPreconnected J → J ⊆ gapAfter C u → (∀ t ∈ J, t ∉ T) →
        J ⊆ Bᶜ ∨ (J ⊆ B ∧ ConstantComparisonOn y ψ J) := by
    rcases gapAfter_cases C u with he | ⟨v,hv,huv,he,hgap⟩
    · refine ⟨∅,by simp,by simp,fun J _ hJ _ => Or.inl ?_⟩
      simpa only [he, subset_empty_iff.mp] using hJ.trans (by rw [he]; simp)
    · rw [he]
      rcases hg u u.property v hv huv hgap with hOut | ⟨hIn,hDiff,hcase⟩
      · exact ⟨∅,by simp,by simp,fun _ _ hsub _ => Or.inl (hsub.trans hOut)⟩
      · have hY : ∀ t ∈ Ioo (u : ℝ) v, (y t,t) ∈ D ∧ HasDerivAt y (d (y t,t)) t :=
          fun t ht => hy t ⟨(hC u u.property).1.trans_lt ht.1,
            ht.2.trans_le (hC v hv).2⟩
        rcases graphComparisonOn_or_one_contact hd hY hDiff hcase with hConst | hOne
        · exact ⟨∅,by simp,by simp,fun _ _ hsub _ =>
            Or.inr ⟨hsub.trans hIn,constantComparisonOn_mono hConst hsub⟩⟩
        · let Z : Set ℝ := {t ∈ Ioo (u : ℝ) v | y t = ψ t}
          have hZfin : Z.Finite := hOne.finite
          refine ⟨hZfin.toFinset,?_,?_,?_⟩
          · intro t ht
            exact (hZfin.mem_toFinset.mp ht).1
          · apply Finset.card_le_one.mpr
            intro x hx y hy
            exact hOne (hZfin.mem_toFinset.mp hx) (hZfin.mem_toFinset.mp hy)
          · intro J hJ hsub havoid
            refine Or.inr ⟨hsub.trans hIn, ?_⟩
            exact constantComparisonOn_of_no_contact hJ
              (fun t ht => (hY t (hsub ht)).2.continuousAt.continuousWithinAt)
              (hDiff.continuousOn.mono hsub) (fun t ht he =>
                havoid t ht (hZfin.mem_toFinset.mpr ⟨hsub ht,he⟩))
  choose T hT hTcard hcmp using hgapChoice
  let U := Finset.univ.biUnion T
  let E := C ∪ U
  have hCE : C ⊆ E := Finset.subset_union_left
  have hU : ∀ x ∈ U, x ∈ Icc a b := by
    intro x hx
    obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hx
    have hxg := hT u hu
    rcases gapAfter_cases C u with he | ⟨v,hv,_,he,_⟩
    · rw [he] at hxg
      exact (Set.not_mem_empty _ hxg).elim
    · rw [he] at hxg
      exact ⟨(hC u u.property).1.trans hxg.1.le,hxg.2.le.trans (hC v hv).2⟩
  have hE : ∀ x ∈ E, x ∈ Icc a b := fun x hx =>
    (Finset.mem_union.mp hx).elim (hC x) (hU x)
  refine ⟨E,hCE,hE,?_,?_⟩
  · calc
      E.card ≤ C.card + U.card := Finset.card_union_le _ _
      _ ≤ C.card + ∑ _u : C, 1 :=
        Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun u _ => hTcard u))) _
      _ = 2 * C.card := by simp [two_mul]
  · intro u hu v hv huv hgap
    obtain ⟨l,hl,r,hr,hlu,hvr,hlr,hnone⟩ :=
      exists_consecutive_cuts_containing C ha hb (hE u hu).1 (hE v hv).2 huv
        (fun c hc => hgap c (hCE hc))
    have he := gapAfter_description C hr hlr hnone
    apply hcmp ⟨l,hl⟩ (Ioo u v) isPreconnected_Ioo
    · rw [show gapAfter C ((⟨l,hl⟩ : C) : ℝ) = Ioo l r from he]
      exact Ioo_subset_Ioo hlu hvr
    · intro t ht htc
      exact hgap t (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨⟨l,hl⟩,Finset.mem_univ _,htc⟩)) ht

end PaperI.Characteristic
