import PaperILean.OriginalWideSeedNormalization

namespace PaperI.WideRibbon

open PaperI.CollarNet
noncomputable section

private theorem verticalWord_deriv {N m : ℕ} {e g : ℝ → ℝ}
    (he : ContDiffAt ℝ N e 0) (hg : ContDiffAt ℝ N g 0) (hm : m ≤ N)
    (v : Fin m → Bool) (h : (∀ i, v i = true) → iteratedDeriv m e 0 = iteratedDeriv m g 0) :
    axisJet (e ∘ (ContinuousLinearMap.snd ℝ ℝ ℝ)) m v =
      axisJet (g ∘ (ContinuousLinearMap.snd ℝ ℝ ℝ)) m v := by
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have heS : ContDiffAt ℝ N e (S 0) := by rwa [map_zero]
  have hgS : ContDiffAt ℝ N g (S 0) := by rwa [map_zero]
  unfold axisJet
  rw [linear_pre_iterated S heS hm, linear_pre_iterated S hgS hm, map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  by_cases hall : ∀ i, v i = true
  · have hones : (fun i => S ((axis ∘ v) i)) = fun _ => (1:ℝ) := by
      funext i
      simp [S,hall i,axis]
    rw [hones]
    simpa only [iteratedDeriv_eq_iteratedFDeriv] using h hall
  · push_neg at hall
    obtain ⟨i,hi⟩ := hall
    have hz : S ((axis ∘ v) i) = 0 := by simp [S,Bool.eq_false_of_not_eq_true hi,axis]
    exact ((iteratedFDeriv ℝ m e 0).map_coord_zero i hz).trans
      ((iteratedFDeriv ℝ m g 0).map_coord_zero i hz).symm

private theorem shearWord_deriv {N m : ℕ} {e g : ℝ → ℝ}
    (he : ContDiffAt ℝ N e 0) (hg : ContDiffAt ℝ N g 0) (hm : m ≤ N)
    (v : Fin m → Bool) (h : (∀ i, v i = true) → iteratedDeriv m e 0 = iteratedDeriv m g 0) :
    iteratedFDeriv ℝ m (shear e) 0 (axis ∘ v) = iteratedFDeriv ℝ m (shear g) 0 (axis ∘ v) := by
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  let I := ContinuousLinearMap.inl ℝ ℝ ℝ
  let D := ContinuousLinearMap.id ℝ Plane
  have hse : ContDiffAt ℝ N (e ∘ S) 0 :=
    (show ContDiffAt ℝ N e (S 0) by rwa [map_zero]).comp 0 S.contDiff.contDiffAt
  have hsg : ContDiffAt ℝ N (g ∘ S) 0 :=
    (show ContDiffAt ℝ N g (S 0) by rwa [map_zero]).comp 0 S.contDiff.contDiffAt
  have hid : ContDiffAt ℝ m D 0 := D.contDiff.contDiffAt
  have hei : ContDiffAt ℝ m (I ∘ e ∘ S) 0 := I.contDiff.contDiffAt.comp 0 (hse.of_le (coe_order_le hm))
  have hgi : ContDiffAt ℝ m (I ∘ g ∘ S) 0 := I.contDiff.contDiffAt.comp 0 (hsg.of_le (coe_order_le hm))
  have hs (u : ℝ → ℝ) : shear u = fun x => D x + (I ∘ u ∘ S) x := by
    funext x
    change (x.1 + u x.2,x.2) = (x.1+u x.2,x.2+0)
    simp
  rw [hs e, hs g, iteratedFDeriv_add_apply' hid hei, iteratedFDeriv_add_apply' hid hgi,
    ContinuousMultilinearMap.add_apply, ContinuousMultilinearMap.add_apply,
    I.iteratedFDeriv_comp_left hse (coe_order_le hm), I.iteratedFDeriv_comp_left hsg (coe_order_le hm)]
  apply congrArg (fun x => iteratedFDeriv ℝ m D 0 (axis ∘ v) + I x)
  exact verticalWord_deriv he hg hm v h

/-- An output component with j longitudinal slots uses the seed derivatives
only through j. The outer scalar still needs its actual total order. -/
theorem axisJet_shear_seed_congr {N n : ℕ} {e g : ℝ → ℝ} {f : Plane → ℝ}
    (he : ContDiffAt ℝ N e 0) (hg : ContDiffAt ℝ N g 0) (he₀ : e 0 = 0) (hg₀ : g 0 = 0)
    (hf : ContDiffAt ℝ N f 0) (hn : n ≤ N) (v : Fin n → Bool)
    (h : ∀ j ≤ verticalCount v, iteratedDeriv j e 0 = iteratedDeriv j g 0) :
    axisJet (f ∘ shear e) n v = axisJet (f ∘ shear g) n v := by
  let D := ContinuousLinearMap.id ℝ Plane
  let I := ContinuousLinearMap.inl ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hsm (u : ℝ → ℝ) (hu : ContDiffAt ℝ N u 0) : ContDiffAt ℝ N (shear u) 0 := by
    have huS : ContDiffAt ℝ N (u ∘ S) 0 :=
      (show ContDiffAt ℝ N u (S 0) by rwa [map_zero]).comp 0 S.contDiff.contDiffAt
    have heq : shear u = fun x => D x + (I ∘ u ∘ S) x := by
      funext x
      change (x.1 + u x.2,x.2) = (x.1+u x.2,x.2+0)
      simp
    rw [heq]
    exact D.contDiff.contDiffAt.add (I.contDiff.contDiffAt.comp 0 huS)
  have hfe : ContDiffAt ℝ N f (shear e 0) := by simp [shear,he₀,hf]
  have hfg : ContDiffAt ℝ N f (shear g 0) := by simp [shear,hg₀,hf]
  have h0 : shear e 0 = shear g 0 := by simp [shear,he₀,hg₀]
  unfold axisJet
  rw [iteratedFDeriv_comp hfe (hsm e he) (coe_order_le hn),
    iteratedFDeriv_comp hfg (hsm g hg) (coe_order_le hn),← h0]
  simp only [FormalMultilinearSeries.taylorComp,ContinuousMultilinearMap.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  funext b
  apply shearWord_deriv he hg ((p.partSize_le b).trans hn)
  intro hall
  have hcard : p.partSize b ≤ verticalCount v := by
    have hin : ∀ i ∈ (Finset.univ : Finset (Fin (p.partSize b))),
        p.emb b i ∈ Finset.univ.filter (fun i => v i = true) := by
      intro i _
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hall i
    have hemb : Function.Injective (p.emb b) := by
      intro i j hij
      have hs : (⟨b,i⟩ : Σ a, Fin (p.partSize a)) = ⟨b,j⟩ := p.emb_injective hij
      exact sigma_mk_injective (i:=b) hs
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card_of_injOn (p.emb b) hin hemb.injOn
  exact h _ hcard

end
end PaperI.WideRibbon
