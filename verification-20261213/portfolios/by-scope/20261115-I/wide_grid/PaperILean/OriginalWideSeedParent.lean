import PaperILean.OriginalWideSeedWidths

namespace PaperI.WideRibbon

open PaperI.CollarNet
noncomputable section

/-- I2534 parent's normalized jet is split at the centered horizontal coordinate.
The pure longitudinal jets of the remainder vanish at the center. -/
theorem normalized_parent_split {N : ℕ} {f : Plane → ℝ} {A H : ℝ}
    (hf : ContDiffAt ℝ N f 0) (hA : 0 ≤ A)
    (hPure : ∀ n ≤ N, |axisJet f n (fun _ => true)| ≤ A * H)
    (hMixed : ∀ n ≤ N, ∀ v : Fin n → Bool, (∃ i, v i = false) → |axisJet f n v| ≤ A) :
    let p : ℝ → ℝ := fun t => f (0,t)
    let r : Plane → ℝ := fun x => f x - p x.2
    ContDiffAt ℝ N p 0 ∧ ContDiffAt ℝ N r 0 ∧
      JetLE N p 0 (A * H) ∧ JetLE N r 0 ((2:ℝ)^N * A) := by
  let I : ℝ →L[ℝ] Plane := ContinuousLinearMap.inr ℝ ℝ ℝ
  let D : Plane →L[ℝ] Plane := I.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hfI : ContDiffAt ℝ N f (I 0) := by rwa [map_zero]
  have hfD : ContDiffAt ℝ N f (D 0) := by rwa [map_zero]
  have hp : ContDiffAt ℝ N (f ∘ I) 0 := hfI.comp 0 I.contDiff.contDiffAt
  have hfDcomp : ContDiffAt ℝ N (f ∘ D) 0 := hfD.comp 0 D.contDiff.contDiffAt
  have hr : ContDiffAt ℝ N (fun x => f x - (f ∘ D) x) 0 := hf.sub hfDcomp
  refine ⟨hp,hr,?_,?_⟩
  · intro n hn
    have h : iteratedDeriv n (f ∘ I) 0 = axisJet f n (fun _ => true) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, linear_pre_iterated I hfI hn, map_zero]
      rfl
    change ‖iteratedFDeriv ℝ n (f ∘ I) 0‖ ≤ A * H
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h, Real.norm_eq_abs]
    exact hPure n hn
  · let r : Plane → ℝ := fun x => f x - (f ∘ D) x
    have hb : boundedWidth N r 1 A := by
      intro n hn v
      rw [one_pow,mul_one]
      have hd : iteratedFDeriv ℝ n r 0 =
          iteratedFDeriv ℝ n f 0 - iteratedFDeriv ℝ n (f ∘ D) 0 := by
        rw [show r = fun x => f x + (-1:ℝ) • (f ∘ D) x by
          funext x
          simp [r, sub_eq_add_neg]]
        have hD := hfDcomp.of_le (coe_order_le hn)
        rw [iteratedFDeriv_add_apply' (hf.of_le (coe_order_le hn)) (contDiffAt_const.smul hD),
            iteratedFDeriv_const_smul_apply' hD, neg_one_smul, sub_eq_add_neg]
      unfold axisJet
      rw [hd, ContinuousMultilinearMap.sub_apply, linear_pre_iterated D hfD hn, map_zero,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      by_cases h : ∃ i, v i = false
      · obtain ⟨i,hi⟩ := h
        have hz : D ((axis ∘ v) i) = 0 := by simp [D,I,hi]
        have hzero : iteratedFDeriv ℝ n f 0 (fun j => D ((axis ∘ v) j)) = 0 :=
          (iteratedFDeriv ℝ n f 0).map_coord_zero i hz
        rw [hzero, sub_zero]
        exact hMixed n hn v ⟨i,hi⟩
      · push_neg at h
        have he : (fun i => D ((axis ∘ v) i)) = axis ∘ v := by
          funext i
          simp [D,I,Bool.eq_true_of_not_eq_false (h i)]
        rw [he, sub_self, abs_zero]
        exact hA
    have hstretch : stretch 1 = ContinuousLinearMap.id ℝ Plane := by
      ext <;> simp [stretch]
    have hj := boundedWidth_norm (show (1:ℝ) ≤ 1 by rfl) hA hr hb
    simpa only [hstretch, ContinuousLinearMap.id_apply, Function.comp_id] using hj

end
end PaperI.WideRibbon
