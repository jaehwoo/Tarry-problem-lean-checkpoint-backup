import RegularIntervalPreparation

/-! I1428–1432. A bounded scalar with monotone derivative on a fixed
enlargement. Use a separate divided difference on each side of the
chosen point, so a derivative that changes sign also causes no loss. -/
noncomputable section
open Set
namespace PaperII.CurveSection

def enlarged (a b δ : ℝ) := Ioo (a - δ*(b-a)) (b + δ*(b-a))

theorem subset_enlarged {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    Icc a b ⊆ enlarged a b δ := by
  rintro t ⟨ht,ht'⟩
  have hh := mul_pos hδ (sub_pos.mpr hab)
  exact ⟨(sub_lt_self a hh).trans_le ht,ht'.trans_lt (lt_add_of_pos_right b hh)⟩

private theorem slope {J : Set ℝ} {x y W : ℝ} {f f' : ℝ → ℝ}
    (hxy : x < y) (hi : Icc x y ⊆ J)
    (hf : ∀ s ∈ J, HasDerivAt f (f' s) s) (hw : ∀ s ∈ J, |f s| ≤ W) :
    ∃ u ∈ Ioo x y, |f' u| ≤ (W+W)/(y-x) := by
  have hc : ContinuousOn f (Icc x y) :=
    fun s hs => (hf s (hi hs)).continuousAt.continuousWithinAt
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope f f' hxy hc
    (fun s hs => hf s (hi (Ioo_subset_Icc_self hs)))
  refine ⟨u,hu,?_⟩
  rw [h,abs_div,abs_of_pos (sub_pos.mpr hxy)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (hw y (hi (right_mem_Icc.mpr hxy.le)))
      (hw x (hi (left_mem_Icc.mpr hxy.le))))) (sub_nonneg.mpr hxy.le)

theorem whitney {a b δ W : ℝ} (f f' : ℝ → ℝ) (hab : a < b) (hδ : 0 < δ)
    (hf : ∀ s ∈ enlarged a b δ, HasDerivAt f (f' s) s)
    (hw : ∀ s ∈ enlarged a b δ, |f s| ≤ W)
    (hm : MonotoneOn f' (enlarged a b δ) ∨ AntitoneOn f' (enlarged a b δ))
    (t : ℝ) (ht : t ∈ Icc a b) :
    |f' t| ≤ (4/δ)*W/(b-a) := by
  let l := δ*(b-a)/2
  have h : 0 < δ*(b-a) := mul_pos hδ (sub_pos.mpr hab)
  have hl : 0 < l := half_pos h
  have ht' := subset_enlarged hab hδ ht
  have hleft : Icc (t-l) t ⊆ enlarged a b δ := by
    rintro s ⟨h1,h2⟩
    exact ⟨by dsimp [l] at h1; linarith [ht.1],h2.trans_lt ht'.2⟩
  have hright : Icc t (t+l) ⊆ enlarged a b δ := by
    rintro s ⟨h1,h2⟩
    exact ⟨ht'.1.trans_le h1,by dsimp [l] at h2; linarith [ht.2]⟩
  obtain ⟨u,hu,hU⟩ := slope (sub_lt_self t hl) hleft hf hw
  obtain ⟨v,hv,hV⟩ := slope (lt_add_of_pos_right t hl) hright hf hw
  rw [sub_sub_cancel] at hU
  rw [add_sub_cancel_left] at hV
  have hu' := hleft (Ioo_subset_Icc_self hu)
  have hv' := hright (Ioo_subset_Icc_self hv)
  rw [show (4/δ)*W/(b-a) = (W+W)/l by
    dsimp [l]; have hb := (sub_pos.mpr hab).ne'; field_simp; ring]
  apply abs_le.mpr
  rcases hm with hmono|hanti
  · exact ⟨(abs_le.mp hU).1.trans (hmono hu' ht' hu.2.le),
      (hmono ht' hv' hv.1.le).trans (abs_le.mp hV).2⟩
  · exact ⟨(abs_le.mp hV).1.trans (hanti ht' hv' hv.1.le),
      (hanti hu' ht' hu.2.le).trans (abs_le.mp hU).2⟩

#print axioms subset_enlarged
#print axioms whitney
end PaperII.CurveSection
