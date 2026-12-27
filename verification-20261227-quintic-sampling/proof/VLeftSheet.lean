import VLeftMinor

/-! I1454–1460 and II1106–1152. A single left change of input and
different right changes of output produce the coefficient-volume input
on the original RQ event with its actual number of additional samples. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet PaperII.Quintic
namespace PaperII.VChart

theorem left_to_sheets (a : ℕ) :
    ∃ n : ℕ, ∀ {K f b e : ℕ} {A t β P Q H : ℝ} {U : Set (CoefficientSpace 5)},
      Stable K → 2 ≤ P → P ≤ Q → 0 ≤ A → 202*A + K ≤ (e:ℝ) → 0 < H →
      (n:ℝ) ≤ β → LeftCover K f b e a A P Q H U → LongSheet f b e t β P Q H U := by
  obtain ⟨n,hn⟩ := gram_at_identity a
  refine ⟨n,?_⟩
  rintro K f b e A t β P Q H U st hP hQ hA he hH hβ ⟨k,m,d,tag,hm,hu,hr,hw,hcov⟩
  have hq : 0 < Q := by linarith
  have hv (i) : 0 < (d i).V := zero_lt_one.trans_le ((d i).row.band_one (hr i))
  have hw' (i) : 0 < (d i).W := zero_lt_one.trans_le (le_max_left _ _)
  let s : Fin k → DSheet := fun i =>
    ⟨(d i).row,(d i).u,(d i).w,(d i).row.gain H (d i).V (d i).W / Q^e,
      div_pos (gain_pos _ hH (hv i) (hw' i)) (by positivity),(d i).q⟩
  refine ⟨k,s,?_,fun i _ => hr i,fun i _ => hw i,?_,sheet_multiplicity s tag hm hu⟩
  · intro Z hZ
    obtain ⟨i,l,h,p,hwin,h0,hfit,hp,hsize,hmove⟩ := hcov Z hZ
    refine ⟨i,h,hwin,?_,hfit,?_⟩
    · rw [h0,norm_zero]
      exact Real.rpow_nonneg (by linarith) _
    have hmin := shifted_minor st _ hP hQ hA he hH (hv i) (hw' i) l hp
    change OriginalNets.Alternative 5 P _ β h
    exact Or.inr ⟨_,hmin,hn P β hP hβ h _ h0 hsize hmove⟩
  · intro i _
    change (d i).row.gain H (d i).V (d i).W ≤ Q^e *
      ((d i).row.gain H (d i).V (d i).W / Q^e)
    rw [mul_div_cancel₀ _ (by positivity : Q^e ≠ 0)]

theorem left_cover_of_frames {K f b e a : ℕ} {A P Q H : ℝ} {U : Set (CoefficientSpace 5)}
    (hc : FrameCover K f b e a A P Q H U) : LeftCover K f b e a A P Q H U := by
  obtain ⟨n,m,d,tag,hm,hu,hr,hw,hcov⟩ := hc
  refine ⟨n,m,d,tag,hm,hu,hr,hw,?_⟩
  intro Z hZ
  obtain ⟨i,h,p,hwin,h0,hfit,hp,hsize,hmove⟩ := hcov Z hZ
  refine ⟨i,0,h,p,hwin,h0,hfit,⟨p,hp,Or.inl rfl⟩,?_⟩
  rw [shiftedTuple_zero]
  exact ⟨hsize,hmove⟩

#print axioms left_to_sheets
#print axioms left_cover_of_frames
end PaperII.VChart
