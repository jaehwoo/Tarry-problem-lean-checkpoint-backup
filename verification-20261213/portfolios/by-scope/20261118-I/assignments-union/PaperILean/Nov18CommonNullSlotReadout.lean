import PaperILean.Nov18CollarAssignmentWidth
import PaperILean.Nov18TruncateRibbon
import PaperILean.Nov18CommonRibbonCertificate

noncomputable section
namespace PaperI.CommonNullAssignment
open Set BoundedCharacteristic

/-- At the original member of the selected slot, retain the original
cap or flux width and readout, or its ribbon certificate on the same
labels and true scale with the scalar order restricted to 2k. -/
theorem original_null_slot_readout
    {k : ℕ} {σ ι : Type} [DecidableEq ι] {F : OriginalNullFamily k σ}
    {P δ M T Λ U B d₁ m₀ : ℝ} {z rate comp cf norm rp ap fp pack coord sizePow K : ℕ}
    {labels : Finset ι} {rep : (NullScalarParameters k σ → ℝ) → ι → Plane}
    {fixed : ι → Fin 6 → ℝ}
    {X : OriginalNullModelInput F P δ M T Λ U B rate comp cf norm rp ap fp pack labels rep fixed}
    (S : OriginalCommonNullAssignment F P δ M T Λ U B d₁ (2*k+1) z rate comp cf norm rp ap fp pack coord
      labels rep fixed X)
    (hRead : AssignmentHasUniformParabolicReadout S sizePow K)
    (hWidth : ∀ p j, (S.piece p j).Nonempty → (S.route j p=.cap ∨ S.route j p=.transverseCollar) →
      (S.tag j p).2=roundedDyadicScale m₀)
    (p : NullScalarParameters k σ → ℝ) (j : Fin S.bands.count) (i : ι) (hi : i∈S.piece p j) :
    ((S.route j p=.cap ∨ S.route j p=.transverseCollar) ∧
      (S.tag j p).2=roundedDyadicScale m₀ ∧
      AssignedUniformParabolicReadout (p ∘ Sum.inl) P Λ δ U B (2*k+1) z rate sizePow K
        (F.E p) (F.root p) (F.slope p) (F.rate p) (F.retains p) (S.piece p j) (rep p) fixed
        (S.route j p) (S.tag j p)) ∨
    (∃ e≤z, ∃ fs≤z, ∃ fd≤z,
      ∃ Q : OriginalRibbonBandResult (p ∘ Sum.inl) P Λ U B (2*k) e rate comp fs fd
        (F.E p) (F.root p) (F.slope p) (F.rate p) (F.retains p) (S.piece p j) (rep p) fixed
        (S.route j p) (S.tag j p),
        (Q.scale.L,Q.scale.W)=S.tag j p ∧ 1≤Q.w ∧ 1≤Q.b-Q.a) := by
  obtain ⟨C⟩ := S.certificate p j ⟨i,hi⟩
  rcases C.certificate with ⟨e,he,fs,hfs,fd,hfd,R,hScale⟩ | ⟨_,_,_,_,_,_,_,_,R,_⟩
  · let Q := R.truncate (show 2*k≤2*k+1 by omega)
    have hQ : Q.scale=C.scale := (R.truncate_scale _).trans hScale
    exact Or.inr ⟨e,he,fs,hfs,fd,hfd,Q,hQ ▸ C.tag_eq,CommonTail.original_ribbon_scales Q⟩
  · have hr : S.route j p=.cap ∨ S.route j p=.transverseCollar := by
      rcases R.actual_route with ⟨_,h,_,_⟩ | ⟨h,_⟩
      · exact Or.inl h
      · exact Or.inr h
    exact Or.inl ⟨hr,hWidth p j ⟨i,hi⟩ hr,hRead p j ⟨i,hi⟩⟩

end PaperI.CommonNullAssignment
