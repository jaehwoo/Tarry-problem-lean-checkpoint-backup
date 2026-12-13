import PaperILean.CommonNullPhasewiseSelection

/-! An active original band is either on the exact domain of its padded
cap or has a genuinely long arc or corridor. -/

namespace PaperI.CommonNullAssignment

open Set
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps PaperI.ModerateCorridor

noncomputable section

theorem actual_short_branch_domain_iff {α : Type} {G : SideGraph α}
    {E : (α → ℝ) → Set Plane} {d : (α → ℝ) → Plane → ℝ}
    {ws c CP τ T U : ℝ}
    (hShape : ∀ p,CertificateCellShape (CorridorBands.planeFiber G p) (E p) (d p) ws c CP τ T U)
    (p : α → ℝ) :
    p∈projectionDomain (actualShortFamily G τ) ↔
      (CorridorBands.planeFiber G p).Nonempty ∧ heightSpan (CorridorBands.planeFiber G p)<τ := by
  have h : p∈projectionDomain (actualShortFamily G τ) ↔
      (ShortProjectionCaps.planeFiber (actualShortFamily G τ) p).Nonempty := by
    constructor
    · rintro ⟨q,hq⟩
      refine ⟨planarPoint q,?_⟩
      have he : (![q 0,q 1] : Fin 2 → ℝ)=q := by ext i; fin_cases i <;> rfl
      change Sum.elim p ![q 0,q 1]∈actualShortFamily G τ
      rwa [he]
    · rintro ⟨q,hq⟩
      exact ⟨![q.1,q.2],hq⟩
  rw [h,cap_family_actual_cell hShape p]
  by_cases hs : heightSpan (CorridorBands.planeFiber G p)<τ
  · simp [hs]
  · simp [hs]

theorem actual_active_band_cases {α : Type} {G : SideGraph α}
    {E : (α → ℝ) → Set Plane} {d : (α → ℝ) → Plane → ℝ}
    {ws c CP τ T U : ℝ} (hτ : 0<τ)
    (hShape : ∀ p,CertificateCellShape (CorridorBands.planeFiber G p) (E p) (d p) ws c CP τ T U)
    {p : α → ℝ} (hp : (CorridorBands.planeFiber G p).Nonempty) :
    p∈projectionDomain (actualShortFamily G τ) ∨
    (∃ a b : ℝ, ∃ Γ : ℝ → ℝ, ∃ k : ResidualIndex,
      a<b ∧ τ≤b-a ∧ CorridorBands.planeFiber G p=graphArc a b Γ ∧
      AnalyticOnNhd ℝ Γ (Ioo a b) ∧ OneDerivativeSign Γ (Ioo a b) ∧
      (∀ z∈Ioo a b,smallResidual (transverseResidual Γ (d p) z) k) ∧
      (k=.low ∨ ∃ pos,k=.high pos)) ∨
    (∃ W : ActualBandedCorridor (CorridorBands.planeFiber G p) (E p) (d p) ws c CP τ T U,
      τ≤W.b-W.a ∧ AnalyticOnNhd ℝ W.left (Ioo W.a W.b) ∧
      AnalyticOnNhd ℝ W.right (Ioo W.a W.b) ∧
      ((∃ pos,W.index=.small (.high pos)) ∨ W.index=.small .low ∨
        (∃ n pos,W.index=.large n (.high pos)) ∨
        (∃ n j,W.index=.large n j ∧ ∀ pos,j≠.high pos))) := by
  by_cases hshort : heightSpan (CorridorBands.planeFiber G p)<τ
  · exact Or.inl ((actual_short_branch_domain_iff hShape p).mpr ⟨hp,hshort⟩)
  right
  rcases hShape p with h0 | ⟨q,hq⟩ | ⟨z,l,r,hlr,hEq,hArc⟩ |
    ⟨a,b,Γ,k,hab,hEq,hΓ,hSign,hArc,hR⟩ | ⟨W,hl,hr⟩
  · exact (by simpa only [h0,Set.not_nonempty_empty] using hp : False).elim
  · exact (hshort (hq.symm ▸ singleton_short q hτ)).elim
  · exact (hshort (hEq.symm ▸ horizontal_arc_short hlr hτ)).elim
  · left
    have hH : τ≤b-a := by
      simpa only [hEq,heightSpan,graph_arc_heights,csSup_Ioo hab,csInf_Ioo hab] using not_lt.mp hshort
    refine ⟨a,b,Γ,k,hab,hH,hEq,hΓ,hSign,hR,?_⟩
    cases k with
    | low => exact Or.inl rfl
    | medium pos i =>
      obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hab
      exact (hR z hz).elim
    | high pos => exact Or.inr ⟨pos,rfl⟩
  · right
    have hab := W.geometry.hab
    have hH : τ≤W.b-W.a := by
      simpa only [W.represented,heightSpan,graph_corridor_heights W.geometry.sides_lt,
        csSup_Ioo hab,csInf_Ioo hab] using not_lt.mp hshort
    refine ⟨W,hH,hl,hr,?_⟩
    obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hab
    have h := W.exact_band z hz
    generalize he : W.index = k at h ⊢
    cases k with
    | small j =>
      cases j with
      | low => exact Or.inr (Or.inl rfl)
      | medium => exact h.2.elim
      | high pos => exact Or.inl ⟨pos,rfl⟩
    | large n j =>
      cases j with
      | low => exact Or.inr (Or.inr (Or.inr ⟨n,.low,rfl,by simp⟩))
      | medium s j => exact Or.inr (Or.inr (Or.inr ⟨n,.medium s j,rfl,by simp⟩))
      | high pos => exact Or.inr (Or.inr (Or.inl ⟨n,pos,rfl⟩))

end

end PaperI.CommonNullAssignment
