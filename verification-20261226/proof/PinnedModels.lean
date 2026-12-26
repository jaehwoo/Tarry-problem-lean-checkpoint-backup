import ThinGaussModels

/-! I922–924. Use the prescribed model at every index. Even when several
models share the same anchor, the carrier used for the buffer has the
gamma of that very model. No distinctness condition is imposed. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set Metric BoundedCharacteristic
open scoped Classical

variable {J K ι : Type} [TopologicalSpace K] [DiscreteTopology K]
  {k n : ℕ} {F : CoefficientSpace k}
  {q : PhysicalSpace} {Q : PositiveFrame} {W : CoreOuterThresholds}
  {H M δ Ca Cp τ a U V Y : ℝ} {g : ι → Frame}

theorem model_family_pinned (L : Horizontal J K) (A : ι → CoreModelDatum k)
    (hn : 1 ≤ n) (hH : 1 ≤ H) (hM : 0 ≤ M)
    (hreg : ∀ f, CoreOuterFrame F n q Q W H f → f ∈ L.regular)
    (hbox : ∀ i, ∃ (e : Fin 3 → ℝ) (b d : OriginalComplexNullParameters → ℂ),
        CoreOriginalInnerAt (A i) F n H δ (g i) ∧
        OriginalModelBoxResult (originalUpperCoefficientPullback F (g i)) (A i).phase n 2
          (A i).r (A i).B (A i).gamma H (1+M) δ Ca Cp τ
          (originalModelBoxPhysicalCenter q Q (g i)) (originalModelBoxPhysicalFrame Q (g i)) e a b d ∧
        ∀ p, originalFrameModelParameters (A i).gamma (g i) p ∈ ball 0 (20*(1+M)) →
          let z := originalFrameModelChart (g i) (A i).r (A i).B (A i).gamma b d p
          CoreOuterFrame F n q Q W H z ∧ |z 3-g i 3| ≤ U ∧
            originalFrameRateControl (g i) (A i).gamma d p V Y) :
    ∃ Z : ι → Box L (20*(1+M)), Buffered F n q Q W H M δ Ca Cp τ a U V Y g Z ∧
      ∀ i, (Z i).gamma = (A i).gamma := by
  have point (i : ι) : ∃ X : Box L (20*(1+M)), X.anchor = g i ∧ X.gamma = (A i).gamma ∧ |X.gamma| ≤ H ∧
      X.localSlope ∧ Retained F n q Q W H M δ Ca Cp τ a U V Y (g i) X := by
    obtain ⟨e,b,d,hi,hx,ho⟩ := hbox i
    obtain ⟨X,ha,hγ,he,hs⟩ :=
      model_box L hn hH hM hi.1 hi.2.1 hx (fun p hp => hreg _ (ho p hp).1)
    refine ⟨X,ha,hγ,?_,hs,A i,e,b,d,hi,hx,hγ,he,?_⟩
    · rw [hγ]
      exact hi.2.1.2.2.2.1
    intro p hp
    change p ∈ carrier X.anchor X.gamma (20*(1+M)) at hp
    rw [ha,hγ] at hp
    rw [he]
    exact ho p hp
  choose Z ha hfixed hγ hs hm using point
  have hR : 0 < 20*(1+M) := by linarith
  have ho (i : ι) : ∀ p ∈ (Z i).domain, CoreOuterFrame F n q Q W H ((Z i).sectionAt p) := by
    obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := hm i
    exact fun p hp => (hh p hp).1
  have hT (i : ι) : |(Z i).anchor 3| ≤ max W.slope 0 := by
    have hw := ho i _ (center_mem _ _ hR)
    rw [(Z i).centered] at hw
    exact hw.2.1.trans (le_max_left _ _)
  refine ⟨Z,⟨ha,hm,?_,outer_open Z,?_,?_,?_⟩,hfixed⟩
  · intro i
    rw [← ha i]
    exact center_buffer Z _ hM (by linarith) (i:=i) rfl (hs i)
  · rintro c p ⟨i,hi,hp⟩
    rw [on_box Z c hi hp]
    exact ho i p hp
  · exact fun c => closure_buffer Z c hM (by linarith) (le_max_right _ _)
      (zero_le_one.trans hH) hT hγ hs
  · intro i
    rw [← ha i]
    exact ⟨⟨i,rfl,rfl⟩,fun _ hp => ⟨i,rfl,hp⟩,glued_center Z _ hR (i:=i) rfl⟩

#print axioms model_family_pinned
end PaperI.FullParentCore.Planar
