import Lemma43

/-! I1375–1385 and II734, II5160. Use the exact corrected point of the
saved allocation. The velocity is evaluated on its assigned sheet, at
the same coordinate as this point. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.RegularOriginalReadout
open scoped Matrix
namespace PaperII.CurveSection

private theorem sampled_stop {k r B m e : ℕ} {K M U : ℝ} {b : Five k}
    (F : Family b K M r B U) (i : F.Target) (x : Input k) (j : Fin 6)
    (h : Fin ((F.A i).F j).C.count) (t : Fin (((F.A i).T j h).n + 1))
    (u : Gp) (p w : ℝ) (hc : Sampled F i x.1 x.2 j h t e m u p w) :
    AugmentedTranslationStopped (2*K) (augmentedPullback (current x) u) := by
  let s := originalUpperAffineComp x.2 u j
  have hgap := hc.2.2.2.2.1.gap hc.2.2.1
  have hi := (sheet_inside (b:=b) (K:=K) (M:=M) (F.A i) j h t x.1 s hgap).1
  have he : originalUpperAffineComp x.2 u = sheetPath (b:=b) (K:=K) (M:=M)
      (F.A i) j h x.1 s := by
    refine hc.2.1.trans ?_
    have hdom := (((F.A i).T j h).range t ((F.A i).F j).hM x.1).2.2 s hgap
    exact Set.indicator_of_mem hdom (((F.A i).F j).C.sectionMap h)
  rw [GlobalChart.current,augmentedPullback_comp,he]
  exact hi

theorem slot_witness {k r B m e : ℕ} {K L M U R : ℝ}
    {F : ∀ b : Five k, Family b K M r B U} {A : Universal F L}
    {C : Five k → ℝ} (hprep : AllSamples A m) (hK : 1 ≤ K) (hr : 1 ≤ r)
    (hb : ComparisonBound k r K U C R)
    (S : AugmentedState k) (g : Gp) (z : Piece F)
    (hz : input S g ∈ Allocation.receive A z) (he : level z = some e) :
    ∃ u : Gp, ‖u‖ ≤ 1 ∧
      let Y := augmentedPullback S (originalUpperAffineComp g u)
      AugmentedTranslationStopped (2*K) Y ∧
        ∃ v : Fin 6 → ℝ, (∃ i, v i = 1) ∧
          coordinateL2Norm (augmentedOrbitMatrix k Y *ᵥ v) ≤ R / 2^e := by
  have hp := (hprep z (input S g) hz e he).1
  rcases z with ⟨b|b,l⟩
  · exact False.elim hp
  · change (F b).Labels at l
    change GlobalChart.Prepared (F b) l.fst (input S g).1 g l.snd e m at hp
    obtain ⟨t,_,_,u,p,w,_,_,_,hc⟩ := hp
    have hs := sampled_stop (F b) l.fst (input S g) l.snd.1.fst l.snd.1.snd.fst t u p w hc
    have hv := slot_anchor (F b) l.fst (input S g) l.snd.1.fst l.snd.1.snd.fst t e u p w hc hK hr hb
    have hy : augmentedPullback S (originalUpperAffineComp g u) =
        augmentedPullback (current (input S g)) u := by
      rw [← augmentedPullback_comp]
      simp only [current,input,GlobalChart.state,LinearEquiv.symm_apply_apply]
    refine ⟨u,hc.1.trans (by norm_num),?_⟩
    dsimp only
    rw [hy]
    exact ⟨hs,_,⟨b.1.index,hv.1⟩,hv.2⟩

#print axioms slot_witness
end PaperII.CurveSection
