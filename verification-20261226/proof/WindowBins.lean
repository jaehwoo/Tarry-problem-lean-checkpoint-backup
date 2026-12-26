import ThinTheorem

/-! I3001–3018. Use all stopped representatives on the entire coefficient
space as a measurable majorant. The bin equivalence retains duplicate frames.
The strict fifth branch is empty at and above the thinness threshold. -/
noncomputable section
open Set MeasureTheory RegularIntervalPreparation
open scoped Classical
namespace PaperI.Incidence
open SharpPath GlobalChart OriginalNets RegularMargin RegularSectionDifferential
open MainAssemblyDecember OriginalMomentAssembly IncSurf SurfaceAssembly GaussVolume

variable {κ : Type} {d : Fin 3 → ℝ} {P : ℝ}
    {k B N a z h w defect : ℕ} {ν γ : Type} [Fintype ν] [Fintype γ]
    {hQE : PublishedRealSemialgebraicity}
    {NF : ν → NullChartFormat k} {GF : γ → GaussChartFormat k}

theorem stopped_event (q : κ → Alphabet (d 0) 2) (g : κ → Gp) (j : κ) :
    MeasurableSet {F : CoefficientSpace k | AugmentedTranslationStopped P (stateAt q g F j)} := by
  have he : (fun F : CoefficientSpace k => stateAt q g F j) =
      current ∘ (fun F => IncReg.point q (diagonal (d 0) 2) g F j) := by
    funext F
    simp only [stateAt,Function.comp_apply,IncReg.point,input,current,state,
      LinearEquiv.symm_apply_apply]
  letI : MeasurableSpace (AugmentedState k) := borel _
  letI : BorelSpace (AugmentedState k) := ⟨rfl⟩
  have hm : Measurable (fun F : CoefficientSpace k => stateAt q g F j) := by
    rw [he]
    exact (current_continuous k).measurable.comp (IncReg.point_measurable _ _ _ _)
  exact hm (isClosed_augmentedTranslationStopped k P).measurableSet

theorem GenuineShape.thin {ℓ : Fin 3 → ℝ} {g : Gp} (hs : GenuineShape ℓ d g)
    (F : CoefficientSpace k) {u : ℝ}
    (h5 : augmentedOrbitSingularValues k
      (augmentedPullback (FollowLabel.diagonalState ℓ F) g) 4 < u) :
    d 0 < 8 * u := by
  obtain ⟨C,f,he,hf,h01,h12,hd⟩ := hs
  let S := augmentedPullback (FollowLabel.diagonalState ℓ F) g
  have hm : S.2.2 = C.val := he
  have hσ := physical_singular_lower S (hasFrameSingularValues_pos _ _ hf 0).le
    (by rw [hm]; exact physical_lower hf h01 h12) 4
  have hu := hσ.trans_lt h5
  linarith only [hu,(hd 0).1]

def FixedCharts (k a t : ℕ) : Prop :=
  ∀ (P : ℝ) (d : Fin 3 → ℝ) (Λ : ℝ), 2 ≤ P → (∀ i, 0 < d i) → (∀ i, d i ≤ 1) → 0 ≤ Λ →
    ∀ {κ : Type} [Fintype κ] (q : κ → Alphabet (d 0) 2) (g : κ → Gp),
      (∀ j, GenuineShape (diagonal (d 0) 2 (q j)) d (g j)) →
      BinPacking q g Finset.univ Λ 24 →
      ChartInput a t P Λ q g
        (fun (F : CoefficientSpace k) j => AugmentedTranslationStopped P (stateAt q g F j)) univ

theorem fixed_bins (hj : JointReady NF GF hQE defect z h w)
    (hb : BinInputs B N a NF GF hQE defect) (he : Entry k B N a) :
    FixedCharts k a (thinPower (Fintype.card ν + Fintype.card γ) z h w) := by
  intro P d Λ hp hd hd1 hΛ α _ q g hshape hpack
  by_cases hthin : d 0 < 8 * (P^a)⁻¹
  · refine PointwiseInput.charts (hd 0) (hd1 0) (stopped_event (d:=d) q g) MeasurableSet.univ ?_
    refine thin_pointwise a _ z h w hp (hd 0) (hd1 0) hΛ hpack ?_
    intro b _ labels e fixed hfix hpg hpn
    have hspec : ∀ i : ↥labels, GenuineShape (diagonal (d 0) 2 b) d (fixed i.val) := by
      intro i
      have hi := hfix (e.symm i)
      rw [Equiv.apply_symm_apply] at hi
      have ht := hshape (e.symm i).val
      rw [(e.symm i).property] at ht
      rw [hi]
      exact ht
    obtain ⟨_,_,hl,hi⟩ := ThinSource.historic (hd 0) (hd1 0) b
    have H : BinDomain d (diagonal (d 0) 2 b) labels P Λ fixed :=
      ⟨hp,hΛ,hd,hd1,hl,hi,hspec,hpg,hpn⟩
    obtain ⟨I,V,Y,hn,cover⟩ := hj labels hp (hd 0) fixed _ (hb _ _ _ _ _ _ H hthin)
    refine ⟨I,V,Y,hn,?_⟩
    intro F i hw
    apply cover F i
    exact binNeed_of_wanted (hd 0) (hd1 0)
      (sel:=fun (F : CoefficientSpace k) j => AugmentedTranslationStopped P (stateAt q g F j))
      (U:=univ) (fun _ _ _ h => h) (fun _ _ _ h => he P hp _ h)
      b labels e fixed hfix F i hw
  · refine empty_surface hp (hd 0) (hd1 0) ?_
    intro F _ j _
    exact le_of_not_gt (fun h5 => hthin ((hshape j).thin F h5))

#print axioms fixed_bins
end PaperI.Incidence
