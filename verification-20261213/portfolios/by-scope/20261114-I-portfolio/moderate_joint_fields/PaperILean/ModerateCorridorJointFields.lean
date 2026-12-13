import PaperILean.ModerateCorridorAssembly
import PaperILean.ModerateCorridorRegimes
import PaperILean.GoodStripJetGraphs

/-! Joint preparation of the original seed and the additional I932 lists. -/
noncomputable section
open Set Filter MeasureTheory FirstOrder
open scoped ContDiff ENNReal Topology
namespace PaperI.ModerateCorridor
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.Preparation PaperI.GoodStrips
open PaperII.EndpointRangesWhole
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The actual seed and prescribed ribbon-coordinate scalars retain their
bounds on one physical good set. The scalar jets are derived from their
fixed-format graphs on the selected regular rectangles. -/
theorem prepare_cell_seed_with_scalar_list
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions) {α ι : Type} [Finite α] [Fintype ι]
    (N : ℕ) (L R : SideGraph α)
    (hL : (univ : Set ℝ).Definable Language.ring L)
    (hR : (univ : Set ℝ).Definable Language.ring R)
    (F : ι → Set ((α ⊕ Fin 3) → ℝ)) (hF : ∀ i, (univ : Set ℝ).Definable Language.ring (F i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P τ₀ a b w h cP T : ℝ} {scalePow ratePow widthPow : ℕ}
      {l r : ℝ → ℝ} {A E : Set Plane} {d : Plane → ℝ},
      CellData P τ₀ a b w h cP T scalePow ratePow widthPow l r A E d →
      ∀ p : α → ℝ, SideReadout L p l a b → SideReadout R p r a b →
      ∀ (f : ι → Plane → ℝ) (B : ι → ℝ),
      (∀ i, 0 ≤ B i) →
      (∀ i, RealizesOn (F i) p (f i) (ribbonParams a b (cP*w))) →
      (∀ u v, Ioo u v ⊆ Ioo a b → AnalyticOnNhd ℝ (corridorMid l r) (Ioo u v) →
        ∀ i, ContDiffOn ℝ ∞ (f i) (ribbonParams u v (cP*w))) →
      (∀ i, ∀ q ∈ ribbonParams a b (cP*w), |f i q| ≤ B i) →
      ∃ G : Set Plane, MeasurableSet G ∧ G ⊆ ribbonParams a b (cP*w) ∧
        MeasurableSet (point (corridorMid l r) '' G) ∧
        ENNReal.ofReal (cP*w*(b-a)) ≤ volume (point (corridorMid l r) '' G) ∧
        (∀ q ∈ G, ∀ i x y, x+y ≤ N → |mixedJet (f i) x y q| ≤ C*B i/((b-a)^x*(2*(cP*w))^y)) ∧
        (w ≤ b-a → ∀ q ∈ G,
          (∀ j : ℕ, 2 ≤ j → j ≤ N+1 →
            |iteratedDeriv j (corridorMid l r) q.1| ≤ 15*C*P^ratePow*(b-a)^(3-(j : ℤ))) ∧
          |deriv (corridorMid l r) q.1-d (point (corridorMid l r) q)| ≤ 3*P^ratePow*(b-a)) ∧
        (b-a ≤ w → ∀ q ∈ G,
          (∀ j : ℕ, 2 ≤ j → j ≤ N+1 →
            |iteratedDeriv j (corridorMid l r) q.1| ≤ C*wideSeedBound (P^ratePow) w (b-a)*(b-a)^(1-(j : ℤ))) ∧
          |deriv (corridorMid l r) q.1-d (point (corridorMid l r) q)| ≤ 3*P^ratePow*w) := by
  obtain ⟨K,hK⟩ := capped_cell_subdivision hCell hHardt hQE hNash hPiece L R hL hR
  let J : PositiveJetIndex ι N → Set ((α ⊕ Fin 3) → ℝ) :=
    fun k => mixedJetGraph (F k.val.1) k.val.2.1.val k.val.2.2.val
  obtain ⟨C,hC,hP⟩ := prepare_actual_seed_and_fields hDD hCell hHardt hQE N K (cellCurveGraphs L R 2)
    (cellCurveGraphs_definable hL hR 2) J (fun k => mixedJetGraph_definable (hF k.val.1) _ _)
  refine ⟨C,hC,?_⟩
  intro P τ₀ a b w h cP T scalePow ratePow widthPow l r A E d X p hGl hGr f B hB hGraph hSmooth hAmp
  obtain ⟨hw,hH,hh,hhw⟩ := X.unit_scales
  have hab : a < b := by linarith
  obtain ⟨S⟩ := hK p hab X.left_cont X.right_cont X.sides_bounded X.halfwidth hGl hGr
  let Γ := corridorMid l r
  let s := (a+b)/2
  let p₀ : Plane := (Γ s,s)
  have hs : s ∈ Ioo a b := ⟨by dsimp [s]; linarith,by dsimp [s]; linarith⟩
  have hp₀ : p₀ ∈ graphCorridor a b l r := by
    have hsides := (X.halfwidth s hs).1
    dsimp [corridorWidth] at hsides
    exact ⟨hs,show Γ s ∈ Ioo (l s) (r s) by dsimp [Γ,corridorMid]; exact ⟨by linarith,by linarith⟩⟩
  have hCP : cP ≤ 1 := X.ribbon_width_upper.trans (by norm_num)
  have hRpos : 0 < cP*w := mul_pos X.ribbon_width_pos (by linarith)
  have hRw : cP*w ≤ w := by nlinarith only [mul_le_mul_of_nonneg_right hCP (show 0 ≤ w by linarith)]
  have hpow : 1 ≤ P^ratePow := one_le_pow₀ (by linarith [X.P_lower])
  let D := 5*P^ratePow*(w+(1+h)*(b-a))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hSlope := (anchored_ranges hw hH hpow hh hRw X.halfwidth X.slope_diff X.horiz_rate
    X.null_rate X.center_diff X.residual hp₀).1
  have hEq := S.midpoint_eq.iteratedDeriv_of_isOpen isOpen_Ioo
  have hDer : EqOn (deriv (corridorMid S.left S.right)) (deriv Γ) (Ioo a b) := by
    simpa only [iteratedDeriv_one] using hEq 1
  have hSm (j : ℕ) (hj : j < S.subdivision.n) : ∀ i, ContDiffOn ℝ ∞ (f i)
      (ribbonParams (S.subdivision.cut j) (S.subdivision.cut (j+1)) (cP*w)) := by
    have hInterval := S.subdivision.interval_subset hj
    have ha' : AnalyticOnNhd ℝ (corridorMid S.left S.right)
        (Ioo (S.subdivision.cut j) (S.subdivision.cut (j+1))) :=
      ((S.subdivision.left_analytic j hj).add (S.subdivision.right_analytic j hj)).div analyticOnNhd_const
        (fun _ _ => by norm_num)
    apply hSmooth _ _ hInterval
    intro z hz
    have he : corridorMid S.left S.right =ᶠ[𝓝 z] Γ :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds (hInterval hz)) (fun _ ht => S.midpoint_eq ht)
    exact (ha' z hz).congr he
  obtain ⟨G,hGm,hGsub,hGa,hGp⟩ := hP S.subdivision hab hRpos p f B (d p₀) D hB hD
    (fun t ht y => by simpa only [S.midpoint_eq ht] using cellCurveGraphs_readout hGl hGr 2 t ht y)
    (fun t ht => by simpa only [hDer ht] using hSlope t ht) hSm hAmp
    (by
      intro j hj k q hq y
      apply mixedJetGraph_realizesOn (isOpen_Ioo.prod isOpen_Ioo)
        (fun t ht => hGraph k.val.1 t ⟨S.subdivision.interval_subset hj ht.1,ht.2⟩) _ _ q hq y)
  have hJets : ∀ q ∈ G, ∀ j : ℕ, 2 ≤ j → j ≤ N+1 →
      |iteratedDeriv j Γ q.1| ≤ C*D/(b-a)^(j-1) := by
    intro q hq j hj hjN
    rw [← hEq j (hGsub hq).1]
    exact (hGp q hq).1 j hj hjN
  have hArea := ribbon_image_area X.midpoint_cont hGm hGsub
  obtain ⟨_,_,hTall,hWide⟩ := actual_jet_regimes (c := d) (ι := Empty)
    (indices := ∅) (center := fun i => nomatch i) (fixed := fun i => nomatch i)
    hw hH hpow hh hhw X.ribbon_width_pos hCP (by linarith) X.halfwidth X.slope_diff X.horiz_rate
    X.null_rate X.center_diff X.residual (fun i => nomatch i) (fun i => nomatch i) hGsub hJets
  exact ⟨G,hGm,hGsub,hArea.1,hArea.2.symm ▸ hGa,fun q hq => (hGp q hq).2,
    fun ht => (hTall ht).1,fun ht => (hWide ht).1⟩

end PaperI.ModerateCorridor
