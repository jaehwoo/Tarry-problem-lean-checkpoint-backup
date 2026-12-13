import PaperILean.OriginalWideRibbonActualAssembly

/-! Paper I I2519–2526 in the ordinary base-parent chart. -/

noncomputable section
namespace PaperI.WideRibbon
open Set Filter MeasureTheory OrderMIncidence OrderMSlice
open StrongAtlas StrongAtlasActualConstantColumn NullSlice ParentLift
open scoped ENNReal Topology

theorem base_wide_ribbon_volume {k : ℕ} (hk : 10≤k)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) (se wp pp sp ap hp : ℕ) :
    ∃ C : ℕ, ∀ {P w H : ℝ}, 2≤P → 1≤H → H≤w →
      ∀ (G : WideGeometricIncidence k 2 (by decide) (by omega) P w H se wp pp sp ap hp),
      volume G.phases≤ENNReal.ofReal (P^C*w^(-transverseExponent k 2)*H^(-longitudinalExponent k 2)) := by
  let hm : 2≤2 := le_rfl
  let hKK : 2+2≤k := by omega
  let hk' : 2+1≤k := by omega
  let hmK : 2≤k/2 := by omega
  let hD7 : 7≤k := by omega
  let hD : 6≤k := by omega
  have hD_eq : derivativeDegree k 2=k := by unfold derivativeDegree; omega
  obtain ⟨ge,hGraph⟩ := uniform_graph_width_cutoff (k:=k) (m:=2) (D:=k) pp
    (fun i j hij => baseParent_originalGraph_rowBound k i j (by omega))
  obtain ⟨be,hBoxCoef⟩ := wide_box_cutoff (k:=k) (D:=dimension k-4) wp ge
  obtain ⟨sse,hSeedCount⟩ := uniform_wide_seed_constant k se
  obtain ⟨te,q,hChoose⟩ := uniform_wide_tag_slopes k hD7 se sp
  obtain ⟨N,hN⟩ := base_native_atlas_fibers hD hKK hCells hHardt hQE
  obtain ⟨fe,hFe⟩ := uniform_constant_le_power (N:ℝ)
  let d := q+pp*((k-2)^2+2)
  refine ⟨be+(wideFactorialCost k 2+4*pp+hp+fe+4*pp+d)+ap+(sse+te),?_⟩
  intro P w H hP hH hWH G
  have h₀ : 0<P := by linarith
  have hH₀ : 0<H := by linarith
  have hw₀ : 0<w := hH₀.trans_le hWH
  let K := max (P^ge) ((2:ℝ)^(2*k)*P^wp +
    CollarNet.partitionBound (2*k)*((2:ℝ)^(2*k)*P^wp)*(4:ℝ)^(2*k))
  obtain ⟨hK,hKbox⟩ := hBoxCoef P hP
  obtain ⟨S,hS,hScard,hSlope⟩ := hChoose P hP
  let ι := ↥(seedGrid k (P^se) 1 H) × ↥S
  let A (i : ι) := baseWideNativeAtlas hD w H i.1.val i.2.val
  let T := G.tagContext K d N h₀ hH₀
  have hCard : (Fintype.card ι:ℝ)≤P^(sse+te)*H^(2*(k:ℝ)-1) :=
    wide_seed_slope_card (by omega) (by positivity) (by norm_num) hH (hSeedCount P hP) S hScard
  have hBox (i : ι) : volume ((A i).box T hD) ≤ ENNReal.ofReal
      (P^be*(scalarWidthProduct k 2 w H*curvatureWidthProduct (derivativeDegree k 2) w H)) := by
    rw [hD_eq]
    have hb := baseWideOutputBox_volume hk' hD (K:=K) (w:=w) (H:=H) hK hw₀.le hH₀.le
    have hW : 0≤scalarWidthProduct k 2 w H*curvatureWidthProduct k w H := by
      rw [scalar_width_product_exact (k:=k) hm (by omega) hw₀ hH₀,curvature_width_product_exact hD hw₀ hH₀]
      positivity
    have hb' := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKbox hW)
    dsimp only at hb
    rw [card_freeIndex] at hb
    exact hb.le.trans hb'
  have hFib (i : ι) y :
      ((zeroNormal (rowIndex .null hm hk') '' (A i).domain T hD) ∩ (A i).raw ⁻¹' {y}).encard≤N :=
    hN T i.1.val i.2.val y
  refine actual_wide_assembly hk hm hmK hKK hP hH hWH se wp pp sp ap hp G K d N be (sse+te) fe h₀ hH₀
    hD A (hFe P hP) hCard hBox hFib ?_
  intro x hx
  obtain ⟨g,c₀,Γ,hx₀,hrows,hCan,hWin,hPoint⟩ := G.physical_endpoints x hx
  let F := originalUpperCoefficientPullback x.1 g
  let c := originalGaussGraphPullback g c₀
  let old := centeredSeed Γ g
  let u := (splitCoefficients (rowIndex .null hm hk') F).1
  have hU : zeroNormal _ u=F := zeroNormal_split_of_rows _ F hrows
  have hGraphWidth := hGraph P hP F c hPoint.Bnorm hPoint.κlower hPoint.cCenter hPoint.cFlat hPoint.root
  obtain ⟨a,ha,hBound,hSampled⟩ := rounded_native_sampled_widths (D:=k) (by omega) F c hPoint.cSmooth
    old hP hw₀ hH se wp ge hPoint.prepared (fun i j _ hij => hGraphWidth i j hij)
  obtain ⟨t,ht,hQuad⟩ := hSlope w H (wideGraphR c) (wideGraphB c) (rounded 1 w H a (.inl ()))
    hWH hH hPoint.slopeUpper hPoint.slopeLower hBound
  have hW := hSampled t (hS t ht)
  have hh : u∈(baseWideNativeAtlas hD w H a t).domain T hD :=
    base_wide_tag_mem hD hm hk' hKK T u c old se wp pp sp q hP hH hw₀ hK le_rfl le_rfl
      (by change P^(-(d:ℝ))*H^(-(determinantLoss (derivativeDegree k 2):ℝ))≤_; rw [hD_eq]; exact le_rfl)
      a t (hU.symm ▸ hPoint) (hU.symm ▸ hW) hQuad
  exact ⟨g,hx₀,hrows,hCan,hWin,(⟨a,ha⟩,⟨t,ht⟩),hh⟩

end PaperI.WideRibbon
