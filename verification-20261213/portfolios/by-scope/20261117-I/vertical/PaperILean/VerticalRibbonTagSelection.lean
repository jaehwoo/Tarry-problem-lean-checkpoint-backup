import PaperILean.VerticalRibbonRoundedReadouts
import PaperILean.VerticalRibbonChartDeterminant
import PaperILean.VerticalRibbonTagCutoff

noncomputable section
namespace PaperI.VerticalRibbon

open WideRibbon CollarNet StrongAtlas StrongAtlasActualConstantColumn ParentLift
open DeterminantChartDichotomy

theorem select_vertical_fixed_tag {k m D : ℕ} (hD : 6≤D) (hDk : D≤k) (hJ : k≤2*D) (hDeg : D=k-m+2)
    {P W L M K : ℝ} (wp pp sp q : ℕ) (hP : 0<P) (hW : 0<W) (hL : 1≤L) (hWL : W≤L)
    (hK : (2:ℝ)^(2*k)*P^wp + partitionBound (2*k)*((2:ℝ)^(2*k)*P^wp)*(4:ℝ)^(2*k)≤K)
    (hChart : ∀ B r e : ℝ, (P^sp)⁻¹≤|B| → |r/2|≤P^sp →
      let A := longA B r e
      let b := longMixed B r e
      let C := longC r
      (P^q)⁻¹≤|quadraticDet D hD false A b C| ∨
        (P^q)⁻¹*(1+|e|)^(tD D)≤|quadraticDet D hD true A b C|)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (old : ℝ → ℝ)
    (h : VerticalEndpointData m F c old P W L M wp pp sp) :
    ∃ w : Bool, ∃ a ∈ WideRibbon.seedGrid (if w then 2*D else k) M 1 L,
      let e := rounded 1 W L a (.inl ())
      let A := longA (wideGraphB c) (wideGraphR c) e
      let b := longMixed (wideGraphB c) (wideGraphR c) e
      let C := longC (wideGraphR c)
      VerticalRoundedReadouts (if w then 2*D else k) F c (fixedWideSeedPolynomial 1 W L a 0) W L K ∧
        (P^q)⁻¹ * verticalDetGain w (tD D) e ≤ |quadraticDet D hD w A b C| := by
  obtain ⟨a,ha,hRead⟩ := original_vertical_rounded_readouts (J:=2*D) (by omega) (by omega) (by rw [← hDeg])
    pp wp sp hP hW hL hWL hK F c old h
  let e := rounded 1 W L a (.inl ())
  have hTop : |wideGraphR c/2|≤P^sp := by
    have hh := h.slopeUpper
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    nlinarith only [hh,abs_nonneg (wideGraphR c),abs_nonneg (wideGraphB c)]
  rcases hChart (wideGraphB c) (wideGraphR c) e h.slopeLower hTop with hg | hw
  · refine ⟨false, truncateSeedTag hJ a, truncateSeedTag_mem hJ ha,?_⟩
    refine ⟨truncate_vertical_rounded_readouts hJ a h.cSmooth h.prepared.curvature_smooth hRead,?_⟩
    simpa only [verticalDetGain,Bool.false_eq_true,if_false,mul_one] using hg
  · exact ⟨true,a,ha,hRead,hw⟩

end PaperI.VerticalRibbon
