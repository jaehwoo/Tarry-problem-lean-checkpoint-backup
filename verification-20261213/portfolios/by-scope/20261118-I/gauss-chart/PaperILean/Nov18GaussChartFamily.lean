import PaperILean.Nov18GaussChartInput

noncomputable section
namespace PaperI.SurfaceAssembly

open Set MeasureTheory GaussVolume
open scoped ENNReal BigOperators
universe v

/-- Every original assigned Gauss piece with the specified area and aspect. -/
def GaussChartAssignment.areaAspectPhases {k : ℕ} {ι : Type v} {active : CoefficientSpace k→ι→Prop}
    (Y : GaussChartAssignment active) (source : Set (CoefficientSpace k)) (i : ι) (S K : ℝ) :
    Set (CoefficientSpace k) := {F∈source | ∃ p, Y.assign F i p ∧ (Y.data p).S F=S ∧ (Y.data p).K F=K}

theorem GaussChartInput.areaAspect_phases {k : ℕ} {ι : Type v} [Fintype ι] {P L W : ℝ}
    {C : GaussChartFormat k} {fixed : ι→Fin 6→ℝ} {X : GaussChartInput C ι P fixed}
    {Y : GaussChartAssignment X.active} (h : X.realizes Y) (hW : 1≤W) (hLW : W≤L)
    (source : Set (CoefficientSpace k)) (i : ι) :
    Y.areaAspectPhases source i (L*W) (L/W) = Y.phases source i L W := by
  ext F
  constructor
  · rintro ⟨hF,p,hp,hs,hk⟩
    obtain ⟨hw,hl⟩ := GaussChartInput.scales_of_assignment h hp
    let x := (Y.data p).L F
    let y := (Y.data p).W F
    change x*y=L*W at hs
    change x/y=L/W at hk
    have hx : 0<x := zero_lt_one.trans_le (hw.trans hl)
    have hy : 0<y := zero_lt_one.trans_le hw
    have hw' : 0<W := by linarith
    have hl' : 0<L := by linarith
    have hx2 : x^2=L^2 := calc
      x^2=(x*y)*(x/y) := by field_simp; ring
      _=(L*W)*(L/W) := by rw [hs,hk]
      _=L^2 := by field_simp; ring
    have he : x=L := by nlinarith [sq_nonneg (x-L)]
    rw [he] at hs
    exact ⟨p,hF,hp,he,mul_left_cancel₀ hl'.ne' hs⟩
  · rintro ⟨p,hF,hp,hl,hw⟩
    exact ⟨hF,p,hp,by simp only [GaussCommonPieceData.S,hl,hw],
      by simp only [GaussCommonPieceData.K,hl,hw]⟩

/-- Given a finite original Gauss chart and order roster, choose the thresholds
and construct all assignments before selecting the original label or scale.
The union is taken in original coefficient space and includes every piece. -/
theorem stopped_gauss_chart_family {k : ℕ} (hk : 10≤k)
    {γ : Type} [Fintype γ] (C : γ→GaussChartFormat k)
    (hBez : PublishedBivariateNonsingularBezout) (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedSemialgebraicCellDecomposition)
    (hCover : PublishedFiniteConnectedCover) (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality) (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) :
    ∃ defect loss : ℕ, ∀ (ι : Type v) [Fintype ι] {P : ℝ}, 2≤P → ∀ (fixed : ι→Fin 6→ℝ)
      (X : ∀ j, GaussChartInput (C j) ι P fixed), (∀ j,(X j).window.defectOut≤(P^defect)⁻¹) →
      ∃ Y : ∀ j, GaussChartAssignment (X j).active, (∀ j, (X j).realizes (Y j)) ∧
      ∀ (source : γ→Set (CoefficientSpace k)) (i : ι) (L W : ℝ), 1≤W → W≤L →
      (∀ j, ∀ F∈(Y j).areaAspectPhases (source j) i (L*W) (L/W), (X j).pointBounds F i) →
      volume (⋃ j,(Y j).areaAspectPhases (source j) i (L*W) (L/W)) ≤
        ENNReal.ofReal (P^loss*(L*W)^(-((chi k:ℝ)+4))) := by
  classical
  choose d c H using fun j =>
    stopped_gauss_chart.{v} hk (C j) hBez hDD hCAD hCell hCover hHardt hPlain hPath hQE hQuant hNash hPiece hMono
  let D := ∑ j,d j
  let N := ∑ j,c j
  obtain ⟨a,ha⟩ := uniform_constant_le_power (Fintype.card γ)
  refine ⟨D,a+N,?_⟩
  intro ι _ P hP fixed X hDef
  have hp : 0<P := by linarith
  have hp1 : 1≤P := by linarith
  have hd (j : γ) : d j≤D := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ j)
  have hc (j : γ) : c j≤N := Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ j)
  choose Y hR hY using fun j => H j ι hP fixed (X j)
    ((hDef j).trans (inv_anti₀ (pow_pos hp _) (pow_le_pow_right₀ hp1 (hd j))))
  refine ⟨Y,hR,?_⟩
  intro source i L W hW hLW hBounds
  let A (j : γ) := (Y j).areaAspectPhases (source j) i (L*W) (L/W)
  let B := (L*W)^(-((chi k:ℝ)+4))
  have h0 : 0≤B := Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _
  have hVol (j : γ) : volume (A j) ≤ ENNReal.ofReal (P^N*B) := by
    have he := GaussChartInput.areaAspect_phases (hR j) hW hLW (source j) i
    have h := hY j (source j) i L W hW hLW (fun F hF => hBounds j F (he.symm ▸ hF))
    rw [←he] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 (hc j)) h0))
  calc
    volume (⋃ j,A j) ≤ ∑ j,volume (A j) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : γ,ENNReal.ofReal (P^N*B) := Finset.sum_le_sum (fun j _ => hVol j)
    _ = ENNReal.ofReal ((Fintype.card γ:ℝ)*(P^N*B)) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (P^(a+N)*B) := by
      rw [pow_add,mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (ha P hP) (mul_nonneg (pow_nonneg hp.le _) h0))

end PaperI.SurfaceAssembly
