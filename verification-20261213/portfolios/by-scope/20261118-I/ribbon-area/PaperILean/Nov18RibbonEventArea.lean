import PaperILean.Nov18WideBinCover
import PaperILean.Nov18VerticalBinCover
import PaperILean.Nov18SurfaceDyadicPool

noncomputable section
namespace PaperI.CommonTail
open Set MeasureTheory WideRibbon VerticalRibbon CommonNullAssignment SurfaceAssembly SurfaceExponentMargins
open scoped ENNReal

/-- Fixed assigned frame, area and geometric aspect, before choosing any raw
coordinate regime or dyadic bins. -/
def ribbonNormalizedEvent {ι : Type} [DecidableEq ι] {k : ℕ}
    (m e rt cp fs fd u pp sp : ℕ) (anchor : Fin 6→ℝ) (label : ι)
    (P S K : ℝ) (W : Set (CoefficientSpace k)) : Set (CoefficientSpace k) :=
  wideNormalizedEvent m e rt cp fs fd u pp sp anchor label P S K W ∪
    verticalNormalizedEvent m e rt cp fs fd u pp sp anchor label P S K W

theorem OriginalRibbonPhase.mem_ribbonNormalizedEvent {ι : Type} [DecidableEq ι]
    {k m e rt cp fs fd u pp sp : ℕ} {F : CoefficientSpace k} {anchor : Fin 6→ℝ} {P : ℝ}
    (X : OriginalRibbonPhase (ι:=ι) m F anchor P e rt cp fs fd u pp sp)
    {W : Set (CoefficientSpace k)} (hW : originalUpperCoefficientPullback F anchor∈W) :
    originalUpperCoefficientPullback F anchor∈ribbonNormalizedEvent m e rt cp fs fd u pp sp
      anchor X.index P X.Q.scale.S X.Q.scale.K W := by
  rcases lt_or_ge X.height X.width with h|h
  · exact Or.inl ⟨hW,F,X,rfl,rfl,rfl,rfl,h⟩
  · exact Or.inr ⟨hW,F,X,rfl,rfl,rfl,rfl,h⟩

/-- All raw widths, heights and coordinate aspects of the actual original
ribbon witnesses at the same assigned scales. Both nominal regimes can
occur on a diagonal bin. -/
theorem ribbon_fixed_label_area {ι : Type} [DecidableEq ι] {k : ℕ} (hk : 10≤k)
    (hCells : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hCompatible : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hQuantQE : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (e rt cp fs fd u pp sp ws wd wp : ℕ) :
    ∃ C : ℕ, ∀ (m : ℕ), 2≤m → m≤k/2 → ∀ {P S K : ℝ}, 2≤P → 1≤S →
      ∀ (anchor : Fin 6 → ℝ) (label : ι) (W : Set (CoefficientSpace k))
        (A : Finset (MvPolynomial (MonomialIndex k) ℝ)),
      MeasurableSet W → A.card≤ws → (∀ q∈A,q.totalDegree≤wd) → PolynomialSignDetermined A W →
      (∀ F∈W, coefficientEuclideanNorm F≤P^(wp:ℝ)) →
      (∀ F∈W, P^(-(wp:ℝ))≤originalHaarPhysicalLeastSingularValue .H0 F) →
      volume (ribbonNormalizedEvent m e rt cp fs fd u pp sp anchor label P S K W) ≤
        ENNReal.ofReal (P^C*S^(-((chi k:ℝ)+4))) := by
  obtain ⟨cw,hW⟩ := wide_original_bin_volume (ι:=ι) hk hCells hPath hHardt hCompatible hQE hQuantQE hNash hPiece
    e rt cp fs fd u pp sp ws wd wp
  obtain ⟨cv,hV⟩ := vertical_original_bin_volume (ι:=ι) hk hCells hPath hHardt hCompatible hQE hQuantQE hNash hPiece
    e rt cp fs fd u pp sp ws wd wp
  let loss := max cw cv
  refine ⟨(loss+2)+2*(chi k+6)+5,?_⟩
  intro m hm hmk P S K hP hS anchor label W A hmw hcard hdeg hfmt hnorm hpiv
  let Bw i j := if j ≤ i then wideNormalizedBin m e rt cp fs fd u pp sp anchor label P S K
    ((2:ℝ)^i) ((2:ℝ)^j) W else ∅
  let Bv i j := if i ≤ j then verticalNormalizedBin m e rt cp fs fd u pp sp anchor label P S K
    ((2:ℝ)^i) ((2:ℝ)^j) W else ∅
  let B (i j : ℕ) := Bw i j ∪ Bv i j
  have hp : 1≤P := by linarith
  have hp0 : 0≤P := by linarith
  apply dyadic_area_union volume _ B (chi k) (loss+2) hP hS
  · intro J hJ
    rcases hJ with h|h
    · obtain ⟨i,j,ht,hl,hu,hx⟩ := wide_normalized_event_covered h
      refine ⟨i,j,hl,hu,Or.inl ?_⟩
      simpa only [Bw,if_pos ht] using hx
    · obtain ⟨i,j,ht,hl,hu,hx⟩ := vertical_normalized_event_covered h
      refine ⟨i,j,hl,hu,Or.inr ?_⟩
      simpa only [Bv,if_pos ht] using hx
  · intro i j _ _
    let w := (2:ℝ)^i
    let H := (2:ℝ)^j
    let weight := (w*H)^(-((chi k:ℝ)+6))
    let cap := P^loss*weight
    have hW1 : 1≤w := one_le_pow₀ (by norm_num)
    have hH1 : 1≤H := one_le_pow₀ (by norm_num)
    have hpos : 0≤weight := Real.rpow_nonneg (mul_nonneg (zero_le_one.trans hW1) (zero_le_one.trans hH1)) _
    have hcap : 0≤cap := mul_nonneg (pow_nonneg hp0 _) hpos
    have hWide : volume (Bw i j) ≤ ENNReal.ofReal cap := by
      by_cases hw : j ≤ i
      · have hwh : H≤w := pow_le_pow_right₀ (by norm_num) hw
        have h := hW m hm hmk (S:=S) (K:=K) hP hH1 hwh anchor label W A hmw hcard hdeg hfmt hnorm hpiv
        rw [show Bw i j=wideNormalizedBin m e rt cp fs fd u pp sp anchor label P S K w H W by simp [Bw,hw,w,H]]
        apply h.trans (ENNReal.ofReal_le_ofReal _)
        rw [mul_assoc]
        exact mul_le_mul (pow_le_pow_right₀ hp (le_max_left _ _))
          (wide_bin_area_margin hk hm (by omega) hH1 hwh)
          (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hW1) _) (Real.rpow_nonneg (zero_le_one.trans hH1) _))
          (pow_nonneg hp0 _)
      · simp [Bw,hw]
    have hVert : volume (Bv i j)≤ENNReal.ofReal cap+ENNReal.ofReal cap := by
      by_cases hv : i ≤ j
      · have hwh : w≤H := pow_le_pow_right₀ (by norm_num) hv
        obtain ⟨Eg,Ew,hU,hg,hw⟩ := hV m hm hmk (S:=S) (K:=K) hP hW1 hwh anchor label W A hmw hcard hdeg hfmt hnorm hpiv
        have hb (v : Bool) : P^cv*verticalAreaAspectScale k m v H w≤cap := by
          have hmarg := vertical_area_margin hk hm (by omega) v hW1 hwh
          rw [mul_comm H w] at hmarg
          exact (mul_le_mul_of_nonneg_left hmarg (pow_nonneg hp0 _)).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (le_max_right _ _)) hpos)
        rw [show Bv i j=Eg∪Ew by simpa [Bv,hv,w,H] using hU.symm]
        exact (measure_union_le Eg Ew).trans (add_le_add (hg.trans (ENNReal.ofReal_le_ofReal (hb false)))
          (hw.trans (ENNReal.ofReal_le_ofReal (hb true))))
      · simp [Bv,hv]
    apply ((measure_union_le _ _).trans (add_le_add hWide hVert)).trans
    rw [←ENNReal.ofReal_add hcap hcap,←ENNReal.ofReal_add hcap (add_nonneg hcap hcap)]
    apply ENNReal.ofReal_le_ofReal
    change cap+(cap+cap)≤P^(loss+2)*weight
    have three : (3:ℝ)≤P^2 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤2) hP]
    calc
      _ = (P^loss*3)*weight := by dsimp [cap]; ring
      _ ≤ (P^loss*P^2)*weight := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left three (pow_nonneg hp0 _)) hpos
      _ = _ := by rw [pow_add]
end PaperI.CommonTail
