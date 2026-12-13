import PaperILean.Nov18VerticalAssignedUnion
import PaperILean.CorridorDyadicIndices

noncomputable section
namespace PaperI.CommonTail
open Set WideRibbon CommonNullAssignment CorridorBands

/-- The genuine vertical-branch coefficients before any nominal coordinate bins
are chosen. The actual geometric scale and original label are fixed. -/
def verticalNormalizedEvent {ι : Type} [DecidableEq ι] {k : ℕ}
    (m e rt cp fs fd u pp sp : ℕ) (anchor : Fin 6 → ℝ) (label : ι)
    (P S K : ℝ) (W : Set (CoefficientSpace k)) : Set (CoefficientSpace k) :=
  {J | J∈W ∧ ∃ (F : CoefficientSpace k) (X : OriginalRibbonPhase (ι:=ι) m F anchor P e rt cp fs fd u pp sp),
    originalUpperCoefficientPullback F anchor=J ∧ X.index=label ∧
    X.Q.scale.S=S ∧ X.Q.scale.K=K ∧ X.width≤X.height}

theorem vertical_normalized_event_covered {ι : Type} [DecidableEq ι] {k m e rt cp fs fd u pp sp : ℕ}
    {anchor : Fin 6 → ℝ} {label : ι} {P S K : ℝ} {W : Set (CoefficientSpace k)} {J : CoefficientSpace k}
    (h : J∈verticalNormalizedEvent m e rt cp fs fd u pp sp anchor label P S K W) :
    ∃ i j : ℕ, i ≤ j ∧ S≤4*((2:ℝ)^i*2^j) ∧ (2:ℝ)^i*2^j≤4*S ∧
      J∈verticalNormalizedBin m e rt cp fs fd u pp sp anchor label P S K ((2:ℝ)^i) ((2:ℝ)^j) W := by
  obtain ⟨hw,F,X,hF,hl,hS,hK,hVert⟩ := h
  obtain ⟨i,hi⟩ := dyadicWindow_exists (by norm_num : (0:ℝ)<1) X.unit.1
  obtain ⟨j,hj⟩ := dyadicWindow_exists (by norm_num : (0:ℝ)<1) X.unit.2
  simp only [dyadicWindow,one_mul,pow_succ] at hi hj
  have hji : i ≤ j := by
    by_contra! hh
    have hpow := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (show j+1 ≤ i by omega)
    rw [pow_succ] at hpow
    exact (not_lt_of_ge (hpow.trans hi.1)) (hVert.trans_lt hj.2)
  have raw := original_ribbon_coordinate_area X.Q
  change X.Q.scale.S≤X.width*X.height ∧ X.width*X.height<4*X.Q.scale.S at raw
  rw [hS] at raw
  have h1 := mul_le_mul hi.1 hj.1 (show 0≤(2:ℝ)^j by positivity) (zero_le_one.trans X.unit.1)
  have h2 := mul_le_mul hi.2.le hj.2.le (zero_le_one.trans X.unit.2) (show 0≤(2:ℝ)^i*2 by positivity)
  refine ⟨i,j,hji,by nlinarith only [raw.1,h2],h1.trans raw.2.le,?_⟩
  exact ⟨⟨F,X,hF,hw,hl,hS,hK,hVert,hi.1,by linarith only [hi.2],
    hj.1,by linarith only [hj.2]⟩⟩

end PaperI.CommonTail
