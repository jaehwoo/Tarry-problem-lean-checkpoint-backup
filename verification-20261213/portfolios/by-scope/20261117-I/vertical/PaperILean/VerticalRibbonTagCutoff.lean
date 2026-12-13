import PaperILean.VerticalRibbonPhysicalEndpoint
import PaperILean.OrderMIncidence

noncomputable section
namespace PaperI.VerticalRibbon

open WideRibbon StrongAtlasActualConstantColumn OrderMSlice OrderMIncidence
open scoped Topology

theorem VerticalEndpointData.pivot_ne {k m : ℕ} {F : CoefficientSpace k} {c : Tangent → ℝ}
    {old : ℝ → ℝ} {P W L M : ℝ} {wp pp sp : ℕ}
    (h : VerticalEndpointData m F c old P W L M wp pp sp) (hP : 0<P) :
    originalNormalPhase F m 0≠0 :=
  abs_pos.mp ((inv_pos.mpr (pow_pos hP _)).trans_le h.κlower)

theorem VerticalEndpointData.mixed_ne {k m : ℕ} (hm : 2≤m) {F : CoefficientSpace k}
    {c : Tangent → ℝ} {old : ℝ → ℝ} {P W L M : ℝ} {wp pp sp : ℕ}
    (h : VerticalEndpointData m F c old P W L M wp pp sp) (hP : 0<P) :
    rawCurvatureAt .null m F≠0 := by
  have hκ := h.pivot_ne hP
  have hB : wideGraphB c≠0 := abs_pos.mp ((inv_pos.mpr (pow_pos hP _)).trans_le h.slopeLower)
  have he : curvatureAt .null m F = wideGraphB c := by
    rw [curvatureAt_eq_graph .null hm F c h.cSmooth.continuousAt h.cCenter h.cFlat.fderiv h.root hκ]
    rfl
  intro hraw
  simp only [curvatureAt,hraw,neg_zero,zero_div] at he
  exact hB he.symm

def verticalDetGain (w : Bool) (t : ℕ) (e : ℝ) : ℝ :=
  if w then (1+|e|)^t else 1

theorem verticalDetGain_pos (w : Bool) (t : ℕ) (e : ℝ) : 0<verticalDetGain w t e := by
  unfold verticalDetGain
  split <;> positivity

theorem vertical_raw_cutoff {P pivot Q J N gain : ℝ} {p q s n : ℕ}
    (hP : 0<P) (hGain : 0≤gain) (hJ : 0≤J)
    (hpivot : |pivot|≤P^p) (hQ : (P^q)⁻¹*gain≤Q) (hNorm : (P^s)⁻¹≤N)
    (he : |pivot|^n*J=N*Q) :
    (P^(q+s+p*n))⁻¹*gain≤J := by
  have hQ0 : 0≤Q := (mul_nonneg (by positivity) hGain).trans hQ
  have hBound : (P^s)⁻¹*((P^q)⁻¹*gain)≤(P^p)^n*J := calc
    _ ≤ N*Q := mul_le_mul hNorm hQ (mul_nonneg (by positivity) hGain) ((by positivity : 0≤(P^s)⁻¹).trans hNorm)
    _ = _ := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hpivot n) hJ
  have hEq : (P^(q+s+p*n))⁻¹*gain*(P^p)^n=(P^s)⁻¹*((P^q)⁻¹*gain) := by
    rw [pow_add P (q+s),pow_add P q,pow_mul]
    field_simp [hP.ne']
    ring
  rw [← hEq,mul_comm ((P^p)^n)] at hBound
  exact le_of_mul_le_mul_right hBound (pow_pos (pow_pos hP _) _)

end PaperI.VerticalRibbon
