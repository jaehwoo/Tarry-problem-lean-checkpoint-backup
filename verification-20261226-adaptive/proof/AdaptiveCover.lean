import AdaptiveParameters
import AdaptiveMovement

/-! II593. Produce a label passing both tests at its own lattice center.
The radius and the frame are rounded from the same exact frame at x. -/
noncomputable section
namespace PaperII.Adaptive
open PaperI PaperII.CubicLocalComparison

def coreRatio : ℝ := 1/10^20
def radiusFactor : ℝ := 2*5832
def radiusCap : ℝ := 1/10^12

theorem cover_by_passing_cores {X U : Set PhysicalSpace} {lam η θ b R : ℝ}
    (hlam : 0 < lam) (hη : 0 < η) (hη' : η ≤ 1) (hb : 0 < b) (hb' : b ≤ radiusCap)
    (hθ : θ ≤ coreRatio) (g : Grid θ (bottom b lam) (topRadius b lam η) X)
    (hg : g.Covers U R lam hlam) (φ : PhysicalSpace → ℝ)
    (P : CoefficientSpace 3) (hP : coefficientEuclideanNorm P ≤ 2*R)
    (x : PhysicalSpace) (hx : x ∈ U)
    (hC : cubicSize P x (minimizingFrame P x lam hlam).val ≤ 20) :
    ∃ i ∈ g.family, passes lam hlam η b (14*θ) radiusFactor (g.label φ i) P ∧
      x ∈ core coreRatio (g.label φ i) := by
  let B := minimizingFrame P x lam hlam
  have hlo : 0 < bottom b lam := by unfold bottom; positivity
  obtain ⟨h₁,h₂⟩ := source_radius_bounds P x B b η lam 20 hb hη hη' hC
  rw [radius_eq P x B lam hlam η b (minimizingFrame_is_minimum P x lam hlam),
    div_mul_eq_mul_div] at h₁
  rw [radius_eq P x B lam hlam η b (minimizingFrame_is_minimum P x lam hlam)] at h₂
  obtain ⟨i,hi,hround,hr,hnear,hd⟩ :=
    g.approximate φ hlo h₁ h₂ (hg P hP x hx)
  have ht : θ ≤ 1/28 := hθ.trans (by norm_num [coreRatio])
  have hs : 4*b ≤ localComparisonConstant :=
    (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 4)).trans
      (by norm_num [radiusCap, localComparisonConstant])
  have htiny : 4*93312*b ≤ 1 :=
    (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 4*93312)).trans
      (by norm_num [radiusCap])
  exact ⟨i,hi,passing_core_of_disp lam hlam η b radiusFactor θ coreRatio P x (g.label φ i)
    (by norm_num [radiusFactor]) g.hθ ht hθ (scale_pos g.hu i.1) hround hr hnear hd
    (movement_of_comparison hη hb g.hθ (by linarith) hs htiny le_rfl P x _)⟩

#print axioms cover_by_passing_cores
