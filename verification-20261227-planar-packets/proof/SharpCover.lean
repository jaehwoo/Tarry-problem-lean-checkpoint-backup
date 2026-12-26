import SharpMovement
import AdaptivePartition

/-! II593 on the actual adaptive grid. The factor two only enters when
the exact radius is rounded up to the chosen dyadic bin. The exact
denominator and radius themselves vary by a relative O(θ). -/
noncomputable section
open PaperI PaperII.CubicLocalComparison
namespace PaperII.Adaptive

theorem sharp_movement {lam : ℝ} {hlam : 0 < lam} {η b θ D : ℝ}
    (hη : 0 < η) (hb : 0 < b) (ht : 0 < θ) (hD : 2*(1+2268*θ) ≤ D)
    (P : CoefficientSpace 3) (x y : PhysicalSpace)
    (h : SharpChange lam hlam η b θ P x y) :
    Movement lam hlam η b D θ P x y := by
  intro _
  obtain ⟨hadj,_,hden,hrad⟩ := h
  let m := η + minimizingNorm lam hlam 3 (P,x)
  let n := η + minimizingNorm lam hlam 3 (P,y)
  let p := b * Real.sqrt lam
  have hm : 0 < m := add_pos_of_pos_of_nonneg hη (jetTensorHSNorm_nonneg ..)
  have hn : 0 < n := add_pos_of_pos_of_nonneg hη (jetTensorHSNorm_nonneg ..)
  have hp : 0 < p := mul_pos hb (Real.sqrt_pos.mpr hlam)
  have hlo : p/n - p/m ≤ 2268*θ*(p/m) := (abs_le.mp hrad).2
  have hhi : p/m - p/n ≤ 1134*θ*(p/n) := by
    have hnm : (n-m)/m ≤ 1134*θ := (div_le_iff₀ hm).mpr (abs_le.mp hden).2
    rw [show p/m-p/n = (n-m)/m*(p/n) by field_simp; ring]
    exact mul_le_mul_of_nonneg_right hnm (div_nonneg hp.le hn.le)
  refine ⟨hadj,?_,?_⟩
  · change p/n ≤ D/2*(p/m)
    exact le_trans (by linarith : p/n ≤ (1+2268*θ)*(p/m))
      (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hp.le hm.le))
  · change p/m ≤ D/2*(p/n)
    exact le_trans (by linarith : p/m ≤ (1+1134*θ)*(p/n))
      (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hp.le hn.le))

variable {X : Set PhysicalSpace} {lam η θ b : ℝ}

def SharpCover (hlam : 0 < lam) (g : Grid θ (bottom b lam) (topRadius b lam η) X)
    (φ : PhysicalSpace → ℝ) (P : CoefficientSpace 3) (x : PhysicalSpace) : Prop :=
  ∃ i ∈ g.family, g.Approximates φ x (minimizingFrame P x lam hlam)
      (radius lam hlam η b P x) i ∧
    SharpChange lam hlam η b θ P x (g.label φ i).c ∧
    passes lam hlam η b (14*θ) (2*(1+2268*θ)) (g.label φ i) P ∧
    passes lam hlam η b (14*θ) radiusFactor (g.label φ i) P ∧
    x ∈ core coreRatio (g.label φ i)

theorem sharp_cover {U : Set PhysicalSpace} {R : ℝ}
    (hlam : 0 < lam) (hη : 0 < η) (hη' : η ≤ 1) (hb : 0 < b) (hb' : b ≤ radiusCap)
    (hθ : θ ≤ coreRatio) (g : Grid θ (bottom b lam) (topRadius b lam η) X)
    (hg : g.Covers U R lam hlam) (φ : PhysicalSpace → ℝ)
    (P : CoefficientSpace 3) (hP : coefficientEuclideanNorm P ≤ 2*R)
    (x : PhysicalSpace) (hx : x ∈ U)
    (hC : cubicSize P x (minimizingFrame P x lam hlam).val ≤ 20) :
    SharpCover hlam g φ P x := by
  let B := minimizingFrame P x lam hlam
  have hlo : 0 < bottom b lam := by unfold bottom; positivity
  obtain ⟨h₁,h₂⟩ := source_radius_bounds P x B b η lam 20 hb hη hη' hC
  rw [radius_eq P x B lam hlam η b (minimizingFrame_is_minimum P x lam hlam),
    div_mul_eq_mul_div] at h₁
  rw [radius_eq P x B lam hlam η b (minimizingFrame_is_minimum P x lam hlam)] at h₂
  obtain ⟨i,hi,happ⟩ := g.approximate φ hlo h₁ h₂ (hg P hP x hx)
  obtain ⟨hround,hr,hnear,hd⟩ := happ
  have ht := g.hθ
  have ht' : θ ≤ 1/28 := hθ.trans (by norm_num [coreRatio])
  have hs := sharp_change_of_disp (hlam := hlam) hη hb hb' ht hθ P x (g.label φ i).c hd
  have hp (D : ℝ) (hD : 2*(1+2268*θ) ≤ D) :=
    passing_core_of_disp lam hlam η b D θ coreRatio P x (g.label φ i)
      (by linarith) ht ht' hθ (scale_pos g.hu i.1) hround hr hnear hd
      (sharp_movement hη hb ht hD P x _ hs)
  have hD : 2*(1+2268*θ) ≤ radiusFactor := by
    norm_num [radiusFactor]
    linarith
  exact ⟨i,hi,⟨hround,hr,hnear,hd⟩,hs,(hp _ le_rfl).1,hp _ hD⟩

#print axioms sharp_movement
#print axioms sharp_cover

end PaperII.Adaptive

namespace PaperII.Adaptive

/-- II553–599. The sharp covering comparison and all conclusions of
Proposition 3.13 hold on the same coefficient-independent mesh. -/
theorem sharp_adaptive_partition :
    ∃ (C : ℕ → ℝ) (A : ℝ), (∀ N, 0 < C N) ∧ 0 < A ∧
    ∀ (U X : Set PhysicalSpace), Bornology.IsBounded U → Bornology.IsBounded X →
      (∀ x ∈ U, ∀ y, physicalEuclideanNorm (y-x) ≤ 1 → y ∈ X) →
    ∀ (CX C₀ : ℝ), 2 ≤ CX → 2 ≤ C₀ →
    ∃ (a₀ K₀ : ℝ), 0 < a₀ ∧ a₀ ≤ 1 ∧ 1 ≤ K₀ ∧
    ∀ (b c₁ : ℝ), 0 < b → b ≤ radiusCap → 0 < c₁ → c₁ ≤ coreRatio →
    ∀ (R K : ℝ), 2 ≤ R → K₀ ≤ K →
    let lam := cubicRegularization CX C₀ R K
    let η := cubicThreshold K
    let θ := precision c₁ lam K
    let l := bottom b lam
    let u := topRadius b lam η
    ∃ (hlam : 0 < lam) (g : Grid θ l u X),
      0 < l ∧ l ≤ u ∧ u ≤ 1 ∧
      ((bins l u).card : ℝ) ≤ (Real.log (1+20) + Real.log K / 3) / Real.log 2 + 1 ∧
      g.L = a₀/R ∧ g.Orientation A ∧
      (∀ P : CoefficientSpace 3, coefficientEuclideanNorm P ≤ 2*R → ∀ x ∈ U,
        SharpCover hlam g bump P x) ∧
      ∀ a : PhysicalSpace → ℂ, SmoothCompactAmplitude a → tsupport a ⊆ U →
        Resolution g U a C R lam hlam η b := by
  obtain ⟨C,hC,hr⟩ := resolve_grid
  obtain ⟨A,hA,hm⟩ := make_grid
  refine ⟨C,A,hC,hA,?_⟩
  intro U X hU hX he CX C₀ hCX hC₀
  obtain ⟨a₀,ha₀,ha₀',hgrid⟩ := hm U hU
  obtain ⟨K₀,hK₀,hsize⟩ := uniform_cubic U hU CX C₀ hCX hC₀
  refine ⟨a₀,K₀,ha₀,ha₀',hK₀,?_⟩
  intro b c₁ hb hb' hc hc' R K hR hK
  have hk := hK₀.trans hK
  have h₀ : 2 ≤ K*C₀ :=
    hC₀.trans (le_mul_of_one_le_left (by linarith) hk)
  obtain ⟨hlam,hη,hη',ht,ht',hl,hlu,hu,hbins⟩ :=
    parameter_bounds CX C₀ R K b c₁ hCX hC₀ hR hk hb
      (hb'.trans (by norm_num [radiusCap])) hc
  let lam := cubicRegularization CX C₀ R K
  let η := cubicThreshold K
  let θ := precision c₁ lam K
  have hθ : θ ≤ coreRatio := ht'.trans hc'
  obtain ⟨g,hlen,hor,hcov⟩ := hgrid X hX he CX (K*C₀) R θ (bottom b lam)
    (topRadius b lam η) lam hlam hCX h₀ hR (source_parameter CX C₀ R K)
      ht (hθ.trans_lt (by norm_num [coreRatio])) (hl.trans_le hlu) hu
  refine ⟨hlam,g,hl,hlu,hu,hbins,hlen,hor,?_,?_⟩
  · intro P hP x hx
    exact sharp_cover hlam hη hη' hb hb' hθ g hcov bump P hP x hx
      (hsize R K hR hK P hP x hx _ (minimizingFrame_is_minimum P x lam hlam))
  intro a ha hau
  exact hr X U a ha hau R lam η θ b hlam hη hη' hb hb' hθ hl hlu hu g hcov
    (fun P hP x hx => hsize R K hR hK P hP x hx _ (minimizingFrame_is_minimum P x lam hlam))

#print axioms sharp_adaptive_partition
