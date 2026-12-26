import AdaptiveResolution

/-! Paper II Proposition 3.13, II553–599, using the parameters of II228.
X is a fixed bounded enlargement of U containing its unit neighborhood.
The frame net and selector are fixed before the amplitude and coefficient. -/
noncomputable section
namespace PaperII.Adaptive
open PaperI PaperII.CubicLocalComparison

/-- Each admissible b and c₁ is fixed before R and K. The output records
the same explicit orientation net, lattice and dyadic bins used for coverage.
Resolution gives the measurable selection, two-sided frame and radius bounds,
support, smooth positive decomposition, mass, overlap and all derivative orders. -/
theorem adaptive_partition :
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
  refine ⟨hlam,g,hl,hlu,hu,hbins,hlen,hor,?_⟩
  intro a ha hau
  exact hr X U a ha hau R lam η θ b hlam hη hη' hb hb' hθ hl hlu hu g hcov
    (fun P hP x hx => hsize R K hR hK P hP x hx _ (minimizingFrame_is_minimum P x lam hlam))

#print axioms adaptive_partition
