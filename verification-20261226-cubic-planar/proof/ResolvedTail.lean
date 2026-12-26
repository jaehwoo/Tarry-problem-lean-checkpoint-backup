import TailSelection

/-! Paper II, II648–665. The same phase-independent catalogue gives the
partition and every large-linear estimate. K₀ is independent of N and a.
The grouping may be any finite assignment, including the coarse shape. -/
open PaperI PaperII.Adaptive PaperII.CubicLocalComparison
open scoped Classical
noncomputable section
namespace PaperII.AdaptiveTail

abbrev Amplitude := {a : PhysicalSpace → ℂ // SmoothCompactAmplitude a}

theorem resolved_linear_tail (U X : Set PhysicalSpace) (hU : Bornology.IsBounded U)
    (hX : Bornology.IsBounded X)
    (he : ∀ x ∈ U, ∀ y, physicalEuclideanNorm (y-x) ≤ 1 → y ∈ X)
    (CX C₀ : ℝ) (hx : 2 ≤ CX) (hc : 2 ≤ C₀)
    (b c₁ : ℝ) (hb : 0 < b) (hb' : b ≤ radiusCap)
    (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ coreRatio) :
    ∃ (K₀ A a₀ : ℝ) (C : ℕ → ℝ) (D : Amplitude → ℕ → ℝ),
    1 ≤ K₀ ∧ 0 < A ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ (∀ N, 0 < C N) ∧ (∀ a N, 0 < D a N) ∧
    ∀ (R K : ℝ), 2 ≤ R → K₀ ≤ K →
    let L := cubicRegularization CX C₀ R K
    let η := cubicThreshold K
    let l := bottom b L
    let u := topRadius b L η
    ∃ (hL : 0 < L) (g : Grid (precision c₁ L K) l u X),
      0 < l ∧ l ≤ u ∧ u ≤ 1 ∧
      ((bins l u).card : ℝ) ≤ (Real.log (1+20) + Real.log K / 3) / Real.log 2 + 1 ∧
      g.L = a₀/R ∧ g.Orientation A ∧
      ∀ a : Amplitude, tsupport a.val ⊆ U →
        Resolution g U a.val C R L hL η b ∧
        ∀ (P : CoefficientSpace 3), coefficientEuclideanNorm P ≤ 2*R →
        ∀ {δ : Type*} [Fintype δ] [DecidableEq δ] (shape : g.Key → δ) (N : ℕ),
        let s := chosen g L hL K b P
        ‖amplitudeIntegral a.val P - fullGroups g.family s shape (parents g U a.val s) K P‖ ≤
          D a N * (K ^ ((1:ℝ)/12) / Real.log (CX * R)) ^ (-(N : ℤ)) := by
  obtain ⟨C,A,hC,hA,hgrid⟩ := adaptive_partition
  obtain ⟨a₀,K₁,ha₀,ha₀',h₁,hg⟩ := hgrid U X hU hX he CX C₀ hx hc
  obtain ⟨K₂,_,hj⟩ := uniform_total X hX CX C₀ hx hc
  let K₃ := (parameters X C₀ b 0 hc hb le_rfl).K₀
  choose M hm hd using fun (a : Amplitude) (N : ℕ) => uniform_amplitude a.val a.property N
  have hM (a : Amplitude) (N : ℕ) : 0 ≤ C N * M a N :=
    mul_nonneg (hC N).le (hm a N)
  choose D hD ht using fun (a : Amplitude) (N : ℕ) =>
    tail_on_grid X U C₀ b hc hb C N a.val a.property (M a N) (hM a N) (hd a N)
  refine ⟨max K₁ (max K₂ K₃),A,a₀,C,D,h₁.trans (le_max_left _ _),hA,ha₀,ha₀',hC,hD,?_⟩
  intro R K hR hK L η l u
  obtain ⟨hK₁,hK'⟩ := max_le_iff.mp hK
  obtain ⟨hK₂,hK₃⟩ := max_le_iff.mp hK'
  obtain ⟨hL,g,hl,hlu,hu,hbins,hlen,hor,hres⟩ := hg b c₁ hb hb' hc₁ hc₁' R K hR hK₁
  refine ⟨hL,g,hl,hlu,hu,hbins,hlen,hor,?_⟩
  intro a hau
  have ha := hres a.val a.property hau
  refine ⟨ha,?_⟩
  intro P hP δ _ _ shape N
  exact ht a N CX R K _ _ hK₃ (log_lower hx hR) hL g ha P hP
    (fun x h => hj R K hR hK₂ P hP x h _ (minimizingFrame_is_minimum P x L hL)) shape

#print axioms resolved_linear_tail
end PaperII.AdaptiveTail
