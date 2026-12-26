import AdaptiveConstruction
import AdaptiveCover
import AdaptiveExactComparison
import AdaptiveMembership

/-! Paper II 559–599. Quantitative partition of unity on the physical
carriers. All conclusions refer to one catalogue and a single greedy list. -/
noncomputable section
open PaperI PaperII.DifferentialWeight PaperII.CubicLocalComparison
open scoped Classical Matrix.L2OpNorm
namespace PaperII.Adaptive

def compBound := testBound radiusFactor exactBound
def bump : PhysicalSpace → ℝ := fixedPhysicalBump 1 2 (by norm_num) (by norm_num)

theorem compBound_ge : 1 ≤ compBound := by
  norm_num [compBound, testBound, radiusFactor, exactBound]

theorem plateau_size : (1 + 2*compBound)*coreRatio ≤ 1 := by
  norm_num [compBound,testBound,radiusFactor,exactBound,coreRatio]

theorem dilation_small {b : ℝ} (hb : b ≤ radiusCap) :
    testDilation 2 radiusFactor * b ≤ localComparisonConstant := by
  refine (mul_le_mul_of_nonneg_left hb ?_).trans ?_
  · norm_num [testDilation,radiusFactor]
  · norm_num [testDilation,radiusFactor,radiusCap,localComparisonConstant]

variable {X : Set PhysicalSpace} {θ l u : ℝ}

/-- Every fixed cutoff, even an unselected one, has the required support. -/
theorem grid_support (g : Grid θ l u X) (i : g.Key) :
    let j := g.label bump
    tsupport (cutoff j i) ⊆ frameBall (j i).c (2*(j i).ρ) (j i).B.val := by
  exact affineBump_tsupport_subset bump 2 (by norm_num)
    (fixedPhysicalBump_tsupport_subset 1 2 (by norm_num) (by norm_num))
    (g.label bump i).c (g.label bump i).ρ (scale_pos g.hu i.1) (g.label bump i).B

/-- All assertions of the physical partition at one precision. -/
def Resolution (g : Grid θ l u X) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (C : ℕ → ℝ) (R lam : ℝ) (hlam : 0 < lam) (η b : ℝ) : Prop :=
  let J := g.family
  let j := g.label bump
  let pass := fun P i => passes lam hlam η b (14*θ) radiusFactor (j i) P
  let sel := select J j coreRatio pass
  (∀ i ∈ J, (j i).c ∈ X ∧ i.1 ∈ bins l u ∧ (j i).ρ = scale u i.1 ∧
    l ≤ (j i).ρ ∧ (j i).ρ ≤ u) ∧
  (∀ i, tsupport (cutoff j i) ⊆ frameBall (j i).c (2*(j i).ρ) (j i).B.val) ∧
  (∀ i, MeasurableSet {P | coefficientEuclideanNorm P ≤ 2*R ∧ i ∈ sel P}) ∧
  (∀ i, Measurable (fun p : CoefficientSpace 3 × PhysicalSpace =>
      piece U a j (sel p.1) i p.2)) ∧
  ∀ P : CoefficientSpace 3, coefficientEuclideanNorm P ≤ 2*R →
    (∀ i ∈ sel P, i ∈ J ∧ pass P i ∧
      ‖(minimizingFrame P (j i).c lam hlam).val⁻¹ * (j i).B.val‖ ≤ 3/2 ∧
      ‖(j i).B.val⁻¹ * (minimizingFrame P (j i).c lam hlam).val‖ ≤ 2) ∧
    PositivePieces J (sel P) j 2 U a ∧
    (∑ i ∈ sel P, (j i).ρ^3 * (j i).B.val.det) ≤ massBound X coreRatio ∧
    (∀ x, (((sel P).filter fun i => x ∈ tsupport (cutoff j i)).card : ℝ) ≤
      overlapBound coreRatio 2 compBound) ∧
    ∀ (N : ℕ) (A : ℝ), CN a N A → ∀ i ∈ sel P,
      CN (fun v => piece U a j (sel P) i (chartAt (j i) v)) N (C N * A)

theorem resolve_grid :
    ∃ C : ℕ → ℝ, (∀ N, 0 < C N) ∧
    ∀ (X U : Set PhysicalSpace) (a : PhysicalSpace → ℂ),
    SmoothCompactAmplitude a → tsupport a ⊆ U →
    ∀ (R lam η θ b : ℝ) (hlam : 0 < lam), 0 < η → η ≤ 1 → 0 < b → b ≤ radiusCap →
      θ ≤ coreRatio → 0 < bottom b lam → bottom b lam ≤ topRadius b lam η →
      topRadius b lam η ≤ 1 →
    ∀ g : Grid θ (bottom b lam) (topRadius b lam η) X, g.Covers U R lam hlam →
    (∀ P : CoefficientSpace 3, coefficientEuclideanNorm P ≤ 2*R → ∀ x ∈ U,
      cubicSize P x (minimizingFrame P x lam hlam).val ≤ 20) →
    Resolution g U a C R lam hlam η b := by
  obtain ⟨C,hC,build⟩ := adaptive_construction coreRatio 1 2 compBound
    (by norm_num [coreRatio]) zero_lt_one (by norm_num) compBound_ge plateau_size
  refine ⟨C,hC,?_⟩
  intro X U a ha haU R lam η θ b hlam hη hη' hb hb' ht hl hlu hu g hg hc
  let j := g.label bump
  let D := {P : CoefficientSpace 3 | coefficientEuclideanNorm P ≤ 2*R}
  let pass := fun P i => passes lam hlam η b (14*θ) radiusFactor (j i) P
  have hd : 0 ≤ 14*θ := mul_nonneg (by norm_num) g.hθ.le
  have hd' : 14*θ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 14)).trans (by norm_num [coreRatio])
  have hD : MeasurableSet D :=
    (isClosed_le (continuous_coefficientEuclideanNorm 3) continuous_const).measurableSet
  have hm (i : g.Key) : MeasurableSet {P | pass P i} :=
    (closed_passes lam hlam η b _ _ hη (j i)).measurableSet
  have h := build g.family j pass D X U a hD g.hX ha haU (fun _ => rfl)
    (fun i => ⟨(g.label_bounds bump hu i).1,(g.label_bounds bump hu i).2.1⟩)
    (fun i hi => (g.label_mem bump i hi).1) hm
    (fun _ _ i _ _ => (g.label_bounds bump hu i).2.2)
    (fun P hP x hx => cover_by_passing_cores hlam hη hη' hb hb' ht g hg bump P hP x hx
      (hc P hP x hx))
    (fun _ _ i _ hi k _ hk he => passing_comparison_uniform hη hb hd hd'
      (by norm_num [radiusFactor]) (by norm_num : (0:ℝ)<2)
      (by norm_num [testDilation,radiusFactor]) (dilation_small hb') (j i) hi (j k) hk he)
  refine ⟨?_,grid_support g,h.1,h.2.1,?_⟩
  · intro i hi
    obtain ⟨hx,hn,he⟩ := g.label_mem bump i hi
    exact ⟨hx,hn,he,scale_bounds hl hlu hn⟩
  · intro P hP
    obtain ⟨hmem,hrest⟩ := h.2.2 P hP
    refine ⟨?_,hrest⟩
    intro i hi
    obtain ⟨hj,hp⟩ := hmem i hi
    have hrel := (membership g.family j coreRatio lam hlam η b _ radiusFactor R hη hd hd').2.2 P i hi
    exact ⟨hj,hp,hrel.1,hrel.2.1⟩

#print axioms resolve_grid
