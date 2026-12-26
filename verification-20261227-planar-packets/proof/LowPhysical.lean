import LowMargins
import LowDegrees

/-! Paper II 5177–5188. The incidence hypothesis is evaluated on the families
returned by Paper I's analytic implication and still requires proof. -/
noncomputable section
open PaperI PaperI.MainAssemblyDecember MeasureTheory PaperII.CubicThresholds
namespace PaperII.LowDegrees

/-- One incidence constant per compact support, uniform in radius, dyadic
shape and nonnegative weights. The middle-side power is retained. -/
def physicalIncidence {k : ℕ} {p Ap Bp Cnet : ℝ} (D : Family k p Ap Bp Cnet)
    (γ : ℝ) : Prop :=
  ∀ K hK, ∃ Cinc : ℝ, 0 ≤ Cinc ∧
    SourceRadiusIncidence k 2 2 (by norm_num) (by norm_num)
      (D.c_len K hK) (D.θ K hK) 1 (D.c0 K hK) 1
      (D.hc_len K hK) (D.hθ K hK) (by norm_num) (D.hc0 K hK)
      (D.X K hK) (D.hX K hK) (D.N K hK) p Cinc Ap Bp γ D.δ

theorem physical_reduction :
    ∃ Cnet : ℝ, 0 < Cnet ∧
    ∀ (k : ℕ), 4 ≤ k → ∀ p η : ℝ, (chi k : ℝ)+3 < p → 0 < η →
      (1+η)*(p-1) < surfaceExponent k →
    ∀ Ap Bp : ℝ, ∃ D : Family k p Ap Bp Cnet,
      physicalIncidence D (middleLoss k ((1+η)*(p-1))) → SmoothUniformBound k p := by
  obtain ⟨Cnet,hCnet,h⟩ := source_smoothUniformBound_incidence_reduction
  refine ⟨Cnet,hCnet,?_⟩
  intro k hk p η hp hη hq Ap Bp
  obtain ⟨hp1,hγ,hu,hv,hw⟩ := physical_powers k p η hp hη hq
  obtain ⟨δ,σ,m,hm,hδ,hδ',hσ,low,high,hfam⟩ :=
    h k (by omega) p Ap Bp _ hp1 hγ hu hv hw
  obtain ⟨X,hX,enlarge,Kstar,CU,hKstar,hCU,c_len,θ,c0,hc_len,hθ,hc0,len_le,mesh,N,cover,hbound⟩ :=
    hfam 2 2 le_rfl le_rfl
  refine ⟨⟨δ,σ,m,hm,hδ,hδ',hσ,low,high,X,hX,enlarge,Kstar,CU,hKstar,hCU,
    c_len,θ,c0,hc_len,hθ,hc0,len_le,mesh,N,cover⟩, ?_⟩
  exact fun hinc => (hbound hinc).1

/-- A countable collection suffices. The two power arrays are chosen
before the families. All incidences below are hypotheses on those families. -/
theorem four_thirteen_reduction :
    ∃ Cnet : ℝ, 0 < Cnet ∧
    ∀ (k : ℕ), 4 ≤ k → k ≤ 13 →
    ∃ η : ℕ → ℝ,
      (∀ n, 0 < η n ∧ (1+η n)*(exponent k n-1) < surfaceExponent k ∧
        (5 ≤ k → (1+η n)*(exponent k n-1) < regularExponent k)) ∧
    ∀ Ap Bp : ℕ → ℝ,
    ∃ D : ∀ n, Family k (exponent k n) (Ap n) (Bp n) Cnet,
      (∀ n, physicalIncidence (D n) (middleLoss k ((1+η n)*(exponent k n-1)))) →
      NecessityAnalyticDLMF.PublishedDLMFMonomial →
      ∀ p : ℝ, 0 < p → Conclusion k p := by
  obtain ⟨Cnet,hCnet,h⟩ := physical_reduction
  refine ⟨Cnet,hCnet,?_⟩
  intro k hk hk'
  have hs := (table_margins k hk hk').1
  have hη' (n : ℕ) := eta_exists k hk hk' (exponent k n) (exponent_range k n).1
    ((exponent_range k n).2.trans_le (add_le_add_left hs _))
  choose η hη using hη'
  refine ⟨η,hη,?_⟩
  intro Ap Bp
  have hD' (n : ℕ) := h k hk (exponent k n) (η n) (exponent_range k n).1
    (hη n).1 (hη n).2.1 (Ap n) (Bp n)
  choose D hD using hD'
  refine ⟨D,?_⟩
  intro hinc hDLMF p hp
  apply conclusion_of_upper hDLMF k (by omega) p hp
  intro habove
  obtain ⟨n,hn⟩ := exponent_below habove
  have h0 : 0 < exponent k n := by
    linarith [(exponent_range k n).1, Nat.cast_nonneg (α := ℝ) (chi k)]
  have hu := UpperStrip.smoothUniformBound_mono h0 hn.le (hD n (hinc n))
  have hp1 : 1 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) (chi k)]
  exact ⟨cubeIntegral_memLp_of_smoothUniformBound k (by omega) p hp1 hu (by linarith),
    hu, amplitudeIntegral_memLp_of_smoothUniformBound k p hu⟩

/-- Paper II 5188. The only incidence premise concerns the returned
families at k = 4,…,13. In particular, the chosen powers precede the
mesh, cutoff and differentiation choices in every such family. -/
theorem two_thirteen_reduction :
    ∃ Cnet : ℝ, 0 < Cnet ∧
    ∃ η : ∀ k : ℕ, 4 ≤ k → k ≤ 13 → ℕ → ℝ,
      (∀ k h₄ h₁₃ n, 0 < η k h₄ h₁₃ n ∧
        (1+η k h₄ h₁₃ n)*(exponent k n-1) < surfaceExponent k ∧
        (5 ≤ k → (1+η k h₄ h₁₃ n)*(exponent k n-1) < regularExponent k)) ∧
    ∀ Ap Bp : ℕ → ℕ → ℝ,
    ∃ D : ∀ k : ℕ, 4 ≤ k → k ≤ 13 → ∀ n, Family k (exponent k n) (Ap k n) (Bp k n) Cnet,
      (∀ k h₄ h₁₃ n, physicalIncidence (D k h₄ h₁₃ n)
        (middleLoss k ((1+η k h₄ h₁₃ n)*(exponent k n-1)))) →
      QuadraticUpper.PublishedMockenhauptQuadraticCube →
      PublishedRealSemialgebraicity → PublishedCompactLojasiewicz →
      NecessityAnalyticDLMF.PublishedDLMFMonomial →
      ∀ k : ℕ, 2 ≤ k → k ≤ 13 → ∀ p : ℝ, 0 < p → Conclusion k p := by
  obtain ⟨Cnet,hCnet,h⟩ := four_thirteen_reduction
  choose η hη hs using h
  refine ⟨Cnet,hCnet,η,hη,?_⟩
  intro Ap Bp
  choose D hD using fun k h₄ h₁₃ => hs k h₄ h₁₃ (Ap k) (Bp k)
  refine ⟨D,?_⟩
  intro hinc hPublished hQE hLoj hDLMF k hk hk' p hp
  by_cases h₄ : 4 ≤ k
  · exact hD k h₄ hk' (hinc k h₄ hk') hDLMF p hp
  · exact two_three hPublished hQE hLoj hDLMF k hk (by omega) p hp

#print axioms physical_reduction
#print axioms four_thirteen_reduction
#print axioms two_thirteen_reduction
end PaperII.LowDegrees
