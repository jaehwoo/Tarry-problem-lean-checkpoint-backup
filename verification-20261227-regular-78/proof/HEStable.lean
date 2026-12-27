import HEDiagonal

/-! II1477. The omitted coordinates of the limiting block matrix may vary.
The perturbation radius is chosen after the common coordinate bound. -/
noncomputable section
namespace PaperII.Finite78
open PaperI
local instance (m : ℕ) : DecidableEq (MonomialIndex m) := Classical.decEq _

abbrev Nodes (i : ℕ) := Fin (samples i) → Fin 6 → ℝ

def restrictTo (i : ℕ) (g : ℕ → Fin 6 → ℝ) : Nodes i := fun t => g t.val

def extendFrom (i : ℕ) (g : Nodes i) (t : ℕ) : Fin 6 → ℝ :=
  if h : t < samples i then g ⟨t,h⟩ else 0

def value (k i : ℕ) (g : Nodes i) : ℝ :=
  (sampleMatrix k i (extendFrom i g)).det

theorem restrict_value {k i : ℕ} (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22)
    (g : ℕ → Fin 6 → ℝ) : value k i (restrictTo i g) = (sampleMatrix k i g).det := by
  unfold value
  congr 1
  funext r j
  simp only [sampleMatrix, extendFrom, dif_pos (sample_lt k i hk hi r), restrictTo]

theorem continuous_entry {k : ℕ} (ν μ : MonomialIndex k) :
    Continuous (fun g : Fin 6 → ℝ => SamplingScaling.entry k
      (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ) := by
  have h := MvPolynomial.continuous_eval (p :=
    OriginalHaarOrbitPolynomial.orbitPolynomial (Pi.single μ 1) ν)
  simpa only [source_entry_eq_pullback,OriginalHaarOrbitPolynomial.orbitPolynomial_eval] using h

theorem continuous_value (k i : ℕ) : Continuous (value k i) := by
  have ht (t : ℕ) : Continuous (fun g : Nodes i => extendFrom i g t) := by
    by_cases h : t < samples i
    · simp only [extendFrom,dif_pos h]
      exact continuous_apply _
    · simp only [extendFrom,dif_neg h]
      exact continuous_const
  exact (SVChart.continuous_det_function _).comp (show
    Continuous (fun g : Nodes i => sampleMatrix k i (extendFrom i g)) from
      continuous_pi fun r => continuous_pi fun j =>
        (continuous_entry (literalRows k i r).2 (inputIndex k j)).comp (ht (literalRows k i r).1))

theorem coord_norm {i : ℕ} {B : ℝ} (hB : 0 ≤ B) (g : ℕ → Fin 6 → ℝ)
    (hg : ∀ t < samples i, ∀ a, |g t a| ≤ B) :
    ‖restrictTo i g‖ ≤ B := by
  exact (pi_norm_le_iff_of_nonneg hB).mpr fun t =>
    (pi_norm_le_iff_of_nonneg hB).mpr fun a => by
      rw [Real.norm_eq_abs]; exact hg _ t.isLt a

def Stable (k i : ℕ) (B ε : ℝ) : Prop :=
  ∀ g h : ℕ → Fin 6 → ℝ, (∀ t < samples i, BlockAgreement i (g t) (modelR i t)) →
    (∀ t < samples i, ∀ a, |g t a| ≤ B) →
    (∀ t < samples i, ∀ a, |h t a - g t a| ≤ ε) →
    |((rationalMinor k i).det : ℝ)| / 2 ≤ |(sampleMatrix k i h).det|

theorem near_blocks {k i : ℕ} (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22)
    (hm : CompleteMinor k i) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ Stable k i B ε := by
  have hF := (isCompact_closedBall (0 : Nodes i) (B+1)).uniformContinuousOn_of_continuous
    (continuous_value k i).continuousOn
  let c : ℝ := |((rationalMinor k i).det : ℝ)| / 2
  have hc : 0 < c := by
    unfold c
    rw [det_cast]
    exact div_pos (abs_pos.mpr hm.nonsingular) (by norm_num)
  obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuousOn_iff.mp hF c hc
  refine ⟨min 1 (δ/2), by positivity, ?_⟩
  intro g h ha hg hh
  have hn := coord_norm hB g hg
  have he : ‖restrictTo i h - restrictTo i g‖ ≤ min 1 (δ/2) :=
    coord_norm (by positivity) (fun t a => h t a - g t a) hh
  have h₁ : restrictTo i g ∈ Metric.closedBall 0 (B+1) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith
  have h₂ : restrictTo i h ∈ Metric.closedBall 0 (B+1) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have hq := norm_sub_norm_le (restrictTo i h) (restrictTo i g)
    linarith [he.trans (min_le_left _ _)]
  have hdist : dist (restrictTo i h) (restrictTo i g) < δ := by
    rw [dist_eq_norm]
    linarith [he.trans (min_le_right _ _)]
  have hb := hf _ h₂ _ h₁ hdist
  rw [Real.dist_eq,restrict_value hk hi,restrict_value hk hi,(same_blocks hk hi hm g ha).1] at hb
  have hrev := abs_sub_abs_le_abs_sub ((rationalMinor k i).det : ℝ) (sampleMatrix k i h).det
  rw [abs_sub_comm] at hb
  unfold c at hb
  linarith only [hb,hrev]

#print axioms restrict_value
#print axioms continuous_entry
#print axioms continuous_value
#print axioms coord_norm
#print axioms near_blocks
end PaperII.Finite78
end

