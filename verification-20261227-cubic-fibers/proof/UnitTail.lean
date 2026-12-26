import ResolvedTail

/-! II716. Fix the integration-by-parts order first. The constant in
the large-linear estimate depends on the cutoffs and the order only
once all derivatives through that order have norm at most one. -/
open PaperI PaperII.Adaptive PaperII.CubicLocalComparison
open scoped Classical Matrix.L2OpNorm
noncomputable section
namespace PaperII.AdaptiveTail

variable {X : Set PhysicalSpace} {θ l u : ℝ}

theorem unit_tail (X U : Set PhysicalSpace) (C₀ b : ℝ) (hC₀ : 2 ≤ C₀) (hb : 0 < b)
    (C : ℕ → ℝ) (N : ℕ) (hM : 0 ≤ C N * 1) :
    let q := parameters X C₀ b (C N * 1) hC₀ hb hM
    ∃ D : ℝ, 0 < D ∧
    ∀ (a : PhysicalSpace → ℂ), SmoothCompactAmplitude a → CN a N 1 →
    ∀ (CX R K θ l : ℝ) (_ : q.K₀ ≤ K) (_ : 1 ≤ Real.log (CX * R)),
    let L := cubicRegularization CX C₀ R K
    ∀ (hL : 0 < L) (g : Grid θ l (topRadius b L (cubicThreshold K)) X),
    Resolution g U a C R L hL (cubicThreshold K) b →
    ∀ (P : CoefficientSpace 3), coefficientEuclideanNorm P ≤ 2*R →
    (∀ x ∈ X, total P x (minimizingFrame P x L hL) ≤ 20) →
    ∀ {δ : Type*} [Fintype δ] [DecidableEq δ] (shape : g.Key → δ),
    let s := chosen g L hL K b P
    ‖amplitudeIntegral a P - fullGroups g.family s shape (parents g U a s) K P‖ ≤
      D * (K ^ ((1:ℝ)/12) / Real.log (CX * R)) ^ (-(N : ℤ)) := by
  intro q
  obtain ⟨D,hD,ht⟩ := adaptive_linear_tail q N
  refine ⟨D,hD,?_⟩
  intro a ha hd CX R K t l hK hw L hL g hres P hP hjets δ _ _ shape s
  let j := g.label bump
  obtain ⟨hloc,hcut,_,_,hr⟩ := hres
  obtain ⟨hmem,hpieces,hm,_,hder⟩ := hr P hP
  have hs : s ⊆ g.family := fun i hi => (hmem i hi).1
  refine ht g.family s shape (parents g U a s) (fun x => minimizingFrame P x L hL)
    a (Adaptive.cutoff j) 1 K R CX P hK hw hs ha.2 ?_ hpieces.reconstruction
    (hm.trans (le_max_right _ _))
  intro i hi
  obtain ⟨hiJ,hpass,hf,hg⟩ := hmem i hi
  obtain ⟨hx,_,_,_,hu⟩ := hloc i hiJ
  have jet := (total_eq P (j i).c _).symm.trans_le (hjets _ hx)
  refine ⟨relative_two _ _ (hf.trans (by norm_num)), relative_two _ _ hg, jet,
    scale_pos g.hu i.1, ?_, ?_, (hpieces.smooth i).1, ?_, hcut i, ?_⟩
  · change b/radiusFactor * Real.sqrt L /
        (eta K + minimizingNorm L hL 3 (P,(j i).c)) ≤ (j i).ρ
    rw [thresholds]
    refine le_trans (le_of_eq ?_) hpass.2.1
    unfold radius
    ring
  · change (j i).ρ ≤ b * Real.sqrt L / eta K
    rw [thresholds]
    exact hu
  · intro x
    rw [one_mul]
    exact hpieces.domination i x
  · intro z n hn
    exact hder N 1 hd i hi n hn z

#print axioms unit_tail

theorem unit_resolution (U X : Set PhysicalSpace) (hU : Bornology.IsBounded U)
    (hX : Bornology.IsBounded X)
    (he : ∀ x ∈ U, ∀ y, physicalEuclideanNorm (y-x) ≤ 1 → y ∈ X)
    (CX C₀ : ℝ) (hx : 2 ≤ CX) (hc : 2 ≤ C₀)
    (b c₁ : ℝ) (hb : 0 < b) (hb' : b ≤ radiusCap)
    (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ coreRatio) (N : ℕ) :
    ∃ (K₀ A a₀ : ℝ) (C : ℕ → ℝ) (D : ℝ),
    1 ≤ K₀ ∧ 0 < A ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ (∀ N, 0 < C N) ∧ 0 < D ∧
    ∀ (R K : ℝ), 2 ≤ R → K₀ ≤ K →
    let L := cubicRegularization CX C₀ R K
    let η := cubicThreshold K
    let l := bottom b L
    let u := topRadius b L η
    ∃ (hL : 0 < L) (g : Grid (precision c₁ L K) l u X),
      0 < l ∧ l ≤ u ∧ u ≤ 1 ∧
      ((bins l u).card : ℝ) ≤ (Real.log (1+20) + Real.log K / 3) / Real.log 2 + 1 ∧
      g.L = a₀/R ∧ g.Orientation A ∧
      ∀ a : Amplitude, tsupport a.val ⊆ U → CN a.val N 1 →
        Resolution g U a.val C R L hL η b ∧
        ∀ (P : CoefficientSpace 3), coefficientEuclideanNorm P ≤ 2*R →
        ∀ {δ : Type*} [Fintype δ] [DecidableEq δ] (shape : g.Key → δ),
        let s := chosen g L hL K b P
        ‖amplitudeIntegral a.val P - fullGroups g.family s shape (parents g U a.val s) K P‖ ≤
          D * (K ^ ((1:ℝ)/12) / Real.log (CX * R)) ^ (-(N : ℤ)) := by
  obtain ⟨C,A,hC,hA,hgrid⟩ := adaptive_partition
  obtain ⟨a₀,K₁,ha₀,ha₀',h₁,hg⟩ := hgrid U X hU hX he CX C₀ hx hc
  obtain ⟨K₂,_,hj⟩ := uniform_total X hX CX C₀ hx hc
  let K₃ := (parameters X C₀ b 0 hc hb le_rfl).K₀
  obtain ⟨D,hD,ht⟩ := unit_tail X U C₀ b hc hb C N (mul_nonneg (hC N).le zero_le_one)
  refine ⟨max K₁ (max K₂ K₃),A,a₀,C,D,h₁.trans (le_max_left _ _),hA,ha₀,ha₀',hC,hD,?_⟩
  intro R K hR hK L η l u
  obtain ⟨hK₁,hK'⟩ := max_le_iff.mp hK
  obtain ⟨hK₂,hK₃⟩ := max_le_iff.mp hK'
  obtain ⟨hL,g,hl,hlu,hu,hbins,hlen,hor,hres⟩ := hg b c₁ hb hb' hc₁ hc₁' R K hR hK₁
  refine ⟨hL,g,hl,hlu,hu,hbins,hlen,hor,?_⟩
  intro a hau hd
  have ha := hres a.val a.property hau
  refine ⟨ha,?_⟩
  intro P hP δ _ _ shape
  exact ht a.val a.property hd CX R K _ _ hK₃ (log_lower hx hR) hL g ha P hP
    (fun x h => hj R K hR hK₂ P hP x h _ (minimizingFrame_is_minimum P x L hL)) shape

#print axioms unit_resolution
end PaperII.AdaptiveTail
