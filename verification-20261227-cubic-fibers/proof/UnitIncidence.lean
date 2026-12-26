import MeshEstimate
import MeshJetCoordinates

/-! Paper II, II716. Choose the same incidence constant on the entire unit class.
II636–645(i). Constants and loss exponents are fixed before
R, K, the mesh, either of the two jet classes, and the coarse shape. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.Regular PaperII.CubicLocalComparison MeasureTheory
open scoped Classical
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}

open PaperII.CubicThresholds

theorem unit_incidence (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (X : Set PhysicalSpace) (hX : Bornology.IsBounded X) (CX C₀ : ℝ) (hx : 2 ≤ CX) (hc : 2 ≤ C₀)
    (b c₁ : ℝ) (hb : 0 < b) (hb' : b ≤ radiusCap) (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ coreRatio) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ A : ℕ, 0 < A ∧
    ∀ p : ℝ, 1 ≤ p → ∃ I : ℝ, 0 ≤ I ∧
    ∀ a : Amplitude, (∀ x, ‖a.val x‖ ≤ 1) →
    ∀ R K : ℝ, 2 ≤ R → K₀ ≤ K →
    let L := cubicRegularization CX C₀ R K
    let η := cubicThreshold K
    ∀ (hL : 0 < L) (g : Grid (precision c₁ L K) (bottom b L) (topRadius b L η) X)
      (U : Set PhysicalSpace) (C : ℕ → ℝ), Resolution g U a.val C R L hL η b →
    ∀ (above : Bool) (d : Fin 3 → ℝ),
      let M := incidence g U a.val L hL K b above d
      Integrable (fun P => M P ^ p) (shell R) ∧
      (∫ P, M P ^ p ∂shell R) ≤
        (I * K^(scaleK A p) * Real.log (CX*R)^(scaleLog A p)) *
          Z (coarseKeys g d) (g.label bump) a.val 1 := by
  obtain ⟨K₀,c,h₀,hc',A,hA,hj⟩ := regular_hits hQE hLoj X hX CX C₀ hx hc
  obtain ⟨r,hr⟩ := isBounded_iff_forall_norm_le.mp hX
  obtain ⟨Q,W₀,hQ,hW,hm⟩ := moment_on_grid (max 1 r) jetCap (le_max_left _ _) jetCap_ge
  refine ⟨K₀,h₀,A,hA,?_⟩
  intro p hp
  let T := (1:ℝ)
  have hT : 0 ≤ T := zero_le_one
  refine ⟨coefficient T Q W₀ C₀ b c₁ c A p,mul_nonneg (Real.rpow_nonneg
    (price_nonneg A hT hQ hc hb hc₁ hc') _) hW,?_⟩
  intro a ha R K hR hK L η hL g U C hres above d M
  have hk := h₀.trans hK
  obtain ⟨_,_,_,_,ht,hl,hl',hu,_⟩ := parameter_bounds CX C₀ R K b c₁ hx hc hR hk hb
    (hb'.trans (by norm_num [radiusCap])) hc₁
  obtain ⟨hs,hs'⟩ := jetFloor_bounds A hc' hL hk
  have hreg (i : g.Key) (_hi : i ∈ coarseKeys g d) (P : CoefficientSpace 3)
      (hP : P ∈ localized g U a.val L hL K b R above i) :
      regularAt g i P K jetCap (jetFloor c A L K) :=
    hj R K hR hK g U a.val hL b C hres above i P hP (labelSides g i) rfl
  obtain ⟨hi,hmo⟩ := hm g U a.val L hL K b R _ T p above d
    (fun x hx' => (hr x hx').trans (le_max_right _ _)) hl hl' hu
    (ht.trans (hc₁'.trans (by norm_num [coreRatio]))) hk hs hs' hT ha hp hreg
  refine ⟨hi,hmo.trans (mul_le_mul_of_nonneg_right
    (scaled_incidence T Q W₀ CX C₀ R K b c₁ c A p hT hQ hW hx hc hR hk hb hc₁ hc' hp) ?_)⟩
  unfold Z
  exact Finset.sum_nonneg fun i _ => mul_nonneg (weight_pos g a.val i)
    (inv_nonneg.mpr (pow_nonneg (g.label bump i).B.property.le 15))

#print axioms unit_incidence

end PaperII.CubicSum
