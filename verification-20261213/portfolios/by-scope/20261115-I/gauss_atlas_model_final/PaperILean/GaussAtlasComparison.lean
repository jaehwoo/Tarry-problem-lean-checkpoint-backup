import PaperILean.GaussAtlasJointJetBound
import PaperILean.GaussAtlasTensorStability

/-! The actual Jacobian entries are uniformly polynomially Lipschitz along
normalized coefficient and external-data comparisons. Their coefficient
slots never differentiate the external parameters. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Set CollarNet StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology BigOperators

private theorem spatialSlot_norm (i j : ℕ) (s : Fin (i+j)) : ‖spatialSlots i j s‖ ≤ 1 := by
  unfold spatialSlots
  split <;>
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr <;>
    intro l <;> fin_cases l <;> simp

private theorem mixedSlots_product {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : ℕ) (R : E) : (∏ s : Fin (i+j+1), ‖mixedSlots i j R s‖) ≤ ‖R‖ := by
  rw [Fin.prod_univ_succ]
  change ‖(R,(0:Tangent))‖ * (∏ l : Fin (i+j), ‖((0:E),spatialSlots i j l)‖) ≤ ‖R‖
  simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg R),max_eq_right (norm_nonneg (spatialSlots _ _ _))]
  apply mul_le_of_le_one_right (norm_nonneg R)
  calc
    _ ≤ ∏ _ : Fin (i+j), (1 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun ii _ => spatialSlot_norm i j ii)
    _ = 1 := by simp

private theorem TaylorFactor_nonneg (i j : ℕ) : 0 ≤ ((i.factorial : ℝ)*(j.factorial : ℝ))⁻¹ := by
  positivity

private theorem TaylorFactor_le_one (i j : ℕ) : ((i.factorial : ℝ)*(j.factorial : ℝ))⁻¹ ≤ 1 := by
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos i) (by exact_mod_cast Nat.factorial_pos j))

def ambientTaylorJacobianEntry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E × Tangent → ℝ) (i j : ℕ) (q R : E) : ℝ :=
  fderiv ℝ (fun P => spatialTaylorCoeff i j (fun u => S (P,u))) q R

theorem ambientTaylorJacobianEntry_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E × Tangent → ℝ) (i j : ℕ) (q R : E) (B : ℝ)
    (hS : ContDiffAt ℝ (i+j+1 : ℕ) S (q,0))
    (hB : ‖iteratedFDeriv ℝ (i+j+1) S (q,0)‖ ≤ B) :
    |ambientTaylorJacobianEntry S i j q R| ≤ B * ‖R‖ := by
  unfold ambientTaylorJacobianEntry
  rw [mixedTaylor_coefficient_tensor S q R i j hS,
    abs_mul,abs_of_nonneg (TaylorFactor_nonneg i j),← Real.norm_eq_abs]
  calc
    _ ≤ ‖iteratedFDeriv ℝ (i+j+1) S (q,0) (mixedSlots i j R)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (TaylorFactor_le_one i j)
    _ ≤ ‖iteratedFDeriv ℝ (i+j+1) S (q,0)‖ * (∏ s, ‖mixedSlots i j R s‖) :=
      (iteratedFDeriv ℝ (i+j+1) S (q,0)).le_opNorm _
    _ ≤ _ := mul_le_mul hB (mixedSlots_product i j R)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans hB)

theorem ambientTaylorJacobianEntry_lipschitz {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E × Tangent → ℝ) (i j : ℕ) (K : Set E) (hK : Convex ℝ K) (B : ℝ)
    (hS : ∀ F ∈ K, ContDiffAt ℝ (i+j+2 : ℕ) S (F,0))
    (hB : ∀ F ∈ K, ‖iteratedFDeriv ℝ (i+j+2) S (F,0)‖ ≤ B)
    (q q' R : E) (hq : q ∈ K) (hq' : q' ∈ K) :
    |ambientTaylorJacobianEntry S i j q' R - ambientTaylorJacobianEntry S i j q R| ≤ B * ‖q'-q‖ * ‖R‖ := by
  let ell := ((i.factorial : ℝ)*(j.factorial : ℝ))⁻¹
  let T := iteratedFDeriv ℝ (i+j+1) S (q',0) - iteratedFDeriv ℝ (i+j+1) S (q,0)
  let u := mixedSlots i j R
  have hT : ‖T‖ ≤ B * ‖q'-q‖ := parameterTensor_lipschitz S (i+j+1) K hK B hS hB q q' hq hq'
  have hentry (v : E) (hv : v ∈ K) : ambientTaylorJacobianEntry S i j v R =
      ell * iteratedFDeriv ℝ (i+j+1) S (v,0) u :=
    mixedTaylor_coefficient_tensor S v R i j ((hS v hv).of_le (coe_order_le (by omega)))
  rw [hentry q hq,hentry q' hq',← mul_sub]
  change |ell * T u| ≤ _
  rw [abs_mul,abs_of_nonneg (TaylorFactor_nonneg i j),← Real.norm_eq_abs]
  calc
    _ ≤ ‖T u‖ := mul_le_of_le_one_left (norm_nonneg _) (TaylorFactor_le_one i j)
    _ ≤ ‖T‖ * (∏ s, ‖u s‖) := T.le_opNorm u
    _ ≤ B * ‖q'-q‖ * ‖R‖ := mul_le_mul hT (mixedSlots_product i j R)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans hT)

/-- The normalized comparison set preserves the source branch and its pivots.
It may be confined to a slice while the atlas entries still differentiate
transverse coefficient directions at every comparison point. -/
structure NormalizedGaussComparison (k n : ℕ) (C Y : FullCoefficients k × Tangent → ℝ)
    (H : ℝ) (K : Set (GaussParameters k (GaussData (2*k)))) : Prop where
  convex : Convex ℝ K
  Hbound : 1 ≤ H
  parameters : ∀ q ∈ K, ‖(q,(0:Tangent))‖ ≤ H
  seedCenter : ∀ q ∈ K, readGaussSeed k (2*k) (q,0) = 0
  graphCenter : ∀ q ∈ K, C (q.1,0) = 0
  gaussCenter : ∀ q ∈ K, Y (q.1,0) = 0
  graphSmooth : ∀ q ∈ K, ContDiffAt ℝ (2*k+3 : ℕ) C (q.1,0)
  gaussSmooth : ∀ q ∈ K, ContDiffAt ℝ (2*k+2 : ℕ) Y (q.1,0)
  graphRoot : ∀ q ∈ K, ∀ᶠ v in 𝓝 (q.1,(0:Tangent)), physicalScalar n C v = 0
  gaussRoot : ∀ q ∈ K, ∀ᶠ v in 𝓝 (q.1,(0:Tangent)),
    graphDy C v.1 (sectionGaussY Y v.1 v.2) = v.2 0
  normalNonzero : ∀ q ∈ K, normalEquation k (n+1) ((q.1,0),0) ≠ 0
  normalInverse : ∀ q ∈ K, |(normalEquation k (n+1) ((q.1,0),0))⁻¹| ≤ H
  curvatureNonzero : ∀ q ∈ K, fderiv ℝ (graphDy C q.1) 0 yDirection ≠ 0
  curvatureInverse : ∀ q ∈ K, |(fderiv ℝ (graphDy C q.1) 0 yDirection)⁻¹| ≤ H

theorem actual_parametric_entry_lipschitz (k n j : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ d : ℕ,
    ∀ (C Y : FullCoefficients k × Tangent → ℝ) (H : ℝ)
      (K : Set (GaussParameters k (GaussData (2*k)))),
      NormalizedGaussComparison k n C Y H K →
      ∀ (i l : ℕ), i+l ≤ 2*k →
      ∀ q ∈ K, ∀ q' ∈ K, ∀ R : FullCoefficients k,
        let S := parametricAtlasRow k n j C Y
        |ambientTaylorJacobianEntry S i l q' (R,0) - ambientTaylorJacobianEntry S i l q (R,0)| ≤
          D*H^d * ‖q'-q‖ * ‖R‖ := by
  obtain ⟨D,hD,d,h⟩ := actualGauss_JointJetBound k n j
  refine ⟨D,hD,d,?_⟩
  intro C Y H K hK i l hdeg q hq q' hq' R
  have hall (v : GaussParameters k (GaussData (2*k))) (hv : v ∈ K) :=
    h v.1 v.2 H C Y hK.Hbound (hK.parameters v hv) (hK.seedCenter v hv)
      (hK.graphCenter v hv) (hK.gaussCenter v hv) (hK.graphSmooth v hv) (hK.gaussSmooth v hv)
      (hK.graphRoot v hv) (hK.gaussRoot v hv) (hK.normalNonzero v hv) (hK.normalInverse v hv)
      (hK.curvatureNonzero v hv) (hK.curvatureInverse v hv)
  let S := parametricAtlasRow k n j C Y
  have hN : i+l+2 ≤ 2*k+2 := by omega
  have hh := ambientTaylorJacobianEntry_lipschitz S i l K hK.convex (D*H^d)
    (fun v hv => (hall v hv).1.of_le (coe_order_le hN)) (fun v hv => (hall v hv).2 _ hN)
    q q' (R,0) hq hq'
  simpa [Prod.norm_def,max_eq_left (norm_nonneg R)] using hh

end PaperI.GaussAtlas
