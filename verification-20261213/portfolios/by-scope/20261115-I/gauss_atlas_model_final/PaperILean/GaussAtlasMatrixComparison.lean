import PaperILean.GaussAtlasFiniteJacobian

/-! Uniform stability of the entire Gauss coefficient matrix, including all
parent and graph columns and with the model input basis held fixed. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Set CollarNet StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open scoped Topology BigOperators

theorem externalGaussJacobian_uniform_bounds (k n : ℕ) (w : Bool) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ d : ℕ,
      ∀ (C Y : FullCoefficients k × Tangent → ℝ) (H : ℝ)
        (K : Set (GaussParameters k (GaussData (2*k)))),
      NormalizedGaussComparison k n C Y H K →
      ∀ q ∈ K, ∀ q' ∈ K, ∀ (V : FullIndex k → FullCoefficients k) (a : Rows k) (c : FullIndex k),
        |externalGaussJacobian k n w C Y q V a c| ≤ D*H^d*‖V c‖ ∧
        |externalGaussJacobian k n w C Y q' V a c - externalGaussJacobian k n w C Y q V a c| ≤
          D*H^d*‖q'-q‖*‖V c‖ := by
  classical
  choose D hD d h using fun a : Rows k => actualGauss_JointJetBound k n a.1.val
  let Ctot := 1 + ∑ a : Rows k, D a
  let dtot := ∑ a : Rows k, d a
  have hCtot : 1 ≤ Ctot := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => zero_le_one.trans (hD a))
  refine ⟨Ctot,hCtot,dtot,?_⟩
  intro C Y H K hK q hq q' hq' V a c
  let i := (rowPair w a).1
  let j := (rowPair w a).2
  have hdeg : i+j ≤ 2*k := rowPair_totalOrder w a
  let S := parametricAtlasRow k n a.1.val C Y
  have hall (v : GaussParameters k (GaussData (2*k))) (hv : v ∈ K) :=
    h a v.1 v.2 H C Y hK.Hbound (hK.parameters v hv) (hK.seedCenter v hv)
      (hK.graphCenter v hv) (hK.gaussCenter v hv) (hK.graphSmooth v hv) (hK.gaussSmooth v hv)
      (hK.graphRoot v hv) (hK.gaussRoot v hv) (hK.normalNonzero v hv) (hK.normalInverse v hv)
      (hK.curvatureNonzero v hv) (hK.curvatureInverse v hv)
  have hC : D a ≤ Ctot := (Finset.single_le_sum
    (f := D) (fun b _ => zero_le_one.trans (hD b)) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hd : d a ≤ dtot := Finset.single_le_sum (f := d) (fun b _ => Nat.zero_le (d b)) (Finset.mem_univ a)
  have hpow : D a * H^(d a) ≤ Ctot*H^dtot := mul_le_mul hC (pow_le_pow_right₀ hK.Hbound hd)
    (by have := hK.Hbound; positivity) (zero_le_one.trans hCtot)
  have hJ (v : GaussParameters k (GaussData (2*k))) (hv : v ∈ K) :
      JetLE (2*k+2) S (v,0) (Ctot*H^dtot) := (hall v hv).2.mono hpow
  have hs₁ (v : GaussParameters k (GaussData (2*k))) (hv : v ∈ K) :
      ContDiffAt ℝ (i+j+1 : ℕ) S (v,0) := (hall v hv).1.of_le (coe_order_le (by omega))
  have hs₂ (v : GaussParameters k (GaussData (2*k))) (hv : v ∈ K) :
      ContDiffAt ℝ (i+j+2 : ℕ) S (v,0) := (hall v hv).1.of_le (coe_order_le (by omega))
  have h1 := ambientTaylorJacobianEntry_le S i j q (V c,0) (Ctot*H^dtot) (hs₁ q hq)
    (hJ q hq _ (by omega))
  have h2 := ambientTaylorJacobianEntry_lipschitz S i j K hK.convex (Ctot*H^dtot) hs₂
    (fun v hv => hJ v hv _ (by omega)) q q' (V c,0) hq hq'
  have hnorm : ‖(V c,(0 : GaussData (2*k)))‖ = ‖V c‖ := by simp
  rw [hnorm] at h1 h2
  exact ⟨h1,h2⟩

/-- Complete actual Jacobian determinant in an explicitly sized neighborhood
of a good model. Only conditioned branch data and the computed model lower
bound enter the comparison. -/
theorem externalGaussJacobian_stable (k n : ℕ) (w : Bool) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ d : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∃ t : ℕ,
      ∀ (C Y : FullCoefficients k × Tangent → ℝ) (H : ℝ)
        (K : Set (GaussParameters k (GaussData (2*k)))),
      NormalizedGaussComparison k n C Y H K →
      ∀ q₀ ∈ K, ∀ q ∈ K, ∀ (V : FullIndex k → FullCoefficients k) (Q δ : ℝ),
      1 ≤ Q → (∀ c, ‖V c‖ ≤ Q) → 0 < δ →
      δ ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k n w C Y q₀ V)| →
      let B := D*H^d*Q
      ‖q-q₀‖ ≤ min 1 (δ/(2*T*(B+1)^t))/B →
      δ/2 ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k n w C Y q V)| := by
  obtain ⟨D,hD,d,hM⟩ := externalGaussJacobian_uniform_bounds k n w
  obtain ⟨T,hT,t,hS⟩ := determinant_stable_on_entry_box (Rows k)
  refine ⟨D,hD,d,T,hT,t,?_⟩
  intro C Y H K hK q₀ hq₀ q hq V Q δ hQ hV hδ hBase B hDist
  have hH := hK.Hbound
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hH)) hQ
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hh₀ := hM C Y H K hK q₀ hq₀ q hq V
  have hBaseBound (a c : Rows k) :
      |(externalGaussJacobian k n w C Y q₀ V).submatrix id (coefficientGauge k) a c| ≤ B := by
    exact (hh₀ a (coefficientGauge k c)).1.trans (mul_le_mul_of_nonneg_left (hV _) (by positivity))
  let ε := B*‖q-q₀‖
  have hε : 0 ≤ ε := mul_nonneg hB0.le (norm_nonneg _)
  have hε' : ε ≤ min 1 (δ/(2*T*(B+1)^t)) := by
    have h := (le_div_iff₀ hB0).mp hDist
    simpa only [ε,mul_comm] using h
  have hε1 : ε ≤ 1 := hε'.trans (min_le_left _ _)
  have hSmall : T*(B+1)^t*ε ≤ δ/2 := by
    have hh : 0 < 2*T*(B+1)^t := by positivity
    have h := (le_div_iff₀ hh).mp (hε'.trans (min_le_right _ _))
    nlinarith only [h]
  have hDifference (a c : Rows k) :
      |(externalGaussJacobian k n w C Y q V).submatrix id (coefficientGauge k) a c -
       (externalGaussJacobian k n w C Y q₀ V).submatrix id (coefficientGauge k) a c| ≤ ε := by
    calc
      _ ≤ D*H^d*‖q-q₀‖*‖V (coefficientGauge k c)‖ := (hh₀ a (coefficientGauge k c)).2
      _ ≤ D*H^d*‖q-q₀‖*Q := mul_le_mul_of_nonneg_left (hV _) (by positivity)
      _ = ε := by dsimp only [ε,B]; ring
  exact hS _ _ B δ ε hB hδ hε hε1 hSmall hBase hBaseBound hDifference

end PaperI.GaussAtlas
