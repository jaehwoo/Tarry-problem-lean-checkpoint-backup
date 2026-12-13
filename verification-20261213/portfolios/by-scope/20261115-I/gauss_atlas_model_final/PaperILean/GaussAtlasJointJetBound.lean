import PaperILean.GaussAtlasExternalData
import PaperILean.CollarPolynomialGrowth

/-! Polynomial endpoint bounds for the original joint output with the external
Taylor coefficients exposed as parameters. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter CollarNet StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology

def parametricAtlasRow (k n j : ℕ) (C Y : FullCoefficients k × Tangent → ℝ) :
    GaussJointInput k (GaussData (2*k)) → ℝ :=
  if j=n then parametricGraph C (readGaussReference k (2*k))
  else parametricScalar j C Y (readGaussSeed k (2*k))

/-- The native joint rows, on the true normalized branches, have a
polynomial uniform bound through the order needed for Jacobian perturbation.
The two inverse pivots are the only implicit conditioning hypotheses. -/
theorem actualGauss_JointJetBound (k n j : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ d : ℕ,
    ∀ (F : FullCoefficients k) (a : GaussData (2*k)) (H : ℝ)
      (C Y : FullCoefficients k × Tangent → ℝ),
      1 ≤ H → ‖((F,a),(0:Tangent))‖ ≤ H → readGaussSeed k (2*k) ((F,a),0)=0 →
      C (F,0)=0 → Y (F,0)=0 →
      ContDiffAt ℝ (2*k+3 : ℕ) C (F,0) → ContDiffAt ℝ (2*k+2 : ℕ) Y (F,0) →
      (∀ᶠ q in 𝓝 (F,(0:Tangent)), physicalScalar n C q=0) →
      (∀ᶠ q in 𝓝 (F,(0:Tangent)), graphDy C q.1 (sectionGaussY Y q.1 q.2)=q.2 0) →
      let κ := normalEquation k (n+1) ((F,0),0)
      let r := fderiv ℝ (graphDy C F) 0 yDirection
      κ ≠ 0 → |κ⁻¹| ≤ H → r ≠ 0 → |r⁻¹| ≤ H →
      ContDiffAt ℝ (2*k+2 : ℕ) (parametricAtlasRow k n j C Y) ((F,a),0) ∧
      JetLE (2*k+2) (parametricAtlasRow k n j C Y) ((F,a),0) (D*H^d) := by
  let N := 2*k+2
  have hN : 1 ≤ N := by dsimp [N]; omega
  obtain ⟨K₀,hK₀,s₀,hBranch⟩ := normalized_actual_branch_JetLE k n N hN
  obtain ⟨hSeed,K₁,hK₁,s₁,hSeedJ⟩ := readGaussSeed_polynomial_bound k (2*k) N
  obtain ⟨hRef,K₂,hK₂,s₂,hRefJ⟩ := readGaussReference_polynomial_bound k (2*k) N
  obtain ⟨K₃,hK₃,s₃,hNormalJ⟩ := normalEquation_JetLE k j N
  let P := fun H : ℝ => K₀*H^s₀+H
  let Bc := fun H : ℝ => implicitBound (P H) (N+1)
  let By := fun H : ℝ => implicitBound (P H+Bc H+1) N
  let M := fun H : ℝ => H+Bc H+By H+K₁*H^s₁+K₂*H^s₂+K₃*H^s₃
  have hP : HasPowerBound P := ((HasPowerBound.const K₀).mul (HasPowerBound.id.pow s₀)).add HasPowerBound.id
  have hBc : HasPowerBound Bc := implicitBound_power hP (N+1)
  have hBy : HasPowerBound By := implicitBound_power ((hP.add hBc).add (HasPowerBound.const 1)) N
  have hM : HasPowerBound M := ((((HasPowerBound.id.add hBc).add hBy).add
    ((HasPowerBound.const K₁).mul (HasPowerBound.id.pow s₁))).add
    ((HasPowerBound.const K₂).mul (HasPowerBound.id.pow s₂))).add
    ((HasPowerBound.const K₃).mul (HasPowerBound.id.pow s₃))
  have hInner : HasPowerBound (fun H => outputJetInnerBound N (M H)) :=
    ((HasPowerBound.const (partitionBound N)).mul hM).mul ((hM.add (HasPowerBound.const 1)).pow N)
  have hGraph : HasPowerBound (fun H => outputJetGraphBound N (M H)) :=
    ((HasPowerBound.const (partitionBound N)).mul hM).mul (((hM.add hInner).add (HasPowerBound.const 1)).pow N)
  have hScalar : HasPowerBound (fun H => outputJetScalarBound N (M H)) :=
    ((HasPowerBound.const (partitionBound N)).mul hM).mul
      ((((hM.add hInner).add hGraph).add (HasPowerBound.const 1)).pow N)
  obtain ⟨D,hD,d,hD'⟩ := hInner.add hScalar
  refine ⟨D+1,by linarith,d,?_⟩
  intro F a H C Y hH hq hSeed0 hC0 hY0 hC hY hCroot hYroot κ r hκ hκH hr hrH
  have hFn : ‖F‖ ≤ H := ((norm_fst_le ((F,a) : GaussParameters k _)).trans
    (norm_fst_le (((F,a),(0:Tangent)) : GaussJointInput k _))).trans hq
  have hNn : ‖(((F,(0:Tangent)),(0:ℝ)))‖ ≤ H := by simpa using hFn
  have h0 : 1 ≤ P H := by
    dsimp only [P]
    have hnonneg : 0 ≤ K₀*H^s₀ := by positivity
    linarith
  have hbC : 1 ≤ Bc H := one_le_implicitBound h0 (N+1)
  have hbY : 1 ≤ By H := one_le_implicitBound (by linarith) N
  have hPos₁ : 0 ≤ K₁*H^s₁ := by positivity
  have hPos₂ : 0 ≤ K₂*H^s₂ := by positivity
  have hPos₃ : 0 ≤ K₃*H^s₃ := by positivity
  have hMH : H ≤ M H := by dsimp only [M]; linarith
  have hM1 := hH.trans hMH
  have hi : 1 ≤ outputJetInnerBound N (M H) := by
    apply one_le_mul_of_one_le_of_one_le
    · exact one_le_mul_of_one_le_of_one_le (one_le_partitionBound N) hM1
    · exact one_le_pow₀ (by linarith)
  have hg : 1 ≤ outputJetGraphBound N (M H) := by
    apply one_le_mul_of_one_le_of_one_le
    · exact one_le_mul_of_one_le_of_one_le (one_le_partitionBound N) hM1
    · exact one_le_pow₀ (by linarith)
  have hs : 1 ≤ outputJetScalarBound N (M H) := by
    apply one_le_mul_of_one_le_of_one_le
    · exact one_le_mul_of_one_le_of_one_le (one_le_partitionBound N) hM1
    · exact one_le_pow₀ (by linarith)
  have hMaj : outputJetInnerBound N (M H)+outputJetScalarBound N (M H) ≤ (D+1)*H^d :=
    ((le_abs_self _).trans (hD' H hH)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨hCJ,hYJ⟩ := hBranch F C Y H hH hFn hC0 hY0 hC hY hCroot hYroot hκ hκH hr hrH
  have hCl : ContDiffAt ℝ (N : ℕ) C (F,0) := hC.of_le (coe_order_le (Nat.le_succ N))
  have hCJu : JetLE N C (F,0) (M H) := (hCJ.lower (Nat.le_succ N)).mono
    (show Bc H ≤ M H by dsimp only [M]; linarith)
  have hYJu : JetLE N Y (F,0) (M H) := hYJ.mono (show By H ≤ M H by dsimp only [M]; linarith)
  unfold parametricAtlasRow
  split
  · obtain ⟨hRg,hRgJ⟩ := parametricGraph_JetLE N C (readGaussReference k (2*k)) F a (M H)
      hM1 (hq.trans hMH) (readGaussReference_center k (2*k) F a) hRef.contDiffAt
      ((hRefJ H hH _ hq).mono (show K₂*H^s₂ ≤ M H by dsimp only [M]; linarith)) hCl hCJu
    exact ⟨hRg,hRgJ.mono (le_trans (by linarith) hMaj)⟩
  · obtain ⟨hSg,hSgJ⟩ := parametricScalar_JetLE N j C Y (readGaussSeed k (2*k)) F a (M H)
      hM1 (hq.trans hMH) hSeed0 hSeed.contDiffAt
      ((hSeedJ H hH _ hq).mono (show K₁*H^s₁ ≤ M H by dsimp only [M]; linarith))
      hY0 hY hYJu hC0 hCl hCJu
      ((hNormalJ H hH _ hNn).mono (show K₃*H^s₃ ≤ M H by dsimp only [M]; linarith))
    exact ⟨hSg,hSgJ.mono (le_trans (by linarith) hMaj)⟩

end PaperI.GaussAtlas
