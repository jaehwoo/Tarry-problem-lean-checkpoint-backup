import PaperILean.GaussAtlasQuadraticModel
import PaperILean.GaussAtlasConstraintSpace
import PaperILean.OriginalGaussRQStoppedModel
import PaperILean.ParentLiftConstantFree

/-! The centered stopped comparator of the original Gauss strip has the
same complete coefficient gauge and exact physical slice as the atlas. -/

noncomputable section
namespace PaperI.GaussAtlas

open Set MvPolynomial StrongAtlas StrongAtlasActualConstantColumn FullParentCore
open StrongAtlasFixedInjectivity (rowExponent)
open StrongAtlasFixedQuotientInterfaces (zeroIndex nonconstantIndexEquiv)
open StrongAtlasFixedQuotientAlgebra (zeroInsert zeroInsert_at zeroInsert_complement)
open IteratedNormalFiltrationBasis (FullIndex)
open scoped BigOperators

/-- Insert only the omitted global constant in the original monomial gauge. -/
def stoppedAtlasCoefficients (k : ℕ) : CoefficientSpace k →L[ℝ] FullCoefficients k :=
  (zeroInsertContinuous k).comp (ParentLift.coefficientsInDegree k : CoefficientSpace k →L[ℝ] NonconstantCoefficients k)

theorem stoppedAtlasCoefficients_apply {k : ℕ} (M : CoefficientSpace k) :
    stoppedAtlasCoefficients k M = zeroInsert (zeroIndex k) (ParentLift.coefficientsInDegree k M) :=
  zeroInsertContinuous_apply k _

theorem stoppedAtlasCoefficients_normal {k : ℕ} (M : CoefficientSpace k) (n : ℕ) (v : PhysicalSpace) :
    normalValue k (stoppedAtlasCoefficients k M) n v = originalNormalPhase M n v := by
  rw [stoppedAtlasCoefficients_apply,ParentLift.baseNormal]

/-- The pivot-window defect bounds the entire lifted coefficient array in
sup norm. The bound uses every original nonconstant monomial coordinate. -/
theorem stoppedAtlasCoefficients_norm_le {k : ℕ} (M : CoefficientSpace k) :
    ‖stoppedAtlasCoefficients k M‖ ≤ coefficientEuclideanNorm M := by
  classical
  rw [stoppedAtlasCoefficients_apply,pi_norm_le_iff_of_nonneg (coefficientEuclideanNorm_nonneg M)]
  intro i
  by_cases hi : i = zeroIndex k
  · subst i
    rw [zeroInsert_at,norm_zero]
    exact coefficientEuclideanNorm_nonneg M
  · let j : NonconstantIndex k := ⟨i,hi⟩
    let a := (nonconstantIndexEquiv k).symm j
    have he : zeroInsert (zeroIndex k) (ParentLift.coefficientsInDegree k M) i = M a :=
      zeroInsert_complement _ _ j
    rw [he,Real.norm_eq_abs,coefficientEuclideanNorm]
    have h : (M a)^2 ≤ ∑ c, (M c)^2 :=
      Finset.single_le_sum (f := fun c => (M c)^2) (fun c _ => sq_nonneg _) (Finset.mem_univ a)
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h

theorem stoppedAtlasCoefficients_distance_le {k : ℕ} (J M : CoefficientSpace k) :
    ‖stoppedAtlasCoefficients k J - stoppedAtlasCoefficients k M‖ ≤ coefficientEuclideanNorm (J-M) := by
  rw [← map_sub]
  exact stoppedAtlasCoefficients_norm_le (J-M)

/-- The actual polynomial restriction to the original normal axis. -/
def stoppedAtlasProfile {k : ℕ} (M : CoefficientSpace k) : Polynomial ℝ :=
  ∑ a : MonomialIndex k,
    Polynomial.C (M a * (0 : ℝ)^(a.val 1).val * (0 : ℝ)^(a.val 2).val) *
      Polynomial.X ^ (a.val 0).val

theorem stoppedAtlasProfile_eval {k : ℕ} (M : CoefficientSpace k) (x : ℝ) :
    (stoppedAtlasProfile M).eval x = polyProfile M x := by
  unfold stoppedAtlasProfile polyProfile phase
  rw [Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [Fin.prod_univ_three]
  ring

private theorem diagonalPhysicalQuadratic_eval (r d : ℝ) :
    physicalQuadratic r 0 d = fun v => eval v (quadraticGraph (r/2) 0 (d/2)) := by
  funext v
  simp [physicalQuadratic,quadraticGraph]

private theorem diagonalPhysicalQuadratic_jet (r d : ℝ) :
    physicalFourJet (physicalQuadratic r 0 d) = 0 := by
  have hTaylor (i j : ℕ) (hi : i≤1) (hj : j≤1) :
      spatialTaylorCoeff i j (fun v => eval v (quadraticGraph (r/2) 0 (d/2))) = 0 := by
    rw [spatialTaylorCoeff_eval]
    have hY : (Finsupp.single (0 : Fin 2) 2 : Fin 2 →₀ ℕ) ≠ rowExponent i j := by
      intro h
      have hx : 2=i := by
        simpa [rowExponent,QuadraticGridRestriction.rowExponent] using
          congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
      omega
    have hZ : (Finsupp.single (1 : Fin 2) 2 : Fin 2 →₀ ℕ) ≠ rowExponent i j := by
      intro h
      have hx : 2=j := by
        simpa [rowExponent,QuadraticGridRestriction.rowExponent] using
          congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
      omega
    simp [quadraticGraph,coeff_C_mul,coeff_X_pow,hY,hZ]
  rw [diagonalPhysicalQuadratic_eval,physicalFourJet_taylor]
  funext i
  fin_cases i
  · exact hTaylor 0 0 (by decide) (by decide)
  · exact hTaylor 1 0 (by decide) (by decide)
  · exact hTaylor 0 1 (by decide) (by decide)
  · exact hTaylor 1 1 (by decide) (by decide)

private theorem stoppedExactModel_slice {k n : ℕ} (hn : 1 ≤ n) (M : CoefficientSpace k)
    (f : Polynomial ℝ) (r d ℓ ℓz : ℝ)
    (hF : ∀ x : ℝ, ∀ v : Tangent, normalValue k (stoppedAtlasCoefficients k M) 0 ![x,v 0,v 1] =
      f.eval (x-physicalQuadratic r 0 d v)+ℓ*v 0+ℓz*v 1+0)
    (h0 : profileValue f 0 n=0) : stoppedAtlasCoefficients k M ∈ physicalGaussSlice k n := by
  let Q := physicalQuadratic r 0 d
  let G := normalValue k (stoppedAtlasCoefficients k M) n
  have hQ : ContDiffAt ℝ 2 Q 0 := by
    change ContDiffAt ℝ 2 (physicalQuadratic r 0 d) 0
    rw [diagonalPhysicalQuadratic_eval]
    exact (BinaryExternalJetTransport.contDiff_evalPolynomial _ 2).contDiffAt
  have hG : ContDiffAt ℝ 2 G 0 := (normalValue_contDiff _ _ _ _).contDiffAt
  have he : G ∘ originalNormalLift Q = fun _ : Tangent => 0 := by
    funext v
    change normalValue k (stoppedAtlasCoefficients k M) n ![Q v,v 0,v 1] = 0
    have h := quadraticProfile_normal _ f r 0 d ℓ ℓz 0 hF n (Q v) v
    rw [show Q v - physicalQuadratic r 0 d v = 0 from sub_self _,if_neg (by omega),add_zero] at h
    exact h.trans (by simpa [profileValue] using h0)
  rw [physicalGaussSlice_mem,← physicalFourJet_lift_at_normalized hQ hG (diagonalPhysicalQuadratic_jet r d),he]
  ext i
  fin_cases i <;> simp [physicalFourJet,fderiv_const]

/-- Exact model information read from the original stopped comparator. It
keeps the numerical window bounds in their original Gauss parameter gauge. -/
theorem gaussStoppedModel_atlasInput {k n : ℕ} (hn : 1 ≤ n)
    (bound : GaussModelBoundCoordinates → MvPolynomial (GaussCutPhaseParam k) ℝ)
    (p : GaussCutPhaseParam k → ℝ) (M : CoefficientSpace k)
    (hM : M ∈ gaussModelsAt (gaussStoppedQuadraticFamily k n bound) p) :
    let s := fun i => eval p (bound i)
    let F₀ := stoppedAtlasCoefficients k M
    let f := stoppedAtlasProfile M
    ∃ v : Fin 7 → ℝ, v 1=0 ∧ v 3=0 ∧ v 4=0 ∧ (∀ i, |v i| ≤ s 1) ∧
      ‖F₀‖ ≤ s 0 ∧ F₀ ∈ physicalGaussSlice k n ∧
      (∀ x : ℝ, ∀ u : Tangent, normalValue k F₀ 0 ![x,u 0,u 1] =
        f.eval (x-physicalQuadratic (v 0) 0 (v 2) u)+v 5*u 0+v 6*u 1+0) ∧
      profileValue f 0 n=0 ∧
      s 3 ≤ |profileValue f 0 (n+1)| ∧ |profileValue f 0 (n+1)| ≤ s 6 ∧
      s 4 ≤ |v 0| ∧ |v 0| ≤ s 7 ∧ s 5 ≤ |v 0*v 2| ∧ |v 0*v 2| ≤ s 8 := by
  intro s F₀ f
  have hm := (gauss_quadratic_family_fiber k (gaussStoppedModelWindow n bound) p M).mp hM
  obtain ⟨v,hWin,hModel⟩ := hm
  have hLiteral : 0 ≤ s 0 ∧ (∑ i, (M i)^2) ≤ (s 0)^2 ∧ (∀ i, |v i| ≤ s 1) ∧
      v 1=0 ∧ v 3=0 ∧ v 4=0 ∧ originalNormalPhase M n 0=0 ∧
      gaussPivotWindow false (Sum.elim ![originalNormalPhase M (n+1) 0,v 0,v 0*v 2-v 1^2]
        (Sum.elim ![s 3,s 4,s 5] ![s 6,s 7,s 8])) := by
    obtain ⟨hs,hNorm,hV,hb,ht,hw,h0,hPivot,_⟩ := hWin
    exact ⟨hs,hNorm,hV,hb,ht,hw,h0,hPivot⟩
  obtain ⟨hs,hsNorm,hV,hb,ht,hw,hn0,hPivot⟩ := hLiteral
  have hF (x : ℝ) (u : Tangent) : normalValue k F₀ 0 ![x,u 0,u 1] =
      f.eval (x-physicalQuadratic (v 0) 0 (v 2) u)+v 5*u 0+v 6*u 1+0 := by
    rw [stoppedAtlasCoefficients_normal]
    change phase M ![x,u 0,u 1] = _
    have hInvariant : gaussQuadraticInvariant v ![x,u 0,u 1] = x-physicalQuadratic (v 0) 0 (v 2) u := by
      simp [gaussQuadraticInvariant,physicalQuadratic,hb,ht,hw]
      ring
    rw [hModel,hInvariant,show f=stoppedAtlasProfile M from rfl,stoppedAtlasProfile_eval]
    simp
  have hProbe (j : ℕ) (hj : 1 ≤ j) : originalNormalPhase M j 0 = profileValue f 0 j := by
    have h := quadraticProfile_normal F₀ f (v 0) 0 (v 2) (v 5) (v 6) 0 hF j 0 0
    have hz : (![0,(0:Tangent) 0,(0:Tangent) 1] : PhysicalSpace)=0 := by ext i; fin_cases i <;> rfl
    rw [hz,stoppedAtlasCoefficients_normal] at h
    simpa [profileValue,physicalQuadratic, show j≠0 by omega] using h
  have hStop : profileValue f 0 n=0 := hProbe n hn ▸ hn0
  have hNorm : ‖F₀‖ ≤ s 0 := (stoppedAtlasCoefficients_norm_le M).trans (by
    unfold coefficientEuclideanNorm
    exact (Real.sqrt_le_sqrt hsNorm).trans_eq (Real.sqrt_sq hs))
  have hκ := hPivot (0 : Fin 3)
  have hr := hPivot (1 : Fin 3)
  have hdet := hPivot (2 : Fin 3)
  have hκ' : s 3 ≤ |profileValue f 0 (n+1)| ∧ |profileValue f 0 (n+1)| ≤ s 6 := by
    simpa [gaussPivotWindow,hProbe (n+1) (by omega)] using hκ
  have hr' : s 4 ≤ |v 0| ∧ |v 0| ≤ s 7 := by simpa [gaussPivotWindow] using hr
  have hdet' : s 5 ≤ |v 0*v 2| ∧ |v 0*v 2| ≤ s 8 := by simpa [gaussPivotWindow,hb] using hdet
  exact ⟨v,hb,ht,hw,hV,hNorm,stoppedExactModel_slice hn M f _ _ _ _ hF hStop,hF,hStop,
    hκ'.1,hκ'.2,hr'.1,hr'.2,hdet'.1,hdet'.2⟩

/-- The actual outer witness is measured in the coefficient block of the
selected endpoint frame and controls the whole atlas coefficient distance. -/
theorem gaussStoppedOuter_atlasDefect {k n : ℕ}
    (F : CoefficientSpace k) (x : PhysicalSpace) (B : PositiveFrame) (aShape : Fin 3 → ℝ)
    (s : OriginalGaussWindowBounds)
    (bound : GaussModelBoundCoordinates → MvPolynomial (GaussCutPhaseParam k) ℝ)
    (p : GaussCutPhaseParam k → ℝ) (a w : OriginalGaussPlane)
    (hOuter : gaussOriginalOuter F n x B aShape s
      (gaussModelsAt (gaussStoppedQuadraticFamily k n bound) p) a w) :
    let g := originalGaussLiftFrame (n := n) F a w
    let J := originalUpperCoefficientPullback F g
    ∃ M ∈ gaussModelsAt (gaussStoppedQuadraticFamily k n bound) p,
      ‖stoppedAtlasCoefficients k J - stoppedAtlasCoefficients k M‖ < s.defectOut ∧
      OriginalGaussOuterTests s (originalGaussAugmentedPullback F x B.val g) M aShape B.val.det
        (gaussRootNormalPivot F n a w) (gaussRootFirstCurvature F n a w) (gaussRootHessianDet F n a w) := by
  intro g J
  obtain ⟨M,hM,hTest⟩ := hOuter
  exact ⟨M,hM,(stoppedAtlasCoefficients_distance_le J M).trans_lt hTest.defect,hTest⟩

end PaperI.GaussAtlas
