import PaperILean.PaperIIEligibleDifferential
import MeshJetOrdered

section

/-! II457–465 and II639. The two versions of the normalized derivative
use different array types. This identifies all five blocks, including
repeated tensor indices and the physical orientation output. -/
open PaperI PaperII.Regular PaperII.EligibleDifferential PaperII.CubicThresholds
open PaperII.FrameComparisonWhole PaperII.SmallCubic PaperII.RankTwo
open PaperII.Regularizer
open scoped Matrix Matrix.L2OpNorm
open private coordinate_norm_matches linear_partial c_cycle
  from PaperILean.PaperIIEligibleDifferential
noncomputable section
namespace PaperII.CubicSum

theorem vector_norm_eq (v : V) : physicalEuclideanNorm (fun i => v i) = ‖v‖ := by
  apply (sq_eq_sq₀ (physicalEuclideanNorm_nonneg _) (norm_nonneg _)).mp
  simp only [physicalEuclideanNorm, coordinateL2Norm_sq, PiLp.norm_sq_eq_of_L2,
    Real.norm_eq_abs, sq_abs]

theorem jetLinear_eq (P : CoefficientSpace 3) (c : PhysicalSpace) (B : PositiveFrame) :
    normalizedLinearJet P c B.val = fun i => (cubicArray P c B).1 i := by
  funext i
  rw [← linear_partial]
  change phaseCoordinateGradient (affineCoefficientMap 3 c B.val P) 0 i =
    B.val.transpose.mulVec (phaseCoordinateGradient P c) i
  rw [phaseCoordinateGradient_affine]

theorem jetLinear_norm (P : CoefficientSpace 3) (c : PhysicalSpace) (B : PositiveFrame) :
    physicalEuclideanNorm (normalizedLinearJet P c B.val) = linearJetEuclideanNorm P c B.val := by
  rw [jetLinear_eq, vector_norm_eq, (cubicArray_norms P c B).1]

theorem jetLinear_matrix (s : Sides) (u : V) (i j : I) :
    normalLinear (s.e 0/s.e 1) (s.e 1/s.e 2) (fun k => u k) i j =
      nmat (shapeRatios s) u i j := by
  have he : s.e 0/s.e 1 * (s.e 1/s.e 2) = s.e 0/s.e 2 := by
    exact div_mul_div_cancel₀ (s.pos 1).ne'
  fin_cases i <;> fin_cases j <;>
    simp [normalLinear,nmat,pair,shapeRatios,he]

theorem jetPhysical_matrix (s : Sides) (u : V) (i j : I) :
    physicalSkew (s.e 0/s.e 1) (s.e 1/s.e 2) (fun k => u k) i j =
      PaperII.Regular.omega (shapeRatios s) u (i,j) := by
  have he : s.e 0/s.e 1 * (s.e 1/s.e 2) = s.e 0/s.e 2 := by
    exact div_mul_div_cancel₀ (s.pos 1).ne'
  fin_cases i <;> fin_cases j <;>
    simp [physicalSkew,PaperII.Regular.omega,pair,shapeRatios,he]

theorem readout_eq (P : CoefficientSpace 3) (c : PhysicalSpace) (B : PositiveFrame)
    (s : Sides) (h u : V) :
    outputCoordinates (normalizedQuadratic P c B.val) (normalizedCubic P c B.val) s.e
      (normalizedLinearJet P c B.val) (s.e 0/s.e 1) (s.e 1/s.e 2)
      (fun i => h i) (fun i => u i) =
    fun i => PaperII.Regular.J s.e (shapeRatios s) (cubicArray P c B) h u i := by
  let f := cubicArray P c B
  let q := normalizedQuadratic P c B.val
  let t := normalizedCubic P c B.val
  have hq : ∀ i j, quadraticEntry q i j = f.2.1 (i,j) := fun _ _ => rfl
  have ht : ∀ i j k, cubicEntry t i j k = f.2.2 (i,j,k) := fun _ _ _ => rfl
  let N := normalLinear (s.e 0/s.e 1) (s.e 1/s.e 2) (fun i => u i)
  have hn : ∀ i j, N i j = nmat (shapeRatios s) u i j := jetLinear_matrix s u
  funext x
  rcases x with i | ⟨i,j⟩ | ⟨i,j,k⟩ | i | ⟨i,j⟩
  · change (quadraticMatrix q *ᵥ (fun i => h i) + N.transpose *ᵥ normalizedLinearJet P c B.val) i =
      diffL f (direction (shapeRatios s) h u) i
    rw [jetLinear_eq]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, quadraticMatrix, hq,
      Matrix.transpose_apply, hn, ← Finset.sum_add_distrib, diffL, tensor_get, direction]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (_ + ·) (mul_comm _ _)
  · change quadraticAction q t N (fun i => h i) i j =
      diffQ f (direction (shapeRatios s) h u) (i,j)
    simp only [quadraticAction, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      quadraticMatrix,hq,hn,← Finset.sum_add_distrib, diffQ, tensor_get, direction]
    apply Finset.sum_congr rfl
    intro k _
    rw [← c_cycle t i j k,ht]
    ring
  · change cubicAction t N i j k = diffC f (direction (shapeRatios s) h u) (i,j,k)
    simp only [cubicAction,ht,hn,← Finset.sum_add_distrib,diffC,tensor_get,direction]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · change (Matrix.diagonal s.e *ᵥ (fun i => h i)) i = s.e i * h i
    rw [Matrix.mulVec_diagonal]
  · exact jetPhysical_matrix s u i j

theorem to_lower (P : CoefficientSpace 3) (c : PhysicalSpace) (O : Matrix3) (s : Sides)
    (B : PositiveFrame) (he : B.val = frameMatrix O s.e) (σ : ℝ)
    (hl : ∀ h u, σ * normalizedInputL2 h u ≤ fullL2At P c O s.e h u) :
    Lower (PaperII.Regular.J s.e (shapeRatios s) (cubicArray P c B)) σ := by
  intro h u hu
  have ha := hl (fun i => h i) (fun i => u i)
  have hone : normalizedInputL2 (fun i => h i) (fun i => u i) = 1 := by
    apply (sq_eq_sq₀ (coordinateL2Norm_nonneg _) zero_le_one).mp
    rw [coordinateL2Norm_sq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vector_norm_eq]
    simpa [UnitPair] using hu
  rw [hone,mul_one,← coordinate_norm_matches P c O s.e _ _ (s.pos 1),← he,readout_eq] at ha
  refine ha.trans_eq ?_
  apply (sq_eq_sq₀ (coordinateL2Norm_nonneg _) (norm_nonneg _)).mp
  simp only [coordinateL2Norm_sq,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]

#print axioms vector_norm_eq
#print axioms jetLinear_eq
#print axioms jetLinear_norm
#print axioms jetLinear_matrix
#print axioms jetPhysical_matrix
#print axioms readout_eq
#print axioms to_lower
end PaperII.CubicSum

end
end

/-! Paper II II624–645. With the two mathematical inputs of the
eligible-differential corollary, use the same floor on both hit classes. -/
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.Regular PaperII.CubicLocalComparison
open PaperII.CubicThresholds PaperII.EligibleDifferential PaperII.FrameComparisonWhole
open scoped Classical Matrix Matrix.L2OpNorm
noncomputable section
namespace PaperII.CubicSum

theorem regular_hits (hQE : PublishedRealSemialgebraicity) (hLoj : PublishedCompactLojasiewicz)
    (X : Set PhysicalSpace) (hX : Bornology.IsBounded X) (CX C₀ : ℝ) (hx : 2 ≤ CX) (hc : 2 ≤ C₀) :
    ∃ K₀ c : ℝ, 1 ≤ K₀ ∧ 0 < c ∧ ∃ A : ℕ, 0 < A ∧
    ∀ R K : ℝ, 2 ≤ R → K₀ ≤ K →
    let L := cubicRegularization CX C₀ R K
    ∀ {θ l u : ℝ} (g : Grid θ l u X) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
      (hL : 0 < L) (b : ℝ) (C : ℕ → ℝ),
      Resolution g U a C R L hL (cubicThreshold K) b →
    ∀ (above : Bool) (i : g.Key) (P : CoefficientSpace 3),
      P ∈ coefficientAnnulus 3 R ∩ hit g U a L hL K b above i →
    ∀ s : Sides, s.e = i.2.2.1.val →
      let j := g.label bump i
      let σ := jetFloor c A L K
      ∃ f : Jet, Realizes (PaperI.phase P) (frameOf j.c j.B) f ∧ ‖f.1‖ ≤ K ∧ ‖f.2‖ ≤ jetCap ∧
        (Lower (PaperII.Regular.J s.e (shapeRatios s) f) σ ∨
          Lower (higherJ (shapeRatios s) f) σ) := by
  obtain ⟨K₀,c,hk,hc',A,hA,he⟩ :=
    differential_bounds_at_comparable_frames hQE hLoj X hX CX C₀ 2 hx hc (by norm_num)
  obtain ⟨K₁,_,ht⟩ := uniform_total X hX CX C₀ hx hc
  refine ⟨max K₀ K₁,c,hk.trans (le_max_left _ _),hc',A,hA,?_⟩
  intro R K hR hK L θ l u g U a hL b C hres above i P hP s hs j σ
  obtain ⟨hk₀,hk₁⟩ := max_le_iff.mp hK
  have hm (x) (h : x ∈ X) : total P x (minimizingFrame P x L hL) ≤ 20 :=
    ht R K hR hk₁ P hP.1.2 x h _ (minimizingFrame_is_minimum P x L hL)
  obtain ⟨hxc,hf,hg,hr,hl,hj,hclass⟩ :=
    hit_window g U a L hL K b R (hk.trans hk₀) C hres above i P hP hm
  refine ⟨cubicArray P j.c j.B,hr,hl,hj,Or.inl ?_⟩
  obtain ⟨E,O,d,hd,hmd,hE,hmin,hf',hg'⟩ := ordered_reference P j.c L hL j.B hf hg
  let V := i.2.2.2.1
  have hB : j.B.val = frameMatrix (rotationMatrix V) s.e := by
    rw [hs]
    rfl
  have hord : Monotone s.e := by
    apply Fin.monotone_iff_le_succ.mpr
    intro n
    fin_cases n
    · exact s.first
    · exact s.last
  have hell := he R K hR hk₀ P hP.1.2 j.c hxc (rotationMatrix V) (rotationMatrix O) s.e d
    (Matrix.mul_eq_one_comm.mp (rotationMatrix_orthogonal V))
    (Matrix.mul_eq_one_comm.mp (rotationMatrix_orthogonal O)) s.pos hd hord hmd E hE hmin
    (by rw [← hB]; exact hf') (by rw [← hB]; exact hg')
  apply to_lower P j.c (rotationMatrix V) s j.B hB σ
  have hcub : tensorHSNorm (PaperII.Regularizer.normalizedCubic P j.c
      (frameMatrix (rotationMatrix V) s.e)).val = jetTensorHSNorm P j.c j.B.val 3 := by
    rw [← hB]
    exact tensorHSNorm_affineJetTensor _ _ _ _
  have hlin : physicalEuclideanNorm (normalizedLinearJet P j.c (frameMatrix (rotationMatrix V) s.e)) =
      linearJetEuclideanNorm P j.c j.B.val := by
    rw [← hB]
    exact jetLinear_norm _ _ _
  intro h u'
  have hn : 0 ≤ normalizedInputL2 h u' := coordinateL2Norm_nonneg _
  rcases hclass with ⟨hlarge,hK'⟩ | ⟨hsmall,hs'⟩
  · have hσ : σ ≤ c*K⁻¹^A := (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_right hσ hn).trans
      (hell.1 (hlarge.le.trans_eq hcub.symm) (hlin.trans_le hK') h u')
  · have hσ : σ ≤ c*(L/small K)^A := (min_le_right _ _).trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right hσ hn).trans
      (hell.2 (hcub.trans_le hsmall) (hlin.trans_le hs') h u')

#print axioms regular_hits
end PaperII.CubicSum
