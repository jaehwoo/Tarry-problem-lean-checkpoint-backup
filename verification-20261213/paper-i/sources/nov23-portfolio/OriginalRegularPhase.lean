import RegularClockThreshold
import PaperILean.CompleteSymmetricJetEquiv
import PaperILean.AugmentedOrbit

noncomputable section
open scoped BigOperators Matrix
namespace PaperI.RegularClockThreshold

private def idx {k : ℕ} (i j l : ℕ) (hl : 1 ≤ i+j+l) (hk : i+j+l≤k) : MonomialIndex k :=
  ⟨![⟨i, by omega⟩,⟨j, by omega⟩,⟨l,by omega⟩], by
    simp only [totalDegree,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.cons_val_fin_one]
    exact ⟨hl,hk⟩⟩

private def atom {k : ℕ} (β : MonomialIndex k) (v : ℝ) : CoefficientSpace k := by
  classical
  exact fun α => if β=α then v else 0

private theorem eval_atom {k : ℕ} (β : MonomialIndex k) (v : ℝ) (q : PhysicalSpace) :
    PaperI.phase (atom β v) q = v*∏ i, q i ^ (β.val i).val := by
  classical
  simp [PaperI.phase,atom,ite_mul]

def quarticCoefficients {k : ℕ} (hk : 4≤k) : CoefficientSpace k :=
  atom (idx 2 0 0 (by decide) (by omega)) 1 +
    atom (idx 1 2 0 (by decide) (by omega)) (-1) +
    atom (idx 0 4 0 (by decide) (by omega)) (1/4) +
    atom (idx 0 0 2 (by decide) (by omega)) 1

theorem original_quartic_phase {k : ℕ} (hk : 4≤k) (q : PhysicalSpace) :
    PaperI.phase (quarticCoefficients hk) q = phase (q 0) (q 1) (q 2) := by
  simp only [quarticCoefficients,phase_add_eq,Pi.add_apply,eval_atom,Fin.prod_univ_three]
  dsimp [idx,phase]
  ring

theorem original_invariance {k : ℕ} (hk : 4≤k) (q : PhysicalSpace) (t : ℝ) :
    PaperI.phase (quarticCoefficients hk) ![flowX t (q 0) (q 1),flowY t (q 1),q 2] =
    PaperI.phase (quarticCoefficients hk) q := by
  rw [original_quartic_phase,original_quartic_phase]
  exact orbit_phase t (q 0) (q 1) (q 2)



private theorem phase_fderiv {k : ℕ} (hk : 4≤k) (q w : PhysicalSpace) :
    fderiv ℝ (PaperI.phase (quarticCoefficients hk)) q w =
      2*(q 0-q 1^2/2)*(w 0-q 1*w 1)+2*q 2*w 2 := by
  let dx := hasFDerivAt_apply (𝕜 := ℝ) 0 q
  let dy := hasFDerivAt_apply (𝕜 := ℝ) 1 q
  let dz := hasFDerivAt_apply (𝕜 := ℝ) 2 q
  let du := dx.sub ((dy.mul dy).mul_const (1/2:ℝ))
  have h := (du.mul du).add (dz.mul dz)
  have same : PaperI.phase (quarticCoefficients hk) =
    fun v : PhysicalSpace => (v 0-v 1*v 1*(1/2:ℝ))*(v 0-v 1*v 1*(1/2:ℝ))+v 2*v 2 := by
    funext v
    rw [original_quartic_phase]
    unfold phase
    ring
  rw [same,h.fderiv]
  simp
  ring

private theorem phase_orbit_explicit {k : ℕ} (hk : 4≤k) (phys : PhysicalAffineData) (ξ : Fin 6 → ℝ)
    (q : PhysicalSpace) :
    PaperI.phase (augmentedOrbitDifferential k (quarticCoefficients hk,phys) ξ).1 q =
      2*(ξ 0-ξ 4)*q 0*q 1-(ξ 0-ξ 4)*q 1^3+2*ξ 1*q 0*q 2-ξ 1*q 1^2*q 2+
      2*ξ 2*q 0-ξ 2*q 1^2-2*ξ 3*q 0*q 1*q 2+ξ 3*q 1^3*q 2+2*ξ 5*q 2 := by
  rw [augmentedOrbit_phase,phase_fderiv,phase_fderiv]
  simp [upperAffineFieldTranslation,upperAffineFieldLinear,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

private def generatorCoefficients {k : ℕ} (hk : 4≤k) (ξ : Fin 6 → ℝ) : CoefficientSpace k :=
  atom (idx 1 1 0 (by decide) (by omega)) (2*(ξ 0-ξ 4)) +
  atom (idx 0 3 0 (by decide) (by omega)) (-(ξ 0-ξ 4)) +
  atom (idx 1 0 1 (by decide) (by omega)) (2*ξ 1) +
  atom (idx 0 2 1 (by decide) (by omega)) (-ξ 1) +
  atom (idx 1 0 0 (by decide) (by omega)) (2*ξ 2) +
  atom (idx 0 2 0 (by decide) (by omega)) (-ξ 2) +
  atom (idx 1 1 1 (by decide) (by omega)) (-2*ξ 3) +
  atom (idx 0 3 1 (by decide) (by omega)) (ξ 3) +
  atom (idx 0 0 1 (by decide) (by omega)) (2*ξ 5)

private theorem orbit_coefficients {k : ℕ} (hk : 4≤k) (phys : PhysicalAffineData) (ξ : Fin 6 → ℝ) :
    (augmentedOrbitDifferential k (quarticCoefficients hk,phys) ξ).1 = generatorCoefficients hk ξ := by
  apply phase_injective
  funext q
  rw [phase_orbit_explicit]
  simp only [generatorCoefficients,phase_add_eq,Pi.add_apply,eval_atom,Fin.prod_univ_three]
  dsimp [idx]
  ring

private theorem idx_eq_idx {k a b c i j l : ℕ} {hl hk hl' hk'} :
    idx (k:=k) a b c hl hk = idx i j l hl' hk' ↔ a=i ∧ b=j ∧ c=l := by
  constructor
  · intro h
    exact ⟨congrArg (fun (u:MonomialIndex k) => (u.val 0).val) h,
      congrArg (fun (u:MonomialIndex k) => (u.val 1).val) h,
      congrArg (fun (u:MonomialIndex k) => (u.val 2).val) h⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private def coeffSq {k : ℕ} (F : CoefficientSpace k) : ℝ := ∑ u,F u^2

private theorem coeffSq_atom_add {k : ℕ} (F : CoefficientSpace k) (u : MonomialIndex k) (v : ℝ) :
    coeffSq (F+atom u v) = coeffSq F + (2*F u*v + v^2) := by
  classical
  simp [coeffSq,atom,add_sq,Finset.sum_add_distrib,mul_ite,ite_pow,add_assoc]

private theorem coeffSq_atom {k : ℕ} (u : MonomialIndex k) (v : ℝ) :
    coeffSq (atom u v) = v^2 := by
  classical
  simp [coeffSq,atom,ite_pow]

theorem original_generator_norm {k : ℕ} (hk : 4≤k) (phys : PhysicalAffineData) (ξ : Fin 6 → ℝ) :
    coefficientEuclideanNorm (augmentedOrbitDifferential k (quarticCoefficients hk,phys) ξ).1 ^2 =
    genSq (ξ 0) (ξ 1) (ξ 2) (ξ 3) (ξ 4) (ξ 5) := by
  rw [orbit_coefficients,coefficientEuclideanNorm,Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  change coeffSq _ = _
  simp only [generatorCoefficients,coeffSq_atom_add,coeffSq_atom,Pi.add_apply,atom,idx_eq_idx]
  norm_num [genSq]


def physicalData (N t : ℝ) : PhysicalAffineData :=
  (![t^2/(2*N^2),t/N,0], !![1/N^2,t/N^2,0;0,1/N,0;0,0,1/2])

theorem original_state_window {k : ℕ} (hk : 4≤k) {N t : ℝ} (hN : 2≤N) (ht : t∈Set.Icc 0 N) :
    augmentedStateNorm (quarticCoefficients hk, physicalData N t) ≤ 8 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := (physical_window hN ht.1 ht.2).2.2
  have sq {v : ℝ} (hv : |v|≤1) : v^2≤1 := by
    simpa using (sq_le_sq₀ (abs_nonneg v) (by norm_num : (0:ℝ)≤1)).2 hv
  have hphase : coefficientEuclideanNorm (quarticCoefficients hk)^2 = 49/16 := by
    rw [coefficientEuclideanNorm,Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    change coeffSq _ = _
    simp only [quarticCoefficients,coeffSq_atom_add,coeffSq_atom,Pi.add_apply,atom,idx_eq_idx]
    norm_num
  apply (sq_le_sq₀ (augmentedStateNorm_nonneg _) (by norm_num : (0:ℝ)≤8)).mp
  rw [augmentedStateNorm_sq,hphase]
  have b1 : ((N^2)^2)⁻¹ ≤ 1 := by simpa only [one_div,inv_pow] using sq h1
  have b4 : (N^2)⁻¹ ≤ 1 := by simpa only [one_div,inv_pow] using sq h4
  simp [physicalData,Fin.sum_univ_three]
  norm_num
  linarith only [b1,b4,sq h2,sq h3,sq h5]

theorem original_five_directions {k : ℕ} (hk : 4≤k) (phys : PhysicalAffineData) (ξ : Fin 6 → ℝ)
    (h : ξ 4 = 0) :
    4*(ξ 0^2+ξ 1^2+ξ 2^2+ξ 3^2+ξ 5^2) ≤
      coordinateL2Norm (augmentedOrbitMatrix k (quarticCoefficients hk,phys) *ᵥ ξ)^2 := by
  rw [augmentedOrbitMatrix_norm,augmentedStateNorm_sq_eq,original_generator_norm,h]
  linarith [(gram_bounds (ξ 0) (ξ 1) (ξ 2) (ξ 3) 0 (ξ 5)).2.1,
    sq_nonneg (physicalAffineNorm (augmentedOrbitDifferential k (quarticCoefficients hk,phys) ξ).2)]

theorem original_translation_stop {k : ℕ} (hk : 4≤k) {N t : ℝ} (hN : 2≤N) (ht : t∈Set.Icc 0 N) :
    AugmentedTranslationStopped 8 (quarticCoefficients hk,physicalData N t) := by
  rw [augmentedTranslationStopped_iff_orbit]
  refine ⟨original_state_window hk hN ht,fun h => ?_⟩
  rw [augmentedStateNorm_sq_eq,original_generator_norm,physicalEuclideanNorm,coordinateL2Norm_sq]
  have hl := (gram_bounds 0 0 (h 0) 0 (h 1) (h 2)).2.2
  have hp := sq_nonneg (physicalAffineNorm (augmentedOrbitDifferential k (quarticCoefficients hk,physicalData N t)
    (upperAffineTranslationCoordinates h)).2)
  simp only [Fin.sum_univ_three]
  change (8:ℝ)^(-2:ℤ)*(h 0^2+h 1^2+h 2^2) ≤ genSq 0 0 (h 0) 0 (h 1) (h 2)+_
  norm_num
  nlinarith [sq_nonneg (h 0),sq_nonneg (h 1),sq_nonneg (h 2)]

end PaperI.RegularClockThreshold
