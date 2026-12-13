import PaperILean.GaussAtlasConstraintSpace
import PaperILean.GaussAtlasModelMatrix

/-! The four raw Gauss constraints are exactly the stated original monomial
coordinates, with all Taylor factorials retained. -/

noncomputable section
namespace PaperI.GaussAtlas

open MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedInjectivity (BiPoly rowExponent)
open IteratedNormalFiltrationBasis (FullIndex fullPolynomial)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open scoped BigOperators

def physicalConstraintPair (i : Fin 4) : ℕ × ℕ := ![(0,0),(1,0),(0,1),(1,1)] i

def physicalConstraintIndex (k n : ℕ) (hn : n+2 ≤ k) (i : Fin 4) : FullIndex k :=
  ⟨![n,(physicalConstraintPair i).1,(physicalConstraintPair i).2],by
    rw [OneDivisionCoefficientBlock.exponentDegree]
    fin_cases i <;> simp [physicalConstraintPair] <;> omega⟩

theorem physicalConstraintIndex_ne_zero {k n : ℕ} (hn : n+2 ≤ k) (hn0 : 1 ≤ n) (i : Fin 4) :
    physicalConstraintIndex k n hn i ≠ zeroIndex k := by
  intro h
  have he : n=0 := congrArg (fun a : FullIndex k => a.val 0) h
  omega

theorem physicalConstraintIndex_injective {k n : ℕ} (hn : n+2 ≤ k) :
    Function.Injective (physicalConstraintIndex k n hn) := by
  intro i j h
  have hp : physicalConstraintPair i=physicalConstraintPair j :=
    Prod.ext (congrArg (fun a : FullIndex k => a.val 1) h) (congrArg (fun a : FullIndex k => a.val 2) h)
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact (by decide : ¬ _) hp)

private theorem flatRestriction_eval (k n : ℕ) (c : FullIndex k) (u : Tangent) :
    eval u (modelRestriction k n 0 0 0 c) = normalValue k (Pi.single c 1) n ![0,u 0,u 1] := by
  change aeval u (aeval (quadraticCoordinates 0 0 0)
     (NormalFiltrationAction.normalDerivative n (fullPolynomial k (Pi.single c 1)).val)) = _
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i => aeval u (quadraticCoordinates 0 0 0 i))=(![0,u 0,u 1] : Fin 3 → ℝ) := by
    ext i
    fin_cases i <;> simp [quadraticCoordinates,quadraticGraph]
  rw [h]
  rfl

private theorem flatGaugePoly (k n : ℕ) (c : FullIndex k) :
    modelRestriction k n 0 0 0 c =
      if c.val 0=n then monomial (rowExponent (c.val 1) (c.val 2)) (n.factorial : ℝ) else 0 := by
  rw [modelRestriction_expansion]
  have hQ : quadraticGraph 0 0 0=0 := by simp [quadraticGraph]
  rw [hQ]
  by_cases h : c.val 0=n
  · rw [if_pos h,h,Nat.sub_self,pow_zero,Nat.descFactorial_self,one_mul,
      X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul,C_mul_monomial,one_mul,mul_one]
    rfl
  · rw [if_neg h]
    by_cases ht : n<c.val 0
    · rw [zero_pow (by omega : c.val 0-n≠0),zero_mul,zero_mul,mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,map_zero,zero_mul]

private theorem flatGaugeCoeff (k n : ℕ) (c : FullIndex k) (i j : ℕ) :
    coeff (rowExponent i j) (modelRestriction k n 0 0 0 c) =
      if c.val 0=n ∧ i=c.val 1 ∧ j=c.val 2 then (n.factorial : ℝ) else 0 := by
  have he : rowExponent (c.val 1) (c.val 2)=rowExponent i j ↔ i=c.val 1 ∧ j=c.val 2 := by
    constructor
    · intro h
      exact ⟨by simpa only [(rowExponent_coordinates _ _).1] using
        congrArg (fun e : Fin 2 →₀ ℕ => e 0) h.symm,
        by simpa only [(rowExponent_coordinates _ _).2] using
        congrArg (fun e : Fin 2 →₀ ℕ => e 1) h.symm⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  rw [flatGaugePoly]
  by_cases h : c.val 0=n
  · simp only [if_pos h,h,if_true,coeff_monomial,he,true_and]
  · simp [h]

private theorem rawGaussConstraints_basis {k n : ℕ} (hn : n+2 ≤ k) (c : FullIndex k) (i : Fin 4) :
    rawGaussConstraints k n (Pi.single c 1) i =
      if c=physicalConstraintIndex k n hn i then (n.factorial : ℝ) else 0 := by
  let g := normalValue k (Pi.single c 1) n
  have hz : physicalFourJet (fun _ : Tangent => (0:ℝ))=0 := by
    ext j
    fin_cases j <;> simp [physicalFourJet]
  have hf := physicalFourJet_lift_at_normalized (G := g) (c := fun _ => 0) contDiffAt_const
    (normalValue_contDiff k (Pi.single c 1) n 2).contDiffAt hz
  have he : g ∘ originalNormalLift (fun _ => 0) = fun u => eval u (modelRestriction k n 0 0 0 c) :=
    funext fun u => (flatRestriction_eval k n c u).symm
  have hjet : rawGaussConstraints k n (Pi.single c 1) i =
      coeff (rowExponent (physicalConstraintPair i).1 (physicalConstraintPair i).2)
        (modelRestriction k n 0 0 0 c) := by
    change (rawPhysicalFourJet g) i = _
    rw [← hf,he,physicalFourJet_taylor]
    fin_cases i <;> simp [physicalConstraintPair,spatialTaylorCoeff_eval]
  rw [hjet,flatGaugeCoeff]
  have hi : c=physicalConstraintIndex k n hn i ↔
      c.val 0=n ∧ (physicalConstraintPair i).1=c.val 1 ∧ (physicalConstraintPair i).2=c.val 2 := by
    constructor
    · intro h
      rw [h]
      exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨h₀,h₁,h₂⟩
      apply Subtype.ext
      funext j
      fin_cases j
      · exact h₀
      · exact h₁.symm
      · exact h₂.symm
  rw [if_congr hi.symm rfl rfl]

theorem rawGaussConstraints_eq_monomial {k n : ℕ} (hn : n+2 ≤ k) (R : FullCoefficients k) (i : Fin 4) :
    rawGaussConstraints k n R i = (n.factorial : ℝ)*R (physicalConstraintIndex k n hn i) := by
  classical
  have hR : R = ∑ c : FullIndex k, R c • (Pi.single c (1:ℝ) : FullCoefficients k) := by
    funext e
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [hR,map_sum]
  simp_rw [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rawGaussConstraints_basis hn]
  simp [mul_ite,mul_comm]

end PaperI.GaussAtlas
