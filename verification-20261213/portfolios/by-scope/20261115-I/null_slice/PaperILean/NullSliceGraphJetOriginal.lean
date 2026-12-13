import PaperILean.NullSliceGraphJetNormalization

/-! The low-coefficient restrictions for normalization into the unit cube
follow from the actual centered graph and its zero tangential differential. -/

noncomputable section
namespace PaperI.NullSlice

open Filter MvPolynomial StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open scoped Topology
open IteratedNormalFiltrationBasis (FullIndex fullPolynomial fullCoefficientEquiv_apply)

private def includeTangent : Tangent →L[ℝ] PhysicalSpace :=
  ContinuousLinearMap.pi ![0,ContinuousLinearMap.proj (0 : Fin 2),ContinuousLinearMap.proj (1 : Fin 2)]

private theorem includeTangent_zero_first (v : Tangent) :
    includeTangent v = ![0,v 0,v 1] := by
  funext k
  fin_cases k <;> rfl

private theorem normalValue_tangent_first_zero {D : ℕ} (G : FullCoefficients D)
    (c : Tangent → ℝ) (hc0 : c 0 = 0)
    (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hR : ∀ᶠ v in 𝓝 (0:Tangent), normalValue D G 1 ![c v,v 0,v 1] = 0) :
    ∀ v : Tangent, (fderiv ℝ (normalValue D G 1) 0) ![0,v 0,v 1] = 0 := by
  let h := fun v : Tangent => ![c v,v 0,v 1]
  have hh0 : h 0 = 0 := by unfold h; rw [hc0]; exact physical_origin_vector
  have hh : HasFDerivAt h includeTangent 0 := by
    apply hasFDerivAt_pi''
    intro j
    fin_cases j
    · exact hc1
    · exact (ContinuousLinearMap.proj (0 : Fin 2) : Tangent →L[ℝ] ℝ).hasFDerivAt
    · exact (ContinuousLinearMap.proj (1 : Fin 2) : Tangent →L[ℝ] ℝ).hasFDerivAt
  have hd' : DifferentiableAt ℝ (normalValue D G 1) 0 :=
    (normalValue_contDiff D G 1 1).contDiffAt.differentiableAt le_rfl
  have hDeriv : HasFDerivAt (normalValue D G 1) (fderiv ℝ (normalValue D G 1) 0) (h 0) := by
    rw [hh0]
    exact hd'.hasFDerivAt
  have hd : HasFDerivAt (normalValue D G 1 ∘ h)
      ((fderiv ℝ (normalValue D G 1) 0).comp includeTangent) 0 :=
    hDeriv.comp 0 hh
  have he : (normalValue D G 1 ∘ h) =ᶠ[𝓝 (0:Tangent)] (fun _ => 0) := hR
  have hj := hd.fderiv
  rw [he.fderiv_eq,fderiv_const] at hj
  intro v
  have hl := congrArg (fun A : Tangent →L[ℝ] ℝ => A v) hj.symm
  simpa only [ContinuousLinearMap.comp_apply,includeTangent_zero_first,ContinuousLinearMap.zero_apply] using hl

private theorem fullPolynomial_read_low {D : ℕ} (G : FullCoefficients D) (e : FullIndex D) :
    coeff (QuadraticMonomialSpan.sourceExponent e.val) (fullPolynomial D G).val = G e := by
  have h := fullCoefficientEquiv_apply D (fullPolynomial D G) e
  rw [← h,fullPolynomial,LinearEquiv.apply_symm_apply]

private theorem normalDerivative_eq_repeated (n : ℕ) (P : MvPolynomial (Fin 3) ℝ) :
    NormalFiltrationAction.normalDerivative n P = repeatedPolynomialPartial 0 n P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    unfold NormalFiltrationAction.normalDerivative at *
    rw [Function.iterate_succ_apply',ih,polynomialPartial_repeated]
    rfl

private theorem read_normal_constant {D : ℕ} (G : FullCoefficients D) (e : FullIndex D)
    (hn : e.val 1 = 0) (hz : e.val 2 = 0) :
    normalValue D G (e.val 0) 0 = ((e.val 0).factorial : ℝ) * G e := by
  have he : QuadraticMonomialSpan.sourceExponent e.val =
      Finsupp.single (0 : Fin 3) (e.val 0) := by
    ext a
    fin_cases a <;> simp [QuadraticMonomialSpan.sourceExponent, Finsupp.single_apply,hn,hz]
  have h := fullPolynomial_read_low G e
  rw [he] at h
  unfold normalValue
  rw [normalDerivative_eq_repeated,MvPolynomial.eval_zero,constantCoeff_eq,coeff_repeatedPolynomialPartial]
  simp only [Finsupp.zero_apply,zero_add,Nat.one_ascFactorial,h]

private theorem read_normal_mixed_linear {D : ℕ} (G : FullCoefficients D) (e : FullIndex D)
    (a : Fin 3) (ha : a ≠ 0)
    (he : QuadraticMonomialSpan.sourceExponent e.val = Finsupp.single a 1 + Finsupp.single 0 1) :
    (fderiv ℝ (normalValue D G 1) 0) (Pi.single a 1) = G e := by
  unfold normalValue
  rw [fderiv_evalPolynomial_zero_single,normalDerivative_eq_repeated,coeff_repeatedPolynomialPartial,
    ← he]
  have h : (Finsupp.single a (1 : ℕ)) 0 = 0 := by
    exact Finsupp.single_eq_of_ne ha
  simp only [h,zero_add,Nat.one_ascFactorial,Nat.factorial_one,Nat.cast_one,one_mul,fullPolynomial_read_low]

private theorem normalValue_low_normal_coeffs {D : ℕ} (G : FullCoefficients D) (κ : ℝ)
    (hκ : κ ≠ 0) (hP : normalValue D G 2 0 = κ)
    (c : Tangent → ℝ) (hc0 : c 0 = 0)
    (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0)
    (hR : ∀ᶠ v in 𝓝 (0:Tangent), normalValue D G 1 ![c v,v 0,v 1] = 0) :
    (∀ e : FullIndex D, e.val 0 ≠ 0 → fullIndexOrder e < 2 → G e = 0) ∧
    (∀ e : FullIndex D, e.val 0 ≠ 0 → fullIndexOrder e = 2 → |κ⁻¹ * G e| ≤ 1) := by
  have hR0 := hR.self_of_nhds
  rw [hc0,physical_origin_vector] at hR0
  have hTan := normalValue_tangent_first_zero G c hc0 hc1 hR
  constructor
  · intro e h0 he
    change e.val 0 + e.val 1 + e.val 2 < 2 at he
    have h := read_normal_constant G e (by omega) (by omega)
    rw [show e.val 0 = 1 by omega,hR0] at h
    simpa using h.symm
  · intro e h0 he
    change e.val 0 + e.val 1 + e.val 2 = 2 at he
    by_cases h2 : e.val 0 = 2
    · have h := read_normal_constant G e (by omega) (by omega)
      rw [h2,hP] at h
      have hg : G e = κ/2 := by norm_num at h; linarith
      rw [hg,← mul_div_assoc,inv_mul_cancel₀ hκ]
      rw [abs_of_nonneg (by norm_num)]
      norm_num
    · have h1 : e.val 0 = 1 := by omega
      have hzero : G e = 0 := by
        by_cases hy : e.val 1 = 1
        · have hz : e.val 2 = 0 := by omega
          have hex : QuadraticMonomialSpan.sourceExponent e.val =
              Finsupp.single (1 : Fin 3) 1 + Finsupp.single 0 1 := by
            ext a
            fin_cases a <;> simp [QuadraticMonomialSpan.sourceExponent,Finsupp.single_apply,h1,hy,hz]
          have h := read_normal_mixed_linear G e 1 (by decide) hex
          have hh := hTan (![1,0] : Tangent)
          have ho : (Pi.single (1 : Fin 3) (1 : ℝ) : PhysicalSpace) = ![0,1,0] := by
            funext a
            fin_cases a <;> simp [Pi.single_apply]
          rw [ho] at h
          exact h.symm.trans hh
        · have hy' : e.val 1 = 0 := by omega
          have hz : e.val 2 = 1 := by omega
          have hex : QuadraticMonomialSpan.sourceExponent e.val =
              Finsupp.single (2 : Fin 3) 1 + Finsupp.single 0 1 := by
            ext a
            fin_cases a <;> simp [QuadraticMonomialSpan.sourceExponent,Finsupp.single_apply,h1,hy',hz]
          have h := read_normal_mixed_linear G e 2 (by decide) hex
          have hh := hTan (![0,1] : Tangent)
          have ho : (Pi.single (2 : Fin 3) (1 : ℝ) : PhysicalSpace) = ![0,0,1] := by
            funext a
            fin_cases a <;> simp [Pi.single_apply]
          rw [ho] at h
          exact h.symm.trans hh
      simp [hzero]

/-- Uniform original-coordinate Taylor bound at the actual normalized
degree-D graph. It needs only a simple normal pivot, the graph's zero
center and gradient, and the full coefficient and inverse-pivot bounds. -/
theorem normalizedGraph_fullDegree_rowBound (D i j : ℕ) (hij : i+j ≤ 2*D+2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : FullCoefficients D) (κ M : ℝ),
      1 ≤ M → κ ≠ 0 → |κ⁻¹| ≤ M → (∀ e, |G e| ≤ M) →
      normalValue D G 2 0 = κ →
      ∀ c : Tangent → ℝ, c 0=0 → HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 →
      ContDiffAt ℝ (i+j : ℕ) c 0 →
      (∀ᶠ v in 𝓝 (0:Tangent), normalValue D G 1 ![c v,v 0,v 1] = 0) →
      |spatialTaylorCoeff i j c| ≤ C * M^(2*(i+j)) := by
  obtain ⟨C,hC,hCb⟩ := centeredDegreeGraph_rowBound D i j hij
  refine ⟨C,hC,?_⟩
  intro G κ M hM hκ0 hκ hG hP c hc0 hc1 hc hR
  obtain ⟨hLow,hTwo⟩ := normalValue_low_normal_coeffs G κ hκ0 hP c hc0 hc1 hR
  have hR0 := hR.self_of_nhds
  rw [hc0,physical_origin_vector] at hR0
  exact hCb G κ M hM hκ0 hκ hG hLow hTwo hR0 hP c hc0 hc1.continuousAt hc hR

end PaperI.NullSlice
