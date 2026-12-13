import PaperILean.QSamplingQuotient

/-! Exact Hermite output rows from the polynomial Q flow, after deleting the scalar line. -/
noncomputable section
open scoped BigOperators
namespace PaperI.QSamplingReadout
open QRepresentation QSamplingFlow QSamplingChains QSamplingMonomials QSamplingQuotient

local instance (k : ℕ) : AddCommGroup (Homogeneous ℝ k) := (Homogeneous ℝ k).addCommGroup
local instance (k : ℕ) : Module ℝ (Homogeneous ℝ k) := (Homogeneous ℝ k).module
local instance (k : ℕ) : DecidableEq (Tuples k) := Classical.decEq _
local instance (k : ℕ) : DecidableEq (QChainIndex k) := Classical.decEq _
local instance (k : ℕ) : DecidableEq (SampleIndex k) := Classical.decEq _
local instance (k : ℕ) : DecidableEq (MonomialIndex k) := Classical.decEq _
local instance (k : ℕ) : Fintype (HomogeneousIndex k) := Fintype.ofFinite _
local instance (k : ℕ) : DecidableEq (HomogeneousIndex k) := Classical.decEq _

private abbrev HSpace (k : ℕ) := Homogeneous ℝ k
private abbrev ell (k : ℕ) (j : Tuples k) := highest j + 1
private abbrev chainPolynomial {k : ℕ} (b : ChainBasis k) (j : Tuples k) (v : HSpace k) :
    Polynomial ℝ := QChainSampling.sourceChainPolynomial (ell k) b j v

/-- `t mod M` picks the node, and `floor(t/M)` its derivative order. The longest
chain starts at order one, to annihilate exactly its deleted bottom coordinate. -/
def nodeIndex (M : ℕ) (hM : 0 < M) {k : ℕ} (a : SampleIndex k) : Fin M :=
  ⟨a.2.val % M, Nat.mod_lt _ hM⟩

def outputIndex (M : ℕ) {k : ℕ} (a : SampleIndex k) : QChainIndex k :=
  ⟨a.1,⟨chainOffset a.1 + a.2.val / M, by
    have h₁ := Nat.div_le_self a.2.val M
    have h₂ := offset_add_length a.1
    have h₃ := a.2.isLt
    omega⟩⟩

def pullbackHomogeneous (k : ℕ) (t : ℝ) : Module.End ℝ (HSpace k) :=
  (homogeneousPullback t).toLinearMap.restrict
    (fun p hp => homogeneousPullback_preserves k t p hp)

private theorem iterate_generator_val {k : ℕ} (r : ℕ) (v : HSpace k) :
    ((Nhom ℝ k ^ r) v).val = (N ℝ)^[r] v.val := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
    change N ℝ (((Nhom ℝ k)^r) v).val = _
    rw [ih]

private theorem chainPolynomial_coeff {k : ℕ} (b : ChainBasis k)
    (j : Tuples k) (q : HSpace k) (s : Fin (ell k j)) :
      (chainPolynomial b j q).coeff s.val = b.coord ⟨j,s⟩ q / (s.val.factorial : ℝ) := by
  classical
  unfold chainPolynomial
  rw [QChainSampling.sourceChainPolynomial_eq_sum, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Basis.equivFun_apply, Basis.coord_apply, Fin.ext_iff]
  rw [Finset.sum_eq_single s]
  · simp
  · intro i hi hne
    exact if_neg (fun hv => hne (Fin.ext hv))
  · simp

private theorem chainPolynomial_coeff_zero {k : ℕ} (b : ChainBasis k)
    (j : Tuples k) (q : HSpace k) : (chainPolynomial b j q).coeff 0 =
      b.coord ⟨j,⟨0, Nat.zero_lt_succ _⟩⟩ q := by
  simpa only [Fin.val_mk, Nat.factorial_zero, Nat.cast_one, div_one] using
    chainPolynomial_coeff b j q ⟨0, Nat.zero_lt_succ _⟩

private theorem coord_after_generator {k : ℕ} (b : ChainBasis k) (hb : HasLowering b)
    (j : Tuples k) (r : ℕ) (hr : r < ell k j) (v : HSpace k) :
    b.coord ⟨j,⟨0, Nat.zero_lt_succ _⟩⟩ ((Nhom ℝ k ^ r) v) =
      b.coord ⟨j,⟨r,hr⟩⟩ v := by
  classical
  have h := congrArg (fun p : Polynomial ℝ => p.coeff 0)
    (QChainSampling.sourceChainPolynomial_iterate_lowering (ell k) b
      (Nhom ℝ k) (fun a => hb a.1 a.2) j r v)
  change (chainPolynomial b j ((Nhom ℝ k ^ r) v)).coeff 0 =
    (Polynomial.derivative^[r] (chainPolynomial b j v)).coeff 0 at h
  rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self] at h
  have h0 := chainPolynomial_coeff_zero b j ((Nhom ℝ k ^ r) v)
  have hr' := chainPolynomial_coeff b j v ⟨r,hr⟩
  simp only [Fin.val_mk] at hr'
  rw [h0, hr', nsmul_eq_mul, mul_div_cancel₀ _ (by positivity : (r.factorial : ℝ) ≠ 0)] at h
  exact h

/-- The specified Hermite derivative reads the actual sampled coordinate. -/
theorem readout_at {k : ℕ} (b : ChainBasis k) (hb : HasLowering b)
    (v : HSpace k) (j : Tuples k) (r : ℕ) (hr : r < ell k j) (t : ℝ) :
    (Polynomial.derivative^[r] (chainPolynomial b j v)).eval t =
      b.coord ⟨j,⟨r,hr⟩⟩ (pullbackHomogeneous k t v) := by
  let i : QChainIndex k := ⟨j,⟨r,hr⟩⟩
  obtain ⟨f, hf⟩ := (b.coord i).exists_extend
  have hfun (p : HSpace k) : f p.val = b.coord i p :=
    congrArg (fun g : HSpace k →ₗ[ℝ] ℝ => g p) hf
  rw [← QChainSampling.sourceChainPolynomial_iterate_lowering (ell k) b
      (Nhom ℝ k) (fun a => hb a.1 a.2) j r v]
  have he : chainPolynomial b j ((Nhom ℝ k ^ r) v) =
      functionalPolynomial f (timePullback v.val) := by
    ext s
    have h := congrArg (fun p : Polynomial ℝ => p.coeff 0)
      (QChainSampling.sourceChainPolynomial_iterate_lowering (ell k) b
        (Nhom ℝ k) (fun a => hb a.1 a.2) j s ((Nhom ℝ k ^ r) v))
    change (chainPolynomial b j ((Nhom ℝ k ^ s) ((Nhom ℝ k ^ r) v))).coeff 0 =
      (Polynomial.derivative^[s] (chainPolynomial b j ((Nhom ℝ k ^ r) v))).coeff 0 at h
    rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, chainPolynomial_coeff_zero,
      nsmul_eq_mul, ← Module.End.mul_apply, ← pow_add, add_comm s r, pow_add,
      Module.End.mul_apply, coord_after_generator b hb j r hr] at h
    have hh := factorial_mul_functional_coeff f v.val s
    rw [← iterate_generator_val, hfun] at hh
    have hne : (s.factorial : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    exact h.symm.trans hh.symm
  change (chainPolynomial b j ((Nhom ℝ k ^ r) v)).eval t = _
  rw [he, eval_functionalPolynomial, eval_timePullback]
  exact hfun (pullbackHomogeneous k t v)

/-- Homogeneous representative of the literal physical coefficient list. -/
def liftCoefficients (k : ℕ) : CoefficientSpace k →ₗ[ℝ] HSpace k :=
  (homogeneousBasis ℝ k).equivFun.symm.toLinearMap.comp
    (LinearMap.pi (fun d => match (fullIndexEquiv k).symm d with
      | none => 0
      | some μ => LinearMap.proj μ))

/-- Coordinates of the chosen Hermite rows on the exact coefficient space. -/
def virtualReadout {k M : ℕ} (b : ChainBasis k) (hM : 0 < M) (nodes : Fin M → ℝ) :
    CoefficientSpace k →ₗ[ℝ] (SampleIndex k → ℝ) :=
  LinearMap.pi (fun a => ((b.coord (outputIndex M a)).comp
    (pullbackHomogeneous k (nodes (nodeIndex M hM a)))).comp (liftCoefficients k))

@[simp] theorem virtualReadout_apply {k M : ℕ} (b : ChainBasis k) (hM : 0 < M)
    (nodes : Fin M → ℝ) (c : CoefficientSpace k) (a : SampleIndex k) :
    virtualReadout b hM nodes c a = b.coord (outputIndex M a)
      (pullbackHomogeneous k (nodes (nodeIndex M hM a)) (liftCoefficients k c)) := rfl

private theorem coord_liftCoefficients {k : ℕ} (c : CoefficientSpace k) (d : HomogeneousIndex k) :
    (homogeneousBasis ℝ k).coord d (liftCoefficients k c) =
      (Option.elim' 0 c ((fullIndexEquiv k).symm d)) := by
  simp only [Basis.coord_apply, ← Basis.equivFun_apply, liftCoefficients, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.pi_apply]
  cases (fullIndexEquiv k).symm d <;> rfl

private theorem liftCoefficients_injective (k : ℕ) : Function.Injective (liftCoefficients k) := by
  intro x y h
  funext μ
  have he := congrArg ((homogeneousBasis ℝ k).coord (liftIndex μ)) h
  have hp : (fullIndexEquiv k).symm (liftIndex μ) = some μ :=
    (fullIndexEquiv k).symm_apply_eq.mpr (fullIndexEquiv_some μ).symm
  simpa only [coord_liftCoefficients, hp, Option.elim'] using he

@[simp] theorem liftCoefficients_single {k : ℕ} (μ : MonomialIndex k) :
    liftCoefficients k (Pi.single μ 1) = homogeneousBasis ℝ k (liftIndex μ) := by
  classical
  apply (homogeneousBasis ℝ k).equivFun.injective
  funext d
  rw [Basis.equivFun_apply, ← Basis.coord_apply, coord_liftCoefficients, Basis.equivFun_self]
  cases h : (fullIndexEquiv k).symm d with
  | none =>
    have hne : d ≠ liftIndex μ := fun h' => by
      subst d
      have he := (fullIndexEquiv k).symm_apply_apply (some μ)
      rw [fullIndexEquiv_some, h] at he
      cases he
    simp [Pi.single_apply, hne, Ne.symm hne]
  | some ν =>
    have hν : d = liftIndex ν := (fullIndexEquiv k).symm_apply_eq.mp h
    rw [hν]
    by_cases he : ν = μ
    · simp [he]
    · have hne : liftIndex ν ≠ liftIndex μ := fun hh => by
        have h' := congrArg (fun i : HomogeneousIndex k => dropExponent i.val) hh
        simp only [drop_liftIndex] at h'
        exact he (QSamplingMonomials.monomialExponent_injective h')
      simp [Pi.single_apply, he, hne, Ne.symm hne]

private theorem polynomial_on_shortened_chain {k : ℕ} (b : ChainBasis k) (v : HSpace k) (j : Tuples k) :
    (Polynomial.derivative^[chainOffset j] (chainPolynomial b j v)).degree < shortenedLength j := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro s hs
  rw [Polynomial.coeff_iterate_derivative]
  have hp : (chainPolynomial b j v).degree < ell k j :=
    Polynomial.mem_degreeLT.mp (QChainSampling.sourceChainPolynomial (ell k) b j v).property
  have he : ell k j ≤ s + chainOffset j := by
    have hh := offset_add_length j
    change highest j + 1 ≤ s + chainOffset j
    omega
  rw [(Polynomial.degree_lt_iff_coeff_zero _ _).mp hp _ he, smul_zero]

private theorem coord_via_shortened_polynomial {k : ℕ} (b : ChainBasis k) (v : HSpace k)
    (a : SampleIndex k) :
    ((Polynomial.derivative^[chainOffset a.1] (chainPolynomial b a.1 v)).coeff a.2.val) =
      ((a.2.val + chainOffset a.1).descFactorial (chainOffset a.1) : ℝ) *
        (b.coord (originalIndex a) v / ((a.2.val + chainOffset a.1).factorial : ℝ)) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  have h := chainPolynomial_coeff b a.1 v (originalIndex a).2
  change (chainPolynomial b a.1 v).coeff (chainOffset a.1 + a.2.val) =
    b.coord (originalIndex a) v / ((chainOffset a.1 + a.2.val).factorial : ℝ) at h
  rw [add_comm (chainOffset a.1)] at h
  rw [h]

/-- The shortened Hermite rows are injective on all the original nonconstant columns. -/
theorem virtualReadout_injective {k M : ℕ} (hermite : BalancedHermite.PublishedHermiteUniqueness)
    (b : ChainBasis k) (hN : HasLowering b) (hW : HasWeights b) (hM : 0 < M)
    (nodes : Fin M → ℝ) (hnodes : Function.Injective nodes) :
    Function.Injective (virtualReadout b hM nodes) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  let v := liftCoefficients k c
  let p (j : Tuples k) : Polynomial.degreeLT ℝ (shortenedLength j) :=
    ⟨Polynomial.derivative^[chainOffset j] (chainPolynomial b j v),
      Polynomial.mem_degreeLT.mpr (polynomial_on_shortened_chain b v j)⟩
  have hz (j : Tuples k) : p j = 0 := by
    apply BalancedHermite.balancedEvaluation_injective hermite _ M hM nodes hnodes
    funext r
    have hr := congrArg (fun f : SampleIndex k → ℝ => f ⟨j,r⟩) hc
    rw [BalancedHermite.balancedEvaluation_apply, map_zero]
    change (Polynomial.derivative^[r.val / M]
      (Polynomial.derivative^[chainOffset j] (chainPolynomial b j v))).eval _ = 0
    rw [← Function.iterate_add_apply, add_comm (r.val / M)]
    have he := readout_at b hN v j (chainOffset j + r.val / M) (outputIndex M ⟨j,r⟩).2.isLt
      (nodes (nodeIndex M hM ⟨j,r⟩))
    exact he.trans (virtualReadout_apply b hM nodes c ⟨j,r⟩ ▸ hr)
  have hnon (a : SampleIndex k) : b.coord (originalIndex a) v = 0 := by
    have h := congrArg (fun q : Polynomial.degreeLT ℝ (shortenedLength a.1) =>
      (q : Polynomial ℝ).coeff a.2.val) (hz a.1)
    change (Polynomial.derivative^[chainOffset a.1] (chainPolynomial b a.1 v)).coeff a.2.val = 0 at h
    rw [coord_via_shortened_polynomial] at h
    have hne : ((a.2.val + chainOffset a.1).descFactorial (chainOffset a.1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega))
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hne)).resolve_right (by positivity)
  have hval : v = b.coord (scalarChain k) v • b (scalarChain k) := by
    apply b.equivFun.injective
    funext i
    obtain ⟨a, rfl⟩ := (fullChainEquiv k).surjective i
    cases a with
    | none => simp [Basis.equivFun_apply, Basis.coord_apply]
    | some a =>
      have hz' := hnon a
      simp only [Basis.coord_apply] at hz'
      simp [Basis.equivFun_apply, hz', Finsupp.single_apply,
        Ne.symm (originalIndex_ne_scalar a)]
  have hconstant : (homogeneousBasis ℝ k).coord (scalarIndex k) v = 0 := by
    change (homogeneousBasis ℝ k).coord (scalarIndex k) (liftCoefficients k c) = 0
    rw [coord_liftCoefficients, show (fullIndexEquiv k).symm (scalarIndex k) = none from
      (fullIndexEquiv k).symm_apply_apply none]
    rfl
  have hscalar_ne : (homogeneousBasis ℝ k).coord (scalarIndex k) (b (scalarChain k)) ≠ 0 := by
    intro he
    have hkill (d : HomogeneousIndex k) : b.coord (scalarChain k) (homogeneousBasis ℝ k d) = 0 := by
      by_cases hd : d = scalarIndex k
      · subst d
        have hzero (i : QChainIndex k) (hi : i ≠ scalarChain k) :
            b.coord i (homogeneousBasis ℝ k (scalarIndex k)) = 0 := by
          by_contra hne
          exact chainGrade_ne_zero hi ((grade_of_coord b hW i (scalarIndex k) hne).trans (scalarIndex_grade k))
        have hs : homogeneousBasis ℝ k (scalarIndex k) =
            b.coord (scalarChain k) (homogeneousBasis ℝ k (scalarIndex k)) • b (scalarChain k) := by
          apply b.equivFun.injective
          funext i
          by_cases hi : i = scalarChain k
          · simp [hi, Basis.equivFun_apply, Basis.coord_apply]
          · have hh := hzero i hi
            simp only [Basis.coord_apply] at hh
            simp [Basis.equivFun_apply, hh, Finsupp.single_apply, Ne.symm hi]
        have ha := congrArg ((homogeneousBasis ℝ k).coord (scalarIndex k)) hs
        simp [he, Basis.coord_apply] at ha
      · have hgrade : monomialGrade d ≠ 0 := by
          intro hz'
          unfold monomialGrade at hz'
          have hN : 3 * d.val 0 + 2 * d.val 1 + d.val 2 = 0 := by exact_mod_cast hz'
          have h0 : d.val 0 = 0 := by omega
          have h1 : d.val 1 = 0 := by omega
          have h2 : d.val 2 = 0 := by omega
          obtain ⟨a, ha⟩ := (fullIndexEquiv k).surjective d
          cases a with
          | none => exact hd ha.symm
          | some μ =>
            have hμ := μ.property.1
            simp only [totalDegree, Fin.sum_univ_three] at hμ
            rw [← ha, fullIndexEquiv_some] at h0 h1 h2
            change (liftedExponent k (monomialExponent μ)) (0 : Fin 3).castSucc = 0 at h0
            change (liftedExponent k (monomialExponent μ)) (1 : Fin 3).castSucc = 0 at h1
            change (liftedExponent k (monomialExponent μ)) (2 : Fin 3).castSucc = 0 at h2
            simp only [liftedExponent_castSucc, monomialExponent_apply] at h0 h1 h2
            omega
        by_contra hne
        exact hgrade ((grade_of_coord b hW _ _ hne).symm.trans (scalarChain_grade k))
    have hmap : b.coord (scalarChain k) = 0 := by
      apply (homogeneousBasis ℝ k).ext
      intro d
      exact hkill d
    have hone := congrArg (fun f : HSpace k →ₗ[ℝ] ℝ => f (b (scalarChain k))) hmap
    simp [Basis.coord_apply] at hone
  have hzero := congrArg ((homogeneousBasis ℝ k).coord (scalarIndex k)) hval
  rw [hconstant, map_smul, smul_eq_mul] at hzero
  have hzv : v = 0 := by
    rw [hval, (mul_eq_zero.mp hzero.symm).resolve_right hscalar_ne, zero_smul]
  apply liftCoefficients_injective k
  simpa only [v, map_zero] using hzv

/-- The coefficient matrix changing a homogeneous monomial output at the same
node to the chosen chain coordinate. The scalar coefficient is absent. -/
def rowCombination {k M : ℕ} (b : ChainBasis k) (hM : 0 < M) :
    Matrix (SampleIndex k) (Fin M × MonomialIndex k) ℝ :=
  fun a q => if q.1 = nodeIndex M hM a then
    b.coord (outputIndex M a) (homogeneousBasis ℝ k (liftIndex q.2)) else 0

theorem rowCombination_support {k M : ℕ} (b : ChainBasis k) (hW : HasWeights b) (hM : 0 < M)
    (a : SampleIndex k) (q : Fin M × MonomialIndex k) (hne : rowCombination b hM a q ≠ 0) :
    q.1 = nodeIndex M hM a ∧ monomialGrade (liftIndex q.2) = chainGrade (outputIndex M a) := by
  by_cases h : q.1 = nodeIndex M hM a
  · simp only [rowCombination, h, if_true] at hne
    exact ⟨h,(grade_of_coord b hW _ _ hne).symm⟩
  · simp [rowCombination, h] at hne

private theorem outputIndex_ne_scalar {k : ℕ} (M : ℕ) (a : SampleIndex k) :
    outputIndex M a ≠ scalarChain k := by
  intro h
  have hj := congrArg Sigma.fst h
  have hr := congrArg (fun i : QChainIndex k => i.2.val) h
  change chainOffset a.1 + a.2.val / M = 0 at hr
  change a.1 = top k at hj
  simp [chainOffset, hj] at hr

/-- Every selected virtual row is the stated linear combination of actual
nonconstant monomial rows at the same node and natural grade. -/
theorem rowCombination_mul {k M : ℕ} (b : ChainBasis k) (hW : HasWeights b) (hM : 0 < M)
    (nodes : Fin M → ℝ) :
    rowCombination b hM * QSamplingExponent.sampleMatrix k nodes =
      (fun a μ => virtualReadout b hM nodes (Pi.single μ 1) a : Matrix (SampleIndex k) (MonomialIndex k) ℝ) := by
  classical
  ext a μ
  simp only [Matrix.mul_apply, rowCombination, virtualReadout_apply, liftCoefficients_single]
  rw [Fintype.sum_prod_type]
  let p := pullbackHomogeneous k (nodes (nodeIndex M hM a)) (homogeneousBasis ℝ k (liftIndex μ))
  have hsum : (∑ t : Fin M, ∑ ν : MonomialIndex k,
      (if t = nodeIndex M hM a then
        b.coord (outputIndex M a) (homogeneousBasis ℝ k (liftIndex ν)) else 0) *
          QSamplingExponent.sampleMatrix k nodes (t,ν) μ) =
    ∑ ν : MonomialIndex k, b.coord (outputIndex M a) (homogeneousBasis ℝ k (liftIndex ν)) *
      QSamplingExponent.sampleMatrix k nodes (nodeIndex M hM a, ν) μ := by
    rw [Finset.sum_eq_single (nodeIndex M hM a)]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  rw [hsum]
  have hentry (ν : MonomialIndex k) :=
    (physical_homogeneous_coeff p ν).trans
      (physical_entry nodes (nodeIndex M hM a) ν μ)
  have he := congrArg (b.coord (outputIndex M a)) ((homogeneousBasis ℝ k).sum_repr p)
  simp only [map_sum, map_smul, smul_eq_mul, ← Basis.coord_apply] at he
  rw [← (fullIndexEquiv k).sum_comp
    (fun d => (homogeneousBasis ℝ k).coord d p * b.coord (outputIndex M a) (homogeneousBasis ℝ k d)),
    Fintype.sum_option] at he
  have hscalar : b.coord (outputIndex M a) (homogeneousBasis ℝ k (scalarIndex k)) = 0 := by
    by_contra hne
    exact chainGrade_ne_zero (outputIndex_ne_scalar M a)
      ((grade_of_coord b hW _ _ hne).trans (scalarIndex_grade k))
  simpa only [fullIndexEquiv_none, fullIndexEquiv_some, hscalar, mul_zero, zero_mul, zero_add,
    hentry, mul_comm] using he

end PaperI.QSamplingReadout
