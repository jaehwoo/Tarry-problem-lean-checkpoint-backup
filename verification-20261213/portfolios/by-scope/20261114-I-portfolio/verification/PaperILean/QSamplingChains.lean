import PaperILean.QConstantQuotient
import PaperILean.QCovariantMultiplicity
import PaperILean.QPhysicalMinor

/-! The normalized real chains indexed by the precise binary-cubic tuples of I1827. -/
noncomputable section
open scoped BigOperators TensorProduct
namespace PaperI.QSamplingChains
open QRepresentation QGradedChains QConstantQuotient QCovariantMultiplicity

local instance rationalHomogeneousAddCommGroup (k : ℕ) : AddCommGroup (Homogeneous ℚ k) :=
  (Homogeneous ℚ k).addCommGroup
local instance rationalHomogeneousModule (k : ℕ) : Module ℚ (Homogeneous ℚ k) :=
  (Homogeneous ℚ k).module
local instance realHomogeneousAddCommGroup (k : ℕ) : AddCommGroup (Homogeneous ℝ k) :=
  (Homogeneous ℝ k).addCommGroup
local instance realHomogeneousModule (k : ℕ) : Module ℝ (Homogeneous ℝ k) :=
  (Homogeneous ℝ k).module

/-- A coordinate of an eigenvector in an eigenbasis is supported only at the same eigenvalue. -/
theorem equal_eigenvalue_of_coord_ne_zero {K V I : Type*} [Field K] [AddCommGroup V]
    [Module K V] (b : Basis I K V) (A : Module.End K V) (weights : I → K)
    (hb : ∀ i, A (b i) = weights i • b i) (i : I) {v : V} {weight : K}
    (hv : A v = weight • v) (hne : b.coord i v ≠ 0) : weights i = weight := by
  classical
  have h : (b.coord i).comp A = weights i • b.coord i := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply, hb, map_smul, LinearMap.smul_apply,
      Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    by_cases hj : j = i <;> simp [hj]
  have he := congrArg (fun f : V →ₗ[K] K => f v) h
  simp only [LinearMap.comp_apply, hv, map_smul, LinearMap.smul_apply, smul_eq_mul] at he
  exact (mul_right_cancel₀ hne he).symm

private def bottom (lam : Fin n → ℕ) (j : Fin n) : ChainIndex lam :=
  ⟨j, ⟨0, by omega⟩⟩

private theorem bottom_injective (lam : Fin n → ℕ) : Function.Injective (bottom lam) :=
  fun _ _ h => congrArg Sigma.fst h

/-- A normalized chain basis restricts to exactly the chain bottoms at weight `m`. -/
private def basisLowest (k : ℕ) {n : ℕ} (lam : Fin n → ℕ)
    (b : Basis (ChainIndex lam) ℚ (Homogeneous ℚ k))
    (hb : RationalNormalizedChains k n lam b) (m : ℕ) :
    Basis {j // lam j = m} ℚ (Lowest k m) := by
  classical
  let v : {j // lam j = m} → Lowest k m := fun j =>
    ⟨b (bottom lam j.val), (mem_lowest_iff k m _).mpr
      ⟨by simpa [bottom] using hb.1 j.val ⟨0, by omega⟩,
       by simpa [bottom, j.property] using hb.2 j.val ⟨0, by omega⟩⟩⟩
  have hli : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp (Lowest k m).subtype
    exact b.linearIndependent.comp (bottom lam ∘ Subtype.val)
      ((bottom_injective lam).comp Subtype.val_injective)
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    intro p _
    have hp := (mem_lowest_iff k m p.val).mp p.property
    let term : ChainIndex lam → Lowest k m := fun i =>
      if hi : i.2.val = 0 ∧ lam i.1 = m then
        b.coord i p.val • v ⟨i.1, hi.2⟩ else 0
    have hterm (i : ChainIndex lam) : (term i).val = b.coord i p.val • b i := by
      rcases i with ⟨j,r⟩
      by_cases hr : r.val = 0
      · have he : r = (⟨0, by omega⟩ : Fin (lam j + 1)) := Fin.ext hr
        rw [he]
        by_cases hj : lam j = m
        · simp only [term, Fin.val_mk, hj, and_self, dif_pos, Submodule.coe_smul, v, bottom]
        · have hn : b.coord ⟨j,⟨0, by omega⟩⟩ p.val = 0 := by
            by_contra hne
            have hweight := equal_eigenvalue_of_coord_ne_zero b (Hhom ℚ k)
              (fun i : ChainIndex lam => -(lam i.1 : ℚ) + 2*(i.2.val : ℚ))
              (fun i => hb.2 i.1 i.2) ⟨j,⟨0, by omega⟩⟩ hp.2 hne
            apply hj
            have hcast : (lam j : ℚ) = m := by simpa using hweight
            exact_mod_cast hcast
          simp only [term, Fin.val_mk, true_and, hj, dite_false, Submodule.coe_zero, hn, zero_smul]
      · have hn : b.coord ⟨j,r⟩ p.val = 0 := by
          let s : Fin (lam j) := ⟨r.val-1, by omega⟩
          have h := congrArg (fun f : Homogeneous ℚ k →ₗ[ℚ] ℚ => f p.val)
            (lowering_coordinate lam b (Nhom ℚ k) hb.1 j s)
          simp only [LinearMap.comp_apply, hp.1, map_zero] at h
          have he : (⟨s.val+1, by omega⟩ : Fin (lam j+1)) = r := by
            apply Fin.ext
            change r.val - 1 + 1 = r.val
            omega
          simpa only [he] using h.symm
        simp only [term, hr, false_and, dite_false, Submodule.coe_zero, hn, zero_smul]
    have he : (∑ i, term i) = p := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, hterm, Basis.coord_apply, b.sum_repr]
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    dsimp only [term]
    split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    · exact Submodule.zero_mem _
  exact Basis.mk hli hspan

abbrev Tuples (k : ℕ) := {q // q ∈ EQGain.quadIndices k}

def highest {k : ℕ} (q : Tuples k) : ℕ := EQGain.quadLength q.val - 1

@[simp] theorem highest_add_one {k : ℕ} (q : Tuples k) :
    highest q + 1 = EQGain.quadLength q.val := by simp [highest, EQGain.quadLength]

def top (k : ℕ) : Tuples k := ⟨EQGain.topIndex k, EQGain.topIndex_mem k⟩

@[simp] theorem highest_top (k : ℕ) : highest (top k) = 3*k := by
  simp [highest, top]

theorem highest_le {k : ℕ} (q : Tuples k) : highest q ≤ 3*k := by
  have hdeg : EQGain.quadDegree q.val = k := (Finset.mem_filter.mp q.property).2
  simp only [highest, EQGain.quadDegree, EQGain.quadLength, Nat.add_sub_cancel] at hdeg ⊢
  omega

theorem highest_eq_max {k : ℕ} (q : Tuples k) : highest q = 3*k ↔ q = top k := by
  constructor
  · intro h
    have hdeg : EQGain.quadDegree q.val = k := (Finset.mem_filter.mp q.property).2
    rcases q with ⟨⟨⟨⟨c,e⟩,b⟩,a⟩,hq⟩
    simp only [highest, EQGain.quadDegree, EQGain.quadLength, Nat.add_sub_cancel] at hdeg h
    have hc : c = 0 := by omega
    have hb : b = 0 := by omega
    have he : e = 0 := by omega
    have ha : a = k := by omega
    subst c; subst b; subst e; subst a
    rfl
  · rintro rfl
    exact highest_top _

private theorem tuple_fiber_card (k m : ℕ) :
    Fintype.card {q : Tuples k // highest q = m} = chainMultiplicity k m := by
  classical
  let t := (((Finset.range (k+1) ×ˢ Finset.range 2) ×ˢ Finset.range (k+1))
    ×ˢ Finset.range (k+1))
  let p : EQGain.QuadIndex → Prop := fun q =>
    EQGain.quadDegree q = k ∧ EQGain.quadLength q - 1 = m
  let equiv : {q : Tuples k // highest q = m} ≃ ↥(t.filter p) :=
    { toFun := fun q => ⟨q.val.val, by
        have h := Finset.mem_filter.mp q.val.property
        exact Finset.mem_filter.mpr ⟨h.1, h.2, q.property⟩⟩
      invFun := fun q => ⟨⟨q.val, by
        have h := Finset.mem_filter.mp q.property
        exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩⟩,
          (Finset.mem_filter.mp q.property).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr equiv, Fintype.card_coe, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [t, p, Finset.sum_product, EQGain.quadDegree, EQGain.quadLength,
    Nat.add_sub_cancel, chainMultiplicity]

abbrev QChainIndex (k : ℕ) := Σ j : Tuples k, Fin (highest j + 1)

/-- Exact binary-cubic indexing and both normalized chain-operator actions over the reals. -/
theorem exists_real_chains (hc : PublishedSL2Classification) (hcov : PublishedBinaryCubicCovariants)
    (k : ℕ) :
    ∃ b : Basis (QChainIndex k) ℝ (Homogeneous ℝ k),
      (∀ (j : Tuples k) (r : Fin (highest j + 1)), Nhom ℝ k (b ⟨j,r⟩) =
        if h : 0 < r.val then b ⟨j,⟨r.val-1, by exact (Nat.sub_le ..).trans_lt r.isLt⟩⟩ else 0) ∧
      (∀ (j : Tuples k) (r : Fin (highest j + 1)), Hhom ℝ k (b ⟨j,r⟩) =
        (-(highest j : ℝ) + 2*(r.val : ℝ)) • b ⟨j,r⟩) := by
  classical
  obtain ⟨n,lam,b,hb⟩ := exists_rational_normalized_chains hc k
  let fibers (m : ℕ) : {j // lam j = m} ≃ {q : Tuples k // highest q = m} :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_basis (basisLowest k lam b hb m), tuple_fiber_card]
      exact lowest_finrank_eq_chainMultiplicity hcov k m)
  let e : Fin n ≃ Tuples k := Equiv.ofFiberEquiv fibers
  have he (j : Fin n) : highest (e j) = lam j := Equiv.ofFiberEquiv_map fibers j
  let indexEquiv : ChainIndex lam ≃ QChainIndex k :=
    Equiv.sigmaCongr e (fun j => finCongr (congrArg (· + 1) (he j).symm))
  let c := ((b.baseChange ℝ).map (QPhysicalMinor.realHomogeneousScalarExtension k)).reindex indexEquiv
  have hbase (j : Fin n) (r : Fin (lam j+1)) :
      c (indexEquiv ⟨j,r⟩) =
        QPhysicalMinor.realHomogeneousScalarExtension k (1 ⊗ₜ[ℚ] b ⟨j,r⟩) := by
    simp only [c, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply,
      Basis.baseChange_apply]
  refine ⟨c,?_,?_⟩
  · rintro j r
    obtain ⟨j', r', hidx⟩ : ∃ (j' : Fin n) (r' : Fin (lam j' + 1)),
        indexEquiv ⟨j',r'⟩ = ⟨j,r⟩ := by
      obtain ⟨⟨j',r'⟩, hp⟩ := indexEquiv.surjective ⟨j,r⟩
      exact ⟨j',r',hp⟩
    have hj : e j' = j := congrArg Sigma.fst hidx
    have hr : r'.val = r.val := congrArg (fun a : QChainIndex k => a.2.val) hidx
    rw [← hidx, hbase, ← QPhysicalMinor.realScalarExtension_N,
      TensorProduct.AlgebraTensorModule.lTensor_tmul, hb.1]
    by_cases h : 0 < r.val
    · have h' : 0 < r'.val := by omega
      rw [dif_pos h, dif_pos h']
      rw [← hbase]
      congr 1
      apply Sigma.ext hj
      exact (Fin.heq_ext_iff (congrArg (fun t : Tuples k => highest t + 1) hj)).2
        (by change r'.val - 1 = r.val - 1
            exact congrArg (fun x : ℕ => x-1) hr)
    · rw [dif_neg h, dif_neg (by omega : ¬ 0 < r'.val), TensorProduct.tmul_zero, (QPhysicalMinor.realHomogeneousScalarExtension k).map_zero]
  · rintro j r
    obtain ⟨⟨j',r'⟩, hidx⟩ := indexEquiv.surjective ⟨j,r⟩
    have hj : e j' = j := congrArg Sigma.fst hidx
    have hr : r'.val = r.val := congrArg (fun a : QChainIndex k => a.2.val) hidx
    have hl := he j'
    rw [hj] at hl
    rw [← hidx, hbase, ← QPhysicalMinor.realScalarExtension_H,
      TensorProduct.AlgebraTensorModule.lTensor_tmul, hb.2,
      TensorProduct.tmul_smul]
    let z : ℚ := -(lam j' : ℚ) + 2*(r'.val : ℚ)
    have heal : (z • (1 : ℝ)) = algebraMap ℚ ℝ z := by simp [Algebra.smul_def]
    have htmul : (z • ((1 : ℝ) ⊗ₜ[ℚ] b ⟨j',r'⟩)) =
        (algebraMap ℚ ℝ z) • ((1 : ℝ) ⊗ₜ[ℚ] b ⟨j',r'⟩) := by
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', heal, smul_eq_mul, mul_one]
    rw [htmul, (QPhysicalMinor.realHomogeneousScalarExtension k).map_smul]
    congr 1
    have hcast : (highest j : ℝ) = (lam j' : ℝ) := by exact_mod_cast hl
    have hrcast : (r'.val : ℝ) = (r.val : ℝ) := by exact_mod_cast hr
    simp [z, hcast, hrcast]

end PaperI.QSamplingChains
