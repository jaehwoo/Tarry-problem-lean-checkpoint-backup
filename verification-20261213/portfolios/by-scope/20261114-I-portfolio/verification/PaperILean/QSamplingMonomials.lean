import PaperILean.QSamplingFlow
import PaperILean.QSamplingExponent

/-! The literal homogeneous monomials before, and after, omitting the constant. -/
noncomputable section
open scoped BigOperators
namespace PaperI.QSamplingMonomials
open QRepresentation QSamplingFlow

local instance (k : ℕ) : AddCommGroup (Homogeneous ℝ k) := (Homogeneous ℝ k).addCommGroup
local instance (k : ℕ) : Module ℝ (Homogeneous ℝ k) := (Homogeneous ℝ k).module
local instance (k : ℕ) : Fintype (HomogeneousIndex k) := Fintype.ofFinite _
local instance (k : ℕ) : DecidableEq (HomogeneousIndex k) := Classical.decEq _

private theorem degree_eq_three (d : Fin 3 →₀ ℕ) : d.degree = d 0 + d 1 + d 2 := by
  change d.sum (fun _ e => e) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]

private theorem degree_eq_four (d : Fin 4 →₀ ℕ) : d.degree = d 0 + d 1 + d 2 + d 3 := by
  change d.sum (fun _ e => e) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]

def dropExponent (d : Fin 4 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => d i.castSucc)

@[simp] theorem dropExponent_apply (d : Fin 4 →₀ ℕ) (i : Fin 3) :
    dropExponent d i = d i.castSucc := rfl

def liftedExponent (k : ℕ) (d : Fin 3 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc d (k - d.degree))

@[simp] theorem liftedExponent_castSucc (k : ℕ) (d : Fin 3 →₀ ℕ) (i : Fin 3) :
    liftedExponent k d i.castSucc = d i := by
  change Fin.snoc (α := fun _ : Fin 4 => ℕ) (fun j => d j) (k - d.degree) i.castSucc = d i
  exact Fin.snoc_castSucc (α := fun _ : Fin 4 => ℕ) _ _ _

@[simp] theorem liftedExponent_last (k : ℕ) (d : Fin 3 →₀ ℕ) :
    liftedExponent k d (Fin.last 3) = k - d.degree := by
  change Fin.snoc (α := fun _ : Fin 4 => ℕ) (fun j => d j) (k - d.degree) (Fin.last 3) = k - d.degree
  exact Fin.snoc_last (α := fun _ : Fin 4 => ℕ) _ _

private theorem liftedExponent_degree (k : ℕ) (d : Fin 3 →₀ ℕ) (hd : d.degree ≤ k) :
    (liftedExponent k d).degree = k := by
  rw [degree_eq_four]
  change liftedExponent k d (0 : Fin 3).castSucc + liftedExponent k d (1 : Fin 3).castSucc +
    liftedExponent k d (2 : Fin 3).castSucc + liftedExponent k d (Fin.last 3) = k
  rw [liftedExponent_castSucc, liftedExponent_castSucc, liftedExponent_castSucc, liftedExponent_last,
    ← degree_eq_three]
  omega

private theorem drop_degree_le {k : ℕ} (d : HomogeneousIndex k) : (dropExponent d.val).degree ≤ k := by
  have hd := d.property
  rw [degree_eq_four] at hd
  rw [degree_eq_three, dropExponent_apply, dropExponent_apply, dropExponent_apply]
  exact (Nat.le_add_right _ _).trans_eq hd

private theorem lift_drop {k : ℕ} (d : HomogeneousIndex k) : liftedExponent k (dropExponent d.val) = d.val := by
  apply Finsupp.ext
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [liftedExponent_last, degree_eq_three, dropExponent_apply, dropExponent_apply, dropExponent_apply]
    have he := d.property
    rw [degree_eq_four] at he
    change k - (d.val 0 + d.val 1 + d.val 2) = d.val 3
    omega
  · simp

private theorem index_degree {k : ℕ} (μ : MonomialIndex k) :
    1 ≤ (monomialExponent μ).degree ∧ (monomialExponent μ).degree ≤ k := by
  change 1 ≤ (monomialExponent μ).sum (fun _ e => e) ∧
    (monomialExponent μ).sum (fun _ e => e) ≤ k
  rw [sum_monomialExponent]
  exact μ.property

/-- The lift of a physical nonconstant monomial. -/
def liftIndex {k : ℕ} (μ : MonomialIndex k) : HomogeneousIndex k :=
  ⟨liftedExponent k (monomialExponent μ), liftedExponent_degree k _ (index_degree μ).2⟩

/-- The lift of the omitted scalar line. -/
def scalarIndex (k : ℕ) : HomogeneousIndex k :=
  ⟨liftedExponent k 0, liftedExponent_degree k 0 (by rw [degree_eq_three]; simp)⟩

@[simp] theorem drop_liftIndex {k : ℕ} (μ : MonomialIndex k) :
    dropExponent (liftIndex μ).val = monomialExponent μ := by
  ext i
  simp [liftIndex]

@[simp] theorem drop_scalarIndex (k : ℕ) : dropExponent (scalarIndex k).val = 0 := by
  ext i
  simp [scalarIndex]

private theorem drop_injective {k : ℕ} (d e : HomogeneousIndex k)
    (h : dropExponent d.val = dropExponent e.val) : d = e := by
  apply Subtype.ext
  rw [← lift_drop d, ← lift_drop e, h]

theorem monomialExponent_injective {k : ℕ} : Function.Injective (monomialExponent (k := k)) :=
  fun _ _ h => (monomialIndexEquiv k).injective (Subtype.ext h)

private theorem nonconstant_of_degree_ne_zero (d : Fin 3 →₀ ℕ) (hd : d ≠ 0) : 1 ≤ d.degree := by
  by_contra! h
  apply hd
  have h0 : d.degree = 0 := by omega
  ext i
  exact Nat.eq_zero_of_le_zero (h0 ▸ Finsupp.le_degree i d)

/-- All homogeneous monomials correspond to a scalar or exactly one physical monomial. -/
def fullIndexEquiv (k : ℕ) : Option (MonomialIndex k) ≃ HomogeneousIndex k := by
  classical
  let f : Option (MonomialIndex k) → HomogeneousIndex k := Option.elim' (scalarIndex k) liftIndex
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    cases a <;> cases b
    · rfl
    · rename_i b
      have he := congrArg (fun i : HomogeneousIndex k => dropExponent i.val) h
      change dropExponent (scalarIndex k).val = dropExponent (liftIndex b).val at he
      rw [drop_scalarIndex, drop_liftIndex] at he
      have hd : (monomialExponent b).degree = 0 := by rw [← he, degree_eq_three]; simp
      have hb := (index_degree b).1
      omega
    · rename_i a
      have he := congrArg (fun i : HomogeneousIndex k => dropExponent i.val) h
      change dropExponent (liftIndex a).val = dropExponent (scalarIndex k).val at he
      rw [drop_scalarIndex, drop_liftIndex] at he
      have hd : (monomialExponent a).degree = 0 := by rw [he, degree_eq_three]; simp
      have ha := (index_degree a).1
      omega
    · rename_i a b
      have he := congrArg (fun i : HomogeneousIndex k => dropExponent i.val) h
      change dropExponent (liftIndex a).val = dropExponent (liftIndex b).val at he
      rw [drop_liftIndex, drop_liftIndex] at he
      rw [monomialExponent_injective he]
  · intro d
    by_cases h : dropExponent d.val = 0
    · exact ⟨none, drop_injective _ _ ((drop_scalarIndex k).trans h.symm)⟩
    · let e : nonconstantExponentSet k := ⟨dropExponent d.val, by
        change 1 ≤ (dropExponent d.val).degree ∧ (dropExponent d.val).degree ≤ k
        exact ⟨nonconstant_of_degree_ne_zero _ h, drop_degree_le d⟩⟩
      let μ := (monomialIndexEquiv k).symm e
      refine ⟨some μ, drop_injective _ _ ?_⟩
      change dropExponent (liftIndex μ).val = dropExponent d.val
      rw [drop_liftIndex]
      exact congrArg Subtype.val ((monomialIndexEquiv k).apply_symm_apply e)

@[simp] theorem fullIndexEquiv_none (k : ℕ) : fullIndexEquiv k none = scalarIndex k := rfl
@[simp] theorem fullIndexEquiv_some {k : ℕ} (μ : MonomialIndex k) : fullIndexEquiv k (some μ) = liftIndex μ := rfl

/-- The homogeneous basis vector has the corresponding actual monomial. -/
theorem homogeneousBasis_val (k : ℕ) (d : HomogeneousIndex k) :
    ((homogeneousBasis ℝ k) d).val = MvPolynomial.monomial d.val 1 := by
  apply MvPolynomial.ext
  intro e
  by_cases he : e.degree = k
  · have h : (homogeneousBasis ℝ k).repr ((homogeneousBasis ℝ k) d) ⟨e,he⟩ =
        MvPolynomial.coeff e ((homogeneousBasis ℝ k) d).val := by
      simp only [homogeneousBasis, Basis.map_repr, Finsupp.basisSingleOne_repr,
        LinearEquiv.symm_symm]
      rfl
    rw [← h, Basis.repr_self, Finsupp.single_apply, MvPolynomial.coeff_monomial]
    by_cases hd : d.val = e
    · have hd' : d = ⟨e, he⟩ := Subtype.ext hd
      simp [hd, hd']
    · have hd' : d ≠ ⟨e, he⟩ := fun hh => hd (congrArg Subtype.val hh)
      simp [hd, hd']
  · have h : d.val ≠ e := by
      intro h
      exact he (h ▸ d.property)
    rw [((homogeneousBasis ℝ k) d).property.coeff_eq_zero he,
      MvPolynomial.coeff_monomial, if_neg h]

/-- Setting w = 1 deletes precisely the fourth component of a monomial. -/
theorem dehomogenize_monomial (d : Fin 4 →₀ ℕ) (a : ℝ) :
    dehomogenize (MvPolynomial.monomial d a) = MvPolynomial.monomial (dropExponent d) a := by
  rw [dehomogenize, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp [dropExponent_apply, MvPolynomial.algebraMap_eq, ← mul_assoc]

/-- `w^k` is fixed by the homogeneous flow and is the sole omitted physical column. -/
theorem homogeneousPullback_scalar (k : ℕ) (t : ℝ) :
    homogeneousPullback t (((homogeneousBasis ℝ k) (scalarIndex k)).val) =
      ((homogeneousBasis ℝ k) (scalarIndex k)).val := by
  have hw : (scalarIndex k).val = Finsupp.single (Fin.last 3) k := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · change liftedExponent k 0 (Fin.last 3) = _
      rw [liftedExponent_last, degree_eq_three]
      simp
    · change liftedExponent k 0 i.castSucc = _
      rw [liftedExponent_castSucc, Finsupp.zero_apply, Finsupp.single_eq_of_ne]
      exact Ne.symm (Fin.castSucc_ne_last i)
  rw [homogeneousBasis_val, hw, ← MvPolynomial.X_pow_eq_monomial, map_pow]
  congr 1
  exact QSamplingFlow.homogeneousPullback_X_last t

/-- A degree k homogeneous coefficient at `w`-lifted exponent `d` equals its
physical coefficient after setting `w = 1`. The homogeneity fixes the `w` power. -/
theorem physical_homogeneous_coeff {k : ℕ} (p : Homogeneous ℝ k) (ν : MonomialIndex k) :
    (homogeneousBasis ℝ k).coord (liftIndex ν) p =
      MvPolynomial.coeff (monomialExponent ν) (dehomogenize p.val) := by
  classical
  have he : ((homogeneousBasis ℝ k).coord (liftIndex ν)).comp
      (LinearMap.id : Homogeneous ℝ k →ₗ[ℝ] Homogeneous ℝ k) =
      ((MvPolynomial.lcoeff ℝ (monomialExponent ν)).comp dehomogenize.toLinearMap).comp
        (Homogeneous ℝ k).subtype := by
    apply (homogeneousBasis ℝ k).ext
    intro d
    change (homogeneousBasis ℝ k).coord (liftIndex ν) ((homogeneousBasis ℝ k) d) =
      MvPolynomial.coeff (monomialExponent ν) (dehomogenize (((homogeneousBasis ℝ k) d).val))
    rw [homogeneousBasis_val, dehomogenize_monomial, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, MvPolynomial.coeff_monomial]
    have hiff : d = liftIndex ν ↔ dropExponent d.val = monomialExponent ν := by
      rw [← drop_liftIndex (μ := ν)]
      exact ⟨fun h => congrArg (fun d : HomogeneousIndex k => dropExponent d.val) h,
        drop_injective _ _⟩
    simp only [hiff]
  exact congrArg (fun f : Homogeneous ℝ k →ₗ[ℝ] ℝ => f p) he


/-- The `k`th homogeneous physical basis reads every column in I1683. -/
theorem physical_entry {k M : ℕ} (nodes : Fin M → ℝ) (t : Fin M) (ν μ : MonomialIndex k) :
    MvPolynomial.coeff (monomialExponent ν)
      (dehomogenize (homogeneousPullback (nodes t) (((homogeneousBasis ℝ k) (liftIndex μ)).val))) =
      QSamplingExponent.sampleMatrix k nodes (t,ν) μ := by
  rw [dehomogenize_pullback, homogeneousBasis_val, dehomogenize_monomial, drop_liftIndex,
    MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  simp [QSamplingExponent.sampleMatrix, TotalDegreeTransfer.monomialImage, mul_assoc]

end PaperI.QSamplingMonomials
