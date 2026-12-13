import PaperILean.QSamplingChains
import PaperILean.QSamplingMonomials
import PaperILean.QChainSampling
import Mathlib.LinearAlgebra.Trace

/-! Removing the unique constant line and sampling the remaining real chains. -/
noncomputable section
open scoped BigOperators
namespace PaperI.QSamplingQuotient
open QRepresentation QSamplingFlow QSamplingChains QSamplingMonomials

local instance (k : ℕ) : AddCommGroup (Homogeneous ℝ k) := (Homogeneous ℝ k).addCommGroup
local instance (k : ℕ) : Module ℝ (Homogeneous ℝ k) := (Homogeneous ℝ k).module
local instance (k : ℕ) : DecidableEq (Tuples k) := Classical.decEq _
local instance (k : ℕ) : DecidableEq (QChainIndex k) := Classical.decEq _
local instance (k : ℕ) : DecidableEq (MonomialIndex k) := Classical.decEq _
local instance (k : ℕ) : Fintype (HomogeneousIndex k) := Fintype.ofFinite _
local instance (k : ℕ) : DecidableEq (HomogeneousIndex k) := Classical.decEq _

private abbrev HSpace (k : ℕ) := Homogeneous ℝ k
abbrev ChainBasis (k : ℕ) := Basis (QChainIndex k) ℝ (HSpace k)

def HasLowering {k : ℕ} (b : ChainBasis k) : Prop :=
  ∀ (j : Tuples k) (r : Fin (highest j + 1)), Nhom ℝ k (b ⟨j,r⟩) =
    if h : 0 < r.val then b ⟨j,⟨r.val-1, (Nat.sub_le ..).trans_lt r.isLt⟩⟩ else 0

def HasWeights {k : ℕ} (b : ChainBasis k) : Prop :=
  ∀ (j : Tuples k) (r : Fin (highest j + 1)), Hhom ℝ k (b ⟨j,r⟩) =
    (-(highest j : ℝ) + 2*(r.val : ℝ)) • b ⟨j,r⟩

def chainOffset {k : ℕ} (j : Tuples k) : ℕ := if j = top k then 1 else 0

def shortenedLength {k : ℕ} (j : Tuples k) : ℕ := highest j + 1 - chainOffset j

@[simp] theorem shortenedLength_top (k : ℕ) : shortenedLength (top k) = 3*k := by
  simp [shortenedLength, chainOffset]

theorem shortenedLength_other {k : ℕ} {j : Tuples k} (h : j ≠ top k) :
    shortenedLength j = EQGain.quadLength j.val := by simp [shortenedLength, chainOffset, h]

abbrev SampleIndex (k : ℕ) := Σ j : Tuples k, Fin (shortenedLength j)

local instance (k : ℕ) : DecidableEq (SampleIndex k) := Classical.decEq _

theorem offset_add_length {k : ℕ} (j : Tuples k) :
    chainOffset j + shortenedLength j = highest j + 1 := by
  unfold shortenedLength chainOffset
  split_ifs <;> omega

def scalarChain (k : ℕ) : QChainIndex k := ⟨top k, ⟨0, Nat.zero_lt_succ _⟩⟩

def originalIndex {k : ℕ} (a : SampleIndex k) : QChainIndex k :=
  ⟨a.1, ⟨chainOffset a.1 + a.2.val, by have := offset_add_length a.1; omega⟩⟩

theorem originalIndex_injective {k : ℕ} : Function.Injective (originalIndex (k := k)) := by
  intro ⟨j,r⟩ ⟨j',r'⟩ h
  have hj : j = j' := congrArg Sigma.fst h
  subst j'
  refine Sigma.ext (show j = j from rfl) (heq_of_eq (Fin.ext ?_))
  have hs := congrArg (fun i : QChainIndex k => i.2.val) h
  change chainOffset j + r.val = chainOffset j + r'.val at hs
  change r.val = r'.val
  omega

theorem originalIndex_ne_scalar {k : ℕ} (a : SampleIndex k) : originalIndex a ≠ scalarChain k := by
  rintro h
  have hj : a.1 = top k := congrArg Sigma.fst h
  have hi := congrArg (fun i : QChainIndex k => i.2.val) h
  change chainOffset a.1 + a.2.val = 0 at hi
  simp [chainOffset, hj] at hi

/-- The only deleted basis index is the bottom of the unique longest chain. -/
def fullChainEquiv (k : ℕ) : Option (SampleIndex k) ≃ QChainIndex k := by
  classical
  let f : Option (SampleIndex k) → QChainIndex k := Option.elim' (scalarChain k) originalIndex
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    cases x <;> cases y
    · rfl
    · exact (originalIndex_ne_scalar _ h.symm).elim
    · exact (originalIndex_ne_scalar _ h).elim
    · exact congrArg some (originalIndex_injective h)
  · rintro ⟨j,r⟩
    by_cases h : (⟨j,r⟩ : QChainIndex k) = scalarChain k
    · exact ⟨none,h.symm⟩
    · have hle : chainOffset j ≤ r.val := by
        by_contra! he
        unfold chainOffset at he
        split_ifs at he with hj
        · apply h
          exact Sigma.ext hj ((Fin.heq_ext_iff (congrArg (fun t : Tuples k => highest t+1) hj)).2
            (by change r.val = 0; omega))
        · omega
      let s : Fin (shortenedLength j) := ⟨r.val - chainOffset j, by
        have := offset_add_length j
        omega⟩
      refine ⟨some ⟨j,s⟩, Sigma.ext rfl (heq_of_eq (Fin.ext ?_))⟩
      change chainOffset j + (r.val-chainOffset j) = r.val
      omega

@[simp] theorem fullChainEquiv_none (k : ℕ) : fullChainEquiv k none = scalarChain k := rfl
@[simp] theorem fullChainEquiv_some {k : ℕ} (a : SampleIndex k) :
    fullChainEquiv k (some a) = originalIndex a := rfl

/-- The dimensions agree after removal on both the chain and the monomial side. -/
def physicalIndexEquiv {k : ℕ} (b : ChainBasis k) : MonomialIndex k ≃ SampleIndex k :=
  Equiv.removeNone (((fullIndexEquiv k).trans ((homogeneousBasis ℝ k).indexEquiv b)).trans
    (fullChainEquiv k).symm)

/-- Natural weight of a homogeneous monomial. -/
def monomialGrade {k : ℕ} (d : HomogeneousIndex k) : ℝ :=
  (3 * d.val 0 + 2 * d.val 1 + d.val 2 : ℕ)

/-- Natural weight of the chain basis from I1815. -/
def chainGrade {k : ℕ} (i : QChainIndex k) : ℝ :=
  ((3*(k : ℝ) - (highest i.1 : ℝ)) / 2) + (i.2.val : ℝ)

@[simp] theorem scalarChain_grade (k : ℕ) : chainGrade (scalarChain k) = 0 := by
  simp [chainGrade, scalarChain, highest_top]

@[simp] theorem scalarIndex_grade (k : ℕ) : monomialGrade (scalarIndex k) = 0 := by
  change (↑(3 * (liftedExponent k 0) (0 : Fin 3).castSucc +
    2 * (liftedExponent k 0) (1 : Fin 3).castSucc +
    (liftedExponent k 0) (2 : Fin 3).castSucc) : ℝ) = 0
  simp only [liftedExponent_castSucc, Finsupp.zero_apply, Nat.mul_zero, Nat.add_zero, Nat.cast_zero]

theorem chainGrade_ne_zero {k : ℕ} {i : QChainIndex k} (hi : i ≠ scalarChain k) :
    chainGrade i ≠ 0 := by
  intro hz
  have hle : (highest i.1 : ℝ) ≤ 3*(k : ℝ) := by exact_mod_cast highest_le i.1
  have hn : 0 ≤ (i.2.val : ℝ) := by positivity
  have h1 : (highest i.1 : ℝ) = 3*(k : ℝ) := by unfold chainGrade at hz; linarith
  have h2 : (i.2.val : ℝ) = 0 := by unfold chainGrade at hz; linarith
  have hj : i.1 = top k := (highest_eq_max i.1).mp (by exact_mod_cast h1)
  apply hi
  exact Sigma.ext hj ((Fin.heq_ext_iff (congrArg (fun j : Tuples k => highest j+1) hj)).2
    (by change i.2.val = 0; exact_mod_cast h2))

private theorem monomials_eigen {k : ℕ} (d : HomogeneousIndex k) :
    NaturalWeightOperator.WOnHomogeneous k (homogeneousBasis ℝ k d) =
      monomialGrade d • homogeneousBasis ℝ k d := by
  apply Subtype.ext
  change NaturalWeightOperator.W ((homogeneousBasis ℝ k d).val) =
    monomialGrade d • ((homogeneousBasis ℝ k d).val)
  rw [homogeneousBasis_val, NaturalWeightOperator.W_monomial]
  unfold monomialGrade
  exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm

private theorem chains_eigen {k : ℕ} (b : ChainBasis k) (hb : HasWeights b) (i : QChainIndex k) :
    NaturalWeightOperator.WOnHomogeneous k (b i) = chainGrade i • b i := by
  apply Subtype.ext
  change NaturalWeightOperator.W (b i).val = (chainGrade i) • (b i).val
  rw [NaturalWeightOperator.W_apply_of_isHomogeneous k _ (b i).property, ← H_real]
  have h := congrArg Subtype.val (hb i.1 i.2)
  change H ℝ (b i).val = (-(highest i.1 : ℝ) + 2*(i.2.val : ℝ)) • (b i).val at h
  rw [h]
  unfold chainGrade
  module

/-- The actual changes of basis do not mix distinct natural grades. -/
theorem grade_of_coord {k : ℕ} (b : ChainBasis k) (hb : HasWeights b) (i : QChainIndex k)
    (d : HomogeneousIndex k) (hne : b.coord i (homogeneousBasis ℝ k d) ≠ 0) :
    chainGrade i = monomialGrade d :=
  equal_eigenvalue_of_coord_ne_zero b (NaturalWeightOperator.WOnHomogeneous k) chainGrade
    (chains_eigen b hb) i (monomials_eigen d) hne

/-- The initial natural-weight total agrees across the two actual bases. -/
theorem input_grade_sum {k : ℕ} (b : ChainBasis k) (hb : HasWeights b) :
    (∑ μ : MonomialIndex k, monomialGrade (liftIndex μ)) =
      ∑ a : SampleIndex k, chainGrade (originalIndex a) := by
  classical
  have hs : (∑ d : HomogeneousIndex k, monomialGrade d) = ∑ i : QChainIndex k, chainGrade i := by
    have h₁ (d : HomogeneousIndex k) := monomials_eigen d
    have h₂ (i : QChainIndex k) := chains_eigen b hb i
    have ht := (LinearMap.trace_eq_matrix_trace ℝ (homogeneousBasis ℝ k)
      (NaturalWeightOperator.WOnHomogeneous k)).symm.trans
      (LinearMap.trace_eq_matrix_trace ℝ b (NaturalWeightOperator.WOnHomogeneous k))
    simpa only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, h₁, h₂,
      map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_eq_same, mul_one] using ht
  rw [← (fullIndexEquiv k).sum_comp monomialGrade,
    ← (fullChainEquiv k).sum_comp chainGrade, Fintype.sum_option, Fintype.sum_option] at hs
  simpa only [Function.comp_apply, fullIndexEquiv_none, fullIndexEquiv_some, fullChainEquiv_none,
    fullChainEquiv_some, scalarIndex_grade, scalarChain_grade, zero_add] using hs

end PaperI.QSamplingQuotient
