import PaperILean.GaussAtlasOutputBounds
import PaperILean.StrongAtlasFiniteJetCoordinates

/-! The external Gauss seed and the fixed physical graph reference directions
are separate finite parameters. Both maps are polynomial in those parameters
and the strip coordinates. -/

noncomputable section
namespace PaperI.GaussAtlas

open MvPolynomial CollarNet StrongAtlas StrongAtlasActualConstantColumn
open scoped BigOperators

abbrev GaussSeedIndex (N : ℕ) := Fin 2 × TangentExponent N
abbrev GaussDirectionIndex := Fin 2 × Fin 2
abbrev GaussData (N : ℕ) := (GaussSeedIndex N → ℝ) × (GaussDirectionIndex → ℝ)

private abbrev DataCoordinates (N : ℕ) := GaussSeedIndex N ⊕ (GaussDirectionIndex ⊕ Fin 2)

private def dataCoord (k N : ℕ) : GaussJointInput k (GaussData N) →L[ℝ] (DataCoordinates N → ℝ) :=
  let P := (ContinuousLinearMap.snd ℝ (FullCoefficients k) (GaussData N)).comp
    (ContinuousLinearMap.fst ℝ (GaussParameters k (GaussData N)) Tangent)
  let L := (ContinuousLinearMap.fst ℝ (GaussSeedIndex N → ℝ) (GaussDirectionIndex → ℝ)).comp P
  let R := (ContinuousLinearMap.snd ℝ (GaussSeedIndex N → ℝ) (GaussDirectionIndex → ℝ)).comp P
  let V := ContinuousLinearMap.snd ℝ (GaussParameters k (GaussData N)) Tangent
  ContinuousLinearMap.pi (Sum.elim (fun i => (ContinuousLinearMap.proj i).comp L)
    (Sum.elim (fun i => (ContinuousLinearMap.proj i).comp R) (fun i => (ContinuousLinearMap.proj i).comp V)))

private theorem dataCoord_apply (k N : ℕ) (q : GaussJointInput k (GaussData N)) :
    dataCoord k N q = Sum.elim q.1.2.1 (Sum.elim q.1.2.2 q.2) := by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> rfl

private theorem dataCoord_norm (k N : ℕ) : ‖dataCoord k N‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  rw [one_mul,dataCoord_apply]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr
  intro i
  rcases i with i|(i|i)
  · exact (norm_le_pi_norm q.1.2.1 i).trans
      ((norm_fst_le q.1.2).trans ((norm_snd_le q.1).trans (norm_fst_le q)))
  · exact (norm_le_pi_norm q.1.2.2 i).trans
      ((norm_snd_le q.1.2).trans ((norm_snd_le q.1).trans (norm_fst_le q)))
  · exact (norm_le_pi_norm q.2 i).trans (norm_snd_le q)

private def seedPolynomial (N : ℕ) (i : Fin 2) : MvPolynomial (DataCoordinates N) ℝ :=
  ∑ e : TangentExponent N, X (.inl (i,e)) * (X (.inr (.inr 0)))^(e.val 0) * (X (.inr (.inr 1)))^(e.val 1)

private def referencePolynomial (N : ℕ) (i : Fin 2) : MvPolynomial (DataCoordinates N) ℝ :=
  ∑ j : Fin 2, X (.inr (.inl (i,j))) * X (.inr (.inr j))

/-- The actual finite external seed. Its coefficient coordinates will be held
fixed in the atlas and included only for a perturbation comparison. -/
def readGaussSeed (k N : ℕ) (q : GaussJointInput k (GaussData N)) : Tangent :=
  fun i => eval (dataCoord k N q) (seedPolynomial N i)

/-- Linear graph directions at the reference chart. -/
def readGaussReference (k N : ℕ) (q : GaussJointInput k (GaussData N)) : Tangent :=
  fun i => eval (dataCoord k N q) (referencePolynomial N i)

theorem readGaussSeed_eq (k N : ℕ) (q : GaussJointInput k (GaussData N)) (i : Fin 2) :
    readGaussSeed k N q i = ∑ e : TangentExponent N, q.1.2.1 (i,e) * (q.2 0)^(e.val 0) * (q.2 1)^(e.val 1) := by
  simp [readGaussSeed,seedPolynomial,dataCoord_apply,map_sum]

theorem readGaussReference_eq (k N : ℕ) (q : GaussJointInput k (GaussData N)) (i : Fin 2) :
    readGaussReference k N q i = ∑ j : Fin 2, q.1.2.2 (i,j) * q.2 j := by
  simp [readGaussReference,referencePolynomial,dataCoord_apply,map_sum]

theorem readGaussReference_center (k N : ℕ) (F : FullCoefficients k) (z : GaussData N) :
    readGaussReference k N ((F,z),0) = 0 := by
  ext i
  simp [readGaussReference_eq]

private theorem evalLinearDataJet {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : ℕ) (P : MvPolynomial ι ℝ) (A : E →L[ℝ] (ι → ℝ)) (hA : ‖A‖ ≤ 1) :
    ContDiff ℝ (L : ℕ) (fun q => eval (A q) P) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ H : ℝ, 1 ≤ H → ∀ q : E,
      ‖q‖ ≤ H → JetLE L (fun q => eval (A q) P) q (C*H^d) := by
  let f : (ι → ℝ) → ℝ := fun x => eval x P
  have hc : ContDiff ℝ (L : ℕ) f := evaluation_contDiff (L : ℕ) P
  have hcont : ContDiff ℝ (L : ℕ) (f ∘ A) := hc.comp A.contDiff
  refine ⟨hcont,?_⟩
  obtain ⟨C,hC,d,h⟩ := evaluation_JetLE L P
  refine ⟨C,hC,d,fun H hH q hq => ?_⟩
  have hqA : ‖A q‖ ≤ H := (A.le_opNorm q).trans
    ((mul_le_of_le_one_left (norm_nonneg q) hA).trans hq)
  have hf : ContDiffAt ℝ (L : ℕ) f (A q) := hc.contDiffAt
  have hj : JetLE L f (A q) (C*H^d) := h H hH _ hqA
  have hp : JetLE L (f ∘ A) q (C*H^d) := hj.pre A hf hA
  exact hp

private theorem evalDataJet (k N L : ℕ) (P : MvPolynomial (DataCoordinates N) ℝ) :
    ContDiff ℝ (L : ℕ) (fun q => eval (dataCoord k N q) P) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ H : ℝ, 1 ≤ H → ∀ q : GaussJointInput k (GaussData N),
      ‖q‖ ≤ H → JetLE L (fun q => eval (dataCoord k N q) P) q (C*H^d) :=
  evalLinearDataJet L P (dataCoord k N) (dataCoord_norm k N)

private theorem pairDataJet (k N L : ℕ) (P : Fin 2 → MvPolynomial (DataCoordinates N) ℝ) :
    ContDiff ℝ (L : ℕ) (fun q i => eval (dataCoord k N q) (P i)) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ H : ℝ, 1 ≤ H → ∀ q : GaussJointInput k (GaussData N),
      ‖q‖ ≤ H → JetLE L (fun q i => eval (dataCoord k N q) (P i)) q (C*H^d) := by
  have hS i := (evalDataJet k N L (P i)).1
  refine ⟨contDiff_pi.mpr hS,?_⟩
  obtain ⟨C,hC,d,h₀⟩ := (evalDataJet k N L (P 0)).2
  obtain ⟨D,hD,e,h₁⟩ := (evalDataJet k N L (P 1)).2
  refine ⟨C+D,by linarith,d+e,fun H hH q hq => ?_⟩
  apply tangent_JetLE_of_coordinates L _ q _ (by positivity) (fun i => (hS i).contDiffAt)
  intro i
  have hH0 := zero_le_one.trans hH
  fin_cases i
  · apply (h₀ H hH q hq).mono
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (Nat.le_add_right _ _)) (zero_le_one.trans hC)).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hD)) (pow_nonneg hH0 _)
  · apply (h₁ H hH q hq).mono
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (Nat.le_add_left _ _)) (zero_le_one.trans hD)).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans hC)) (pow_nonneg hH0 _)

theorem readGaussSeed_polynomial_bound (k N L : ℕ) :
    ContDiff ℝ (L : ℕ) (readGaussSeed k N) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ H : ℝ, 1 ≤ H → ∀ q : GaussJointInput k (GaussData N),
      ‖q‖ ≤ H → JetLE L (readGaussSeed k N) q (C*H^d) := pairDataJet k N L (seedPolynomial N)

theorem readGaussReference_polynomial_bound (k N L : ℕ) :
    ContDiff ℝ (L : ℕ) (readGaussReference k N) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ H : ℝ, 1 ≤ H → ∀ q : GaussJointInput k (GaussData N),
      ‖q‖ ≤ H → JetLE L (readGaussReference k N) q (C*H^d) := pairDataJet k N L (referencePolynomial N)

end PaperI.GaussAtlas
