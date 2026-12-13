import PaperILean.OriginalGaussRQFamilyCommonAtlas

/-! Model parameters are fixed before the local continuation radius is chosen. -/
noncomputable section
namespace PaperI
open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def gaussZeroRadiusParams {k : ℕ} (p : GaussCutPhaseParam k → ℝ) : GaussCutPhaseParam k → ℝ :=
  Sum.elim (p ∘ Sum.inl) ![0,0,0,p (gaussCutSQ k 3)]

def gaussConditionedModels {k : ℕ} (family : GaussRQModelFamily k) (p : GaussCutPhaseParam k → ℝ) : Set (CoefficientSpace k) :=
  gaussModelsAt family (gaussZeroRadiusParams p)

def gaussRadiusIndependentFamily {k : ℕ} (family : GaussRQModelFamily k) : GaussRQModelFamily k :=
  {x | Sum.elim (gaussZeroRadiusParams (x ∘ Sum.inl)) (x ∘ Sum.inr) ∈ family}

theorem gauss_conditioned_models_is_fiber {k : ℕ} (family : GaussRQModelFamily k) (p : GaussCutPhaseParam k → ℝ) :
    gaussModelsAt (gaussRadiusIndependentFamily family) p = gaussConditionedModels family p := rfl

theorem gauss_conditioned_models_independent {k : ℕ} (family : GaussRQModelFamily k)
    (F : CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame) (s : OriginalGaussWindowBounds)
    (d : Fin 3 → ℝ) (r R ρ T : ℝ) :
    gaussConditionedModels family (gaussCutPhaseParams F q B s d r R ρ T) =
    gaussModelsAt family (gaussCutPhaseParams F q B s d 0 0 0 T) := rfl

theorem gauss_radiusIndependentFamily_definable {k : ℕ} (family : GaussRQModelFamily k)
    (hF : (univ : Set ℝ).Definable Language.ring family) :
    (univ : Set ℝ).Definable Language.ring (gaussRadiusIndependentFamily family) := by
  let α := GaussCutPhaseParam k ⊕ MonomialIndex k
  let P : α → MvPolynomial α ℝ := Sum.elim
    (Sum.elim (fun i => MvPolynomial.X (.inl (.inl i)))
      (fun i => if i = 3 then MvPolynomial.X (.inl (.inr 3)) else 0)) (fun j => MvPolynomial.X (.inr j))
  have he (x : α → ℝ) : (fun i => MvPolynomial.eval x (P i)) =
      Sum.elim (gaussZeroRadiusParams (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
    ext i
    rcases i with (i|i)|i
    · simp [P,gaussZeroRadiusParams]
    · fin_cases i <;> simp [P,gaussZeroRadiusParams,gaussCutSQ]
    · simp [P]
  simpa only [gaussRadiusIndependentFamily,he,mem_univ,true_and] using (cad_selectedGraph_preimage (cad_selectedGraph_polynomial Set.definable_univ P) hF)

end PaperI
