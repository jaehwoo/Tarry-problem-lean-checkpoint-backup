import PaperILean.ParentLiftConstantFree
import PaperILean.IndexCombinatorics

noncomputable section

namespace PaperI.ParentLift

open Filter Set Matrix
open scoped Topology
open StrongAtlas StrongAtlasActualConstantColumn
open DerivativeAtlasClosure (coordinateJacobian)

def ordinaryFactor (D : ℕ) (g : Polynomial ℝ) (A b C : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (tD D/2+1), g.coeff j * (A*C)^j * b^(tD D-2*j)

def LocalAtlasAt {k : ℕ} (f : CoefficientSpace k → CoefficientSpace k) (F : CoefficientSpace k) : Prop :=
  ∃ e : PartialHomeomorph (CoefficientSpace k) (CoefficientSpace k),
    F ∈ e.source ∧ (e : CoefficientSpace k → CoefficientSpace k) = f

def ParentAtlasConclusion (k D : ℕ) (g : Polynomial ℝ) (c₀ c₁ : ℝ)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (ψ : Tangent → Tangent)
    (M : Tangent ≃L[ℝ] Tangent) (pivot : ℝ)
    (f : Bool → CoefficientSpace k → CoefficientSpace k) : Prop :=
  let A := spatialTaylorCoeff 2 0 (c ∘ ψ)
  let b := spatialTaylorCoeff 1 1 (c ∘ ψ)
  let C := spatialTaylorCoeff 0 2 (c ∘ ψ)
  let G := ordinaryFactor D g A b C
  let J := (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det^(chi k) * pivot⁻¹^((D-2)^2+2)
  (∀ w, ContDiffAt ℝ 1 (f w) F) ∧
    (coordinateJacobian (f false) F).det = c₀ * J * G ∧
    (coordinateJacobian (f true) F).det = c₁ * J * A^(tD D) ∧
    (G ≠ 0 → LocalAtlasAt (f false) F) ∧ (A ≠ 0 → LocalAtlasAt (f true) F)

theorem conclusion_of_signed {k D : ℕ} (hD : 6≤D)
    (g : Polynomial ℝ) (K η : ℝ) (hη : η≠0) (hK : K≠0)
    (hOrd : ∀ A b C, quadraticDet D hD false A b C = ordinaryFactor D g A b C)
    (hWeight : ∀ A b C, quadraticDet D hD true A b C = K*A^(tD D))
    (F : CoefficientSpace k) (c : Tangent → ℝ) (ψ : Tangent → Tangent)
    (M : Tangent ≃L[ℝ] Tangent) (pivot : ℝ) (hp : pivot≠0)
    (f : Bool → CoefficientSpace k → CoefficientSpace k)
    (hs : ∀ w, ContDiffAt ℝ 1 (f w) F ∧
      (-pivot)^((D-2)^2+2) * (coordinateJacobian (f w) F).det =
        η * quadraticDet D hD w (spatialTaylorCoeff 2 0 (c ∘ ψ))
          (spatialTaylorCoeff 1 1 (c ∘ ψ)) (spatialTaylorCoeff 0 2 (c ∘ ψ)) *
        (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det^(chi k)) :
    ParentAtlasConclusion k D g (η*(-1)^((D-2)^2+2)) (η*(-1)^((D-2)^2+2)*K)
      F c ψ M pivot f := by
  dsimp only [ParentAtlasConclusion]
  let e := (D-2)^2+2
  let A := spatialTaylorCoeff 2 0 (c ∘ ψ)
  let b := spatialTaylorCoeff 1 1 (c ∘ ψ)
  let C := spatialTaylorCoeff 0 2 (c ∘ ψ)
  let z := (tangentialMatrix (M : Tangent →L[ℝ] Tangent)).det^chi k
  have hneg : (-pivot)⁻¹ = (-1)*pivot⁻¹ := by simp
  have hsolve (x q : ℝ) (h : (-pivot)^e*x = η*q*z) :
      x = (η*(-1)^e) * (z*pivot⁻¹^e) * q := by
    calc
      x = ((-pivot)⁻¹)^e * ((-pivot)^e*x) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (neg_ne_zero.mpr hp), one_pow, one_mul]
      _ = ((-1)*pivot⁻¹)^e * (η*q*z) := by rw [h,hneg]
      _ = _ := by rw [mul_pow]; ring
  have h0 := (hs false).2
  have h1 := (hs true).2
  rw [hOrd] at h0
  rw [hWeight] at h1
  have ho := hsolve _ _ h0
  have hw : (coordinateJacobian (f true) F).det =
      (η*(-1)^e*K) * (z*pivot⁻¹^e) * A^(tD D) := by
    rw [hsolve _ _ h1]
    ring
  have hn (s : ℝ) (hs : s≠0) : (η*(-1)^e) * (z*pivot⁻¹^e) * s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hη (pow_ne_zero _ (by norm_num)))
      (mul_ne_zero (pow_ne_zero _ (tangent_det_nonzero M)) (pow_ne_zero _ (inv_ne_zero hp)))) hs
  refine ⟨fun w => (hs w).1,ho,hw,?_,?_⟩
  · intro h
    apply atlas_local_inverse _ _ (hs false).1
    rw [ho]
    exact hn _ h
  · intro h
    apply atlas_local_inverse _ _ (hs true).1
    rw [hw]
    have he : (η*(-1)^e*K) * (z*pivot⁻¹^e) * A^(tD D) =
        (η*(-1)^e) * (z*pivot⁻¹^e) * (K*A^(tD D)) := by ring
    rw [he]
    exact hn _ (mul_ne_zero hK (pow_ne_zero _ h))

theorem parentFactors (D : ℕ) (hD : 6≤D) :
    ∃ (g : Polynomial ℝ) (K : ℝ), g.eval 0≠0 ∧ K≠0 ∧
      (∀ A b C, quadraticDet D hD false A b C = ordinaryFactor D g A b C) ∧
      (∀ A b C, b≠0 → ordinaryFactor D g A b C = b^tD D*g.eval (A*C/b^2)) ∧
      (∀ A b C, quadraticDet D hD true A b C = K*A^(tD D)) := by
  obtain ⟨g,hg,hd,ho,hq⟩ :=
    ordinary_quadraticAtlasDet_factor D hD (constantCompatibleGauge D hD false)
  obtain ⟨K,hK,hw⟩ := weighted_quadraticAtlasDet_factor D hD (constantCompatibleGauge D hD true)
  refine ⟨g,K,hg,hK,ho,?_,hw⟩
  intro A b C hb
  exact (ho A b C).symm.trans (hq A b C hb)

theorem selectedParentCard (k r : ℕ) (hr : 1≤r) :
    Fintype.card (DifferentiationCoefficientChange.OutputIndex k r) = dimension k :=
  (Fintype.card_congr (DifferentiationCoefficientChange.rowEquiv k r hr).symm).trans (card_monomialIndex k)

end PaperI.ParentLift
