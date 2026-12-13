import PaperILean.CommonNullAugmentedReadout
import PaperILean.CommonNullCapCertificate

/-! The common preparation scales imply the raw centered seed bounds.
The reference shear is fixed before a point of the good set is used. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.Preparation PaperI.ParabolicCollar

noncomputable section

def preparedSeedAmplitudes {ι : Type} (B : ι → ℝ) (U L : ℝ) : ParabolicFieldIndex ι → ℝ :=
  Sum.elim B ![9*U*L^2,3*L,5*U*L,U,2]

theorem anchored_preparation_amplitudes {γ : ℝ → Plane} {d v : Plane → ℝ}
    {a b s₀ U L : ℝ} {A ν : ℝ → ℝ}
    (hU : 1≤U) (hL : 1≤L) (hLen : b-a≤L) (hs₀ : s₀∈Ioo a b)
    (hseed : ∀ r∈Ioo a b,HasDerivAt (fun s => (γ s).1) (A r) r ∧
      HasDerivAt (fun s => (γ s).2) (ν r) r ∧ A r-d (γ r)*ν r=1 ∧ |ν r|≤1)
    (hRates : ∀ r∈Ioo a b,DifferentiableAt ℝ d (γ r) ∧
      fderiv ℝ d (γ r) (d (γ r),1)=v (γ r) ∧
      |fderiv ℝ d (γ r) (1,0)|≤U ∧ |v (γ r)|≤U) :
    let p₀ := γ s₀
    let y₀ := p₀.1-d p₀*p₀.2
    ∀ s∈Ioo a b,
      |(γ s).1-d p₀*(γ s).2-y₀|≤9*U*L^2 ∧ |(γ s).2-p₀.2|≤3*L ∧
      |d (γ s)-d p₀|≤5*U*L ∧ |v (γ s)|≤U := by
  dsimp only
  intro s hs
  have hL₂ : 0≤L:=by linarith
  obtain ⟨hZ,hD,hY⟩ := anchored_collar_ranges (t:=0) (p:=γ s₀) hU hL hLen
    (by simpa only [abs_zero] using hL₂) hs₀ hs hseed hRates (by simp [hL₂])
    (by simp [mul_nonneg (show 0≤U by linarith) hL₂])
    (by simp [mul_nonneg (show 0≤U by linarith) (sq_nonneg L)])
    (by simp [collarPoint,collarMap])
  have h₀ : collarPoint γ d v ![s,0] = γ s := by simp [collarPoint,collarMap]
  rw [h₀] at hZ hD hY
  have he : (γ s).1-d (γ s₀)*(γ s).2-((γ s₀).1-d (γ s₀)*(γ s₀).2) =
      (γ s).1-(γ s₀).1-d (γ s₀)*((γ s).2-(γ s₀).2) := by ring
  exact ⟨he.symm ▸ hY,hZ,hD,(hRates s hs).2.2.2⟩

theorem flux_collar_det_readout {Γ : ℝ → ℝ} {a b : ℝ} {pos : Bool}
    {d v : Plane → ℝ} {E : Set Plane} {retain : Plane → Prop} {w : ℝ} {sOut DOut n : ℕ}
    (S : TransverseSeed Γ d a b pos)
    (V : TransverseCollarGeometry S.point (fun z => (Γ z,z)) d v E retain 0
      (flux (transverseResidual Γ d) a b) a b w sOut DOut n)
    (hD : ∀ z∈Ioo a b,DifferentiableAt ℝ (fun z => d (Γ z,z)) z)
    (hV : ∀ z∈Ioo a b,DifferentiableAt ℝ (fun z => v (Γ z,z)) z) :
    ∀ p∈fluxRectangle 0 (flux (transverseResidual Γ d) a b) w,
      (V.differential p).det =
        parabolicJacobian (transverseResidual Γ d) (fun z => d (Γ z,z)) (fun z => v (Γ z,z)) id
          (S.clock.val.symm (p 0),p 1) := by
  intro p hp
  let z := S.clock.val.symm (p 0)
  let α := transverseResidual Γ d z
  have hZ : z∈Ioo a b := by
    have ht := S.clock.val.map_target (show p 0∈S.clock.val.target by
      rw [S.clock.property.2.1]; exact hp.1)
    change z∈S.clock.val.source at ht
    rwa [S.clock.property.1] at ht
  obtain ⟨hA,hB,hUnit,_⟩ := S.derivative (p 0) hp.1
  change HasDerivAt (fun r => (S.point r).1) (deriv Γ z/α) (p 0) at hA
  change HasDerivAt (fun r => (S.point r).2) α⁻¹ (p 0) at hB
  have hEqD : (fun r => d (Γ ((S.point r).2),(S.point r).2)) =ᶠ[nhds (p 0)]
      fun r => d (S.point r) := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hp.1)
        (fun r hr => by rw [S.original_height r hr])
  have hEqV : (fun r => v (Γ ((S.point r).2),(S.point r).2)) =ᶠ[nhds (p 0)]
      fun r => v (S.point r) := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hp.1)
        (fun r hr => by rw [S.original_height r hr])
  have hE : (S.point (p 0)).2=z := by rw [S.original_height (p 0) hp.1]
  have hD' : HasDerivAt (fun r => d (S.point r)) (deriv (fun z => d (Γ z,z)) z*α⁻¹) (p 0) := by
    have hD₀ : HasDerivAt (fun z => d (Γ z,z)) (deriv (fun z => d (Γ z,z)) z) (S.point (p 0)).2 := by
      rw [hE]
      exact (hD z hZ).hasDerivAt
    have h := hD₀.scomp (p 0) hB
    have h' : HasDerivAt (fun r => d (Γ ((S.point r).2),(S.point r).2))
        (deriv (fun z => d (Γ z,z)) z*α⁻¹) (p 0) := by
      simpa only [Function.comp_def,smul_eq_mul,mul_comm] using h
    exact h'.congr_of_eventuallyEq hEqD.symm
  have hV' : HasDerivAt (fun r => v (S.point r)) (deriv (fun z => v (Γ z,z)) z*α⁻¹) (p 0) := by
    have hV₀ : HasDerivAt (fun z => v (Γ z,z)) (deriv (fun z => v (Γ z,z)) z) (S.point (p 0)).2 := by
      rw [hE]
      exact (hV z hZ).hasDerivAt
    have h := hV₀.scomp (p 0) hB
    have h' : HasDerivAt (fun r => v (Γ ((S.point r).2),(S.point r).2))
        (deriv (fun z => v (Γ z,z)) z*α⁻¹) (p 0) := by
      simpa only [Function.comp_def,smul_eq_mul,mul_comm] using h
    exact h'.congr_of_eventuallyEq hEqV.symm
  have hDerivative := hasFDerivAt_collar hA hB hD' hV'
  rw [(V.derivative p hp).unique hDerivative,matrixMap_det,Matrix.det_fin_two]
  change deriv Γ z/α - d (S.point (p 0))*α⁻¹=1 at hUnit
  have hOrig : S.point (p 0)=(Γ z,z) := S.original_height _ hp.1
  simp [collarJac,parabolicJacobian,hOrig,z]
  rw [hOrig,div_eq_mul_inv] at hUnit
  change _ = 1 + ((deriv (fun z => d (Γ z,z)) z - v (Γ z,z))/α)*p 1 +
    (deriv (fun z => v (Γ z,z)) z/α)*(p 1)^2/2
  rw [div_eq_mul_inv,div_eq_mul_inv]
  linear_combination hUnit

end

end PaperI.CommonNullAssignment
