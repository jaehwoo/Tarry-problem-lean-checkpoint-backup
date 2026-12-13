import PaperILean.CommonNullFluxGermFromCore
import PaperILean.CommonNullParabolicParent

/-! An additive parent value is centered at the actual seed midpoint; its
amplitude need only be bounded on the actual patch where it is prepared. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory MvPolynomial
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem prepared_flux_input_local_amplitudes {κ : Type} {Γ : ℝ → ℝ}
    {a b w L U s₀ : ℝ} {d v : Plane → ℝ} {pos : Bool}
    {E : Set Plane} {keep : Plane → Prop} {sOut DOut n : ℕ}
    (S : TransverseSeed Γ d a b pos)
    (Q : TransverseCollarGeometry S.point (fun z => (Γ z,z)) d v E keep 0
      (flux (transverseResidual Γ d) a b) a b w sOut DOut n)
    (hU : 1≤U) (hL : 1≤L) (hLen : flux (transverseResidual Γ d) a b≤L)
    (hs₀ : s₀∈Ioo 0 (flux (transverseResidual Γ d) a b))
    (hD : ∀ z∈Ioo a b,DifferentiableAt ℝ (fun z => d (Γ z,z)) z)
    (hV : ∀ z∈Ioo a b,DifferentiableAt ℝ (fun z => v (Γ z,z)) z)
    (hRates : ∀ r∈Ioo 0 (flux (transverseResidual Γ d) a b),DifferentiableAt ℝ d (S.point r) ∧
      fderiv ℝ d (S.point r) (d (S.point r),1)=v (S.point r) ∧
      |fderiv ℝ d (S.point r) (1,0)|≤U ∧ |v (S.point r)|≤U)
    {F : κ → Plane → ℝ} {B : κ → ℝ} (hF : ∀ i x, x∈fluxRectangle 0 (flux (transverseResidual Γ d) a b) w →
      |F i (collarPoint S.point d v x)|≤B i) :
    let p₀ := S.point s₀
    let ref := d p₀
    let y₀ := p₀.1-ref*p₀.2
    ∀ i q,q∈Ioo a b ×ˢ Ioo (-w) w →
      |parabolicFields F Γ id (fun z => d (Γ z,z)) (fun z => v (Γ z,z))
        (transverseResidual Γ d) ref y₀ p₀.2 i q|≤preparedSeedAmplitudes B U L i := by
  dsimp only
  intro i q hq
  let x : ParabolicCollar.Coordinates := ![S.clock.val q.1,q.2]
  have hx : x∈ParabolicCollar.fluxRectangle 0 (flux (transverseResidual Γ d) a b) w := by
    have h := S.clock.val.map_source (show q.1∈S.clock.val.source by rw [S.clock.property.1]; exact hq.1)
    exact ⟨by simpa only [S.clock.property.2.1] using h,hq.2⟩
  have hs : S.clock.val q.1∈Ioo 0 (flux (transverseResidual Γ d) a b) := hx.1
  have hSeed := S.graph q.1 hq.1
  have hn := anchored_preparation_amplitudes hU hL
    (by simpa only [sub_zero] using hLen) hs₀ S.derivative hRates (S.clock.val q.1) hs
  rw [hSeed] at hn
  rcases i with i | j
  · change |F i (parabolicBaseMap Γ id (fun z => d (Γ z,z)) (fun z => v (Γ z,z)) q)|≤B i
    simpa only [x,ParabolicCollar.collarPoint,ParabolicCollar.collarMap,
      Matrix.cons_val_zero,Matrix.cons_val_one,hSeed,parabolicBaseMap,id_eq] using hF i x hx
  · fin_cases j
    · exact hn.1
    · exact hn.2.1
    · exact hn.2.2.1
    · exact hn.2.2.2
    · change |(parabolicJacobian (transverseResidual Γ d) (fun z => d (Γ z,z))
          (fun z => v (Γ z,z)) id q)⁻¹|≤2
      have hD' := flux_collar_det_readout S Q hD hV x hx
      have hLeft : S.clock.val.symm (S.clock.val q.1)=q.1 :=
        S.clock.val.left_inv (by rw [S.clock.property.1]; exact hq.1)
      simp only [x,Matrix.cons_val_zero,Matrix.cons_val_one,hLeft,Prod.mk.eta] at hD'
      rw [← hD']
      change |((Q.differential x).det)⁻¹| ≤ 2
      have hδ := Q.det_lower x hx
      have hp : 0 < (Q.differential x).det := by linarith
      rw [abs_of_pos (inv_pos.mpr hp)]
      exact (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)

theorem prepared_cap_input_local_amplitudes {κ : Type} {a b z w L U s₀ : ℝ}
    {d v : Plane → ℝ} {E : Set Plane} {keep : Plane → Prop} {sOut DOut n : ℕ}
    (Q : TransverseCollarGeometry (horizontalSeed z) (horizontalSeed z) d v E keep a b a b w sOut DOut n)
    (hU : 1≤U) (hL : 1≤L) (hLen : b-a≤L)
    (hs₀ : s₀∈Ioo a b)
    (hD : ∀ s∈Ioo a b,DifferentiableAt ℝ (fun r => d (horizontalSeed z r)) s)
    (hV : ∀ s∈Ioo a b,DifferentiableAt ℝ (fun r => v (horizontalSeed z r)) s)
    (hRates : ∀ r∈Ioo a b,DifferentiableAt ℝ d (horizontalSeed z r) ∧
      fderiv ℝ d (horizontalSeed z r) (d (horizontalSeed z r),1)=v (horizontalSeed z r) ∧
      |fderiv ℝ d (horizontalSeed z r) (1,0)|≤U ∧ |v (horizontalSeed z r)|≤U)
    {F : κ → Plane → ℝ} {B : κ → ℝ} (hF : ∀ i x, x∈fluxRectangle a b w →
      |F i (collarPoint (horizontalSeed z) d v x)|≤B i) :
    let γ := horizontalSeed z
    let p₀ := γ s₀
    let ref := d p₀
    let y₀ := p₀.1-ref*p₀.2
    ∀ i q,q∈Ioo a b ×ˢ Ioo (-w) w →
      |parabolicFields F id (fun _ => z) (d ∘ γ) (v ∘ γ) (fun _ => 1) ref y₀ p₀.2 i q|≤
        preparedSeedAmplitudes B U L i := by
  intro γ p₀ ref y₀ i q hq
  let x : ParabolicCollar.Coordinates := ![q.1,q.2]
  have hx : x∈ParabolicCollar.fluxRectangle a b w := hq
  have hSeed (s : ℝ) (_ : s∈Ioo a b) : HasDerivAt (fun r => (γ r).1) 1 s ∧
      HasDerivAt (fun r => (γ r).2) 0 s ∧ (1:ℝ)-d (γ s)*0=1 ∧ |(0:ℝ)|≤1 :=
    ⟨hasDerivAt_id s,hasDerivAt_const s z,by ring,by norm_num⟩
  have hn := anchored_preparation_amplitudes hU hL hLen hs₀ hSeed hRates q.1 hq.1
  rcases i with i | j
  · exact hF i x hx
  · fin_cases j
    · exact hn.1
    · exact hn.2.1
    · exact hn.2.2.1
    · exact hn.2.2.2
    · change |(parabolicJacobian (fun _ => 1) (d ∘ γ) (v ∘ γ) (fun _ => z) q)⁻¹|≤2
      have h := horizontal_cap_det_readout Q hD hV x hx
      have he : parabolicJacobian (fun _ => 1) (d ∘ γ) (v ∘ γ) (fun _ => z) q =
          horizontalCapDeterminant z d v (x 0) (x 1) := by
        simp [parabolicJacobian,horizontalCapDeterminant,γ,x,Function.comp_def]
      rw [he,← h]
      have hδ := Q.det_lower x hx
      have hp : 0 < (Q.differential x).det := by linarith
      rw [abs_of_pos (inv_pos.mpr hp)]
      exact (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)

end

end PaperI.CommonNullAssignment
