import PaperILean.CommonNullCapDifferential
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

namespace PaperI.CommonNullAssignment

open Set
open PaperI.BoundedCharacteristic PaperI.ShortProjectionCaps PaperI.ParabolicCollar

def horizontalCapDeterminant (z : ℝ) (d v : Plane → ℝ) (s t : ℝ) : ℝ :=
  1 + deriv (fun r => d (horizontalSeed z r)) s*t +
    deriv (fun r => v (horizontalSeed z r)) s*t^2/2

theorem horizontal_cap_det_readout {a b z w : ℝ} {d v : Plane → ℝ} {E : Set Plane}
    {retained : Plane → Prop} {sOut DOut n : ℕ}
    (V : TransverseCollarGeometry (horizontalSeed z) (horizontalSeed z) d v E retained a b a b w sOut DOut n)
    (hD : ∀ s ∈ Ioo a b, DifferentiableAt ℝ (fun r => d (horizontalSeed z r)) s)
    (hV : ∀ s ∈ Ioo a b, DifferentiableAt ℝ (fun r => v (horizontalSeed z r)) s)
    (q : Coordinates) (hq : q ∈ fluxRectangle a b w) :
    (V.differential q).det = horizontalCapDeterminant z d v (q 0) (q 1) := by
  have h := hasFDerivAt_collar (γ:=horizontalSeed z) (x:=q)
    (hasDerivAt_id (q 0)) (hasDerivAt_const (q 0) z) (hD _ hq.1).hasDerivAt (hV _ hq.1).hasDerivAt
  rw [(V.derivative q hq).unique h, matrixMap_det, Matrix.det_fin_two]
  simp [collarJac, horizontalCapDeterminant]

theorem horizontal_cap_map_injective {a b z w : ℝ} {d v : Plane → ℝ} {E : Set Plane}
    {retained : Plane → Prop} {sOut DOut n : ℕ}
    (V : TransverseCollarGeometry (horizontalSeed z) (horizontalSeed z) d v E retained a b a b w sOut DOut n)
    (hD : ∀ s ∈ Ioo a b, DifferentiableAt ℝ (fun r => d (horizontalSeed z r)) s)
    (hV : ∀ s ∈ Ioo a b, DifferentiableAt ℝ (fun r => v (horizontalSeed z r)) s) :
    InjOn (parabolicEval (horizontalSeed z) d v) (Ioo a b ×ˢ Ioo (-w) w) := by
  intro p hp q hq hpq
  have h₂ : p.2 = q.2 := by
    have h := congrArg Prod.snd hpq
    change z + p.2 = z + q.2 at h
    linarith
  let t := p.2
  let y (s : ℝ) := (parabolicEval (horizontalSeed z) d v (s,t)).1
  have hDer (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt y (horizontalCapDeterminant z d v s t) s := by
    exact ((hasDerivAt_id s).add ((hD s hs).hasDerivAt.mul_const t)).add
      (((hV s hs).hasDerivAt.mul_const (t^2)).div_const 2)
  have hMono : StrictMonoOn y (Ioo a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo a b)
      (fun s hs => (hDer s hs).continuousAt.continuousWithinAt)
    rw [isOpen_Ioo.interior_eq]
    intro s hs
    have hvq : (![s,t] : Coordinates) ∈ fluxRectangle a b w := ⟨hs,hp.2⟩
    have hPos := V.det_lower _ hvq
    rw [horizontal_cap_det_readout V hD hV _ hvq] at hPos
    change (1 / 2 : ℝ) ≤ horizontalCapDeterminant z d v s t at hPos
    rw [(hDer s hs).deriv]
    exact (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hPos
  apply Prod.ext _ h₂
  apply hMono.injOn hp.1 hq.1
  have h := congrArg Prod.fst hpq
  have hq' : (q.1,t) = q := Prod.ext rfl h₂
  simpa only [y, t, Prod.mk.eta, show (q.1,p.2) = q from hq'] using h

/-- A fixed cap chart lets a whole parameter-field list be read as physical
fields on its image. No global extension property outside the patch is needed. -/
theorem cap_parameter_fields_descend {ι : Type} {R : Set Plane} {Ψ : Plane → Plane}
    (hinj : InjOn Ψ R) (g : ι → Plane → ℝ) :
    ∃ F : ι → Plane → ℝ, ∀ i, EqOn (F i ∘ Ψ) (g i) R := by
  classical
  let lift (p : Ψ '' R) : Plane := Classical.choose p.property
  have hlift (p : Ψ '' R) : lift p ∈ R ∧ Ψ (lift p) = p := Classical.choose_spec p.property
  let F (i : ι) (p : Plane) : ℝ := if h : p ∈ Ψ '' R then g i (lift ⟨p,h⟩) else 0
  refine ⟨F, ?_⟩
  intro i q hq
  have hp : Ψ q ∈ Ψ '' R := ⟨q,hq,rfl⟩
  change (if h : Ψ q ∈ Ψ '' R then g i (lift ⟨Ψ q,h⟩) else 0) = g i q
  rw [dif_pos hp]
  exact congrArg (g i) (hinj (hlift ⟨Ψ q,hp⟩).1 hq (hlift ⟨Ψ q,hp⟩).2)

end PaperI.CommonNullAssignment
