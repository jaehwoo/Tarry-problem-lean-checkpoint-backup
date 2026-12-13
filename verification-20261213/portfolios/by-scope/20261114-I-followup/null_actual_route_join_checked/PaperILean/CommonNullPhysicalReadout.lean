import PaperILean.CommonNullPreparedImage

/-! The prescribed physical scalar graphs pull back through the actual
ribbons and collars with coefficient-uniform algebraic formulas. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MvPolynomial
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.GoodStrips PaperI.Preparation
open PaperI.ModerateCorridor PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

def curveAsField {σ : Type} (G : Set ((σ ⊕ Fin 2) → ℝ)) : Set ((σ ⊕ Fin 3) → ℝ) :=
  {q | q ∘ Sum.elim Sum.inl (![Sum.inr 0,Sum.inr 2] : Fin 2 → σ ⊕ Fin 3) ∈ G}

theorem curveAsField_definable {σ : Type} {G : Set ((σ ⊕ Fin 2) → ℝ)} (hG : RD G) :
    RD (curveAsField G) := hG.preimage_comp _

theorem curveAsField_readout {σ : Type} {G : Set ((σ ⊕ Fin 2) → ℝ)} {p : σ → ℝ}
    {g : ℝ → ℝ} {a b w : ℝ}
    (hG : ∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y] ∈ G ↔ y=g z) :
    RealizesOn (curveAsField G) p (g ∘ Prod.fst) (Ioo a b ×ˢ Ioo (-w) w) := by
  intro q hq y
  have h : Sum.elim p ![q.1,q.2,y] ∘
      Sum.elim Sum.inl (![Sum.inr 0,Sum.inr 2] : Fin 2 → σ ⊕ Fin 3) = Sum.elim p ![q.1,y] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  change _ ∘ _ ∈ G ↔ y = g q.1
  rw [h]
  exact hG _ hq.1 y

def inputCoordinateGraph (σ : Type) (k : Fin 2) : Set ((σ ⊕ Fin 3) → ℝ) :=
  {x | x (Sum.inr 2)=x (Sum.inr k.castSucc)}

theorem inputCoordinateGraph_definable {σ : Type} (k : Fin 2) : RD (inputCoordinateGraph σ k) := by
  convert realPolynomial_zero_definable
    ((X (Sum.inr 2) - X (Sum.inr k.castSucc)) : MvPolynomial (σ ⊕ Fin 3) ℝ) using 1
  ext x
  simp only [inputCoordinateGraph,mem_setOf_eq,map_sub,eval_X,sub_eq_zero]

theorem inputCoordinateGraph_readout {σ : Type} (k : Fin 2) (p : σ → ℝ) (S : Set Plane) :
    RealizesOn (inputCoordinateGraph σ k) p (fun q => ![q.1,q.2] k) S := by
  intro q _ y
  fin_cases k <;> rfl

def horizontalRibbonFieldGraph {σ : Type}
    (F : Set ((σ ⊕ Fin 3) → ℝ)) (Γ : Set ((σ ⊕ Fin 2) → ℝ)) : Set ((σ ⊕ Fin 3) → ℝ) :=
  fieldCompositionGraph F
    (scalarOperationGraph (curveAsField Γ) (inputCoordinateGraph σ 1) (X (Sum.inr 2)+X (Sum.inr 3)))
    (inputCoordinateGraph σ 0)

theorem horizontalRibbonFieldGraph_definable {σ : Type} [Finite σ]
    {F : Set ((σ ⊕ Fin 3) → ℝ)} {Γ : Set ((σ ⊕ Fin 2) → ℝ)} (hF : RD F) (hΓ : RD Γ) :
    RD (horizontalRibbonFieldGraph F Γ) :=
  fieldCompositionGraph_definable hF
    (scalarOperationGraph_definable (curveAsField_definable hΓ) (inputCoordinateGraph_definable 1) _)
    (inputCoordinateGraph_definable 0)

theorem horizontalRibbonFieldGraph_realize {σ : Type}
    {F : Set ((σ ⊕ Fin 3) → ℝ)} {Γ : Set ((σ ⊕ Fin 2) → ℝ)} {p : σ → ℝ} {a b w : ℝ}
    {d : Plane → ℝ} {γ : ℝ → ℝ} {E : Set Plane}
    (hF : RealizesOn F p d E)
    (hΓ : ∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y] ∈ Γ ↔ y=γ z)
    (hmap : MapsTo (ModerateCorridor.point γ) (ribbonParams a b w) E) :
    RealizesOn (horizontalRibbonFieldGraph F Γ) p (d ∘ ModerateCorridor.point γ) (ribbonParams a b w) := by
  have hY := scalarOperationGraph_realize (curveAsField_readout hΓ (w:=w))
    (inputCoordinateGraph_readout 1 p (ribbonParams a b w))
    (X (Sum.inr 2)+X (Sum.inr 3))
  have he : (fun q : Plane => eval (Sum.elim p ![q.1,q.2,(γ ∘ Prod.fst) q,![q.1,q.2] 1])
      (X (Sum.inr 2)+X (Sum.inr 3))) = fun q => γ q.1+q.2 := by
    funext q
    simp
  rw [he] at hY
  exact fieldCompositionGraph_realize (f:=d) hF hY (inputCoordinateGraph_readout 0 p _) hmap

def fieldAddition {σ : Type} (F G : Set ((σ ⊕ Fin 3) → ℝ)) : Set ((σ ⊕ Fin 3) → ℝ) :=
  scalarOperationGraph F G (X (Sum.inr 2)+X (Sum.inr 3))

def fieldTimesTransverse {σ : Type} (F : Set ((σ ⊕ Fin 3) → ℝ)) (quadratic : Bool) :
    Set ((σ ⊕ Fin 3) → ℝ) :=
  let t := X (Sum.inr 1)
  let f := X (Sum.inr 2)
  scalarOperationGraph F F (if quadratic then C (1/2)*f*t^2 else f*t)

theorem fieldAddition_readout {σ : Type} {F G : Set ((σ ⊕ Fin 3) → ℝ)} {p : σ → ℝ}
    {f g : Plane → ℝ} {S : Set Plane} (hF : RealizesOn F p f S) (hG : RealizesOn G p g S) :
    RealizesOn (fieldAddition F G) p (fun q => f q+g q) S := by
  have h := scalarOperationGraph_realize hF hG (X (Sum.inr 2)+X (Sum.inr 3))
  have he : (fun q : Plane => eval (Sum.elim p ![q.1,q.2,f q,g q])
      (X (Sum.inr 2)+X (Sum.inr 3))) = fun q => f q+g q := by
    funext q
    simp
  rw [he] at h
  exact h

theorem fieldTimesTransverse_readout {σ : Type} {F : Set ((σ ⊕ Fin 3) → ℝ)} {p : σ → ℝ}
    {f : Plane → ℝ} {S : Set Plane} (hF : RealizesOn F p f S) (quad : Bool) :
    RealizesOn (fieldTimesTransverse F quad) p (fun q => if quad then f q*q.2^2/2 else f q*q.2) S := by
  have h := scalarOperationGraph_realize hF hF
    (if quad then C (1/2)*X (Sum.inr 2)*X (Sum.inr 1)^2 else X (Sum.inr 2)*X (Sum.inr 1))
  have he : (fun q : Plane => eval (Sum.elim p ![q.1,q.2,f q,f q])
      (if quad then C (1/2)*X (Sum.inr 2)*X (Sum.inr 1)^2 else X (Sum.inr 2)*X (Sum.inr 1))) =
      fun q => if quad then f q*q.2^2/2 else f q*q.2 := by
    funext q
    cases quad
    · simp
    · simp
      ring
  rw [he] at h
  exact h

def parabolicFieldReadout {σ : Type} (F : Set ((σ ⊕ Fin 3) → ℝ))
    (A B D V : Set ((σ ⊕ Fin 2) → ℝ)) : Set ((σ ⊕ Fin 3) → ℝ) :=
  fieldCompositionGraph F
    (fieldAddition (fieldAddition (curveAsField A) (fieldTimesTransverse (curveAsField D) false))
      (fieldTimesTransverse (curveAsField V) true))
    (fieldAddition (curveAsField B) (inputCoordinateGraph σ 1))

theorem parabolicFieldReadout_definable {σ : Type} [Finite σ]
    {F : Set ((σ ⊕ Fin 3) → ℝ)} {A B D V : Set ((σ ⊕ Fin 2) → ℝ)}
    (hF : RD F) (hA : RD A) (hB : RD B) (hD : RD D) (hV : RD V) :
    RD (parabolicFieldReadout F A B D V) := by
  have add {F G : Set ((σ ⊕ Fin 3) → ℝ)} (h₁ : RD F) (h₂ : RD G) : RD (fieldAddition F G) :=
    scalarOperationGraph_definable h₁ h₂ _
  have term {G : Set ((σ ⊕ Fin 2) → ℝ)} (hG : RD G) (q : Bool) : RD (fieldTimesTransverse (curveAsField G) q) :=
    scalarOperationGraph_definable (curveAsField_definable hG) (curveAsField_definable hG) _
  exact fieldCompositionGraph_definable hF (add (add (curveAsField_definable hA) (term hD false)) (term hV true))
    (add (curveAsField_definable hB) (inputCoordinateGraph_definable 1))

theorem parabolicFieldReadout_realize {σ : Type}
    {F : Set ((σ ⊕ Fin 3) → ℝ)} {A B D V : Set ((σ ⊕ Fin 2) → ℝ)} {p : σ → ℝ}
    {a b w : ℝ} {E : Set Plane} {f : Plane → ℝ} {A₀ B₀ D₀ V₀ : ℝ → ℝ}
    (hF : RealizesOn F p f E) (hA : ∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈A ↔ y=A₀ z)
    (hB : ∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈B ↔ y=B₀ z)
    (hD : ∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈D ↔ y=D₀ z)
    (hV : ∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈V ↔ y=V₀ z)
    (hmap : MapsTo (parabolicBaseMap A₀ B₀ D₀ V₀) (Ioo a b ×ˢ Ioo (-w) w) E) :
    RealizesOn (parabolicFieldReadout F A B D V) p (f ∘ parabolicBaseMap A₀ B₀ D₀ V₀)
      (Ioo a b ×ˢ Ioo (-w) w) := by
  have ha := curveAsField_readout hA (w:=w)
  have hb := curveAsField_readout hB (w:=w)
  have hd := fieldTimesTransverse_readout (curveAsField_readout hD (w:=w)) false
  have hv := fieldTimesTransverse_readout (curveAsField_readout hV (w:=w)) true
  have hy := fieldAddition_readout (fieldAddition_readout ha hd) hv
  have hz := fieldAddition_readout hb (inputCoordinateGraph_readout 1 p _)
  exact fieldCompositionGraph_realize (f:=f) hF hy hz hmap

end

end PaperI.CommonNullAssignment
