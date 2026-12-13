import PaperILean.CommonNullPhysicalReadout

/-! The intrinsic seed fields and the inverse Jacobian are part of the
same actual mixed-jet list as the prescribed physical scalars. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MvPolynomial
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.GoodStrips PaperI.Preparation
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

def constantFieldGraph (σ : Type) (q : MvPolynomial σ ℝ) : Set ((σ ⊕ Fin 3) → ℝ) :=
  {x | x (Sum.inr 2) = eval (x ∘ Sum.inl) q}

theorem constantFieldGraph_definable {σ : Type} (q : MvPolynomial σ ℝ) :
    RD (constantFieldGraph σ q) := by
  convert realPolynomial_zero_definable ((X (Sum.inr 2) - rename Sum.inl q) :
    MvPolynomial (σ ⊕ Fin 3) ℝ) using 1
  ext x
  simp only [constantFieldGraph,mem_setOf_eq,map_sub,eval_X,eval_rename,sub_eq_zero]

theorem constantFieldGraph_readout {σ : Type} (q : MvPolynomial σ ℝ) (p : σ → ℝ) (R : Set Plane) :
    RealizesOn (constantFieldGraph σ q) p (fun _ => eval p q) R := by
  intro x _ y
  rfl

private def binaryField {σ : Type} (Q : MvPolynomial (σ ⊕ Fin 4) ℝ)
    (F G : Set ((σ ⊕ Fin 3) → ℝ)) := scalarOperationGraph F G Q

private def fieldSub {σ : Type} := @binaryField σ (X (Sum.inr 2)-X (Sum.inr 3))
private def fieldMul {σ : Type} := @binaryField σ (X (Sum.inr 2)*X (Sum.inr 3))

private theorem field_sub_read {σ : Type} {F G : Set ((σ ⊕ Fin 3) → ℝ)} {p : σ → ℝ}
    {f g : Plane → ℝ} {R : Set Plane} (hF : RealizesOn F p f R) (hG : RealizesOn G p g R) :
    RealizesOn (fieldSub F G) p (fun x => f x-g x) R := by
  have h := scalarOperationGraph_realize hF hG (X (Sum.inr 2)-X (Sum.inr 3))
  have hEq : (fun x : Plane => eval (Sum.elim p ![x.1,x.2,f x,g x]) (X (Sum.inr 2)-X (Sum.inr 3))) =
    fun x => f x-g x := by funext x; simp
  rw [hEq] at h
  exact h

private theorem field_mul_read {σ : Type} {F G : Set ((σ ⊕ Fin 3) → ℝ)} {p : σ → ℝ}
    {f g : Plane → ℝ} {R : Set Plane} (hF : RealizesOn F p f R) (hG : RealizesOn G p g R) :
    RealizesOn (fieldMul F G) p (fun x => f x*g x) R := by
  have h := scalarOperationGraph_realize hF hG (X (Sum.inr 2)*X (Sum.inr 3))
  have hEq : (fun x : Plane => eval (Sum.elim p ![x.1,x.2,f x,g x]) (X (Sum.inr 2)*X (Sum.inr 3))) =
    fun x => f x*g x := by funext x; simp
  rw [hEq] at h
  exact h

def parabolicDeterminantGraph {σ : Type} (A D V b : Set ((σ ⊕ Fin 2) → ℝ)) :
    Set ((σ ⊕ Fin 3) → ℝ) :=
  let d' := partialGraph true (curveAsField D)
  let v' := partialGraph true (curveAsField V)
  let b' := partialGraph true (curveAsField b)
  let a := curveAsField A
  fieldAddition (fieldAddition (constantFieldGraph σ 1)
    (fieldTimesTransverse (divideGraph (fieldSub d' (fieldMul b' (curveAsField V))) a) false))
    (fieldTimesTransverse (divideGraph v' a) true)

theorem parabolicDeterminantGraph_definable {σ : Type} [Finite σ] {A D V b : Set ((σ ⊕ Fin 2) → ℝ)}
    (hA : RD A) (hD : RD D) (hV : RD V) (hb : RD b) : RD (parabolicDeterminantGraph A D V b) := by
  have G := curveAsField_definable hA
  have K := curveAsField_definable hV
  have D' := partialGraph_definable true (curveAsField_definable hD)
  have V' := partialGraph_definable true K
  have B' := partialGraph_definable true (curveAsField_definable hb)
  have L := scalarOperationGraph_definable D' (scalarOperationGraph_definable B' K (X (Sum.inr 2)*X (Sum.inr 3)))
    (X (Sum.inr 2)-X (Sum.inr 3))
  have ht₁ := divideGraph_definable L G
  have ht₂ := divideGraph_definable V' G
  exact scalarOperationGraph_definable
    (scalarOperationGraph_definable (constantFieldGraph_definable _) (scalarOperationGraph_definable ht₁ ht₁ _) _)
    (scalarOperationGraph_definable ht₂ ht₂ _) _

theorem parabolicDeterminantGraph_readout {σ : Type} {A D V b : Set ((σ ⊕ Fin 2) → ℝ)} {p : σ → ℝ}
    {α d v ν : ℝ → ℝ} {a b₀ w : ℝ}
    (hA : ∀ z∈Ioo a b₀,∀ y,Sum.elim p ![z,y]∈A ↔ y=α z)
    (hD : ∀ z∈Ioo a b₀,∀ y,Sum.elim p ![z,y]∈D ↔ y=d z)
    (hV : ∀ z∈Ioo a b₀,∀ y,Sum.elim p ![z,y]∈V ↔ y=v z)
    (hb : ∀ z∈Ioo a b₀,∀ y,Sum.elim p ![z,y]∈b ↔ y=ν z)
    (hn : ∀ z∈Ioo a b₀,α z≠0) :
    RealizesOn (parabolicDeterminantGraph A D V b) p (parabolicJacobian α d v ν)
      (Ioo a b₀ ×ˢ Ioo (-w) w) := by
  let R := Ioo a b₀ ×ˢ Ioo (-w) w
  have hR : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have step {F : Set ((σ ⊕ Fin 2) → ℝ)} {f : ℝ → ℝ}
      (h : ∀ z∈Ioo a b₀,∀ t,Sum.elim p ![z,t]∈F ↔ t=f z) :
      RealizesOn (partialGraph true (curveAsField F)) p (deriv f ∘ Prod.fst) R := by
    have hRead := partialGraph_realizesOn hR (curveAsField_readout h (w:=w)) true
    simpa only [derivX,Function.comp_def] using hRead
  have hC := curveAsField_readout hA (w:=w)
  have hB := field_mul_read (step hb) (curveAsField_readout hV (w:=w))
  have hL := fieldTimesTransverse_readout
    (divideGraph_realizes (field_sub_read (step hD) hB) hC (fun q hq => hn _ hq.1)) false
  have hQ := fieldTimesTransverse_readout
    (divideGraph_realizes (step hV) hC (fun q hq => hn _ hq.1)) true
  have h := fieldAddition_readout
    (fieldAddition_readout (constantFieldGraph_readout (1 : MvPolynomial σ ℝ) p R) hL) hQ
  simpa only [parabolicDeterminantGraph,parabolicJacobian,map_one,Function.comp_def,
    Bool.false_eq_true,if_false,if_true] using h

def parabolicAugmentedReadout {σ ι : Type} (F : ι → Set ((σ ⊕ Fin 3) → ℝ))
    (A B D V α : Set ((σ ⊕ Fin 2) → ℝ)) (d₀ y₀ z₀ : MvPolynomial σ ℝ) :
    ParabolicFieldIndex ι → Set ((σ ⊕ Fin 3) → ℝ) :=
  Sum.elim (fun i => parabolicFieldReadout (F i) A B D V)
    ![fieldSub (fieldSub (curveAsField A) (fieldMul (constantFieldGraph σ d₀) (curveAsField B))) (constantFieldGraph σ y₀),
      fieldSub (curveAsField B) (constantFieldGraph σ z₀),
      fieldSub (curveAsField D) (constantFieldGraph σ d₀),
      curveAsField V,
      divideGraph (constantFieldGraph σ 1) (parabolicDeterminantGraph α D V B)]

theorem parabolicAugmentedReadout_definable {σ ι : Type} [Finite σ] {F : ι → Set ((σ ⊕ Fin 3) → ℝ)}
    {A B D V α : Set ((σ ⊕ Fin 2) → ℝ)} (hF : ∀ i,RD (F i))
    (hA : RD A) (hB : RD B) (hD : RD D) (hV : RD V) (hα : RD α) (d₀ y₀ z₀ : MvPolynomial σ ℝ) :
    ∀ i,RD (parabolicAugmentedReadout F A B D V α d₀ y₀ z₀ i) := by
  rintro (i | j)
  · exact parabolicFieldReadout_definable (hF i) hA hB hD hV
  · fin_cases j
    · exact scalarOperationGraph_definable
        (scalarOperationGraph_definable (curveAsField_definable hA)
          (scalarOperationGraph_definable (constantFieldGraph_definable _) (curveAsField_definable hB) _) _)
        (constantFieldGraph_definable _) _
    · exact scalarOperationGraph_definable (curveAsField_definable hB) (constantFieldGraph_definable _) _
    · exact scalarOperationGraph_definable (curveAsField_definable hD) (constantFieldGraph_definable _) _
    · exact curveAsField_definable hV
    · exact divideGraph_definable (constantFieldGraph_definable _) (parabolicDeterminantGraph_definable hα hD hV hB)

theorem parabolicAugmentedReadout_realize {σ ι : Type}
    {F : ι → Set ((σ ⊕ Fin 3) → ℝ)} {A B D V α : Set ((σ ⊕ Fin 2) → ℝ)} {p : σ → ℝ}
    {a b w : ℝ} {E : Set Plane} {f : ι → Plane → ℝ} {A₀ B₀ D₀ V₀ α₀ : ℝ → ℝ}
    (hF : ∀ i,RealizesOn (F i) p (f i) E) (hA : ∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈A ↔ y=A₀ z)
    (hB : ∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈B ↔ y=B₀ z)
    (hD : ∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈D ↔ y=D₀ z)
    (hV : ∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈V ↔ y=V₀ z)
    (hα : ∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈α ↔ y=α₀ z)
    (hn : ∀ z∈Ioo a b,α₀ z≠0)
    (hJ : ∀ x∈Ioo a b ×ˢ Ioo (-w) w,parabolicJacobian α₀ D₀ V₀ B₀ x≠0)
    (hmap : MapsTo (parabolicBaseMap A₀ B₀ D₀ V₀) (Ioo a b ×ˢ Ioo (-w) w) E)
    (d₀ y₀ z₀ : MvPolynomial σ ℝ) :
    ∀ i,RealizesOn (parabolicAugmentedReadout F A B D V α d₀ y₀ z₀ i) p
      (parabolicFields f A₀ B₀ D₀ V₀ α₀ (eval p d₀) (eval p y₀) (eval p z₀) i)
      (Ioo a b ×ˢ Ioo (-w) w) := by
  let R := Ioo a b ×ˢ Ioo (-w) w
  let read (q : MvPolynomial σ ℝ) := constantFieldGraph_readout q p R
  rintro (i | j)
  · exact parabolicFieldReadout_realize (hF i) hA hB hD hV hmap
  · fin_cases j
    · exact field_sub_read (field_sub_read (curveAsField_readout hA)
        (field_mul_read (read d₀) (curveAsField_readout hB))) (read y₀)
    · exact field_sub_read (curveAsField_readout hB) (read z₀)
    · exact field_sub_read (curveAsField_readout hD) (read d₀)
    · exact curveAsField_readout hV
    · have h := divideGraph_realizes (read 1) (parabolicDeterminantGraph_readout hα hD hV hB hn) hJ
      simpa only [parabolicAugmentedReadout,parabolicFields,Sum.elim_inr,Matrix.cons_val_fin_one,
        map_one,one_div] using h

end

end PaperI.CommonNullAssignment
