import PaperILean.CommonNullFormats

/-! Definable graphs are closed under the concrete polynomial combinations
and field pullbacks used in the simultaneous collar and ribbon lists. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MvPolynomial
open PaperI.BoundedCharacteristic PaperI.GoodStrips
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

def scalarOperationGraph {σ : Type} (F G : Set ((σ ⊕ Fin 3) → ℝ)) (p : MvPolynomial (σ ⊕ Fin 4) ℝ) :
    Set ((σ ⊕ Fin 3) → ℝ) :=
  {v | ∃ w : Fin 2 → ℝ,
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),w 0]∈F ∧
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),w 1]∈G ∧
    v (Sum.inr 2)=eval (Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),w 0,w 1]) p}

theorem scalarOperationGraph_definable {σ : Type} [Finite σ] {F G : Set ((σ ⊕ Fin 3) → ℝ)}
    (hF : RD F) (hG : RD G) (p : MvPolynomial (σ ⊕ Fin 4) ℝ) : RD (scalarOperationGraph F G p) := by
  let α := (σ ⊕ Fin 3) ⊕ Fin 2
  let cin : σ → α := Sum.inl ∘ Sum.inl
  let x : α := Sum.inl (Sum.inr 0)
  let y : α := Sum.inl (Sum.inr 1)
  let a : α := Sum.inl (Sum.inr 2)
  let e (i : Fin 2) : σ ⊕ Fin 3 → α := Sum.elim cin ![x,y,Sum.inr i]
  let f : σ ⊕ Fin 4 → α := Sum.elim cin ![x,y,Sum.inr 0,Sum.inr 1]
  have h := realDefinable_exists ((hF.preimage_comp (e 0)).inter ((hG.preimage_comp (e 1)).inter
    (realPolynomial_zero_definable (X a-rename f p))))
  convert h using 1
  ext v
  change (∃ w : Fin 2 → ℝ, _) ↔ ∃ z : Fin 2 → ℝ, _
  apply exists_congr
  intro w
  have he (i : Fin 2) : Sum.elim v w ∘ e i =
      Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),w i] := by
    funext t
    rcases t with t | t
    · rfl
    · fin_cases t <;> rfl
  have hf : Sum.elim v w ∘ f = Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),w 0,w 1] := by
    funext t
    rcases t with t | t
    · rfl
    · fin_cases t <;> rfl
  change _ ↔ (Sum.elim v w ∘ e 0∈F ∧ Sum.elim v w ∘ e 1∈G ∧
    eval (Sum.elim v w) (X a-rename f p)=0)
  simp only [he,hf,map_sub,eval_X,sub_eq_zero,a,Sum.elim_inl]
  rw [MvPolynomial.eval_rename]
  rw [hf]

theorem scalarOperationGraph_realize {σ : Type} {F G : Set ((σ ⊕ Fin 3) → ℝ)}
    {p : σ → ℝ} {f g : Plane → ℝ} {S : Set Plane} (hF : RealizesOn F p f S) (hG : RealizesOn G p g S)
    (Q : MvPolynomial (σ ⊕ Fin 4) ℝ) :
    RealizesOn (scalarOperationGraph F G Q) p
      (fun x => eval (Sum.elim p ![x.1,x.2,f x,g x]) Q) S := by
  intro x hx z
  change (∃ w : Fin 2 → ℝ,
    Sum.elim p ![x.1,x.2,w 0]∈F ∧ Sum.elim p ![x.1,x.2,w 1]∈G ∧
    z=eval (Sum.elim p ![x.1,x.2,w 0,w 1]) Q) ↔ _
  simp only [hF x hx,hG x hx]
  constructor
  · rintro ⟨w,h₀,h₁,he⟩
    simpa only [h₀,h₁] using he
  · intro h
    exact ⟨![f x,g x],rfl,rfl,h⟩

def fieldCompositionGraph {σ : Type} (F Y Z : Set ((σ ⊕ Fin 3) → ℝ)) :
    Set ((σ ⊕ Fin 3) → ℝ) :=
  {v | ∃ w : Fin 2 → ℝ,
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),w 0]∈Y ∧
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),w 1]∈Z ∧
    Sum.elim (v ∘ Sum.inl) ![w 0,w 1,v (Sum.inr 2)] ∈ F}

theorem fieldCompositionGraph_definable {σ : Type} [Finite σ] {F Y Z : Set ((σ ⊕ Fin 3) → ℝ)}
    (hF : RD F) (hY : RD Y) (hZ : RD Z) : RD (fieldCompositionGraph F Y Z) := by
  let α := (σ ⊕ Fin 3) ⊕ Fin 2
  let cin : σ → α := Sum.inl ∘ Sum.inl
  let x : α := Sum.inl (Sum.inr 0)
  let y : α := Sum.inl (Sum.inr 1)
  let a : α := Sum.inl (Sum.inr 2)
  let e (i : Fin 2) : σ ⊕ Fin 3 → α := Sum.elim cin ![x,y,Sum.inr i]
  let f : σ ⊕ Fin 3 → α := Sum.elim cin ![Sum.inr 0,Sum.inr 1,a]
  have h := realDefinable_exists ((hY.preimage_comp (e 0)).inter ((hZ.preimage_comp (e 1)).inter (hF.preimage_comp f)))
  convert h using 1
  ext v
  change (∃ w : Fin 2 → ℝ, _) ↔ ∃ z : Fin 2 → ℝ, _
  apply exists_congr
  intro w
  have he (i : Fin 2) : Sum.elim v w ∘ e i =
      Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),w i] := by
    funext t
    rcases t with t | t
    · rfl
    · fin_cases t <;> rfl
  have hf : Sum.elim v w ∘ f = Sum.elim (v ∘ Sum.inl) ![w 0,w 1,v (Sum.inr 2)] := by
    funext t
    rcases t with t | t
    · rfl
    · fin_cases t <;> rfl
  change _ ↔ (Sum.elim v w ∘ e 0∈Y ∧ Sum.elim v w ∘ e 1∈Z ∧ Sum.elim v w ∘ f∈F)
  rw [he,he,hf]

theorem fieldCompositionGraph_realize {σ : Type} {F Y Z : Set ((σ ⊕ Fin 3) → ℝ)}
    {p : σ → ℝ} {f : Plane → ℝ} {y z : Plane → ℝ} {S E : Set Plane}
    (hF : RealizesOn F p f E) (hY : RealizesOn Y p y S) (hZ : RealizesOn Z p z S)
    (hmap : MapsTo (fun q => (y q,z q)) S E) :
    RealizesOn (fieldCompositionGraph F Y Z) p (fun q => f (y q,z q)) S := by
  intro q hq u
  change (∃ v : Fin 2 → ℝ, Sum.elim p ![q.1,q.2,v 0]∈Y ∧ Sum.elim p ![q.1,q.2,v 1]∈Z ∧
      Sum.elim p ![v 0,v 1,u]∈F) ↔ _
  simp only [hY q hq,hZ q hq]
  constructor
  · rintro ⟨v,hv₀,hv₁,hv⟩
    rw [hv₀,hv₁] at hv
    exact (hF _ (hmap hq) u).mp hv
  · intro h
    exact ⟨![y q,z q],rfl,rfl,(hF _ (hmap hq) u).mpr h⟩

end

end PaperI.CommonNullAssignment
