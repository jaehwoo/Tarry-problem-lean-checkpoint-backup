import PaperILean.CharacteristicRelativeDifferential
import PaperILean.GoodStripJetGraphs

noncomputable section

namespace PaperI.Characteristic

open Set FirstOrder Filter BoundedCharacteristic GoodStrips
open scoped Topology
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Reindex the actual scalar graph, putting the output in a separate Unit. -/
def planeGraphAsUnit {α : Type} (G : Set (α ⊕ Fin 3 → ℝ)) :
    Set ((α ⊕ Fin 2) ⊕ Unit → ℝ) :=
  {v | Sum.elim (fun c => v (Sum.inl (Sum.inl c)))
    ![v (Sum.inl (Sum.inr 0)),v (Sum.inl (Sum.inr 1)),v (Sum.inr ())] ∈ G}

theorem planeGraphAsUnit_definable {α : Type} {G : Set (α ⊕ Fin 3 → ℝ)}
    (hG : RealDefinable G) : RealDefinable (planeGraphAsUnit G) := by
  let e : α ⊕ Fin 3 → (α ⊕ Fin 2) ⊕ Unit :=
    Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inl (Sum.inr 0),Sum.inl (Sum.inr 1),Sum.inr ()]
  convert hG.preimage_comp e using 1
  ext v
  change _ ∈ G ↔ (v ∘ e) ∈ G
  have he : v ∘ e = Sum.elim (fun c => v (Sum.inl (Sum.inl c)))
    ![v (Sum.inl (Sum.inr 0)),v (Sum.inl (Sum.inr 1)),v (Sum.inr ())] := by
    funext k
    rcases k with k | k
    · rfl
    · fin_cases k <;> rfl
  rw [he]

/-- At every point in the actual unique-output domain, this is its actual value. -/
def planeGraphValue {α : Type} (G : Set (α ⊕ Fin 3 → ℝ))
    (p : α → ℝ) (x : Plane) : ℝ :=
  uniqueGraphValue (planeGraphAsUnit G) (Sum.elim p ![x.1,x.2])

theorem uniquePlaneGraphValue {α : Type} (G : Set (α ⊕ Fin 3 → ℝ))
    (p : α → ℝ) (x : Plane) (z : ℝ)
    (h : ∀ w, Sum.elim p ![x.1,x.2,w] ∈ G ↔ w = z) :
    Sum.elim p ![x.1,x.2] ∈ uniqueGraphDomain (planeGraphAsUnit G) ∧
      planeGraphValue G p x = z := by
  apply uniqueGraphValue_eq
  intro w
  exact h (w ())

theorem planeGraphValue_realizesOn {α : Type} (G : Set (α ⊕ Fin 3 → ℝ))
    (p : α → ℝ) (x : Plane)
    (h : Sum.elim p ![x.1,x.2] ∈ uniqueGraphDomain (planeGraphAsUnit G)) :
    ∀ w, Sum.elim p ![x.1,x.2,w] ∈ G ↔ w = planeGraphValue G p x := by
  have h' := Classical.choose_spec h
  have hv : planeGraphValue G p x = (Classical.choose h) () := by
    rw [planeGraphValue,uniqueGraphValue,dif_pos h]
  intro w
  rw [hv]
  exact h' (fun _ => w)

/-- First-order encoding of all relative differentials for fixed coordinates of
the input point, field evaluation and two differential coefficients. -/
private abbrev DifferentialVars (α : Type) := α ⊕ Fin 5

private def differentialPredicate {α : Type}
    (V : Set (α ⊕ Fin 2 → ℝ)) (G : Set (α ⊕ Fin 3 → ℝ))
    (w : DifferentialVars α → ℝ) : Prop :=
  ∀ e : Unit → ℝ, 0 < e () → ∃ r : Unit → ℝ, 0 < r () ∧ ∀ z : Fin 3 → ℝ,
    (z 0-w (Sum.inr 0))^2 < (r ())^2 →
    (z 1-w (Sum.inr 1))^2 < (r ())^2 →
    Sum.elim (w ∘ Sum.inl) ![z 0,z 1] ∈ V →
    Sum.elim (w ∘ Sum.inl) z ∈ G →
    let R := (z 2-w (Sum.inr 2)-w (Sum.inr 3)*(z 0-w (Sum.inr 0))-
      w (Sum.inr 4)*(z 1-w (Sum.inr 1)))^2
    R ≤ (e ())^2*(z 0-w (Sum.inr 0))^2 ∨ R ≤ (e ())^2*(z 1-w (Sum.inr 1))^2

private theorem differentialPredicate_definable {α : Type} [Finite α]
    {V : Set (α ⊕ Fin 2 → ℝ)} {G : Set (α ⊕ Fin 3 → ℝ)}
    (hV : RealDefinable V) (hG : RealDefinable G) :
    RealDefinable {w | differentialPredicate V G w} := by
  let E := DifferentialVars α ⊕ Unit
  let R := E ⊕ Unit
  let T := R ⊕ Fin 3
  let x (i : Fin 5) : MvPolynomial T ℝ :=
    MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
  let z (i : Fin 3) : MvPolynomial T ℝ := MvPolynomial.X (Sum.inr i)
  let e : MvPolynomial T ℝ := MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr ())))
  let r : MvPolynomial T ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
  let p : α → T := Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
  let vMap : α ⊕ Fin 2 → T := Sum.elim p ![Sum.inr 0,Sum.inr 1]
  let gMap : α ⊕ Fin 3 → T := Sum.elim p Sum.inr
  let rem := (z 2-x 2-x 3*(z 0-x 0)-x 4*(z 1-x 1))^2
  have hA := (realPolynomial_lt_definable ((z 0-x 0)^2) (r^2)).inter
    ((realPolynomial_lt_definable ((z 1-x 1)^2) (r^2)).inter
      ((hV.preimage_comp vMap).inter (hG.preimage_comp gMap)))
  have hB := (realPolynomial_le_definable rem (e^2*(z 0-x 0)^2)).union
    (realPolynomial_le_definable rem (e^2*(z 1-x 1)^2))
  have hAll := realDefinable_forall (hA.compl.union hB)
  have hr := realPolynomial_lt_definable (0 : MvPolynomial R ℝ)
    (MvPolynomial.X (Sum.inr ()))
  have hEx := realDefinable_exists (hr.inter hAll)
  have he := realPolynomial_lt_definable (0 : MvPolynomial E ℝ)
    (MvPolynomial.X (Sum.inr ()))
  have h := realDefinable_forall (he.compl.union hEx)
  convert h using 1
  ext w
  have hv (q : Unit → ℝ) (s : Unit → ℝ) (Z : Fin 3 → ℝ) :
      Sum.elim (Sum.elim (Sum.elim w q) s) Z ∘ vMap =
        Sum.elim (w ∘ Sum.inl) ![Z 0,Z 1] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  have hg (q : Unit → ℝ) (s : Unit → ℝ) (Z : Fin 3 → ℝ) :
      Sum.elim (Sum.elim (Sum.elim w q) s) Z ∘ gMap =
        Sum.elim (w ∘ Sum.inl) Z := by
    funext i
    cases i <;> rfl
  simp only [differentialPredicate,mem_setOf_eq,mem_inter_iff,mem_compl_iff,mem_union,
    mem_preimage,hv,hg,rem,x,z,e,r,MvPolynomial.eval_X,map_sub,map_mul,map_pow,map_zero,
    Sum.elim_inl,Sum.elim_inr,or_iff_not_imp_left,not_not]
  apply forall_congr'
  intro ε
  apply imp_congr_right
  intro _
  apply exists_congr
  intro δ
  apply and_congr_right
  intro _
  apply forall_congr'
  intro Z
  simp only [mem_setOf_eq,hv,hg,Sum.elim_inl,Sum.elim_inr]
  tauto

/-- One piece contributes a derivative if a relative differential exists,
the field value is present, and the differential reads that derivative. -/
def relativeDerivativeGraph {α : Type}
    (V : Set (α ⊕ Fin 2 → ℝ)) (G L : Set (α ⊕ Fin 3 → ℝ)) :
    Set (α ⊕ Fin 3 → ℝ) :=
  {v | ∃ q : Fin 4 → ℝ,
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1)] ∈ V ∧
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),q 0] ∈ G ∧
    Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 1),v (Sum.inr 0),q 3] ∈ L ∧
    differentialPredicate V G
      (Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),q 0,q 1,q 2]) ∧
    v (Sum.inr 2) = q 1*q 3+q 2}

theorem relativeDerivativeGraph_definable {α : Type} [Finite α]
    {V : Set (α ⊕ Fin 2 → ℝ)} {G L : Set (α ⊕ Fin 3 → ℝ)}
    (hV : RealDefinable V) (hG : RealDefinable G) (hL : RealDefinable L) :
    RealDefinable (relativeDerivativeGraph V G L) := by
  let T := (α ⊕ Fin 3) ⊕ Fin 4
  let p : α → T := Sum.inl ∘ Sum.inl
  let x (i : Fin 3) : T := Sum.inl (Sum.inr i)
  let w (i : Fin 4) : T := Sum.inr i
  let vMap : α ⊕ Fin 2 → T := Sum.elim p ![x 0,x 1]
  let gMap : α ⊕ Fin 3 → T := Sum.elim p ![x 0,x 1,w 0]
  let lMap : α ⊕ Fin 3 → T := Sum.elim p ![x 1,x 0,w 3]
  let dMap : DifferentialVars α → T := Sum.elim p ![x 0,x 1,w 0,w 1,w 2]
  let P : MvPolynomial T ℝ :=
    MvPolynomial.X (x 2) - (MvPolynomial.X (w 1)*MvPolynomial.X (w 3)+MvPolynomial.X (w 2))
  have h := realDefinable_exists ((hV.preimage_comp vMap).inter
    ((hG.preimage_comp gMap).inter ((hL.preimage_comp lMap).inter
      (((differentialPredicate_definable hV hG).preimage_comp dMap).inter
        (realPolynomial_zero_definable P)))))
  convert h using 1
  ext v
  apply exists_congr
  intro q
  have hv : Sum.elim v q ∘ vMap = Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1)] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  have hg : Sum.elim v q ∘ gMap =
      Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),q 0] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  have hl : Sum.elim v q ∘ lMap =
      Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 1),v (Sum.inr 0),q 3] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  have hd : Sum.elim v q ∘ dMap =
      Sum.elim (v ∘ Sum.inl) ![v (Sum.inr 0),v (Sum.inr 1),q 0,q 1,q 2] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  simp only [mem_inter_iff,mem_preimage,mem_setOf_eq,hv,hg,hl,hd,P,x,w,
    MvPolynomial.eval_X,map_sub,map_mul,map_add,Sum.elim_inl,Sum.elim_inr,sub_eq_zero]
  rfl

theorem relativeDerivativeGraph_realize {α : Type} (V : Set (α ⊕ Fin 2 → ℝ))
    (G L : Set (α ⊕ Fin 3 → ℝ)) (p : α → ℝ) (f d : Plane → ℝ)
    (hG : RealizesOn G p f (planeFamilyFiber V p)) {x : Plane}
    (hx : x ∈ planeFamilyFiber V p)
    (hL : ∀ z, Sum.elim p ![x.2,x.1,z] ∈ L ↔ z = d x) (m : ℝ) :
    Sum.elim p ![x.1,x.2,m] ∈ relativeDerivativeGraph V G L ↔
      ∃ A B, RelativeDifferential f (planeFamilyFiber V p) x A B ∧ m = A*d x+B := by
  have hr (A B : ℝ) : differentialPredicate V G (Sum.elim p ![x.1,x.2,f x,A,B]) ↔
      RelativeDifferential f (planeFamilyFiber V p) x A B := by
    change (∀ e : Unit → ℝ, 0 < e () → ∃ r : Unit → ℝ, 0 < r () ∧ ∀ z : Fin 3 → ℝ,
      (z 0-x.1)^2 < (r ())^2 → (z 1-x.2)^2 < (r ())^2 →
      Sum.elim p ![z 0,z 1] ∈ V → Sum.elim p z ∈ G →
      let R := (z 2-f x-A*(z 0-x.1)-B*(z 1-x.2))^2
      R ≤ (e ())^2*(z 0-x.1)^2 ∨ R ≤ (e ())^2*(z 1-x.2)^2) ↔ _
    constructor
    · intro h e he
      obtain ⟨r,hr,hbound⟩ := h (fun _ => e) he
      refine ⟨r (),hr,fun z hz h₁ h₂ => ?_⟩
      exact hbound ![z.1,z.2,f z] h₁ h₂ hz ((hG z hz _).mpr rfl)
    · intro h e he
      obtain ⟨r,hr,hbound⟩ := h (e ()) he
      refine ⟨fun _ => r,hr,fun z h₁ h₂ hz hzG => ?_⟩
      have hez : ![z 0,z 1,z 2] = z := by funext i; fin_cases i <;> rfl
      have hfz := (hG (z 0,z 1) hz (z 2)).mp (hez.symm ▸ hzG)
      rw [hfz]
      exact hbound (z 0,z 1) hz h₁ h₂
  change (∃ q : Fin 4 → ℝ, _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨q,_,h₀,h₃,hD,hm⟩
    have he₀ := (hG x hx (q 0)).mp h₀
    have he₃ := (hL (q 3)).mp h₃
    refine ⟨q 1,q 2,(hr _ _).mp ?_,?_⟩
    · simpa only [he₀,Sum.elim_comp_inl, Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using hD
    · simpa only [he₃] using hm
  · rintro ⟨A,B,hD,hm⟩
    exact ⟨![f x,A,B,d x],hx,(hG x hx _).mpr rfl,(hL _).mpr rfl,(hr A B).mpr hD,hm⟩

end PaperI.Characteristic
