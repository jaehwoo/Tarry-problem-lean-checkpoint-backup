import PaperILean.Nov17GaussWidthPreparation
import PaperILean.Nov17GaussWidthScalar
import PaperILean.OriginalGaussJointReadout

/-! Compose the fixed-format selected root and centerline graphs with the
full parent polynomial. Both normals and parent read the same actual root. -/

noncomputable section
namespace PaperI.GaussWidths

open Set FirstOrder MvPolynomial GoodStrips MeasureTheory Preparation
open scoped ContDiff ENNReal
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev GaussScalarRootParameters (k : ℕ) (α : Type) := MonomialIndex k ⊕ α
abbrev GaussScalarStripParameters (k : ℕ) (α β : Type) := GaussScalarRootParameters k α ⊕ β
abbrev GaussScalarStripRead (k : ℕ) (α β : Type) := GaussScalarStripParameters k α β ⊕ Fin 3
abbrev GaussScalarStripLift (k : ℕ) (α β : Type) := GaussScalarStripRead k α β ⊕ Fin 5

private def gaussStripCenterInputs (k : ℕ) (α β : Type) : β ⊕ Fin 2 → GaussScalarStripLift k α β
  | .inl i => .inl (.inl (.inr i))
  | .inr i => if i=0 then .inl (.inr 1) else .inr 0

private def gaussStripRootInputs (k : ℕ) (α β : Type) :
    GaussScalarRootParameters k α ⊕ Fin 4 → GaussScalarStripLift k α β
  | .inl i => .inl (.inl (.inl i))
  | .inr i => .inr i.succ

private def gaussStripScalarInputs (k : ℕ) (α β : Type) : MonomialIndex k ⊕ Fin 3 → GaussScalarStripLift k α β
  | .inl i => .inl (.inl (.inl (.inl i)))
  | .inr i => .inr (![3,4,2] i)

private def gaussStripCoords (k : ℕ) (α β : Type) (d : Fin 4) (i : Fin 2) :
    MvPolynomial (GaussScalarStripLift k α β) ℝ :=
  X (.inr i.succ) - if i=planarDirectionI d then C (planarDirectionSign d)*X (.inl (.inr 1))
    else X (.inr 0)+X (.inl (.inr 0))

private def gaussStripScalarPoly (k : ℕ) (α β : Type) (r : ℕ) :
    MvPolynomial (GaussScalarStripLift k α β) ℝ :=
  rename (gaussStripScalarInputs k α β) (originalPolynomialLinearFamily k (originalNormalLinear r)) - X (.inl (.inr 2))

/-- Parameters contain the original full coefficient vector and the exact
two given graph descriptions. The eliminated variables are the centerline
value, two Gauss coordinates, and the selected two physical root coordinates. -/
def gaussStripScalarGraph {k : ℕ} {α β : Type}
    (R : Set ((GaussScalarRootParameters k α ⊕ Fin 4) → ℝ))
    (G : Set ((β ⊕ Fin 2) → ℝ)) (dir : Fin 4) (r : ℕ) :
    Set (GaussScalarStripRead k α β → ℝ) :=
  {v | ∃ t : Fin 5→ℝ,
    Sum.elim v t ∘ gaussStripCenterInputs k α β∈G ∧
    Sum.elim v t ∘ gaussStripRootInputs k α β∈R ∧
    eval (Sum.elim v t) (gaussStripCoords k α β dir 0)=0 ∧
    eval (Sum.elim v t) (gaussStripCoords k α β dir 1)=0 ∧
    eval (Sum.elim v t) (gaussStripScalarPoly k α β r)=0}

theorem gaussStripScalarGraph_definable {k : ℕ} {α β : Type} [Finite α] [Finite β]
    {R : Set ((GaussScalarRootParameters k α ⊕ Fin 4) → ℝ)}
    {G : Set ((β ⊕ Fin 2) → ℝ)}
    (hR : (univ : Set ℝ).Definable Language.ring R) (hG : (univ : Set ℝ).Definable Language.ring G)
    (dir : Fin 4) (r : ℕ) :
    (univ : Set ℝ).Definable Language.ring (gaussStripScalarGraph R G dir r) := by
  exact realDefinable_exists ((hG.preimage_comp (gaussStripCenterInputs k α β)).inter
    ((hR.preimage_comp (gaussStripRootInputs k α β)).inter
      ((realPolynomial_zero_definable (gaussStripCoords k α β dir 0)).inter
        ((realPolynomial_zero_definable (gaussStripCoords k α β dir 1)).inter
          (realPolynomial_zero_definable (gaussStripScalarPoly k α β r))))))

private theorem gaussStripInputs_eval {k : ℕ} {α β : Type}
    (p : GaussScalarRootParameters k α → ℝ) (q : β→ℝ) (u : ℝ × ℝ) (w : ℝ) (t : Fin 5→ℝ) :
    let v := Sum.elim (Sum.elim (Sum.elim p q) ![u.1,u.2,w]) t
    v ∘ gaussStripCenterInputs k α β = Sum.elim q ![u.2,t 0] ∧
    v ∘ gaussStripRootInputs k α β = Sum.elim p ![t 1,t 2,t 3,t 4] ∧
    v ∘ gaussStripScalarInputs k α β = Sum.elim (p ∘ Sum.inl) ![t 3,t 4,t 2] := by
  intro v
  refine ⟨?_,?_,?_⟩
  · funext i; rcases i with _ | i
    · rfl
    · fin_cases i <;> rfl
  · funext i; rcases i with _ | i
    · rfl
    · fin_cases i <;> rfl
  · funext i; rcases i with _ | i
    · rfl
    · fin_cases i <;> rfl

theorem gaussStripScalarGraph_realize {k : ℕ} {α β : Type}
    {R : Set ((GaussScalarRootParameters k α ⊕ Fin 4) → ℝ)}
    {G : Set ((β ⊕ Fin 2) → ℝ)}
    (p : GaussScalarRootParameters k α → ℝ) (q : β→ℝ)
    (Γ : ℝ→ℝ) (root : OriginalGaussPlane → OriginalGaussPlane) (dir : Fin 4)
    (u : ℝ × ℝ) (w : ℝ) (r : ℕ)
    (hG : ∀ y, Sum.elim q ![u.2,y]∈G ↔ y=Γ u.2)
    (hR : ∀ x y, let a := signedGaussStripReadout dir Γ u
      Sum.elim p ![a 0,a 1,x,y]∈R ↔ ![x,y]=root a) :
    let a := signedGaussStripReadout dir Γ u
    Sum.elim (Sum.elim p q) ![u.1,u.2,w]∈gaussStripScalarGraph R G dir r ↔
      w=originalNormalPhase (p ∘ Sum.inl) r ![root a 0,root a 1,a 1] := by
  intro a
  let v := Sum.elim (Sum.elim p q) ![u.1,u.2,w]
  have hc (t : Fin 5→ℝ) (i : Fin 2) :
      eval (Sum.elim v t) (gaussStripCoords k α β dir i) = 0 ↔
      t i.succ = (if i=planarDirectionI dir then planarDirectionSign dir*u.2 else t 0+u.1) := by
    unfold gaussStripCoords
    split_ifs <;> simp [v, sub_eq_zero]
  have hm (t : Fin 5→ℝ) :
      eval (Sum.elim v t) (gaussStripScalarPoly k α β r) = 0 ↔
      originalNormalPhase (p ∘ Sum.inl) r ![t 3,t 4,t 2]=w := by
    rw [gaussStripScalarPoly,map_sub,eval_rename,(gaussStripInputs_eval p q u w t).2.2,
      originalPolynomialLinearFamily_eval,originalNormalLinear_apply,eval_X,originalNormalPhase_eq_eval]
    change eval ![t 3,t 4,t 2] (originalNormalPolynomial (p ∘ Sum.inl) r) - w = 0 ↔ _
    exact sub_eq_zero
  constructor
  · rintro ⟨t,hGc,hRr,h₀,h₁,hEq⟩
    have h := gaussStripInputs_eval p q u w t
    have ht : t 0=Γ u.2 := (hG _).1 (h.1 ▸ hGc)
    have ha₀ : t 1=a 0 := by
      have hh := (hc t 0).1 h₀
      rw [ht] at hh
      exact hh
    have ha₁ : t 2=a 1 := by
      have hh := (hc t 1).1 h₁
      rw [ht] at hh
      exact hh
    have hz := h.2.1 ▸ hRr
    rw [ha₀,ha₁] at hz
    have he := (hR (t 3) (t 4)).1 hz
    have he₀ : t 3=root a 0 := congrFun he 0
    have he₁ : t 4=root a 1 := congrFun he 1
    have hh := (hm t).1 hEq
    rw [he₀,he₁,ha₁] at hh
    exact hh.symm
  · intro h
    let t : Fin 5→ℝ := ![Γ u.2,a 0,a 1,root a 0, root a 1]
    have ht := gaussStripInputs_eval p q u w t
    refine ⟨t,?_,?_,?_,?_,?_⟩
    · rw [ht.1]
      exact (hG _).2 rfl
    · rw [ht.2.1]
      exact (hR _ _).2 (by ext j; fin_cases j <;> rfl)
    · exact (hc t 0).2 rfl
    · exact (hc t 1).2 rfl
    · exact (hm t).2 h.symm

def gaussStripNormalReadout {k : ℕ} (F : CoefficientSpace k)
    (root : OriginalGaussPlane → OriginalGaussPlane) (Γ : ℝ→ℝ) (dir : Fin 4)
    (r : ℕ) (u : ℝ × ℝ) : ℝ :=
  let a := signedGaussStripReadout dir Γ u
  originalNormalPhase F r ![root a 0,root a 1,a 1]

/-- Same-strip finite list preparation from the actual retained root and
the actual retained centerline. No derivative graph is supplied separately. -/
theorem prepared_gauss_widths_from_graphs
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    {k : ℕ} {α β : Type} [Finite α] [Finite β]
    {R : Set ((GaussScalarRootParameters k α ⊕ Fin 4) → ℝ)}
    {G : Set ((β ⊕ Fin 2) → ℝ)}
    (hR : (univ : Set ℝ).Definable Language.ring R) (hG : (univ : Set ℝ).Definable Language.ring G)
    (dir : Fin 4) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (p : GaussScalarRootParameters k α → ℝ) (q : β→ℝ) (Γ : ℝ→ℝ)
      (root : OriginalGaussPlane → OriginalGaussPlane) (B Mx My x0 x1 y0 y1 : ℝ),
      let D := Ioo x0 x1 ×ˢ Ioo y0 y1
      let W := x1-x0
      let L := y1-y0
      let f := fun i : Fin k => gaussStripNormalReadout (p ∘ Sum.inl) root Γ dir (i.val+1)
      let parent := gaussStripNormalReadout (p ∘ Sum.inl) root Γ dir 0
      x0 < x1 → y0 < y1 →
      (∀ x∈Ioo y0 y1, ∀ y, Sum.elim q ![x,y]∈G ↔ y=Γ x) →
      (∀ u∈D, ∀ x y, let a := signedGaussStripReadout dir Γ u
        Sum.elim p ![a 0,a 1,x,y]∈R ↔ ![x,y]=root a) →
      (∀ i, ContDiffOn ℝ ∞ (f i) D) → ContDiffOn ℝ ∞ parent D →
      (∀ i u, u∈D → |f i u|≤B) →
      (∀ u∈D, |derivX parent u|≤Mx ∧ |derivY parent u|≤My) →
      ∃ U : Set (ℝ × ℝ), MeasurableSet U ∧ U ⊆ D ∧
        volume (D \ U) ≤ ENNReal.ofReal ((1/2 : ℝ)*W*L) ∧
        (∀ u∈U, ∀ l (i j : ℕ), i+j≤N → |mixedJet (f l) i j u| *(W^i*L^j)≤C*B) ∧
        (∀ u∈U, ∀ j : ℕ, 0 < j → j≤N+1 → |mixedJet parent 0 j u| *L^j≤C*My*L) ∧
        (∀ u∈U, ∀ i j : ℕ, 0 < i → i+j≤N+1 → |mixedJet parent i j u| *(W^i*L^j)≤C*Mx*W) := by
  let FG := fun i : Fin k => gaussStripScalarGraph R G dir (i.val+1)
  let P := gaussStripScalarGraph R G dir 0
  let J := gaussWidthPositiveJetGraphs (N:=N) FG P
  have hFG (i : Fin k) := gaussStripScalarGraph_definable hR hG dir (i.val+1)
  have hP := gaussStripScalarGraph_definable hR hG dir 0
  obtain ⟨C,hC,hprep⟩ := joint_gauss_strip_widths hDD hCell hHardt hQE N J
    (gaussWidthPositiveJetGraphs_definable FG P hFG hP)
  refine ⟨C,hC,?_⟩
  intro p q Γ root B Mx My x0 x1 y0 y1 D W L f parent hx hy hc hr hf hp hfb hpb
  have hread (r : ℕ) : RealizesOn (gaussStripScalarGraph R G dir r)
      (Sum.elim p q) (gaussStripNormalReadout (p ∘ Sum.inl) root Γ dir r) D := by
    intro u hu w
    exact gaussStripScalarGraph_realize p q Γ root dir u w r (hc u.2 hu.2) (hr u hu)
  have hreal (j : PositiveJetIndex (Fin k ⊕ Fin 2) N) :
      RealizesOn (J j) (Sum.elim p q) (positiveJet (gaussWidthFields f parent) j) D :=
    gaussWidthPositiveJetGraphs_realize (G:=FG) (parent:=P)
      (show IsOpen D from isOpen_Ioo.prod isOpen_Ioo) (fun l => hread (l.val+1)) (hread 0) j
  exact hprep (Sum.elim p q) f parent B Mx My x0 x1 y0 y1 hx hy hf hp hfb hpb hreal

end PaperI.GaussWidths
