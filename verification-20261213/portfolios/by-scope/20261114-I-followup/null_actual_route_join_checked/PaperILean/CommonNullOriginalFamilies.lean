import PaperILean.CommonNullSlotProvenance
import PaperILean.CommonNullPhysicalReadout

/-! The fixed RQ scale-box specialization, the original actual cell fibers,
and their canonical base heights in the graph order used by I1045. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory MvPolynomial
open PaperI.BoundedCharacteristic PaperI.CorridorBands
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem scale_box_certificate_slot_provenance
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions) {α : Type} [Fintype α]
    (A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)) (hA : HasPolynomialSignDescription A)
    (d : (α → ℝ) → Plane → ℝ) (hD : HasPolynomialSignDescription (fieldGraph d))
    (C₀ k : ℝ) (hC₀ : 0≤C₀) :
    ∃ V : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (P τ c CP T : ℝ),
      1≤P → 1≤τ → 0<c → c≤1/4 → 2≤CP → 2≤T → c⁻¹+CP≤P^k →
      ∃ B : CertificateBandTemplate (α ⊕ Unit), Nonempty (BandedSlotProvenance (scaleBoxFamily A) B V) ∧
        (B.count : ℝ)≤K*(P*(1+Real.log T))^2 ∧
        ∀ (p : α → ℝ) (U : ℝ) (E : Set Plane), 0≤U →
          (∀ q∈CorridorBands.planeFiber A p,|q.1|≤T ∧ |q.2|≤T) →
          closure (CorridorBands.planeFiber A p)⊆E → ContinuousOn (d p) E →
          (∀ q∈closure (CorridorBands.planeFiber A p),|d p q|≤T) →
          (∀ q∈CorridorBands.planeFiber A p,∃ u : ℝ,HasDerivAt (fun t => d p (t,q.2)) u q.1 ∧ |u|≤U) →
          CertificateBandCertification B (Sum.elim p (fun _ => T))
            (CorridorBands.planeFiber A p) E (d p) (widthCutoff P τ C₀) c CP τ T U := by
  obtain ⟨V,K,hK,h⟩ := published_uniform_certificate_slot_provenance hCell hHardt hQE hNash
    (scaleBoxFamily A) (hQE.finite_sign_description _ (scaleBoxFamily_definable (hasPolynomialSignDescription_definable hA)))
    (enlargeField d) (enlargeFieldGraph_definable (hasPolynomialSignDescription_definable hD))
    (scaleBoxFamily_bounded A) C₀ k hC₀
  refine ⟨V,K,hK,?_⟩
  intro P τ c CP T hP hτ hc hc₁ hCP hT hk
  obtain ⟨B,hBprov,hBbound,hPart⟩ := h P τ c CP T hP hτ hc hc₁ hCP hT hk
  refine ⟨B,hBprov,hBbound,?_⟩
  intro p U E hU hxy hClosure hCont hD0 hDeriv
  have he := scaleBoxFamily_realize A p T hxy
  have hfield : enlargeField d (Sum.elim p (fun _ : Unit => T)) = d p := rfl
  have hp := hPart (Sum.elim p (fun _ : Unit => T)) U E hU
  rw [he,hfield] at hp
  exact hp hxy hClosure hCont hD0 hDeriv

def capOrderedCell {α : Type} (C : ModerateCorridor.SideGraph α) : Set ((α ⊕ Fin 2) → ℝ) :=
  {q | q ∘ Sum.elim (Sum.elim Sum.inl (fun _ => Sum.inr 1)) (fun _ => Sum.inr 0)∈C}

theorem capOrderedCell_definable {α : Type} {C : ModerateCorridor.SideGraph α} (hC : RD C) :
    RD (capOrderedCell C) := hC.preimage_comp _

theorem capOrderedCell_fiber {α : Type} (C : ModerateCorridor.SideGraph α) (p : α → ℝ) :
    ShortProjectionCaps.planeFiber (capOrderedCell C) p = CorridorBands.planeFiber C p := by
  ext q
  have he : Sum.elim p (ShortProjectionCaps.planarCoordinates q) ∘
      Sum.elim (Sum.elim Sum.inl (fun _ : Unit => Sum.inr 1)) (fun _ : Unit => Sum.inr 0) =
      Sum.elim (Sum.elim p (fun _ : Unit => q.2)) (fun _ : Unit => q.1) := by
    funext i
    rcases i with (i | i) | i <;> rfl
  change _ ∘ _ ∈ C ↔ _
  rw [he]
  rfl

def actualBandFamily {α : Type} (B : CertificateBandTemplate (α ⊕ Unit)) (T : ℝ) (j : Fin B.count) :
    ModerateCorridor.SideGraph α :=
  {q | (fun i => eval q (Sum.elim (Sum.elim
      (Sum.elim (Sum.elim (fun x => X (Sum.inl (Sum.inl x))) (fun _ => C T))
        (fun k => C (B.thresholds j k))) (fun _ => X (Sum.inl (Sum.inr ()))))
      (fun _ => X (Sum.inr ())) i)) ∈ B.joint j}

theorem actualBandFamily_definable {α : Type} [Finite α] (B : CertificateBandTemplate (α ⊕ Unit))
    (T : ℝ) (j : Fin B.count) : RD (actualBandFamily B T j) :=
  definable_polynomial_pullback (B.joint_definable j) _

theorem actualBandFamily_fiber {α : Type} (B : CertificateBandTemplate (α ⊕ Unit))
    (T : ℝ) (j : Fin B.count) (p : α → ℝ) :
    CorridorBands.planeFiber (actualBandFamily B T j) p =
      B.toJointBandTemplate.piece (Sum.elim p (fun _ => T)) j := by
  ext q
  change _ ∈ B.joint j ↔ _
  have he : (fun i => eval (Sum.elim (Sum.elim p (fun _ : Unit => q.2)) (fun _ : Unit => q.1))
      (Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun x => X (Sum.inl (Sum.inl x))) (fun _ => C T))
        (fun k => C (B.thresholds j k))) (fun _ => X (Sum.inl (Sum.inr ()))))
        (fun _ => X (Sum.inr ())) i)) =
      Sum.elim (Sum.elim (Sum.elim (Sum.elim p (fun _ : Unit => T)) (B.thresholds j))
        (fun _ : Unit => q.2)) (fun _ : Unit => q.1) := by
    funext i
    rcases i with ((((i | i) | i) | i) | i) <;> simp
  rw [he]
  rfl

def shortHeightPairs {α : Type} (C : ModerateCorridor.SideGraph α) (τ : ℝ) : Set ((α ⊕ Fin 2) → ℝ) :=
  {q | let p := q ∘ Sum.inl
    Sum.elim p (fun _ => q (Sum.inr 0))∈verticalGraph C false ∧
    Sum.elim p (fun _ => q (Sum.inr 1))∈verticalGraph C true ∧ q (Sum.inr 1)-q (Sum.inr 0)<τ}

theorem shortHeightPairs_definable {α : Type} [Finite α] {Q : ModerateCorridor.SideGraph α}
    (hQ : RD Q) (τ : ℝ) : RD (shortHeightPairs Q τ) := by
  let e (i : Fin 2) : α ⊕ Unit → α ⊕ Fin 2 := Sum.elim Sum.inl (fun _ => Sum.inr i)
  have h (i : Fin 2) (q : (α ⊕ Fin 2) → ℝ) :
      q ∘ e i = Sum.elim (q ∘ Sum.inl) (fun _ : Unit => q (Sum.inr i)) := by
    funext j
    cases j <;> rfl
  convert ((verticalGraph_definable hQ false).preimage_comp (e 0)).inter
    (((verticalGraph_definable hQ true).preimage_comp (e 1)).inter
      (realPolynomial_lt_definable (X (Sum.inr 1)-X (Sum.inr 0)) (C τ))) using 1
  ext q
  simp only [shortHeightPairs,mem_setOf_eq,mem_inter_iff,mem_preimage,h,map_sub,eval_X,eval_C]

def shortHeightDomain {α : Type} (C : ModerateCorridor.SideGraph α) (τ : ℝ) : Set (α → ℝ) :=
  {p | ∃ z : Fin 2 → ℝ, Sum.elim p z∈shortHeightPairs C τ}

theorem shortHeightDomain_definable {α : Type} [Finite α] {C : ModerateCorridor.SideGraph α}
    (hC : RD C) (τ : ℝ) : RD (shortHeightDomain C τ) :=
  realDefinable_exists (shortHeightPairs_definable hC τ)

def actualShortFamily {α : Type} (C : ModerateCorridor.SideGraph α) (τ : ℝ) : Set ((α ⊕ Fin 2) → ℝ) :=
  capOrderedCell C ∩ {q | (q ∘ Sum.inl)∈shortHeightDomain C τ}

theorem actualShortFamily_definable {α : Type} [Finite α] {C : ModerateCorridor.SideGraph α}
    (hC : RD C) (τ : ℝ) : RD (actualShortFamily C τ) :=
  (capOrderedCell_definable hC).inter ((shortHeightDomain_definable hC τ).preimage_comp Sum.inl)

theorem actualShortFamily_fiber {α : Type} {C : ModerateCorridor.SideGraph α} {p : α → ℝ} {τ a b : ℝ}
    (he : closure (ShortProjectionCaps.heights (CorridorBands.planeFiber C p))=Icc a b) (hab : a≤b) :
    ShortProjectionCaps.planeFiber (actualShortFamily C τ) p =
      if b-a<τ then CorridorBands.planeFiber C p else ∅ := by
  have hh : p∈shortHeightDomain C τ ↔ b-a<τ := by
    change (∃ z : Fin 2 → ℝ, Sum.elim p z∈shortHeightPairs C τ) ↔ _
    have h (z : Fin 2 → ℝ) : Sum.elim p z ∈ shortHeightPairs C τ ↔ z 0=a ∧ z 1=b ∧ z 1-z 0<τ := by
      change (Sum.elim p (fun _ => z 0)∈verticalGraph C false ∧
        Sum.elim p (fun _ => z 1)∈verticalGraph C true ∧ z 1-z 0<τ) ↔ _
      rw [actual_cell_vertical_readout he hab false,actual_cell_vertical_readout he hab true]
      rfl
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨h₁,h₂,h₃⟩ := (h z).mp hz
      simpa only [h₁,h₂] using h₃
    · intro H
      exact ⟨![a,b],(h _).mpr ⟨rfl,rfl,H⟩⟩
  ext q
  change _ ∈ capOrderedCell C ∧ p∈shortHeightDomain C τ ↔ _
  have hx := congrArg (q ∈ ·) (capOrderedCell_fiber C p)
  change (_ ∈ capOrderedCell C) = _ at hx
  rw [hx,hh]
  by_cases h : b-a<τ <;> simp [h]

end

end PaperI.CommonNullAssignment
