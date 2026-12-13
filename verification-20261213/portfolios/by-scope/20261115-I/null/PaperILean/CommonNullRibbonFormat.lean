import PaperILean.CommonNullActualSlotReadout

/-! A fixed algebraic format for the literal physical ribbon, with the
endpoints and width read as parameters of the original midpoint graph. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MvPolynomial
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

private def exactRibbonFamily {α : Type} (M : Set ((α ⊕ Fin 2) → ℝ)) :
    Set (((α ⊕ Fin 3) ⊕ Fin 2) → ℝ) :=
  {q | ∃ m : Unit → ℝ,
    Sum.elim (q ∘ Sum.inl ∘ Sum.inl) ![q (Sum.inr 1),m ()] ∈ M ∧
    q (.inl (.inr 0))<q (.inr 1) ∧ q (.inr 1)<q (.inl (.inr 1)) ∧
    -q (.inl (.inr 2))<q (.inr 0)-m () ∧ q (.inr 0)-m ()<q (.inl (.inr 2))}

private theorem exactRibbonFamily_definable {α : Type} [Finite α]
    {M : Set ((α ⊕ Fin 2) → ℝ)} (hM : RD M) : RD (exactRibbonFamily M) := by
  let β := ((α ⊕ Fin 3) ⊕ Fin 2) ⊕ Unit
  let a : β := .inl (.inl (.inr 0))
  let b : β := .inl (.inl (.inr 1))
  let w : β := .inl (.inl (.inr 2))
  let y : β := .inl (.inr 0)
  let z : β := .inl (.inr 1)
  let m : β := .inr ()
  let e : α ⊕ Fin 2 → β := Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) ![z,m]
  let inequalities : Set (β → ℝ) :=
    {q | q ∘ e ∈ M} ∩
      (({q | 0≤eval q (X a-X z)})ᶜ ∩
      (({q | 0≤eval q (X z-X b)})ᶜ ∩
      (({q | 0≤eval q (-X w-(X y-X m))})ᶜ ∩
       ({q | 0≤eval q ((X y-X m)-X w)})ᶜ)))
  have h : RD inequalities := by
    exact (hM.preimage_comp e).inter ((realPolynomial_nonneg_definable _).compl.inter
      ((realPolynomial_nonneg_definable _).compl.inter ((realPolynomial_nonneg_definable _).compl.inter
        (realPolynomial_nonneg_definable _).compl)))
  convert realDefinable_exists h using 1
  ext q
  apply exists_congr
  intro u
  have hE : Sum.elim q u ∘ e = Sum.elim (q ∘ Sum.inl ∘ Sum.inl) ![q (Sum.inr 1),u ()] := by
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  simp only [Set.mem_setOf_eq,inequalities,mem_inter_iff,mem_compl_iff,hE,map_sub,map_neg,eval_X,a,b,w,y,z,m,
    Sum.elim_inl,Sum.elim_inr,not_le,sub_neg]
  change _ ↔ (Sum.elim q u ∘ e ∈ M ∧
    ¬ 0≤q (.inl (.inr 0))-q (.inr 1) ∧ ¬ 0≤q (.inr 1)-q (.inl (.inr 1)) ∧
    ¬ 0≤-q (.inl (.inr 2))-(q (.inr 0)-u ()) ∧ ¬ 0≤q (.inr 0)-u ()-q (.inl (.inr 2)))
  simp only [hE,not_le,sub_lt_zero]

/-- Uniform sign bounds just for the original physical region. The
semialgebraic parameters may be specialized after the band has been cut. -/
theorem original_ribbon_sign_budget (hQE : PublishedRealSemialgebraicity)
    {α : Type} [Finite α] {M : Set ((α ⊕ Fin 2) → ℝ)} (hM : RD M) :
    ∃ s D : ℕ, ∀ (p : α → ℝ) (a b w : ℝ) (Γ : ℝ → ℝ),
      (∀ z∈Ioo a b,∀ m,Sum.elim p ![z,m]∈M ↔ m=Γ z) →
      ∃ Sg : Finset (MvPolynomial (Fin 2) ℝ),
        Sg.card≤s ∧ (∀ q∈Sg,q.totalDegree≤D) ∧
        PolynomialSignDetermined Sg {q : Fin 2 → ℝ | (q 0,q 1)∈ribbon Γ a b w} := by
  classical
  obtain ⟨Sg,hSg⟩ := hQE.finite_sign_description _ (exactRibbonFamily_definable hM)
  let D := Sg.sup MvPolynomial.totalDegree
  refine ⟨Sg.card,D,?_⟩
  intro p a b w Γ hΓ
  have hProj : projectionFiber (exactRibbonFamily M) (Sum.elim p ![a,b,w]) =
      {q : Fin 2 → ℝ | (q 0,q 1)∈ribbon Γ a b w} := by
    ext q
    change (∃ m : Unit → ℝ,Sum.elim p ![q 1,m ()]∈M ∧
      a<q 1 ∧ q 1<b ∧ -w<q 0-m () ∧ q 0-m ()<w) ↔ (q 0,q 1)∈ribbon Γ a b w
    constructor
    · rintro ⟨m,hM,hlo,hhi,hL,hR⟩
      have h := (hΓ (q 1) ⟨hlo,hhi⟩ (m ())).mp hM
      exact ⟨(q 1,q 0-m ()),⟨⟨hlo,hhi⟩,⟨hL,hR⟩⟩,Prod.ext (by simp [ModerateCorridor.point,h]) rfl⟩
    · rintro ⟨x,hx,he⟩
      have hz := congrArg Prod.snd he
      have hy := congrArg Prod.fst he
      change x.1=q 1 at hz
      change Γ x.1+x.2=q 0 at hy
      have hZ : q 1∈Ioo a b := hz ▸ hx.1
      refine ⟨fun _ => Γ (q 1),(hΓ _ hZ _).mpr rfl,hZ.1,hZ.2,?_,?_⟩
      · rw [← hz,← hy]
        linarith [hx.2.1]
      · rw [← hz,← hy]
        linarith [hx.2.2]
  rw [← hProj]
  exact projectionFiber_has_bounded_sign_format (Sum.elim p ![a,b,w]) Sg _ Sg.card D le_rfl
    (fun _ h => Finset.le_sup h) hSg

end

end PaperI.CommonNullAssignment
