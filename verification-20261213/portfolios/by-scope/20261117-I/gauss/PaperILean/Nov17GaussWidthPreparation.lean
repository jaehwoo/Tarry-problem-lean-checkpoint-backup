import PaperILean.PreparationWhole
import PaperILean.GoodStripJetGraphs

/-! The first two parent derivatives belong to the same finite preparation
list as the positive order normal scalars. The parent constant is omitted. -/

noncomputable section
open Set MeasureTheory FirstOrder
open scoped ENNReal ContDiff
namespace PaperI.GaussWidths
open Preparation
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The actual strip coordinates here put the short coordinate first. -/
def gaussWidthFields {ι : Type} (f : ι → ℝ × ℝ → ℝ) (parent : ℝ × ℝ → ℝ) :
    ι ⊕ Fin 2 → ℝ × ℝ → ℝ :=
  Sum.elim f (fun a => ![derivX parent, derivY parent] a)

private theorem mixedJet_first (f : ℝ × ℝ → ℝ) (i j : ℕ) :
    mixedJet f (i+1) j = mixedJet (derivX f) i j := by
  unfold mixedJet horizontalJet
  rw [Function.iterate_succ_apply]

private theorem mixedJet_second_only (f : ℝ × ℝ → ℝ) (j : ℕ) :
    mixedJet f 0 (j+1) = mixedJet (derivY f) 0 j := by
  unfold mixedJet horizontalJet
  rw [Function.iterate_zero_apply, Function.iterate_zero_apply, Function.iterate_succ_apply]

theorem joint_gauss_strip_widths
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    {α ι : Type} [Finite α] [Fintype ι] (N : ℕ)
    (J : PositiveJetIndex (ι ⊕ Fin 2) N → Set ((α ⊕ Fin 3) → ℝ))
    (hJ : ∀ q, (univ : Set ℝ).Definable Language.ring (J q)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : α → ℝ) (f : ι → ℝ × ℝ → ℝ)
      (parent : ℝ × ℝ → ℝ) (B Mx My x0 x1 y0 y1 : ℝ),
      let D := Ioo x0 x1 ×ˢ Ioo y0 y1
      let W := x1-x0
      let L := y1-y0
      x0 < x1 → y0 < y1 →
      (∀ i, ContDiffOn ℝ ∞ (f i) D) → ContDiffOn ℝ ∞ parent D →
      (∀ i q, q∈D → |f i q|≤B) →
      (∀ q∈D, |derivX parent q|≤Mx ∧ |derivY parent q|≤My) →
      (∀ j, ∀ q∈D, ∀ z : ℝ,
        Sum.elim p ![q.1,q.2,z] ∈ J j ↔ z=positiveJet (gaussWidthFields f parent) j q) →
      ∃ G : Set (ℝ × ℝ), MeasurableSet G ∧ G ⊆ D ∧
        volume (D \ G) ≤ ENNReal.ofReal ((1/2 : ℝ)*W*L) ∧
        (∀ q∈G, ∀ l (i j : ℕ), i + j ≤ N → |mixedJet (f l) i j q| *(W^i*L^j)≤C*B) ∧
        (∀ q∈G, ∀ j : ℕ, 0 < j → j ≤ N + 1 → |mixedJet parent 0 j q| *L^j≤C*My*L) ∧
        (∀ q∈G, ∀ i j : ℕ, 0 < i → i + j ≤ N + 1 → |mixedJet parent i j q| *(W^i*L^j)≤C*Mx*W) := by
  obtain ⟨C,hC,hprep⟩ := preparation_rectangle_fixed_format hDD hCell hHardt hQE N
    (1/2 : ℝ) (by norm_num) J hJ
  refine ⟨C,hC,?_⟩
  intro p f parent B Mx My x0 x1 y0 y1 D W L hx hy hf hp hB hM hrep
  have hd : IsOpen D := isOpen_Ioo.prod isOpen_Ioo
  let A : ι ⊕ Fin 2 → ℝ := Sum.elim (fun _ => B) (fun a => ![Mx,My] a)
  obtain ⟨G,hG,hsub,hbad,hjet⟩ := hprep p (gaussWidthFields f parent) A x0 x1 y0 y1 hx hy
    (by
      rintro (l|l)
      · exact hf l
      · fin_cases l
        · exact contDiffOn_derivX hd hp
        · exact contDiffOn_derivY hd hp)
    (by
      rintro (l|l) q hq
      · exact hB l q hq
      · fin_cases l
        · exact (hM q hq).1
        · exact (hM q hq).2) hrep
  have hW : 0<W := sub_pos.mpr hx
  have hL : 0<L := sub_pos.mpr hy
  refine ⟨G,hG,hsub,hbad,?_,?_,?_⟩
  · intro q hq l i j hij
    exact (le_div_iff₀ (by positivity : 0<W^i*L^j)).mp (hjet q hq (.inl l) i j hij)
  · intro q hq j hj hjN
    obtain ⟨j,rfl⟩ : ∃ a, j=a+1 := ⟨j-1,by omega⟩
    have hb : |mixedJet (derivY parent) 0 j q| *L^j≤C*My := by
      have hr := (le_div_iff₀ (by positivity : 0<W^(0:ℕ)*L^j)).mp
        (hjet q hq (.inr (1 : Fin 2)) 0 j (by omega))
      simpa only [gaussWidthFields, A,Sum.elim_inr,Matrix.cons_val_one,pow_zero,one_mul] using hr
    rw [mixedJet_second_only,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb hL.le
  · intro q hq i j hi hjN
    obtain ⟨i,rfl⟩ : ∃ a, i=a+1 := ⟨i-1,by omega⟩
    have hb : |mixedJet (derivX parent) i j q| *(W^i*L^j)≤C*Mx :=
      (le_div_iff₀ (by positivity : 0<W^i*L^j)).mp
        (hjet q hq (.inr (0 : Fin 2)) i j (by omega))
    rw [mixedJet_first,pow_succ]
    have he : |mixedJet (derivX parent) i j q| *(W^i*W*L^j) =
        (|mixedJet (derivX parent) i j q| *(W^i*L^j))*W := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hb hW.le

open GoodStrips

/-- From the actual scalar graphs on the same rectangle, form the roster
without introducing independent graphs for the parent's derivatives. -/
def gaussWidthFieldGraphs {α ι : Type} (G : ι → Set ((α ⊕ Fin 3) → ℝ))
    (parent : Set ((α ⊕ Fin 3) → ℝ)) : ι ⊕ Fin 2 → Set ((α ⊕ Fin 3) → ℝ) :=
  Sum.elim G (fun a => ![partialGraph true parent,partialGraph false parent] a)

def gaussWidthPositiveJetGraphs {α ι : Type} {N : ℕ} (G : ι → Set ((α ⊕ Fin 3) → ℝ))
    (parent : Set ((α ⊕ Fin 3) → ℝ)) (q : PositiveJetIndex (ι ⊕ Fin 2) N) :
    Set ((α ⊕ Fin 3) → ℝ) :=
  mixedJetGraph (gaussWidthFieldGraphs G parent q.val.1) q.val.2.1.val q.val.2.2.val

theorem gaussWidthPositiveJetGraphs_definable {α ι : Type} {N : ℕ} [Finite α]
    (G : ι → Set ((α ⊕ Fin 3) → ℝ)) (parent : Set ((α ⊕ Fin 3) → ℝ))
    (hG : ∀ i, (univ : Set ℝ).Definable Language.ring (G i))
    (hP : (univ : Set ℝ).Definable Language.ring parent)
    (q : PositiveJetIndex (ι ⊕ Fin 2) N) :
    (univ : Set ℝ).Definable Language.ring (gaussWidthPositiveJetGraphs G parent q) := by
  apply mixedJetGraph_definable
  rcases q.val.1 with l | l
  · exact hG l
  · fin_cases l
    · exact partialGraph_definable true hP
    · exact partialGraph_definable false hP

theorem gaussWidthPositiveJetGraphs_realize {α ι : Type} {N : ℕ}
    {G : ι → Set ((α ⊕ Fin 3) → ℝ)} {parent : Set ((α ⊕ Fin 3) → ℝ)} {p : α → ℝ}
    {f : ι → ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {R : Set (ℝ × ℝ)}
    (hR : IsOpen R) (hG : ∀ i, RealizesOn (G i) p (f i) R) (hP : RealizesOn parent p φ R)
    (q : PositiveJetIndex (ι ⊕ Fin 2) N) :
    RealizesOn (gaussWidthPositiveJetGraphs G parent q) p (positiveJet (gaussWidthFields f φ) q) R := by
  apply mixedJetGraph_realizesOn hR
  rcases q.val.1 with l | l
  · exact hG l
  · fin_cases l
    · exact partialGraph_realizesOn hR hP true
    · exact partialGraph_realizesOn hR hP false

end PaperI.GaussWidths
