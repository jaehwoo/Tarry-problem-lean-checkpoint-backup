import SXVActualCover
import QuarticSlots

/-! II1292, II1407. Restrict the common preparation to the original
indices in the residual region. All counts use the same receiving pieces
and RQ bins, including when the original frame map has repetitions. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.DChart
open scoped Classical
namespace PaperII.SFChart

variable {P δ τ β : ℝ} {T : Parameters 6} {r m a b v : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    {ι ρ : Type}

/-- The fifth singular value is tested at the domain threshold. -/
def envelope (κ K u : ℝ) (S : AugmentedState 6) : Prop :=
  κ ≤ augmentedOrbitSingularValues 6 S 4 ∧ secondary K u S

def residualMode : Mode 6 → Prop
  | .inl _ => False
  | .inr t => t.1 = .Tz ∨ t.1 = .A ∨ t.1 = .Ty

def residualBin (A : Universal F (P^a)) (q : ι → ρ) (x : ι → Input 6)
    (l : ρ × Piece F) (j : ι) : Prop :=
  receiveBin A q x l j ∧ residualMode l.2.1

theorem original_grouping {Γ : Type} (J : Finset ι) (R : Γ → ι → Prop)
    (hc : ∀ j ∈ J, ∃! l, R l j) :
    ∃ L : Finset Γ, (∀ l, l ∈ L ↔ ∃ j ∈ J, R l j) ∧
      ∀ {M : Type} [AddCommMonoid M] (W : ι → M),
        ∑ j ∈ J, W j = ∑ l ∈ L, ∑ j ∈ J.filter (R l), W j := by
  let p := fun j : ↥J => (hc j j.property).exists.choose
  have hp (j : ↥J) : R (p j) j := (hc j j.property).exists.choose_spec
  have hi (j : ↥J) : p j ∈ J.attach.image p :=
    Finset.mem_image_of_mem p (Finset.mem_attach _ j)
  refine ⟨J.attach.image p,?_,?_⟩
  · intro l
    constructor
    · intro hl
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
      exact ⟨j,j.property,hp j⟩
    · rintro ⟨j,hj,hl⟩
      rw [(hc j hj).unique hl (hp ⟨j,hj⟩)]
      exact hi _
  · intro M _ W
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.sum_eq_single_of_mem (p ⟨j,hj⟩) (hi _)]
    · exact (if_pos (hp ⟨j,hj⟩)).symm
    · intro l _ hne
      exact if_neg fun hl => hne ((hc j hj).unique hl (hp ⟨j,hj⟩))

variable {d₁ Λ : ℝ} {n c : ℕ}

/-- Count before passing to any image of the label set. -/
theorem residual_count (hcnt : BinCounts (ρ:=ρ) A P d₁ 24 n c)
    (q : ι → ρ) (S : ρ → AugmentedState 6) (g : ι → Gp)
    (J : Finset ι) (hΛ : 0 ≤ Λ) (hp : BinPacking q g J Λ 24)
    (I : Finset ι) (hs : I ⊆ J) (l : ρ × Piece F) :
    let x := fun j => input (S (q j)) (g j)
    ((I.filter (residualBin A q x l)).card : ℝ) ≤
      P^n * Λ * GlobalChart.length l.2 := by
  intro x
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    (hcnt.count q S g J Λ hΛ hp l)
  intro j hj
  obtain ⟨hj,hh,_⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hs hj,hh⟩

/-- One scale roster suffices simultaneously for all coefficient values.
Instantiate the uniform scale count on the entire bin-input product. -/
theorem residual_scale {Y : Type} (hcnt : BinCounts (ρ:=ρ) A P d₁ 24 n c)
    (q : ι → ρ) (x : Y → ι → Input 6) (R : Y → ι → Prop) (e : Option ℕ) :
    let H := {l : ρ × Piece F | level l.2 = e ∧ ∃ y j, R y j ∧ residualBin A q (x y) l j}
    H.Finite ∧ (H.ncard : ℝ) ≤ P^c * (1+Real.log P+Real.log d₁⁻¹)^c := by
  intro H
  let V := {l : ρ × Piece F | level l.2 = e ∧
    ∃ z : ρ × Input 6, receiveBin A Prod.fst Prod.snd l z}
  have hs : H ⊆ V := by
    rintro l ⟨he,y,j,_,hj,_⟩
    exact ⟨he,(q j,x y j),hj⟩
  obtain ⟨hf,hh⟩ := hcnt.scale (ι:=ρ × Input 6) Prod.fst Prod.snd e
  exact ⟨hf.subset hs,(Nat.cast_le.mpr (Set.ncard_le_ncard hs hf)).trans hh⟩

#print axioms original_grouping
#print axioms residual_count
#print axioms residual_scale
end PaperII.SFChart
