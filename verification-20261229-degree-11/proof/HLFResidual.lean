import HLVBranch
import QuarticSlots
import ChartModeLoss

/-! II1592–1632. Restrict the common preparation to the original
indices in the residual region. All counts use the same receiving pieces
and RQ bins, including when the original frame map has repetitions. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.DChart
open scoped Classical
namespace PaperII.LFChart

variable {P δ τ β : ℝ} {T : Parameters 11} {r m a b v : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    {ι ρ : Type}

/-- The fifth singular value is tested at the domain threshold. -/
def envelope (κ K u : ℝ) (S : AugmentedState 11) : Prop :=
  κ ≤ augmentedOrbitSingularValues 11 S 4 ∧ secondary K u S

def residualMode : Mode 11 → Prop
  | .inl _ => False
  | .inr t => t.1 = .Tz ∨ t.1 = .A ∨ t.1 = .Ty

def residualBin (A : Universal F (P^a)) (q : ι → ρ) (x : ι → Input 11)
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
    (q : ι → ρ) (S : ρ → AugmentedState 11) (g : ι → Gp)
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
    (q : ι → ρ) (x : Y → ι → Input 11) (R : Y → ι → Prop) (e : Option ℕ) :
    let H := {l : ρ × Piece F | level l.2 = e ∧ ∃ y j, R y j ∧ residualBin A q (x y) l j}
    H.Finite ∧ (H.ncard : ℝ) ≤ P^c * (1+Real.log P+Real.log d₁⁻¹)^c := by
  intro H
  let V := {l : ρ × Piece F | level l.2 = e ∧
    ∃ z : ρ × Input 11, receiveBin A Prod.fst Prod.snd l z}
  have hs : H ⊆ V := by
    rintro l ⟨he,y,j,_,hj,_⟩
    exact ⟨he,(q j,x y j),hj⟩
  obtain ⟨hf,hh⟩ := hcnt.scale (ι:=ρ × Input 11) Prod.fst Prod.snd e
  exact ⟨hf.subset hs,(Nat.cast_le.mpr (Set.ncard_le_ncard hs hf)).trans hh⟩

#print axioms original_grouping
#print axioms residual_count
#print axioms residual_scale
end PaperII.LFChart
end

/-! II1592–1632. Exact decomposition of the original RQ event on a
specified dyadic level and a direct estimate at short lengths. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.LVChart (rqPart)
open RegularIntervalPreparation PaperI.FollowLabel
open scoped Classical
namespace PaperII.LFChart
variable {κ ρ : Type} {P δ τ β : ℝ} {T : Parameters 11} {r m a b v : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

def chartPart (A : Universal F (P^a)) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop)
    (j : κ) (e : ℕ) (w : RegularClockComponent) : Set (CoefficientSpace 11) :=
  rqPart A q ℓ g S (fun Y i => sub Y i ∧ ∃ z : Five 11, z.1 = w ∧
    input (FollowLabel.diagonalState (ℓ (q i)) Y) (g i) ∈ A.E (.inr z)) j e

theorem short_event (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ) (e d : ℕ)
    (hP : 2 ≤ P) (hh : (2:ℝ)^e ≤ P^d) :
    coefficientMeasure 11 (rqPart A q ℓ g S sub j e) ≤
      ENNReal.ofReal (P^((a+1)*dimension 11 + d*1139) * ((2:ℝ)^e)^(-(1139:ℝ))) := by
  have hsub : rqPart A q ℓ g S sub j e ⊆ Fixed A (ℓ (q j)) (g j) (some e) := by
    rintro _ ⟨Y,hY,rfl⟩
    have hm := hY.2.2
    rw [FollowLabel.phase_eq] at hm
    exact hm
  refine (MeasureTheory.measure_mono hsub).trans
    ((fixed A _ _ _).2.2.trans ((SharpUnion.bounded hP A (g j) _).trans ?_))
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg (by positivity),show (1139:ℝ) = ((1139:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),pow_add,pow_mul P d]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (by positivity)

#print axioms short_event
end PaperII.LFChart
end

/-! The full mode has level none. Thus the four regular chart events
already cover every specified level some e. The regular d contribution
can be added to a bound on Tz without changing the assignment. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.LVChart (rqPart)
open MeasureTheory
namespace PaperII.LFChart

theorem split_positive_level {κ ρ : Type} {P δ : ℝ} {T : Parameters 11}
    {r a : ℕ} {F : Charts T r a P δ} (A : Universal F (P^a))
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ) (e : ℕ) :
    let V := chartPart A q ℓ g S sub j e
    rqPart A q ℓ g S sub j e = V .D ∪ V .Tz ∪ V .A ∪ V .Ty := by
  intro V
  have hs (w) : V w ⊆ rqPart A q ℓ g S sub j e := by
    rintro _ ⟨Y,⟨hy,⟨hsub,_⟩,hph⟩,rfl⟩
    exact ⟨Y,⟨hy,hsub,hph⟩,rfl⟩
  refine Set.Subset.antisymm ?_ (Set.union_subset
    (Set.union_subset (Set.union_subset (hs _) (hs _)) (hs _)) (hs _))
  rintro _ ⟨Y,⟨hy,hsub,hph⟩,rfl⟩
  have hkeep := hph
  obtain ⟨⟨_,t,l⟩,⟨_,hx⟩,hl⟩ := hph
  cases t with
  | inl _ => contradiction
  | inr z =>
    have hv : FollowLabel.representative (ℓ (q j)) (g j) Y ∈ V z.1 :=
      ⟨Y,⟨hy,⟨hsub,z,rfl,A.valid_mode _ l _ hx⟩,hkeep⟩,rfl⟩
    cases hz : z.1 with
    | D => exact Or.inl (Or.inl (Or.inl (hz ▸ hv)))
    | Tz => exact Or.inl (Or.inl (Or.inr (hz ▸ hv)))
    | A => exact Or.inl (Or.inr (hz ▸ hv))
    | Ty => exact Or.inr (hz ▸ hv)


#print axioms split_positive_level
end PaperII.LFChart
end
