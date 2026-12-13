import PaperILean.CommonNullOriginalFamilies

/-! The phasewise tags of the actual cells extend from their natural
domains by a fixed empty-cell default. Only flux uses integration. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem measurable_height_pair_for_actual_cell
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    {α : Type} [Fintype α] {G : ModerateCorridor.SideGraph α} (hG : RD G)
    (hBound : ∀ p,∃ R,∀ q∈CorridorBands.planeFiber G p,|q.2|≤R) :
    let Z := ShortProjectionCaps.heights ∘ CorridorBands.planeFiber G
    ∃ lo hi : (α → ℝ) → ℝ, Measurable lo ∧ Measurable hi ∧
      ∀ p,(Z p).Nonempty → lo p=sInf (Z p) ∧ hi p=sSup (Z p) := by
  dsimp only
  let H := capOrderedCell G
  have hH : HasPolynomialSignDescription H := hQE.finite_sign_description _ (capOrderedCell_definable hG)
  let D := projectionDomain H
  have hD : MeasurableSet D := by
    simpa only [← BorelSpace.measurable_eq] using hasPolynomialSignDescription_borel
      (published_real_projection_has_sign_description hQE (hasPolynomialSignDescription_definable hH))
  obtain ⟨g,hg,hmem,hdense⟩ := ShortProjectionCaps.exists_borel_dense_corridor_points hQE hHardt H hH
  let Q (p : D) := ShortProjectionCaps.planeFiber H p.val
  have hY (p : D) : ∃ M,∀ q∈Q p,|q.2|≤M := by
    have he := capOrderedCell_fiber G p.val
    change ShortProjectionCaps.planeFiber H p.val=CorridorBands.planeFiber G p.val at he
    simpa only [Q,he] using hBound p.val
  obtain ⟨hLo,hHi⟩ := ShortProjectionCaps.endpoints_measurable Q (fun _ q => q.2)
    (fun _ => continuous_snd.continuousOn) g hmem hdense (fun n => measurable_snd.comp (hg n))
    (fun p => (ShortProjectionCaps.bounded_heights (hY p).choose_spec).1)
    (fun p => (ShortProjectionCaps.bounded_heights (hY p).choose_spec).2)
  let u := fun p : D => sInf (ShortProjectionCaps.heights (Q p))
  let v := fun p : D => sSup (ShortProjectionCaps.heights (Q p))
  let lo := Function.extend Subtype.val u (fun _ => 0)
  let hi := Function.extend Subtype.val v (fun _ => 0)
  refine ⟨lo,hi,(MeasurableEmbedding.subtype_coe hD).measurable_extend hLo measurable_const,
    (MeasurableEmbedding.subtype_coe hD).measurable_extend hHi measurable_const,?_⟩
  intro p hp
  obtain ⟨_,⟨q,hq,rfl⟩⟩ := hp
  have hD' : p∈D := by
    refine ⟨ShortProjectionCaps.planarCoordinates q,?_⟩
    change q∈ShortProjectionCaps.planeFiber H p
    rwa [capOrderedCell_fiber]
  let t : D := ⟨p,hD'⟩
  have h₀ : lo p=u t := Subtype.val_injective.extend_apply _ _ t
  have h₁ : hi p=v t := Subtype.val_injective.extend_apply _ _ t
  exact ⟨h₀.trans (by dsimp [u,Q,t,H]; rw [capOrderedCell_fiber]),
    h₁.trans (by dsimp [v,Q,t,H]; rw [capOrderedCell_fiber])⟩

/-- Lift the one measurable I1045 cap tag to all coefficients. The extension
agrees with the cap for each original label satisfying that phase's cell rule. -/
theorem extend_actual_cap_tag
    (hQE : PublishedRealSemialgebraicity) {α ι : Type} [Fintype α] [DecidableEq ι]
    {P m τ Λ : ℝ} {K k Cf H sOut DOut N : ℕ}
    {E G : Set ((α ⊕ Fin 2) → ℝ)} (hG : RD G)
    {d v : (α → ℝ) → Plane → ℝ} {keep : (α → ℝ) → Plane → Prop}
    {labels : projectionDomain G → Finset ι}
    {rep : projectionDomain G → ι → Plane}
    (C : ShortProjectionCaps.CorridorCapAssignment P m τ Λ K k Cf H sOut DOut N E G d v keep labels rep) :
    ∃ F : projectionDomain G → Plane → ℝ → ℝ,
      (∀ p, ShortProjectionCaps.PhaseCap P m τ Λ K k Cf H sOut DOut N
        (ShortProjectionCaps.planeFiber E p.val) (ShortProjectionCaps.planeFiber G p.val)
        (d p.val) (v p.val) (keep p.val) (F p) (labels p) (rep p)) ∧
      ∃ tag : (α → ℝ) → ℝ × ℝ × ℝ × ℝ × ℝ,
        Measurable tag ∧ ∀ p : projectionDomain G,
          tag p.val=ShortProjectionCaps.capTag m (ShortProjectionCaps.planeFiber G p.val) (F p) := by
  let D := projectionDomain G
  have hD : MeasurableSet D := by
    simpa only [← BorelSpace.measurable_eq] using hasPolynomialSignDescription_borel
      (published_real_projection_has_sign_description hQE hG)
  obtain ⟨F,hF,hFTag, _⟩ := C.common
  let S (p : D) := ShortProjectionCaps.capTag m (ShortProjectionCaps.planeFiber G p.val) (F p)
  let tag := Function.extend Subtype.val S (fun _ => (0,0,0,1,1))
  exact ⟨F,hF,tag,(MeasurableEmbedding.subtype_coe hD).measurable_extend hFTag measurable_const,
    fun p => Subtype.val_injective.extend_apply _ _ p⟩

/-- One fixed lower-dyadic rule for the moderate branch. It agrees with
the dyadic window output of I1151, including exact powers of two. -/
def lowerDyadicScale (x : ℝ) : ℝ := (2:ℝ)^⌊Real.logb 2 (max 1 x)⌋₊

theorem lowerDyadicScale_measurable : Measurable lowerDyadicScale := by
  have f : Monotone (fun n : ℕ => (2:ℝ)^n) :=
    fun i j hij => pow_le_pow_right₀ (by norm_num) hij
  have h : Monotone lowerDyadicScale := by
    intro x y hxy
    apply f
    exact Nat.floor_mono ((Real.logb_le_logb (by norm_num) (by positivity)
      (by positivity)).mpr (max_le_max_left 1 hxy))
  exact h.measurable

theorem lowerDyadicScale_of_window {x : ℝ} {n : ℕ} (h : dyadicWindow 1 x n) :
    lowerDyadicScale x=2^n := by
  have hN : (1:ℝ)≤2^n := one_le_pow₀ (by norm_num)
  have h₁ : (2:ℝ)^n≤x := by simpa only [dyadicWindow,one_mul] using h.1
  have h₂ : x<(2:ℝ)^(n+1) := by simpa only [dyadicWindow,one_mul] using h.2
  have hx : 0<x := (by positivity : (0:ℝ)<2^n).trans_le h₁
  have hL : (n:ℝ)≤Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hx,Real.rpow_natCast]
    exact h₁
  have hU : Real.logb 2 x<(n:ℝ)+1 := by
    rw [← Nat.cast_succ,Real.logb_lt_iff_lt_rpow (by norm_num) hx,Real.rpow_natCast]
    exact h₂
  have hF : ⌊Real.logb 2 x⌋₊ = n := (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hL)).mpr ⟨hL,hU⟩
  unfold lowerDyadicScale
  rw [max_eq_right (hN.trans h₁),hF]

end

end PaperI.CommonNullAssignment
