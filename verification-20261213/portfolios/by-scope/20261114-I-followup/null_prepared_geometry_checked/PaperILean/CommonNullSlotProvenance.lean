import PaperILean.CommonNullBandScaleBox

/-! Recover the fixed finite pre-cut vertical slot of each actual band
piece, so preparation constants are selected before the quantitative cuts. -/

namespace PaperI.CorridorBands

open Set FirstOrder MeasureTheory
open PaperI.BoundedCharacteristic
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

structure BandedSlotProvenance {α : Type} (A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ))
    (B : CertificateBandTemplate α) (V : ℕ) where
  slot : Fin B.count → Fin V × Bool
  base : Fin B.count → (α → ℝ) → Set ℝ
  exact_slot : ∀ p j, B.toJointBandTemplate.piece p j =
    slotPiece (RankedFiberCell A (slot j).1.val (slot j).2) p (base j p)

theorem published_uniform_certificate_slot_provenance (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedPiecewiseNashExtensions) {α : Type} [Fintype α]
    (A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)) (hA : HasPolynomialSignDescription A)
    (d : (α → ℝ) → Plane → ℝ) (hD : RD (fieldGraph d))
    (hbounded : ∀ p : α → ℝ, ∃ T : ℝ, ∀ q ∈ planeFiber A p, |q.1| ≤ T ∧ |q.2| ≤ T)
    (C₀ k : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ V : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (P τ c CP T : ℝ),
      1 ≤ P → 1 ≤ τ → 0 < c → c ≤ 1/4 → 2 ≤ CP → 2 ≤ T → c⁻¹+CP ≤ P^k →
      ∃ B : CertificateBandTemplate α, Nonempty (BandedSlotProvenance A B V) ∧ (B.count : ℝ) ≤ K * (P*(1+Real.log T))^2 ∧
        ∀ (p : α → ℝ) (U : ℝ) (E : Set Plane), 0 ≤ U →
          (∀ q ∈ planeFiber A p, |q.1| ≤ T ∧ |q.2| ≤ T) →
          closure (planeFiber A p) ⊆ E → ContinuousOn (d p) E → (∀ q ∈ closure (planeFiber A p), |d p q| ≤ T) →
          (∀ q ∈ planeFiber A p, ∃ u : ℝ, HasDerivAt (fun t => d p (t,q.2)) u q.1 ∧ |u| ≤ U) →
          CertificateBandCertification B p (planeFiber A p) E (d p) (widthCutoff P τ C₀) c CP τ T U := by
  classical
  have hvb (q : (α ⊕ Unit) → ℝ) : ∃ T, scalarProjectionFiber A q ⊆ Icc (-T) T := by
    obtain ⟨T,hT⟩ := hbounded (q ∘ Sum.inl)
    refine ⟨T,fun y hy => ?_⟩
    have he : Sum.elim (q ∘ Sum.inl) (fun _ => q (Sum.inr ())) = q := by
      funext x
      rcases x with x | x
      · rfl
      · cases x
        rfl
    have hq : (y,q (Sum.inr ())) ∈ planeFiber A (q ∘ Sum.inl) := by
      change y ∈ scalarProjectionFiber A (Sum.elim (q ∘ Sum.inl) (fun _ => q (Sum.inr ())))
      rwa [he]
    exact abs_le.mp (hT _ hq).1
  obtain ⟨V,hV,hVpart⟩ := published_ranked_vertical_fiber_partition hCell hHardt hQE A hA hvb
  let S (i : Fin V × Bool) := RankedFiberCell A i.1.val i.2
  let F (i : Fin V × Bool) : SlotProfile α (S i) :=
    Classical.choice (published_ranked_slot_profile hCell hQE hNash hA i.1.val i.2)
  have hFb (i : Fin V × Bool) (p : α → ℝ) : ∃ T, scalarProjectionFiber (F i).B p ⊆ Icc (-T) T := by
    obtain ⟨T,hT⟩ := hbounded p
    refine ⟨T,fun z hz => ?_⟩
    obtain ⟨y,hy⟩ := ((F i).domain p z).mp hz
    exact abs_le.mp (hT (y,z) (rankedFiberCell_subset A i.1.val i.2 hy)).2
  let R (i : Fin V × Bool) : SelectedBaseData α (F i) (fieldGraph d) :=
    Classical.choice (published_selected_base_data hCell hHardt hQE
      (hasPolynomialSignDescription_definable (hV i)) hD (F i) (hFb i))
  have hK (i : Fin V × Bool) := selectedCellIndex_card (R i)
  choose K hK using hK
  let J₀ := ∑ i : Fin V × Bool, K i
  let c₁ := (2+C₀)/Real.log 2 + 1
  let c₂ := (3+max C₀ k+max 0 k)/Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : 0 ≤ max C₀ k := hC₀.trans (le_max_left ..)
  have hmp : 0 ≤ max 0 k := le_max_left ..
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  refine ⟨V,(J₀+1 : ℝ)*c₁*c₂,by positivity,?_⟩
  intro P τ c CP T hP hτ hc hc' hCP hT hk
  let wstar := widthCutoff P τ C₀
  have hwstar : 0 < wstar := mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
  obtain ⟨N,J,hN,hJ,hTok⟩ := bandToken_partition hP hτ hC₀ hc hc' hCP hT hk
  let cts := bandTokenCutoffs (N := N) (J := J) wstar c CP τ T
  let I := (i : Fin V × Bool) × SelectedCellIndex (R i) N J
  let e := (Fintype.equivFin I).symm
  let qts (i : I) : Fin 7 → ℝ := match i.2 with
    | .inl _ => fun _ => 0
    | .inr ⟨_,b,_,_⟩ => cts b
  let joint (i : I) := jointPlanarPiece i.2
  let G : JointBandTemplate α := ⟨Fintype.card I,fun i => joint (e i),fun i => qts (e i),
    fun i => jointPlanarPiece_borel hQE (hasPolynomialSignDescription_definable (hV (e i).1)) (e i).2⟩
  let B : CertificateBandTemplate α := ⟨G,
    fun i => jointPlanarPiece_definable_for_certificate (hasPolynomialSignDescription_definable (hV (e i).1)) (e i).2⟩
  refine ⟨B,?_,?_,?_⟩
  · refine ⟨⟨fun j => (e j).1,fun j p => selectCellBase cts p (e j).2,?_⟩⟩
    intro p j
    symm
    change slotPiece (S (e j).1) p (selectCellBase cts p (e j).2) =
      planeFiber (joint (e j)) (Sum.elim p (qts (e j)))
    rcases e j with ⟨i,k⟩
    rcases k with k | ⟨s,b,k,l⟩
    · exact jointPlanarPiece_realize cts p (Sum.inl k)
    · exact jointPlanarPiece_realize cts p (Sum.inr ⟨s,b,k,l⟩)
  · have hcard : Fintype.card I ≤ J₀*(N+1)*(J+1) := by
      rw [Fintype.card_sigma]
      calc
        _ ≤ ∑ i : Fin V × Bool, K i*(N+1)*(J+1) := Finset.sum_le_sum fun i _ => hK i N J
        _ = _ := by simp only [J₀,Finset.sum_mul]
    let X := P*(1+Real.log T)
    have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hX : 1 ≤ X := by dsimp [X]; nlinarith [mul_nonneg (sub_nonneg.mpr hP) hlog]
    have hN' : (N : ℝ)+1 ≤ c₁*X := by
      change _ ≤ ((2+C₀)/Real.log 2+1)*X
      have h : (N : ℝ) ≤ (2+C₀)/Real.log 2*X := by convert hN using 1; all_goals dsimp [X]; all_goals ring
      linarith
    have hJ' : (J : ℝ)+1 ≤ c₂*X := by
      change _ ≤ ((3+max C₀ k+max 0 k)/Real.log 2+1)*X
      have h : (J : ℝ) ≤ (3+max C₀ k+max 0 k)/Real.log 2*X := by
        convert hJ using 1
        all_goals dsimp [X]
        all_goals ring
      linarith
    change (Fintype.card I : ℝ) ≤ _
    have hNJ : 0 ≤ (J : ℝ)+1 := by positivity
    have hNX : 0 ≤ c₁*X := mul_nonneg hc₁.le (zero_le_one.trans hX)
    calc
      _ ≤ (J₀ : ℝ)*((N : ℝ)+1)*((J : ℝ)+1) := by exact_mod_cast hcard
      _ ≤ (J₀+1 : ℝ)*(c₁*X)*(c₂*X) :=
        mul_le_mul (mul_le_mul (by simp) hN' (by positivity) (by positivity)) hJ' hNJ
          (mul_nonneg (by positivity) hNX)
      _ = _ := by ring
  · intro p U E hU hxy hAE hcont hdb hdu
    have hj (i : I) : slotPiece (S i.1) p (selectCellBase cts p i.2) =
        planeFiber (joint i) (Sum.elim p (qts i)) := by
      rcases i with ⟨i,j⟩
      rcases j with j | ⟨s,b,j,k⟩
      · exact jointPlanarPiece_realize cts p (Sum.inl j)
      · exact jointPlanarPiece_realize cts p (Sum.inr ⟨s,b,j,k⟩)
    constructor
    · intro q
      have hBase (i : Fin V × Bool) (z : ℝ) : z ∈ scalarProjectionFiber (F i).B p ↔
          ∃! j : SelectedCellIndex (R i) N J, z ∈ selectCellBase cts p j := by
        apply selectedCellBase_partition hCell hA (F i) (R i) p cts z
        intro hz
        have hzB := (F i).subset hz
        have hV : scalarProjectionFiber A (Sum.elim p (fun _ => z)) ⊆ Icc (-T) T :=
          fun y hy => abs_le.mp (hxy (y,z) hy).1
        exact hTok _ _ (slotWidth_bound hCell hA (F i) p hzB hV).2.2
      have hp := planeFiber_ranked_partition hVpart F (fun i j => selectCellBase cts p j) p hBase q
      have hI : q ∈ planeFiber A p ↔ ∃! i : I, q ∈ planeFiber (joint i) (Sum.elim p (qts i)) := by
        rw [hp]
        exact existsUnique_congr (fun i => by rw [hj i])
      exact hI.trans (e.existsUnique_congr (fun _ => Iff.rfl)).symm
    · intro i
      change CertificateCellShape (planeFiber (joint (e i)) (Sum.elim p (qts (e i)))) E (d p) wstar c CP τ T U
      rw [← hj (e i)]
      exact classify_certificate_cell hCell hA _ _ p hAE hT hU hwstar.le hcont hdb hdu hxy (e i).2

end

end PaperI.CorridorBands
