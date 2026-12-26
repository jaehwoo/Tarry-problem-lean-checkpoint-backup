import AnchorShort
import PaidWindow

/-! II5145–5172 on the exact physical family. Geometry is required only
on bins having at least one fiber larger than the bounded-piece budget. -/
noncomputable section
open PaperI PaperI.Incidence PaperI.RegularSectionDifferential PaperII.LowDegrees
open PaperI.MainAssemblyDecember PaperI.OriginalNets PaperI.GlobalChart MeasureTheory
open scoped Classical ENNReal
namespace PaperII.Anchors

variable {k : ℕ} {p Ap Bp Cnet : ℝ}

def ActualGeometry (D : Family k p Ap Bp Cnet) (t : ℕ) : Prop :=
  ∀ (K : Set PhysicalSpace) (hK : IsCompact K) (R : ℝ) (hR : 2 ≤ R),
      let L := D.c_len K hK / R
      let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
      let θ := D.θ K hK
      let lam := sourceRegularization 2 2 R
      let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
      let ρ := D.c0 K hK * Real.sqrt lam
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
        (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
      let N := D.N K hK R hR
      let X := D.X K hK
      let hX := D.hX K hK
      ∀ d : CoarseShapeIndex L hL,
        let J := fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX
        let sel := fun (T : ℝ) (F : CoefficientSpace k) (j : ↥J) =>
          CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam F T ⟨d,j.val⟩
        let center := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
        let frame := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
        ∀ (q : ↥J → RQBins.Bin (RQBins.scaled (d.val 0) 2)) (g : ↥J → Gp)
          (A : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
          (∀ j, IncFrame.Data (RQBins.bigScale (δ:=d.val 0) (l:=2) (q j))
            (coarseIndexCenter L θ hL γ ⟨d,j.val⟩) (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
            (g j) (A j)) →
          ∀ P Λ T : ℝ, 2 ≤ P → 0 ≤ Λ → 1 ≤ T → BinPacking q g Finset.univ Λ 24 →
          (∀ F ∈ coefficientAnnulus k R, ∀ j, sel T F j →
            AugmentedTranslationStopped P (augmentedPullback
              (FollowLabel.diagonalState (RQBins.bigScale (δ:=d.val 0) (l:=2) (q j)) F) (g j))) →
          ∀ i ∈ Finset.univ.image q, let mask := fun F j => q j = i ∧ sel T F j
            Large mask (coefficientAnnulus k R) t P Λ →
            Geometry center frame mask (coefficientAnnulus k R) t P Λ (d.val 0) (d.val 1)

theorem prepared (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 13) (p η : ℝ)
    (hp : (chi k : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent k)
    (hr : 5 ≤ k → (1+η)*(p-1) < regularExponent k) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∃ C : ℝ, ∃ m n : ℕ, 0 < C ∧
      ∀ {Ap Bp Cnet : ℝ} (D : Family k p Ap Bp Cnet), ActualGeometry D t →
      PreparedEstimate D (middleLoss k ((1+η)*(p-1))) C m n := by
  obtain ⟨t₀,hbox⟩ := anchor_box k
  refine ⟨t₀,?_⟩
  intro t ht
  obtain ⟨C,m,n,hC,he⟩ := coefficient k t hk hk' p η hp hη hs hr
  refine ⟨C,m,n,hC,?_⟩
  intro Ap Bp Cnet D hg K hK R hR L hL θ lam hlam ρ γ hγ N X hX d J sel v q g A hf
    P Λ T hP hΛ hT hpack hstop i hi
  let center := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
  let frame := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
  let mask := fun F j => q j = i ∧ sel T F j
  let U := coefficientAnnulus k R
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2
  have hb (j) : (frame j).det ≠ 0 :=
    (coarseIndexFrame L θ hL ⟨d,j.val⟩).property.ne'
  obtain ⟨W,_,hw,hin⟩ := hbox P hP
  have hw' := hw.trans (ENNReal.ofReal_le_ofReal
    (pow_le_pow_right₀ (by linarith : 1 ≤ P) ht))
  have hx : ∀ F ∈ U, ∀ j, mask F j → affineCoefficientMap k (center j) (frame j) F ∈ W :=
    fun F hF j hj => hin (hf j) F (hstop F hF j hj.2)
  have had : Geometry center frame mask U t P Λ (d.val 0) (d.val 1) := by
    by_cases h : Large mask U t P Λ
    · exact hg K hK R hR d q g A hf P Λ T hP hΛ hT hpack hstop i hi h
    · exact small center frame mask U hP (hd 0).1 (hd 0).2.2 h
  exact he P Λ _ _ hP hΛ (hd 0).1 (hd 0).2.2 (hd 1).1 (hd 1).2.2 center frame mask U
    (measurableSet_coefficientAnnulus k R) hb ⟨W,hw',hx⟩ had mask (fun _ _ _ hj => hj)

#print axioms prepared
end PaperII.Anchors
