import AnchorPrepared
import PaidFourSelected

/-! II5145. A label in a stopped bin with d₁ ≥ P^(-a) lies in a single
polynomial-size ball of group coordinates. This condition is used only
in the indicated range, and a is fixed before the family is chosen. -/
open PaperI PaperI.Incidence PaperI.RegularSectionDifferential PaperII.LowDegrees
open PaperI.MainAssemblyDecember PaperI.OriginalNets PaperI.GlobalChart MeasureTheory
open scoped Classical ENNReal
namespace PaperII.Anchors

variable {k : ℕ} {p Ap Bp Cnet : ℝ}

def Residual (D : Family k p Ap Bp Cnet) (t a : ℕ) : Prop :=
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
            d.val 0 < P^(-(a:ℝ)) → Large mask (coefficientAnnulus k R) t P Λ →
            Geometry center frame mask (coefficientAnnulus k R) t P Λ (d.val 0) (d.val 1)


def compactPower (a : ℕ) : ℕ := (7+(a+5+1)*4)*24

theorem scale_lower {d P : ℝ} (a : ℕ) (hd : 0 < d) (hd' : d ≤ 1) (hP : 2 ≤ P)
    (h : P^(-(a:ℝ)) ≤ d) (b : RQBins.Bin (RQBins.scaled d 2)) (i : Fin 3) :
    P^(-((a+5:ℕ):ℝ)) ≤ RQBins.bigScale (δ:=d) (l:=2) b i := by
  have hp : 0 < P := by linarith
  have h5 : (32:ℝ) ≤ P^5 := by
    exact (by norm_num : (32:ℝ) ≤ 2^5).trans (  pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hP 5)
  refine le_trans ?_ (RQBins.bigScale_lower hd hd' b i)
  have hl : P^(-((a+5:ℕ):ℝ)) = P^(-(a:ℝ)) / P^5 := by
    rw [Nat.cast_add,show -((a:ℝ)+((5:ℕ):ℝ)) = -(a:ℝ) + -((5:ℕ):ℝ) by ring,Real.rpow_add hp,Real.rpow_neg hp.le ((5:ℕ):ℝ),
      Real.rpow_natCast,div_eq_mul_inv]
  rw [hl]
  have h0 : 0 ≤ P^(-(a:ℝ)) := (Real.rpow_pos_of_pos hp _).le
  exact (div_le_div_of_nonneg_left h0 (by norm_num : (0:ℝ) < 32) h5).trans
    ((div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 32)).trans_eq (by
      unfold RQBins.scaled
      norm_num
      ring))

theorem large_forces_thin {κ : Type} [Fintype κ] {P d Λ : ℝ} {a t : ℕ}
    (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hd : 0 < d) (hd' : d ≤ 1)
    (q : κ → RQBins.Bin (RQBins.scaled d 2)) (g : κ → Gp)
    (hp : BinPacking q g Finset.univ Λ 24) (i : RQBins.Bin (RQBins.scaled d 2))
    (sel : CoefficientSpace k → κ → Prop) (U : Set (CoefficientSpace k))
    (stop : ∀ F ∈ U, ∀ j, sel F j → AugmentedTranslationStopped P (augmentedPullback
      (FollowLabel.diagonalState (RQBins.bigScale (δ:=d) (l:=2) (q j)) F) (g j)))
    (ht : compactPower a ≤ t)
    (h : Large (fun F j => q j = i ∧ sel F j) U t P Λ) :
    d < P^(-(a:ℝ)) := by
  obtain ⟨F,hF,hc⟩ := h
  by_contra! he
  apply (not_le.mpr hc)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ P) ht) hΛ)
  refine compact_active q g i (a+5+1) hP hΛ hp _ ?_
  intro j hj
  have selected {α : Type} (J : Finset α) (f : α → Prop) [DecidablePred f] (x : α) (hx : x ∈ J.filter f) : f x := (Finset.mem_filter.mp hx).2
  have hmem := @selected κ Finset.univ (fun j => q j = i ∧ sel F j) (fun _ => Classical.propDecidable _) j hj
  obtain ⟨heq,hs⟩ := hmem
  exact ⟨heq,stopped_gp F _ _ (a+5) hP (scale_lower a hd hd' hP he _) (stop F hF j hs)⟩

theorem actual {D : Family k p Ap Bp Cnet} {t a : ℕ}
    (ht : compactPower a ≤ t) (hr : Residual D t a) : ActualGeometry D t := by
  intro K hK R hR L hL θ lam hlam ρ γ hγ N X hX d J sel center frame q g A hf
    P Λ T hP hΛ hT hpack hs i hi mask h
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2 0
  have hthin := large_forces_thin hP hΛ hd.1 hd.2.2 q g hpack i (sel T) _ hs ht h
  exact hr K hK R hR d q g A hf P Λ T hP hΛ hT hpack hs i hi hthin h

#print axioms scale_lower
#print axioms large_forces_thin
#print axioms actual
end PaperII.Anchors
