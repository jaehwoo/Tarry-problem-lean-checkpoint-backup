import PaperILean.ModerateCorridorFrame
import PaperILean.ModerateCorridorSeed

/-! The two coordinate regimes use the same prepared rectangle, with
coefficient-independent bounds after the two coordinate scales are fixed. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace PaperI.ModerateCorridor
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperII.EndpointRangesWhole

abbrev wideSeedBound (A w H : ℝ) : ℝ := 15*A*w*H

abbrev pointFactor (A w H cP D : ℝ) : ℝ := volume.real (candidateBox A H D)/(cP*w*H)

theorem candidateBox_subset {A H H' D D' : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hD : 0 ≤ D) (hHH' : H ≤ H') (hDD' : D ≤ D') :
    candidateBox A H D ⊆ candidateBox A H' D' := by
  have hL := mul_le_mul_of_nonneg_left (mul_le_mul hDD' hHH' hH (hD.trans hDD'))
    (show 0 ≤ 30*A^2 by positivity)
  have hE := mul_le_mul_of_nonneg_left hHH' (show 0 ≤ 2*A by positivity)
  rintro ⟨p,q⟩ ⟨hp,hq⟩
  change p ∈ Icc (-(30*A^2*D*H)) (30*A^2*D*H) at hp
  change q ∈ Icc (-A*2*H) (A*2*H) at hq
  change p ∈ Icc (-(30*A^2*D'*H')) (30*A^2*D'*H') ∧ q ∈ Icc (-A*2*H') (A*2*H')
  exact ⟨⟨by linarith [hp.1],by linarith [hp.2]⟩,⟨by linarith [hq.1],by linarith [hq.2]⟩⟩

private theorem tall_envelope {w H h : ℝ} (hH : 1 ≤ H)
    (hhw : h ≤ w) (ht : w ≤ H) : w+(1+h)*H ≤ 3*H^2 := by
  have h0 : 0 ≤ H := by linarith
  nlinarith only [ht,mul_le_mul_of_nonneg_right (hhw.trans ht) h0,
    mul_le_mul_of_nonneg_right hH h0]

private theorem wide_envelope {w H h : ℝ} (hw : 1 ≤ w) (hH : 1 ≤ H)
    (hhw : h ≤ w) : w+(1+h)*H ≤ 3*w*H := by
  have h0 : 0 ≤ H := by linarith
  have hw0 : 0 ≤ w := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hhw h0,
    mul_le_mul_of_nonneg_right hw h0,mul_le_mul_of_nonneg_left hH hw0]

private theorem power_of_one_sub {H : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    H ^ (1 - (j : ℤ)) = 1/H^(j-1) := by
  rw [show (1 - (j : ℤ)) = -(↑(j-1) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]

private theorem power_of_three_sub {H : ℝ} (hH : 0 < H) {j : ℕ} (hj : 1 ≤ j) :
    H ^ (3 - (j : ℤ)) = H^2/H^(j-1) := by
  rw [show (3 - (j : ℤ)) = (2 : ℤ) + (1 - (j : ℤ)) by omega,
    zpow_add₀ hH.ne', power_of_one_sub hj, div_eq_mul_inv, one_mul]
  norm_num
  rw [div_eq_mul_inv]
  rfl

/-- I1162–I1175, with exact membership of every original endpoint projection
and the correct area ratios for the two alternative regimes. -/
theorem actual_jet_regimes {ι : Type} [DecidableEq ι]
    {a b w h A cP C : ℝ} {l r : ℝ → ℝ} {c d : Plane → ℝ}
    {N : ℕ} {G : Set Plane} {indices : Finset ι} {center : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    (hw : 1 ≤ w) (hH : 1 ≤ b-a) (hA : 1 ≤ A) (hh : 0 ≤ h) (hhw : h ≤ w)
    (hc : 0 < cP) (hc' : cP ≤ 1) (hC : 0 ≤ C)
    (hwidth : ∀ z ∈ Ioo a b, w ≤ corridorWidth l r z ∧ corridorWidth l r z ≤ 2*w)
    (hd : ∀ p ∈ graphCorridor a b l r, DifferentiableAt ℝ d p)
    (hu : ∀ p ∈ graphCorridor a b l r, |uRate d p| ≤ A)
    (hv : ∀ p ∈ graphCorridor a b l r, |vRate d p| ≤ A)
    (hΓ : ∀ z ∈ Ioo a b, DifferentiableAt ℝ (corridorMid l r) z)
    (hα : ∀ z ∈ Ioo a b, |corridorResidual d l r z| ≤ 2*h)
    (hwhere : ∀ i ∈ indices, center i ∈ graphCorridor a b l r)
    (hfixed : ∀ i ∈ indices, ∀ j, |fixedEndpointFrame (fixed i) c d (center i) j| ≤ A)
    (hG : G ⊆ ribbonParams a b (cP*w))
    (hjets : ∀ q ∈ G, ∀ j : ℕ, 2 ≤ j → j ≤ N+1 →
      |iteratedDeriv j (corridorMid l r) q.1| ≤ C*(5*A*(w+(1+h)*(b-a)))/(b-a)^(j-1)) :
    let H := b-a
    let Γ := corridorMid l r
    let D₀ := w+(1+h)*H
    let eRel := fun q => deriv Γ q.1-d (point Γ q)
    (∀ q ∈ ribbonParams a b (cP*w), |eRel q| ≤ 3*A*w) ∧
    (∀ i ∈ indices, ∀ q ∈ ribbon Γ a b (cP*w),
      let g := fixedEndpointFrame (fixed i) c d q
      |g 5| ≤ (1+A)*H ∧ |g 3| ≤ 6*A*D₀ ∧ |g 4| ≤ 10*A*D₀*H ∧
        |g 4-g 3*g 5| ≤ 30*A^2*D₀*H) ∧
    (w ≤ H →
      (∀ q ∈ G, (∀ j : ℕ, 2 ≤ j → j ≤ N+1 →
         |iteratedDeriv j Γ q.1| ≤ 15*C*A*H^(3-(j : ℤ))) ∧ |eRel q| ≤ 3*A*H) ∧
      (∀ i ∈ indices, fixedEndpointProjection (fixed i) c d '' ribbon Γ a b (cP*w) ⊆
        candidateBox A H (3*H^2)) ∧
      pointFactor A w H cP (3*H^2) = 720*A^3/cP*H^2*(H/w)) ∧
    (H ≤ w →
      (∀ q ∈ G, (∀ j : ℕ, 2 ≤ j → j ≤ N+1 →
         |iteratedDeriv j Γ q.1| ≤ C*wideSeedBound A w H*H^(1-(j : ℤ))) ∧ |eRel q| ≤ 3*A*w) ∧
      (∀ i ∈ indices, fixedEndpointProjection (fixed i) c d '' ribbon Γ a b (cP*w) ⊆
        candidateBox A H (3*w*H)) ∧
      pointFactor A w H cP (3*w*H) = 720*A^3/cP*H^2) := by
  dsimp only
  let H := b-a
  let Γ := corridorMid l r
  let D := w+(1+h)*H
  have h₀ : 0 < H := zero_lt_one.trans_le hH
  have hw₀ : 0 < w := by linarith
  have hA₀ : 0 ≤ A := by linarith
  have hR : cP*w ≤ w := by nlinarith only [mul_le_mul_of_nonneg_right hc' hw₀.le]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he := relative_discrepancy hA hw₀ hR hhw (fun z hz => (hwidth z hz).1) hd hu hα
  have hframe (i : ι) (hi : i ∈ indices) :=
    candidate_ranges hw hH hA hh hR hwidth hd hu hv hΓ hα (hwhere i hi) (hfixed i hi)
  have hproj (i : ι) (hi : i ∈ indices) :
      fixedEndpointProjection (fixed i) c d '' ribbon Γ a b (cP*w) ⊆ candidateBox A H D := by
    simpa only [candidateBox, mul_comm A 2, neg_mul] using (hframe i hi).2.2
  change (∀ q ∈ ribbonParams a b (cP*w), |deriv Γ q.1-d (point Γ q)| ≤ 3*A*w) ∧ _
  refine ⟨he,fun i hi => (hframe i hi).2.1,?_,?_⟩
  · intro ht
    have hDt : D ≤ 3*H^2 := tall_envelope hH hhw ht
    refine ⟨?_,fun i hi => (hproj i hi).trans (candidateBox_subset hA₀ h₀.le hD le_rfl hDt),?_⟩
    · intro q hq
      refine ⟨?_,(he q (hG hq)).trans (mul_le_mul_of_nonneg_left ht (by positivity))⟩
      intro j hj hjN
      have h := hjets q hq j hj hjN
      change |iteratedDeriv j Γ q.1| ≤ C*(5*A*D)/H^(j-1) at h
      have hx : C*(5*A*D) ≤ 15*C*A*H^2 := by
        calc
          _ ≤ (5*C*A)*(3*H^2) := by nlinarith only [mul_le_mul_of_nonneg_left hDt (show 0 ≤ 5*C*A by positivity)]
          _ = _ := by ring
      rw [power_of_three_sub h₀ (by omega)]
      simpa only [mul_div_assoc] using h.trans (div_le_div_of_nonneg_right hx (by positivity))
    · change volume.real (candidateBox A H (3*H^2))/(cP*w*H) = 720*A^3/cP*H^2*(H/w)
      rw [measureReal_def,candidateBox_volume hA₀ h₀.le (by positivity),ENNReal.toReal_ofReal (by positivity)]
      field_simp
      <;> ring
  · intro _
    have hDw : D ≤ 3*w*H := wide_envelope hw hH hhw
    refine ⟨?_,fun i hi => (hproj i hi).trans (candidateBox_subset hA₀ h₀.le hD le_rfl hDw),?_⟩
    · intro q hq
      refine ⟨?_,he q (hG hq)⟩
      intro j hj hjN
      have h := hjets q hq j hj hjN
      change |iteratedDeriv j Γ q.1| ≤ C*(5*A*D)/H^(j-1) at h
      have hx : C*(5*A*D) ≤ C*wideSeedBound A w H := by
        dsimp [wideSeedBound]
        nlinarith only [mul_le_mul_of_nonneg_left hDw (show 0 ≤ 5*C*A by positivity)]
      rw [power_of_one_sub (by omega)]
      simpa only [div_eq_mul_inv,one_mul] using h.trans (div_le_div_of_nonneg_right hx (by positivity))
    · change volume.real (candidateBox A H (3*w*H))/(cP*w*H) = 720*A^3/cP*H^2
      rw [measureReal_def,candidateBox_volume hA₀ h₀.le (by positivity),ENNReal.toReal_ofReal (by positivity)]
      field_simp
      <;> ring

end PaperI.ModerateCorridor
