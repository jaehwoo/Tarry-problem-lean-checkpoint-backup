import RQOriginal
import RQFResidual

/-! II1163–1169. The length in the count is the length in the event.
Both an unscaled piece and a piece with dyadic exponent zero have
length one. We pay for both when bounding the original image. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.VChart (phasePart rqPart)
open PaperII.RFChart (residualBin)
open MeasureTheory
namespace PaperII.RChart

variable {κ ρ : Type} {r a : ℕ} {P δ d : ℝ} {T : Parameters 5}
  {F : Charts T r a P δ} (A : Universal F (P^a)) (q : κ → ρ)
  (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp) (S : Set (CoefficientSpace 5))
  (sel : CoefficientSpace 5 → κ → Prop) (j : κ)

def receivedAt (H : ℝ) : Set (CoefficientSpace 5) :=
  {Y | Y ∈ S ∧ sel Y j ∧ ∃ i, residualBin A q
    (fun w => input (FollowLabel.diagonalState (ℓ (q w)) Y) (g w)) i j ∧
    GlobalChart.length i.2 = H}

theorem no_scale (hP : 2 ≤ P) :
    coefficientMeasure 5 (FollowLabel.representative (ℓ (q j)) (g j) ''
      FollowLabel.phases A q ℓ g j none) ≤
      ENNReal.ofReal (P^((a+1)*dimension 5)) := by
  refine (measure_mono ?_).trans
    ((FollowLabel.fixed A (ℓ (q j)) (g j) none).2.2.trans (SharpUnion.bounded hP A (g j) _))
  rintro _ ⟨Y,hY,rfl⟩
  rw [FollowLabel.phase_eq] at hY
  exact hY

theorem at_length {s : ℕ} {H : ℝ} (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1)
    (ht : ∀ n : ℕ, coefficientMeasure 5 (rqPart A q ℓ g S sel j n) ≤
      ENNReal.ofReal ((budget P d)^s * ((2:ℝ)^n)^(-(73:ℝ)))) :
    coefficientMeasure 5 (FollowLabel.representative (ℓ (q j)) (g j) ''
      receivedAt A q ℓ g S sel j H) ≤
    ENNReal.ofReal ((budget P d)^(max s ((a+1)*dimension 5)+1) * H^(-(73:ℝ))) := by
  let V := receivedAt A q ℓ g S sel j H
  let f := FollowLabel.representative (k := 5) (ℓ (q j)) (g j)
  let N := {Y | Y ∈ FollowLabel.phases A q ℓ g j none ∧ H = 1}
  let t := max s ((a+1)*dimension 5)
  have hp := hP.trans (budget_ge hP hd hd')
  have h1 : 1 ≤ budget P d := by linarith
  by_cases hne : V.Nonempty
  · have hex : ∃ n : ℕ, (2:ℝ)^n = H := by
      obtain ⟨Y,_,_,i,_,hi⟩ := hne
      unfold GlobalChart.length at hi
      cases he : level i.2 with
      | none => exact ⟨0, by simpa [he] using hi⟩
      | some n => exact ⟨n, by simpa [he] using hi⟩
    obtain ⟨n,rfl⟩ := hex
    have hsub : f '' V ⊆ rqPart A q ℓ g S sel j n ∪ f '' (V ∩ N) := by
      rintro _ ⟨Y,hY,rfl⟩
      obtain ⟨hS,hj,i,hi,hl⟩ := hY
      unfold GlobalChart.length at hl
      cases he : level i.2 with
      | none => exact Or.inr ⟨Y,⟨⟨hS,hj,i,hi,hl⟩,⟨⟨i,hi.1,he⟩,by simpa [he] using hl.symm⟩⟩,rfl⟩
      | some m =>
        have hmn : m = n := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
          (by simpa [he] using hl)
        subst m
        exact Or.inl ⟨Y,⟨hS,hj,i,hi.1,he⟩,rfl⟩
    have ht' : coefficientMeasure 5 (f '' (V ∩ N)) ≤
        ENNReal.ofReal ((budget P d)^t * ((2:ℝ)^n)^(-(73:ℝ))) := by
      by_cases hn : (V ∩ N).Nonempty
      · obtain ⟨_,_,_,hu⟩ := hn
        rw [hu,Real.one_rpow,mul_one]
        exact (measure_mono (Set.image_mono (show V ∩ N ⊆ FollowLabel.phases A q ℓ g j none from fun _ h => h.2.1))).trans
          ((no_scale A q ℓ g j hP).trans (ENNReal.ofReal_le_ofReal
            ((pow_le_pow_left₀ (by linarith) (budget_ge hP hd hd') _).trans
              (pow_le_pow_right₀ h1 (le_max_right _ _)))))
      · rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.image_empty,measure_empty]
        exact bot_le
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add (ht n) ht').trans ?_))
    have h0 : 0 < budget P d := by linarith
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← add_mul,pow_succ]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hst := pow_le_pow_right₀ h1 (show s ≤ t from le_max_left _ _)
    exact (add_le_add hst le_rfl).trans (by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left hp (by positivity))
  · change coefficientMeasure 5 (f '' V) ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hne,Set.image_empty,measure_empty]
    exact bot_le

theorem original_tail {s : ℕ} {H : ℝ} {c : PhysicalSpace} {B M : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) (hH : 1 ≤ H)
    (hf : IncFrame.Data (ℓ (q j)) c B (g j) M)
    (ht : ∀ n : ℕ, coefficientMeasure 5 (rqPart A q ℓ g S sel j n) ≤
      ENNReal.ofReal ((budget P d)^s * ((2:ℝ)^n)^(-(73:ℝ)))) :
    let C := max s ((a+1)*dimension 5)+1+3*chi 5
    coefficientMeasure 5 (affineCoefficientMap 5 c B '' receivedAt A q ℓ g S sel j H) ≤
      ENNReal.ofReal (P^C * H^(-(73:ℝ)) * (1+Real.log P+Real.log d⁻¹)^C) := by
  exact original_frame hP hd hd' (zero_lt_one.trans_le hH) hf _
    (at_length A q ℓ g S sel j hP hd hd' ht)

#print axioms no_scale
#print axioms at_length
#print axioms original_tail
end PaperII.RChart

