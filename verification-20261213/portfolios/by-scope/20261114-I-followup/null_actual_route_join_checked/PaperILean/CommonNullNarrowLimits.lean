import PaperILean.CommonNullNarrowCertificate
import PaperILean.CommonNullCertifiedClosure

/-! The actual open seed supplies its endpoints by continuity, and there
remain valid model boxes there with one unit of buffer spent. -/

namespace PaperI.CommonNullAssignment

open Set
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor PaperI.ShortProjectionCaps

noncomputable section

theorem actual_open_seed_gives_narrow_cell {P τ δ M w a b cR T : ℝ}
    {scalePow ratePow widthPow Cf : ℕ} {A E : Set Plane} {Γ : ℝ → ℝ} {d v : Plane → ℝ}
    {frame : Plane → Fin 6 → ℝ} (hP : 2≤P) (hτ : P^scalePow≤τ) (hLong : τ≤b-a)
    (hw : τ/P^scalePow≤w) (hWidth : w≤τ) (hM : w+3≤M) (hδ : δ≤1)
    (hcR : 0<cR) (hcR₁ : cR≤1/4) (hcRInv : cR⁻¹≤P^widthPow)
    (hT : 2≤T) (hSize : ∀ p∈E, |p.1|+|p.2|+|d p|≤T)
    (hΓ : ContinuousOn Γ (Icc a b)) (hΓ' : ∀ z∈Ioo a b,DifferentiableAt ℝ Γ z)
    (hAlpha : ∀ z∈Ioo a b,|transverseResidual Γ d z|≤1)
    (hSlope : ContinuousOn d E) (hSeed : graphArc a b Γ⊆A)
    (box : ∀ p∈A,CertifiedBox P δ M ratePow Cf E d v frame p) :
    let C := graphCorridor a b (narrowLeft Γ w) (narrowRight Γ w)
    CellData P τ a b w (1/2) cR T scalePow ratePow widthPow
      (narrowLeft Γ w) (narrowRight Γ w) C E d ∧ w≤b-a := by
  have hPow : 0<P^scalePow := by positivity
  have hτ₀ : 0≤τ := hPow.le.trans hτ
  have hab : a<b := by linarith
  have hM₁ : 1≤M := by linarith [div_nonneg hτ₀ hPow.le]
  have hT₀ : 0≤T := by linarith
  have hd : ∀ q∈E,|d q|≤T := fun q hq => by linarith [hSize q hq,abs_nonneg q.1,abs_nonneg q.2]
  have hb (p : Plane) (hp : p∈closure A) :
      CertifiedBox P δ (M-1) ratePow Cf E d v frame p :=
    Classical.choice (certified_box_on_closure hT₀ hM₁ hd box hp)
  have hMap : MapsTo (fun z => (Γ z,z)) (Ioo a b) A := fun z hz => hSeed ⟨hz,rfl⟩
  have hh : MapsTo (fun z => (Γ z,z)) (Icc a b) (closure A) := by
    have h := hMap.closure_of_continuousOn (show ContinuousOn (fun z => (Γ z,z)) (closure (Ioo a b)) by
      rw [closure_Ioo hab.ne]
      exact hΓ.prodMk continuous_id.continuousOn)
    rwa [closure_Ioo hab.ne] at h
  exact narrow_cell_data_from_original_boxes hP hτ hLong hw hWidth (by linarith) hδ
    hcR hcR₁ hcRInv hT hSize hΓ hΓ' hAlpha hSlope (fun _ hz => hh hz) hb

end

end PaperI.CommonNullAssignment
