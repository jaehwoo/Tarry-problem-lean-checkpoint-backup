import SXVShapeMass
import DShapeSum

/-! II1285–1301 and II1407. The physical sum runs over the original coarse shapes
admitting at least one selected label at the prescribed radius. -/
noncomputable section
open PaperI PaperI.MainAssemblyDecember PaperII.LowDegrees MeasureTheory
open scoped Classical
namespace PaperII.SVChart

theorem shape_budget {p Ap Bp Cnet η : ℝ} (D : Family 6 p Ap Bp Cnet)
    (hp : 129 < p) (_hη : 0 < η) (_hq : (1+η)*(p-1) < 148) (hnet : 0 ≤ Cnet)
    (K : Set PhysicalSpace) (hK : IsCompact K)
    (A Cinc C : ℝ) (hA : 0 ≤ A) (hinc : 0 ≤ Cinc) (hC : 1 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : PhysicalSpace → ℂ), SmoothCompactAmplitude a →
      tsupport a ⊆ K → (∀ x, ‖a x‖ ≤ A) → ∀ (R : ℝ) (hR : 2 ≤ R),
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
      let b := coarseIndexMassWeight C a 25 26 (by norm_num) (by norm_num) L θ hL γ ρ
      let active := fun d : CoarseShapeIndex L hL =>
        ∃ F ∈ coefficientAnnulus 6 R, ∃ j : ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX),
          CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam F (R^D.δ) ⟨d,j.val⟩
      (∑ d : CoarseShapeIndex L hL, if active d then
        (Cinc*(R^D.δ)^Ap*(sourceLogScale 2 R)^Bp*(d.val 1)^(-middleLoss 6 ((1+η)*(p-1))) *
          coarseIncidenceMass L θ hL N γ hγ X hX 6 p b d)^(p⁻¹) else 0) ≤
        M*R^(D.δ*Ap/p-(1-D.δ)*(p-(chi 6:ℝ)-3)/(2*(6:ℝ)*p))*(sourceLogScale 2 R)^(Bp/p) := by
  have hp' : (chi 6:ℝ)+3 < p := by norm_num [show chi 6 = 126 by decide]; linarith
  obtain ⟨hp1,_,hu,hv,hw⟩ := sextic_powers p η hp'
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hθ1 : D.θ K hK ≤ 1 := by linarith [D.mesh K hK]
  let ρ₀ := D.c0 K hK * Real.sqrt (sourceRegularization 2 2 2)
  have hρ₀ : 0 ≤ ρ₀ := mul_nonneg (D.hc0 K hK).le (Real.sqrt_nonneg _)
  obtain ⟨W,hW,hm⟩ := shape_mass hp1.le (zero_le_one.trans hC) hnet hA
    (D.hθ K hK) hθ1 hρ₀ K hK
  obtain ⟨J,hJ,hshort⟩ :=
    source_selected_inverseTaylor_shortness 6 (by decide) _ (D.hX K hK) 2 2 le_rfl le_rfl
  let H := (J*((↑(6:ℕ):ℝ)+1))^((↑(6:ℕ):ℝ)⁻¹)
  have hH : 0 ≤ H := by unfold H; positivity
  let loss := middleLoss 6 ((1+η)*(p-1))
  let u := p-(chi 6:ℝ)-3
  let v := p-(chi 6:ℝ)-1-loss
  let w := p-(chi 6:ℝ)+1
  refine ⟨annularDyadicConstant (Cinc*W) H p u v w,
    annularDyadicConstant_nonneg _ _ _ _ _ _ (mul_nonneg hinc hW) hH hp0 hu hv hw, ?_⟩
  intro a ha haK haA R hR L hL θ lam hlam ρ γ hγ N X hX b active
  have hR0 : 0 < R := by linarith
  have hρ : 0 < ρ := mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam)
  have hρ' : ρ ≤ ρ₀ := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sourceRegularization_le_at_two 2 2 R le_rfl le_rfl hR)) (D.hc0 K hK).le
  have hLR := sourceLogScale_pos 2 R le_rfl hR
  have hT : 1 ≤ R^D.δ := Real.one_le_rpow (by linarith) D.hδ.le
  have hN := (D.cover K hK a ha haK R hR).1
  have hb : ∀ j, 0 ≤ b j := coarseIndexMassWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ (zero_le_one.trans hC)
  have hd (d : CoarseShapeIndex L hL) (i : Fin 3) : 0 < d.val i :=
    ((coarseDyadicShapes_admissible L hL d.val d.property).2.2 i).1
  let f := fun d : CoarseShapeIndex L hL =>
    Cinc*(R^D.δ)^Ap*(sourceLogScale 2 R)^Bp*(d.val 1)^(-loss) *
      coarseIncidenceMass L θ hL N γ hγ X hX 6 p b d
  have hf (d) : 0 ≤ f d := by
    have hd2 := hd d 1
    exact mul_nonneg (by positivity) (coarseIncidenceMass_nonneg _ _ _ _ _ _ _ _ p b hb d)
  refine le_trans (DChart.active_shape_sum (T:=Cinc*W*(R^D.δ)^Ap*(sourceLogScale 2 R)^Bp)
    (H:=H*R^(-(1-D.δ)/(↑(6:ℕ):ℝ))) hp0 (by positivity) (by positivity)
    hu hv hw active f hf ?_ ?_) ?_
  · rintro d ⟨F,hF,j,hsel⟩
    exact annular_power_cutoff (k:=6) (by decide) (J*((↑(6:ℕ):ℝ)+1)) R (d.val 0) D.δ
      (by positivity) hR0 (hd d 0)
      (hshort R hR L θ hL (D.hθ K hK) (D.mesh K hK).le N γ hγ ρ 1 F hF.1 hF.2 _
        hT ⟨d,j.val⟩ hsel.1 hsel.2).2
  · intro d
    have hd2 := hd d 1
    refine (mul_le_mul_of_nonneg_left (hm a ha haK haA L hL N ρ hρ hρ' X hX d (hN d))
      (show 0 ≤ Cinc*(R^D.δ)^Ap*(sourceLogScale 2 R)^Bp*(d.val 1)^(-loss) by positivity)).trans_eq ?_
    exact middleSide_resource_identity Cinc (R^D.δ) (sourceLogScale 2 R) W _ _ _ Ap Bp
      u (p-(chi 6:ℝ)-1) w loss hd2
  · simpa only [Nat.cast_ofNat] using
      (annular_dyadic_factor_identity (Cinc*W) H R (sourceLogScale 2 R) p Ap Bp D.δ u v w
        6 (mul_nonneg hinc hW) hH hR0 hLR).le

#print axioms shape_budget
end PaperII.SVChart
