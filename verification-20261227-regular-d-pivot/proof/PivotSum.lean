import PivotFamily
import DSummation

/-! II801 and II870. Apply the two physical sum bounds to the entire pivot mask and its restrictions. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperII.LowDegrees MeasureTheory
open scoped Classical ENNReal
namespace PaperII.DChart.Pivot

variable {p U V Z η : ℝ}

theorem pivot_annulus
    {T : Parameters 4} {m r a b v l E s : ℕ} {τ β : ℝ}
    (D : MainAssemblyDecember.Family 4 p U V Z)
    (hp : 38 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 38) (hnet : 0 ≤ Z)
    (K : Set PhysicalSpace) (hK : IsCompact K)
    {C W B : ℝ} (hB : 0 ≤ B) (e : ∀ R hR, Rule D K hK R hR)
    (he : ∀ R hR, PivotAllocation T m r a b v l E s τ β η D K hK C W B R hR (e R hR))
    (A c : ℝ) (hA : 0 ≤ A) (hc : 1 ≤ c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : PhysicalSpace → ℂ), SmoothCompactAmplitude f →
      tsupport f ⊆ K → (∀ x, ‖f x‖ ≤ A) →
      ∀ R : ℝ, ∀ hR : 2 ≤ R, ∀ z : Rule D K hK R hR,
        (∀ d Y j, z d Y j → e R hR d Y j) →
        annularSize D K hK R hR z f c ≤ ENNReal.ofReal
          (M*R^(D.δ*U/p-(1-D.δ)*(p-(chi 4:ℝ)-3)/(2*(4:ℝ)*p))*(sourceLogScale 2 R)^(V/p)) := by
  obtain ⟨M,hM,hcost⟩ := shape_budget D hp hη hq hnet K hK A B c hA hB hc
  refine ⟨M,hM,?_⟩
  intro f hf hfK hA' R hR z hz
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
  let cost := fun d : CoarseShapeIndex L hL =>
    B*(R^D.δ)^U*(sourceLogScale 2 R)^V*(d.val 1)^(-middleLoss 4 ((1+η)*(p-1)))
  have hcost₀ (d) : 0 ≤ cost d := by
    have hR₀ : 0 < R := by linarith
    have hlog := sourceLogScale_pos 2 R le_rfl hR
    have hd := ((coarseDyadicShapes_admissible L hL d.val d.property).2.2 1).1
    unfold cost
    positivity
  have hw := (D.cover K hK f hf hfK R hR).2.1
  obtain ⟨hpos,hosc⟩ := physical_sum L θ hL N γ hγ X hX ρ lam hlam K f R (R^D.δ) c p
    (by linarith) hc hf (fun F hF => hw F hF.2) cost hcost₀ z
    (fun d Y j hj => (he R hR d).2.1 Y j (hz d Y j hj))
    (fun d => (he R hR d).2.2 (z d) (fun Y _ => hz d Y))
  exact (max_le hpos hosc).trans (ENNReal.ofReal_le_ofReal (hcost f hf hfK hA' R hR))

#print axioms pivot_annulus

theorem pivot_dyadic
    {T : Parameters 4} {m r a b v l E s : ℕ} {τ β : ℝ}
    (D : MainAssemblyDecember.Family 4 p U V Z)
    (hp : 38 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 38) (hnet : 0 ≤ Z) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (K : Set PhysicalSpace) (hK : IsCompact K)
      {C W B : ℝ}, 0 ≤ B → ∀ e : ∀ R hR, Rule D K hK R hR,
      (∀ R hR, PivotAllocation T m r a b v l E s τ β η D K hK C W B R hR (e R hR)) →
      Summed D K hK e σ := by
  obtain ⟨σ,hσ,H,hH,hR,hs⟩ := family_decay D hp
  refine ⟨σ,hσ,?_⟩
  intro K hK C W B hB e he A c hA hc
  obtain ⟨M,hM,h⟩ := pivot_annulus D hp hη hq hnet K hK hB e he A c hA hc
  refine ⟨M*H,mul_nonneg hM hH.le,?_⟩
  intro f hf hK' ha z hz
  have bound (R : ℝ) (hR' : 2 ≤ R) :
      annularSize D K hK R hR' (z R hR') f c ≤ ENNReal.ofReal (M*H*R^(-σ)) := by
    refine (h f hf hK' ha R hR' _ (hz R hR')).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hR R hR') hM
  exact ⟨bound,dyadic_finite (mul_nonneg hM hH.le) hs
    (fun R hR' => annularSize D K hK R hR' (z R hR') f c) bound⟩

#print axioms pivot_dyadic
end PaperII.DChart.Pivot
