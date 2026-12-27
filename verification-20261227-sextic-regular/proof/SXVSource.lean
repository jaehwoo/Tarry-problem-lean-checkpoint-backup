import SXVHeight
import PaidPhysical

/-! II1285–1301 and II1407. The source family supplies uniform preparation on its
original low-linear selection. Neither of the two constants depends on the
annular radius, the coarse shape, or the linear cutoff. -/
noncomputable section
open PaperI PaperI.Incidence PaperI.MainAssemblyDecember MeasureTheory
namespace PaperII.SVChart

theorem source_prepared_at {p Ap Bp Cnet : ℝ}
    (D : MainAssemblyDecember.Family 6 p Ap Bp Cnet) (K : Set PhysicalSpace) (hK : IsCompact K) :
    ∃ C W : ℝ, 2 ≤ C ∧ 0 < W ∧ ∀ R : ℝ, ∀ hR : 2 ≤ R,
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
      ∀ d : CoarseShapeIndex L hL, ∀ T : ℝ, 1 ≤ T →
        L ≤ d.val 0 ∧ d.val 0 ≤ 1 ∧ 0 < d.val 1 ∧
        2 ≤ C*T ∧ 0 ≤ W*(sourceLogScale 2 R)^3 ∧ 0 < θ ∧ θ ≤ 1 ∧
        PreparedAt d (N d) γ hγ X hX (coefficientAnnulus 6 R)
          (fun F j => CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam F T j)
          (C*T) (W*(sourceLogScale 2 R)^3) := by
  obtain ⟨C,W,hC,hW,h⟩ := source_prepared_uniform_data D K hK
  refine ⟨C,W,hC,hW,?_⟩
  intro R hR L hL θ lam hlam ρ γ hγ N X hX d T hT
  obtain ⟨hd,hd1,q,g,A,hf,hpack,hstop⟩ := h R hR d
  have hd₂ := ((coarseDyadicShapes_admissible L hL d.val d.property).2.2 1).1
  have hP := hC.trans (le_mul_of_one_le_right (by linarith) hT)
  have hΛ := mul_pos hW (pow_pos (sourceLogScale_pos 2 R le_rfl hR) 3)
  have hθ : D.θ K hK ≤ 1 := by linarith [D.mesh K hK]
  exact ⟨hd,hd1,hd₂,hP,hΛ.le,D.hθ K hK,hθ,q,g,A,hf,hpack,hstop T hT⟩

#print axioms source_prepared_at
end PaperII.SVChart
