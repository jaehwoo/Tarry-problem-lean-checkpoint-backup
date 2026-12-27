import YSPropagator
import YSActual

/-! I1645, I1660–1665. Signed diagonal conjugation for the actual
row path. No component of its generator is discarded. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span ScaledSlot)
open PaperII.FChart (firstRate)
namespace PaperII.YChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 4} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 4} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

def scale (X Y Z : ℝ) (p : Row) : Row := ![X*p 0,Y*p 1,Z*p 2,p 3]

theorem scaled_zero {X Y Z : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (p : Row) : scale X Y Z (scale X⁻¹ Y⁻¹ Z⁻¹ p) = p := by
  ext i
  fin_cases i <;> simp [scale,← mul_assoc,hX,hY,hZ]

theorem scaled_deriv {X Y Z p q u d g k y : ℝ} {F : ℝ → Row}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (h : HasDerivWithinAt F (field p q u d g k (F y)) (Icc (0:ℝ) 4) y) :
    HasDerivWithinAt (fun a => scale X Y Z (F a))
      (field p (q*Y/X) (u*X/Y) (d*Z/Y) (g/Z) (k/X) (scale X Y Z (F y)))
        (Icc (0:ℝ) 4) y := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · convert ((hasDerivWithinAt_pi.mp h 0).const_mul X) using 1
    simp [scale,field]
    field_simp
    ring
  · convert ((hasDerivWithinAt_pi.mp h 1).const_mul Y) using 1
    simp [scale,field]
    field_simp
    ring
  · convert ((hasDerivWithinAt_pi.mp h 2).const_mul Z) using 1
    simp [scale,field]
    field_simp
    ring
  · convert (hasDerivWithinAt_pi.mp h 3) using 1
    simp [scale,field]
    field_simp
    ring

def normalized (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 4) (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ X Y Z : ℝ) (p : Row) (s : ℝ) :=
  scale X Y Z (swPath A j h x f ψ δ (scale X⁻¹ Y⁻¹ Z⁻¹ p) s)

def localError (a ε X Y Z w α β γ D m : ℝ) : Prop :=
  Errors ε (w*(D/β)*α) (w*β*m*Y/X-a) (w*α*X/Y)
    (w*β*Z/Y-1) (w*γ/Z-1) (w/X-(1-a))

theorem compared_actual {X Y Z a : ℝ}
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hc : b.1.index = 4)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (ha : a = 0 ∨ a = 1) (he : 0 ≤ ε) (hle : 65536*ε ≤ 1)
    (hb : ∀ y ∈ Icc (0:ℝ) 4,
      let W := gaugeRate A j h x (ψ (δ*y))
      W 1 ≠ 0 ∧ localError a ε X Y Z (σ*δ) (W 0) (W 1) (W 5) (W 3)
        (uRate A j h x (ψ (δ*y))))
    (p : Row) (s : ℝ) (hs : s ∈ Icc 0 4) :
    ‖normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ 4194304*ε*‖p‖ := by
  refine propagator ha he hle (g := normalized A j h x f ψ δ X Y Z p)
    ?_ ?_ s hs
  · intro y hy
    obtain ⟨hn,hu⟩ := hb y hy
    refine ⟨_,_,_,_,_,_,scaled_deriv hX hY hZ
      (actual_field S hc y hy hn (scale X⁻¹ Y⁻¹ Z⁻¹ p)),?_⟩
    let W := gaugeRate A j h x (ψ (δ*y))
    have hn' : W 1 ≠ 0 := hn
    have compress (u : ℝ) : σ*δ*W 1*(u/W 1) = σ*δ*u := by field_simp;ring
    have hp : σ*δ*W 1*(W 3/W 1*W 0/W 1) = σ*δ*(W 3/W 1)*W 0 := by
      rw [compress,mul_assoc (σ*δ) (W 3/W 1)]
    change Errors ε (σ*δ*W 1*(W 3/W 1*W 0/W 1)) _ (σ*δ*W 1*(W 0/W 1)*X/Y) _
      (σ*δ*W 1*(W 5/W 1)/Z-1) (σ*δ*W 1*(1/W 1)/X-(1-a))
    simp only [hp,compress,mul_one]
    exact hu
  · simp only [normalized,swPath_zero,scaled_zero hX hY hZ]

#print axioms scaled_zero
#print axioms scaled_deriv
#print axioms compared_actual
end PaperII.YChart.Swap

