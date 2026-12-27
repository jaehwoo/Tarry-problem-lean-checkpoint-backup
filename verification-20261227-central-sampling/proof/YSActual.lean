import YSSlope

/-! I1633–1637 on the actual central path. Retain the signed factor
β in ds/dt. The quotient uRate is the signed A component before
multiplication by the signed speed. -/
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

def uRate (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 4) (y : ℝ) :=
  (A.F j).val h x (joint 4 9) y/(gaugeRate A j h x y 1)^3

def swPath (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 4) (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ : ℝ) (p : Row) (y : ℝ) :=
  let r := fun a => gaugeRate A j h x (ψ (δ*a)) 3 / gaugeRate A j h x (ψ (δ*a)) 1
  full (r 0) (r y) (yPath A j h x f ψ δ y) p

def signedField (w α β γ R m : ℝ) :=
  field (w*(R*α/β)) (w*m) (w*(α/β)) w (w*(γ/β)) (w*(1/β))

theorem swPath_zero (p : Row) : swPath A j h x f ψ δ p 0 = p := by
  simp only [swPath,yPath,based_zero,initial]

theorem actual_field (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hc : b.1.index = 4) (y : ℝ) (hy : y ∈ Icc 0 4)
    (hb : gaugeRate A j h x (ψ (δ*y)) 1 ≠ 0) (p : Row) :
    let W := gaugeRate A j h x (ψ (δ*y))
    let G := swPath A j h x f ψ δ p
    let V := signedField (σ*δ*W 1) (W 0) (W 1) (W 5) (W 3/W 1) (uRate A j h x (ψ (δ*y)))
    HasDerivWithinAt G (V (G y)) (Icc (0:ℝ) 4) y := by
  intro W G V
  let u := slotRate A j h x (ψ (δ*y))
  let v := firstRate A j h x (ψ (δ*y))
  let R := fun a => gaugeRate A j h x (ψ (δ*a)) 3 / gaugeRate A j h x (ψ (δ*a)) 1
  have hW : W 1 ≠ 0 := hb
  have hden : σ*δ*W 3 = R y*(σ*δ*W 1) := by
    change _ = W 3/W 1*_
    field_simp
    ring
  have hd := swapped_field (y_system S hc) hy (slope_deriv S y hy hb) hden p (R 0)
  have hm : uRate A j h x (ψ (δ*y)) =
      (slope u v - R y^2*W 0)/W 1 := (quotient_identity u v hW).symm
  have he : V = field (R y*(σ*δ*W 0)) (σ*δ*slope u v - R y^2*(σ*δ*W 0))
      (σ*δ*W 0) (σ*δ*W 1) (σ*δ*W 5) (σ*δ) := by
    unfold V signedField
    rw [hm]
    change field (σ*δ*W 1*(R y*W 0/W 1)) _ _ _ _ _ = _
    have compress (a : ℝ) : σ*δ*W 1*(a/W 1) = σ*δ*a := by field_simp; ring
    rw [compress,compress,compress,compress,compress]
    ring_nf
  rw [he]
  exact hd

#print axioms swPath_zero
#print axioms actual_field
end PaperII.YChart.Swap

