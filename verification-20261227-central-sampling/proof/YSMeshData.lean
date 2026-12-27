import YSJoint

/-! One tuple with common H, K, N, conditioning and tolerance.
The correction, clock, axes and grid may depend on the coefficient. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span ScaledSlot)
open PaperII.FChart (firstRate)
namespace PaperII.YChart.Swap

open PaperI.SamplingScaling

def MeshData (J : CoefficientSpace 4) (H K N C B ε : ℝ) : Prop :=
  ∃ (b : Five 4) (M : ℝ) (q : Fin 5 → ℝ) (A : Sheet b K M q)
    (j : Fin 6) (h : Fin (A.F j).C.count) (x : Base 4) (ψ : ℝ → ℝ)
    (σ : ℝ) (f : ℝ → Gp) (I : Set ℝ) (e : ℕ),
    let G := gaugeRate A j h x (ψ 0)
    let v := uRate A j h x (ψ 0)
    let Q := G 1+(f 0 0+slotRate A j h x (ψ 0) 2)*G 3
    let R := max 1 (gaugeSpan A j h x e I 0)
    let V := max 1 (gaugeSpan A j h x e I 3)
    let W := gaugeSpan A j h x e I 5
    let u := exactSize A j h x e I
    H = (2:ℝ)^e ∧ YTrace K H J σ f ∧
    1 ≤ R ∧ R ≤ B*H ∧ 1 ≤ V ∧ V ≤ B*H ∧ 1 ≤ W ∧ W ≤ B*H ∧
    R*V/H ≤ B ∧ B^9 ≤ V*W/H ∧ 0 ≤ u ∧ u ≤ B^4 ∧
    ∃ a θ m, Branch B (u*W) a θ ∧ Kind m a ∧
        ∃ d T X Y Z, 0 < d ∧ d ≤ θ*H ∧ θ*H ≤ C*d ∧
          Axes B θ W u (σ*d) (G 1) (G 5) v a X Y Z ∧
          Signed A j h x ψ d B H W u a X Y Z ∧
          (∀ y ∈ Icc (0:ℝ) 4, |slotRate A j h x (ψ (d*y)) 2| ≤ C) ∧
          TimeGrid ε T ∧ (∀ i : ℕ, i ≤ 3 → f (d*T i) 1 = f 0 1+σ*GridSign Q*(θ*H/N)*i) ∧
          let g := swPath A j h x f ψ d
          let h := picked .Md f d T
          FullClose m ε
            (fun i => conjugateLinear (invScale X Y Z) (linearSamples m g T i))
            (fun i => conjugateShift (invScale X Y Z) (shiftSamples m g T i)) ∧
          Window K J h ∧ h 0 = 0 ∧
          ∀ j : Fin 3, Inside H R V W (N^10) (h j.succ) ∧
            |h j.succ 1-σ*GridSign Q*(θ*H/N)*((j.val:ℝ)+1)| ≤ 1/2

end PaperII.YChart.Swap

