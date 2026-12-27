import YCalibratedMinor
import YSMeshData
import YSMoves
import YPhysicalBudget
import YCommonLevels
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span ScaledSlot)
open PaperII.FChart (firstRate)
namespace PaperII.YChart.Swap

open PaperI.SamplingScaling PaperII.AChart
open scoped Classical

theorem actual_samples :
    ∃ (k b₀ : ℕ), ∀ b ≥ b₀, ∃ β : ℝ, ∀ {P K C N H : ℝ} {J : CoefficientSpace 4},
    2 ≤ P → 1 ≤ H → 8 ≤ P^b → C+1 ≤ P^b →
    MeshData J H K N C (P^b) (P^k)⁻¹ →
    let B := P^b
    ∃ R V W, (1 ≤ R ∧ R ≤ B*H) ∧ (1 ≤ V ∧ V ≤ B*H) ∧
      (1 ≤ W ∧ W ≤ B*H) ∧ R*V ≤ B*H ∧ B^9 ≤ V*W/H ∧
      ∃ signs, PhysicalSamples P K β (B^12000) H R V W (N^10) J (commonLevels B H N signs) := by
  obtain ⟨k,d₀,_,h⟩ := calibrated_minor
  obtain ⟨b₀,hb₀⟩ := pow_unbounded_of_one_lt d₀ (by norm_num : (1:ℝ) < 2)
  refine ⟨k,b₀,?_⟩
  intro b hb
  obtain ⟨β,hβ⟩ := y_alternative b
  refine ⟨β,?_⟩
  intro P K C N H J hP hH hB hC hm B
  have hd : d₀ ≤ B := hb₀.le.trans ((pow_le_pow_left₀ (by norm_num) hP b₀).trans
    (pow_le_pow_right₀ (by linarith) hb))
  obtain ⟨b',M,q,A,j,i,x,ψ,σ,f,I,e,hy⟩ := hm
  dsimp only at hy
  obtain ⟨_,ht,hR,hR',hV,hV',hW,hW',hu,hw,_,_,a,θ,m,ha,hk,d,T,X,Y,Z,_,_,_,_,hs,hτ,
    hT,_,hclose,hwin,h0,hbox⟩ := hy
  refine ⟨_,_,_,⟨hR,hR'⟩,⟨hV,hV'⟩,⟨hW,hW'⟩,(div_le_iff₀ (by linarith : 0 < H)).mp hu,hw,?_⟩
  let Q := gaugeRate A j i x (ψ 0) 1+(f 0 0+slotRate A j i x (ψ 0) 2)*gaugeRate A j i x (ψ 0) 3
  obtain ⟨s,he⟩ := level_tag H N Q ha ht.sign
  refine ⟨s,?_⟩
  rw [he]
  refine ⟨_,hwin,?_,h0,hbox⟩
  have hx := h P hP (f:=f) hH hW hB hd ha hk hs hT hclose
  exact hβ P β hP le_rfl C _ T hT ht.initial (by rwa [add_comm]) hτ hx

#print axioms actual_samples
end PaperII.YChart.Swap

