import SXData

/-! II1333. In the R model, the selected row (1,xz⁵) is present only
for R₄ and the row (0,yz⁵) only for M_d. -/
namespace PaperII.SRChart
open PaperI

local instance : DecidableEq (MonomialIndex 6) := by
  unfold MonomialIndex
  infer_instance

theorem different_terminal_rows :
    SVChart.literalRows .R4 40 = (⟨1,by decide⟩, SVChart.inputIndex 62) ∧
    (∀ i : Fin 83, literalRows .Md i ≠ (⟨1,by decide⟩, SVChart.inputIndex 62)) ∧
    literalRows .Md 16 = (⟨0,by decide⟩, SVChart.inputIndex 56) ∧
    (∀ i : Fin 83, SVChart.literalRows .R4 i ≠ (⟨0,by decide⟩, SVChart.inputIndex 56)) := by
  decide +kernel

theorem terminal_distinction :
    SVChart.Cert.R4.rx = (exponents .Md 0) + 1 ∧
    SVChart.Cert.R4.ry + 1 = exponents .Md 1 ∧
    SVChart.Cert.R4.rz = exponents .Md 2 ∧
    SVChart.expectedQ .R4 = 3 * expectedQ .Md := by decide +kernel

#print axioms different_terminal_rows
#print axioms terminal_distinction
end PaperII.SRChart
