import HERows
import HEEntries

/-! II1455 and II1477. The complete minor on the saved rows, with sample
times zero-based as in the certificate. -/
namespace PaperII.Finite78
open PaperI

noncomputable def sampleMatrix (k i : ℕ) (g : ℕ → Fin 6 → ℝ) :
    Matrix (Fin (size78 k)) (Fin (size78 k)) ℝ :=
  fun r j => SamplingScaling.entry k (SamplingScaling.sourceShift (g (literalRows k i r).1))
    (SamplingScaling.sourceLinear (g (literalRows k i r).1)) (literalRows k i r).2 (inputIndex k j)

end PaperII.Finite78
