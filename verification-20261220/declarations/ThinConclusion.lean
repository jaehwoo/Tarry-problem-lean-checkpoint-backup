import ThinSplit
import ThinUnionFamily

/-! I3001–3039. The comparison exponent B is fixed before the charts.
Choose the model exponent L before the defect, A after the defect, N
after A and the losses in both branches, and only then the small-fifth
exponent. All of them precede the compact support and the catalogue. -/
noncomputable section
open Set MeasureTheory RegularIntervalPreparation
open scoped Classical
namespace PaperI.Incidence
open SharpPath GlobalChart OriginalNets RegularMargin RegularSectionDifferential
open MainAssemblyDecember OriginalMomentAssembly IncSurf SurfaceAssembly GaussVolume

def NullFamilies (k : ℕ) (hQE : PublishedRealSemialgebraicity) : Prop :=
  ∀ B e b D C : ℕ, 2 ≤ B → 1 ≤ C →
    ∃ (ν : Type) (_ : Fintype ν) (NF : ν → NullChartFormat k),
      ∀ defect M : ℕ, ∃ N : ℕ, M ≤ N ∧ NullAtlas B N e b D C NF hQE defect

theorem thin_uniform
    (hBez : PublishedBivariateNonsingularBezout) (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedSemialgebraicCellDecomposition)
    (hCover : PublishedFiniteConnectedCover) (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality) (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity)
    (hPuiseux : PublishedSemialgebraicPuiseuxTail)
    (k B : ℕ) (hk : 14 ≤ k) (hB : 2 ≤ B) (hn : NullFamilies k hQE) :
    ∃ N t : ℕ, ∀ a : ℕ, ∀ {p Ap Bp Cnet : ℝ} (D : Family k p Ap Bp Cnet),
      ThinGeometry B N a t D := by
  obtain ⟨e,b,D,C,M,hC,charts⟩ := entry_charts hQE hPuiseux k B hB
  obtain ⟨L,W,T,hL,go⟩ := launch k B e b D C hB
  obtain ⟨ν,f,NF,make⟩ := hn B e b D C hB hC
  letI : Fintype ν := f
  obtain ⟨defect,run⟩ := thin_joint_uniform (by omega : 10 ≤ k) NF
    (id : GaussNormalOrder k → GaussNormalOrder k) (fun _ => L)
    hBez hDD hCAD hCell hCover hHardt hPlain hPath hQE hQuant hNash hPiece hMono
  let A := max L defect + 1
  obtain ⟨N,hN,yn⟩ := make defect (max M (T+A))
  obtain ⟨hM,hT⟩ := max_le_iff.mp hN
  obtain ⟨z,h,w,hj⟩ := run (fun m => binFormat m L A W) (fun _ => rfl) (fun _ => rfl)
  refine ⟨N,thinPower (Fintype.card ν + Fintype.card (GaussNormalOrder k)) z h w,?_⟩
  intro a p Ap Bp Cnet Y
  apply thin_of_bins hj _ Y
  exact split_inputs hPlain (fun hp hs hx => charts hp hM hs hx) go hL
    (by unfold A; omega) (by unfold A; omega) hT yn

#print axioms NullFamilies
#print axioms thin_uniform
end PaperI.Incidence
