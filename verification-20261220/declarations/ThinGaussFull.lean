import ThinLaunch
import ThinGaussInput
import ThinUnionGauss

/-! I818–835 and I3018–3035. Obtain the assignment and fixed-key
tail for the entire actual large-curvature branch in the bin. No
GaussChartInput or NullChartInput is part of the hypotheses. -/
noncomputable section
namespace PaperI.Incidence
open SurfaceAssembly OriginalNets GaussVolume GaussNull
open scoped Classical ENNReal

def largeBranch (k B N e b D C : ℕ) (ℓ : Fin 3 → ℝ)
    (labels : Finset ℕ) (P : ℝ) (fixed : ℕ → Gp) (H : CoefficientSpace k) (i : ↥labels) : Prop :=
  ∃ w : ChartWitness e b D C B N P (normalizedState ℓ H (fixed i.val)),
    chartPivotBound (P^b) ((P^e)⁻¹) ≤ |originalGaussR w.actual.graph 0|

theorem gauss_entire {k B e b D C : ℕ} (hk : 10 ≤ k) (hB : 2 ≤ B)
    (hBez : PublishedBivariateNonsingularBezout) (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition) (hCell : PublishedSemialgebraicCellDecomposition)
    (hCover : PublishedFiniteConnectedCover) (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPlain : PublishedSemialgebraicHardtTriviality) (hPath : PublishedSemialgebraicPathConnectedness)
    (hQE : PublishedRealSemialgebraicity) (hQuant : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) :
    ∃ M t : ℕ, ∀ {N : ℕ}, M ≤ N → ∀ {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ}
      {fixed : ℕ → Gp}, BinDomain d ℓ labels P Λ fixed →
      ∃ A : ThinAssignment k labels (P^t*(1+Real.log P+Real.log (d 0)⁻¹)^t) (P^t*Λ),
        (∀ F j, largeBranch k B N e b D C ℓ labels P fixed F j →
          ∃ u ∈ A.pieces F, j ∈ u.2) ∧
        ∀ j L W, 1 ≤ W → W ≤ L → coefficientMeasure k (A.event fixed j L W) ≤
          ENNReal.ofReal (P^t*(L*W)^(-((chi k:ℝ)+7/2))*(L/W)^(-(1/2:ℝ))) := by
  obtain ⟨L,W,T,hC,go⟩ := launch k B e b D C hB
  obtain ⟨r,run⟩ := thin_gauss_family hk (id : GaussNormalOrder k → GaussNormalOrder k)
    (fun _ => L) hBez hDD hCAD hCell hCover hHardt hPlain hPath hQE hQuant hNash hPiece hMono
  let A := max L r+1
  have ha : L+1 ≤ A := by unfold A; omega
  obtain ⟨z,h,w,hj⟩ := run (fun m => binFormat m L A W) (fun _ => rfl) (fun _ => rfl)
  refine ⟨T+A,thinPower (Fintype.card (GaussNormalOrder k)) z h w,?_⟩
  intro N hn d ℓ labels P Λ fixed X
  let Z := fun m : GaussNormalOrder k => (X.gaussSetup m W ha).input hQE hPlain X.base
  have hc (m : GaussNormalOrder k) := hj m labels (Λ:=Λ) X.base (X.pos 0) fixed (Z m)
    le_rfl le_rfl (pivot_defect (L:=L) (A:=A) (d:=r) X.base (by unfold A; omega))
  unfold ThinReady at hc
  choose Y hY using hc
  apply ThinCover.bundle (n:=Fintype.card (GaussNormalOrder k)) (z:=z) (h:=h) (w:=w)
    X.base (X.pos 0) (X.upper 0) X.nonneg
  refine ⟨_,Finset.univ,Y,by simp,?_⟩
  rintro F j ⟨v,hl⟩
  let m : GaussNormalOrder k := ⟨v.root.m,Finset.mem_Icc.mpr ⟨v.root.lower,v.root.upper⟩⟩
  exact ⟨m,Finset.mem_univ _,hY m F j ⟨go hn X F j v hl ha,X.gauss_point (W:=W) m ha v hC hl⟩⟩

#print axioms largeBranch
#print axioms gauss_entire
end PaperI.Incidence
