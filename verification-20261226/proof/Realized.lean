import SheetBounds
import UpperCompRestore
import ThinBoxes
import BufferedSheets
import BufferRates
import FromOuter
import RegularPlanar
import ThinPivotSheet
import SlopeSmooth

/-! I906–927. Use one finite labeling scheme for each normal order.
An arbitrary index family keeps its original keys and witnesses. -/
noncomputable section
namespace PaperI.Incidence
open Set Metric FullParentCore FullParentCore.Planar BoundedCharacteristic GaussNull OriginalNets
open CommonNullAssignment ThinSource CollarH3
open scoped Classical ContDiff

abbrev Orders (k : ℕ) := ↥(Finset.Icc 2 (k/2))

structure SheetPlan (k m : ℕ) where
  L : ℕ
  K : ℕ
  G : ℕ
  Ca : ℝ
  Cp : ℝ
  bound : ℕ
  colors : Palette k (m-1)

abbrev SheetPlan.Color {k m : ℕ} (S : SheetPlan k m) :=
  Fin S.colors.u → Option (Fin S.colors.v)

def SheetPlan.Ready {k m : ℕ} (S : SheetPlan k m) (e b D B defect N : ℕ) : Prop :=
  1 ≤ S.Ca ∧ 1 ≤ S.Cp ∧
  ∀ {C : ℕ} {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}
    (X : BinDomain d ℓ labels P Λ fixed),
    let H := P^S.L
    let a := H⁻¹
    let lo := fun i => a*d i
    let hi := fun i => H*d i
    let n := m-1
    let δ := (P^(S.K+(defect+11)))⁻¹
    let T := coreRQCoordinateCeiling P (d 0/4) (S.L+6)
    let Ws := coreSafeThresholds k X.frame H T (1+P^5) 1 a S.Cp lo hi
    let Wo := coreOuterEnlargement Ws (P^S.G)⁻¹ lo
    let Q := quantifiedSplitCoreRelation n 0 X.frame Ws H T (P^5) δ (rqCoreSource k X.frame H a lo hi)
    δ ≤ (P^defect)⁻¹ ∧ 0 < Wo.pivot ∧
    OriginalNullLocalScaleInput P P 1 (P^5) δ (1/4) 2 (1/4) 0 3 1 1 0 (S.K+4) 2 1 ∧
    HasCoreBorelRoots Q n 0 X.frame Ws H (P^5) ∧
    ∀ (F : CoefficientSpace k) (ι : Type) (j : ι → ↥labels)
      (w : ∀ i, ChartWitness e b D C B N P (normalizedState ℓ F (fixed (j i).val))),
      (∀ i, (w i).root.m = m) →
      (∀ i, NullChartAt (w i).actual.graph 0 (P^b) ((P^e)⁻¹)) →
      let g := fun i => originalUpperAffineComp (fixed (j i).val) (w i).nullLift
      (∀ i, ‖(w i).nullLift‖ ≤ H ∧ g i ∈ projectionFiber (projectionDomain Q) F) ∧
      ∃ Z : ι → Box (S.colors.data F) (20*(1+P^5)),
        Buffered F n 0 X.frame Wo H (P^5) δ S.Ca S.Cp (1/2) a
          (P^(2*(S.L+6)+5)) (P^(S.K+4)*δ) (P^((S.L+6)+2)) g Z ∧
        ∀ c : S.Color, NullSheetData m F (outer Z c) (fun p => glued Z c p 2) (slope Z c)
          P S.bound S.bound ∧
          ContDiffOn ℝ ∞ (slope Z c) (outer Z c) ∧
          ContDiffOn ℝ ∞ (PaperII.QuarticConnection.nullRate (slope Z c)) (outer Z c) ∧
          (∀ p ∈ closure (core Z c), p ∈ outer Z c ∧ HasACBuffer (outer Z c) (slope Z c) p (P^5)) ∧
          ∀ p ∈ outer Z c, Rates (slope Z c) p (P^(S.K+4)*δ) (P^((S.L+6)+2))

theorem simultaneous_plans {k e b D B : ℕ}
    (hp : ∀ m, 2 ≤ m → m ≤ k/2 →
      ∃ S : SheetPlan k m, ∀ defect, ∃ M, ∀ N, M ≤ N → S.Ready e b D B defect N) :
    ∃ S : ∀ m : Orders k, SheetPlan k m.val,
      ∀ defect R : ℕ, ∃ N : ℕ, R ≤ N ∧
        ∀ N' ≥ N, ∀ m, (S m).Ready e b D B defect N' := by
  have h (m : Orders k) :=
    hp m.val (Finset.mem_Icc.mp m.property).1 (Finset.mem_Icc.mp m.property).2
  choose S hS using h
  refine ⟨S,?_⟩
  intro defect R
  choose M hM using fun m => hS m defect
  refine ⟨max R (Finset.univ.sup M),le_max_left _ _,?_⟩
  intro N hN m
  exact hM m N (le_trans (Finset.le_sup (f:=M) (Finset.mem_univ m))
    ((le_max_right _ _).trans hN))

#print axioms SheetPlan
#print axioms SheetPlan.Ready
#print axioms simultaneous_plans
end PaperI.Incidence

namespace PaperI.Incidence
open Set Metric FullParentCore FullParentCore.Planar BoundedCharacteristic GaussNull OriginalNets
open CommonNullAssignment ThinSource CollarH3
open scoped Classical ContDiff

theorem null_planar_uniform {k B e b D : ℕ} (hB : 2 ≤ B)
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    (hQE : PublishedRealSemialgebraicity) (hPlain : PublishedSemialgebraicHardtTriviality)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPath : PublishedSemialgebraicPathConnectedness) :
    ∃ S : ∀ m : Orders k, SheetPlan k m.val,
      ∀ defect R : ℕ, ∃ N : ℕ, R ≤ N ∧
        ∀ N' ≥ N, ∀ m, (S m).Ready e b D B defect N' := by
  obtain ⟨L,hL⟩ := null_lifted_boxes (k:=k) (e:=e) (b:=b) (D:=D) hB hIFT hCauchy hQE hPlain
  apply simultaneous_plans
  intro m hm hk
  have hn : 1 ≤ m-1 := by omega
  obtain ⟨A⟩ := palette_exists k hn hCell hHardt hQE hPath
  obtain ⟨Ca,Cp,ha,hp,K,G,run⟩ := hL m hm hk
  obtain ⟨M₀,h₀⟩ := run 0
  have hG : L+2 ≤ G := by
    apply gap_of_bin
    intro d ℓ labels P Λ fixed X
    exact (h₀ (C:=0) (N:=M₀) le_rfl X).2.1
  obtain ⟨a₀,hwin⟩ := sheet_bounds k L hp
  obtain ⟨l,hjet⟩ := sheets_on_buffer k a₀
  refine ⟨⟨L,K,G,Ca,Cp,l,A⟩,?_⟩
  intro defect
  obtain ⟨M,hM⟩ := run defect
  refine ⟨M,?_⟩
  intro N hN
  refine ⟨ha,hp,?_⟩
  intro C d ℓ labels P Λ fixed X H a lo hi n δ T Ws Wo Q
  obtain ⟨hd,hw,hscale,hroots,hf⟩ := hM (C:=C) hN X
  refine ⟨hd,hw,hscale,hroots,?_⟩
  intro F ι j w horder hsmall g
  have useLift (i : ι) := (hf F).2 (j i) (w i) (horder i) (hsmall i)
  refine ⟨fun i => ⟨(useLift i).1,(useLift i).2.1⟩,?_⟩
  have hreg := palette_covers (F:=F) (q:=0) (Q:=X.frame) (H:=H) (W:=Wo) A hn hw
  have hp1 := one_le_two.trans X.base
  have hbox (i : ι) :
      ∃ (V : CoreModelDatum k) (f : Fin 3 → ℝ) (r s : OriginalComplexNullParameters → ℂ),
        CoreOriginalInnerAt V F n H δ (g i) ∧
        OriginalModelBoxResult (originalUpperCoefficientPullback F (g i)) V.phase n 2
          V.r V.B V.gamma H (1+P^5) δ Ca Cp (1/2)
          (originalModelBoxPhysicalCenter 0 X.frame (g i))
          (originalModelBoxPhysicalFrame X.frame (g i)) f a r s ∧
        ∀ p, originalFrameModelParameters V.gamma (g i) p ∈ ball 0 (20*(1+P^5)) →
          let z := originalFrameModelChart (g i) V.r V.B V.gamma r s p
          CoreOuterFrame F n 0 X.frame Wo H z ∧ |z 3-g i 3| ≤ P^(2*(L+6)+5) ∧
            originalFrameRateControl (g i) V.gamma s p (P^(K+4)*δ) (P^((L+6)+2)) := by
    obtain ⟨V,hinner,_,f,r,s,hmod,houter⟩ := (useLift i).2.2.2
    exact ⟨V,f,r,s,hinner,hmod,houter⟩
  obtain ⟨Z,hZ⟩ := model_family (g:=g) (A.data F) hn (one_le_pow₀ hp1)
    (pow_nonneg (zero_le_one.trans hp1) 5) hreg hbox
  refine ⟨Z,hZ,?_⟩
  intro c
  obtain ⟨hπ,hs⟩ := hwin X.frame T lo hi hG X.base
  obtain ⟨hdata,hslope,hrate,hbuf⟩ := hjet hm hk X.base (le_refl l) hπ hs hZ c
  exact ⟨hdata,hslope,hrate,hbuf,hZ.rates c⟩

#print axioms null_planar_uniform
end PaperI.Incidence
