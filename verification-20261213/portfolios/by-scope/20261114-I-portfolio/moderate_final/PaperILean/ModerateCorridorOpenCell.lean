import PaperILean.ModerateCorridorClosedGraph
import PaperILean.CorridorBandBasePartition

/-! The actual open vertical cell supplies the fixed midpoint and width graphs
and the caps used internally in its original indexed packing. -/
noncomputable section
open Set Filter FirstOrder
open scoped Topology
namespace PaperI.ModerateCorridor
open PaperI.BoundedCharacteristic PaperI.CorridorBands
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev SideGraph (α : Type) := Set (((α ⊕ Unit) ⊕ Unit) → ℝ)

/-- The two actual endpoint graphs of each jointly specified vertical cell. -/
def SideReadout {α : Type} (G : SideGraph α) (p : α → ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ z ∈ Ioo a b, ∀ y, Sum.elim (Sum.elim p (fun _ => z)) (fun _ => y) ∈ G ↔ y = f z

def cellCurveGraphs {α : Type} (L R : SideGraph α) : Fin 4 → Set ((α ⊕ Fin 2) → ℝ) :=
  ![asScalarGraph L, asScalarGraph R, asScalarGraph (endpointMeanDiffGraph L R false),
    asScalarGraph (endpointMeanDiffGraph L R true)]

theorem cellCurveGraphs_definable {α : Type} [Finite α] {L R : SideGraph α}
    (hL : (univ : Set ℝ).Definable Language.ring L)
    (hR : (univ : Set ℝ).Definable Language.ring R) (i : Fin 4) :
    (univ : Set ℝ).Definable Language.ring (cellCurveGraphs L R i) := by
  fin_cases i
  · exact asScalarGraph_definable hL
  · exact asScalarGraph_definable hR
  · exact asScalarGraph_definable (endpointMeanDiffGraph_definable hL hR false)
  · exact asScalarGraph_definable (endpointMeanDiffGraph_definable hL hR true)

theorem cellCurveGraphs_readout {α : Type} {L R : SideGraph α} {p : α → ℝ}
    {l r : ℝ → ℝ} {a b : ℝ} (hL : SideReadout L p l a b) (hR : SideReadout R p r a b)
    (i : Fin 4) (z : ℝ) (hz : z ∈ Ioo a b) (y : ℝ) :
    Sum.elim p ![z,y] ∈ cellCurveGraphs L R i ↔ y = displayedCurves l r i z := by
  fin_cases i
  · exact hL z hz y
  · exact hR z hz y
  · have he := endpointMeanDiffGraph_realize L R (Sum.elim p (fun _ => z)) false (hL z hz) (hR z hz) y
    change (_ ↔ y = (r z + l z)/2) at he
    rw [add_comm] at he
    exact he
  · have he := endpointMeanDiffGraph_realize L R (Sum.elim p (fun _ => z)) true (hL z hz) (hR z hz) y
    change (_ ↔ y = (r z + -l z)/2) at he
    rw [← sub_eq_add_neg] at he
    exact he

private theorem open_graph_uniform_format (hQE : PublishedRealSemialgebraicity)
    {α : Type} [Finite α] (L R : SideGraph α)
    (hL : (univ : Set ℝ).Definable Language.ring L)
    (hR : (univ : Set ℝ).Definable Language.ring R) :
    ∃ s D : ℕ, ∀ {a b : ℝ} {l r : ℝ → ℝ} (p : α → ℝ),
      SideReadout L p l a b → SideReadout R p r a b →
      ∀ i, GraphFormat s D (displayedCurves l r i) (Ioo a b) := by
  classical
  have hf (i : Fin 4) := hasPolynomialSignDescription_uniform_fiber_sign_format
    (hQE.finite_sign_description _ (cellCurveGraphs_definable hL hR i))
  choose s D hF using hf
  refine ⟨Finset.univ.sup s,Finset.univ.sup D,?_⟩
  intro a b l r p hl hr i
  obtain ⟨A,hA,hD,hdet⟩ := hF i p
  exact ⟨A,_,hA.trans (Finset.le_sup (Finset.mem_univ i)),
    fun q hq => (hD q hq).trans (Finset.le_sup (Finset.mem_univ i)),hdet,
    cellCurveGraphs_readout hl hr i⟩

private theorem closed_interval_maps {a b : ℝ} {f : ℝ → ℝ} {u v : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (h : MapsTo f (Ioo a b) (Icc u v)) :
    MapsTo f (Icc a b) (Icc u v) := by
  have hh := h.closure_of_continuousOn (by rwa [closure_Ioo hab.ne])
  rwa [closure_Ioo hab.ne,isClosed_Icc.closure_eq] at hh

structure CappedCell (a b w T : ℝ) (l r : ℝ → ℝ) (K : ℕ) where
  left : ℝ → ℝ
  right : ℝ → ℝ
  left_eq : EqOn left l (Ioo a b)
  right_eq : EqOn right r (Ioo a b)
  left_cont : ContinuousOn left (Icc a b)
  right_cont : ContinuousOn right (Icc a b)
  sizes : ∀ z ∈ Icc a b, |left z| ≤ T ∧ |right z| ≤ T ∧ |z| ≤ T
  width : ∀ z ∈ Icc a b, w ≤ corridorWidth left right z ∧ corridorWidth left right z ≤ 2*w
  subdivision : RegularSubdivision a b left right K

theorem CappedCell.midpoint_eq {a b w T : ℝ} {l r : ℝ → ℝ} {K : ℕ}
    (C : CappedCell a b w T l r K) : EqOn (corridorMid C.left C.right) (corridorMid l r) (Ioo a b) := by
  intro z hz
  simp only [corridorMid,C.left_eq hz,C.right_eq hz]

theorem CappedCell.original_graph {a b w T : ℝ} {l r : ℝ → ℝ} {K : ℕ}
    (C : CappedCell a b w T l r K) : graphCorridor a b C.left C.right = graphCorridor a b l r := by
  ext p
  constructor <;> intro hp
  · exact ⟨hp.1,by simpa only [C.left_eq hp.1,C.right_eq hp.1] using hp.2⟩
  · exact ⟨hp.1,by simpa only [C.left_eq hp.1,C.right_eq hp.1] using hp.2⟩

theorem CappedCell.closed_graph {a b w T : ℝ} {l r : ℝ → ℝ} {K : ℕ}
    (C : CappedCell a b w T l r K) (hab : a < b) (hw : 0 < w) :
    closedGraphCorridor a b C.left C.right = closure (graphCorridor a b l r) := by
  rw [← C.original_graph]
  have hS : ∀ z ∈ Icc a b, C.left z < C.right z := by
    intro z hz
    have h := (C.width z hz).1
    dsimp [corridorWidth] at h
    linarith
  exact (closure_graphCorridor hab C.left_cont C.right_cont
    (fun z hz => hS z (Ioo_subset_Icc_self hz)) (fun z hz => (hS z hz).le)).symm

/-- Bounded actual open graphs give uniformly many regular pieces, including
when original endpoints have to be filled by their one-sided limits. -/
theorem capped_cell_subdivision (hc : PublishedFiniteConnectedCover)
    (hh : PublishedSemialgebraicHardtTriviality) (hq : PublishedRealSemialgebraicity)
    (hn : PublishedOneVariableNashRegularity) (hp : PublishedPiecewiseNashExtensions)
    {α : Type} [Finite α] (L R : SideGraph α)
    (hL : (univ : Set ℝ).Definable Language.ring L)
    (hR : (univ : Set ℝ).Definable Language.ring R) :
    ∃ K : ℕ, ∀ {a b w T : ℝ} {l r : ℝ → ℝ} (p : α → ℝ), a < b →
      ContinuousOn l (Ioo a b) → ContinuousOn r (Ioo a b) →
      (∀ z ∈ Ioo a b, |l z| ≤ T ∧ |r z| ≤ T ∧ |z| ≤ T) →
      (∀ z ∈ Ioo a b, w ≤ corridorWidth l r z ∧ corridorWidth l r z ≤ 2*w) →
      SideReadout L p l a b → SideReadout R p r a b → Nonempty (CappedCell a b w T l r K) := by
  obtain ⟨s,D,hF⟩ := open_graph_uniform_format hq L R hL hR
  obtain ⟨s',D',hClosed⟩ := continuous_cap_uniform_format hq s D
  obtain ⟨K,hK⟩ := exists_regular_subdivision hc hh hq hn hp s' D'
  refine ⟨K,?_⟩
  intro a b w T l r p hab hl hr hs hw hGl hGr
  let l' := extendFrom (Ioo a b) l
  let r' := extendFrom (Ioo a b) r
  have hle : EqOn l' l (Ioo a b) := extendFrom_extends hl
  have hre : EqOn r' r (Ioo a b) := extendFrom_extends hr
  have hlc : ContinuousOn l' (Icc a b) :=
    bounded_graph_cap_extension hc hh hq hn hab hl (fun z hz => (hs z hz).1) (hF p hGl hGr 0)
  have hrc : ContinuousOn r' (Icc a b) :=
    bounded_graph_cap_extension hc hh hq hn hab hr (fun z hz => (hs z hz).2.1) (hF p hGl hGr 1)
  have hce (i : Fin 4) : EqOn (displayedCurves l' r' i) (displayedCurves l r i) (Ioo a b) := by
    intro z hz
    fin_cases i
    · exact hle hz
    · exact hre hz
    · change (l' z + r' z)/2 = (l z + r z)/2
      rw [hle hz,hre hz]
    · change (r' z - l' z)/2 = (r z - l z)/2
      rw [hle hz,hre hz]
  have hcc (i : Fin 4) : ContinuousOn (displayedCurves l' r' i) (Icc a b) := by
    fin_cases i
    · exact hlc
    · exact hrc
    · exact (hlc.add hrc).div_const 2
    · exact (hrc.sub hlc).div_const 2
  obtain ⟨S⟩ := hK a b l' r' hab.le hlc hrc (fun i => hClosed hab (hF p hGl hGr i) (hcc i) (hce i))
  have hls : MapsTo l' (Icc a b) (Icc (-T) T) := closed_interval_maps hab hlc
    (fun z hz => abs_le.mp ((hle hz).symm ▸ (hs z hz).1))
  have hrs : MapsTo r' (Icc a b) (Icc (-T) T) := closed_interval_maps hab hrc
    (fun z hz => abs_le.mp ((hre hz).symm ▸ (hs z hz).2.1))
  have hzs : MapsTo id (Icc a b) (Icc (-T) T) := closed_interval_maps hab continuousOn_id
    (fun z hz => abs_le.mp ((hs z hz).2.2))
  have hws : MapsTo (corridorWidth l' r') (Icc a b) (Icc w (2*w)) :=
    closed_interval_maps hab (hcc 3) (by
      intro z hz
      have he : corridorWidth l' r' z = corridorWidth l r z := hce 3 hz
      change corridorWidth l' r' z ∈ Icc w (2*w)
      rw [he]
      exact hw z hz)
  exact ⟨⟨l',r',hle,hre,hlc,hrc,fun z hz => ⟨abs_le.mpr (hls hz),abs_le.mpr (hrs hz),abs_le.mpr (hzs hz)⟩,
    fun z hz => hws hz,S⟩⟩

end PaperI.ModerateCorridor
