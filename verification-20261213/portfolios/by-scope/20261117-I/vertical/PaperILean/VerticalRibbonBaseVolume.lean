import PaperILean.VerticalRibbonBoxVolumes
import PaperILean.VerticalRibbonTagMembership
import PaperILean.VerticalRibbonTagSelection
import PaperILean.OriginalWideRibbonActualAssembly
import PaperILean.OriginalWideRibbonBaseVolume

noncomputable section
namespace PaperI.VerticalRibbon

open Filter Set MeasureTheory OrderMSlice OrderMIncidence WideRibbon StrongAtlas NullSlice
open scoped BigOperators ENNReal

theorem base_vertical_ribbon_volume {k : ℕ} (hk : 10≤k)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) (se wp pp sp ap hp : ℕ) :
    ∃ C : ℕ, ∀ {P W L : ℝ}, 2≤P → 1≤W → W≤L →
      ∀ (G : VerticalGeometricIncidence k 2 (by decide) (by omega) P W L se wp pp sp ap hp),
      ∃ Eg Ew : Set (CoefficientSpace k), Eg∪Ew=G.phases ∧
        volume Eg≤ENNReal.ofReal (P^C*verticalAreaAspectScale k 2 false L W) ∧
        volume Ew≤ENNReal.ofReal (P^C*verticalAreaAspectScale k 2 true L W) ∧
        ∃ D, D=k-2+2 ∧ VerticalChartWitness D G Eg Ew := by
  let hm : 2≤2 := le_rfl
  let hKK : 2+2≤k := by omega
  let hk' : 2+1≤k := by omega
  let hD : 6≤k := by omega
  have hDe : k=k-2+2 := by omega
  let hJ (w : Bool) := verticalSeedOrder_pos hk hD w
  obtain ⟨ge,hGraph⟩ := uniform_graph_width_cutoff (k:=k) (m:=2) (D:=k) pp
    (fun i j hij => baseParent_originalGraph_rowBound k i j (by omega))
  obtain ⟨be,hKall⟩ := vertical_width_capacity k k wp ge
  let bp := (be+1)*(dimension k-4)
  obtain ⟨q,hQuad⟩ := conditioned_vertical_quadratic_chart hD sp
  obtain ⟨Ng,hNg⟩ := base_vertical_atlas_fibers hD hKK false (hJ false) hCells hHardt hQE
  obtain ⟨Nw,hNw⟩ := base_vertical_atlas_fibers hD hKK true (hJ true) hCells hHardt hQE
  let N := max Ng Nw
  obtain ⟨fp,hFp⟩ := uniform_constant_le_power (N:ℝ)
  let d := q+pp*((k-2)^2+2)
  refine ⟨wideFactorialCost k 2+4*pp+hp+fp+4*pp+d+bp+ap+1+(se+3)*(2*k),?_⟩
  intro P W L hP hW hWL G
  have hP0 : 0<P := by linarith
  have hL : 1≤L := hW.trans hWL
  have hL0 : 0<L := by linarith
  have hW0 : 0<W := by linarith
  let K := P^be
  have hK : 0≤K := by dsimp [K]; positivity
  obtain ⟨hKR,hKg,hKL,hKB⟩ := hKall P hP
  let M := P^se*(L/W)
  let Tag (w : Bool) := VerticalTag k k w M L
  let A (w : Bool) (i : Tag w) := baseVerticalNativeAtlas hD w (hJ w) W L i.val 0
  let E (w : Bool) (i : Tag w) := rounded 1 W L i.val (.inl ())
  let T (w : Bool) (i : Tag w) := G.context K d N k w (E w i) hP0
  have hBox (w : Bool) (i : Tag w) : volume ((A w i).box (T w i) hD)≤ENNReal.ofReal
      (P^bp*verticalScalarBoxScale k 2 w L W*verticalDetGain w (tD k) (E w i)) := by
    apply vertical_tag_box_bound hDe hk hm (by omega) hKK hk' hD w (T w i) (A w i) bp
      hL0.le hW0.le hP0.le hK hKB
    · intro a
      exact baseVerticalRowWidth_nonneg w hD hL0.le hW0.le _ a
    · intro a
      exact baseVerticalRowWidth_physical hD L W _ a
    · cases w
      · change (∏ a, baseVerticalRowWidth false k hD L W _ a)=_
        rw [baseVerticalRowWidth_product_exact hD hL0 hW0]
        simp [verticalScalarBoxScale,← hDe]; rfl
      · change (∏ a, baseVerticalRowWidth true k hD L W _ a)=_
        rw [baseVerticalWeightedRowWidth_product_surface (by omega) hL0 hW0]
        simp [verticalScalarBoxScale,← hDe]; rfl
  have hFib (w : Bool) (i : Tag w) y :
      ((zeroNormal (rowIndex .null hm hk') '' (A w i).domain (T w i) hD) ∩
        (A w i).raw ⁻¹' {y}).encard≤N := by
    cases w
    · exact (hNg (T false i) i.val 0 y).trans (by exact_mod_cast (le_max_left Ng Nw))
    · exact (hNw (T true i) i.val 0 y).trans (by exact_mod_cast (le_max_right Ng Nw))
  refine actual_vertical_assembly hDe hk hm (by omega) hKK hP hW hWL se wp pp sp ap hp
    G K d N fp bp hP0 hD A (hFp P hP) hBox hFib ?_
  intro x hx
  obtain ⟨g,c₀,Γ,hx₀,hRows,hCan,hWin,hPoint⟩ := G.physical_endpoints x hx
  let F := originalUpperCoefficientPullback x.1 g
  let c := originalGaussGraphPullback g c₀
  let old := centeredSeed Γ g
  let u := (splitCoefficients (rowIndex .null hm hk') F).1
  have hU : zeroNormal _ u=F := zeroNormal_split_of_rows _ F hRows
  have hGraphW := hGraph P hP F c hPoint.Bnorm hPoint.κlower hPoint.cCenter hPoint.cFlat hPoint.root
  obtain ⟨w,a,ha,hRead,hQd⟩ := select_vertical_fixed_tag hD (le_rfl : k≤k) (by omega) hDe
    wp pp sp q hP0 hW0 hL hWL hKR (hQuad P hP) F c old hPoint
  change VerticalEndpointData 2 F c old P W L M wp pp sp at hPoint
  rw [← hU] at hPoint hRead
  let i : Tag w := ⟨a,ha⟩
  have hh : u∈(A w i).domain (T w i) hD :=
    base_vertical_tag_mem hD hm hKK hk' w (hJ w) (T w i) u c old wp pp sp q hP0
      hL0 hW0 (by positivity : 0≤P^ge) hK hKg hKL le_rfl le_rfl a le_rfl
      hPoint hGraphW hRead hQd
  exact ⟨w,i,mem_vertical_tag_image (A w i) (T w i) hD hk' x g hx₀ hRows hCan hWin hh⟩

end PaperI.VerticalRibbon
