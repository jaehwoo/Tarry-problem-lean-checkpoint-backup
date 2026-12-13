import PaperILean.Nov17GaussVolumeSlice
import PaperILean.Nov17GaussVolumeIncidence
import PaperILean.Nov17GaussSliceFibers
import PaperILean.Nov17GaussVolumeBox
import PaperILean.OriginalWideRibbonTagDomain

/-! Measurable domains for the fixed Gauss atlas tags, in the ordinary
coefficient variables of the Gauss incidence. -/

noncomputable section
namespace PaperI.GaussVolume

open Filter Set MeasureTheory GaussAtlas OrderMSlice OrderMIncidence OriginalHaarWindowMeasures
open StrongAtlas (atlasDet)
open StrongAtlasActualConstantColumn NormalFiltrationComplete
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open ParentLift (coefficientsInDegree)
open scoped Topology ENNReal

def gaussFreePhase {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) :
    FreeCoordinates (rowIndex .gauss hm hk) →L[ℝ] FullCoefficients k :=
  (stoppedAtlasCoefficients k).comp (zeroNormal (rowIndex .gauss hm hk))

theorem gaussFreePhase_mem {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (u : FreeCoordinates (rowIndex .gauss hm hk)) : gaussFreePhase hm hk u∈physicalGaussSlice k (m-1) := by
  apply (physicalGaussSlice_iff_disintegration_rows hm hk (zeroNormal (rowIndex .gauss hm hk) u)).mpr
  intro j
  have he : splitCoefficients (rowIndex .gauss hm hk) (zeroNormal (rowIndex .gauss hm hk) u) = (u,0) :=
    (splitCoefficients (rowIndex .gauss hm hk)).apply_symm_apply _
  exact (splitCoefficients_normal _ _ j).symm.trans (congrArg (fun v => v.2 j) he)

theorem gaussFreePhase_eq_native {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (u : FreeCoordinates (rowIndex .gauss hm hk)) :
    sliceFullCoefficients (physicalGaussInputRows k (m-1) (by omega) (by omega)) (gaussSliceInputGauge hm hk u) =
      gaussFreePhase hm hk u := by
  let e := physicalGaussInputRows k (m-1) (by omega) (by omega)
  let J := zeroNormal (rowIndex .gauss hm hk) u
  let a := coefficientsInDegree k J
  have hF : gaussFreePhase hm hk u = zeroInsert (zeroIndex k) a := stoppedAtlasCoefficients_apply J
  have hSl : zeroInsert (zeroIndex k) a∈physicalGaussSlice k (m-1) := hF ▸ gaussFreePhase_mem hm hk u
  have h := sliceFullCoefficients_of_physical (by omega : 1≤m-1) (by omega : (m-1)+2≤k)
    a hSl
  have harg : gaussSliceInputGauge hm hk u = fun i : EmbeddingComplement e => a i.val :=
    gaussSliceInputGauge_eq_coefficients hm hk u
  exact (congrArg (sliceFullCoefficients e) harg).trans (h.trans hF.symm)

def gaussRegularFreeSet {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) :
    Set (FreeCoordinates (rowIndex .gauss hm hk)) :=
  {u | regularGaussPhase k (m-1) (gaussFreePhase hm hk u)}

theorem gaussRegularFreeSet_open {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) :
    IsOpen (gaussRegularFreeSet hm hk) := by
  have h : gaussRegularFreeSet hm hk =
      {u | normalPivotLinear k (m-1) (gaussFreePhase hm hk u) ≠ 0} ∩
        {u | gaussNumeratorLinear k (m-1) (gaussFreePhase hm hk u) ≠ 0} := by
    ext u
    simp [gaussRegularFreeSet,regularGaussPhase,gaussFreePhase_mem]
  rw [h]
  exact (isOpen_ne.preimage ((normalPivotLinear k (m-1)).continuous_of_finiteDimensional.comp
    (gaussFreePhase hm hk).continuous)).inter
      (isOpen_ne.preimage ((gaussNumeratorLinear k (m-1)).continuous_of_finiteDimensional.comp
        (gaussFreePhase hm hk).continuous))

theorem gaussRegularFreeSet_graph {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (u : FreeCoordinates (rowIndex .gauss hm hk)) (hu : u∈gaussRegularFreeSet hm hk) :
    RegularGraph .gauss m (zeroNormal (rowIndex .gauss hm hk) u) := by
  let J := zeroNormal (rowIndex .gauss hm hk) u
  let F := gaussFreePhase hm hk u
  let n := m-1
  change regularGaussPhase k n F at hu
  obtain ⟨hSlice,hκ,hY⟩ := hu
  let C := selectedPhysicalGraph k n
  let c : Tangent→ℝ := fun v => C (F,v)
  have hP : normalEquation k (n+1) ((F,0),0)≠0 := normalPivotLinear_apply F ▸ hκ
  obtain ⟨hC0,hC,hCR,_⟩ := selectedPhysicalGraph_at_normalized k n 2 (by norm_num) F
    (physicalGaussSlice_root F hSlice) hP
  have hκ0 : normalValue k F (n+1) 0≠0 := by
    simpa only [normalEquation,show (![0,(0:Tangent) 0,(0:Tangent) 1]:Fin 3→ℝ)=0 by
      ext i; fin_cases i <;> rfl] using hP
  have hFour := (actual_physicalGauss_four_rows F 0 hC hC0 hCR hκ0 ((physicalGaussSlice_mem F).mp hSlice)).1
  have hc : ContDiffAt ℝ 2 c 0 := hC.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hcY := congrFun hFour (1:Fin 4)
  have hcZ := congrFun hFour (2:Fin 4)
  have hFirst : fderiv ℝ c 0=0 := by
    ext v
    have hv : v = v 0 • (Pi.single 0 1:Tangent)+v 1 • (Pi.single 1 1:Tangent) := by
      ext i
      fin_cases i <;> simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_add,map_smul,map_smul]
    have hy : fderiv ℝ c 0 (Pi.single 0 1) = 0 := hcY
    have hz : fderiv ℝ c 0 (Pi.single 1 1) = 0 := hcZ
    simp [hy,hz]
  have hRoot : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase J n ![c v,v 0,v 1]=0 := by
    have hT : Tendsto (fun v : Tangent => (F,v)) (𝓝 0) (𝓝 (F,(0:Tangent))) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hT.eventually hCR] with v hv
    rw [← stoppedAtlasCoefficients_normal]
    exact hv
  have hkJ : κAt m J≠0 := by
    rw [κAt,←stoppedAtlasCoefficients_normal]
    exact (show n+1=m by omega) ▸ hκ0
  have hcYY := (graph_curvature_eq_raw F C hSlice hC hC0 hCR hκ).2
  have hcR : fderiv ℝ (graphDy C F) 0 yDirection≠0 := by
    rw [hcYY]
    exact div_ne_zero (neg_ne_zero.mpr hY) hκ
  have hyy : curvature .gauss c = fderiv ℝ (graphDy C F) 0 yDirection := by
    change PhysicalGaussPivot.graphYY c = fderiv ℝ (fun v => (fderiv ℝ c v) yDirection) 0 yDirection
    rw [originalGauss_partial_fderiv c _ _ _ hc]
    rfl
  exact ⟨c,hc.continuousAt,hC0,hFirst,hRoot,hkJ,hyy.symm ▸ hcR⟩

theorem gaussSliceOutputOnFree_smooth_regular {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
    (hd : fixedGaussSeed k (2*k) d 0=0) (u : FreeCoordinates (rowIndex .gauss hm hk))
    (hu : u∈gaussRegularFreeSet hm hk) : ContDiffAt ℝ 1 (gaussSliceOutputOnFree hm hk hmk w d R) u := by
  apply gaussSliceOutputOnFree_smooth
  intro n
  apply actualGaussSliceOutput_contDiffAt_regular w n _ _ _ d hd R
  change regularGaussPhase k (m-1)
    (sliceFullCoefficients (physicalGaussInputRows k (m-1) (by omega) (by omega)) (gaussSliceInputGauge hm hk u))
  rwa [gaussFreePhase_eq_native]

def gaussVolumeBoxOnFree {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2) (w : Bool) (B L W : ℝ) :
    Set (FreeCoordinates (rowIndex .gauss hm hk)) :=
  let n := gaussOrder k m hmk
  let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (gaussSliceOutputIndexEquiv hm hk hmk w)) ⁻¹'
    gaussVolumeOutputBox (m:=m) (n:=n) (hn:=by dsimp [n,gaussOrder]; omega) (hg:=hg) (w:=w) B L W

theorem gaussVolumeBoxOnFree_measurable {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (w : Bool) (B L W : ℝ) : MeasurableSet (gaussVolumeBoxOnFree hm hk hmk w B L W) := by
  exact (gaussVolumeOutputBox_measurable B L W).preimage
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (gaussSliceOutputIndexEquiv hm hk hmk w)).measurable

theorem gaussVolumeBoxOnFree_volume {k m : ℕ} (hk₆ : 6≤k) (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (w : Bool) {B L W : ℝ} (hB : 0≤B) (hL : 0<L) (hW : 0<W) :
    let G := GaussExponentMargins.G k m
    let Δ := GaussExponentMargins.Delta k m
    volume (gaussVolumeBoxOnFree hm hk hmk w B L W) =
      ENNReal.ofReal ((2*B)^(dimension k-4) *
        (if w then L^(-G-Δ+2*(k:ℝ))*W^(-G+Δ+(k:ℝ)^2)
        else L^(-G+(k:ℝ))*W^(-G+(k:ℝ)*((k:ℝ)+1)))) := by
  intro G Δ
  let n := gaussOrder k m hmk
  let hn : n.val≠0 := by dsimp [n,gaussOrder]; omega
  let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
  let Box := gaussVolumeOutputBox (m:=m) (n:=n) (hn:=hn) (hg:=hg) (w:=w) B L W
  let e := gaussSliceOutputIndexEquiv hm hk hmk w
  have hvol := (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).measure_preimage
    ((gaussVolumeOutputBox_measurable B L W : MeasurableSet Box).nullMeasurableSet)
  refine hvol.trans ?_
  exact gaussVolumeOutputBox_exact_volume hk₆ hm (by omega) n rfl hn hg w hB hL hW

def gaussFixedTagDomain {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent) (B δ J L W : ℝ) :
    Set (FreeCoordinates (rowIndex .gauss hm hk)) :=
  {u | u∈gaussRegularFreeSet hm hk ∧ coefficientEuclideanNorm (zeroNormal (rowIndex .gauss hm hk) u)≤J ∧
    δ≤|(fderiv ℝ (gaussSliceOutputOnFree hm hk hmk w d R) u).det| ∧
    gaussSliceOutputOnFree hm hk hmk w d R u∈gaussVolumeBoxOnFree hm hk hmk w B L W}

private theorem measurable_on_inter_preimage {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {O : Set α} (hO : MeasurableSet O) {f : α → β} (hf : ContinuousOn f O)
    {R : Set β} (hR : MeasurableSet R) (v : β) : MeasurableSet (O ∩ f ⁻¹' R) := by
  classical
  have hM : Measurable (O.piecewise f (fun _ => v)) :=
    hf.measurable_piecewise continuousOn_const hO
  have hEq : O ∩ f ⁻¹' R = O ∩ (O.piecewise f (fun _ => v)) ⁻¹' R := by
    ext x
    by_cases hx : x∈O <;> simp [Set.piecewise,hx]
  rw [hEq]
  exact hO.inter (hM hR)

theorem gaussFixedTagDomain_measurable {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
    (hd : fixedGaussSeed k (2*k) d 0=0) (B δ J L W : ℝ) :
    MeasurableSet (gaussFixedTagDomain hm hk hmk w d R B δ J L W) := by
  let O := gaussRegularFreeSet hm hk
  let T := gaussSliceOutputOnFree hm hk hmk w d R
  have hO := (gaussRegularFreeSet_open hm hk).measurableSet
  have hSmooth (u : FreeCoordinates (rowIndex .gauss hm hk)) (hu : u∈O) : ContDiffAt ℝ 1 T u :=
    gaussSliceOutputOnFree_smooth_regular hm hk hmk w d R hd u hu
  have hT : ContinuousOn T O := fun u hu => (hSmooth u hu).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun u => |(fderiv ℝ T u).det|) O := by
    intro u hu
    have hf := ((hSmooth u hu).fderiv_right (m:=0) (by norm_num)).continuousAt
    exact (continuous_abs.continuousAt.comp
      (ContinuousLinearMap.continuous_det.continuousAt.comp hf)).continuousWithinAt
  have hN : ContinuousOn (fun u => coefficientEuclideanNorm (zeroNormal (rowIndex .gauss hm hk) u)) O :=
    ((WideRibbon.wide_coefficient_norm_continuous k).comp (zeroNormal _).continuous).continuousOn
  have h₁ := measurable_on_inter_preimage hO hN (measurableSet_Iic (a:=J)) 0
  have h₂ := measurable_on_inter_preimage hO hD (measurableSet_Ici (a:=δ)) 0
  have h₃ := measurable_on_inter_preimage hO hT (gaussVolumeBoxOnFree_measurable hm hk hmk w B L W) 0
  convert h₁.inter (h₂.inter h₃) using 1
  ext u
  simp only [gaussFixedTagDomain,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_Iic,Set.mem_Ici,O,T]
  tauto

theorem gaussFixedTag_uniform_fibers {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (hCell : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent),
      fixedGaussSeed k (2*k) d 0=0 → ∀ (B δ J L W : ℝ), 0<δ →
      ∀ y, (gaussFixedTagDomain hm hk hmk w d R B δ J L W ∩
        gaussSliceOutputOnFree hm hk hmk w d R ⁻¹' {y}).encard≤N := by
  classical
  let n := gaussOrder k m hmk
  let hn : 1≤n.val := by dsimp [n,gaussOrder]; omega
  let hdeg : n.val+2≤k := by dsimp [n,gaussOrder]; omega
  let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
  let eI := physicalGaussInputRows k n.val hdeg hn
  let A := gaussSliceInputGauge hm hk
  obtain ⟨N,hN⟩ := actualGaussSlice_uniform_regular_fibers (m:=m) n hn hdeg hg hCell hHardt hQE
  refine ⟨N,?_⟩
  intro w d R hd B δ J L W hδ y
  let U := gaussFixedTagDomain hm hk hmk w d R B δ J L W
  let T := actualGaussSliceOutput (m:=m) n hn hdeg hg w d R
  let T' := gaussSliceOutputOnFree hm hk hmk w d R
  let e := gaussSliceOutputIndexEquiv hm hk hmk w
  let y' := y∘e.symm
  have hT : ∀ x∈A '' U, regularGaussPhase k (m-1) (sliceFullCoefficients eI x) ∧
      DifferentiableAt ℝ T x ∧ atlasDet (sliceComplementEquiv (physicalGaussOutputRows k n (by omega) hg w)
        eI (retainedCoefficientGauge k w)) (fun i j => fderiv ℝ T x (Pi.single j 1) i)≠0 := by
    rintro _ ⟨u,hu,rfl⟩
    have huR : regularGaussPhase k (m-1) (gaussFreePhase hm hk u) := hu.1
    have hh : regularGaussPhase k (m-1) (sliceFullCoefficients eI (A u)) :=
      (gaussFreePhase_eq_native hm hk u).symm ▸ huR
    have hSmooth := actualGaussSliceOutput_contDiffAt_regular w n hn hdeg hg d hd R (A u) hh
    have hDiff := hSmooth.differentiableAt le_rfl
    refine ⟨hh,hDiff,?_⟩
    let f := coefficientsInDegree k (zeroNormal (rowIndex .gauss hm hk) u)
    have hAt := gaussSliceOutputOnFree_det hm hk hmk w d R u hDiff
    have hGauge : A u = fun i => f i.val := gaussSliceInputGauge_eq_coefficients hm hk u
    have hpos : δ≤|(fderiv ℝ T' u).det| := hu.2.2.1
    intro hz
    rw [hGauge] at hz
    rw [hAt] at hpos
    have hzero : atlasDet (sliceComplementEquiv (physicalGaussOutputRows k n (by omega) hg w)
        eI (retainedCoefficientGauge k w)) (actualGaussSliceJacobian (m:=m) n hn hdeg hg w f d R)=0 := hz
    have hp : δ≤|atlasDet (sliceComplementEquiv (physicalGaussOutputRows k n (by omega) hg w)
        eI (retainedCoefficientGauge k w)) (actualGaussSliceJacobian (m:=m) n hn hdeg hg w f d R)| := hpos
    rw [hzero,abs_zero] at hp
    exact (not_le_of_gt hδ) hp
  have hFib := hN w d R (A '' U) hd hT y'
  have hSub : A '' (U ∩ T' ⁻¹' {y}) ⊆ (A '' U) ∩ T ⁻¹' {y'} := by
    rintro _ ⟨u,⟨hu,hy⟩,rfl⟩
    refine ⟨⟨u,hu,rfl⟩,?_⟩
    have hY : T' u=y := hy
    change T (A u)=y'
    funext j
    have hh := congrFun hY (e.symm j)
    change T (A u) (e (e.symm j))=y (e.symm j) at hh
    simpa only [e.apply_symm_apply] using hh
  rw [← A.injective.injOn.encard_image]
  exact (encard_le_encard hSub).trans hFib

def gaussFixedTagImage {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent) (B δ J L W : ℝ)
    (candidate : Set Center) (window : Set (CoefficientSpace k)) : Set (PhysicalCoordinates k) :=
  haarIncidence .gauss (rowIndex .gauss hm hk) ''
    gaussTagIncidence (rowIndex .gauss hm hk) (gaussFixedTagDomain hm hk hmk w d R B δ J L W) candidate window

theorem gaussFixedTag_joint_measure {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent) (hd : fixedGaussSeed k (2*k) d 0=0)
    (B δ J L W : ℝ) (hδ : 0<δ) (hJ : 0≤J)
    (candidate : Set Center) (hC : MeasurableSet candidate)
    (window : Set (CoefficientSpace k)) (hW : MeasurableSet window)
    (area : ℝ≥0∞) (hArea : volume candidate≤area)
    (C : ℝ≥0∞)
    (hHaar : ∀ J₀ g₀, subgroupHaar .H (orbitCosetWindow .H window J₀ g₀ true)≤C)
    (N : ℕ) (hN : ∀ y, (gaussFixedTagDomain hm hk hmk w d R B δ J L W ∩
        gaussSliceOutputOnFree hm hk hmk w d R ⁻¹' {y}).encard≤N) :
    volume (gaussFixedTagImage hm hk hmk w d R B δ J L W candidate window) ≤
      (ENNReal.ofReal (4*(k.factorial:ℝ)^4*J^4)*C*(N:ℝ≥0∞)*ENNReal.ofReal δ⁻¹)*
        volume (gaussVolumeBoxOnFree hm hk hmk w B L W)*area := by
  let U := gaussFixedTagDomain hm hk hmk w d R B δ J L W
  let T := gaussSliceOutputOnFree hm hk hmk w d R
  let box := gaussVolumeBoxOnFree hm hk hmk w B L W
  exact gaussTagIncidence_joint_measure U (gaussFixedTagDomain_measurable hm hk hmk w d R hd B δ J L W)
    candidate hC window hW area hArea (fun u hu => gaussRegularFreeSet_graph hm hk u hu.1)
    T box (gaussVolumeBoxOnFree_measurable hm hk hmk w B L W)
    (by rintro _ ⟨u,hu,rfl⟩; exact hu.2.2.2)
    (fun u hu => gaussSliceOutputOnFree_smooth_regular hm hk hmk w d R hd u hu.1)
    δ hδ (fun u hu => hu.2.2.1) N hN J hJ (fun u hu => hu.2.1) C hHaar

end PaperI.GaussVolume
