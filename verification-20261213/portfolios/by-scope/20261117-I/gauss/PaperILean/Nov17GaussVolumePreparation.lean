import PaperILean.Nov17GaussVolumeGeometry

/-! Joint preparation and actual atlas selection before the coefficient-point
incidence integration. -/

noncomputable section
namespace PaperI.GaussVolume

open Set Filter MeasureTheory GaussAtlas GaussWidths StrongAtlas StrongAtlasActualConstantColumn
open OrderMSlice OrderMIncidence CollarNet Preparation NormalFiltrationComplete
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open ParentLift (coefficientsInDegree)
open WideRibbon (Plane)
open scoped ENNReal Topology

namespace GaussAssignedVolumeGeometry

variable {k m : ℕ} {P L W : ℝ} {q e : ℕ}
  {bounds : GaussModelBoundCoordinates→MvPolynomial (GaussCutPhaseParam k) ℝ}
  {Bphys : PositiveFrame} {shape : Fin 3→ℝ} {s : OriginalGaussWindowBounds} {Tcut : ℝ}
  {schema : GaussCenterlineSchema} (G : GaussAssignedVolumeGeometry k m P L W q e bounds Bphys shape s Tcut schema)

def centerlineFun (F : CoefficientSpace k) (x : ℝ) : ℝ := G.strip.graph (F,x)

def stripDir (F : CoefficientSpace k) := G.strip.direction F

def nativeOpen (F : CoefficientSpace k) : Set Plane :=
  Ioo (-(G.width/4)) (G.width/4) ×ˢ Ioo (G.strip.left F) (G.strip.right F)

def nativePoint (F : CoefficientSpace k) (u : Plane) :=
  signedGaussStripReadout (G.stripDir F) (G.centerlineFun F) u

def physicalPoint (F : CoefficientSpace k) (u : Plane) :=
  (WithLp.equiv 2 (Fin 2→ℝ)).symm (G.nativePoint F u)

def liftAt (F : CoefficientSpace k) (u : Plane) :=
  originalGaussLiftFrame (n:=m-1) F (G.nativePoint F u) (G.root F (G.nativePoint F u))

def normalizedAt (F : CoefficientSpace k) (u : Plane) :=
  originalUpperCoefficientPullback F (G.liftAt F u)

theorem physicalPoint_readout (F : CoefficientSpace k) (u : Plane) :
    nativeGaussStripCoordinates (G.stripDir F) (G.centerlineFun F) (G.physicalPoint F u)=u :=
  nativeGaussStripCoordinates_readout _ _ _

theorem physicalPoint_mem_closed (F : CoefficientSpace k) (u : Plane) (hu : u∈G.nativeOpen F) :
    G.physicalPoint F u∈G.strip.strip F G.width :=
  ⟨u.2,Ioo_subset_Icc_self hu.2,u.1,abs_le.mpr ⟨hu.1.1.le,hu.1.2.le⟩,rfl⟩

def openChart (F : CoefficientSpace k) : Set OriginalGaussPlane :=
  G.nativePoint F '' G.nativeOpen F

open private PaperI.GaussWidths.signedGaussStrip_open_image from PaperILean.Nov17GaussAssignedPreparation in
theorem openChart_open (F : CoefficientSpace k) (hF : F∈G.phases) : IsOpen (G.openChart F) :=
  PaperI.GaussWidths.signedGaussStrip_open_image (G.stripDir F) (G.centerlineFun F) (G.width/4)
    (G.strip.left F) (G.strip.right F) ((G.prepared F hF).2.1.continuousOn.mono Ioo_subset_Icc_self)

theorem openChart_subset (F : CoefficientSpace k) (hF : F∈G.phases) :
    G.openChart F⊆G.chartDomain F := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨a,ha,he⟩ := G.chartContains F hF (G.physicalPoint_mem_closed F u hu)
  have h : a=G.nativePoint F u := (WithLp.equiv 2 (Fin 2→ℝ)).symm.injective he
  rwa [← h]

theorem openChart_regular (F : CoefficientSpace k) (hF : F∈G.phases) :
    ∀ a∈G.openChart F, G.root F a∈originalGaussRegularRootSet F (m-1) (a 0) (a 1) := by
  rintro _ ⟨u,hu,rfl⟩
  exact (G.retained F hF _ (G.physicalPoint_mem_closed F u hu)).1

end GaussAssignedVolumeGeometry

structure GaussSelectedPatch {k m : ℕ} (hm : 2≤m) (hmk : m≤k/2) {P L W : ℝ} {q e : ℕ}
    {bounds : GaussModelBoundCoordinates→MvPolynomial (GaussCutPhaseParam k) ℝ}
    {Bphys : PositiveFrame} {shape : Fin 3→ℝ} {s : OriginalGaussWindowBounds} {Tcut : ℝ}
    {schema : GaussCenterlineSchema} (G : GaussAssignedVolumeGeometry k m P L W q e bounds Bphys shape s Tcut schema)
    (H B c ε ρ Vnorm Kinv Cp : ℝ) (cut : ℕ) where
  U : G.phases → Set Plane
  Uopen : ∀ F : G.phases, U F⊆G.nativeOpen F
  area : ∀ F : G.phases, ENNReal.ofReal (L*W/(2*P^q))≤
    volume (nativeGaussStripCoordinates (G.stripDir F) (G.centerlineFun F) ⁻¹' U F)
  positiveWidths : ∀ (F : G.phases) (u : U F) (l : Fin k) (i j : ℕ), i+j≤2*k →
    |mixedJet (gaussStripNormalReadout F.val (G.root F) (G.centerlineFun F) (G.stripDir F) (l.val+1)) i j u.val| *
      (W^i*L^j)≤(2*Cp*(2*P^q)^(2*k+1))*(CommonNullAssignment.nullOriginalNormalBudget k*Vnorm)
  parentPure : ∀ (F : G.phases) (u : U F) (j : ℕ), 0<j → j≤2*k+1 →
    |mixedJet (gaussStripNormalReadout F.val (G.root F) (G.centerlineFun F) (G.stripDir F) 0) 0 j u.val| * L^j≤
      (2*Cp*(2*P^q)^(2*k+1))*(2*(Vnorm*Kinv))*L
  parentMixed : ∀ (F : G.phases) (u : U F) (i j : ℕ), 0 < i → i+j≤2*k+1 →
    |mixedJet (gaussStripNormalReadout F.val (G.root F) (G.centerlineFun F) (G.stripDir F) 0) i j u.val| *
      (W^i*L^j)≤(2*Cp*(2*P^q)^(2*k+1))*(2*(Vnorm*Kinv))*W
  model : ∀ (F : G.phases) (u : U F),
    GaussEndpointAtlasModel k m (zeroInsert (zeroIndex k) (coefficientsInDegree k (G.normalizedAt F u)))
      (G.stripDir F) (deriv (G.centerlineFun F) u.val.2) H B ρ
  selected : ∀ (F : G.phases) (u : U F),
    GaussNativeEndpointChart k m hmk (model F u).F₀ (coefficientsInDegree k (G.normalizedAt F u)) H B (P^q) L W c ε ρ
  regular : ∀ (F : G.phases) (u : U F),
    regularGaussPhase k (m-1) (stoppedAtlasCoefficients k (G.normalizedAt F u))
  rows : ∀ (F : G.phases) (u : U F) i,
    G.normalizedAt F u (rowIndex .gauss hm (by omega : m+1≤k) i)=0
  norm_bound : ∀ (F : G.phases) (u : U F), coefficientEuclideanNorm (G.normalizedAt F u)≤Vnorm
  normal_ne : ∀ (F : G.phases) (u : U F), gaussRootNormalPivot F.val (m-1) (G.nativePoint F u) (G.root F (G.nativePoint F u))≠0
  curvature_ne : ∀ (F : G.phases) (u : U F), gaussRootFirstCurvature F.val (m-1) (G.nativePoint F u) (G.root F (G.nativePoint F u))≠0
  rounded : ∀ (F : G.phases) (u : U F), P^cut<L →
    GaussianLongRounded (P^q) L W c B ε (G.stripDir F) (G.centerlineFun F) u.val.2 (by omega) (selected F u).data

theorem published_gauss_selected_patch (k m b : ℕ) (hk : 6≤k) (hm : 2≤m) (hmk : m≤k/2)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) :
    ∃ h E A r : ℕ, 0<E ∧ 0<A ∧
    (∀ P : ℝ, 2≤P → 1≤P^h ∧ P^(2*b+1)≤P^h ∧ completeComparisonSize k (m-1) (P^h)≤P^r) ∧
    ∀ (q e : ℕ) (schema : GaussCenterlineSchema), ∃ Cp : ℝ, 1≤Cp ∧
    ∀ (P L W : ℝ), 2≤P → 1≤W → W≤L →
    ∀ (bounds : GaussModelBoundCoordinates→MvPolynomial (GaussCutPhaseParam k) ℝ)
      (Bphys : PositiveFrame) (shape : Fin 3→ℝ) (s : OriginalGaussWindowBounds) (Tcut : ℝ),
      s.defectOut≤(P^E)⁻¹ → 0≤s.normalOut → 0≤s.curvatureOut →
    ∀ (G : GaussAssignedVolumeGeometry k m P L W q e bounds Bphys shape s Tcut schema),
      (∀ F∈G.phases, StoppedGaussModelBounds bounds
        (gaussCutPhaseParams F 0 Bphys s shape 0 0 0 Tcut) (P^b)) →
      Nonempty (GaussSelectedPatch hm hmk G (P^h) (P^(2*b+1)) ((P^A)⁻¹/2) (P^A)⁻¹ (P^E)⁻¹
        (P^(b+1)) (P^r) Cp (A+q+1)) := by
  classical
  obtain ⟨h,hbh,hModel⟩ := original_stopped_gauss_atlas_inputs k m b hk hm hmk
  obtain ⟨E,A,hE,hA,hRho,hChoose⟩ := published_gauss_native_endpoint_charts k m h hk hm hmk
  obtain ⟨r,hR⟩ := completeComparisonSize_power k (m-1) h
  refine ⟨h,E,A,r,hE,hA,?_,?_⟩
  · intro P hP
    obtain ⟨_,hH,_,hB,_⟩ := hModel P hP
    exact ⟨hH,hB,hR P hP⟩
  intro q e schema
  letI := schema.finiteParameter
  obtain ⟨Cp,hCp,hPrep⟩ := uniform_original_assigned_gauss_strip_preparation
    hDD hCell hHardt hQE (k:=k) (by omega) (m-1) (2*k) schema.graph schema.definable_graph
  refine ⟨Cp,hCp,?_⟩
  intro P L W hP hW hWL bounds Bphys shape s Tcut hDef hnOut hrOut G hBounds
  have hP0 : 0<P := by linarith
  have hP1 : 1≤P := by linarith
  have hL1 : 1≤L := hW.trans hWL
  have hW0 : 0<W := zero_lt_one.trans_le hW
  have hL0 : 0<L := zero_lt_one.trans_le hL1
  let cut := A+q+1
  let H := P^h
  let B := P^(2*b+1)
  let Q := P^q
  let Vnorm := P^(b+1)
  let Kinv := P^r
  let ρ := (P^E)⁻¹
  let ε := (P^A)⁻¹
  let c := ε/2
  have hρ1 : ρ≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hc0 : 0≤c := by dsimp [c,ε]; positivity
  have hc1 : c≤1 := by
    dsimp [c,ε]
    have h := inv_le_one_of_one_le₀ (one_le_pow₀ hP1 (n:=A))
    linarith
  obtain ⟨hB,hH,hBH,hBP,hSource⟩ := hModel P hP
  have hRho' := hRho P H hP hH le_rfl
  let Phase := G.phases
  let Γ (F : CoefficientSpace k) := fun x => G.strip.graph (F,x)
  let dir (F : CoefficientSpace k) := G.strip.direction F
  let Dopen (F : CoefficientSpace k) := Ioo (-(G.width/4)) (G.width/4) ×ˢ Ioo (G.strip.left F) (G.strip.right F)
  let pt (F : CoefficientSpace k) (u : Plane) := signedGaussStripReadout (dir F) (Γ F) u
  let z (F : CoefficientSpace k) (u : Plane) := (WithLp.equiv 2 (Fin 2→ℝ)).symm (pt F u)
  let g (F : CoefficientSpace k) (u : Plane) :=
    originalGaussLiftFrame (n:=m-1) F (pt F u) (G.root F (pt F u))
  let J (F : CoefficientSpace k) (u : Plane) := originalUpperCoefficientPullback F (g F u)
  let Rgn (F : CoefficientSpace k) := G.strip.strip F G.width
  have hRead (F : CoefficientSpace k) (u : Plane) :
      nativeGaussStripCoordinates (dir F) (Γ F) (z F u)=u := nativeGaussStripCoordinates_readout (dir F) (Γ F) u
  have hAreaPrep (F : Phase) : PreparedGaussAssignedStrip F.val (G.root F) G.strip F.val
      G.width L W Q Vnorm Kinv Cp (2*k) := by
    obtain ⟨j,v,hg⟩ := G.centerline F F.property
    obtain ⟨hLa,hLb,hWa,hWb⟩ := G.scales F F.property
    have hWidth : 0<G.width := by
      have hPos := div_pos hW0 (pow_pos hP0 q)
      linarith only [hPos.trans_le hWa]
    apply hPrep G.strip F.val j v F.val (G.root F) (G.chartDomain F) G.width L W Q Vnorm Kinv
      hWidth hW (one_le_pow₀ hP1) (by dsimp [Vnorm]; positivity) (one_le_pow₀ hP1)
      (G.prepared F F.property) (G.slope F F.property) hLa hLb hWa hWb (G.area F F.property) hg
      (G.chartContinuous F F.property)
    intro x hx a
    have ha : a∈G.chartDomain F := by
      obtain ⟨t,ht,he⟩ := G.chartContains F F.property hx
      have ht' : t=a := (Equiv.apply_symm_apply _ t).symm.trans (congrArg (WithLp.equiv 2 _) he)
      exact ht' ▸ ht
    obtain ⟨hRoot,hOuter⟩ := G.retained F F.property x hx
    have hZ : |(0:ℝ)|≤P^b := by rw [abs_zero]; positivity
    obtain ⟨_,_,hNorm,hκ,hr,hInvκ,hInvr,_⟩ := hSource F 0 Bphys shape s ρ bounds
      (gaussCutPhaseParams F 0 Bphys s shape 0 0 0 Tcut)
      a (G.root F a) (dir F) 0 hZ hDef hρ1 hRho' hnOut hrOut (hBounds F F.property) hRoot hOuter
    exact ⟨ha,hRoot,hκ,hr,hInvr.trans (hR P hP),hNorm⟩
  choose U hUM hUS hUV hUB hUL hUW using hAreaPrep
  let V (F : Phase) := {x | nativeGaussStripCoordinates (dir F) (Γ F) x ∈ U F}
  have hSub (F : Phase) (u : Plane) (hu : u∈U F) : z F u∈Rgn F := by
    have hx : z F u∈V F := by change nativeGaussStripCoordinates (dir F) (Γ F) (z F u)∈U F; rwa [hRead]
    exact (hUV F).2.1 hx
  have hAt (F : Phase) (u : U F) :
      ∃ (M : GaussEndpointAtlasModel k m (zeroInsert (zeroIndex k) (coefficientsInDegree k (J F u)))
          (dir F) (deriv (Γ F) u.val.2) H B ρ)
        (S : GaussNativeEndpointChart k m hmk M.F₀ (coefficientsInDegree k (J F u)) H B Q L W c ε ρ),
        regularGaussPhase k (m-1) (stoppedAtlasCoefficients k (J F u)) ∧
        (∀ i, J F u (rowIndex .gauss hm (by omega : m+1≤k) i)=0) ∧
        coefficientEuclideanNorm (J F u)≤Vnorm ∧
        gaussRootNormalPivot F.val (m-1) (pt F u) (G.root F (pt F u))≠0 ∧
        gaussRootFirstCurvature F.val (m-1) (pt F u) (G.root F (pt F u))≠0 ∧
        (P^cut<L → GaussianLongRounded Q L W c B ε (dir F) (Γ F) u.val.2 (by omega) S.data) := by
    have hU := hUS F u.property
    have hInterior : u.val.2∈Ioo (G.strip.left F) (G.strip.right F) := hU.2
    have hs := Ioo_subset_Icc_self hInterior
    have hLips := G.slope F F.property
    have hSL : |deriv (Γ F) u.val.2|≤P^b := by
      have h1 : |deriv (Γ F) u.val.2|≤1 := by
        simpa [Real.norm_eq_abs,Γ] using norm_deriv_le_of_lipschitzOn
          (mem_of_superset (isOpen_Ioo.mem_nhds hInterior) Ioo_subset_Icc_self) hLips
      exact h1.trans (one_le_pow₀ hP1)
    obtain ⟨hReg,hOuter⟩ := G.retained F F.property (z F u) (hSub F u u.property)
    have he : (WithLp.equiv 2 (Fin 2→ℝ)) (z F u)=pt F u := (WithLp.equiv 2 _).apply_symm_apply _
    rw [he] at hReg hOuter
    obtain ⟨hSlice,hRows,hNorm,hκ,hr,_,_,⟨M⟩⟩ := hSource F 0 Bphys shape s ρ bounds
      (gaussCutPhaseParams F 0 Bphys s shape 0 0 0 Tcut) (pt F u) (G.root F (pt F u))
      (dir F) (deriv (Γ F) u.val.2) hSL hDef hρ1 hRho' hnOut hrOut (hBounds F F.property) hReg hOuter
    have hSlice' : zeroInsert (zeroIndex k) (coefficientsInDegree k (J F u))∈physicalGaussSlice k (m-1) :=
      (stoppedAtlasCoefficients_apply (J F u)) ▸ hSlice.1
    have M' : GaussEndpointAtlasModel k m (zeroInsert (zeroIndex k) (coefficientsInDegree k (J F u)))
        (dir F) (deriv (Γ F) u.val.2) H B ρ := (stoppedAtlasCoefficients_apply (J F u)) ▸ M
    obtain ⟨S,hS⟩ := hChoose q P H B Q L W hP hH le_rfl hB hBH (by dsimp [Q]; positivity) le_rfl hW hWL
      G.strip F.val (G.prepared F F.property) u.val.2 hs (coefficientsInDegree k (J F u)) M' hSlice'
    refine ⟨M',S,hSlice,hRows,hNorm,hκ,hr,?_⟩
    intro hL
    exact hS.elim And.right (fun h => (not_le_of_gt hL h.1).elim)
  choose M S hReg hRows hNorm hκ hr hRound using hAt
  exact ⟨⟨U,hUS,(fun F => (hUV F).2.2),
    (fun F u => hUB F u u.property),(fun F u => hUL F u u.property),(fun F u => hUW F u u.property),
    M,S,hReg,hRows,hNorm,hκ,hr,hRound⟩⟩

end PaperI.GaussVolume
