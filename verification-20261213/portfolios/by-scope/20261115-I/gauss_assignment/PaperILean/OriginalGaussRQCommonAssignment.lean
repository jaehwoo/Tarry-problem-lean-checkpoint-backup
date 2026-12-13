import PaperILean.OriginalGaussRQCommonAtlas
import PaperILean.OriginalGaussRQPerChart
import PaperILean.OriginalGaussFiniteAssignment

/-! The I1242 chart assignments are disjointed by one common first eligible
tag. The count is on occupied tagged pieces and on unchanged label indices. -/
noncomputable section
namespace PaperI
open Set Metric MeasureTheory FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

universe u v

structure GaussCommonPieceData (Ω : Type u) [MeasurableSpace Ω] where
  L : Ω → ℝ
  W : Ω → ℝ
  widths_measurable : Measurable (fun ω => (L ω,W ω))
  stripWidth : ℝ
  strip : OriginalBorelStripFamily Ω
  chartDomain : Ω → Set OriginalGaussPlane
  root : Ω → OriginalGaussPlane → OriginalGaussPlane
  component : Ω → Set OriginalGaussEuclideanPlane

def GaussCommonPieceData.endpointRegion {Ω : Type u} [MeasurableSpace Ω]
    (p : GaussCommonPieceData Ω) (ω : Ω) : Set OriginalGaussEuclideanPlane :=
  p.component ω ∪ p.strip.strip ω p.stripWidth

/-- The original I1242 output evaluated on a finite, common and jointly
formatted Gauss atlas. The chart buffers and original local density are the
same for every tag, including empty and point-cut charts. -/
theorem gauss_common_I1242_output {α : Type*} [Fintype α] {J : ℕ}
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) (N : ℕ) (c e : ℝ)
    (domains : Fin J → Set ((α ⊕ Fin 2) → ℝ))
    (hDomains : ∀ j, HasPolynomialSignDescription (domains j)) :
    ∃ C : ℕ, 0 < C ∧
    ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] {k : ℕ} (n : ℕ)
      (F : Ω → CoefficientSpace k) (outer : Ω → OriginalGaussPlane → OriginalGaussPlane → Prop)
      (chart : ∀ j : Fin J, ∀ ω, OriginalGaussBufferedChart (F ω) n (outer ω))
      (param : Ω → α → ℝ) (radius : Ω → ℝ) (point root : Ω → ι → OriginalGaussPlane)
      (active : Ω → ι → Prop) (eligible : Ω → ι → Fin J → Prop),
    Measurable param → Measurable radius → (∀ i, Measurable (fun ω => point ω i)) →
    (∀ i, MeasurableSet {ω | active ω i}) → (∀ i j, MeasurableSet {ω | eligible ω i j}) →
    (∀ ω i, active ω i → ∃ j, eligible ω i j) →
    ∀ P mass : ℝ, 2 ≤ P →
    (∀ ω, 0 ≤ radius ω ∧ ∀ _j : Fin J, (chart _j ω).domain = projectionFiber (domains _j) (param ω) ∧
      (chart _j ω).domain ⊆ planarCoordinateBox (radius ω)) →
    (∀ ω i j, active ω i → eligible ω i j → (chart j ω).Eligible (point ω i) (root ω i) (P^(-c))) →
    (∀ (ω : Ω) (u : OriginalGaussPlane), {i | active ω i ∧
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω i) ∈ planarSquare u (P^(-c))}.Finite ∧
      ({i | active ω i ∧ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω i) ∈ planarSquare u (P^(-c))}.ncard : ℝ)
        ≤ P^e*mass) →
    ∃ (Piece : Type) (A : Ω → ι → Piece → Prop) (data : Piece → GaussCommonPieceData Ω),
      (∀ i p, MeasurableSet {ω | A ω i p}) ∧
      (∀ ω i, active ω i → ∃! p, A ω i p) ∧
      (∀ ω i p, A ω i p → active ω i) ∧
      ∀ ω, {p : Piece | ∃ i, A ω i p}.Finite ∧
        ({p : Piece | ∃ i, A ω i p}.ncard : ℝ) ≤ P^C*(planarLogSize (radius ω))^C ∧
        ∀ p i, A ω i p →
          let D := data p
          let L := D.L ω
          let W := D.W ω
          let strip := D.strip.strip ω D.stripWidth
          1 ≤ W ∧ W ≤ L ∧ MeasurableSet strip ∧ L*W/P^C ≤ volume.real strip ∧
          D.strip.PhysicalPreparedAt N (P^C) L ω ∧
          {j | A ω j p}.Finite ∧ ({j | A ω j p}.ncard : ℝ) ≤ P^C*mass*L*W ∧
          IsOpen (D.chartDomain ω) ∧ ContinuousOn (D.root ω) (D.chartDomain ω) ∧
          D.root ω (point ω i) = root ω i ∧
          strip ⊆ (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' (D.chartDomain ω) ∧
          strip ⊆ D.endpointRegion ω ∧
          (∀ z ∈ strip, let a := (WithLp.equiv 2 (Fin 2 → ℝ)) z
            D.root ω a ∈ originalGaussRegularRootSet (F ω) n (a 0) (a 1) ∧ outer ω a (D.root ω a)) ∧
          ∀ (fixed normalized : ι → Fin 6 → ℝ) (R : ℝ) (fiber : (Fin 6 → ℝ) → Prop),
            0 ≤ R → dist (originalGaussProjection (normalized i)) (originalGaussProjection (fixed i)) ≤ R →
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω i) = originalGaussProjection (normalized i) →
            (∀ g, fiber g → originalGaussProjection g ∈ D.endpointRegion ω) →
            let S := originalGaussCandidateProjection (fun _ : Unit => fixed i) (fun _ => {g | fiber g})
            volume S ≤ ENNReal.ofReal (Real.pi*(R+2)^2*L^2) ∧ volume S ≠ ⊤ ∧
            volume.real S ≤ Real.pi*(R+2)^2*L^2 := by
  classical
  have hFormat j := gauss_joint_planar_domain_fixed_boolean_format (domains j) (hDomains j)
  choose s d bool coefficients hContinuous hSpecialize using hFormat
  have h j := gauss_assignment_of_buffered_chart_with_finite_volume.{u,v}
    hDD hCAD hCell hHardt hQE hPiece hMono (s j) (d j) N c e
  choose exp hExp saved using h
  have h' j := saved j (bool j)
  choose partition Prepared H using h'
  let M := Finset.univ.sup exp
  let C := M+J+1
  refine ⟨C,by dsimp [C]; omega,?_⟩
  intro Ω ι _ k n F outer chart param radius point root active eligible hP hR hPoint hActive hEligible hCov
    P mass hScale hDomains' hBuf hDensity
  let tagEligible (ω : Ω) (i : ι) (j : Fin J) := active ω i ∧ eligible ω i j
  have hTagMeas (i : ι) (j : Fin J) : MeasurableSet {ω | tagEligible ω i j} := (hActive i).inter (hEligible i j)
  have hTagExist (ω : Ω) (i : ι) (hAct : active ω i) : ∃ j, tagEligible ω i j := by
    obtain ⟨j,hj⟩ := hCov ω i hAct
    exact ⟨j,hAct,hj⟩
  obtain ⟨A,hAM,hASub,hAUnique⟩ := originalGauss_first_chart_is_borel_assignment tagEligible active hTagMeas hTagExist
  let localParam (j : Fin J) := coefficients j ∘ param
  have hParam j : Measurable (localParam j) := (hContinuous j).measurable.comp hP
  have hChart (j : Fin J) (ω : Ω) := (hDomains' ω).2 j
  have hFormat (j : Fin J) (ω : Ω) : (chart j ω).domain = projectionFiber
      (universalPolynomialBooleanSet (Fin 2) (s j) (d j) (bool j)) (localParam j ω) :=
    (hChart j ω).1.trans (hSpecialize j (param ω))
  have hLocal (j : Fin J) (ω : Ω) := original_square_local_packing_subset
    (fun i => (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω i)) (P^(-c)) (P^e*mass)
    (show {i | A ω i j} ⊆ {i | active ω i} from fun i h => (hASub ω i j h).1) (hDensity ω)
  have each j := H j Ω ι n F outer (chart j) (fun ω i => A ω i j) (localParam j) radius point root
    (fun i => hAM i j) (hParam j) hR hPoint P mass hScale
    (fun ω => ⟨(hDomains' ω).1,hFormat j ω,(hChart j ω).2⟩)
    (fun ω i hi => hBuf ω i j (hASub ω i j hi).1 (hASub ω i j hi).2) (hLocal j)
  have hP₀ : 0 ≤ P := by linarith only [hScale]
  let Pieces (j : Fin J) := ℤ × Fin (partition j).count
  let Piece := (j : Fin J) × Pieces j
  let Assigned (ω : Ω) (i : ι) (p : Piece) : Prop :=
    originalDyadicComponentAssigned (partition p.1) (fun z i => A z i p.1)
      (localParam p.1) radius point ω i p.2.1 p.2.2
  let vp (p : Piece) := originalDyadicPositiveParameters (localParam p.1) radius p.2.1
  have hmVp (p : Piece) := measurable_originalDyadicPositiveParameters (localParam p.1) radius p.2.1 (hParam p.1) hR
  let data (p : Piece) : GaussCommonPieceData Ω := {
    L := fun ω => roundedDyadicScale (originalJointComponentScale (partition p.1) p.2.2 (vp p ω).val)
    W := fun _ => roundedDyadicScale ((2:ℝ)^p.2.1)
    widths_measurable := (published_originalJointRoundedScales_measurable hQE (partition p.1) p.2.2).comp
      (measurable_subtype_coe.comp (hmVp p))
    stripWidth := (2:ℝ)^p.2.1
    strip := (Prepared p.1 p.2.2).comp (vp p) (hmVp p)
    chartDomain := fun ω => (chart p.1 ω).domain
    root := fun ω => (chart p.1 ω).root
    component := fun ω => bufferedBandComponent ((WithLp.equiv 2 (Fin 2→ℝ)).symm '' (chart p.1 ω).domain)
      ((2:ℝ)^p.2.1) ((WithLp.equiv 2 (Fin 2→ℝ)).symm ((Prepared p.1 p.2.2).anchor (vp p ω))) }
  refine ⟨Piece,Assigned,data,fun i p => ((each p.1).1 i p.2.1 p.2.2).1,?_,?_,?_⟩
  · intro ω i hi
    apply originalGauss_first_chart_and_piece_unique A active Pieces
      (fun j ω i p => Assigned ω i ⟨j,p⟩) hAUnique _ (fun j ω i p h => h.1.1) ω i hi
    intro j ω i
    exact ⟨((each j).2 ω).1.1 i,fun ⟨p,hp,_⟩ => hp.1.1⟩
  · intro ω i p h
    exact (hASub ω i p.1 h.1.1).1
  · intro ω
    let occupied (j : Fin J) : Set (Pieces j) := {p | ∃ i, Assigned ω i ⟨j,p⟩}
    have hf (j : Fin J) : (occupied j).Finite := ((each j).2 ω).1.2.1
    have hc (j : Fin J) : ((occupied j).ncard : ℝ) ≤ P^M*(planarLogSize (radius ω))^M :=
      original_count_enlarge_power (by linarith only [hScale]) (Finset.le_sup (f := exp) (Finset.mem_univ j))
        ((each j).2 ω).1.2.2.1
    have hFinite : {p : Piece | ∃ i, Assigned ω i p}.Finite := by
      letI (j : Fin J) : Finite (occupied j) := hf j
      let f : {p : Piece | ∃ i, Assigned ω i p} → ((j : Fin J) × occupied j) := fun p => ⟨p.val.1,⟨p.val.2,p.property⟩⟩
      apply Finite.of_injective f
      intro x y hxy
      exact Subtype.ext (congrArg (fun z : (j : Fin J) × occupied j => (⟨z.1,z.2.val⟩ : Piece)) hxy)
    have hs := originalGauss_finite_tag_count occupied hf _ hc
    have hJ : (J : ℝ) ≤ P^J := by
      calc
        (J : ℝ) ≤ (2:ℝ)^J := by exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
        _ ≤ P^J := pow_le_pow_left₀ (by norm_num) hScale _
    refine ⟨hFinite,?_,?_⟩
    · calc
        _ ≤ J*(P^M*(planarLogSize (radius ω))^M) := hs
        _ ≤ P^J*(P^M*(planarLogSize (radius ω))^M) := mul_le_mul_of_nonneg_right hJ
          (mul_nonneg (pow_nonneg hP₀ _) (pow_nonneg (planarLogSize_pos _).le _))
        _ = P^(M+J)*(planarLogSize (radius ω))^M := by rw [pow_add]; ring
        _ ≤ P^C*(planarLogSize (radius ω))^C := mul_le_mul
          (pow_le_pow_right₀ (by linarith only [hScale]) (by dsimp [C]; omega))
          (pow_le_pow_right₀ (planarLogSize_one_le _) (by dsimp [C]; omega))
          (pow_nonneg (planarLogSize_pos _).le _) (pow_nonneg hP₀ _)
    · intro p i hi D L W strip
      have hExpC : exp p.1 ≤ C := (Finset.le_sup (f := exp) (Finset.mem_univ p.1)).trans (by dsimp [C]; omega)
      have hPower : P^exp p.1 ≤ P^C := pow_le_pow_right₀ (by linarith only [hScale]) hExpC
      have hData := (each p.1).2 ω
      obtain ⟨hW,hWL,hm,hs,hArea,hPrep,hLift,hAreaFix⟩ := hData.2 i p.2.1 p.2.2 hi
      have hLabels := hData.1.2.2.2 p.2.1 p.2.2
      have hPosL : 0 < L := zero_lt_one.trans_le (hW.trans hWL)
      have hMass : 0 ≤ mass := original_square_density_nonnegative (active ω)
        (fun i => (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω i)) (P^(-c)) P e mass (by positivity)
        (fun u => (hDensity ω u).2)
      have hc := hASub ω i p.1 hi.1.1
      have hBound := hBuf ω i p.1 hc.1 hc.2
      refine ⟨hW,hWL,hm,?_,?_,hLabels.1,?_,(chart p.1 ω).open_domain,(chart p.1 ω).continuous,
        hBound.2,hs,subset_union_right,hLift,hAreaFix⟩
      · exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ L*W) (by positivity) hPower).trans hArea
      · exact hPrep.mono_constant hPosL hPower
      · exact hLabels.2.1.trans (by gcongr)

end PaperI
