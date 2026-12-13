import PaperILean.OriginalGaussRQStoppedModel
import PaperILean.Nov17PlanarCenterlineGraph

/-! The fixed Gauss point envelope for the actual I1268 assignment.
The original proof constructs containment before taking its volume. Carry
that containment through the same assignment, with the same data and tags. -/

noncomputable section
namespace PaperI
open Set Metric MeasureTheory FirstOrder SectionIntervalTransport FixedDRelativeStage
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
universe v

structure GaussCenterlineSchema where
  Parameter : Type
  finiteParameter : Finite Parameter
  graph : Fin 5 → Set ((Parameter ⊕ Fin 2) → ℝ)
  definable_graph : ∀ j, (univ : Set ℝ).Definable Language.ring (graph j)

def GaussCenterlineSchema.Realizes {Ω : Type} [MeasurableSpace Ω]
    (C : GaussCenterlineSchema) (B : OriginalBorelStripFamily Ω) (ω : Ω) : Prop :=
  ∃ (j : Fin 5) (p : C.Parameter → ℝ),
    ∀ x∈Icc (B.left ω) (B.right ω), ∀ y, Sum.elim p ![x,y] ∈ C.graph j ↔ y=B.graph (ω,x)

def GaussStripPhysicalScales {Ω : Type} [MeasurableSpace Ω]
    (B : OriginalBorelStripFamily Ω) (ω : Ω) (L W width Q : ℝ) : Prop :=
  L/Q ≤ B.right ω-B.left ω ∧ B.right ω-B.left ω≤L ∧ W/Q≤width/4 ∧ width/4≤W

theorem GaussStripPhysicalScales.mono_const {Ω : Type} [MeasurableSpace Ω]
    {B : OriginalBorelStripFamily Ω} {ω : Ω} {L W width Q Q' : ℝ}
    (h : GaussStripPhysicalScales B ω L W width Q)
    (hL : 0≤L) (hW : 0≤W) (hQ : 0<Q) (hQQ' : Q≤Q') :
    GaussStripPhysicalScales B ω L W width Q' :=
  ⟨(div_le_div_of_nonneg_left hL hQ hQQ').trans h.1,h.2.1,
    (div_le_div_of_nonneg_left hW hQ hQQ').trans h.2.2.1,h.2.2.2⟩

theorem gauss_assignment_of_buffered_chart_with_fixed_envelope
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) (s d N : ℕ) (c r : ℝ) :
    ∃ m : ℕ, 0 < m ∧
      ∀ b : (Fin s → Bool × Bool) → Bool,
      ∃ D : JointComponentPartition (planarBoundedBandFamily (universalPolynomialBooleanSet (Fin 2) s d b)),
      ∃ B : Fin D.count → OriginalBorelStripFamily
        (originalJointPositiveWidthDomain (Fin s × (Fin 2 → Fin (d+1)))),
      (∀ i : Fin D.count, (B i).HasCenterlineGraphFamily
        (fun p => (projectionFiber (D.part i) p.val).Nonempty)) ∧
      ∀ (Ω : Type) (ι : Type v) [MeasurableSpace Ω] {k : ℕ} (n : ℕ)
        (F : Ω → CoefficientSpace k)
        (outer : Ω → OriginalGaussPlane → OriginalGaussPlane → Prop)
        (chart : ∀ ω, OriginalGaussBufferedChart (F ω) n (outer ω))
        (active : Ω → ι → Prop)
        (param : Ω → (Fin s × (Fin 2 → Fin (d+1))) → ℝ)
        (radius : Ω → ℝ) (point root : Ω → ι → OriginalGaussPlane),
      (∀ i, MeasurableSet {ω | active ω i}) →
      Measurable param → Measurable radius → (∀ i, Measurable (fun ω => point ω i)) →
      ∀ (P mass : ℝ), 2 ≤ P →
      (∀ ω, 0 ≤ radius ω ∧
        (chart ω).domain=projectionFiber (universalPolynomialBooleanSet (Fin 2) s d b) (param ω) ∧
        (chart ω).domain ⊆ planarCoordinateBox (radius ω)) →
      (∀ ω j, active ω j → (chart ω).Eligible (point ω j) (root ω j) (P^(-c))) →
      (∀ (ω : Ω) (u : OriginalGaussPlane), {j | active ω j ∧
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω j) ∈ planarSquare u (P^(-c))}.Finite ∧
        ({j | active ω j ∧
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω j) ∈ planarSquare u (P^(-c))}.ncard : ℝ) ≤ P^r*mass) →
      (∀ (j : ι) (t : ℤ) (i : Fin D.count),
        MeasurableSet {ω | originalDyadicComponentAssigned D active param radius point ω j t i} ∧
        Measurable (fun ω => (roundedDyadicScale (originalJointComponentScale D i
          (originalDyadicPositiveParameters param radius t ω).val),roundedDyadicScale ((2:ℝ)^t))) ∧
        MeasurableSet {z : Ω × OriginalGaussEuclideanPlane |
          z.2 ∈ (B i).strip (originalDyadicPositiveParameters param radius t z.1) ((2:ℝ)^t)}) ∧
      ∀ ω, OriginalDyadicPackingBounds D active param radius point ω m P mass ∧
        ∀ (j : ι) (t : ℤ) (i : Fin D.count),
          originalDyadicComponentAssigned D active param radius point ω j t i →
          let v := originalDyadicPositiveParameters param radius t ω
          let L := roundedDyadicScale (originalJointComponentScale D i v.val)
          let W := roundedDyadicScale ((2:ℝ)^t)
          let E := (WithLp.equiv 2 (Fin 2→ℝ)).symm '' (chart ω).domain
          let strip := (B i).strip v ((2:ℝ)^t)
          1 ≤ W ∧ W ≤ L ∧ MeasurableSet strip ∧ strip ⊆ E ∧
            L*W/(P^m) ≤ volume.real strip ∧ (B i).PhysicalPreparedAt N (P^m) L v ∧
            GaussStripPhysicalScales (B i) v L W ((2:ℝ)^t) (P^m) ∧
            LipschitzOnWith 1 (fun x => (B i).graph (v,x)) (Icc ((B i).left v) ((B i).right v)) ∧
            (∀ z ∈ strip, let a := (WithLp.equiv 2 (Fin 2→ℝ)) z
              (chart ω).root a ∈ originalGaussRegularRootSet (F ω) n (a 0) (a 1) ∧
                outer ω a ((chart ω).root a)) ∧
            ∀ (fixed normalized : ι → Fin 6 → ℝ) (R : ℝ)
              (fiber : (Fin 6 → ℝ) → Prop), 0 ≤ R →
              dist (originalGaussProjection (normalized j)) (originalGaussProjection (fixed j)) ≤ R →
              (WithLp.equiv 2 (Fin 2→ℝ)).symm (point ω j) = originalGaussProjection (normalized j) →
              (∀ g, fiber g → originalGaussProjection g ∈ bufferedBandComponent E ((2:ℝ)^t)
                ((WithLp.equiv 2 (Fin 2→ℝ)).symm ((B i).anchor v)) ∪ strip) →
              let S := originalGaussCandidateProjection (fun _ : Unit => fixed j) (fun _ => {g | fiber g})
              S ⊆ closedBall 0 ((R+2)*L) := by
  obtain ⟨Nc,H,K,m,_,_,hm,C,_,hPackage⟩ :=
    published_inputFormat_original_planar_strip_package_with_centerline.{0,v} hDD hCAD hCell hHardt hQE hPiece hMono s d N c r
  refine ⟨m,hm,?_⟩
  intro b
  obtain ⟨D,_,B,⟨hB,hBgraph,hBslope⟩,hpack⟩ := hPackage b
  refine ⟨D,B,hBgraph,?_⟩
  intro Ω ι _ k n F outer chart active param radius point root ha hp hr hx P mass hP hbox hbuffer hlocal
  have hG : HasPolynomialSignDescription (universalPolynomialBooleanSet (Fin 2) s d b) := by
    refine ⟨originalUniversalPlanarAtoms s d,?_⟩
    intro x y hxy
    have hs : polynomialFamilySignCode (universalCoefficientPolynomial (Fin 2) s d) x =
        polynomialFamilySignCode (universalCoefficientPolynomial (Fin 2) s d) y :=
      (polynomialFamilySignCode_eq_iff _ _ _).mpr
        (fun i => hxy _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    change (b (polynomialFamilySignCode _ x) = true) ↔ (b (polynomialFamilySignCode _ y) = true)
    rw [hs]
  refine ⟨fun j t i => original_planar_assignment_measurable hQE hG D i (B i)
    active param radius point ha hp hr hx j t,?_⟩
  intro ω
  let e := WithLp.equiv 2 (Fin 2→ℝ)
  let E := e.symm '' (chart ω).domain
  have hE : IsOpen E := by
    have he : E = e ⁻¹' (chart ω).domain := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        simpa only [Set.mem_preimage,Equiv.apply_symm_apply] using hx
      · intro hz
        exact ⟨e z,hz,Equiv.symm_apply_apply _ _⟩
    rw [he]
    exact (chart ω).open_domain.preimage (PiLp.continuous_equiv 2 (fun _ : Fin 2 => ℝ))
  have hbounded : Bornology.IsBounded E := (chart ω).bounded
  obtain ⟨hT,hproj,hbox'⟩ := hbox ω
  have himage : e '' E = (chart ω).domain := by simp [E,Set.image_image]
  have hproj' : e '' E = _ := himage.trans hproj
  have hbox'' : e '' E ⊆ planarCoordinateBox (radius ω) := himage ▸ hbox'
  have hbuf (j : ι) (hj : active ω j) : P^(-c) ≤ infDist (e.symm (point ω j)) Eᶜ :=
    originalGauss_buffer_to_euclidean_infDist hbounded (point ω j) (P^(-c)) (hbuffer ω j hj).1
  refine ⟨hpack Ω ι active param radius point ω E hE hbounded hT hproj' hbox'' P mass hP hbuf
    (hlocal ω),?_⟩
  intro j t i hj v L W E' strip
  have hact : active ω j := hj.1.1
  have hrB := originalDyadicAssigned_rounded_strip D i (B i) N m c
    (fun p h => (hB i p h).2) active param radius point hE hT hproj' hbox'' P hP (hbuf j hact) hj
  obtain ⟨_,hW,hL,hprep,hLa,hLb,hWa,hWb,hvol⟩ := hrB
  obtain ⟨hsub,hmeas,_,harea,hendpoint⟩ := hvol E hT hE hbounded hproj' hbox''
  refine ⟨hW,hL,hmeas,hsub,harea,hprep,⟨hLa,hLb,hWa,hWb⟩,hBslope i v ⟨point ω j,hj.2⟩,?_,?_⟩
  · intro z hz a
    obtain ⟨q,hq,heq⟩ := hsub hz
    have hq' : q = a := (Equiv.apply_symm_apply e q).symm.trans (congrArg e heq)
    have ha : a ∈ (chart ω).domain := hq' ▸ hq
    exact (chart ω).retained a ha
  · intro fixed normalized R fiber hR hcompare hnom hCand
    have hPj : e.symm (point ω j) ∈ bufferedBandComponent E ((2:ℝ)^t) (e.symm ((B i).anchor v)) := by
      have hz : point ω j ∈ projectionFiber (D.part i) v.val := hj.2
      have ha : (B i).anchor v ∈ projectionFiber (D.part i) v.val := (hB i v ⟨_,hz⟩).1.1
      have ha' : e (e.symm ((B i).anchor v)) ∈ projectionFiber (D.part i) v.val := by
        simpa only [Equiv.apply_symm_apply] using ha
      have heq := originalJointBand_part_eq_component D (param ω) hT
        (zpow_pos (by norm_num : (0:ℝ)<2) t) hE hproj' hbox'' i (e.symm ((B i).anchor v)) ha'
      change point ω j ∈ projectionFiber (D.part i)
        (Sum.elim (Sum.elim (param ω) (fun _ => radius ω)) (fun _ => (2:ℝ)^t)) at hz
      rw [heq] at hz
      obtain ⟨x,hx,hx'⟩ := hz
      rwa [← hx',Equiv.symm_apply_apply]
    have h := originalGaussCandidateProjection_subset_ball
      (fun _ : Unit => fixed j) (fun _ : Unit => normalized j) (fun _ => {g | fiber g})
      R L
      (fun _ => hcompare.trans (le_mul_of_one_le_right hR (hW.trans hL)))
      (fun _ g hg => by
        rw [← hnom]
        exact mem_closedBall.mp ((hendpoint _ hPj).1 (hCand g hg)))
    exact h

theorem gauss_common_I1242_fixed_envelope {α : Type*} [Fintype α] {J : ℕ}
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) (N : ℕ) (c e : ℝ)
    (domains : Fin J → Set ((α ⊕ Fin 2) → ℝ))
    (hDomains : ∀ j, HasPolynomialSignDescription (domains j)) :
    ∃ C : ℕ, 0 < C ∧
    ∃ (Tag : Type) (_ : Finite Tag) (schema : Tag → GaussCenterlineSchema),
    ∀ (Ω : Type) (ι : Type v) [MeasurableSpace Ω] {k : ℕ} (n : ℕ)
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
      ∃ pieceTag : Piece → Tag,
      (∀ i p, MeasurableSet {ω | A ω i p}) ∧
      (∀ ω i, active ω i → ∃! p, A ω i p) ∧
      (∀ ω i p, A ω i p → active ω i) ∧
      (∀ p ω, (∃ i, A ω i p) → (schema (pieceTag p)).Realizes (data p).strip ω) ∧
      ∀ ω, {p : Piece | ∃ i, A ω i p}.Finite ∧
        ({p : Piece | ∃ i, A ω i p}.ncard : ℝ) ≤ P^C*(planarLogSize (radius ω))^C ∧
        ∀ p i, A ω i p →
          let D := data p
          let L := D.L ω
          let W := D.W ω
          let strip := D.strip.strip ω D.stripWidth
          1 ≤ W ∧ W ≤ L ∧ MeasurableSet strip ∧ L*W/P^C ≤ volume.real strip ∧
          D.strip.PhysicalPreparedAt N (P^C) L ω ∧
          GaussStripPhysicalScales D.strip ω L W D.stripWidth (P^C) ∧
          LipschitzOnWith 1 (fun x => D.strip.graph (ω,x)) (Icc (D.strip.left ω) (D.strip.right ω)) ∧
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
            S ⊆ closedBall 0 ((R+2)*L) := by
  classical
  have hFormat j := gauss_joint_planar_domain_fixed_boolean_format (domains j) (hDomains j)
  choose s d bool coefficients hContinuous hSpecialize using hFormat
  have h j := gauss_assignment_of_buffered_chart_with_fixed_envelope.{v}
    hDD hCAD hCell hHardt hQE hPiece hMono (s j) (d j) N c e
  choose exp hExp saved using h
  have h' j := saved j (bool j)
  choose partition Prepared hPrepared using h'
  let H := fun j => (hPrepared j).2
  let M := Finset.univ.sup exp
  let C := M+J+1
  let Tag := (j : Fin J) × Fin (partition j).count
  have hGraph (t : Tag) := (hPrepared t.1).1 t.2
  choose ρ hFinite G hDef hRealize using hGraph
  let schema (t : Tag) : GaussCenterlineSchema := ⟨ρ t,hFinite t,G t,hDef t⟩
  refine ⟨C,by dsimp [C]; omega,Tag,inferInstance,schema,?_⟩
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
  let pieceTag (p : Piece) : Tag := ⟨p.1,p.2.2⟩
  refine ⟨Piece,Assigned,data,pieceTag,fun i p => ((each p.1).1 i p.2.1 p.2.2).1,?_,?_,?_,?_⟩
  · intro ω i hi
    apply originalGauss_first_chart_and_piece_unique A active Pieces
      (fun j ω i p => Assigned ω i ⟨j,p⟩) hAUnique _ (fun j ω i p h => h.1.1) ω i hi
    intro j ω i
    exact ⟨((each j).2 ω).1.1 i,fun ⟨p,hp,_⟩ => hp.1.1⟩
  · intro ω i p h
    exact (hASub ω i p.1 h.1.1).1
  · intro p ω hActive
    obtain ⟨i,hi⟩ := hActive
    exact hRealize (pieceTag p) (vp p ω) ⟨point ω i,hi.2⟩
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
      obtain ⟨hW,hWL,hm,hs,hArea,hPrep,hScales,hSlope,hLift,hAreaFix⟩ := hData.2 i p.2.1 p.2.2 hi
      have hLabels := hData.1.2.2.2 p.2.1 p.2.2
      have hPosL : 0 < L := zero_lt_one.trans_le (hW.trans hWL)
      have hMass : 0 ≤ mass := original_square_density_nonnegative (active ω)
        (fun i => (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω i)) (P^(-c)) P e mass (by positivity)
        (fun u => (hDensity ω u).2)
      have hc := hASub ω i p.1 hi.1.1
      have hBound := hBuf ω i p.1 hc.1 hc.2
      refine ⟨hW,hWL,hm,?_,?_,?_,hSlope,hLabels.1,?_,(chart p.1 ω).open_domain,(chart p.1 ω).continuous,
        hBound.2,hs,subset_union_right,hLift,hAreaFix⟩
      · exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ L*W) (by positivity) hPower).trans hArea
      · exact hPrep.mono_constant hPosL hPower
      · exact hScales.mono_const hPosL.le (zero_le_one.trans hW) (by positivity) hPower
      · exact hLabels.2.1.trans (by gcongr)

theorem published_gauss_RQ_family_assignment_envelope {k m : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (hBez : PublishedBivariateNonsingularBezout)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition) (hCover : PublishedFiniteConnectedCover)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hPlain : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) (N B₀ e E : ℕ)
    (family : GaussRQModelFamily k) (hModels : (univ : Set ℝ).Definable Language.ring family) :
    ∃ C : ℕ, 0 < C ∧
    ∃ (Tag : Type) (_ : Finite Tag) (schema : Tag → GaussCenterlineSchema),
    ∀ (Ω : Type) (ι : Type v) [MeasurableSpace Ω] [Fintype ι]
      (F : Ω → CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame)
      (s : OriginalGaussWindowBounds) (d : Fin 3 → ℝ) (K δ T P Λ : ℝ)
      (point root : Ω → ι → OriginalGaussPlane) (active : Ω → ι → Prop) (fixed : ι → Fin 6 → ℝ),
    2 ≤ P → 0 ≤ T → 0 ≤ Λ → (∀ i, 0 < d i) → 1 ≤ K → 0 < δ → K⁻¹ ≤ δ →
    OriginalGaussWindowMargins s δ → s.launchNorm ≤ P^B₀ → K ≤ P^B₀ → (P^B₀)⁻¹ ≤ δ →
    Measurable F → (∀ i, Measurable (fun ω => point ω i)) → (∀ i, Measurable (fun ω => root ω i)) →
    (∀ i, MeasurableSet {ω | active ω i}) →
    (∀ ω i, active ω i → gaussOriginalInner (F ω) (m-1) q B d s
        (gaussModelsAt family (gaussCutPhaseParams (F ω) q B s d 0 0 0 T)) (point ω i) (root ω i) ∧
      point ω i ∈ planarCoordinateBox T ∧ relativeMatrixSize
        (originalGaussLiftFrame (n := m-1) (F ω) (point ω i) (root ω i)) (fixed i) ≤ P^e) →
    (∀ i S, (2:ℝ) ≤ S → ((Finset.univ.filter (fun j =>
      ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ S)).card : ℝ) ≤ Λ*S^E) →
    ∃ (Piece : Type) (Assign : Ω → ι → Piece → Prop) (data : Piece → GaussCommonPieceData Ω),
      ∃ pieceTag : Piece → Tag,
      (∀ i p, MeasurableSet {ω | Assign ω i p}) ∧
      (∀ ω i, active ω i → ∃! p, Assign ω i p) ∧
      (∀ ω i p, Assign ω i p → active ω i) ∧
      (∀ p ω, (∃ i, Assign ω i p) → (schema (pieceTag p)).Realizes (data p).strip ω) ∧
      ∀ ω, {p : Piece | ∃ i, Assign ω i p}.Finite ∧
        ({p : Piece | ∃ i, Assign ω i p}.ncard : ℝ) ≤ P^C*(planarLogSize T)^C ∧
        ∀ p i, Assign ω i p →
          let D := data p
          let L := D.L ω
          let W := D.W ω
          let strip := D.strip.strip ω D.stripWidth
          1 ≤ W ∧ W ≤ L ∧ MeasurableSet strip ∧ D.S ω/P^C ≤ volume.real strip ∧
          D.strip.PhysicalPreparedAt N (P^C) L ω ∧
          GaussStripPhysicalScales D.strip ω L W D.stripWidth (P^C) ∧
          LipschitzOnWith 1 (fun x => D.strip.graph (ω,x)) (Icc (D.strip.left ω) (D.strip.right ω)) ∧
          {j | Assign ω j p}.Finite ∧ ({j | Assign ω j p}.ncard : ℝ) ≤ P^C*Λ*D.S ω ∧
          IsOpen (D.chartDomain ω) ∧ ContinuousOn (D.root ω) (D.chartDomain ω) ∧
          D.root ω (point ω i) = root ω i ∧
          strip ⊆ (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' (D.chartDomain ω) ∧ strip ⊆ D.endpointRegion ω ∧
          (∀ z ∈ strip, let a := (WithLp.equiv 2 (Fin 2 → ℝ)) z
            D.root ω a ∈ originalGaussRegularRootSet (F ω) (m-1) (a 0) (a 1) ∧
            gaussOriginalOuter (F ω) (m-1) q B d s
              (gaussModelsAt family (gaussCutPhaseParams (F ω) q B s d 0 0 0 T)) a (D.root ω a)) ∧
          let S := originalGaussCandidateProjection (fun _ : Unit => fixed i)
            (fun _ => {g | originalGaussProjection g ∈ D.endpointRegion ω})
          S ⊆ closedBall 0 ((2*P^e+2)*L) := by
  classical
  let family' := gaussRadiusIndependentFamily family
  have hFamily' := gauss_radiusIndependentFamily_definable family hModels
  obtain ⟨C₀,L₀,A₀,hC₀,hL₀,hA₀,J,tags,hAtlas⟩ := published_gauss_family_common_buffered_atlas hm hmk
    hBez hCAD hCover hPlain hQE hMono family' hFamily' 
  obtain ⟨C₁,L₁,A₁,hC₁,hL₁,hA₁,hPack⟩ := gauss_original_RQ_indexed_packing.{v} k hBez
  obtain ⟨c,hc,hWidth⟩ := gauss_assignment_width_uniform hC₀ hL₀ hA₀ hC₁ hL₁ hA₁ B₀
  let Z := (k-m+1)*((k-m+1)-1)
  let eLoc := Z+(2*e+14)*E
  have hDomain (j : Fin J) := hQE.finite_sign_description _ (tags j).domain_def
  obtain ⟨M,hM,Tag,hFinite,schema,hAssign⟩ := gauss_common_I1242_fixed_envelope.{v} hDD hCAD hCell hHardt hQE hPiece hMono
    N (c:ℝ) (eLoc:ℝ) (fun j => (tags j).domain) hDomain
  let C := 2*M+(2*e+6)+1
  refine ⟨C,by dsimp [C]; omega,Tag,hFinite,schema,?_⟩
  intro Ω ι _ _ F q B s d K δ T P Λ point root active fixed hP hT hΛ hd hK hδ hKδ hGap hH hKpow hδpow
    hF hPoint hRoot hActive hInner hOriginal
  let width := P^(-(c:ℝ))
  let r := 4*width
  let R := gaussRQRadius C₀ L₀ A₀ s K δ
  let ρ := gaussRQDisc C₀ s K δ
  obtain ⟨hw,hr1,hrR,hPackWidth⟩ := hWidth s K δ P hP hGap.launchNorm hK hH hKpow hδpow
  have hr : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ 1 := hr1
  let p (ω : Ω) := gaussCutPhaseParams (F ω) q B s d r R ρ T
  have hp : Measurable p := by
    apply measurable_pi_lambda
    rintro ((((i|i)|i)|i)|i)
    · exact (measurable_pi_apply i).comp hF
    all_goals exact measurable_const
  let models (ω : Ω) := gaussModelsAt family (gaussCutPhaseParams (F ω) q B s d 0 0 0 T)
  let outer (ω : Ω) := gaussOriginalOuter (F ω) (m-1) q B d s (models ω)
  let gauss (ω : Ω) (i : ι) := originalGaussLiftFrame (n := m-1) (F ω) (point ω i) (root ω i)
  let witness (ω : Ω) (i : ι) := Sum.elim (p ω)
    (Sum.elim (Sum.elim (originalUpperCoefficientPullback (F ω) (gauss ω i)) (gauss ω i)) (Sum.elim (point ω i) (root ω i)))
  let eligible (ω : Ω) (i : ι) (j : Fin J) := witness ω i ∈ (tags j).eligible
  have hWit (i : ι) : Measurable (fun ω => witness ω i) := by
    exact gauss_measurable_witness (n := m-1) hQE hPlain p hp
      (fun ω => point ω i) (fun ω => root ω i) (hPoint i) (hRoot i)
  have hEligible (i : ι) (j : Fin J) : MeasurableSet {ω | eligible ω i j} := by
    have h := hasPolynomialSignDescription_borel (hQE.finite_sign_description _ (tags j).eligible_def)
    rw [← BorelSpace.measurable_eq] at h
    exact hWit i h
  have h (ω : Ω) := hAtlas (F ω) q B s d K δ r T hd hK hδ hKδ hGap hr hrR
  choose chart hDomain' hEl using h
  have hb (ω : Ω) (i : ι) (j : Fin J) (hi : active ω i) (hj : eligible ω i j) :
      (chart ω j).Eligible (point ω i) (root ω i) width := by
    have h' := (hEl ω (point ω i) (root ω i) (hInner ω i hi).1 (hInner ω i hi).2.1).1 j hj
    simpa only [r,show 4*width/4=width by ring] using h'
  have hP₁ : 1 ≤ P := by linarith
  have hP₀ : 0 < P := by linarith
  have hDens (ω : Ω) (u : OriginalGaussPlane) :
      let U := {i | active ω i ∧ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (point ω i) ∈ planarSquare u width}
      U.Finite ∧ (U.ncard : ℝ) ≤ P^(eLoc:ℝ)*Λ := by
    intro U
    let l := U.toFinset
    have hl (i : ι) : i ∈ l ↔ i ∈ U := Set.mem_toFinset
    have h2 : 2 ≤ P^(2*(e:ℝ)+14) := by
      apply hP.trans
      calc
        P = P^(1:ℝ) := (Real.rpow_one P).symm
        _ ≤ P^(2*(e:ℝ)+14) := Real.rpow_le_rpow_of_exponent_le hP₁ (by linarith [Nat.cast_nonneg (α:=ℝ) e])
    have hOld (i : ι) (_hi : i ∈ l) (S : ℝ) (hS : 2 ≤ S) :
        ((l.filter (fun j => ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ S)).card : ℝ)
          ≤ Λ*S^(E:ℝ) := by
      let pred (j : ι) := ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ S
      have hsub : l.filter pred ⊆ Finset.univ.filter pred :=
        Finset.filter_subset_filter pred (Finset.subset_univ l)
      apply (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      simpa only [Real.rpow_natCast] using hOriginal i S hS
    have hSquare := hPack m hm hmk (F ω) q B d s K δ (models ω) hd hK hδ hKδ hGap l (point ω) (root ω) fixed u width
      hPackWidth (fun i hi => (hInner ω i ((hl i).mp hi).1).1) (fun i hi => ((hl i).mp hi).2)
      P (e:ℝ) Λ (E:ℝ) hP hΛ h2 (fun i hi => by
        simpa only [Real.rpow_natCast] using (hInner ω i ((hl i).mp hi).1).2.2) hOld
    have hBezP : (Z:ℝ) ≤ P^Z := ((show (Z:ℝ) ≤ (2:ℝ)^Z by exact_mod_cast (Nat.lt_two_pow_self (n := Z)).le)).trans
      (pow_le_pow_left₀ (by norm_num) hP _)
    refine ⟨U.toFinite,?_⟩
    rw [Set.ncard_eq_toFinset_card U U.toFinite,Set.toFinite_toFinset,Real.rpow_natCast]
    apply hSquare.trans
    rw [show 2*(e:ℝ)+14 = ((2*e+14 : ℕ):ℝ) by push_cast; ring,
      Real.rpow_natCast,Real.rpow_natCast,← pow_mul,show eLoc = Z+(2*e+14)*E from rfl,pow_add]
    calc
      _ ≤ P^Z*(Λ*P^((2*e+14)*E)) := mul_le_mul_of_nonneg_right hBezP (by positivity)
      _ = _ := by ring
  obtain ⟨Piece,Assign,data,pieceTag,hAM,hUnique,hBack,hCenterline,hData⟩ := hAssign Ω ι (m-1) F outer (fun j ω => chart ω j)
    p (fun _ => T+r) point root active eligible hp measurable_const hPoint hActive hEligible
    (fun ω i hi => (hEl ω (point ω i) (root ω i) (hInner ω i hi).1 (hInner ω i hi).2.1).2)
    P Λ hP (fun ω => ⟨add_nonneg hT hr.le, hDomain' ω⟩) hb hDens
  have hPC : P^M ≤ P^C := pow_le_pow_right₀ hP₁ (by dsimp [C]; omega)
  refine ⟨Piece,Assign,data,pieceTag,hAM,hUnique,hBack,hCenterline,?_⟩
  intro ω
  obtain ⟨hf,hCount,hD⟩ := hData ω
  have hLog : planarLogSize (T+r) ≤ 2*planarLogSize T := by
    have ht : max 1 (T+r) ≤ 2*max 1 T := by
      refine max_le_iff.mpr ⟨by linarith only [le_max_left (1:ℝ) T],?_⟩
      linarith only [hrle,le_max_left (1:ℝ) T,le_max_right (1:ℝ) T]
    have hl := Real.log_le_log (zero_lt_one.trans_le (le_max_left (1:ℝ) (T+r))) ht
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt (zero_lt_one.trans_le (le_max_left (1:ℝ) T)))] at hl
    dsimp only [planarLogSize]
    linarith only [hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),Real.log_nonneg (le_max_left (1:ℝ) T)]
  have hLog' : planarLogSize (T+r) ≤ P*planarLogSize T := hLog.trans
    (mul_le_mul_of_nonneg_right hP (planarLogSize_pos T).le)
  refine ⟨hf,?_,?_⟩
  · refine hCount.trans ?_
    calc
      _ ≤ P^M*(P*planarLogSize T)^M := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (planarLogSize_pos _).le hLog' _) (by positivity)
      _ = P^(2*M)*planarLogSize T^M := by rw [mul_pow,pow_mul]; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hP₁ (by dsimp [C]; omega))
        (pow_le_pow_right₀ (planarLogSize_one_le _) (by dsimp [C]; omega))
        (pow_nonneg (planarLogSize_pos _).le _) (by positivity)
  · intro piece i hi D L W strip
    obtain ⟨hW,hWL,hMeas,hArea,hPrep,hScales,hSlope,hFin,hCount,hChart,hRootC,hRootE,hContain,hAttach,hRet,hEnd⟩ := hD piece i hi
    have hL : 0 < L := zero_lt_one.trans_le (hW.trans hWL)
    have hW' : 0 ≤ W := zero_le_one.trans hW
    refine ⟨hW,hWL,hMeas,?_,hPrep.mono_constant hL hPC,hScales.mono_const hL.le hW' (by positivity) hPC,hSlope,hFin,?_,hChart,hRootC,hRootE,hContain,hAttach,hRet,?_⟩
    · exact (div_le_div_of_nonneg_left (mul_nonneg hL.le hW') (by positivity) hPC).trans hArea
    · refine hCount.trans ?_
      change P^M*Λ*L*W ≤ P^C*Λ*(L*W)
      rw [mul_assoc (P^M*Λ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPC hΛ) (mul_nonneg hL.le hW')
    · let fiber (g : Fin 6 → ℝ) := originalGaussProjection g ∈ D.endpointRegion ω
      have hDist := (gauss_chart_loss_of_relative_matrix (fixed i) (gauss ω i)).trans
        (mul_le_mul_of_nonneg_left (hInner ω i (hBack ω i piece hi)).2.2 (by norm_num))
      have hCand := hEnd fixed (gauss ω) (2*P^e) fiber (by positivity) hDist
        (gauss_fixed_normalized_point (n := m-1) (F ω) (point ω i) (root ω i)) (fun g hg => hg)
      exact hCand

theorem published_paperI_gauss_assignment_envelope {k m : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (hBez : PublishedBivariateNonsingularBezout)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition) (hCover : PublishedFiniteConnectedCover)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hPlain : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) (N B₀ e E : ℕ)
    (Wref : Set (GaussQuadraticWindowVariables k → ℝ))
    (hWref : (univ : Set ℝ).Definable Language.ring Wref) :
    let family := gaussQuadraticFamilyWithWindow k Wref
    ∃ C : ℕ, 0 < C ∧
    ∃ (Tag : Type) (_ : Finite Tag) (schema : Tag → GaussCenterlineSchema),
    ∀ (Ω : Type) (ι : Type v) [MeasurableSpace Ω] [Fintype ι]
      (F : Ω → CoefficientSpace k) (B : PositiveFrame) (D d : Fin 3 → ℝ)
      (s : OriginalGaussWindowBounds) (δ P Λ d₁ : ℝ)
      (point root : Ω → ι → OriginalGaussPlane) (active : Ω → ι → Prop) (fixed : ι → Fin 6 → ℝ),
    2 ≤ P → 0 ≤ Λ → (∀ i, 0 < d i) → 0 < δ →
    OriginalGaussWindowMargins s δ → s.launchNorm ≤ P^B₀ → (P^B₀)⁻¹ ≤ δ →
    0 < d₁ → d₁ ≤ 1 → (∀ i, 0 < D i) → (∀ i, (D i)⁻¹ ≤ 2*d₁⁻¹) → B.val = Matrix.diagonal D →
    let T := P^(B₀+5)*d₁⁻¹
    Measurable F → (∀ i, Measurable (fun ω => point ω i)) → (∀ i, Measurable (fun ω => root ω i)) →
    (∀ i, MeasurableSet {ω | active ω i}) →
    (∀ ω i, active ω i → gaussOriginalInner (F ω) (m-1) 0 B d s
        (gaussModelsAt family (gaussCutPhaseParams (F ω) 0 B s d 0 0 0 T)) (point ω i) (root ω i) ∧
      relativeMatrixSize
        (originalGaussLiftFrame (n := m-1) (F ω) (point ω i) (root ω i)) (fixed i) ≤ P^e) →
    (∀ i S, (2:ℝ) ≤ S → ((Finset.univ.filter (fun j =>
      ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ S)).card : ℝ) ≤ Λ*S^E) →
    ∃ (Piece : Type) (Assign : Ω → ι → Piece → Prop) (data : Piece → GaussCommonPieceData Ω),
      ∃ pieceTag : Piece → Tag,
      (∀ i p, MeasurableSet {ω | Assign ω i p}) ∧
      (∀ ω i, active ω i → ∃! p, Assign ω i p) ∧
      (∀ ω i p, Assign ω i p → active ω i) ∧
      (∀ p ω, (∃ i, Assign ω i p) → (schema (pieceTag p)).Realizes (data p).strip ω) ∧
      ∀ ω, {p : Piece | ∃ i, Assign ω i p}.Finite ∧
        ({p : Piece | ∃ i, Assign ω i p}.ncard : ℝ) ≤ P^C*(planarLogSize T)^C ∧
        ∀ p i, Assign ω i p →
          let D := data p
          let L := D.L ω
          let W := D.W ω
          let strip := D.strip.strip ω D.stripWidth
          1 ≤ W ∧ W ≤ L ∧ MeasurableSet strip ∧ D.S ω/P^C ≤ volume.real strip ∧
          D.strip.PhysicalPreparedAt N (P^C) L ω ∧
          GaussStripPhysicalScales D.strip ω L W D.stripWidth (P^C) ∧
          LipschitzOnWith 1 (fun x => D.strip.graph (ω,x)) (Icc (D.strip.left ω) (D.strip.right ω)) ∧
          {j | Assign ω j p}.Finite ∧ ({j | Assign ω j p}.ncard : ℝ) ≤ P^C*Λ*D.S ω ∧
          IsOpen (D.chartDomain ω) ∧ ContinuousOn (D.root ω) (D.chartDomain ω) ∧
          D.root ω (point ω i) = root ω i ∧
          strip ⊆ (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' (D.chartDomain ω) ∧ strip ⊆ D.endpointRegion ω ∧
          (∀ z ∈ strip, let a := (WithLp.equiv 2 (Fin 2 → ℝ)) z
            D.root ω a ∈ originalGaussRegularRootSet (F ω) (m-1) (a 0) (a 1) ∧
            gaussOriginalOuter (F ω) (m-1) 0 B d s
              (gaussModelsAt family (gaussCutPhaseParams (F ω) 0 B s d 0 0 0 T)) a (D.root ω a)) ∧
          let S := originalGaussCandidateProjection (fun _ : Unit => fixed i)
            (fun _ => {g | originalGaussProjection g ∈ D.endpointRegion ω})
          S ⊆ closedBall 0 ((2*P^e+2)*L) := by
  classical
  intro family
  obtain ⟨C,hC,Tag,hFinite,schema,hAssign⟩ := published_gauss_RQ_family_assignment_envelope.{v}
    hm hmk hBez hDD hCAD hCell hCover hHardt hPlain hQE hPiece hMono N B₀ e E family
    (gauss_quadratic_family_definable k Wref hWref)
  refine ⟨C,hC,Tag,hFinite,schema,?_⟩
  intro Ω ι _ _ F B D d s δ P Λ d₁ point root active fixed hP hΛ hd hδ hGap hH hδpow
    hd₁ hdOne hD hInv hB T hF hPoint hRoot hActive hInner hPack
  let K := max 1 δ⁻¹
  have hK : 1 ≤ K := le_max_left _ _
  have hKD : K⁻¹ ≤ δ := by
    have h := inv_anti₀ (inv_pos.mpr hδ) (le_max_right (1:ℝ) δ⁻¹)
    simpa only [inv_inv] using h
  have hP1 : 1 ≤ P := by linarith
  have hKP : K ≤ P^B₀ := by
    apply max_le
    · exact one_le_pow₀ hP1
    · simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (pow_pos (by linarith : 0 < P) _)) hδpow
  have hT : 0 ≤ T := by dsimp [T]; positivity
  apply hAssign Ω ι F 0 B s d K δ T P Λ point root active fixed hP hT hΛ hd hK hδ hKD
    hGap hH hKP hδpow hF hPoint hRoot hActive _ hPack
  intro ω i hi
  obtain ⟨hI,hR⟩ := hInner ω i hi
  have hBox := gauss_RQ_carrier_at_inner_lift (F ω) B D d s
    (gaussModelsAt family (gaussCutPhaseParams (F ω) 0 B s d 0 0 0 T)) (point ω i) (root ω i)
    P d₁ B₀ hP hd₁ hdOne hD hInv hB hH hI
  exact ⟨hI,hBox.2.2.1,hR⟩

theorem published_paperI_gauss_stopped_assignment_envelope {k m : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (hBez : PublishedBivariateNonsingularBezout)
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedSemialgebraicCellDecomposition) (hCover : PublishedFiniteConnectedCover)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hPlain : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hPiece : PublishedPiecewiseNashExtensions)
    (hMono : PublishedOneVariableMonotonicity) (N B₀ e E : ℕ)
    (bounds : GaussModelBoundCoordinates → MvPolynomial (GaussCutPhaseParam k) ℝ) :
    let Wref := gaussStoppedModelWindow (m-1) bounds
    let family := gaussQuadraticFamilyWithWindow k Wref
    ∃ C : ℕ, 0 < C ∧
    ∃ (Tag : Type) (_ : Finite Tag) (schema : Tag → GaussCenterlineSchema),
    ∀ (Ω : Type) (ι : Type v) [MeasurableSpace Ω] [Fintype ι]
      (F : Ω → CoefficientSpace k) (B : PositiveFrame) (D d : Fin 3 → ℝ)
      (s : OriginalGaussWindowBounds) (δ P Λ d₁ : ℝ)
      (point root : Ω → ι → OriginalGaussPlane) (active : Ω → ι → Prop) (fixed : ι → Fin 6 → ℝ),
    2 ≤ P → 0 ≤ Λ → (∀ i, 0 < d i) → 0 < δ →
    OriginalGaussWindowMargins s δ → s.launchNorm ≤ P^B₀ → (P^B₀)⁻¹ ≤ δ →
    0 < d₁ → d₁ ≤ 1 → (∀ i, 0 < D i) → (∀ i, (D i)⁻¹ ≤ 2*d₁⁻¹) → B.val = Matrix.diagonal D →
    let T := P^(B₀+5)*d₁⁻¹
    Measurable F → (∀ i, Measurable (fun ω => point ω i)) → (∀ i, Measurable (fun ω => root ω i)) →
    (∀ i, MeasurableSet {ω | active ω i}) →
    (∀ ω i, active ω i → gaussOriginalInner (F ω) (m-1) 0 B d s
        (gaussModelsAt family (gaussCutPhaseParams (F ω) 0 B s d 0 0 0 T)) (point ω i) (root ω i) ∧
      relativeMatrixSize
        (originalGaussLiftFrame (n := m-1) (F ω) (point ω i) (root ω i)) (fixed i) ≤ P^e) →
    (∀ i S, (2:ℝ) ≤ S → ((Finset.univ.filter (fun j =>
      ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ S)).card : ℝ) ≤ Λ*S^E) →
    ∃ (Piece : Type) (Assign : Ω → ι → Piece → Prop) (data : Piece → GaussCommonPieceData Ω),
      ∃ pieceTag : Piece → Tag,
      (∀ i p, MeasurableSet {ω | Assign ω i p}) ∧
      (∀ ω i, active ω i → ∃! p, Assign ω i p) ∧
      (∀ ω i p, Assign ω i p → active ω i) ∧
      (∀ p ω, (∃ i, Assign ω i p) → (schema (pieceTag p)).Realizes (data p).strip ω) ∧
      ∀ ω, {p : Piece | ∃ i, Assign ω i p}.Finite ∧
        ({p : Piece | ∃ i, Assign ω i p}.ncard : ℝ) ≤ P^C*(planarLogSize T)^C ∧
        ∀ p i, Assign ω i p →
          let D := data p
          let L := D.L ω
          let W := D.W ω
          let strip := D.strip.strip ω D.stripWidth
          1 ≤ W ∧ W ≤ L ∧ MeasurableSet strip ∧ D.S ω/P^C ≤ volume.real strip ∧
          D.strip.PhysicalPreparedAt N (P^C) L ω ∧
          GaussStripPhysicalScales D.strip ω L W D.stripWidth (P^C) ∧
          LipschitzOnWith 1 (fun x => D.strip.graph (ω,x)) (Icc (D.strip.left ω) (D.strip.right ω)) ∧
          {j | Assign ω j p}.Finite ∧ ({j | Assign ω j p}.ncard : ℝ) ≤ P^C*Λ*D.S ω ∧
          IsOpen (D.chartDomain ω) ∧ ContinuousOn (D.root ω) (D.chartDomain ω) ∧
          D.root ω (point ω i) = root ω i ∧
          strip ⊆ (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' (D.chartDomain ω) ∧ strip ⊆ D.endpointRegion ω ∧
          (∀ z ∈ strip, let a := (WithLp.equiv 2 (Fin 2 → ℝ)) z
            D.root ω a ∈ originalGaussRegularRootSet (F ω) (m-1) (a 0) (a 1) ∧
            gaussOriginalOuter (F ω) (m-1) 0 B d s
              (gaussModelsAt family (gaussCutPhaseParams (F ω) 0 B s d 0 0 0 T)) a (D.root ω a)) ∧
          let S := originalGaussCandidateProjection (fun _ : Unit => fixed i)
            (fun _ => {g | originalGaussProjection g ∈ D.endpointRegion ω})
          S ⊆ closedBall 0 ((2*P^e+2)*L) :=
  published_paperI_gauss_assignment_envelope hm hmk hBez hDD hCAD hCell hCover hHardt hPlain hQE hPiece hMono N B₀ e E
    (gaussStoppedModelWindow (m-1) bounds) (gauss_stoppedModelWindow_definable (m-1) bounds)

end PaperI
