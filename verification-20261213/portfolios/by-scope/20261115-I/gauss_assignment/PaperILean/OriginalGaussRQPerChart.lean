import PaperILean.OriginalGaussBufferedCharts
import PaperILean.OriginalGaussStripEndpoint
import PaperILean.OriginalUniformPlanarPackage

/-! Apply the accepted I1242 construction to one of the actual buffered
Gauss charts. The source index is carried unchanged and both the component
and strip have the same regular full-parent lift. -/
noncomputable section
namespace PaperI
open Set Metric MeasureTheory

universe u v

theorem gauss_assignment_of_buffered_chart_with_finite_volume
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
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] {k : ℕ} (n : ℕ)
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
              volume S ≤ ENNReal.ofReal (Real.pi*(R+2)^2*L^2) ∧ volume S ≠ ⊤ ∧
              volume.real S ≤ Real.pi*(R+2)^2*L^2 := by
  obtain ⟨Nc,H,K,m,_,_,hm,C,_,hPackage⟩ :=
    published_inputFormat_original_planar_strip_package.{u,v} hDD hCAD hCell hHardt hQE hPiece hMono s d N c r
  refine ⟨m,hm,?_⟩
  intro b
  obtain ⟨D,_,B,hB,hpack⟩ := hPackage b
  refine ⟨D,B,?_⟩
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
  obtain ⟨_,hW,hL,hprep,_,_,_,_,hvol⟩ := hrB
  obtain ⟨hsub,hmeas,_,harea,hendpoint⟩ := hvol E hT hE hbounded hproj' hbox''
  refine ⟨hW,hL,hmeas,hsub,harea,hprep,?_,?_⟩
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
    have h := originalGaussCandidateProjection_area
      (fun _ : Unit => fixed j) (fun _ : Unit => normalized j) (fun _ => {g | fiber g})
      hR (by linarith only [hW,hL])
      (fun _ => hcompare.trans (le_mul_of_one_le_right hR (hW.trans hL)))
      (fun _ g hg => by
        rw [← hnom]
        exact mem_closedBall.mp ((hendpoint _ hPj).1 (hCand g hg)))
    exact h

end PaperI
