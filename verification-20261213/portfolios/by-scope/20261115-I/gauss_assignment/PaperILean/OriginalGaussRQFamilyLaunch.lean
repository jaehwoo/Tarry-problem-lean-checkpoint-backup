import PaperILean.OriginalGaussRQModelFamily

/-! Keep the actual cut relation and normalized root disc at one chosen
radius. The exact specialization is the same as the saved cut formula. -/
noncomputable section
namespace PaperI
open Set Metric FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

theorem gauss_familyRelevantCut_with_shared_launch (k : ℕ)
    (hBez : PublishedBivariateNonsingularBezout) (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hQE : PublishedRealSemialgebraicity)
    (m : ℕ) (hm : 2 ≤ m) (hmk : m ≤ k/2)
    (cut : Set ((GaussCutPhaseParam k ⊕ Fin 2) → ℝ)) (family : GaussRQModelFamily k)
    (hCut : (univ : Set ℝ).Definable Language.ring cut)
    (hModel : (univ : Set ℝ).Definable Language.ring family) :
    ∃ C₀ L A : ℝ, 1 ≤ C₀ ∧ 1 ≤ L ∧ 1 ≤ A ∧
    let R := gaussRQRadius C₀ L A
    let ρ := gaussRQDisc C₀
    ∃ C : CylindricalFiniteGraphCover 2 cut (gaussFamilyRelevantCut k (m-1) cut family),
      Nonempty (PlanarGraphRefinement C) ∧
      (∀ s K δ, 1 ≤ s.launchNorm → 1 ≤ K → 0 < δ → 0 < R s K δ ∧ 0 < ρ s K δ) ∧
      (∀ (F : CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3 → ℝ)
        (s : OriginalGaussWindowBounds) (K δ r T : ℝ) (a w : OriginalGaussPlane),
        (∀ i, 0 < d i) → 1 ≤ K → 0 < δ → K⁻¹ ≤ δ → OriginalGaussWindowMargins s δ →
        let p := gaussCutPhaseParams F q B s d r (R s K δ) (ρ s K δ) T
        let models := gaussModelsAt family p
        gaussOriginalInner F (m-1) q B d s models a w →
        let g := originalGaussLiftFrame (n := m-1) F a w
        let J := originalUpperCoefficientPullback F g
        ∃ b : OriginalGaussPlane → OriginalGaussPlane,
          OriginalGaussRetainedBall F (m-1) (gaussOriginalOuter F (m-1) q B d s models) a w (R s K δ)
            (fun z => originalGaussRootTransport g (z-a) (b (z-a))) ∧ GaussLocalDisc J (m-1) (R s K δ) (ρ s K δ) b) ∧
      ∀ (F : CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3 → ℝ)
        (s : OriginalGaussWindowBounds) (K δ r T : ℝ),
        (∀ i, 0 < d i) → 1 ≤ K → 0 < δ → K⁻¹ ≤ δ → OriginalGaussWindowMargins s δ →
        0 < r → 5*r ≤ R s K δ →
        let p := gaussCutPhaseParams F q B s d r (R s K δ) (ρ s K δ) T
        let models := gaussModelsAt family p
        ∀ a w, w ∈ projectionFiber (gaussFamilyRelevantCut k (m-1) cut family) (Sum.elim p a) ↔
          originalGaussRelevantCutLift F (m-1) (gaussOriginalInner F (m-1) q B d s models)
            (gaussOriginalOuter F (m-1) q B d s models) (projectionFiber cut p) r a w := by
  obtain ⟨C₀,L,A,hC₀,hL,hA,hPos,hBall⟩ := gauss_actual_inner_original_ball k
  let R := gaussRQRadius C₀ L A
  let ρ := gaussRQDisc C₀
  obtain ⟨C⟩ := published_cylindrical_finite_graph_cover hCAD hQE 2 cut
    (gaussFamilyRelevantCut k (m-1) cut family) (hQE.finite_sign_description _ hCut)
    (hQE.finite_sign_description _ (gauss_family_relevantCut_definable k (m-1) cut family hCut hModel))
    (fun p _ => (published_originalGauss_joint_fibers_finite hBez k m hm hmk
      (Sum.elim (gaussCutPhasePolynomial (p ∘ Sum.inl)) (p ∘ Sum.inr))).subset (fun _ hw => hw.2))
  have hPick (F : CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3 → ℝ)
      (s : OriginalGaussWindowBounds) (K δ : ℝ) (models : Set (CoefficientSpace k)) (a w : OriginalGaussPlane)
      (hd : ∀ i, 0 < d i) (hK : 1 ≤ K) (hδ : 0 < δ) (hKδ : K⁻¹ ≤ δ) (hg : OriginalGaussWindowMargins s δ)
      (hI : gaussOriginalInner F (m-1) q B d s models a w) :=
    hBall m hm hmk F q B d s K δ models a w hd hK hδ hKδ hg hI
  refine ⟨C₀,L,A,hC₀,hL,hA,C,published_planar_graph_refinement hCAD hQE C,hPos,?_,?_⟩
  · intro F q B d s K δ r T a w hd hK hδ hKδ hg p models hI g J
    obtain ⟨b,hb,hD,_⟩ := hPick F q B d s K δ models a w hd hK hδ hKδ hg hI
    exact ⟨b,hb,hD⟩
  · intro F q B d s K δ r T hd hK hδ hKδ hg hr hrR p models
    have hR := hPos s K δ hg.launchNorm hK hδ
    have hWitness : ∀ a w, gaussOriginalInner F (m-1) q B d s models a w ↔ ∃ J g,
        Sum.elim p (Sum.elim (Sum.elim J g) (Sum.elim a w)) ∈ gaussFamilyCutWitness k (m-1) family := by
      intro a w
      constructor
      · intro h
        let g := originalGaussLiftFrame (n := m-1) F a w
        exact ⟨originalUpperCoefficientPullback F g,g,
          (gauss_family_cutWitness_exact F _ q B s d r _ _ T δ family a w g hd hδ hg).mpr ⟨rfl,rfl,h⟩⟩
      · rintro ⟨J,g,h⟩
        exact ((gauss_family_cutWitness_exact F J q B s d r _ _ T δ family a w g hd hδ hg).mp h).2.2
    have hLocal (J : CoefficientSpace k) (g : Fin 6 → ℝ) (a w : OriginalGaussPlane)
        (hW : Sum.elim p (Sum.elim (Sum.elim J g) (Sum.elim a w)) ∈ gaussFamilyCutWitness k (m-1) family) :
        ∃ b : OriginalGaussPlane → OriginalGaussPlane,
          OriginalGaussRetainedBall F (m-1) (gaussOriginalOuter F (m-1) q B d s models) a w (R s K δ)
            (fun z => originalGaussRootTransport g (z-a) (b (z-a))) ∧
          ∀ t ∈ ball (0 : OriginalGaussPlane) (R s K δ),
            b t ∈ closedBall 0 (ρ s K δ) ∧ originalGaussParameterEquations J (m-1) (t,b t) = 0 ∧
            ∀ v ∈ closedBall (0 : OriginalGaussPlane) (ρ s K δ),
              originalGaussParameterEquations J (m-1) (t,v) = 0 → v = b t := by
      obtain ⟨hg',hJ,hInner⟩ := (gauss_family_cutWitness_exact F J q B s d r _ _ T δ family a w g hd hδ hg).mp hW
      subst J
      subst g
      obtain ⟨b,hb,hU,_⟩ := hBall m hm hmk F q B d s K δ models a w hd hK hδ hKδ hg hInner
      exact ⟨b,hb,hU⟩
    have hExact := originalGaussJointRelevantCutRelation_exact (m := m)
      (gaussCutSQ k 0) (gaussCutSQ k 1) (gaussCutSQ k 2) cut (gaussFamilyCutWitness k (m-1) family) p F
      (gaussOriginalInner F (m-1) q B d s models) (gaussOriginalOuter F (m-1) q B d s models)
      hR.1 hR.2.le hr hrR hWitness hLocal
    intro a w
    change ((w ∈ projectionFiber (originalGaussJointRelevantCutRelation (k := k) (m-1)
        (gaussCutSQ k 0) (gaussCutSQ k 1) (gaussCutSQ k 2) cut (gaussFamilyCutWitness k (m-1) family))
        (Sum.elim p a)) ∧ Sum.elim (Sum.elim F a) w ∈ originalGaussJointRegularRelation k (m-1)) ↔ _
    have ha : (![a 0,a 1] : OriginalGaussPlane) = a := by
      ext i
      fin_cases i <;> rfl
    have hreg := originalGaussJointRegularRelation_fiber F (m-1) (a 0) (a 1)
    rw [ha] at hreg
    rw [hExact a w]
    constructor
    · exact And.left
    · intro h
      obtain ⟨b,hb⟩ := originalGauss_relevant_cut_has_retained_ball F (m-1) _ _ _ r hr a w h
      have hw := (hb.2.2 a (mem_ball_self (by positivity : 0 < 4*r))).1
      rw [hb.1] at hw
      exact ⟨h,(Set.ext_iff.mp hreg w).mpr hw⟩

end PaperI
