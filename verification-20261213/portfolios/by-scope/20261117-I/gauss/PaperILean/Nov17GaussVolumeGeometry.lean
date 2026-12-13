import PaperILean.Nov17GaussVolumeEndpointTag
import PaperILean.Nov17GaussHaarWindow
import PaperILean.Nov17GaussShortStripCap

/-! The original stopped assigned strip, with the anchor-polynomial window
and the source model windows retained in their physical coordinates. -/

noncomputable section
namespace PaperI.GaussVolume

open Set Filter MeasureTheory GaussAtlas GaussWidths StrongAtlasActualConstantColumn CollarNet
open OrderMSlice OrderMIncidence OriginalHaarWindowMeasures
open ParentLift (coefficientsInDegree)
open scoped ENNReal Topology BigOperators

structure GaussFixedPhaseWindow (k : ℕ) (P : ℝ) (s d b : ℕ) where
  phases : Set (CoefficientSpace k)
  measurable : MeasurableSet phases
  atoms : Finset (MvPolynomial (MonomialIndex k) ℝ)
  size : atoms.card≤s
  degree : ∀ p∈atoms, p.totalDegree≤d
  format : PolynomialSignDetermined atoms phases
  norm : ∀ F∈phases, coefficientEuclideanNorm F≤P^(b:ℝ)
  pivot : ∀ F∈phases, P^(-(b:ℝ))≤originalHaarPhysicalLeastSingularValue .H F

structure GaussAssignedVolumeGeometry (k m : ℕ) (P L W : ℝ) (C e : ℕ)
    (bounds : GaussModelBoundCoordinates→MvPolynomial (GaussCutPhaseParam k) ℝ)
    (Bphys : PositiveFrame) (shape : Fin 3→ℝ) (s : OriginalGaussWindowBounds) (T : ℝ)
    (schema : GaussCenterlineSchema) where
  phases : Set (CoefficientSpace k)
  anchor : Fin 6→ℝ
  strip : OriginalBorelStripFamily (CoefficientSpace k)
  width : ℝ
  root : CoefficientSpace k → OriginalGaussPlane → OriginalGaussPlane
  chartDomain : CoefficientSpace k → Set OriginalGaussPlane
  region : CoefficientSpace k → Set OriginalGaussEuclideanPlane
  centerline : ∀ F∈phases, schema.Realizes strip F
  prepared : ∀ F∈phases, strip.PhysicalPreparedAt (2*k) (P^C) L F
  slope : ∀ F∈phases, LipschitzOnWith 1 (fun x => strip.graph (F,x)) (Icc (strip.left F) (strip.right F))
  scales : ∀ F∈phases, GaussStripPhysicalScales strip F L W width (P^C)
  area : ∀ F∈phases, L*W/P^C≤volume.real (strip.strip F width)
  chartContinuous : ∀ F∈phases, ContinuousOn (root F) (chartDomain F)
  chartContains : ∀ F∈phases, strip.strip F width⊆(WithLp.equiv 2 (Fin 2→ℝ)).symm '' (chartDomain F)
  regionContains : ∀ F∈phases, strip.strip F width⊆region F
  retained : ∀ F∈phases, ∀ z∈strip.strip F width,
    let a := (WithLp.equiv 2 (Fin 2→ℝ)) z
    root F a∈originalGaussRegularRootSet F (m-1) (a 0) (a 1) ∧
      gaussOriginalOuter F (m-1) 0 Bphys shape s
        (gaussModelsAt (gaussStoppedQuadraticFamily k (m-1) bounds)
          (gaussCutPhaseParams F 0 Bphys s shape 0 0 0 T)) a (root F a)
  candidate : ∀ F∈phases,
    originalGaussCandidateProjection (fun _ : Unit => anchor)
      (fun _ => {g | originalGaussProjection g∈region F})⊆Metric.closedBall 0 ((2*P^e+2)*L)

def GaussAssignedVolumeGeometry.UsesChart {k m : ℕ} {P L W : ℝ} {C e : ℕ}
    {bounds : GaussModelBoundCoordinates→MvPolynomial (GaussCutPhaseParam k) ℝ}
    {Bphys : PositiveFrame} {shape : Fin 3→ℝ} {s : OriginalGaussWindowBounds} {T : ℝ}
    {schema : GaussCenterlineSchema} (G : GaussAssignedVolumeGeometry k m P L W C e bounds Bphys shape s T schema)
    (hmk : m≤k/2) (w : Bool) (F : CoefficientSpace k) : Prop :=
  ∃ F'∈G.phases, F=originalUpperCoefficientPullback F' G.anchor ∧
  ∃ z∈G.strip.strip F' G.width,
    let a := (WithLp.equiv 2 (Fin 2→ℝ)) z
    let g := originalGaussLiftFrame (n:=m-1) F' a (G.root F' a)
    let J := originalUpperCoefficientPullback F' g
    regularGaussPhase k (m-1) (stoppedAtlasCoefficients k J) ∧
    ∃ (H B c ε ρ : ℝ) (F₀ : FullCoefficients k),
      0<ρ ∧ ∃ S : GaussNativeEndpointChart k m hmk F₀ (coefficientsInDegree k J) H B (P^C) L W c ε ρ,
        S.w=w

theorem completeComparisonSize_power (k n h : ℕ) :
    ∃ q : ℕ, ∀ P : ℝ, 2≤P → completeComparisonSize k n (P^h)≤P^q := by
  obtain ⟨c,hc⟩ := uniform_constant_le_power (4*pivotOperatorSize k n)
  refine ⟨c+3*h,?_⟩
  intro P hP
  unfold completeComparisonSize
  rw [pow_add,show 3*h=h*3 by omega,pow_mul P h 3]
  exact mul_le_mul_of_nonneg_right (hc P hP) (by positivity)

theorem gauss_scalar_output_envelope (k q b r : ℕ) (A : ℝ) (hA : 0≤A) :
    ∃ e : ℕ, ∀ (P c : ℝ), 2≤P → 0≤c → c≤1 →
    let N := 2*k
    let Z := partitionBound N*(2:ℝ)^N*((N.factorial:ℝ)*c+2)^N
    let B := P^b
    let K := P^r
    let S := 2*A*(2*P^q)^(N+1)
    ((2:ℝ)^N+Z)*(S*(CommonNullAssignment.nullOriginalNormalBudget k*B)+S*(2*(B*K)))≤P^e := by
  let N := 2*k
  let C := (2:ℝ)^N+partitionBound N*(2:ℝ)^N*((N.factorial:ℝ)+2)^N
  obtain ⟨a,ha⟩ := uniform_constant_le_power (2*A)
  obtain ⟨d,hd⟩ := uniform_constant_le_power (CommonNullAssignment.nullOriginalNormalBudget k)
  obtain ⟨z,hz⟩ := uniform_constant_le_power C
  let t := a+(q+1)*(N+1)
  let v := max (t+(d+b)) (t+(1+(b+r)))
  refine ⟨z+(v+1),?_⟩
  intro P c hP hc hc1 N' Z B K S
  have hP0 : 0<P := by linarith
  have hP1 : 1≤P := by linarith
  have hC : (2:ℝ)^N'+Z≤C := by
    dsimp only [C,Z,N']
    have hPBound := zero_le_one.trans (one_le_partitionBound N)
    have hFac : (N.factorial:ℝ)*c+2≤(N.factorial:ℝ)+2 := by
      have h := mul_le_mul_of_nonneg_left hc1 (by positivity : (0:ℝ)≤N.factorial)
      linarith only [h]
    apply add_le_add_left
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hFac _)
      (mul_nonneg hPBound (by positivity))
  have hS : S≤P^t := by
    dsimp only [S,t,N']
    rw [pow_add P a, pow_mul P (q+1),pow_succ P q]
    apply mul_le_mul (ha P hP) _ (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hP (by positivity)) _
  have hS0 : 0≤S := by dsimp [S]; positivity
  have h1 : S*(CommonNullAssignment.nullOriginalNormalBudget k*B)≤P^v := by
    have hh : CommonNullAssignment.nullOriginalNormalBudget k*B≤P^(d+b) := by
      rw [pow_add P d b]
      exact mul_le_mul_of_nonneg_right (hd P hP) (by dsimp [B]; positivity)
    apply (mul_le_mul hS hh (mul_nonneg ((CommonNullAssignment.nullOriginalNormalBudget_pos k).le)
      (by dsimp [B]; positivity)) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ hP1 (le_max_left _ _)
  have h2 : S*(2*(B*K))≤P^v := by
    have hh : 2*(B*K)≤P^(1+(b+r)) := by
      rw [pow_add P 1, pow_one, pow_add P b]
      exact mul_le_mul_of_nonneg_right hP (by positivity)
    apply (mul_le_mul hS hh (by positivity) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ hP1 (le_max_right _ _)
  have hsum : S*(CommonNullAssignment.nullOriginalNormalBudget k*B)+S*(2*(B*K))≤P^(v+1) := by
    rw [pow_succ]
    calc
      _ ≤ P^v+P^v := add_le_add h1 h2
      _ = P^v*2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
  rw [pow_add P z]
  exact mul_le_mul (hC.trans (hz P hP)) hsum
    (add_nonneg (mul_nonneg hS0 (mul_nonneg ((CommonNullAssignment.nullOriginalNormalBudget_pos k).le) (by positivity)))
      (mul_nonneg hS0 (by positivity))) (by positivity)

end PaperI.GaussVolume
