import WeightedEstimate
import RegularStateCount

/-! Paper II, lines 527–550. The labels refer to their actual physical frames.
The active-cardinality input of weighted_consequence is derived here from
regular_state_count. The coefficient-window norm bounds remain explicit. -/
noncomputable section
namespace PaperII.DifferentialWeight
open PaperI PaperII.Regular MeasureTheory

/-- A bin records one fine shape and radius class. The frame of a label is
identified with the given pose and the common shape. The separation assumption
uses the two labels' smaller radius. In particular it applies at their common
radius when the radius is fixed within a bin. The selector hypotheses are
pointwise, so the choice of differential lower bound may vary with P and i. -/
structure RegularLabels {ι β : Type*} (J : Finset ι) (bin : ι → β)
    (j : ι → Label) (E : ι → Set (CoefficientSpace 3)) (shape : β → Sides)
    (q : ι → Pose) (R₀ K c θ r H σ : ℝ) : Prop where
  sides : ∀ b k, (shape b).e k ≤ R₀
  matchFrame : ∀ i ∈ J, (j i).c = (q i).1 ∧ (j i).B = physical (shape (bin i)) (q i)
  center : ∀ i ∈ J, ‖(j i).c‖ ≤ R₀
  spacing : ∀ i ∈ J, ∀ k ∈ J, bin i = bin k → i ≠ k →
    c*θ*min (j i).ρ (j k).ρ ≤
      ‖rel (frame (shape (bin i)) (q i)) (frame (shape (bin i)) (q k))‖
  radius : ∀ i ∈ J, ∀ P ∈ E i, r ≤ (j i).ρ
  jets : ∀ i ∈ J, ∀ P ∈ E i, ∃ f : Jet,
    Realizes (PaperI.phase P) (frameOf (j i).c (j i).B) f ∧ ‖f.1‖ ≤ H ∧ ‖f.2‖ ≤ K ∧
    (Lower (PaperII.Regular.J (shape (bin i)).e (shapeRatios (shape (bin i))) f) σ ∨
      Lower (higherJ (shapeRatios (shape (bin i))) f) σ)

/-- The count of distinct poses controls the number of active labels because
positive separation forces injectivity on each active class. -/
theorem regular_active (R₀ K : ℝ) (hR : 1 ≤ R₀) (hK : 1 ≤ K) :
    ∃ Creg : ℝ, 0 < Creg ∧
      ∀ {ι β : Type*} (J : Finset ι) (bin : ι → β) (j : ι → Label)
        (E : ι → Set (CoefficientSpace 3)) (shape : β → Sides) (q : ι → Pose)
        (c θ r H σ : ℝ), 0 < c → 0 < θ → 0 < r → c*θ*r ≤ 1 →
        1 ≤ H → 0 < σ → σ ≤ 1 →
        RegularLabels J bin j E shape q R₀ K c θ r H σ →
        ∀ P b, ((active J bin E P b).card : ℝ) ≤ perBin Creg c θ r H σ := by
  classical
  obtain ⟨C,hC,count⟩ := PaperII.Chart.regular_state_count R₀ K hR hK
  refine ⟨C,hC,?_⟩
  intro ι β J bin j E shape q c θ r H σ hc hθ hr ha hH hσ hσ' g P b
  let A := active J bin E P b
  have mem (i : ι) (hi : i ∈ A) : i ∈ J ∧ bin i = b ∧ P ∈ E i :=
    Finset.mem_filter.mp hi
  have hpos : 0 < c*θ*r := by positivity
  have sep (i : ι) (hi : i ∈ A) (k : ι) (hk : k ∈ A) (hne : i ≠ k) :
      c*θ*r ≤ ‖rel (frame (shape b) (q i)) (frame (shape b) (q k))‖ := by
    obtain ⟨hi',ei,hpi⟩ := mem i hi
    obtain ⟨hk',ek,hpk⟩ := mem k hk
    have h := g.spacing i hi' k hk' (ei.trans ek.symm) hne
    rw [ei] at h
    exact (mul_le_mul_of_nonneg_left (le_min (g.radius i hi' P hpi)
      (g.radius k hk' P hpk)) (by positivity : 0 ≤ c*θ)).trans h
  have inj : Set.InjOn q (A : Set ι) := by
    intro i hi k hk he
    by_contra hne
    have h := sep i hi k hk hne
    rw [he,rel_self,norm_zero] at h
    exact (not_le.mpr hpos) h
  have bound := count (shape b) (g.sides b) (PaperI.phase P) (q '' (A : Set ι))
    H σ (c*θ*r) hH hσ hσ' hpos ha (by
      rintro _ ⟨i,hi,rfl⟩ _ ⟨k,hk,rfl⟩ hne
      exact sep i hi k hk (fun he => hne (congrArg q he))) (by
      rintro _ ⟨i,hi,rfl⟩
      obtain ⟨hi',ei,hpi⟩ := mem i hi
      obtain ⟨ec,eb⟩ := g.matchFrame i hi'
      have hj := g.jets i hi' P hpi
      rw [ec,eb,ei] at hj
      exact ⟨by rw [← ec]; exact g.center i hi',hj⟩)
  have h := bound.2
  rw [Set.ncard_image_of_injOn inj, Set.ncard_coe_Finset] at h
  refine h.trans_eq ?_
  rw [perBin, div_eq_mul_inv, mul_inv_rev]
  ring

/-- II543–544 for arbitrary measurable subclasses. Both constants are chosen
before the fixed family, the selectors, the scales and the real exponent.
The Paper I coefficient norms used by the individual window estimate and the
Paper II realized jet bounds used by the count are stated separately. -/
theorem weighted_regular (R₀ K M : ℝ) (hR : 1 ≤ R₀) (hK : 1 ≤ K) :
    ∃ Creg Cwin : ℝ, 0 < Creg ∧ 0 ≤ Cwin ∧
      ∀ {ι β : Type*} [Fintype β] (J : Finset ι) (bin : ι → β) (j : ι → Label)
        (a : PhysicalSpace → ℂ) (E : ι → Set (CoefficientSpace 3))
        (shape : β → Sides) (q : ι → Pose) (C A L Cmesh c T θ r H σ R p : ℝ),
      0 ≤ C → 0 ≤ A → (∀ x, ‖a x‖ ≤ A) → 0 < L →
      (∀ i ∈ J, Bump L (j i)) →
      0 ≤ Cmesh → 0 < c → 0 ≤ T → 0 < θ → 0 < r → c*θ*r ≤ 1 →
      1 ≤ H → 0 < σ → σ ≤ 1 → 1 ≤ p →
      (Fintype.card β : ℝ) ≤ Cmesh * T * (θ^3)⁻¹ →
      (∀ i ∈ J, MeasurableSet (E i)) →
      (∀ i ∈ J, ∀ P ∈ E i, linearJetEuclideanNorm P (j i).c (j i).B.val ≤ H ∧
        jetTensorHSNorm P (j i).c (j i).B.val 2 + jetTensorHSNorm P (j i).c (j i).B.val 3 ≤ M) →
      RegularLabels J bin j E shape q R₀ K c θ r H σ →
      let Ω := fun i => (j i).weight a C
      let U := cap (factor (weightBound C A L) Cmesh Creg c) T θ r H σ
      (∀ P, mass J Ω E P ≤ U) ∧
      IntegrableOn (fun P => mass J Ω E P ^ p) (coefficientAnnulus 3 R) (coefficientMeasure 3) ∧
      (∫ P in coefficientAnnulus 3 R, mass J Ω E P ^ p ∂coefficientMeasure 3) ≤
        U ^ (p-1) * (Cwin * H^3) * Z J j a C := by
  obtain ⟨Creg,hreg,hcount⟩ := regular_active R₀ K hR hK
  obtain ⟨Cwin,hwin,hw⟩ := weighted_consequence M
  refine ⟨Creg,Cwin,hreg,hwin,?_⟩
  intro ι β _ J bin j a E shape q C A L Cmesh c T θ r H σ R p hC hA ha hL hφ
    hmesh hc hT hθ hr hscale hH hσ hσ' hp hcard hmeas hlin g
  exact hw J bin j a E C A L Cmesh Creg c T θ r H σ R p hC hA ha hL hφ
    hmesh hreg.le hc hT hθ hr hH hσ hp hcard hmeas hlin
    (hcount J bin j E shape q c θ r H σ hc hθ hr hscale hH hσ hσ' g)

#print axioms regular_active
#print axioms weighted_regular
