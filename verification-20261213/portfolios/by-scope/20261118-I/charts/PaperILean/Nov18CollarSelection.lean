import PaperILean.Nov18CollarRaw
import PaperILean.CollarPolynomialGrowth

noncomputable section
namespace PaperI.CollarVolume

open CollarNet WideRibbon StrongAtlas StrongAtlasActualConstantColumn

/-- This common tag applies simultaneously to the graph chart, all scalar
functions, and bounded ordinary seed derivatives. -/
theorem select_conditioned_collar_tag {D k : ℕ} (hD : 6≤D) (hk : 1≤k) (s : ℕ) :
    ∃ n q : ℕ, ∀ {P L M c ρ ν : ℝ}, 2≤P → 1≤L → 1≤M → 0<c → |ν|≤1 →
      ρ+c≤min (1/8) (P^n)⁻¹ → ∀ (S : Seed) (G : Tangent → ℝ),
      S.Centered → S.Smooth (2*k+1) → RawPrepared k S L M →
      atlasLinearFit S ν ρ → (1/2:ℝ)≤S.jac 0 → S.jac 0≤M →
      boundedWidth (2*k) (fun x => (S.jac x)⁻¹) L M →
      |wideGraphR G/2|≤P^s → |wideGraphB G|≤P^s → (P^s)⁻¹≤|wideGraphB G| →
      ((seedGrid k M c L).card:ℝ)≤(2*(M/c)+3)^(4*k+2)*L^(5*k-1) ∧
      ∃ z∈seedGrid k M c L,
        (∀ j, |rounded c L z j-seedToCoeffs k S j|<mesh c L j) ∧
        let T := seedFromCoeffs k (rounded c L z)
        T.Centered ∧ (1/2:ℝ)≤T.jac 0 ∧ T.jac 0≤3/2 ∧
        (P^q)⁻¹≤|seedQuadratic D hD T G| ∧
        (∀ i≤k, |iteratedDeriv i T.a 0|≤M+c ∧ |iteratedDeriv i T.b 0|≤M+c ∧
          |iteratedDeriv i T.d 0|≤M+c ∧ |iteratedDeriv i T.v 0|≤M+c) ∧
        ∀ (f : CollarPlane→ℝ) (A : ℝ), 0≤A → ContDiffAt ℝ (2*k:ℕ) f 0 →
          (boundedWidth (2*k) (f ∘ S.map) L A →
            retainedBoundedWidth k (f ∘ T.map) L (collarWidthConstant (2*k-1) (2^(2*k)*M)*A)) ∧
          (criticalWidth (2*k) (f ∘ S.map) L A →
            retainedCriticalWidth k (f ∘ T.map) L (collarWidthConstant (2*k-1) (2^(2*k)*M)*A)) := by
  obtain ⟨n,q,hchart⟩ := conditioned_ordinary_chart hD s
  refine ⟨n,q,?_⟩
  intro P L M c ρ ν hP hL hM hc hν hfit S G hS0 hS hraw hFit hJ0 hJ1 hJ hR hB hb
  obtain ⟨hcard,z,hz,hr,hT0,hT,hJlo,hJhi,hScalar⟩ :=
    collar_net_whole hk hL hM hc hν (hfit.trans (min_le_left _ _)) S hS0 hS hraw hFit hJ0 hJ1 hJ
  let T := seedFromCoeffs k (rounded c L z)
  have hT' : atlasLinearFit T ν (ρ+c) := hT
  have hv : |deriv T.b 0|≤2 := by
    have ht := abs_sub_le (deriv T.b 0) ν 0
    simp only [sub_zero] at ht
    linarith only [ht,hT'.2.1,hν,hfit.trans (min_le_left _ _)]
  have ht : ρ+c≤(P^n)⁻¹ := hfit.trans (min_le_right _ _)
  exact ⟨hcard,z,hz,hr,hT0,hJlo,hJhi,
    hchart P hP _ _ _ _ _ hR hB hb (hT'.1.trans ht) (hT'.2.2.trans ht) hv,
    rounded_fixed_seed_ordinary_bounds hk hL hM hc.le hraw (fun j => (hr j).le),hScalar⟩

/-- The fixed net's number of tags and its scalar enlargement are both polynomial
in the original conditioning parameter, uniformly in the long scale. -/
theorem collar_net_prefactors (k se meshPow : ℕ) :
    ∃ b w : ℕ, ∀ P : ℝ, 2≤P →
      (2*((P^se)/(P^meshPow)⁻¹)+3)^(4*k+2)≤P^b ∧
      collarWidthConstant (2*k-1) ((2:ℝ)^(2*k)*P^se)≤P^w := by
  obtain ⟨C,_,e,hw⟩ := collar_width_loss_polynomial k
  obtain ⟨c,hc⟩ := uniform_constant_le_power C
  obtain ⟨d,hd⟩ := uniform_constant_le_power 5
  refine ⟨(d+se+meshPow)*(4*k+2),c+se*e,?_⟩
  intro P hP
  have hP0 : 0<P := by linarith
  have hP1 : 1≤P := by linarith
  constructor
  · have hu : 1≤P^se*P^meshPow := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ hP1)
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_inv_eq_mul,pow_add,pow_add]
    calc
      _ ≤ 5*(P^se*P^meshPow) := by linarith
      _ ≤ P^d*(P^se*P^meshPow) := by gcongr; exact hd P hP
      _ = _ := by ring
  · have h := hw (P^se) (one_le_pow₀ hP1)
    rw [pow_add P c (se*e),pow_mul P se e]
    exact h.trans (mul_le_mul_of_nonneg_right (hc P hP) (by positivity))

end PaperI.CollarVolume
