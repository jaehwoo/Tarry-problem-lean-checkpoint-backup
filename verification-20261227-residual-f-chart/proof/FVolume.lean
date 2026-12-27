import FSlice
import RealNetVolume

/-! II904–930. A common choice in the finite union and one factor per additional state. -/
noncomputable section
open PaperI PaperI.OriginalNets MeasureTheory
open scoped ENNReal Classical
namespace PaperII.FChart
variable {r : ℕ} {H U v B P K t β a E N Q G C : ℝ} {Y : Set (CoefficientSpace 4)}

def Law (a t β E : ℝ) (r : ℕ) : Prop :=
  ∀ (P K Δ : ℝ) (N : ℕ) (nets : Fin r → Finset Gp),
    2 ≤ P → 0 ≤ K → K ≤ P^a → 0 < Δ → (∀ i, (nets i).card ≤ N) →
    ∀ S : Set (CoefficientSpace 4),
      (∀ J ∈ S, ∃ h : Tuple r, Window K J h ∧ Rounded nets (P^t) h ∧ Alternative 4 P Δ β h) →
      coefficientMeasure 4 S ≤ ENNReal.ofReal (P^E * Δ⁻¹) * (N : ℝ≥0∞)^r

theorem common_law (a t β : ℝ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ r, r = 3 ∨ r = 4 → Law a t β E r := by
  obtain ⟨x,hx,X⟩ := real_mixed 4 3 a t β
  obtain ⟨y,_,Z⟩ := real_mixed 4 4 a t β
  refine ⟨max x y,hx.trans (le_max_left _ _),?_⟩
  intro r hr P K Δ n nets hP hK hk hΔ hn S hs
  have hb (z : ℝ) (hz : z ≤ max x y) :
      ENNReal.ofReal (P^z * Δ⁻¹) * (n : ℝ≥0∞)^r ≤
      ENNReal.ofReal (P^(max x y) * Δ⁻¹) * (n : ℝ≥0∞)^r := by
    apply mul_le_mul_of_nonneg_right _ (zero_le _)
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hz) (by positivity))
  rcases hr with rfl|rfl
  · exact (X P K Δ n nets hP hK hk hΔ hn S hs).trans (hb _ (le_max_left _ _))
  · exact (Z P K Δ n nets hP hK hk hΔ hn S hs).trans (hb _ (le_max_right _ _))

def SampleCover (r : ℕ) (P K t β C G N Q : ℝ) (Y : Set (CoefficientSpace 4)) : Prop :=
  0 < G ∧ 0 ≤ N ∧ 0 ≤ Q ∧
  ∃ (S : Finset ℝ) (n : ℕ) (nets : ℝ → Fin r → Finset Gp),
    (S.card : ℝ) ≤ C*Q ∧ (n : ℝ) ≤ C*N ∧ (∀ s i, (nets s i).card ≤ n) ∧
    ∀ J ∈ Y, ∃ s ∈ S, ∃ h : Tuple r,
      Window K J h ∧ Rounded (nets s) (P^t) h ∧ Alternative 4 P (G/C) β h

theorem sample_volume (hr : r ≤ 4) (h : Law a t β E r) (hP : 2 ≤ P)
    (hK : 0 ≤ K) (hk : K ≤ P^a) (hC : 1 ≤ C) (hc : SampleCover r P K t β C G N Q Y) :
    coefficientMeasure 4 Y ≤ ENNReal.ofReal (P^E*C^6 * (G⁻¹ * N^r * Q)) := by
  obtain ⟨hG,hN,hQ,S,n,nets,hs,hn,hnet,Hc⟩ := hc
  have hp : 0 < P := by linarith
  have hcp : 0 < C := by linarith
  let V (s : ℝ) := {J : CoefficientSpace 4 | ∃ h : Tuple r, Window K J h ∧
    Rounded (nets s) (P^t) h ∧ Alternative 4 P (G/C) β h}
  have hsub : Y ⊆ ⋃ s ∈ S, V s := by
    intro J hJ
    obtain ⟨s, hs, hh⟩ := Hc J hJ
    exact Set.mem_iUnion₂.mpr ⟨s,hs,hh⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun s (_ : s ∈ S) =>
    h P K (G/C) n (nets s) hP hK hk (by positivity) (hnet s) (V s) (fun _ hx => hx))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (C*Q) * (P^E*(G/C)⁻¹ * (C*N)^r) :=
      mul_le_mul hs (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) (by positivity))
        (by positivity) (by positivity)
    _ = P^E*C^(r+2) * (G⁻¹ * N^r * Q) := by rw [inv_div,div_eq_mul_inv,mul_pow,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (by omega)) (by positivity)) (by positivity)

theorem shared_cover (hH : 1 ≤ H) (hv : 1 ≤ v) (hU : 1 ≤ U) (hB : 1 ≤ B)
    (hV : U ≤ B*v) (hu : U ≤ B*H) (hG : 0 < G)
    (hq : 3*B^2 ≤ C) (hn : 162*(boxFactor B)^4 ≤ C) (ht : radius B ≤ P^t)
    (levels : Fin r → ℝ)
    (hc : ∀ J ∈ Y, ∃ (l : Gp) (h : Tuple r), Window K J h ∧ Alternative 4 P (G/C) β h ∧
      ‖l‖ ≤ B ∧ ‖h 0‖ ≤ B ∧
      ∀ i, ∃ x y, Box H v U B (levels i) x ∧ ‖y‖ ≤ B ∧
        h i.succ = originalUpperAffineComp (originalUpperAffineComp l x) y) :
    SampleCover r P K t β C G (H^2*v^2*U) (H^2*v/U) Y := by
  obtain ⟨S,n,nets,hs,hn',hnet,_,hfit⟩ := shared_net hH hv hU hB hV hu levels
  refine ⟨hG,by positivity,by positivity,S,n,nets,hs.trans (mul_le_mul_of_nonneg_right hq
    (by positivity)),hn'.trans (mul_le_mul_of_nonneg_right hn (by positivity)),hnet,?_⟩
  intro J hJ
  obtain ⟨l,h,hw,ha,hl,h0,hbox⟩ := hc J hJ
  obtain ⟨s,hs,_,hf⟩ := hfit l hl
  have hround := hf h h0 hbox
  refine ⟨s,hs,h,hw,⟨hround.1.trans ht,?_⟩,ha⟩
  intro i
  obtain ⟨g,hg,u,hu,hb⟩ := hround.2 i
  exact ⟨g,hg,u,hu,hb.trans ht⟩

#print axioms common_law
#print axioms sample_volume
#print axioms shared_cover
end PaperII.FChart
