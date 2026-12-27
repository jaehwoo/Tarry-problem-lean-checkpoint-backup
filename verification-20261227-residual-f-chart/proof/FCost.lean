import FVolume
import FCharge
import FBranches

/-! II916–945, for finite families of coefficient events. The paired
branch needs both covers of the identical event. -/
noncomputable section
open PaperI MeasureTheory
namespace PaperII.FChart
variable {H U v r B M P K t β a E C : ℝ} {Y : Set (CoefficientSpace 4)} {ι : Type}

def Branch.Covers (q : Branch) (P K t β C H U v r : ℝ) (Y : Set (CoefficientSpace 4)) : Prop :=
  match q with
  | .bounded => SampleCover 4 P K t β C (H^55) (H^2) (H^2) Y
  | .shortC => SampleCover 4 P K t β C (H^54*U^14) (H^2*U^3) (H^2) Y
  | .longC => SampleCover 3 P K t β C (H^35*U^35) (H*U^4) 1 Y
  | .paired => SampleCover 4 P K t β C (H^55) (H^2*v^2*U) (H^2*v/U) Y ∧
      SampleCover 3 P K t β C (H^35*v^31) (H^2*v^2*U) (H^2*v/U) Y
  | .shortP => SampleCover 3 P K t β C (H^35*v^31) (H^2*v^2*U) (H^2*v/U) Y
  | .longP => SampleCover 3 P K t β C (H^35*v^31) (H*v^2*U^2) 1 Y
  | .terminal => SampleCover 3 P K t β C (H^6*r^29*U^35) (r^3*U^4/H^2) 1 Y

theorem branch_volume (q : Branch) (h : ∀ n, n = 3 ∨ n = 4 → Law a t β E n)
    (hP : 2 ≤ P) (hK : 0 ≤ K) (hk : K ≤ P^a) (hC : 1 ≤ C)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (ha : q.Allowed H B U v r)
    (hc : q.Covers P K t β C H U v r Y) :
    coefficientMeasure 4 Y ≤ ENNReal.ofReal (P^E*C^6 * q.weight H U v r) := by
  have hp := zero_lt_one.trans_le hH
  have hu := zero_lt_one.trans_le ha.one
  have hb := zero_lt_one.trans_le hB
  have s3 {G N Q : ℝ} (hh : SampleCover 3 P K t β C G N Q Y) :=
    sample_volume (by decide) (h 3 (.inl rfl)) hP hK hk hC hh
  have s4 {G N Q : ℝ} (hh : SampleCover 4 P K t β C G N Q Y) :=
    sample_volume (by decide) (h 4 (.inr rfl)) hP hK hk hC hh
  have hr := ha.regime
  cases q <;> simp only [Branch.weight,Branch.Covers] at hc ⊢
  · simpa only [charge_corner hp] using s4 hc
  · simpa only [charge_short_cubic hp hu] using s4 hc
  · simpa only [mul_one,charge_long_cubic hp hu] using s3 hc
  · have hv := zero_lt_one.trans_le hr.2.1
    rcases le_total ((H^45)⁻¹*v^9*U^3) ((H^27)⁻¹*(v^24)⁻¹*U^2) with h'|h'
    · rw [min_eq_left h']
      simpa only [charge_mixed hp hu v] using s4 hc.1
    · rw [min_eq_right h']
      simpa only [charge_short_parabolic hp hu hv] using s3 hc.2
  · have hv := (div_pos hp hb).trans_le hr.1
    simpa only [charge_short_parabolic hp hu hv] using s3 hc
  · have hv := (div_pos hp hb).trans_le hr.1
    simpa only [mul_one,charge_long_parabolic hp hv U] using s3 hc
  · have hru : 0 < r * U := (div_pos (pow_pos hp 2) hb).trans_le hr.2.2
    have hR : 0 < r := pos_of_mul_pos_left hru hu.le
    simpa only [mul_one,charge_terminal_cubic hp hu hR] using s3 hc

theorem branch_union (S : Finset ι) (q : ι → Branch) (u w z : ι → ℝ)
    (V : ι → Set (CoefficientSpace 4)) (h : ∀ n, n = 3 ∨ n = 4 → Law a t β E n)
    (hP : 2 ≤ P) (hK : 0 ≤ K) (hk : K ≤ P^a) (hC : 1 ≤ C)
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hM : 0 ≤ M)
    (ha : ∀ i ∈ S, (q i).Allowed H B (u i) (w i) (z i))
    (hc : ∀ i ∈ S, (q i).Covers P K t β C H (u i) (w i) (z i) (V i))
    (hm : ∀ b, ((S.filter fun i => (q i).key (u i) (w i) (z i) = b).card : ℝ) ≤ M)
    (hy : Y ⊆ ⋃ i ∈ S, V i) :
    coefficientMeasure 4 Y ≤ ENNReal.ofReal
      (2^31 * M * (P^E*C^6) * B^46 * H^(-(657:ℝ)/17)) := by
  have hp : 0 < P := by linarith
  let W (i : ι) := P^E*C^6 * (q i).weight H (u i) (w i) (z i)
  have hw (i : ι) (hi : i ∈ S) : 0 ≤ W i := by
    have hv := (ha i hi).v_nonneg
    have hu := (ha i hi).one
    have hr := (ha i hi).r_nonneg
    unfold W
    cases q i <;> simp only [Branch.weight] <;> positivity
  refine (measure_mono hy).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun i hi => branch_volume (q i) h hP hK hk hC hH hB
    (ha i hi) (hc i hi))).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg hw]
  exact ENNReal.ofReal_le_ofReal (branch_sum S q u w z W hH hB (by positivity) hM ha
    (fun _ _ => le_rfl) hm)

#print axioms branch_volume
#print axioms branch_union
end PaperII.FChart
