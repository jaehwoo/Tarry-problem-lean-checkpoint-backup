import PacketOwners
import PacketPhysicalTail

/-! S694–718 and the pointwise estimate at S720. Only the linear-frequency
tail is discarded, after exact recombination of the fine amplitudes.
The number of fine labels does not enter the constants. -/
noncomputable section
open PaperI PaperI.PlanarRegularized PaperI.PlanarReconstruction
open scoped Classical Matrix Matrix.L2OpNorm
namespace PaperI.PlanarPacket.Retained

variable {J : Type} [Fintype J]

def packetFormula (T : Finset Label) (M h D R L K ρ H Berr : ℝ)
    (x : J → Plane) (B : J → Frame) (ψ : J → Plane → ℝ) (a b : J → ℝ)
    (f : Plane → ℂ) (ξ : Fin 9 → ℝ) : Prop :=
  let F := fun j => planarRawParentIntegral f (ψ j) ξ
  let E := fun j k => packetValue h k (x j) (B j).val ξ (F j)
  (∃ e : ℂ, ‖e‖ ≤ Berr ∧
    planarRawAmplitudeIntegral f ξ =
      (∑ j ∈ Finset.univ.filter (fun j => shortRange D R (a j)),
        ∑ k ∈ keep T M (1/4) h (b j),
          masked (packetWindow R L K h k (x j) (B j).val ξ) (E j k)) + e) ∧
  (∀ j k, ‖E j k‖ ≤ H*(ρ^2*(B j).val.det) ∧ H*(ρ^2*(B j).val.det) ≤ H*(B j).val.det) ∧
  ∀ {I : Type} [Fintype I] (φ : I → Plane → ℝ),
    (∀ i, Continuous (φ i)) → (∀ u ∈ tsupport f, ∑ i, φ i u = 1) →
    (∀ i, ∑ j, planarRawFineParentIntegral f (φ i) (ψ j) ξ =
      planarRawAmplitudeIntegral (fun u => f u * (φ i u : ℂ)) ξ) ∧
    (∀ j, ∑ i, planarRawFineParentIntegral f (φ i) (ψ j) ξ = F j) ∧
    ∀ j k, E j k = ∑ i, packetValue h k (x j) (B j).val ξ
      (planarRawFineParentIntegral f (φ i) (ψ j) ξ)

theorem packet_series (f : Plane → ℂ) (hf : AllDim.SmoothCompactAmplitude f)
    (hu : ∀ u ∉ amplitudeWindow, f u = 0) {X β : ℝ} (hx : 1 ≤ X) (hβ : 0 < β)
    {P : ℝ} (hp : 0 < P) (M m : ℝ) (N : ℕ → ℝ) (hN : ∀ n, 0 < N n) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
    ∀ {J : Type} [Fintype J] {T : Finset Label} {h D R L ρ : ℝ},
      0 < h → 2 ≤ R → 1 ≤ L → 0 < ρ → ρ ≤ 1 → ρ⁻¹ ≤ P * Real.log (X*R)^2 →
    ∀ (x : J → Plane) (B : J → Frame) (ψ : J → Plane → ℝ) (a b : J → ℝ) (ξ : Fin 9 → ℝ),
      R ≤ 1 + coordinateL2Norm ξ ∧ 1 + coordinateL2Norm ξ < 2*R →
      (∀ j, ‖(B j).val‖ ≤ 1) → active_data ξ M ρ N x B ψ a b →
      (∀ j ∈ activeCutoffs ψ,
        coordinateL2Norm (planarRawBinaryJetCoordinates ξ (x j) (B j).val).1 ≤ L*R^β →
        shortRange D R (a j) ∧ Owned T M h (b j)
          (planarRawBinaryJetCoordinates ξ (x j) (B j).val)) →
      packetFormula T M h D R L (R^β) ρ H (C * R^(-m)) x B ψ a b f ξ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*m/β)
  have hexp : m ≤ β * n / 2 := by linarith [(div_lt_iff₀ hβ).mp hn]
  have hx₀ : 0 < X := zero_lt_one.trans_le hx
  obtain ⟨A,H,hA,hH,ht⟩ := actual_tail f hf M N hN n
  refine ⟨A * (P*(X^(β/4)/(β/4))^2)^n,H,by positivity,hH,?_⟩
  intro J _ T h D R L ρ hh hR hL hρ hρ' hmesh x B ψ a b ξ hann hB hdata hown
  have hr : 0 < R := by linarith
  have h₁ : 1 ≤ R := by linarith
  obtain ⟨htail,hnorm⟩ := ht ξ ρ (R^β) L x B ψ a b hρ hρ' (by positivity) hL hB hdata
  have hg {I : Type} [Fintype I] (φ : I → Plane → ℝ) (hc : ∀ i, Continuous (φ i))
      (hφ : ∀ u ∈ tsupport f, ∑ i, φ i u = 1) :=
    planar_exact_grouping Finset.univ Finset.univ (lowerRawToOrdinary ξ) f hf.1.continuous hf.2
      φ (fun i _ => hc i) ψ (fun j _ => (hdata.1.2.1 j).continuous) hφ
      (fun u => (hdata.1.2.2.2.1 f hu u).symm)
  unfold packetFormula
  intro F E
  refine ⟨?_,?_,?_⟩
  · let e := ∑ j, masked (L*R^β < coordinateL2Norm
      (planarRawBinaryJetCoordinates ξ (x j) (B j).val).1) (F j)
    refine ⟨e,?_,?_⟩
    · have he : ‖e‖ ≤ ∑ j, if L*R^β < coordinateL2Norm
          (planarRawBinaryJetCoordinates ξ (x j) (B j).val).1 then ‖F j‖ else 0 := by
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro j _
        simp only [masked]
        split <;> simp
      exact he.trans (htail.trans (remove_mesh_loss n h₁ hx hβ hρ hA.le hp.le rfl hmesh hexp))
    · have ht0 := (hg (fun (_ : Unit) (_ : Plane) => (1 : ℝ))
        (fun _ => continuous_const) (by simp)).2.2.1
      have ht1 : planarRawAmplitudeIntegral f ξ = ∑ j, F j := by
        simpa only [F,planarRawParentIntegral,planarRawAmplitudeIntegral_eq_ordinary,
          planarParentIntegral] using ht0
      refine ht1.trans (packet_partition hh ξ hann x B a b F ?_).symm
      intro j hj
      apply hown j
      refine (mem_activeCutoffs _ _).mpr fun hz => hj ?_
      exact (congrArg (fun ψ' => planarRawParentIntegral f ψ' ξ) hz).trans (parent_zero f ξ)
  · intro j k
    refine ⟨(norm_packetValue_le h k (x j) (B j).val ξ (F j)).trans (hnorm j),?_⟩
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (B j).property.le (pow_le_one₀ hρ.le hρ')) hH.le
  · intro I _ φ hc hφ
    obtain ⟨hi,hj,_,_⟩ := hg φ hc hφ
    have eq (j) : ∑ i, planarRawFineParentIntegral f (φ i) (ψ j) ξ = F j := by
      simpa only [planarRawFineParentIntegral,planarRawParentIntegral,
        planarRawAmplitudeIntegral_eq_ordinary,F,planarFineParentIntegral,planarParentIntegral]
        using hj j (Finset.mem_univ j)
    refine ⟨fun i => ?_,eq,?_⟩
    · simpa only [planarRawFineParentIntegral,planarRawAmplitudeIntegral_eq_ordinary,
        planarFineParentIntegral] using hi i (Finset.mem_univ i)
    · intro j k
      unfold E
      rw [← eq j,packetValue_sum]

#print axioms packet_series
end PaperI.PlanarPacket.Retained
