import PacketUniformTail
import PacketTrivial
import PacketSeries

/-! S145. Choose the order N with βN/2 > m for rapid error of
order m. The estimate displays the common derivative bound through N+2
as a homogeneous factor. -/
noncomputable section
open PaperI PaperI.PlanarRegularized PaperI.PlanarReconstruction
open scoped Classical Matrix Matrix.L2OpNorm
namespace PaperI.PlanarPacket.Retained

theorem uniform_actual_tail (C₀ : ℝ)
    (D : ℕ → ℝ) (hD : ∀ n, 0 < D n) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (f : Plane → ℂ), AllDim.SmoothCompactAmplitude f → ∀ U : ℝ, 0 ≤ U →
      (∀ j ≤ n+2, ∀ u, ‖iteratedFDeriv ℝ j f u‖ ≤ U) →
    ∀ {J : Type} [Fintype J] (ξ : Fin 9 → ℝ) (ρ K L : ℝ)
      (x : J → Plane) (B : J → Frame) (ψ : J → Plane → ℝ) (a b : J → ℝ),
      0 < ρ → ρ ≤ 1 → 0 < K → 1 ≤ L → (∀ j, ‖(B j).val‖ ≤ 1) →
      active_data ξ C₀ ρ D x B ψ a b →
      (∑ j, if L*K < coordinateL2Norm (planarRawBinaryJetCoordinates ξ (x j) (B j).val).1
        then ‖planarRawParentIntegral f (ψ j) ξ‖ else 0) ≤ C * U * ((ρ*K)⁻¹)^n := by
  obtain ⟨A,hA,hc⟩ := PlanarShrinking.tail_with_bound n C₀
  let P := ∑ k ∈ Finset.range (n+3), D k
  have hP : ∀ k ≤ n+2, D k ≤ P := by
    intro k hk
    exact Finset.single_le_sum (fun i _ => (hD i).le)
      (show k ∈ Finset.range (n+3) from Finset.mem_range.mpr (by omega))
  have hP₀ : 0 < P := (hD 0).trans_le (hP 0 (by omega))
  let V := max 1 planarPackingVolumeBound
  have hv : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨A*P*V,by positivity,?_⟩
  intro f hf U hU hbound J _ ξ ρ K L x B ψ a b hρ hρ' hK hL hB h
  obtain ⟨⟨_,hs,hu,_,hd,_,hm⟩,hj⟩ := h
  have hjet (j : J) (hne : ψ j ≠ 0) :
      planarTensorHSNorm (planarAffineJetTensor (lowerRawToOrdinary ξ) (x j) (B j).val 2)+
      planarTensorHSNorm (planarAffineJetTensor (lowerRawToOrdinary ξ) (x j) (B j).val 3) ≤ C₀ := by
    have h := (hj j ((mem_activeCutoffs _ _).mpr hne)).1
    rw [quadraticMatrix_HSNorm] at h
    exact h
  have h := hc f hf U hU hbound Finset.univ ξ ψ x (fun j => (B j).val) ρ P V K L hρ hρ' hP₀.le hK hL
      (fun j _ => ⟨(B j).property,hB j⟩) (fun j _ => hs j)
      (fun j _ => (hu j).trans (carrier_in_scaled_disk _ _ _))
      (fun j _ z k hk => (hd j k z).trans (hP k hk)) (fun j _ => hjet j)
      (hm.trans (le_max_right _ _))
  simp only [Finset.sum_filter,actual_linear,div_eq_mul_inv,inv_pow] at h ⊢
  exact h.trans_eq (by ring)

#print axioms uniform_actual_tail

theorem packet_series_uniform {X β : ℝ} (hx : 1 ≤ X) (hβ : 0 < β)
    {P : ℝ} (hp : 0 < P) (M m : ℝ) (N : ℕ → ℝ) (hN : ∀ n, 0 < N n) :
    ∃ (n : ℕ) (C : ℝ), 2*m/β < n ∧ 0 < C ∧
    ∀ (f : Plane → ℂ), AllDim.SmoothCompactAmplitude f → (∀ u ∉ amplitudeWindow, f u = 0) →
    ∀ U : ℝ, 0 ≤ U → (∀ j ≤ n+2, ∀ u, ‖iteratedFDeriv ℝ j f u‖ ≤ U) →
    ∀ {J : Type} [Fintype J] {T : Finset Label} {h D R L ρ : ℝ},
      0 < h → 2 ≤ R → 1 ≤ L → 0 < ρ → ρ ≤ 1 → ρ⁻¹ ≤ P * Real.log (X*R)^2 →
    ∀ (x : J → Plane) (B : J → Frame) (ψ : J → Plane → ℝ) (a b : J → ℝ) (ξ : Fin 9 → ℝ),
      R ≤ 1 + coordinateL2Norm ξ ∧ 1 + coordinateL2Norm ξ < 2*R →
      (∀ j, ‖(B j).val‖ ≤ 1) → active_data ξ M ρ N x B ψ a b →
      (∀ j ∈ activeCutoffs ψ,
        coordinateL2Norm (planarRawBinaryJetCoordinates ξ (x j) (B j).val).1 ≤ L*R^β →
        shortRange D R (a j) ∧ Owned T M h (b j)
          (planarRawBinaryJetCoordinates ξ (x j) (B j).val)) →
      packetFormula T M h D R L (R^β) ρ (packetConstant U N) (C * U * R^(-m)) x B ψ a b f ξ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*m/β)
  have hexp : m ≤ β * n / 2 := by linarith [(div_lt_iff₀ hβ).mp hn]
  have hx₀ : 0 < X := zero_lt_one.trans_le hx
  obtain ⟨A,hA,ht⟩ := uniform_actual_tail M N hN n
  refine ⟨n,A * (P*(X^(β/4)/(β/4))^2)^n,hn,by positivity,?_⟩
  intro f hf hu U hU hbound J _ T h D R L ρ hh hR hL hρ hρ' hmesh x B ψ a b ξ hann hB hdata hown
  have hr : 0 < R := by linarith
  have h₁ : 1 ≤ R := by linarith
  have htail := ht f hf U hU hbound ξ ρ (R^β) L x B ψ a b hρ hρ' (by positivity) hL hB hdata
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
      exact he.trans (htail.trans ((remove_mesh_loss n h₁ hx hβ hρ
        (mul_nonneg hA.le hU) hp.le rfl hmesh hexp).trans_eq (by ring)))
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
    exact packet_trivial hdata.1 f
      (fun u => by simpa only [norm_iteratedFDeriv_zero] using hbound 0 (by omega) u)
      (hN 0).le hρ hρ' j ξ h k
  · intro I _ φ hc hφ
    obtain ⟨_,_,_,_,hbase⟩ := packet_series f hf hu hx hβ hp M m N hN
    exact (hbase hh hR hL hρ hρ' hmesh x B ψ a b ξ hann hB hdata hown).2.2 φ hc hφ

#print axioms packet_series_uniform
end PaperI.PlanarPacket.Retained
