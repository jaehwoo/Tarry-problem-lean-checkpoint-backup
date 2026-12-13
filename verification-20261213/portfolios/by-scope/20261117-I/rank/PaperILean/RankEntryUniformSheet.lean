import PaperILean.RankEntryCenteredJetBounds
import PaperILean.RankEntryFrameBounds
import PaperILean.RankEntryPowerBudget

/-! The actual centered sheet on a uniform polynomial radius, with each
derivative constant fixed before the phase and original label. -/

namespace PaperI.RankEntryUniformSheet

open Set Metric RankEntryActualGraph RankEntryActualAxis RankEntrySpatialGraph
open RankEntryTangentComparison RankEntryNormalizeGraph RankEntryFrameBounds RankEntryPowerBudget
open RankEntryCenteredJetBounds

noncomputable def commonVariation (k : ℕ) (Q : ℝ) : ℝ :=
  1+(Fintype.card (MonomialIndex k) : ℝ)*((k : ℝ)+1)^(k+1)*(3*(k : ℝ))*(Q+1)^(3*k)*Q

noncomputable def inverseRadius (k : ℕ) (Q : ℝ) : ℝ := 128*Q^2*(commonVariation k Q)^2

theorem inverseRadius_envelope (k B : ℕ) : PowerEnvelope (fun P => inverseRadius k (P^B)) := by
  unfold inverseRadius commonVariation
  have hQ := RankEntryPowerBudget.pow variable_envelope B
  have hQ1 := RankEntryPowerBudget.add hQ (constant (by norm_num : 0 ≤ (1:ℝ)))
  have hV : PowerEnvelope (fun P => (P^B+1)^(3*k)*(P^B)) := RankEntryPowerBudget.mul
    (RankEntryPowerBudget.pow hQ1 (3*k)) hQ
  let a : ℝ := (Fintype.card (MonomialIndex k) : ℝ)*((k : ℝ)+1)^(k+1)*(3*(k : ℝ))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hW : PowerEnvelope (fun P => 1+a*(P^B+1)^(3*k)*(P^B)) :=
    RankEntryPowerBudget.add (constant (by norm_num)) (RankEntryPowerBudget.mul
      (RankEntryPowerBudget.mul (constant ha) (RankEntryPowerBudget.pow hQ1 (3*k))) hQ)
  exact RankEntryPowerBudget.mul (RankEntryPowerBudget.mul (constant (by norm_num))
    (RankEntryPowerBudget.pow hQ 2)) (RankEntryPowerBudget.pow hW 2)

private theorem variation_le_common {k n : ℕ} (F : CoefficientSpace k) (hn : n ≤ k)
    {u Q : ℝ} (hQ : 1 ≤ Q) (hu : |u| ≤ Q) (hF : coefficientEuclideanNorm F ≤ Q) :
    graphVariation F n u ≤ commonVariation k Q := by
  unfold graphVariation commonVariation
  have hC : 0 ≤ (Fintype.card (MonomialIndex k) : ℝ)*((k : ℝ)+1)^(k+1)*(3*(k : ℝ))*(Q+1)^(3*k)*Q := by positivity
  apply (max_le_iff).mpr ⟨by linarith,?_⟩
  apply le_add_of_nonneg_of_le zero_le_one
  have hk : (1:ℝ) ≤ (k : ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  refine mul_le_mul ?_ hF (coefficientEuclideanNorm_nonneg _) (by positivity)
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) (add_le_add_right hu 1) (3*k)) (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by omega)) (by positivity)

private theorem common_radius_le {κ B Q V : ℝ} (hQ : 4 ≤ Q) (hκ : 1/(2*Q) ≤ κ)
    (hB : 1 ≤ B) (hBV : B ≤ V) :
    let r := min 1 (κ/(4*B))
    let s := min (r/2) (κ*r/(8*B))
    1/(128*Q^2*V^2) ≤ s := by
  dsimp only
  let r := min 1 (κ/(4*B))
  have hQ0 : 0 < Q := by linarith
  have hB0 : 0 < B := by linarith
  have hV0 : 0 < V := by linarith
  have hκ0 : 0 < κ := (by positivity : 0 < 1/(2*Q)).trans_le hκ
  have hr : 1/(8*Q*V) ≤ r := by
    apply le_min
    · apply (div_le_iff₀ (by positivity : 0 < 8*Q*V)).mpr
      have h := mul_le_mul (show 1 ≤ 8*Q by linarith) (show 1 ≤ V by linarith) (by linarith) (by positivity)
      simpa using h
    · calc
        _ ≤ 1/(8*Q*B) := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hBV (by positivity))
        _ = (1/(2*Q))/(4*B) := by field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_right hκ (by positivity)
  have hr0 : 0 < r := (by positivity : 0 < 1/(8*Q*V)).trans_le hr
  apply le_min
  · calc
      _ ≤ 1/(16*Q*V) := by
        apply one_div_le_one_div_of_le (by positivity)
        have h : 1 ≤ 8*Q*V := by
          have h1 := mul_le_mul (show 1 ≤ 8*Q by linarith) (show 1 ≤ V by linarith) (by linarith) (by positivity)
          simpa using h1
        calc
          _ ≤ (16*Q*V)*(8*Q*V) := le_mul_of_one_le_right (by positivity) h
          _ = _ := by ring
      _ = (1/(8*Q*V))/2 := by field_simp; ring
      _ ≤ r/2 := div_le_div_of_nonneg_right hr (by norm_num)
  · calc
      _ = ((1/(2*Q))*(1/(8*Q*V)))/(8*V) := by field_simp; ring
      _ ≤ (κ*r)/(8*V) := div_le_div_of_nonneg_right
        (mul_le_mul hκ hr (by positivity) (hκ.trans' (by positivity))) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hBV (by norm_num))

theorem actual_centered_sheet_on_common_radius
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k)
    (u Q T : ℝ) (hQ : 4 ≤ Q) (hu : |u| ≤ Q) (hF : coefficientEuclideanNorm F ≤ Q)
    (hframe : ‖frame F n u‖ ≤ T)
    (hz : originalNormalPhase F n (axis u)=0)
    (hκ : 1/(2*Q) ≤ |originalNormalPhase F (n+1) (axis u)|) :
    ∃ d : (Fin 2 → ℝ) → ℝ,
      d 0 = 0 ∧ fderiv ℝ d 0 = 0 ∧ ContDiffOn ℝ ⊤ d (ball 0 (1/inverseRadius k Q)) ∧
      (∀ p ∈ ball (0 : Fin 2 → ℝ) (1/inverseRadius k Q),
        originalNormalPhase (originalUpperCoefficientPullback F (frame F n u)) n ![d p,p 0,p 1]=0 ∧
        1/(4*Q) ≤ |originalNormalPhase (originalUpperCoefficientPullback F (frame F n u)) (n+1) ![d p,p 0,p 1]|) ∧
      ∀ N : ℕ, ∀ j ≤ N, ∀ p ∈ ball (0 : Fin 2 → ℝ) (1/inverseRadius k Q),
        ‖iteratedFDeriv ℝ j d p‖ ≤ cauchyConstant hCauchy N*(inverseRadius k Q)^N+2*T := by
  let B := graphVariation F n u
  let κ := |originalNormalPhase F (n+1) (axis u)|
  let r := min 1 (κ/(4*B))
  let s := min (r/2) (κ*r/(8*B))
  let V := commonVariation k Q
  let H := inverseRadius k Q
  have hQ0 : 0 < Q := by linarith
  have hκ0 : 0 < κ := (by positivity : 0 < 1/(2*Q)).trans_le hκ
  have hp : originalNormalPhase F (n+1) (axis u) ≠ 0 := abs_pos.mp hκ0
  obtain ⟨hs,hr,hs1,hr1,c,hc0,hc,hbranch,hjets⟩ := actual_real_spatial_graph hIFT hCauchy F n u hz hp
  have hB : 1 ≤ B := le_max_left _ _
  have hBV : B ≤ V := variation_le_common F hnk (by linarith) hu hF
  have hHs : 1/H ≤ s := common_radius_le hQ hκ hB hBV
  have hH : 0 < H := by
    have hV : 0 < V := zero_lt_one.trans_le (hB.trans hBV)
    dsimp [H,inverseRadius]
    exact mul_pos (mul_pos (by norm_num) (pow_pos hQ0 _)) (pow_pos hV _)
  have hHs' : s⁻¹ ≤ H := by
    apply (inv_le_comm₀ hs hH).mpr
    rw [← one_div]
    exact hHs
  have hH1 : 1 ≤ H := (one_le_inv₀ hs).mpr hs1 |>.trans hHs'
  let a := tangentSlope F n u eY
  let b := tangentSlope F n u eZ
  let d := centered u a b c
  have ha : |a| ≤ T := (norm_le_pi_norm (frame F n u) 0).trans hframe
  have hb : |b| ≤ T := (norm_le_pi_norm (frame F n u) 1).trans hframe
  have he (p : Fin 2 → ℝ) (h : p ∈ ball (0 : Fin 2 → ℝ) (1/H)) : toPair p ∈ ball (0 : ℝ × ℝ) s := by
    rw [mem_ball,dist_zero_right,toPair_norm_eq]
    exact (by simpa [mem_ball,dist_zero_right] using h : ‖p‖ < 1/H).trans_le hHs
  obtain ⟨hd0,hd1,hdEq⟩ := actual_surface_normalization F n hn hs c hc0 hc
    (fun p hp => (hbranch p hp).2.1) hp
  have hdSmooth : ContDiffOn ℝ ⊤ d (ball (0 : Fin 2 → ℝ) (1/H)) := by
    have hcd := (hc.comp_continuousLinearMap toPair).mono
      (show ball (0 : Fin 2 → ℝ) (1/H) ⊆ toPair ⁻¹' ball 0 s from he)
    have haD : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ => a*x 0) := contDiff_const.mul (contDiff_apply ℝ ℝ 0)
    have hbD : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ => b*x 1) := contDiff_const.mul (contDiff_apply ℝ ℝ 1)
    exact (((contDiffOn_const.add hcd).sub contDiffOn_const).sub haD.contDiffOn).sub hbD.contDiffOn
  refine ⟨d,hd0,hd1,hdSmooth,?_,?_⟩
  · intro p hp
    obtain ⟨heq,hpiv⟩ := hdEq p (he p hp)
    refine ⟨heq,?_⟩
    simp only [frame,d,a,b]
    rw [hpiv,toPair_apply]
    have h := (hbranch (toPair p) (he p hp)).2.2
    have hκ' : 1/(4*Q) ≤ κ/2 := by linarith [show 1/(4*Q)=(1/(2*Q))/2 by ring]
    simpa [toPair_apply] using hκ'.trans h
  · intro N j hj p hp
    have h := centered_graph_jet_bound (u:=u) (a:=a) (b:=b) hs1 hc p (he p hp) j
    have hJ := hjets N j hj (toPair p) (he p hp)
    have hr0 : 0 ≤ r := hr.le
    have hC : 0 ≤ cauchyConstant hCauchy N := zero_le_one.trans (cauchyConstant_one hCauchy N)
    have hpw := (pow_le_pow_left₀ (by positivity : 0 ≤ s⁻¹) hHs' j).trans (pow_le_pow_right₀ hH1 hj)
    have hR : cauchyConstant hCauchy N*r*(s⁻¹)^j ≤ cauchyConstant hCauchy N*H^N := by
      refine (mul_le_mul (by simpa using mul_le_mul_of_nonneg_left hr1 hC) hpw (by positivity) hC)
    exact h.trans (by linarith only [hJ,hR,ha,hb])

end PaperI.RankEntryUniformSheet
