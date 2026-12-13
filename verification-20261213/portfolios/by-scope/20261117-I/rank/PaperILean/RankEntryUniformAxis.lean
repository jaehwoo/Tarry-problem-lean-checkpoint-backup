import PaperILean.RankEntryActualAxis
import PaperILean.LowDegreeEntryClosure
import PaperILean.OriginalProfileNormalAxis

/-! The original fifth-singular-value alternative and the actual moved root.
The model may lie in the explicitly enlarged stopped window. This theorem
does not assert the stronger same-parameter stage I773. -/

namespace PaperI.RankEntryUniformAxis

open Set RankEntryActualAxis

private theorem coefficient_le_state {k : ℕ} (S : AugmentedState k) :
    coefficientEuclideanNorm S.1 ≤ augmentedStateNorm S := by
  apply (sq_le_sq₀ (coefficientEuclideanNorm_nonneg S.1) (augmentedStateNorm_nonneg S)).mp
  rw [augmentedStateNorm_sq_eq]
  nlinarith [sq_nonneg (physicalAffineNorm S.2)]

private theorem original_budget_power (k : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ P : ℝ, 2 ≤ P →
      ∀ n ≤ k, ∀ u : ℝ, |u| ≤ (2*P)^A →
        4 ≤ P^B ∧ 2*P ≤ P^B ∧ |u|+1 ≤ P^B ∧
          1/(P^B) ≤ (2*P)^(-A) ∧ axisBudget k n u ≤ P^B := by
  let K : ℝ := max 1 ((Fintype.card (MonomialIndex k) : ℝ)*((k : ℝ)+1)^(k+2))
  obtain ⟨E,hE,hKE⟩ := original_absorb_rpow_prefactor K (zero_lt_one.trans_le (le_max_left _ _))
  let U : ℝ := 2*A+1
  obtain ⟨B,hB⟩ := exists_nat_ge (max 2 (max U (E+U*k)))
  have hB2r : (2 : ℝ) ≤ B := (le_max_left _ _).trans hB
  have hB2 : 2 ≤ B := by exact_mod_cast hB2r
  have hBU : U ≤ (B : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hBE : E+U*k ≤ (B : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  refine ⟨B,hB2,?_⟩
  intro P hP n hn u hu
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have h2P : 2*P ≤ P^2 := by nlinarith
  have hBpower := pow_le_pow_right₀ hP1 hB2
  have h4 : 4 ≤ P^B := (by nlinarith : 4 ≤ P^2).trans hBpower
  have hbase : (2*P)^A ≤ P^(2*A) := by
    calc
      _ ≤ (P*P)^A := Real.rpow_le_rpow (by positivity) (by nlinarith [h2P]) hA.le
      _ = _ := by rw [Real.mul_rpow hP0.le hP0.le, ← Real.rpow_add hP0]; congr 1; ring
  have h1 : 1 ≤ P^(2*A) := Real.one_le_rpow hP1 (by positivity)
  have hU : |u|+1 ≤ P^U := by
    calc
      _ ≤ 2*P^(2*A) := by linarith [hu.trans hbase]
      _ ≤ P*P^(2*A) := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = P^U := by
        rw [show U=1+2*A by dsimp [U]; ring, Real.rpow_add hP0, Real.rpow_one]
  have hUB : P^U ≤ P^B := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hP1 hBU
  have hneg : 1/(P^B) ≤ (2*P)^(-A) := by
    rw [Real.rpow_neg (by positivity : 0 ≤ 2*P), ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((hbase.trans (by
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by dsimp [U]; linarith))).trans hUB)
  have hK : (Fintype.card (MonomialIndex k) : ℝ)*((k : ℝ)+1)^(n+2) ≤ K := by
    apply le_trans ?_ (le_max_right _ _)
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply pow_le_pow_right₀ _ (by omega)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hbound : K*(|u|+1)^k ≤ P^B := by
    have hK0 : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
    have hconst : K ≤ P^E := (le_mul_of_one_le_right hK0 (Real.one_le_rpow hP1 hK0)).trans (hKE P hP)
    calc
      _ ≤ P^E*(P^U)^k := mul_le_mul hconst (pow_le_pow_left₀ (by positivity) hU _) (by positivity)
        (by positivity)
      _ = P^(E+U*k) := by
        have hUk : (P^U)^k = P^(U*(k:ℝ)) := by
          calc
            _ = (P^U)^(k:ℝ) := (Real.rpow_natCast _ _).symm
            _ = _ := (Real.rpow_mul hP0.le _ _).symm
        rw [hUk, ← Real.rpow_add hP0 E (U*(k:ℝ))]
      _ ≤ P^B := by rw [← Real.rpow_natCast P B]; exact Real.rpow_le_rpow_of_exponent_le hP1 hBE
  refine ⟨h4,h2P.trans hBpower,hU.trans hUB,hneg,?_⟩
  rw [axisBudget,max_le_iff]
  exact ⟨by linarith, (mul_le_mul_of_nonneg_right hK (by positivity)).trans hbound⟩

theorem original_uniform_moved_axis_window (hQE : PublishedRealSemialgebraicity)
    (hChoice : PublishedSemialgebraicDefinableChoice) (hPuiseux : PublishedSemialgebraicPuiseuxTail)
    (k : ℕ) : ∃ B : ℕ, 2 ≤ B ∧ ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ P : ℝ, 2 ≤ P → ∀ S : AugmentedState k, AugmentedTranslationStopped P S →
        P^(-C) ≤ augmentedOrbitSingularValues k S 4 ∨
        ∃ (T : AugmentedState k) (m : ℕ) (u v : ℝ),
          AugmentedTranslationStopped (2*P) T ∧ (augmentedOrbitMatrix k T).rank=4 ∧
          augmentedStateNorm (S-T) < ((P^B)^(N+8))⁻¹ ∧
          2 ≤ m ∧ m ≤ k/2 ∧ |u|+1 ≤ P^B ∧ |v-u| ≤ (2*(P^B)^2)*coefficientEuclideanNorm (S.1-T.1) ∧
          |v| ≤ P^B ∧ originalNormalPhase T.1 (m-1) (axis u)=0 ∧
          originalNormalPhase S.1 (m-1) (axis v)=0 ∧
          1/(P^B) ≤ |originalNormalPhase T.1 m (axis u)| ∧
          1/(2*P^B) ≤ |originalNormalPhase S.1 m (axis v)| := by
  obtain ⟨A,hA,hroots⟩ := original_stopped_phase_polynomial_normal_root hQE hChoice hPuiseux k
  obtain ⟨B,hB,hbudget⟩ := original_budget_power k A hA
  refine ⟨B,hB,?_⟩
  intro N
  obtain ⟨C,hC,hentry⟩ := LowDegreeEntryClosure.enlarged_entry_uniform hQE hPuiseux k (B*(N+8))
  refine ⟨C,hC,?_⟩
  intro P hP S hS
  by_cases hh : P^(-C) ≤ augmentedOrbitSingularValues k S 4
  · exact Or.inl hh
  right
  have hP0 : 0 < P := by linarith
  obtain ⟨T,hT,hrank,hclose⟩ := hentry P hP S hS (lt_of_not_ge hh).le
  simp only [Real.rpow_neg hP0.le,Real.rpow_natCast,pow_mul] at hclose
  obtain ⟨m,u,hm,hmk,hu,hzero,hpivot⟩ := hroots (2*P) (by linarith) T hT hrank
  let n := m-1
  have hnm : n+1=m := by dsimp [n]; omega
  obtain ⟨h4,h2P,huQ,hκ,hAxis⟩ := hbudget P hP n (by dsimp [n]; omega) u hu
  let Q := P^B
  let κ := 1/Q
  let r := (Q^4)⁻¹
  let δ := coefficientEuclideanNorm (S.1-T.1)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hδ0 : 0 ≤ δ := coefficientEuclideanNorm_nonneg _
  have hδ : δ < (Q^(N+8))⁻¹ := (coefficient_le_state (S-T)).trans_lt hclose
  have hTQ : coefficientEuclideanNorm T.1 ≤ Q := ((coefficient_le_state T).trans hT.1).trans h2P
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ Q))
  have ha0 : 0 ≤ axisBudget k n u := (le_max_left _ _).trans' zero_le_one
  have haxisQ : axisBudget k n u ≤ Q := hAxis
  have hb : axisBudget k n u * coefficientEuclideanNorm T.1 * r ≤ κ/4 := by
    calc
      _ ≤ Q*Q*r := mul_le_mul_of_nonneg_right
        (mul_le_mul haxisQ hTQ (coefficientEuclideanNorm_nonneg _) hQ.le) hr.le
      _ = 1/(Q*Q) := by dsimp [r]; field_simp; ring
      _ ≤ κ/4 := by
        dsimp [κ]
        apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<4)).mpr
        field_simp
        nlinarith
  have hQpow : Q^8 ≤ Q^(N+8) := pow_le_pow_right₀ (by linarith : 1 ≤ Q) (by omega)
  have hδ' : δ < (Q^8)⁻¹ := hδ.trans_le ((inv_le_inv₀ (by positivity) (by positivity)).mpr hQpow)
  have hsmall : axisBudget k n u * δ < κ*r/4 := by
    calc
      _ ≤ Q*δ := mul_le_mul_of_nonneg_right haxisQ hδ0
      _ < Q*(Q^8)⁻¹ := mul_lt_mul_of_pos_left hδ' hQ
      _ ≤ _ := by
        have h5 : 0 < Q^5 := by positivity
        have h7 : 0 < Q^7 := by positivity
        have hleft : Q*(Q^8)⁻¹ = 1/Q^7 := by field_simp; ring
        have hright : κ*r/4 = 1/(4*Q^5) := by dsimp [κ,r]; field_simp; ring
        rw [hleft,hright]
        apply one_div_le_one_div_of_le (by positivity)
        have hQ2 : (4 : ℝ) ≤ Q^2 := by nlinarith [sq_nonneg (Q-4)]
        calc
          _ ≤ Q^2*Q^5 := mul_le_mul_of_nonneg_right hQ2 h5.le
          _ = _ := by rw [←pow_add]
  have hpt : κ ≤ |originalNormalPhase T.1 (n+1) (axis u)| := by
    rw [hnm]
    exact hκ.trans hpivot
  obtain ⟨v,hv,hactual,hshift,hpiv,hunique⟩ := actual_moved_axis_root S.1 T.1 n hr hr1
    (by dsimp [κ]; positivity) hzero hpt hb hsmall
  have hv' : |v-u| ≤ 1 := (abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩).trans hr1
  have hvQ : |v| ≤ Q := by
    calc
      |v| = |(v-u)+u| := by congr 1; ring
      _ ≤ |v-u|+|u| := abs_add_le _ _
      _ ≤ Q := by linarith
  refine ⟨T,m,u,v,hT,hrank,hclose,hm,hmk,huQ,hshift.trans ?_,hvQ,hzero,hactual,hκ.trans hpivot,?_⟩
  · have hpos : 0 < κ := by dsimp [κ]; positivity
    apply (div_le_iff₀ hpos).mpr
    have heq : (2*Q^2)*δ*κ=2*Q*δ := by dsimp [κ]; field_simp; ring
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_right haxisQ hδ0]
  · rw [hnm] at hpiv
    convert hpiv using 1
    dsimp [κ]
    ring

end PaperI.RankEntryUniformAxis
