import PaperILean.Nov18CollarSelection

noncomputable section
namespace PaperI.CollarVolume

open CollarNet
open scoped BigOperators

/-- Keep exactly the rounded tags for which the normalized first matrix satisfies
the saved interval. The same filtered finite grid serves every original phase. -/
def validTags (k : ℕ) (M c L : ℝ) : Finset (SeedIndex k → ℤ) :=
  (seedGrid k M c L).filter fun z =>
    let T := seedFromCoeffs k (rounded c L z)
    1/2≤T.jac 0 ∧ T.jac 0≤3/2

theorem validTags_mem {k : ℕ} {M c L : ℝ} {z : SeedIndex k → ℤ} :
    z ∈ validTags k M c L ↔ z∈seedGrid k M c L ∧
      1/2≤(seedFromCoeffs k (rounded c L z)).jac 0 ∧
        (seedFromCoeffs k (rounded c L z)).jac 0≤3/2 := Finset.mem_filter

theorem validTags_card {k : ℕ} (hk : 1≤k) (se me : ℕ) :
    ∃ p : ℕ, ∀ {P L : ℝ}, 2≤P → 1≤L →
      ((validTags k (P^se) (P^me)⁻¹ L).card:ℝ)≤P^p*L^(5*k-1) := by
  obtain ⟨p,w,hp⟩ := collar_net_prefactors k se me
  refine ⟨p,?_⟩
  intro P L hP hL
  have h := seedGrid_card hk (by positivity : 0≤P^se) (by positivity : 0<(P^me)⁻¹) hL
  exact (show ((validTags k (P^se) (P^me)⁻¹ L).card:ℝ)≤(seedGrid k (P^se) (P^me)⁻¹ L).card
    by exact_mod_cast Finset.card_filter_le ..).trans
    (h.trans (mul_le_mul_of_nonneg_right (hp P hP).1 (by positivity)))

private theorem range_le_mesh {k : ℕ} (j : SeedIndex k) : rangeOrder j ≤ meshOrder j := by
  rcases j with (_|j)
  · rfl
  rcases j with (a|j)
  · simp [rangeOrder,meshOrder,rawOrder,verticalMeshOffset]
  rcases j with (b|j)
  · simp [rangeOrder,meshOrder,rawOrder,verticalMeshOffset]
  rcases j with (d|j)
  · simp [rangeOrder,meshOrder,rawOrder,verticalMeshOffset]
  rcases j with (_|v) <;> simp [rangeOrder,meshOrder,rawOrder,verticalMeshOffset]

theorem matched_coeff_bound {k : ℕ} {L M c : ℝ} (hL : 1≤L) (hM : 0≤M)
    (hc : 0≤c) {S : Seed} (hRaw : RawPrepared k S L M) (z : SeedIndex k → ℤ)
    (hMatch : ∀ j, |rounded c L z j-seedToCoeffs k S j|<mesh c L j) :
    ∀ j, |rounded c L z j|≤M+c := by
  intro j
  have hpow : 0<L^meshOrder j := pow_pos (zero_lt_one.trans_le hL) _
  have hU : |seedToCoeffs k S j|≤M := by
    apply le_of_mul_le_mul_right _ hpow
    exact (rawPrepared_box hL hRaw j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (range_le_mesh j)) hM)
  have he : |rounded c L z j-seedToCoeffs k S j|≤c :=
    (hMatch j).le.trans (div_le_self hc (one_le_pow₀ hL))
  have h := abs_sub_le (rounded c L z j) (seedToCoeffs k S j) 0
  simp only [sub_zero] at h
  linarith

theorem collar_mesh_scale {P δ : ℝ} (hP : 2≤P) (n se : ℕ) :
    let me := max 3 n+1
    δ≤(P^(se+me))⁻¹ →
    P^se*δ+(P^me)⁻¹≤min (1/8) (P^n)⁻¹ := by
  dsimp only
  intro hδ
  let t := max 3 n
  have hP0 : 0<P := by linarith
  have hP1 : 1≤P := by linarith
  have hEt : P^se*δ ≤ (P^(t+1))⁻¹ := by
    calc
      _ ≤ P^se*(P^(se+(t+1)))⁻¹ := by gcongr
      _ = _ := by rw [pow_add P se]; field_simp
  have hsum : P^se*δ+(P^(t+1))⁻¹≤(P^t)⁻¹ := by
    calc
      _ ≤ 2*(P^(t+1))⁻¹ := by linarith
      _ ≤ P*(P^(t+1))⁻¹ := by gcongr
      _ = _ := by rw [pow_succ]; field_simp; ring
  refine le_min (hsum.trans ?_) (hsum.trans ?_)
  · have h8 : 8≤P^t := by
      calc
        8 = (2:ℝ)^3 := by norm_num
        _ ≤ P^3 := pow_le_pow_left₀ (by norm_num) hP 3
        _ ≤ P^t := pow_le_pow_right₀ hP1 (le_max_left _ _)
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<8) h8
  · exact inv_anti₀ (pow_pos hP0 _) (pow_le_pow_right₀ hP1 (le_max_right _ _))

end PaperI.CollarVolume
