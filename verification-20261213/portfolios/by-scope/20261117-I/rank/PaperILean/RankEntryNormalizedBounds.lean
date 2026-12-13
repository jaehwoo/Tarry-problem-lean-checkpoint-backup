import PaperILean.RankEntryFrameBounds

/-! Degree-uniform polynomial losses in separately centering the actual
phase and its comparator. All losses are fixed before the requested decay. -/

namespace PaperI.RankEntryNormalizedBounds

open RankEntryActualAxis RankEntryTangentComparison RankEntryFrameBounds RankEntryModelShift

theorem conditioned_normalizer_bounds (k : ℕ) :
    ∃ C D E : ℝ, 1 ≤ C ∧ 1 ≤ D ∧ 1 ≤ E ∧
      ∀ (F G : CoefficientSpace k) (n : ℕ), n+2 ≤ k →
      ∀ (Q u v : ℝ), 4 ≤ Q → |u| ≤ Q → |v| ≤ Q →
        coefficientEuclideanNorm F ≤ Q → coefficientEuclideanNorm G ≤ Q →
        1/(2*Q) ≤ |originalNormalPhase F (n+1) (axis v)| →
        1/(2*Q) ≤ |originalNormalPhase G (n+1) (axis u)| →
        |v-u| ≤ 2*Q^2*coefficientEuclideanNorm (F-G) →
        let δ := coefficientEuclideanNorm (F-G)
        let f := frame F n v
        let g := frame G n u
        ‖f‖ ≤ C*Q^(k+2) ∧ ‖originalUpperAffineInv f‖ ≤ C*Q^(k+2) ∧
        ‖g‖ ≤ C*Q^(k+2) ∧
        (D*Q^(2*k+6)*δ ≤ 1 →
          coefficientEuclideanNorm (originalUpperCoefficientPullback F f - originalUpperCoefficientPullback G g) ≤
            E*Q^((2*k)*(k+2)+2*k+7)*δ) := by
  obtain ⟨A,hA,hg⟩ := complete_moved_norm_gradient_comparison k
  obtain ⟨C₁,C₂,hC₁,hC₂,hcmp⟩ := RankEntryCenteredComparison.separately_centered_coefficient_comparison k
  let C := 1+2*A
  let D := 2+6*A+12*A^2
  let E := C₁*(3*(1+C))^(2*k)*(1+C₂*D)
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [sq_nonneg A]
  have hE : 1 ≤ E := by
    have h₁ : 1 ≤ (3*(1+C))^(2*k) := one_le_pow₀ (by linarith)
    have h₂ : 1 ≤ 1+C₂*D := by nlinarith [mul_nonneg (show 0 ≤ C₂ by linarith) (show 0 ≤ D by linarith)]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₁ h₁) h₂
  refine ⟨C,D,E,hC,hD,hE,?_⟩
  intro F G n hn Q u v hQ hu hv hF hG hp hq hmove
  dsimp only
  let δ := coefficientEuclideanNorm (F-G)
  let f := frame F n v
  let g := frame G n u
  let κ := 1/(2*Q)
  let M := A*Q^(k+1)
  let L := 3*A*Q^(k+3)*δ
  let T := C*Q^(k+2)
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hδ0 : 0 ≤ δ := coefficientEuclideanNorm_nonneg _
  have hA0 : 0 ≤ A := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hC20 : 0 ≤ C₂ := by linarith
  obtain ⟨hvar,hgn⟩ := hg F G n hn u v Q hQ1 hu hv
  have hFn := (hg F F n hn v v Q hQ1 hv hv).2
  have hFM : ‖fderiv ℝ (originalNormalPhase F n) (axis v)‖ ≤ M := by
    calc
      _ ≤ A*Q^k*coefficientEuclideanNorm F := hFn
      _ ≤ A*Q^k*Q := mul_le_mul_of_nonneg_left hF (by positivity)
      _ = M := by simp [M,pow_succ,mul_assoc]
  have hGM : ‖fderiv ℝ (originalNormalPhase G n) (axis u)‖ ≤ M := by
    calc
      _ ≤ A*Q^k*coefficientEuclideanNorm G := hgn
      _ ≤ A*Q^k*Q := mul_le_mul_of_nonneg_left hG (by positivity)
      _ = M := by simp [M,pow_succ,mul_assoc]
  have hp3 : 1 ≤ Q^3 := one_le_pow₀ hQ1
  have hLV : ‖fderiv ℝ (originalNormalPhase F n) (axis v)-fderiv ℝ (originalNormalPhase G n) (axis u)‖ ≤ L := by
    refine hvar.trans ?_
    calc
      _ ≤ A*Q^k*(δ+Q*(2*Q^2*δ)) := by
        apply mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
        exact mul_le_mul hG hmove (abs_nonneg _) hQ0.le
      _ ≤ A*Q^k*(3*(Q^3*δ)) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hp3 hδ0]
      _ = L := by dsimp [L]; rw [pow_add]; ring
  have hTb : Q+M/κ ≤ T := by
    have hpow : Q ≤ Q^(k+2) := by
      simpa using pow_le_pow_right₀ hQ1 (show 1 ≤ k+2 by omega)
    have hEq : M/κ = 2*A*Q^(k+2) := by dsimp [M,κ]; field_simp; simp [pow_succ]; ring
    rw [hEq]
    dsimp [T,C]
    nlinarith
  obtain ⟨hf,hfi⟩ := frame_bound F n v κ M Q hκ hQ0.le hv hp hFM
  obtain ⟨hgn',_⟩ := frame_bound G n u κ M Q hκ hQ0.le hu hq hGM
  have hfT := hf.trans hTb
  have hfiT := hfi.trans hTb
  have hgT := hgn'.trans hTb
  obtain ⟨_,hrel⟩ := relative_frame_bound F G n u v κ L M hκ hp hq hLV hGM
  have hpow1 : Q^2 ≤ Q^(2*k+6) := pow_le_pow_right₀ hQ1 (by omega)
  have hpow2 : Q^(k+4) ≤ Q^(2*k+6) := pow_le_pow_right₀ hQ1 (by omega)
  have hle : ‖normalFrame (v-u) (tangentSlope F n v eY-tangentSlope G n u eY)
      (tangentSlope F n v eZ-tangentSlope G n u eZ)‖ ≤ D*Q^(2*k+6)*δ := by
    refine hrel.trans ?_
    have hEq₁ : L/κ = 6*A*Q^(k+4)*δ := by dsimp [κ,L]; field_simp; simp [pow_succ]; ring
    have hEq₂ : M*L/(κ*κ) = 12*A^2*Q^(2*k+6)*δ := by
      dsimp [M,L,κ]
      have he : 2*k+6 = (k+1)+(k+3)+2 := by omega
      rw [he,pow_add,pow_add]
      field_simp
      ring
    rw [hEq₁,hEq₂]
    calc
      _ ≤ (2*Q^(2*k+6)*δ + 6*A*Q^(2*k+6)*δ) + 12*A^2*Q^(2*k+6)*δ := by
        apply add_le_add_right
        exact add_le_add (hmove.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow1 (by norm_num)) hδ0))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hδ0)
      _ = _ := by dsimp [D]; ring
  refine ⟨hfT,hfiT,hgT,?_⟩
  intro hsmall
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  let h := normalFrame (v-u) (tangentSlope F n v eY-tangentSlope G n u eY)
      (tangentSlope F n v eZ-tangentSlope G n u eZ)
  have hcomp := hcmp F G T hT0 v (tangentSlope F n v eY) (tangentSlope F n v eZ)
    u (tangentSlope G n u eY) (tangentSlope G n u eZ) hfT hgT (hle.trans hsmall)
  refine hcomp.trans ?_
  have hTlarge : 3*(1+T) ≤ 3*(1+C)*Q^(k+2) := by
    have hPow : 1 ≤ Q^(k+2) := one_le_pow₀ hQ1
    dsimp [T]
    calc
      _ ≤ 3*(Q^(k+2)+C*Q^(k+2)) := mul_le_mul_of_nonneg_left (add_le_add_right hPow _) (by norm_num)
      _ = _ := by ring
  have hpoly := pow_le_pow_left₀ (by positivity : 0 ≤ 3*(1+T)) hTlarge (2*k)
  have hsum : δ+C₂*‖h‖*coefficientEuclideanNorm G ≤ (1+C₂*D)*Q^(2*k+7)*δ := by
    have hmul : C₂*‖h‖*coefficientEuclideanNorm G ≤ C₂*(D*Q^(2*k+6)*δ)*Q := by
      apply mul_le_mul _ hG (coefficientEuclideanNorm_nonneg _) (by positivity)
      apply mul_le_mul_of_nonneg_left hle hC20
    have hδP : δ ≤ Q^(2*k+7)*δ := by simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hQ1) hδ0
    have hh : Q^(2*k+7) = Q^(2*k+6)*Q := pow_succ _ _
    calc
      _ ≤ Q^(2*k+7)*δ + C₂*(D*Q^(2*k+6)*δ)*Q := add_le_add hδP hmul
      _ = _ := by rw [hh]; ring
  change C₁*(3*(1+T))^(2*k)*(δ+C₂*‖h‖*coefficientEuclideanNorm G) ≤ _
  calc
    _ ≤ C₁*(3*(1+C)*Q^(k+2))^(2*k)*((1+C₂*D)*Q^(2*k+7)*δ) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by linarith)) hsum ?_ ?_
      · have := coefficientEuclideanNorm_nonneg G
        positivity
      · positivity
    _ = _ := by dsimp [E]; rw [mul_pow, ←pow_mul, pow_add]; ring

end PaperI.RankEntryNormalizedBounds
