import HEStable
import HEComplete

/-! II1477 and II1481. A perturbation of a bounded representative of
the block class incurs only the factor 2 in the reciprocal determinant.
The theorem counts powers of H, before the geometric allocation. -/
noncomputable section
namespace PaperII.Finite78

theorem bounded_net {k i : ℕ} (hk : k = 7 ∨ k = 8) (hi : 1 ≤ i ∧ i ≤ 22)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (g h : ℕ → Fin 6 → ℝ),
    (∀ t < samples i, BlockAgreement i (g t) (modelR i t)) →
    (∀ t < samples i, ∀ a, |g t a| ≤ B) →
    (∀ t < samples i, ∀ a, |h t a - g t a| ≤ ε) →
    ∀ d x y z H P C : ℝ, 0 ≤ d → enlarged i d x y z → 1 ≤ H → 0 < P →
    d * Real.log H ≤ C * Real.log P →
    (sampleMatrix k i (scaled (costs i x y z) H h)).det ≠ 0 ∧
    freeNet (samples i) (costs i x y z) H /
      |(sampleMatrix k i (scaled (costs i x y z) H h)).det| ≤
      P ^ (4096*C) * H ^ (-(sharpFloor k : ℝ)) / (|((rationalMinor k i).det : ℝ)| / 2) := by
  have hm := complete_minor k i hk hi
  obtain ⟨ε,hε,hs⟩ := near_blocks hk hi hm hB
  refine ⟨ε,hε,?_⟩
  intro g h ha hg hh d x y z H P C hd hxyz hH hP hC
  have he := hs g h ha hg hh
  have hq : 0 < |((rationalMinor k i).det : ℝ)| / 2 := by
    rw [det_cast]
    exact div_pos (abs_pos.mpr hm.nonsingular) (by norm_num)
  have hn := abs_pos.mp (hq.trans_le he)
  obtain ⟨h1,h2⟩ := net_bound k i hk hi hd hxyz hH hP hC h hn
  exact ⟨h1,h2.trans (div_le_div_of_nonneg_left (by positivity) hq he)⟩

#print axioms bounded_net
end PaperII.Finite78
end

