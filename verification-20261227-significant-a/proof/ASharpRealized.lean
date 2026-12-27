import ARealized
import ASharpVolume
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.AChart

theorem sharp_realized (f n₀ : ℕ) :
    ∃ n s : ℕ, n₀ ≤ n ∧ ∀ {P H : ℝ} {Y : Set (CoefficientSpace 4)},
      2 ≤ P → P^n ≤ H → (∀ J ∈ Y, ∃ p σ, Realized H (P^f) (P^n) p σ J) →
      coefficientMeasure 4 Y ≤ ENNReal.ofReal (P^s * H^(-(46:ℝ))) := by
  obtain ⟨k,hk⟩ := margins
  obtain ⟨n,hn,hn'⟩ := choose_exponents k n₀
  obtain ⟨t,ht⟩ := signed_transport n
  obtain ⟨E,_,he⟩ := sharp_volume_union f t (n*6)
  obtain ⟨s,hs⟩ := absorb_a E n
  refine ⟨n,s+23,hn,?_⟩
  intro P H Y hP hH hY
  obtain ⟨hB,hk'⟩ := hn' P hP
  have hb : 1 ≤ P^n := by linarith
  have h0 := zero_lt_one.trans_le (hb.trans hH)
  have h := hb.trans hH
  have hK : (P^f : ℝ) ≤ P^(f:ℝ) := by rw [Real.rpow_natCast]
  have ht' : Transfers n P t k := fun c Δ p =>
    ht P t hP le_rfl c (k c) Δ p (hk c)
  obtain ⟨m,g,σ,hr,hcard,hcov⟩ := finite_grouping Y (Realized H (P^f) (P^n))
    (large H (P^n)) (fun p => p.U H) (fun p => p.W H) hY
    (fun _ _ _ hz => ⟨hz.2.1,bounded hB h hz.2.2⟩)
  have h6 := hB.trans (le_self_pow₀ hb (by decide : 6 ≠ 0))
  have hc : ((P^n)^6)^80 ≤ (P^n)^2400 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hb (by decide)
  have hloss : (2:ℝ)^27 * (P^E*((P^n)^2400)^6) * ((P^n)^12)^13 ≤ P^(s+23) := by
    rw [pow_add]
    refine le_trans ?_ (mul_le_mul (hs P hP) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hP 23)
      (by norm_num) (by positivity))
    exact le_of_eq (by ring)
  refine (he (Y:=Y) Finset.univ (fun i => large H (P^n) (g i)) (fun i => (g i).U H)
    (fun i => (g i).W H) (fun i => band H (P^f) (P^n) (g i) (σ i))
    hP (by positivity) hK h6 (pow_mul P n 6).symm.le hc h (one_le_pow₀ hb (n:=12))
    (fun _ _ => le_max_left _ _) (fun _ _ => le_max_left _ _) (fun i _ => regime hb h (g i))
    ?_ hcard ?_).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hloss (by positivity)))
  · intro i _
    obtain ⟨_,_,hσ,_⟩ := hr i
    exact band_frames k (g i) hP hB rfl hH hσ hk' ht'
  · simpa only [Finset.mem_univ,Set.iUnion_true] using hcov


#print axioms sharp_realized
end PaperII.AChart

