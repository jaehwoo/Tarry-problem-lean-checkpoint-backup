import TBand

/-! The common loss and exponent are chosen before the event. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram Rel)
namespace PaperII.FChart

theorem realized_cover (k : Model → ℕ) (n : ℕ) :
    ∃ t : ℝ, ∀ {P K B H : ℝ} {Y : Set (CoefficientSpace 4)},
      2 ≤ P → 8 ≤ B → B = P^n → B ≤ H →
      (∀ c, B⁻¹ ≤ ((P^(k c))⁻¹)^2/16384) →
      (∀ J ∈ Y, ∃ p σ, Realized H K B p σ J) →
      SignedCover k n P K t (B^20000) H (B^29) 2 Y := by
  obtain ⟨t,ht⟩ := branch_layout n
  refine ⟨t,?_⟩
  intro P K B H Y hP hB hb hH hk hY
  have b : 1 ≤ B := by linarith
  obtain ⟨m,g,s,hreal,hcard,hcov⟩ := finite_grouping (b.trans hH) (one_le_pow₀ (n:=29) b)
    Y (Realized H K B) (pick H B) hY (fun _ _ _ h =>
      ⟨h.2.1,(pick_limits hB hH h.2.2).1⟩)
  refine ⟨m,fun i => pick H B (g i),fun i => (g i).U H,fun i => (g i).v H,
    fun i => (g i).r H,fun i => band H K B (g i) (s i),?_,?_,hcard,hcov⟩
  · intro i
    obtain ⟨_,_,_,hg⟩ := hreal i
    exact (pick_limits hB hH hg).1
  · intro i
    obtain ⟨_,_,hs,hg⟩ := hreal i
    have hl := pick_limits hB hH hg
    exact band_geometry (g i) hP hB hb hH hg hs hk (ht _ hP hB hb hH hl.1
      (terminal_one hB hH hg) (fun he => (hl.2.1 he).1) (fun he => (hl.2.1 he).2))

theorem realized_bound (f n₀ : ℕ) :
    ∃ n s : ℕ, n₀ ≤ n ∧ ∀ {P H : ℝ} {Y : Set (CoefficientSpace 4)},
      2 ≤ P → P^n ≤ H → (∀ J ∈ Y, ∃ p σ, Realized H (P^f) (P^n) p σ J) →
      coefficientMeasure 4 Y ≤ ENNReal.ofReal (P^s * H^(-(657:ℝ)/17)) := by
  obtain ⟨k,hk⟩ := margins
  obtain ⟨n,hn,hn'⟩ := choose_exponents k n₀
  obtain ⟨t,ht⟩ := realized_cover k n
  obtain ⟨E,_,he⟩ := signed_small_D n f t hk
  obtain ⟨s,hs⟩ := absorb_tz E n
  refine ⟨n,s,hn,?_⟩
  intro P H Y hP hH hY
  obtain ⟨hB,hk'⟩ := hn' P hP
  have hb : 1 ≤ P^n := by linarith
  have h0 := zero_lt_one.trans_le (hb.trans hH)
  have hw := ht hP hB rfl hH hk' hY
  have hK : (P^f : ℝ) ≤ P^(f:ℝ) := by rw [Real.rpow_natCast]
  exact (he hP (by positivity) hK (one_le_pow₀ hb) (hb.trans hH)
    (one_le_pow₀ hb) (by norm_num) hw).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hs P hP) (by positivity)))

#print axioms realized_cover
#print axioms realized_bound
end PaperII.FChart

