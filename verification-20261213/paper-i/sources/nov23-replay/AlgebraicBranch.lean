import RegularIntervalPreparation
import Mathlib.Data.Complex.Norm

open Set
open scoped BigOperators

namespace RegularIntervalPreparation

/-- Cancellation in an actual finite sum supplies two distinct large terms. -/
theorem balanced_terms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (hsum : ∑ i, v i = 0) (hne : ∃ i, v i ≠ 0) :
    ∃ i j, i ≠ j ∧ 0 < |v j| ∧ |v j| ≤ |v i| ∧
      |v i| ≤ (Fintype.card ι : ℝ) * |v j| := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => |v i|) ⟨i₀, Finset.mem_univ _⟩
  have hp : 0 < |v i| := (abs_pos.mpr hi₀).trans_le (hmax _ (Finset.mem_univ _))
  have heq : (∑ l ∈ Finset.univ.erase i, v l) = - v i := by
    have h := Finset.sum_erase_add (s := Finset.univ) v hi
    linarith
  have hrest : (Finset.univ.erase i).Nonempty := by
    by_contra h
    have hz : Finset.univ.erase i = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hz, Finset.sum_empty] at heq
    have hzero : v i = 0 := by linarith
    rw [hzero, abs_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨j,hj,hmaxj⟩ := Finset.exists_max_image _ (fun i => |v i|) hrest
  have hbound : |v i| ≤ (Fintype.card ι : ℝ) * |v j| := by
    calc
      |v i| = |∑ l ∈ Finset.univ.erase i, v l| := by rw [heq,abs_neg]
      _ ≤ ∑ l ∈ Finset.univ.erase i, |v l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.univ.erase i, |v j| := Finset.sum_le_sum hmaxj
      _ ≤ (Fintype.card ι : ℝ) * |v j| := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := i))
  have hp' : 0 < |v j| := by
    by_contra hn
    have hz : |v j| = 0 := le_antisymm (le_of_not_gt hn) (abs_nonneg _)
    rw [hz, mul_zero] at hbound
    linarith
  exact ⟨i,j,(Finset.mem_erase.mp hj).1.symm,hp',hmax _ (Finset.mem_univ _),hbound⟩

/-- Each complex root of a coefficient polynomial contributes at most a factor
of two on a real shell separated from the real part of the root by its width. -/
theorem complex_factor_on_shell (s t : ℝ) (z : ℂ)
    (h : |s-t| ≤ |t-z.re|) :
    ‖(s : ℂ)-z‖ ≤ 2*‖(t : ℂ)-z‖ := by
  have hr := Complex.abs_re_le_norm ((t : ℂ) - z)
  have he : ‖(s : ℂ) - (t : ℂ)‖ = |s-t| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h' : |s-t| ≤ ‖(t : ℂ)-z‖ := h.trans (by simpa using hr)
  calc
    ‖(s : ℂ)-z‖ = ‖((s : ℂ) - (t : ℂ)) + ((t : ℂ)-z)‖ := by congr 1; abel
    _ ≤ ‖(s : ℂ) - (t : ℂ)‖ + ‖(t : ℂ)-z‖ := norm_add_le _ _
    _ ≤ 2*‖(t : ℂ)-z‖ := by rw [he]; linarith

/-- Positive numbers whose n-th powers lie in the same multiplicative band
obey the same relative bound for every nonzero integer gap n. -/
theorem width_from_powers {p q C : ℝ} {n : ℕ}
    (hq : 0 < q) (hC : 1 ≤ C) (hn : n ≠ 0)
    (h : p^n ≤ C*q^n) : p ≤ C*q := by
  by_cases hle : p ≤ q
  · exact hle.trans (le_mul_of_one_le_left hq.le hC)
  · have hratio : 1 ≤ p/q := (one_le_div hq).mpr (le_of_not_ge hle)
    have hpow : (p/q)^n ≤ C := by
      rw [div_pow]
      exact (div_le_iff₀ (pow_pos hq n)).mpr h
    exact (div_le_iff₀ hq).mp ((le_self_pow₀ hratio hn).trans hpow)

private theorem pair_band_width {p q A B L : ℝ} {i j : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hB : 0 < B) (hL : 1 ≤ L) (hij : i < j)
    (hp' : B*p^j ≤ L*(A*p^i)) (hq' : A*q^i ≤ L*(B*q^j)) :
    p ≤ (L*L)*q := by
  let d := j-i
  have split (x : ℝ) : x^j = x^d*x^i := by
    rw [← pow_add, Nat.sub_add_cancel hij.le]
  have hup : B*p^d ≤ L*A := by
    apply (le_of_mul_le_mul_right _ (pow_pos hp i))
    calc
      (B*p^d)*p^i = B*p^j := by rw [split p]; ring
      _ ≤ L*(A*p^i) := hp'
      _ = (L*A)*p^i := by ring
  have hlo : A ≤ L*(B*q^d) := by
    apply (le_of_mul_le_mul_right _ (pow_pos hq i))
    calc
      A*q^i ≤ L*(B*q^j) := hq'
      _ = (L*(B*q^d))*q^i := by rw [split q]; ring
  have hL₀ : 0 ≤ L := le_trans zero_le_one hL
  have hpow : p^d ≤ (L*L)*q^d := by
    apply (le_of_mul_le_mul_left _ hB)
    calc
      B*p^d ≤ L*A := hup
      _ ≤ L*(L*(B*q^d)) := mul_le_mul_of_nonneg_left hlo hL₀
      _ = B*((L*L)*q^d) := by ring
  exact width_from_powers hq (one_le_mul_of_one_le_of_one_le hL hL)
    (Nat.ne_of_gt (Nat.sub_pos_of_lt hij)) hpow

/-- Actual polynomial cancellation on a shell, with coefficient magnitudes
comparable to fixed reference magnitudes, bounds the oscillation of a
continuous positive real branch. No positive lower bound on the branch or
on any nonzero coefficient is required. -/
theorem positive_polynomial_branch (n : ℕ) (p : Fin n → ℝ → ℝ) (A : Fin n → ℝ)
    (f : ℝ → ℝ) {a b K : ℝ} (hK : 1 ≤ K) (hc : ContinuousOn f (Icc a b))
    (hpos : ∀ s ∈ Icc a b, 0 < f s)
    (hcoef : ∀ s ∈ Icc a b, ∀ i, |p i s| ≤ K*A i ∧ A i ≤ K*|p i s|)
    (hnz : ∀ s ∈ Icc a b, ∃ i, p i s ≠ 0)
    (hroot : ∀ s ∈ Icc a b, ∑ i : Fin n, p i s*(f s)^i.val = 0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    f t ≤ f s * ((K*(max (n:ℝ) 1*K))^2+1)^(n*n) := by
  classical
  let M := max (n:ℝ) 1
  let L := K*(M*K)
  have hM : 1 ≤ M := le_max_right _ _
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hK
    (one_le_mul_of_one_le_of_one_le hM hK)
  let band (ij : Fin n × Fin n) : Set ℝ :=
    {z | 0 < z ∧ 0 < A ij.1 ∧ 0 < A ij.2 ∧ ij.1 < ij.2 ∧
      A ij.1*z^ij.1.val ≤ L*(A ij.2*z^ij.2.val) ∧
      A ij.2*z^ij.2.val ≤ L*(A ij.1*z^ij.1.val)}
  have cover : ∀ w ∈ Icc a b, ∃ ij, f w ∈ band ij := by
    intro w hw
    have hz := hpos w hw
    let v (i : Fin n) := p i w*(f w)^i.val
    have ha (i : Fin n) : |v i| = |p i w| * (f w)^i.val := by
      simp [v, abs_mul, abs_of_nonneg (pow_nonneg hz.le i.val)]
    obtain ⟨i₀, hi₀⟩ := hnz w hw
    obtain ⟨i,j,hij,hj,hle,hge⟩ := balanced_terms v (hroot w hw)
      ⟨i₀, mul_ne_zero hi₀ (pow_ne_zero _ hz.ne')⟩
    have Apos (l : Fin n) (hp : 0 < |v l|) : 0 < A l := by
      have hterm : 0 < |p l w| := by
        rw [ha l] at hp
        exact pos_of_mul_pos_left hp (pow_nonneg hz.le _)
      exact pos_of_mul_pos_right (hterm.trans_le (hcoef w hw l).1) (by linarith)
    have transfer (u v' : Fin n) (h : |v u| ≤ M*|v v'|) :
        A u*(f w)^u.val ≤ L*(A v'*(f w)^v'.val) := by
      calc
        A u*(f w)^u.val ≤ (K*|p u w|)*(f w)^u.val :=
          mul_le_mul_of_nonneg_right (hcoef w hw u).2 (pow_nonneg hz.le _)
        _ = K*|v u| := by rw [ha]; ring
        _ ≤ K*(M*|v v'|) := mul_le_mul_of_nonneg_left h (by linarith)
        _ ≤ K*(M*((K*A v')*(f w)^v'.val)) := by
          rw [ha]
          gcongr
          exact (hcoef w hw v').1
        _ = L*(A v'*(f w)^v'.val) := by dsimp [L]; ring
    have h₁ := transfer i j (hge.trans (by
      simp only [Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hj.le))
    have h₂ := transfer j i (hle.trans (le_mul_of_one_le_left (abs_nonneg _) hM))
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨(i,j),hz,Apos i (hj.trans_le hle),Apos j hj,hlt,h₁,h₂⟩
    · exact ⟨(j,i),hz,Apos j hj,Apos i (hj.trans_le hle),hlt,h₂,h₁⟩
  have width : ∀ ij x y, x ∈ band ij → y ∈ band ij → x ≤ (L*L)*y := by
    intro ij x y hx hy
    exact pair_band_width hx.1 hy.1 hx.2.2.1 hL hx.2.2.2.1 hx.2.2.2.2.2 hy.2.2.2.2.1
  simpa [L,M,pow_two] using comparable_on_interval band f a b (L*L)
    (one_le_mul_of_one_le_of_one_le hL hL) hc hpos cover width hs ht

end RegularIntervalPreparation
