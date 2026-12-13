import PaperILean.OriginalWideRibbonAtlasTags
import PaperILean.NullSliceShearJets
import PaperILean.CollarTaylorSeed

/-! The seed in a wide atlas tag is one fixed polynomial. The additional
finite-slope sample changes only its first coefficient, by t*w/H. -/

noncomputable section
namespace PaperI.WideRibbon
open MvPolynomial CollarNet NullSlice
open scoped BigOperators

private theorem derivativeOrder_injective (k : ℕ) : Function.Injective (derivativeOrder (k:=k)) := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · simp [derivativeOrder] at h
  · simp [derivativeOrder] at h
  · simp only [derivativeOrder] at h
    exact congrArg Sum.inr (Fin.ext (by omega : i.val=j.val))

private theorem derivativeOrder_positive {k : ℕ} (i : SeedOrder k) :
    0<derivativeOrder i := by cases i <;> simp [derivativeOrder]

private theorem derivativeOrder_le {k : ℕ} (hk : 1≤k) (i : SeedOrder k) :
    derivativeOrder i≤k := by
  cases i with
  | inl i => exact hk
  | inr i =>
    have := i.isLt
    simp only [derivativeOrder]
    omega

private theorem chooseDerivativeOrder {k n : ℕ} (hn : 0<n) (hnk : n≤k) :
    ∃ i : SeedOrder k, derivativeOrder i=n := by
  by_cases h : n=1
  · exact ⟨.inl (),h.symm⟩
  · exact ⟨.inr ⟨n-2,by omega⟩,show n-2+2=n by omega⟩

def fixedSeedDerivative {k : ℕ} (c w H : ℝ) (a : SeedOrder k → ℤ) (t : ℝ) (n : ℕ) : ℝ :=
  (if h : ∃ i : SeedOrder k, derivativeOrder i=n then rounded c w H a h.choose else 0) +
    if n=1 then t*w/H else 0

theorem fixedSeedDerivative_value {k : ℕ} (c w H : ℝ) (a : SeedOrder k → ℤ) (t : ℝ)
    (i : SeedOrder k) :
    fixedSeedDerivative c w H a t (derivativeOrder i) =
      rounded c w H a i + if derivativeOrder i=1 then t*w/H else 0 := by
  unfold fixedSeedDerivative
  have h : ∃ j : SeedOrder k, derivativeOrder j=derivativeOrder i := ⟨i,rfl⟩
  rw [dif_pos h,derivativeOrder_injective k h.choose_spec]

theorem fixedSeedDerivative_zero {k : ℕ} (c w H : ℝ) (a : SeedOrder k → ℤ) (t : ℝ) :
    fixedSeedDerivative c w H a t 0=0 := by
  have h : ¬∃ i : SeedOrder k, derivativeOrder i=0 := by
    rintro ⟨i,hi⟩
    exact (derivativeOrder_positive i).ne' hi
  simp [fixedSeedDerivative,h]

def fixedWideSeedPolynomial {k : ℕ} (c w H : ℝ) (a : SeedOrder k → ℤ) (t : ℝ) : SeedPolynomial :=
  ∑ n ∈ Finset.range (k+1), C (fixedSeedDerivative c w H a t n/n.factorial) * (X 0)^n

theorem fixedWideSeedPolynomial_eval {k : ℕ} (c w H : ℝ) (a : SeedOrder k → ℤ) (t v : ℝ) :
    eval (fun _ : Fin 1 => v) (fixedWideSeedPolynomial c w H a t) =
      taylor k (fixedSeedDerivative c w H a t) v := by
  simp [fixedWideSeedPolynomial,taylor,map_sum,map_mul,map_pow]

theorem fixedWideSeedPolynomial_center {k : ℕ} (c w H : ℝ) (a : SeedOrder k → ℤ) (t : ℝ) :
    coeff 0 (fixedWideSeedPolynomial c w H a t)=0 := by
  change constantCoeff (fixedWideSeedPolynomial c w H a t)=0
  rw [← eval_zero]
  change eval (fun _ : Fin 1 => 0) (fixedWideSeedPolynomial c w H a t)=0
  rw [fixedWideSeedPolynomial_eval,taylor_center,fixedSeedDerivative_zero]

theorem fixedWideSeedPolynomial_first {k : ℕ} (hk : 1≤k) (c w H : ℝ)
    (a : SeedOrder k → ℤ) (t : ℝ) :
    deriv (fun v : ℝ => eval (fun _ : Fin 1 => v) (fixedWideSeedPolynomial c w H a t)) 0 =
      rounded c w H a (.inl ()) + t*w/H := by
  rw [← iteratedDeriv_one]
  simp_rw [fixedWideSeedPolynomial_eval]
  rw [taylor_raw,if_pos hk]
  exact fixedSeedDerivative_value c w H a t (.inl ())

theorem fixedWideSeedPolynomial_matching {k N : ℕ} {c w H : ℝ}
    (old e : ℝ → ℝ) (a : SeedOrder k → ℤ) (t : ℝ)
    (hH : H≠0) (hw : w≠0) (h₀ : old 0=0) (he₀ : e 0=0)
    (hOld : ContDiffAt ℝ N old 0) (he : ContDiff ℝ N e)
    (hNK : k≤N)
    (hJets : ∀ i : SeedOrder k, iteratedDeriv (derivativeOrder i) e 0 =
      (rounded c w H a i-iteratedDeriv (derivativeOrder i) old 0)*H^derivativeOrder i/w) :
    ∀ n≤k, iteratedDeriv n (fun v : ℝ => eval (fun _ : Fin 1 => v)
          (fixedWideSeedPolynomial c w H a t)) 0 =
      iteratedDeriv n (fun v => old v + w*e (v/H) + (t*w/H)*v) 0 := by
  intro n hn
  by_cases hn₀ : n=0
  · subst n
    simp [fixedWideSeedPolynomial_eval,taylor_center,fixedSeedDerivative_zero,h₀,he₀]
  · obtain ⟨i,hi⟩ := chooseDerivativeOrder (Nat.pos_of_ne_zero hn₀) hn
    have hNC : (n : WithTop ℕ∞)≤N := by exact_mod_cast hn.trans hNK
    have hOld' := hOld.of_le hNC
    have he' := he.of_le hNC
    have hScaled : ContDiffAt ℝ n (fun v : ℝ => e (v/H)) 0 := by
      have hx : ContDiffAt ℝ n e ((0:ℝ)/H) := by simpa using he'.contDiffAt (x:=0)
      exact hx.comp 0 (contDiffAt_id.div_const H)
    have hLin : ContDiffAt ℝ n (fun v : ℝ => (t*w/H)*v) 0 := contDiffAt_const.mul contDiffAt_id
    have hSum : ContDiffAt ℝ n (fun v : ℝ => old v+w*e (v/H)) 0 :=
      hOld'.add (contDiffAt_const.mul hScaled)
    have heq : iteratedDeriv n (fun v : ℝ => e (v/H)) 0 = H⁻¹^n*iteratedDeriv n e 0 := by
      simpa only [div_eq_mul_inv,mul_comm H⁻¹,zero_mul] using
        congrFun (iteratedDeriv_comp_const_mul he' H⁻¹) 0
    have hlin : iteratedDeriv n (fun v : ℝ => (t*w/H)*v) 0 = if n=1 then t*w/H else 0 := by
      change iteratedDeriv n (fun v : ℝ => (t*w/H)*id v) 0 = _
      rw [iteratedDeriv_const_mul contDiffAt_id,iteratedDeriv_eq_iterate]
      rw [show id = (fun v : ℝ => v^1) from by funext v; simp, iter_deriv_pow]
      by_cases h : n=1
      · simp [h]
      · have h2 : 1<n := by omega
        have hZ : (∏ j ∈ Finset.range n, ((1:ℝ)-j))=0 :=
          Finset.prod_eq_zero (f:=fun j:ℕ => (1:ℝ)-j) (Finset.mem_range.mpr h2) (by simp)
        simp [h,hZ]
    simp_rw [fixedWideSeedPolynomial_eval]
    rw [taylor_raw,if_pos hn,← hi,fixedSeedDerivative_value,hi]
    change _ = iteratedDeriv n ((fun v => old v+w*e (v/H))+(fun v => (t*w/H)*v)) 0
    rw [iteratedDeriv_add hSum hLin]
    change _ = iteratedDeriv n (old+(fun v => w*e (v/H))) 0 + _
    rw [iteratedDeriv_add hOld' (contDiffAt_const.mul hScaled),iteratedDeriv_const_mul hScaled,heq,hlin,
      ← hi,hJets]
    field_simp

end PaperI.WideRibbon
