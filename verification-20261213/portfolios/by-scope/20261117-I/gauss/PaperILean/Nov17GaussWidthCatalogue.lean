import PaperILean.Nov17GaussWidthShift
import PaperILean.GaussAtlasSeedSelection

/-! The rounded catalogue stores Taylor coefficients while the strip
preparation reads raw derivatives. The factorial conversion is fixed by
degree and leaves the anisotropic mesh unchanged up to that fixed factor. -/

noncomputable section
namespace PaperI.GaussWidths

open Preparation CollarNet GaussAtlas StrongAtlasActualConstantColumn
open scoped BigOperators ContDiff

def gaussRoundedRaw {N : ℕ} (data : Fin N → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => if h : i<N then ((i+1).factorial : ℝ) * data ⟨i,h⟩ else 0

private theorem gaussRoundedRaw_succ {N : ℕ} (data : Fin N → ℝ) (i : Fin N) :
    gaussRoundedRaw data (i.val+1) = ((i.val+1).factorial : ℝ)*data i := by
  simp [gaussRoundedRaw,i.isLt]

theorem gaussRoundedRaw_taylor {N : ℕ} (data : Fin N → ℝ) (z : ℝ) :
    taylor N (gaussRoundedRaw data) z = ∑ i : Fin N, data i*z^(i.val+1) := by
  unfold taylor
  rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range]
  simp only [gaussRoundedRaw,zero_div,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [dif_pos i.isLt]
  have hfi : ((i.val+1).factorial : ℝ) ≠ 0 := by positivity
  congr 1
  field_simp

theorem gauss_rounding_raw_error {N J : ℕ} (hJN : J≤N) {w H c : ℝ}
    (hw : 0<w) (hH : 0<H) (hc : 0≤c)
    (old : ℝ → ℝ) (hold0 : old 0 = 0) (a : Fin N → ℝ)
    (h : ∀ j : Fin N, j.val<J →
      |a j-iteratedDeriv (j.val+1) old 0/((j.val+1).factorial : ℝ)|≤c*w/H^(j.val+1)) :
    ∀ i≤J, |gaussRoundedRaw a i-iteratedDeriv i old 0| *H^i≤(J.factorial : ℝ)*c*w := by
  intro i hi
  rcases i with _ | j
  · simpa [gaussRoundedRaw,hold0] using (show 0≤(J.factorial : ℝ)*c*w by positivity)
  · let b : Fin N := ⟨j,by omega⟩
    have hb : b.val<J := by dsimp [b]; omega
    have hfac : 0<((b.val+1).factorial : ℝ) := by positivity
    have hHp : 0 < H^(b.val+1) := pow_pos hH _
    have hE := (le_div_iff₀ hHp).1 (h b hb)
    have hFact : ((b.val+1).factorial : ℝ) ≤ J.factorial := by
      exact_mod_cast Nat.factorial_le (by omega : b.val+1≤J)
    rw [show j+1=b.val+1 from rfl,gaussRoundedRaw_succ]
    have hEq : ((b.val+1).factorial : ℝ)*a b-iteratedDeriv (b.val+1) old 0 =
        ((b.val+1).factorial : ℝ)*(a b-iteratedDeriv (b.val+1) old 0/((b.val+1).factorial : ℝ)) := by
      field_simp
      ring
    rw [hEq,abs_mul,abs_of_pos hfac,mul_assoc]
    calc
      _ ≤ ((b.val+1).factorial : ℝ)*(c*w) := mul_le_mul_of_nonneg_left hE hfac.le
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hFact (mul_nonneg hc hw.le)

/-- Normalized displacement for the exact rounded seed of either chart.
The higher stored coefficients of a degree-`J` grid prefix may be zero. -/
theorem gauss_rounding_displacement {N J T : ℕ}
    (hJN : J≤N) (hJT : J≤T) {w H c : ℝ} (hw : 0<w) (hH : 0<H) (hc : 0≤c)
    (old : ℝ → ℝ) (hOld : ContDiffAt ℝ T old 0) (hOld0 : old 0=0) (data : Fin N → ℝ)
    (h : ∀ j : Fin N, j.val<J →
      |data j-iteratedDeriv (j.val+1) old 0/((j.val+1).factorial : ℝ)|≤c*w/H^(j.val+1)) :
    ∃ e : ℝ → ℝ, ContDiffAt ℝ T e 0 ∧ e 0=0 ∧
      JetLE T e 0 ((J.factorial : ℝ)*c) ∧
      ∀ b≤J, iteratedDeriv b (taylor N (gaussRoundedRaw data)) 0 =
        iteratedDeriv b (fun z => old z+w*e (z/H)) 0 := by
  have hQ : 0≤(J.factorial : ℝ)*c := by positivity
  obtain ⟨e,he,h0,hJets,hNear⟩ := gauss_raw_seed_displacement hJT hw hH hQ hOld hOld0
    (gaussRoundedRaw data) rfl (gauss_rounding_raw_error hJN hw hH hc old hOld0 data h)
  refine ⟨e,he,h0,hJets,?_⟩
  intro b hb
  rw [← hNear b hb,taylor_raw,taylor_raw,if_pos hb,if_pos (hb.trans hJN)]

def centeredGaussCenterline (Γ : ℝ → ℝ) (s z : ℝ) : ℝ := Γ (s+z)-Γ s

theorem centeredGaussCenterline_smooth {T : ℕ} {Γ : ℝ → ℝ} {s : ℝ}
    (h : ContDiffAt ℝ T Γ s) : ContDiffAt ℝ T (centeredGaussCenterline Γ s) 0 := by
  have hG : ContDiffAt ℝ T Γ (s+(0:ℝ)) := by simpa only [add_zero] using h
  exact (hG.comp 0 (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const

theorem centeredGaussCenterline_derivative (Γ : ℝ → ℝ) (s : ℝ) {j : ℕ} (hj : 0<j) :
    iteratedDeriv j (centeredGaussCenterline Γ s) 0 = iteratedDeriv j Γ s := by
  rw [show centeredGaussCenterline Γ s = (fun t => -Γ s+Γ (s+t)) by
    funext t; unfold centeredGaussCenterline; ring, iteratedDeriv_const_add hj (-Γ s)]
  simpa only [add_comm s,zero_add] using congrFun (iteratedDeriv_comp_add_const j Γ s) (0:ℝ)

private theorem gaussRoundedRaw_taylor_split {N : ℕ} (hN : 1≤N) (a : Fin N → ℝ) (x : ℝ) :
    taylor N (gaussRoundedRaw a) x =
      a ⟨0,by omega⟩*x+∑ j : Fin N, if 1≤j.val then a j*x^(j.val+1) else 0 := by
  classical
  let n₀ : Fin N := ⟨0,by omega⟩
  let f := fun j : Fin N => a j*x^(j.val+1)
  have hRest : ∑ j : Fin N, (if 1≤j.val then f j else 0) = ∑ j ∈ Finset.univ.erase n₀, f j := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    have he : j.val=0 ↔ j=n₀ := by
      constructor
      · intro he
        apply Fin.ext
        exact he
      · exact fun eq => congrArg Fin.val eq
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true,← he]
    omega
  rw [gaussRoundedRaw_taylor]
  change ∑ j : Fin N, f j = a n₀*x+∑ j : Fin N, (if 1≤j.val then f j else 0)
  rw [hRest,← Finset.add_sum_erase Finset.univ f (Finset.mem_univ n₀)]
  simp [f,n₀]

/-- Literal evaluation of a catalogue seed, with sign, axis and linear
reference kept fixed. The long variable is coordinate zero of the atlas. -/
theorem gaussRoundedRaw_seed_readout (k N : ℕ) (hN : 1≤N) (dir : Fin 4)
    (a : Fin N → ℝ) (R : GaussDirectionIndex → ℝ) (u : Tangent) (i : Fin 2) :
    fixedGaussSeed k N (finiteGaussStripData N hN dir a R) u i =
      if i=planarDirectionI dir then planarDirectionSign dir*u 0
      else taylor N (gaussRoundedRaw a) (u 0)+u 1 := by
  rw [finiteGaussStripData_seed,stripFirstLinear_apply]
  have hOther : i≠planarDirectionI dir ↔ i=planarDirectionK dir := by
    fin_cases dir <;> fin_cases i <;> decide
  by_cases hi : i=planarDirectionI dir
  · have hd : planarDirectionI dir≠planarDirectionK dir := by fin_cases dir <;> decide
    simp [hi,hd]
  · have hj := hOther.mp hi
    have hSum : ∑ j : Fin N, (if 1≤j.val ∧ i=planarDirectionK dir then a j*(u 0)^(j.val+1) else 0) =
        ∑ j : Fin N, (if 1≤j.val then a j*(u 0)^(j.val+1) else 0) := by simp [hj]
    rw [if_neg hi,if_neg hi,hSum,gaussRoundedRaw_taylor_split hN]
    change a ⟨0,by omega⟩ * u 0 + u 1 +
      (∑ j : Fin N, if 1≤j.val then a j*(u 0)^(j.val+1) else 0) =
      a ⟨0,by omega⟩ * u 0 + (∑ j : Fin N, if 1≤j.val then a j*(u 0)^(j.val+1) else 0) + u 1
    ring

/-- Produce the precise normalized shift from the selected strip's stored
Taylor coefficients and the corresponding fixed rounded tag. -/
theorem gauss_rounding_displacement_of_strip {N J T : ℕ}
    (hJN : J≤N) (hJT : J≤T) {w H c : ℝ} (hw : 0<w) (hH : 0<H) (hc : 0≤c)
    (Γ : ℝ → ℝ) (s : ℝ) (hΓ : ContDiffAt ℝ T Γ s) (data : Fin N → ℝ)
    (h : ∀ j : Fin N, j.val<J →
      |data j-stripCenterlineTaylor N Γ s j|≤stripCenterlineMesh N H w c j) :
    ∃ e : ℝ → ℝ, ContDiffAt ℝ T e 0 ∧ e 0=0 ∧
      JetLE T e 0 ((J.factorial : ℝ)*c) ∧
      ∀ b≤J, iteratedDeriv b (taylor N (gaussRoundedRaw data)) 0 =
        iteratedDeriv b (fun z => centeredGaussCenterline Γ s z+w*e (z/H)) 0 := by
  apply gauss_rounding_displacement hJN hJT hw hH hc (centeredGaussCenterline Γ s)
    (centeredGaussCenterline_smooth hΓ) (by simp [centeredGaussCenterline]) data
  intro j hj
  rw [centeredGaussCenterline_derivative _ _ (by omega)]
  exact h j hj

end PaperI.GaussWidths
