import VSampled

/-! II1106–1152. Ratios of coarse scales on one key are at most four.
In the last row the first active index belongs to the product uw. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.VChart.Tag

def scale (r : Row) (H V W : ℝ) : Fin 3 → ℝ :=
  ![r.sx H V W,r.sy H W,r.sz H W]

theorem twice {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (he : index x = index y) : x ≤ 2*y := by
  have h := (index_bounds hx).2
  change DChart.index x = DChart.index y at he
  rw [he,pow_succ,mul_comm] at h
  exact h.le.trans (mul_le_mul_of_nonneg_left (index_bounds hy).1 (by norm_num))

theorem active_scale (r : Row) {H V W V' W' : ℝ}
    (hH : 1 ≤ H) (hV : 1 ≤ V) (hW : 1 ≤ W) (hV' : 1 ≤ V') (hW' : 1 ≤ W')
    (h1 : first r V = first r V') (h2 : second r W = second r W') :
    ∀ j, scale r H V W j ≤ 4 * scale r H V' W' j := by
  have hh := zero_le_one.trans hH
  have hw := zero_le_one.trans hW
  have hv' := zero_le_one.trans hV'
  have hw' := zero_le_one.trans hW'
  have h1' (h : index V = index V') : H*V ≤ 4*(H*V') := by
    linarith only [mul_le_mul_of_nonneg_left (twice hV hV' h) hh,show 0 ≤ H*V' by positivity]
  have h2' (h : index W = index W') : H*W ≤ 4*(H*W') ∧ H^2*W ≤ 4*(H^2*W') ∧ W ≤ 4*W' := by
    have ht := twice hW hW' h
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left ht hh,show 0 ≤ H*W' by positivity],
      by linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg H),show 0 ≤ H^2*W' by positivity],
      by linarith only [ht,hw']⟩
  have h12 (h : index V = index V') (k : index W = index W') :
      H*V*W ≤ 4*(H*V'*W') := by
    calc
      _ ≤ H*(2*V')*(2*W') :=
        mul_le_mul (mul_le_mul_of_nonneg_left (twice hV hV' h) hh)
          (twice hW hW' k) hw (by positivity)
      _ = _ := by ring
  have h00 : (1:ℝ) ≤ 4*1 := by norm_num
  have h01 : H ≤ 4*H := by linarith
  have h02 : H^2 ≤ 4*H^2 := by linarith [sq_nonneg H]
  intro j
  cases r <;> norm_num [first,second,Row.a,Row.b] at h1 h2 <;>
    fin_cases j <;>
    first | exact h00 | exact h01 | exact h02 | exact h1' h1 | exact (h2' h2).1
          | exact (h2' h2).2.1 | exact (h2' h2).2.2 | exact h12 h1 h2

private theorem scale_pos (r : Row) {H V W : ℝ} (hH : 1 ≤ H) (hV : 1 ≤ V) (hW : 1 ≤ W) :
    ∀ j, 0 < scale r H V W j := by
  obtain ⟨hx,hy,hz,_⟩ := r.scale_pos (zero_lt_one.trans_le hH)
    (zero_lt_one.trans_le hV) (zero_lt_one.trans_le hW)
  intro j
  fin_cases j
  · exact hx
  · exact hy
  · exact hz

private theorem ratio_bound {P x y : ℝ} (hP : 2 ≤ P) (hx : 0 < x) (hy : 0 < y)
    (h₁ : x ≤ 4*y) (h₂ : y ≤ 4*x) : TwoSidedPowerBound P 2 (x/y) := by
  have hp : (4:ℝ) ≤ P^(2:ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  refine ⟨by positivity,?_,?_⟩
  · rw [abs_of_pos (by positivity)]
    exact ((div_le_iff₀ hy).mpr h₁).trans hp
  · rw [inv_div,abs_of_pos (by positivity)]
    exact ((div_le_iff₀ hx).mpr h₂).trans hp

private theorem diag_mul (s t : Fin 3 → ℝ) (x : Gp) :
    diagonalState s (diagonalState t x) = diagonalState (fun j => s j * t j) x := by
  funext i
  fin_cases i <;> simp [diagonalState,div_eq_mul_inv] <;> ring

theorem retarget (r : Row) {K : ℕ} {P A H V W V' W' : ℝ} {p : Fin r.cert.m → Gp}
    (hP : 2 ≤ P) (hH : 1 ≤ H) (hV : 1 ≤ V) (hW : 1 ≤ W) (hV' : 1 ≤ V') (hW' : 1 ≤ W')
    (h1 : first r V = first r V') (h2 : second r W = second r W')
    (hn : Normal r K P A H V W p) :
    Normal r K P (A+2) H V' W' p := by
  obtain ⟨s,h,hs,hh,he⟩ := hn
  let x := scale r H V W
  let y := scale r H V' W'
  have hx : ∀ j, 0 < x j := scale_pos r hH hV hW
  have hy : ∀ j, 0 < y j := scale_pos r hH hV' hW'
  have hr (j) : TwoSidedPowerBound P 2 (x j / y j) := ratio_bound hP (hx j) (hy j)
    (active_scale r hH hV hW hV' hW' h1 h2 j)
    (active_scale r hH hV' hW' hV hW h1.symm h2.symm j)
  let t := fun j => s j * (x j / y j)
  have ht : ∀ j, TwoSidedPowerBound P (A+2) (t j) :=
    fun j => (hs j).mul (by linarith) (hr j)
  have heq : (fun j => y j * t j) = (fun j => x j * s j) := by
    funext j
    change y j * (s j * (x j / y j)) = x j * s j
    rw [mul_left_comm,mul_div_cancel₀ _ (hy j).ne',mul_comm]
  refine ⟨t,h,ht,hh,?_⟩
  change LinearAgreement r.cert p (fun i => diagonalState y (diagonalState t (h i)))
  change LinearAgreement r.cert p (fun i => diagonalState x (diagonalState s (h i))) at he
  simp only [diag_mul,heq] at he ⊢
  exact he

#print axioms twice
#print axioms active_scale
#print axioms retarget
#print axioms diag_mul
#print axioms ratio_bound
#print axioms scale_pos
end PaperII.VChart.Tag
