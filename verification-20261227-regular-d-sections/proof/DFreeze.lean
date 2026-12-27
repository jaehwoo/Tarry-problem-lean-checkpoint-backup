import DRateNodes

/-! II837 and II845. The six scalar inequalities use physical,
possibly signed reference scales. The first coordinate block is
projected out for P, and only L forgets the translations. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

def RawClose (c : Cert) (ε : ℝ) (s : Fin 3 → ℝ) (v : Gp) : Prop :=
  let z := active c v
  |z 0*s 1 - shearRate c*s 0| ≤ ε*|s 0| ∧
  |z 1*s 2| ≤ ε*|s 0| ∧
  |z 3*s 2 - s 1| ≤ ε*|s 1| ∧
  (c ≠ .L4 → c ≠ .L5 → |z 2 - axisRate c*s 0| ≤ ε*|s 0| ∧
    |z 4| ≤ ε*|s 1| ∧ |z 5 - endRate c*s 2| ≤ ε*|s 2|)

private theorem diag_product (a b : Fin 3 → ℝ) (v : Gp) :
    diagonalState a (diagonalState b v) = diagonalState (fun i => a i * b i) v := by
  funext j
  fin_cases j <;> simp [diagonalState,div_eq_mul_inv] <;> ring

theorem scaled_freeze (r : Row) {H V W : ℝ} (s : Fin 3 → ℝ) (v : Gp)
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) :
    scaled r H V W (fun i => s i / coarse r H V W i) v =
      diagonalState (fun i => (s i)⁻¹) (active r.cert v) := by
  rw [scaled,diag_product]
  have eq : (fun i => (s i / coarse r H V W i)⁻¹ * (coarse r H V W i)⁻¹) =
      (fun i => (s i)⁻¹) := by
    funext i
    rw [← mul_inv,div_mul_cancel₀ _ (coarse_ne r hH hV hW i)]
  rw [eq]

private theorem freeze_error {x y s ε : ℝ} (hs : s ≠ 0) (h : |x-y*s| ≤ ε*|s|) :
    |s⁻¹*x-y| ≤ ε := by
  have hq : s⁻¹*x-y = (x-y*s)/s := by
    rw [sub_div,mul_div_cancel_right₀ _ hs,div_eq_mul_inv,mul_comm]
  rw [hq,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hs)).mpr h

private theorem freeze_ratio {x y s u ε : ℝ} (hs : s ≠ 0)
    (h : |x*u-y*s| ≤ ε*|s|) :
    |s⁻¹/u⁻¹*x-y| ≤ ε := by
  rw [div_inv_eq_mul,mul_assoc,mul_comm u]
  exact freeze_error hs h

theorem RawClose.bound {c : Cert} {s : Fin 3 → ℝ} {v : Gp} {ε : ℝ}
    (hr : RawClose c ε s v) (hs : ∀ i, s i ≠ 0) (j : Fin 6) (hj : keep c j) :
    |diagonalState (fun i => (s i)⁻¹) (active c v) j - rates c j| ≤ ε := by
  obtain ⟨ha,hb,hd,htr⟩ := hr
  let z := active c v
  fin_cases j
  · exact freeze_ratio (hs 0) ha
  · change |(s 0)⁻¹/(s 2)⁻¹*z 1-0| ≤ ε
    exact freeze_ratio (hs 0) (by simpa only [zero_mul,sub_zero] using hb)
  · have h : c ≠ .L4 ∧ c ≠ .L5 := by simpa [keep] using hj
    exact freeze_error (hs 0) (htr h.1 h.2).1
  · change |(s 1)⁻¹/(s 2)⁻¹*z 3-1| ≤ ε
    exact freeze_ratio (hs 1) (by simpa only [one_mul] using hd)
  · have h : c ≠ .L4 ∧ c ≠ .L5 := by simpa [keep] using hj
    change |(s 1)⁻¹*z 4-0| ≤ ε
    exact freeze_error (hs 1) (by simpa only [zero_mul,sub_zero] using (htr h.1 h.2).2.1)
  · have h : c ≠ .L4 ∧ c ≠ .L5 := by simpa [keep] using hj
    exact freeze_error (hs 2) (htr h.1 h.2).2.2

theorem freeze_close {r : Row} {K : ℕ} {P A H V W ε : ℝ} {s : Fin 3 → ℝ} {v : ℝ → Gp}
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W)
    (hs : ∀ i, TwoSidedPowerBound P A (s i / coarse r H V W i))
    (he : 0 ≤ ε) (he1 : ε ≤ 1) (heK : 2000*ε ≤ P^(-(K:ℝ)))
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 4, RawClose r.cert ε s (v t)) :
    RateClose r K P A H V W v := by
  refine ⟨fun i => s i / coarse r H V W i,ε,hs,he,he1,heK,?_⟩
  intro t ht j hj
  rw [scaled_freeze r s (v t) hH hV hW]
  exact (hr t ht).bound (fun i h => (hs i).1 (by rw [h,zero_div])) j hj

#print axioms scaled_freeze
#print axioms RawClose.bound
#print axioms freeze_close
end PaperII.DChart
