import VStability

/-! II1106–1152. A scalar dilation multiplies all translations by the same
scalar but leaves each linear part unchanged. Total degree gives
zero total exponent on the two selected L minors. Pass to scalar zero. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.VChart

theorem character (c : Cert) {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : Fin c.m → Gp) :
    (minorMatrix c (fun t => diagonalState ![x,y,z] (h t))).det =
        c.factor x y z * (minorMatrix c h).det := by
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  rw [minorMatrix_diagonal_det c h _ hs]
  have hq (i : Fin 3) :
      (![x,y,z] : Fin 3 → ℝ) i ^ ((70:ℤ) - (exponents c i : ℤ)) =
        (![x,y,z] : Fin 3 → ℝ) i ^ (70:ℕ) / (![x,y,z] : Fin 3 → ℝ) i ^ exponents c i :=
    zpow_natCast_sub_natCast₀ (hs i) 70 (exponents c i)
  simp only [hq,Fin.prod_univ_three,div_mul_div_comm]
  rfl

def shrink (g : Gp) (a : ℝ) : Gp :=
  ![g 0,g 1,a*g 2,g 3,a*g 4,a*g 5]

theorem shrink_eq (g : Gp) {a : ℝ} (ha : a ≠ 0) :
    shrink g a = diagonalState ![a,a,a] g := by
  simp [diagonalState,shrink,ha]

theorem continuous_shrink (g : Gp) : Continuous (shrink g) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [shrink] <;> fun_prop

private theorem value_zero {f : ℝ → ℝ} {b : ℝ}
    (hf : Continuous f) (he : ({(0:ℝ)}ᶜ : Set ℝ) ⊆ {x | f x = b}) : f 0 = b := by
  have hc : IsClosed {x | f x = b} := isClosed_eq hf continuous_const
  exact closure_minimal he hc ((dense_compl_singleton (0:ℝ)) 0)

private theorem collapse {n : ℕ} (F : (Fin n → Gp) → ℝ) (hc : Continuous F)
    (h : Fin n → Gp) (he : ∀ a : ℝ, a ≠ 0 → F (fun t => shrink (h t) a) = F h) :
    F (fun t => shrink (h t) 0) = F h := by
  have hg : Continuous (fun a : ℝ => fun t => shrink (h t) a) :=
    continuous_pi fun t => continuous_shrink (h t)
  exact value_zero (hc.comp hg) (b := F h) (fun a ha => he a ha)

attribute [local irreducible] minorMatrix literalRows inputEquiv inputIndex
theorem linear_translation_zero {c : Cert} (hc : c = .L4 ∨ c = .L5)
    (h : Fin c.m → Gp) :
    (minorMatrix c (fun t => shrink (h t) 0)).det = (minorMatrix c h).det := by
  refine collapse (n:=sampleCount c) (fun g => (minorMatrix c g).det)
    (continuous_minorDet c) h ?_
  intro a hn
  have hm : c.factor a a a = 1 := by
    rcases hc with rfl|rfl <;> simp only [Cert.factor,Cert.rx,Cert.ry,Cert.rz] <;>
      rw [div_eq_iff (by simp [hn])] <;> ring
  simp only [shrink_eq _ hn,character c hn hn hn h,hm,one_mul]

theorem linear_translation {c : Cert} (hc : c = .L4 ∨ c = .L5)
    (h h' : Fin c.m → Gp) (hl : ∀ i, h i 0 = h' i 0 ∧ h i 1 = h' i 1 ∧ h i 3 = h' i 3) :
    (minorMatrix c h).det = (minorMatrix c h').det := by
  have he : (fun t => shrink (h t) 0) = fun t => shrink (h' t) 0 := by
    funext i
    obtain ⟨h0,h1,h3⟩ := hl i
    simp [shrink,h0,h1,h3]
  rw [← linear_translation_zero hc h,he,linear_translation_zero hc h']

#print axioms character
#print axioms linear_translation
#print axioms linear_translation_zero
#print axioms collapse
#print axioms value_zero
#print axioms continuous_shrink
#print axioms shrink_eq
end PaperII.VChart
