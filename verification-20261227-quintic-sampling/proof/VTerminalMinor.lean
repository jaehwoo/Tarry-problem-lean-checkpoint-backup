import VLeftData

/-! II1106–1152. Since the P4 output x-weight equals the input
x-weight, its determinant ignores the entire first coordinate polynomial.
Dilation by (λ,1,1) proves the claim even for separate shears and
translations that grow with the length of the curve. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.VChart

def shrinkX (g : Gp) (a : ℝ) : Gp :=
  ![a*g 0,a*g 1,a*g 2,g 3,g 4,g 5]

private theorem continuous_shrinkX (g : Gp) : Continuous (shrinkX g) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [shrinkX] <;> fun_prop

private theorem contractX {n : ℕ} (F : (Fin n → Gp) → ℝ) (hc : Continuous F)
    (h : Fin n → Gp) (he : ∀ a : ℝ, a ≠ 0 → F (fun t => shrinkX (h t) a) = F h) :
    F (fun t => shrinkX (h t) 0) = F h := by
  have hg : Continuous (fun a : ℝ => fun t => shrinkX (h t) a) :=
    continuous_pi fun t => continuous_shrinkX (h t)
  have hd : IsClosed {a | F (fun t => shrinkX (h t) a) = F h} :=
    isClosed_eq (hc.comp hg) continuous_const
  have sub : ({(0:ℝ)}ᶜ : Set ℝ) ⊆ {a | F (fun t => shrinkX (h t) a) = F h} := fun a ha => he a ha
  exact closure_minimal sub hd ((dense_compl_singleton (0:ℝ)) 0)

attribute [local irreducible] minorMatrix literalRows inputEquiv inputIndex

theorem contract_P4 (h : Fin Cert.P4.m → Gp) :
    (minorMatrix .P4 (fun t => shrinkX (h t) 0)).det = (minorMatrix .P4 h).det := by
  refine contractX (n:=sampleCount .P4) (fun g => (minorMatrix .P4 g).det)
    (continuous_minorDet .P4) h ?_
  intro a ha
  have he (g : Gp) : shrinkX g a = diagonalState ![a,1,1] g := by
    simp [diagonalState,shrinkX]
  have hm : Cert.P4.factor a 1 1 = 1 := by
    simp [Cert.factor,Cert.rx,Cert.ry,Cert.rz,ha]
  simp only [he,character .P4 ha one_ne_zero one_ne_zero h,hm,one_mul]

theorem compatible_det {c : Cert} {p q : Fin c.m → Gp} (h : Compatible c p q) :
    (minorMatrix c p).det = (minorMatrix c q).det := by
  rcases h with rfl | ⟨rfl,h⟩
  · rfl
  have he : (fun t => shrinkX (p t) 0) = fun t => shrinkX (q t) 0 := by
    funext i
    obtain ⟨h3,h4,h5⟩ := h i
    simp [shrinkX,h3,h4,h5]
  rw [← contract_P4 p,he,contract_P4 q]

#print axioms contract_P4
#print axioms compatible_det
#print axioms contractX
#print axioms continuous_shrinkX
end PaperII.VChart
