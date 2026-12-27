import AYSlices

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis)
open scoped Classical
namespace PaperII.YChart

variable {A R S D E F : ℝ}

theorem mesh_d (hA : 1 ≤ A) (hR : 1 ≤ R) (hS : 1 ≤ S) (_hD : 1 ≤ D)
    (hE : 1 ≤ E) (hF : 1 ≤ F) (har : A ≤ R) (hrs : R ≤ S) (hde : D ≤ E) (q : ℝ) :
    ∃ N : Finset Gp, (N.card : ℝ) ≤ 3888 * (A*R*S*E*F) ∧
      (∀ g ∈ N, g 3 = q) ∧ ∀ x, Rect A R S D E F x → x 3 = q → Near N x := by
  obtain ⟨Sa,na,ra⟩ := axis (M:=A) (by positivity) one_pos (by linarith)
  obtain ⟨Sb,nb,rb⟩ := axis (M:=2*R) (by positivity) one_pos (by linarith)
  obtain ⟨Sc,nc,rc⟩ := axis (M:=4*S) (by positivity) one_pos (by linarith)
  obtain ⟨Se,ne,re⟩ := axis (M:=2*E) (by positivity) one_pos (by linarith)
  obtain ⟨Sf,nf,rf⟩ := axis (M:=F) (by positivity) one_pos (by linarith)
  let g : ℝ × ℝ × ℝ × ℝ × ℝ → Gp := fun z => ![z.1,z.2.1,z.2.2.1,q,z.2.2.2.1,z.2.2.2.2]
  refine ⟨(Sa ×ˢ Sb ×ˢ Sc ×ˢ Se ×ˢ Sf).image g,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simp only [Finset.card_product,Nat.cast_mul]
    refine (mul_le_mul na (mul_le_mul nb (mul_le_mul nc (mul_le_mul ne nf (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    ring
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    rfl
  rintro x hx rfl
  obtain ⟨a,b,c,d,e,f⟩ := hx
  obtain ⟨a',ha',da,ma⟩ := ra _ a
  have dd : |x 3-x 3| ≤ 1 := by simp
  obtain ⟨f',hf',df,_⟩ := rf _ f
  obtain ⟨b',hb',db,mb⟩ := rb _ (correction b ma dd har)
  obtain ⟨e',he',de,_⟩ := re _ (correction e d df hde)
  obtain ⟨c',hc',dc,_⟩ := rc _ (round_last (x:=x) ⟨a,b,c,d,e,f⟩ har hrs ma mb df de)
  refine rounded (a:=a') (b:=b') (c:=c') (d:=x 3) (e:=e') (f:=f')
    _ ?_ da db dc dd de df
  change g (a',b',c',e',f') ∈ _
  exact Finset.mem_image_of_mem g (by
    simp only [Finset.mem_product]; exact ⟨ha',hb',hc',he',hf'⟩)

#print axioms mesh_d
end PaperII.YChart

