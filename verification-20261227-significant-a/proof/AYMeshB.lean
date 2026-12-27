import AYSlices

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis)
open scoped Classical
namespace PaperII.YChart

variable {A R S D E F : ℝ}

theorem mesh_b (hA : 1 ≤ A) (hR : 1 ≤ R) (hS : 1 ≤ S) (hD : 1 ≤ D)
    (hE : 1 ≤ E) (hF : 1 ≤ F) (har : A ≤ R) (hrs : R ≤ S) (hde : D ≤ E) (q : ℝ) :
    ∃ N : Finset Gp, (N.card : ℝ) ≤ 1944 * (A*S*D*E*F*A) ∧
      (∀ g ∈ N, g 1 = q) ∧ ∀ x, Rect A R S D E F x → x 1 = q → Near N x := by
  obtain ⟨Sa,na,ra⟩ := axis (M:=A) (by positivity) one_pos (by linarith)
  obtain ⟨Sc,nc,rc⟩ := axis (M:=4*S) (by positivity) one_pos (by linarith)
  obtain ⟨Sd,nd,rd⟩ := axis (M:=D) (by positivity) (inv_pos.mpr (by positivity : 0 < A)) ((inv_le_one_of_one_le₀ hA).trans hD)
  obtain ⟨Se,ne,re⟩ := axis (M:=2*E) (by positivity) one_pos (by linarith)
  obtain ⟨Sf,nf,rf⟩ := axis (M:=F) (by positivity) one_pos (by linarith)
  let g : ℝ × ℝ × ℝ × ℝ × ℝ → Gp := fun z => ![z.1,q,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
  refine ⟨(Sa ×ˢ Sc ×ˢ Sd ×ˢ Se ×ˢ Sf).image g,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simp only [Finset.card_product,Nat.cast_mul]
    refine (mul_le_mul na (mul_le_mul nc (mul_le_mul nd (mul_le_mul ne nf (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    rw [div_inv_eq_mul]
    ring
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    rfl
  rintro x hx rfl
  obtain ⟨a,b,c,d,e,f⟩ := hx
  obtain ⟨a',ha',da,ma⟩ := ra _ a
  obtain ⟨d',hd',dd,md⟩ := rd _ d
  obtain ⟨f',hf',df,_⟩ := rf _ f
  obtain ⟨dd',db'⟩ := fine_error hA ma dd
  have db : |x 1-a'*(x 3-d')-x 1| ≤ 1 := by
    rw [sub_right_comm,sub_self,zero_sub]
    exact db'
  have mb := b.trans (show R ≤ 2*R by linarith)
  obtain ⟨e',he',de,_⟩ := re _ (correction e md df hde)
  obtain ⟨c',hc',dc,_⟩ := rc _ (round_last (x:=x) ⟨a,b,c,d,e,f⟩ har hrs ma mb df de)
  refine rounded (a:=a') (b:=x 1) (c:=c') (d:=d') (e:=e') (f:=f')
    _ ?_ da db dc dd' de df
  change g (a',c',d',e',f') ∈ _
  exact Finset.mem_image_of_mem g (by
    simp only [Finset.mem_product]; exact ⟨ha',hc',hd',he',hf'⟩)

#print axioms mesh_b
end PaperII.YChart

