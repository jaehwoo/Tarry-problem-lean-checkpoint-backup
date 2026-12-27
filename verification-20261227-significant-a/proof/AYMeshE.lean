import AYSlices

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis)
open scoped Classical
namespace PaperII.YChart

variable {A R S D E F : ℝ}

theorem mesh_e (hA : 1 ≤ A) (hR : 1 ≤ R) (hS : 1 ≤ S) (hD : 1 ≤ D)
    (_hE : 1 ≤ E) (hF : 1 ≤ F) (har : A ≤ R) (hrs : R ≤ S) (q : ℝ) :
    ∃ N : Finset Gp, (N.card : ℝ) ≤ 1944 * (A*R*S*D*F*D) ∧
      (∀ g ∈ N, g 4 = q) ∧ ∀ x, Rect A R S D E F x → x 4 = q → Near N x := by
  obtain ⟨Sa,na,ra⟩ := axis (M:=A) (by positivity) one_pos (by linarith)
  obtain ⟨Sb,nb,rb⟩ := axis (M:=2*R) (by positivity) one_pos (by linarith)
  obtain ⟨Sc,nc,rc⟩ := axis (M:=4*S) (by positivity) one_pos (by linarith)
  obtain ⟨Sd,nd,rd⟩ := axis (M:=D) (by positivity) one_pos (by linarith)
  obtain ⟨Sf,nf,rf⟩ := axis (M:=F) (by positivity) (inv_pos.mpr (by positivity : 0 < D)) ((inv_le_one_of_one_le₀ hD).trans hF)
  let g : ℝ × ℝ × ℝ × ℝ × ℝ → Gp := fun z => ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,q,z.2.2.2.2]
  refine ⟨(Sa ×ˢ Sb ×ˢ Sc ×ˢ Sd ×ˢ Sf).image g,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simp only [Finset.card_product,Nat.cast_mul]
    refine (mul_le_mul na (mul_le_mul nb (mul_le_mul nc (mul_le_mul nd nf (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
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
  obtain ⟨b',hb',db,mb⟩ := rb _ (correction b ma dd har)
  obtain ⟨df',de'⟩ := fine_error hD md df
  have de : |x 4-d'*(x 5-f')-x 4| ≤ 1 := by
    rw [sub_right_comm,sub_self,zero_sub]
    exact de'
  obtain ⟨c',hc',dc,_⟩ := rc _ (round_last (x:=x) ⟨a,b,c,d,e,f⟩ har hrs ma mb df' de)
  refine rounded (a:=a') (b:=b') (c:=c') (d:=d') (e:=x 4) (f:=f')
    _ ?_ da db dc dd de df'
  change g (a',b',c',d',f') ∈ _
  exact Finset.mem_image_of_mem g (by
    simp only [Finset.mem_product]; exact ⟨ha',hb',hc',hd',hf'⟩)

#print axioms mesh_e
end PaperII.YChart

