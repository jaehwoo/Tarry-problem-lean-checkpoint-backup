import ATube

/-! Round d and f first. The roundoff in f changes the desired e,
and both translation errors subsequently enter the target for c. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

variable {H U W M C : ℝ}

theorem fixed_a_mesh (hH : 1 ≤ H) (hu : 1 ≤ U) (hw : 1 ≤ W)
    (hm : U*W ≤ M) (hc : 1 ≤ C) (q : ℝ) :
    ∃ S : Finset Gp, (S.card : ℝ) ≤ 3888*C^5 * (H^2*U^2*W*M^2) ∧
      (∀ g ∈ S, g 0 = q) ∧ ∀ x, Tube H U W M C x → x 0 = q → Near S x := by
  have hm1 := (one_le_mul_of_one_le_of_one_le hu hw).trans hm
  have hb := one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le hH hu)
  have ht := one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le hH hm1)
  have hd := one_le_mul_of_one_le_of_one_le hc hu
  have he := one_le_mul_of_one_le_of_one_le hc hm1
  have hf := one_le_mul_of_one_le_of_one_le hc hw
  obtain ⟨Sb,nB,rb⟩ := axis (M:=2*(C*(H*U))) (by positivity) one_pos (by linarith)
  obtain ⟨Sc,nC,rc⟩ := axis (M:=4*(C*(H*M))) (by positivity) one_pos (by linarith)
  obtain ⟨Sd,nD,rd⟩ := axis (zero_le_one.trans hd) one_pos hd
  obtain ⟨Se,nE,re⟩ := axis (M:=2*(C*M)) (by positivity) one_pos (by linarith)
  obtain ⟨Sf,nF,rf⟩ := axis (zero_le_one.trans hf) one_pos hf
  let g : ℝ × ℝ × ℝ × ℝ × ℝ → Gp := fun z => ![q,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
  refine ⟨(Sb ×ˢ Sc ×ˢ Sd ×ˢ Se ×ˢ Sf).image g,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simp only [Finset.card_product,Nat.cast_mul]
    refine (mul_le_mul nB (mul_le_mul nC (mul_le_mul nD
      (mul_le_mul nE nF (by positivity) (by positivity)) (by positivity) (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    ring
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    rfl
  rintro x ⟨a,b,c,d,e,f⟩ rfl
  obtain ⟨d',hd',dd,md⟩ := rd _ d
  obtain ⟨f',hf',df,_⟩ := rf _ f
  have hau : C*H ≤ C*(H*U) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hu) (by positivity)
  have hum : U ≤ M := (le_mul_of_one_le_right (by positivity) hw).trans hm
  have he' : C*U ≤ C*M := mul_le_mul_of_nonneg_left hum (by positivity)
  have corr {s t u R A : ℝ} (hs : |s| ≤ R) (ht : |t| ≤ A) (hu : |u| ≤ 1) (ha : A ≤ R) :
      |s-t*u| ≤ 2*R := by
    have h : |t*u| ≤ R := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (ht.trans ha)
    exact (abs_sub _ _).trans (by linarith only [hs,h])
  obtain ⟨e',he'',de,_⟩ := re _ (corr e md df he')
  obtain ⟨b',hb',db,mb⟩ := rb _ (corr b a dd hau)
  have hbm : C*(H*U) ≤ C*(H*M) := by gcongr
  have hraw := corr c a de (hau.trans hbm)
  obtain ⟨c',hc',dc,_⟩ := rc _ (show |x 2-x 0*(x 4-d'*(x 5-f')-e')-b'*(x 5-f')| ≤ 4*(C*(H*M)) by
    simpa only [show (4:ℝ) = 2*2 by norm_num, mul_assoc] using
      corr hraw mb df (mul_le_mul_of_nonneg_left hbm (by norm_num : (0:ℝ) ≤ 2)))
  refine ⟨g (b',c',d',e',f'), Finset.mem_image_of_mem g (by
    simp only [Finset.mem_product]; exact ⟨hb',hc',hd',he'',hf'⟩),
    ![0,x 1-x 0*(x 3-d')-b',x 2-x 0*(x 4-d'*(x 5-f')-e')-b'*(x 5-f')-c',
      x 3-d',x 4-d'*(x 5-f')-e',x 5-f'],?_,?_⟩
  · funext i
    fin_cases i <;> simp [g,originalUpperAffineComp]; ring
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i <;> simp [db,dc,dd,de,df]

#print axioms fixed_a_mesh
end PaperII.AChart
