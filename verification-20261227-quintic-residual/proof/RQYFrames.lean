import RQYSSlope
import RQAUnion
import RQACentralSlice

/-! I1611–1614. Both the based triangular path and the corresponding
relative path in the original frame obey the same six widths. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.RYChart

structure Inside (H U V W L : ℝ) (x : Gp) : Prop where
  a : |x 0| ≤ L*U
  b : |x 1| ≤ L*(H+U*V)
  c : |x 2| ≤ L*(H*(U+W)+U*V*W)
  d : |x 3| ≤ L*V
  e : |x 4| ≤ L*(H+V*W)
  f : |x 5| ≤ L*W

variable {H U V W B : ℝ}

theorem physical_box {g : ℝ → Gp} {a b d f : ℝ → ℝ} {y : ℝ}
    (hz : g 0 = 0) (hg : System g a b d f y) (hB : 1 ≤ B) (hH : 1 ≤ H)
    (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W) (hy : |y| ≤ H)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |a t| ≤ 2*U ∧ |b t| ≤ 2*B*H ∧ |d t| ≤ 2*V ∧ |f t| ≤ 2*W)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 4) :
    Inside H U V W (512*B) (g t) := by
  have u := zero_lt_one.trans_le hu
  have v := zero_lt_one.trans_le hv
  have w := zero_lt_one.trans_le hw
  have h := zero_lt_one.trans_le hH
  have hA := rate_bound_zero hz hg 0 (R:=2*U) (by positivity) (fun s hs => (hb s hs).1)
  have hD := rate_bound_zero hz hg 3 (R:=2*V) (by positivity) (fun s hs => (hb s hs).2.2.1)
  have hF := rate_bound_zero hz hg 5 (R:=2*W) (by positivity) (fun s hs => (hb s hs).2.2.2)
  have hX := rate_bound_zero hz hg 1 (R:=2*B*H+4*(2*U)*(2*V)) (by positivity) (by
    intro s hs
    change |b s+g s 0*d s| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hb s hs).2.1 (mul_le_mul (hA s hs)
      (hb s hs).2.2.1 (abs_nonneg _) (by positivity)))
  have hY := rate_bound_zero hz hg 4 (R:=H+4*(2*V)*(2*W)) (by positivity) (by
    intro s hs
    change |y+g s 3*f s| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add hy (mul_le_mul (hD s hs)
      (hb s hs).2.2.2 (abs_nonneg _) (by positivity)))
  have hZ := rate_bound_zero hz hg 2
    (R:=4*(2*U)*H+4*(2*B*H+4*(2*U)*(2*V))*(2*W)) (by positivity) (by
    intro s hs
    change |g s 0*y+g s 1*f s| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (hA s hs) hy (abs_nonneg _) (by positivity))
      (mul_le_mul (hX s hs) (hb s hs).2.2.2 (abs_nonneg _) (by positivity)))
  have small {Z : ℝ} (hZ : 0 < Z) : 4*(2*Z) ≤ 512*B*Z := by
    linarith only [mul_le_mul_of_nonneg_right hB hZ.le,hZ]
  refine ⟨(hA t ht).trans (small u),(hX t ht).trans ?_,(hZ t ht).trans ?_,
    (hD t ht).trans (small v),(hY t ht).trans ?_,(hF t ht).trans (small w)⟩
  · linarith only [mul_le_mul_of_nonneg_right hB (mul_nonneg u.le v.le),
      mul_pos u v,show 0 < B*H by positivity]
  · linarith only [mul_le_mul_of_nonneg_right hB (show 0 ≤ H*U by positivity),
      mul_le_mul_of_nonneg_right hB (show 0 ≤ U*V*W by positivity),
      show 0 < B*H*W by positivity,mul_pos h u]
  · linarith only [mul_le_mul_of_nonneg_right hB h.le,
      mul_le_mul_of_nonneg_right hB (mul_nonneg v.le w.le),h,mul_pos v w]

theorem original_box {g z l x : Gp} {τ₀ τ : ℝ}
    (hB : 1 ≤ B) (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hg : Inside H U V W B g) (h₀ : |τ₀| ≤ B) (hτ : |τ| ≤ B)
    (hl : l = move z τ₀)
    (hx : x = originalUpperAffineComp (originalUpperAffineComp l g) (shearFrame (-τ))) :
    Inside H U V W (4*B^2) (originalUpperRelativeFrame z x) := by
  have u := zero_lt_one.trans_le hu
  have v := zero_lt_one.trans_le hv
  have w := zero_lt_one.trans_le hw
  have h := zero_lt_one.trans_le hH
  have hB' : B ≤ B^2 := by nlinarith
  have hB'' : B ≤ 4*B^2 := by linarith
  have extra {c d R S : ℝ} (hs : 0 ≤ S) (hsr : S ≤ R) (hc : |c| ≤ B*R) (hd : |d| ≤ B*S) :
      |c+τ₀*d| ≤ 4*B^2*R := by
    have hR := hs.trans hsr
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hp := mul_le_mul h₀ hd (abs_nonneg d) (by positivity)
    linarith only [hp,hc,mul_le_mul_of_nonneg_left hsr (sq_nonneg B),
      mul_le_mul_of_nonneg_right hB' hR,mul_nonneg (sq_nonneg B) hR]
  rw [original_eq hl hx]
  refine ⟨?_,extra v.le ?_ hg.b hg.d,extra (by positivity) ?_ hg.c hg.e,
    hg.d.trans (mul_le_mul_of_nonneg_right hB'' v.le),
    hg.e.trans (mul_le_mul_of_nonneg_right hB'' (by positivity)),
    hg.f.trans (mul_le_mul_of_nonneg_right hB'' w.le)⟩
  · exact (abs_sub (g 0+τ₀) τ).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add hg.a h₀)) hτ).trans (by
        linarith only [mul_le_mul_of_nonneg_right hB' u.le,
          mul_le_mul_of_nonneg_left hu (show 0 ≤ B by positivity),hB]))
  · linarith only [mul_le_mul_of_nonneg_right hu v.le,h]
  · linarith only [mul_le_mul_of_nonneg_right hu h.le,
      mul_le_mul_of_nonneg_right hu (mul_nonneg v.le w.le),mul_pos h w]

#print axioms physical_box
#print axioms original_box
end PaperII.RYChart
end

/-! Real widths already include any fixed conditioning factors.
The second shear and middle translation require coupled rounding. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis)
open scoped Classical
namespace PaperII.RYChart

variable {A R S D E F : ℝ}

def Rect (A R S D E F : ℝ) (x : Gp) :=
  |x 0| ≤ A ∧ |x 1| ≤ R ∧ |x 2| ≤ S ∧ |x 3| ≤ D ∧ |x 4| ≤ E ∧ |x 5| ≤ F

theorem correction {s t u r a : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ a) (hu : |u| ≤ 1) (ha : a ≤ r) :
    |s-t*u| ≤ 2*r := by
  have h : |t*u| ≤ r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (ht.trans ha)
  exact (abs_sub _ _).trans (by linarith only [hs,h])

theorem fine_error {u t r : ℝ} (hr : 1 ≤ r) (ht : |t| ≤ r) (hu : |u| ≤ r⁻¹) :
    |u| ≤ 1 ∧ |-(t*u)| ≤ 1 := by
  have h : 0 < r := by linarith
  rw [abs_neg,abs_mul]
  exact ⟨hu.trans (inv_le_one_of_one_le₀ hr),
    (mul_le_mul ht hu (abs_nonneg _) h.le).trans_eq (mul_inv_cancel₀ h.ne')⟩

theorem round_last {x : Gp} {a b d e f : ℝ}
    (h : Rect A R S D E F x)
    (har : A ≤ R) (hrs : R ≤ S)
    (ma : |a| ≤ A) (mb : |b| ≤ 2*R)
    (df : |x 5-f| ≤ 1) (de : |x 4-d*(x 5-f)-e| ≤ 1) :
    |x 2-a*(x 4-d*(x 5-f)-e)-b*(x 5-f)| ≤ 4*S := by
  have hraw := correction h.2.2.1 ma de (har.trans hrs)
  simpa only [show (4:ℝ) = 2*2 by norm_num, mul_assoc] using
    correction hraw mb df (mul_le_mul_of_nonneg_left hrs (by norm_num : (0:ℝ) ≤ 2))

theorem rounded {x : Gp} {a b c d e f : ℝ} (N : Finset Gp)
    (hn : ![a,b,c,d,e,f] ∈ N)
    (da : |x 0-a| ≤ 1) (db : |x 1-a*(x 3-d)-b| ≤ 1)
    (dc : |x 2-a*(x 4-d*(x 5-f)-e)-b*(x 5-f)-c| ≤ 1)
    (dd : |x 3-d| ≤ 1) (de : |x 4-d*(x 5-f)-e| ≤ 1) (df : |x 5-f| ≤ 1) :
    Near N x := by
  refine ⟨_,hn,![x 0-a,x 1-a*(x 3-d)-b,x 2-a*(x 4-d*(x 5-f)-e)-b*(x 5-f)-c,
    x 3-d,x 4-d*(x 5-f)-e,x 5-f],?_,?_⟩
  · funext i
    fin_cases i <;> simp [originalUpperAffineComp]; ring
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i <;> simp [da,db,dc,dd,de,df]

#print axioms correction
#print axioms fine_error
#print axioms round_last
#print axioms rounded
end PaperII.RYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis)
open scoped Classical
namespace PaperII.RYChart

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
end PaperII.RYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis)
open scoped Classical
namespace PaperII.RYChart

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
end PaperII.RYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis)
open scoped Classical
namespace PaperII.RYChart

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
end PaperII.RYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RAChart.Central
open scoped Classical ENNReal
namespace PaperII.RYChart

def cutAxis : Regime → Fin 6
  | .mixed => 4
  | .linear | .chain => 3
  | .swapMixed | .swapCubic => 1

def Frames (m : ℕ) (P K β C G H U V W B : ℝ) (j : Fin 6) (Y : Set (CoefficientSpace 5)) :=
  ∃ levels : Fin m → ℝ, ∀ J ∈ Y, ∃ h : Tuple m,
    Window K J h ∧ Alternative 5 P (G/C) β h ∧ ‖h 0‖ ≤ B ∧
      ∀ i, Inside H U V W B (h i.succ) ∧ |h i.succ j - levels i| ≤ 1

def fullCost (H U V W : ℝ) : Regime → ℝ
  | .mixed => U*(H+U*V)*(H*(U+W)+U*V*W)*V*W*V
  | .linear | .chain => U*(H+U*V)*(H*(U+W)+U*V*W)*(H+V*W)*W
  | .swapMixed | .swapCubic => U*(H*(U+W)+U*V*W)*V*(H+V*W)*W*U

def Approx (S : Finset Gp) (x : Gp) :=
  ∃ g ∈ S, ∃ u : Gp, x = originalUpperAffineComp g u ∧ ‖u‖ ≤ 4

end PaperII.RYChart
end
