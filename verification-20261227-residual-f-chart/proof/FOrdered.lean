import FSlice

/-! I1572–1582 and II912,922,938,942. The successive ratios of an
ordered dilation may be smaller than one by a bounded factor. Enlarge
those ratios before absorbing the common left comparison. -/
noncomputable section
open PaperI PaperI.OriginalNets
open scoped Classical
namespace PaperII.FChart

variable {X Y Z A D F B C L R q H U r v : ℝ} {x y E : Gp}

def orderedWidth (X Y Z : ℝ) : Gp := ![X/Y,X/Z,X,Y/Z,Y,Z]

def OrderedBox (X Y Z B q : ℝ) (x : Gp) : Prop :=
  (∀ i, |x i| ≤ B * orderedWidth X Y Z i) ∧ x 5 = q

def ChainBox (A D F C : ℝ) (x : Gp) : Prop :=
  |x 0| ≤ C*A ∧ |x 1| ≤ C*(A*D) ∧ |x 2| ≤ C*(A*D*F) ∧
    |x 3| ≤ C*D ∧ |x 4| ≤ C*(D*F) ∧ |x 5| ≤ C*F

theorem chain_bounded (ha : 1 ≤ A) (hd : 1 ≤ D) (hf : 1 ≤ F)
    (hx : ‖x‖ ≤ C) : ChainBox A D F C x := by
  have h (i : Fin 6) {t : ℝ} (ht : 1 ≤ t) : |x i| ≤ C*t :=
    ((norm_le_pi_norm x i).trans hx).trans
      (le_mul_of_one_le_right ((norm_nonneg x).trans hx) ht)
  have had := one_le_mul_of_one_le_of_one_le ha hd
  exact ⟨h 0 ha, h 1 had, h 2 (one_le_mul_of_one_le_of_one_le had hf),
    h 3 hd, h 4 (one_le_mul_of_one_le_of_one_le hd hf), h 5 hf⟩

theorem chain_mul (ha : 1 ≤ A) (hd : 1 ≤ D) (hf : 1 ≤ F)
    (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hx : ChainBox A D F L x) (hy : ChainBox A D F R y) :
    ChainBox A D F (prodCost L R) (originalUpperAffineComp x y) := by
  obtain ⟨a,b,c,d,e,f⟩ := hx
  obtain ⟨a',b',c',d',e',f'⟩ := hy
  have sum {s t w : ℝ} (hw : 0 ≤ w) (hs : |s| ≤ L*w) (ht : |t| ≤ R*w) :
      |s+t| ≤ prodCost L R*w := by
    refine (abs_add_le _ _).trans ((add_le_add hs ht).trans ?_)
    unfold prodCost
    rw [add_mul,add_mul]
    exact le_add_of_nonneg_right (by positivity)
  have pair {s t u v : ℝ} (hu : 0 ≤ u) (hs : |s| ≤ L*u) (ht : |t| ≤ R*v) :
      |s*t| ≤ L*R*(u*v) := by
    rw [abs_mul]
    exact (mul_le_mul hs ht (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have triple {s t u w : ℝ} (hw : 0 ≤ w) (hs : |s| ≤ L*w) (ht : |t| ≤ R*w)
      (hu : |u| ≤ L*R*w) : |s+t+u| ≤ prodCost L R*w := by
    have h := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hs ht)) hu)
    unfold prodCost
    linarith only [h,show 0 ≤ L*R*w by positivity]
  refine ⟨sum (by positivity) a a',triple (by positivity) b b' (pair (by positivity) a d'),
    ?_,sum (by positivity) d d',triple (by positivity) e e' (pair (by positivity) d f'),
    sum (by positivity) f f'⟩
  have h := (abs_add_le _ _).trans (add_le_add c c')
  have h' := (abs_add_le _ _).trans (add_le_add h (pair (by positivity) a e'))
  refine ((abs_add_le _ _).trans (add_le_add h' (pair (by positivity) b f'))).trans_eq ?_
  unfold prodCost
  ring

theorem ordered_enlarge (hz : 1 ≤ Z) (hb : 1 ≤ B) (hxy : Y ≤ B*X) (hyz : Z ≤ B*Y) :
    0 < X ∧ 0 < Y ∧ 1 ≤ B*X/Y ∧ 1 ≤ B*Y/Z ∧
      (∀ q x, OrderedBox X Y Z B q x → ChainBox (B*X/Y) (B*Y/Z) Z B x) ∧
      (B*X/Y)^3*(B*Y/Z)^4*Z^2 = B^7*(X^3*Y/Z^2) := by
  have hy : 0 < Y := by
    by_contra! h
    linarith only [hz,hyz,mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hb) h]
  have hx : 0 < X := by
    by_contra! h
    linarith only [hy,hxy,mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hb) h]
  have hz' := zero_lt_one.trans_le hz
  refine ⟨hx,hy,(one_le_div hy).mpr hxy,(one_le_div hz').mpr hyz,?_,?_⟩
  · rintro t g ⟨h,_⟩
    have h' (i : Fin 6) {w : ℝ} (hw : orderedWidth X Y Z i ≤ w) : |g i| ≤ B*w :=
      (h i).trans (mul_le_mul_of_nonneg_left hw (by positivity))
    refine ⟨h' 0 ?_,h' 1 ?_,h' 2 ?_,h' 3 ?_,h' 4 ?_,h 5⟩
    · exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hx.le hb) hy.le
    · calc
        X/Z ≤ B^2*(X/Z) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb)
        _ = _ := by field_simp; ring
    · calc
        X ≤ B^2*X := le_mul_of_one_le_left hx.le (one_le_pow₀ hb)
        _ = _ := by field_simp; ring
    · exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hy.le hb) hz'.le
    · calc
        Y ≤ B*Y := le_mul_of_one_le_left hy.le hb
        _ = _ := by field_simp
  · field_simp
    ring

theorem chain_net (ha : 1 ≤ A) (hd : 1 ≤ D) (hf : 1 ≤ F)
    (hc : 1 ≤ C) (q : ℝ) :
    ∃ S : Finset Gp, (S.card : ℝ) ≤ 972*C^5 * (A^3*D^4*F^2) ∧
      (∀ g ∈ S, g 5 = q) ∧ ∀ x, ChainBox A D F C x → x 5 = q → Near S x := by
  have had := one_le_mul_of_one_le_of_one_le ha hd
  have hA := one_le_mul_of_one_le_of_one_le hc ha
  have hB := one_le_mul_of_one_le_of_one_le hc had
  have hC := one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le had hf)
  have hD := one_le_mul_of_one_le_of_one_le hc hd
  have hE := one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le hd hf)
  obtain ⟨Sa,nA,ra⟩ := axis (zero_le_one.trans hA) one_pos hA
  obtain ⟨Sb,nB,rb⟩ := axis (M:=2*(C*(A*D))) (by positivity) one_pos (by linarith)
  obtain ⟨Sc,nC,rc⟩ := axis (M:=2*(C*(A*D*F))) (by positivity) one_pos (by linarith)
  obtain ⟨Sd,nD,rd⟩ := axis (zero_le_one.trans hD) one_pos hD
  obtain ⟨Se,nE,re⟩ := axis (zero_le_one.trans hE) one_pos hE
  let g : ℝ × ℝ × ℝ × ℝ × ℝ → Gp := fun z => ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,q]
  refine ⟨(Sa ×ˢ Sb ×ˢ Sc ×ˢ Sd ×ˢ Se).image g,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simp only [Finset.card_product,Nat.cast_mul]
    refine (mul_le_mul nA (mul_le_mul nB (mul_le_mul nC
      (mul_le_mul nD nE (by positivity) (by positivity)) (by positivity) (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    ring
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    rfl
  rintro x ⟨a,b,c,d,e,_⟩ f
  obtain ⟨a',ha',da,ma⟩ := ra _ a
  obtain ⟨d',hd',dd,_⟩ := rd _ d
  obtain ⟨e',he',de,_⟩ := re _ e
  have corrected {s t w : ℝ} (hs : |s| ≤ C*w) (ht : |t| ≤ 1) (hw : A ≤ w) :
      |s-a'*t| ≤ 2*(C*w) := by
    have h : |a'*t| ≤ C*w := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans
        (ma.trans (mul_le_mul_of_nonneg_left hw (by positivity)))
    exact (abs_sub _ _).trans (by linarith only [h,hs])
  have had' := le_mul_of_one_le_right (zero_le_one.trans ha) hd
  obtain ⟨b',hb',db,_⟩ := rb _ (corrected b dd had')
  obtain ⟨c',hc',dc,_⟩ := rc _ (corrected c de
    (had'.trans (le_mul_of_one_le_right (by positivity) hf)))
  refine ⟨g (a',b',c',d',e'),Finset.mem_image_of_mem g (by
    simp only [Finset.mem_product]; exact ⟨ha',hb',hc',hd',he'⟩),
    ![x 0-a',x 1-a'*(x 3-d')-b',x 2-a'*(x 4-e')-c',x 3-d',x 4-e',0],?_,?_⟩
  · funext i
    fin_cases i <;> simp [g,originalUpperAffineComp,f]
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i <;> simp [da,db,dc,dd,de]

#print axioms chain_bounded
#print axioms chain_mul
#print axioms ordered_enlarge
#print axioms chain_net

def orderedFactor (B : ℝ) := prodCost (prodCost B B) (B*(1+B)^2)
def orderedCost (B : ℝ) := 972*(orderedFactor B)^5 * B^7
def orderedRadius (B : ℝ) := B + prodCost 1 (prodCost B B)

theorem ordered_near (ha : 1 ≤ A) (hd : 1 ≤ D) (hf : 1 ≤ F) (hb : 1 ≤ B)
    (hE : ‖E‖ ≤ B) (hx : ChainBox A D F B x) (hq : x 5 = q) (hy : ‖y‖ ≤ B)
    {S : Finset Gp} (hn : ∀ z, ChainBox A D F (orderedFactor B) z → z 5 = q → Near S z) :
    ∃ g ∈ S, ∃ u, originalUpperAffineComp (originalUpperAffineComp E x) y =
      originalUpperAffineComp g u ∧ ‖u‖ ≤ orderedRadius B := by
  have hb' := zero_le_one.trans hb
  have h₁ := chain_mul ha hd hf hb' hb' (chain_bounded ha hd hf hE) hx
  have h₂ := chain_bounded ha hd hf (originalUpperAffineInv_norm_bound E B hb' hE)
  have h₃ := chain_mul ha hd hf (by unfold prodCost; positivity) (by positivity) h₁ h₂
  have h₄ : originalUpperAffineComp (originalUpperAffineComp E x)
      (originalUpperAffineInv E) 5 = q := by
    simp [originalUpperAffineComp,originalUpperAffineInv,hq]
  obtain ⟨g,hg,u,hgu,hu⟩ := hn _ h₃ h₄
  refine ⟨g,hg,originalUpperAffineComp u (originalUpperAffineComp E y),?_,
    (prod_bound hu (prod_bound hE hy)).trans (le_add_of_nonneg_left hb')⟩
  rw [← originalUpperAffineComp_assoc g u,← hgu,
    originalUpperAffineComp_assoc (originalUpperAffineComp E x),
    ← originalUpperAffineComp_assoc (originalUpperAffineInv E) E,
    (originalUpperAffineComp_inv E).1,zero_comp]

theorem ordered_net (hZ : 1 ≤ Z) (hB : 1 ≤ B) (hXY : Y ≤ B*X) (hYZ : Z ≤ B*Y)
    {m : ℕ} (levels : Fin m → ℝ) :
    ∃ (N : ℕ) (net : Fin m → Finset Gp),
      (N : ℝ) ≤ orderedCost B * (X^3*Y/Z^2) ∧
      (∀ i, (net i).card ≤ N) ∧ (∀ i, ∀ g ∈ net i, g 5 = levels i) ∧
      ∀ E : Gp, ‖E‖ ≤ B → ∀ h : Tuple m, ‖h 0‖ ≤ B →
        (∀ i, ∃ x y, OrderedBox X Y Z B (levels i) x ∧ ‖y‖ ≤ B ∧
          h i.succ = originalUpperAffineComp (originalUpperAffineComp E x) y) →
        Rounded net (orderedRadius B) h := by
  obtain ⟨hX,hY,ha,hd,hen,heq⟩ := ordered_enlarge hZ hB hXY hYZ
  have hc : 1 ≤ orderedFactor B := by
    unfold orderedFactor prodCost
    exact hB.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
      (by positivity)) (by positivity)) (by positivity))
  choose S hn hs nr using fun i => chain_net ha hd hZ hc (levels i)
  refine ⟨⌊orderedCost B * (X^3*Y/Z^2)⌋₊,S,Nat.floor_le (by unfold orderedCost; positivity),
    ?_,hs,?_⟩
  · intro i
    apply Nat.le_floor
    rw [orderedCost,mul_assoc,← heq]
    exact hn i
  intro E hE h hh hr
  refine ⟨hh.trans (le_add_of_nonneg_right ?_),?_⟩
  · unfold prodCost; positivity
  intro i
  obtain ⟨x,y,hx,hy,he⟩ := hr i
  rw [he]
  exact ordered_near ha hd hZ hB hE (hen _ _ hx) hx.2 hy (nr i)

theorem ordered_product (hY : 0 < Y) (hZ : 0 < Z) (X : ℝ) :
    (X/Y)*(X/Z)*X*(Y/Z)*Y = X^3*Y/Z^2 := by
  field_simp
  ring

theorem ordered_long_cubic (hH : 0 < H) (U : ℝ) :
    (H*U)^3*U/H^2 = H*U^4 := by
  field_simp
  ring

theorem ordered_long_parabolic (hH : 0 < H) (hB : 1 ≤ B)
    (hv : v ≤ B*H) (hu : H/B ≤ U) :
    (H*v)^3*U/H^2 = H*v^3*U ∧ H*v^3*U ≤ B^2*(H*v^2*U^2) := by
  have hb := zero_lt_one.trans_le hB
  have hU := (div_pos hH hb).trans_le hu
  have h := (div_le_iff₀ hb).mp hu
  have h' := hv.trans (mul_le_mul_of_nonneg_left h hb.le)
  constructor
  · field_simp
    ring
  · linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ H*v^2*U by positivity)]

theorem ordered_terminal (H U r : ℝ) :
    (r*U)^3*U/H^2 = r^3*U^4/H^2 := by ring

#print axioms ordered_near
#print axioms ordered_net
#print axioms ordered_product
#print axioms ordered_long_cubic
#print axioms ordered_long_parabolic
#print axioms ordered_terminal

/-- In the three long regimes the cap on U and the two alternative lower
bounds for X suffice for the same ordered enlargement. -/
theorem ordered_regimes (hH : 1 ≤ H) (hB : 1 ≤ B) (hu : H/B ≤ U) (hcap : U ≤ B*H^2) :
    H ≤ B^2*U ∧ U ≤ B^2*(H*U) ∧
    (∀ v : ℝ, H/B ≤ v → U ≤ B^2*(H*v)) ∧
    (∀ r : ℝ, H^2/B ≤ r*U → U ≤ B^2*(r*U)) := by
  have hb := zero_lt_one.trans_le hB
  have hh := zero_lt_one.trans_le hH
  have hU := (div_pos hh hb).trans_le hu
  have lower {T : ℝ} (ht : H^2/B ≤ T) : U ≤ B^2*T := by
    have h := (div_le_iff₀ hb).mp ht
    exact hcap.trans ((mul_le_mul_of_nonneg_left h hb.le).trans_eq (by ring))
  refine ⟨?_,?_,?_,fun _ h => lower h⟩
  · rw [sq,mul_assoc]
    have h := (div_le_iff₀ hb).mp hu
    rw [mul_comm U B] at h
    exact h.trans (le_mul_of_one_le_left (by positivity) hB)
  · exact (le_mul_of_one_le_left hU.le hH).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hB))
  intro t ht
  apply lower
  rw [sq,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht hh.le

#print axioms ordered_regimes
end PaperII.FChart
