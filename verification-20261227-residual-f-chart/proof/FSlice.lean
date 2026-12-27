import BoundedNets

/-! II904–906. In the slice d = 0 the c-coordinate must be rounded
after a and e to give a bounded right factor. -/
noncomputable section
open PaperI PaperI.OriginalNets
open scoped Classical
namespace PaperII.FChart

variable {H v U B M δ : ℝ}

theorem axis (hM : 0 ≤ M) (hd : 0 < δ) (hm : δ ≤ M) :
    ∃ S : Finset ℝ, (S.card : ℝ) ≤ 3*M/δ ∧
      ∀ x : ℝ, |x| ≤ M → ∃ y ∈ S, |x-y| ≤ δ ∧ |y| ≤ M := by
  let n := ⌊2*M/δ⌋₊
  let f := fun i : ℕ => (i:ℝ)*δ-M
  refine ⟨(Finset.range (n+1)).image f,?_,?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    have h : (n:ℝ)*δ ≤ 2*M := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
    apply (le_div_iff₀ hd).mpr
    linarith
  intro x hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  let i := ⌊(x+M)/δ⌋₊
  have hi : i ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
  have h : (i:ℝ)*δ ≤ x+M :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (by linarith) hd.le))
  have h' : x+M < ((i:ℝ)+1)*δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  refine ⟨f i,Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)),?_,?_⟩
  · unfold f
    rw [abs_le]
    constructor <;> linarith
  · unfold f
    have hi' : 0 ≤ (i:ℝ)*δ := by positivity
    rw [abs_le]
    constructor <;> linarith

def Slice (H v U B q : ℝ) (x : Gp) : Prop :=
  |x 0| ≤ B*H ∧ |x 1| ≤ B*v ∧ |x 2| ≤ B*(H*v) ∧
  x 3 = 0 ∧ |x 4| ≤ B*U ∧ x 5 = q

theorem slice_net (hH : 1 ≤ H) (hv : 1 ≤ v) (hU : 1 ≤ U) (hB : 1 ≤ B) (q : ℝ) :
    ∃ S : Finset Gp, (S.card : ℝ) ≤ 162*B^4 * (H^2*v^2*U) ∧
      (∀ g ∈ S, g 3 = 0 ∧ g 5 = q) ∧ ∀ x, Slice H v U B q x → Near S x := by
  have ha := one_le_mul_of_one_le_of_one_le hB hH
  have hb := one_le_mul_of_one_le_of_one_le hB hv
  have hc := one_le_mul_of_one_le_of_one_le hB (one_le_mul_of_one_le_of_one_le hH hv)
  have he := one_le_mul_of_one_le_of_one_le hB hU
  obtain ⟨A,nA,hA⟩ := axis (zero_le_one.trans ha) one_pos ha
  obtain ⟨S,nS,hS⟩ := axis (zero_le_one.trans hb) one_pos hb
  obtain ⟨C,nC,hC⟩ := axis (M:=2*(B*(H*v))) (by linarith) one_pos (by linarith)
  obtain ⟨E,nE,hE⟩ := axis (zero_le_one.trans he) one_pos he
  let g : ℝ × ℝ × ℝ × ℝ → Gp := fun z => ![z.1,z.2.1,z.2.2.1,0,z.2.2.2,q]
  refine ⟨(A ×ˢ S ×ˢ C ×ˢ E).image g,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simp only [Finset.card_product,Nat.cast_mul]
    refine (mul_le_mul nA (mul_le_mul nS (mul_le_mul nC nE (by positivity) (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    ring
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨rfl,rfl⟩
  rintro x ⟨a,b,c,d,e,f⟩
  obtain ⟨a',ha',da,ma⟩ := hA _ a
  obtain ⟨b',hb',db,_⟩ := hS _ b
  obtain ⟨e',he',de,_⟩ := hE _ e
  have hcor : |a'*(x 4-e')| ≤ B*H := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) de).trans ma
  have hle : |x 2-a'*(x 4-e')| ≤ 2*(B*(H*v)) := by
    have hh : B*H ≤ B*(H*v) := by
      rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hv
    exact (abs_sub _ _).trans (by linarith only [hh,c,hcor])
  obtain ⟨c',hc',dc,_⟩ := hC _ hle
  refine ⟨g (a',b',c',e'),Finset.mem_image_of_mem g (by
    simp only [Finset.mem_product]; exact ⟨ha',hb',hc',he'⟩),
    ![x 0-a',x 1-b',x 2-a'*(x 4-e')-c',0,x 4-e',0],?_,?_⟩
  · funext i
    fin_cases i <;> simp [g,originalUpperAffineComp,d,f]
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i <;> simp [da,db,dc,de]

#print axioms axis
#print axioms slice_net
end PaperII.FChart

/-! II904–912. The shared anchor acts on the left. Keep its d entry
separate and compute the right discrepancy in the original coordinates. -/
open PaperI PaperI.OriginalNets
namespace PaperII.FChart

variable {H v U B q s : ℝ} {E x : Gp}

def Box (H v U B q : ℝ) (x : Gp) : Prop :=
  |x 0| ≤ B*H ∧ |x 1| ≤ B*v ∧ |x 2| ≤ B*(H*v) ∧
    |x 3| ≤ B*U/H ∧ |x 4| ≤ B*U ∧ |x 5| ≤ B*H ∧ x 5 = q

def shear (s : ℝ) : Gp := ![0,0,0,s,0,0]

def rest (E : Gp) : Gp := ![E 0,E 1,E 2,0,E 4-E 3*E 5,E 5]

def remove (x : Gp) : Gp := ![x 0,x 1-x 0*x 3,x 2,0,x 4,x 5]

def turned (E x : Gp) : Gp :=
  let b := x 1-x 0*x 3
  let c := x 2+E 0*x 4+E 1*x 5-x 0*(E 4-E 3*E 5)-b*E 5
  ![x 0,b,c,0,x 4,x 5]

def err (x : Gp) (t : ℝ) : Gp := ![0,-x 0*t,-x 0*x 5*t,t,x 5*t,0]

theorem identities (E x : Gp) :
    E = originalUpperAffineComp (shear (E 3)) (rest E) ∧ (rest E) 3 = 0 ∧
    x = originalUpperAffineComp (remove x) (shear (x 3)) ∧
    turned E x = originalUpperAffineComp (originalUpperAffineComp (rest E) (remove x))
      (originalUpperAffineInv (rest E)) ∧
    (turned E x) 5 = x 5 := by
  refine ⟨?_,rfl,?_,?_,rfl⟩ <;> funext i <;> fin_cases i <;>
    simp [originalUpperAffineComp, originalUpperAffineInv, turned, remove, shear, rest] <;> ring

theorem regroup (E x : Gp) (s : ℝ) :
    originalUpperAffineComp E x =
    originalUpperAffineComp (originalUpperAffineComp (shear s) (turned E x))
      (originalUpperAffineComp (err x (E 3-s))
        (originalUpperAffineComp (rest E) (shear (x 3)))) := by
  funext i
  fin_cases i <;> simp [originalUpperAffineComp, turned, err, shear, rest] <;> ring

def boxFactor (B : ℝ) := B + B^3 + B^3 + B^2 + B*(B+B^2) + (B+B^3)*B

theorem boxFactor_ge (hB : 1 ≤ B) : B+B^3 ≤ boxFactor B := by
  unfold boxFactor
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
      (by positivity)) (by positivity)) (by positivity)

theorem rest_bound (hE : ‖E‖ ≤ B) : ‖rest E‖ ≤ B+B^2 := by
  have hB := (norm_nonneg _).trans hE
  have h (j : Fin 6) : |E j| ≤ B := (norm_le_pi_norm E j).trans hE
  have hb (j : Fin 6) := (h j).trans (le_add_of_nonneg_right (sq_nonneg B))
  have ht : |E 3 * E 5| ≤ B^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (h 3) (h 5) (abs_nonneg _) hB
  have ht' := (abs_sub (E 4) (E 3*E 5)).trans (add_le_add (h 4) ht)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Real.norm_eq_abs]
  fin_cases j
  · exact hb 0
  · exact hb 1
  · exact hb 2
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]; positivity
  · exact ht'
  · exact hb 5

theorem turns_slice (hH : 1 ≤ H) (hv : 1 ≤ v) (hB : 1 ≤ B)
    (hU : 1 ≤ U) (hV : U ≤ B*v) (hE : ‖E‖ ≤ B) (hx : Box H v U B q x) :
    Slice H v U (boxFactor B) q (turned E x) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := hx
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hu : 0 ≤ U := zero_le_one.trans hU
  have hh : H ≤ H*v := le_mul_of_one_le_right hH'.le hv
  have vv : v ≤ H*v := le_mul_of_one_le_left (by positivity) hH
  have vb := mul_le_mul_of_nonneg_left vv (show 0 ≤ B by positivity)
  have ad : |x 0*x 3| ≤ B^3*v := by
    rw [abs_mul]
    refine (mul_le_mul a d (abs_nonneg _) (by positivity)).trans ?_
    have hm := mul_le_mul_of_nonneg_left hV (sq_nonneg B)
    calc
      B*H*(B*U/H) = B^2*U := by field_simp; ring
      _ ≤ B^2*(B*v) := hm
      _ = B^3*v := by ring
  have b' : |x 1-x 0*x 3| ≤ (B+B^3)*v := by
    rw [add_mul]; exact (abs_sub _ _).trans (add_le_add b ad)
  have h (i : Fin 6) : |E i| ≤ B := (norm_le_pi_norm E i).trans hE
  have he : |E 4-E 3*E 5| ≤ B+B^2 := (norm_le_pi_norm (rest E) 4).trans (rest_bound hE)
  have h0 : |E 0*x 4| ≤ B^3*(H*v) := by
    rw [abs_mul]
    refine (mul_le_mul (h 0) e (abs_nonneg _) (by positivity)).trans ?_
    calc
      B*(B*U) = B^2*U := by ring
      _ ≤ B^2*(B*(H*v)) := mul_le_mul_of_nonneg_left (hV.trans vb) (sq_nonneg B)
      _ = B^3*(H*v) := by ring
  have h1 : |E 1*x 5| ≤ B^2*(H*v) := by
    rw [abs_mul,sq,mul_assoc B B]
    exact mul_le_mul (h 1) (f.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
      (abs_nonneg _) (by positivity)
  have h2 : |x 0*(E 4-E 3*E 5)| ≤ B*(B+B^2)*(H*v) := by
    rw [abs_mul]
    refine (mul_le_mul (a.trans (mul_le_mul_of_nonneg_left hh (by positivity))) he
      (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have h3 : |(x 1-x 0*x 3)*E 5| ≤ (B+B^3)*B*(H*v) := by
    rw [abs_mul]
    refine (mul_le_mul (b'.trans (mul_le_mul_of_nonneg_left vv (by positivity))) (h 5)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hm := boxFactor_ge hB
  have hm' := (le_add_of_nonneg_right (show 0 ≤ B^3 by positivity)).trans hm
  refine ⟨a.trans (mul_le_mul_of_nonneg_right hm' hH'.le),
    b'.trans (mul_le_mul_of_nonneg_right hm (by positivity)),?_,rfl,
    e.trans (mul_le_mul_of_nonneg_right hm' hu),g⟩
  have hc := (abs_add_le _ _).trans (add_le_add c h0)
  have hc' := (abs_add_le _ _).trans (add_le_add hc h1)
  have hc'' := (abs_sub _ _).trans (add_le_add hc' h2)
  refine ((abs_sub _ _).trans (add_le_add hc'' h3)).trans ?_
  unfold boxFactor
  simp only [add_mul]
  have hp : 0 ≤ B^3*(H*v) := by positivity
  linarith only [hp]

#print axioms identities
#print axioms regroup
#print axioms boxFactor_ge
#print axioms rest_bound
#print axioms turns_slice

def step (H v U B : ℝ) := U/(B*H^2*v)

theorem anchor_grid (hH : 1 ≤ H) (hv : 1 ≤ v) (hU : 1 ≤ U) (hB : 1 ≤ B) (hV : U ≤ B*v) :
    ∃ S : Finset ℝ, (S.card : ℝ) ≤ 3*B^2 * (H^2*v/U) ∧
      ∀ s : ℝ, |s| ≤ B → ∃ t ∈ S, |s-t| ≤ step H v U B ∧ |t| ≤ B := by
  have hδ : 0 < step H v U B := by unfold step; positivity
  have hδ' : step H v U B ≤ B := by
    apply le_trans _ hB
    unfold step
    rw [div_le_iff₀ (by positivity), one_mul]
    exact hV.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hH)) (by positivity))
  obtain ⟨S,hn,h⟩ := axis (zero_le_one.trans hB) hδ hδ'
  refine ⟨S,hn.trans_eq ?_,h⟩
  unfold step
  rw [div_div_eq_mul_div]
  ring

theorem anchor_scale (hH : 1 ≤ H) (hv : 1 ≤ v) (hU : 1 ≤ U) (hB : 1 ≤ B)
    (hV : U ≤ B*v) (hs : |s| ≤ step H v U B) :
    |s| *H/U ≤ (B*H*v)⁻¹ ∧ |s| *H^2 ≤ 1 := by
  have h := (le_div_iff₀ (by positivity : 0 < B*H^2*v)).mp hs
  constructor
  · rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h]
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < B*v)
    linarith only [h,hV]

theorem err_bound (hH : 1 ≤ H) (hB : 1 ≤ B) (hx : Box H v U B q x)
    (hs : |s| *H^2 ≤ 1) : ‖err x s‖ ≤ B^2 := by
  have h := one_le_mul_of_one_le_of_one_le hB hH
  have h' : 1 ≤ B^2 := one_le_pow₀ hB
  have hd := (le_mul_of_one_le_right (abs_nonneg s) (one_le_pow₀ hH)).trans hs
  have hD := hd.trans h'
  have ha := hx.1
  have hf := hx.2.2.2.2.2.1
  have hmax : B*H ≤ B*H*(B*H) := le_mul_of_one_le_right (by positivity) h
  have hmid : B*H*(B*H)*|s| ≤ B^2 := calc
    _ = B^2*(|s| *H^2) := by ring
    _ ≤ B^2 := mul_le_of_le_one_right (sq_nonneg B) hs
  have mul (a : ℝ) (hh : |a| ≤ B*H*(B*H)) : |a*s| ≤ B^2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans hmid
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg B)).mpr
  intro j
  rw [Real.norm_eq_abs]
  fin_cases j
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]; exact sq_nonneg _
  · exact mul (-x 0) ((abs_neg _).le.trans (ha.trans hmax))
  · refine mul (-x 0*x 5) ?_
    rw [abs_mul,abs_neg]
    exact mul_le_mul ha hf (abs_nonneg _) (by positivity)
  · exact hD
  · exact mul _ (hf.trans hmax)
  · change |(0:ℝ)| ≤ _
    rw [abs_zero]; exact sq_nonneg _

def prodCost (A B : ℝ) := A+B+2*A*B

def radius (B : ℝ) := B + prodCost 1
  (prodCost (B^2) (prodCost (B+B^2) (prodCost (B^2) B)))

theorem approx_one (hH : 1 ≤ H) (hv : 1 ≤ v) (hU : 1 ≤ U) (hB : 1 ≤ B)
    (hV : U ≤ B*v) (hu : U ≤ B*H) {t : ℝ}
    (hE : ‖E‖ ≤ B) (hx : Box H v U B q x)
    (hs : |E 3-t| ≤ step H v U B)
    {y : Gp} (hy : ‖y‖ ≤ B) {S : Finset Gp} (hn : Near S (turned E x)) :
    ∃ g ∈ S.image (originalUpperAffineComp (shear t)), ∃ u,
      originalUpperAffineComp (originalUpperAffineComp E x) y = originalUpperAffineComp g u ∧
      ‖u‖ ≤ radius B := by
  have he := err_bound hH hB hx (anchor_scale hH hv hU hB hV hs).2
  have hD : ‖shear (x 3)‖ ≤ B^2 := by
    have hd : |x 3| ≤ B^2 := by
      refine hx.2.2.2.1.trans ((div_le_iff₀ (by positivity)).mpr ?_)
      exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ B)).trans_eq (by ring)
    apply (pi_norm_le_iff_of_nonneg (sq_nonneg B)).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i <;> simp [shear,hd,sq_nonneg]
  obtain ⟨g,hg,u,ht,hu'⟩ := hn
  refine ⟨_,Finset.mem_image_of_mem (originalUpperAffineComp (shear t)) hg,
    originalUpperAffineComp u (originalUpperAffineComp (err x (E 3-t))
      (originalUpperAffineComp (rest E) (originalUpperAffineComp (shear (x 3)) y))),?_,?_⟩
  · rw [regroup E x t,ht]
    simp only [originalUpperAffineComp_assoc]
  · exact (prod_bound hu' (prod_bound he (prod_bound (rest_bound hE) (prod_bound hD hy)))).trans
      (le_add_of_nonneg_left (by positivity : 0 ≤ B))

#print axioms anchor_grid
#print axioms anchor_scale
#print axioms err_bound
#print axioms approx_one

theorem shared_net (hH : 1 ≤ H) (hv : 1 ≤ v) (hU : 1 ≤ U) (hB : 1 ≤ B)
    (hV : U ≤ B*v) (hu : U ≤ B*H) {m : ℕ} (levels : Fin m → ℝ) :
    ∃ (S : Finset ℝ) (N : ℕ) (net : ℝ → Fin m → Finset Gp),
      (S.card : ℝ) ≤ 3*B^2 * (H^2*v/U) ∧
      (N : ℝ) ≤ 162*(boxFactor B)^4 * (H^2*v^2*U) ∧
      (∀ t i, (net t i).card ≤ N) ∧
      (∀ t i, ∀ g ∈ net t i, g 5 = levels i) ∧
      ∀ E : Gp, ‖E‖ ≤ B → ∃ t ∈ S, |E 3-t| ≤ step H v U B ∧
        ∀ h : Tuple m, ‖h 0‖ ≤ B →
          (∀ i, ∃ x y, Box H v U B (levels i) x ∧ ‖y‖ ≤ B ∧
            h i.succ = originalUpperAffineComp (originalUpperAffineComp E x) y) →
          Rounded (net t) (radius B) h := by
  have hB' := (hB.trans (le_add_of_nonneg_right (show 0 ≤ B^3 by positivity))).trans
    (boxFactor_ge hB)
  obtain ⟨S,nS,hS⟩ := anchor_grid hH hv hU hB hV
  choose A nA hA near using fun i => slice_net hH hv hU hB' (levels i)
  let net := fun (t : ℝ) (i : Fin m) => (A i).image (originalUpperAffineComp (shear t))
  refine ⟨S,⌊162*(boxFactor B)^4 * (H^2*v^2*U)⌋₊,net,nS,Nat.floor_le (by positivity),
    fun t i => Finset.card_image_le.trans (Nat.le_floor (nA i)),?_,?_⟩
  · intro t i g hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
    simpa [originalUpperAffineComp,shear] using (hA i a ha).2
  intro E hE
  obtain ⟨t,ht,hstep,_⟩ := hS (E 3) ((norm_le_pi_norm E 3).trans hE)
  refine ⟨t,ht,hstep,?_⟩
  intro h hh hrep
  refine ⟨hh.trans (le_add_of_nonneg_right ?_),?_⟩
  · unfold prodCost; positivity
  intro i
  obtain ⟨x,y,hx,hy,heq⟩ := hrep i
  rw [heq]
  exact approx_one hH hv hU hB hV hu hE hx hstep hy
    (near i _ (turns_slice hH hv hB hU hV hE hx))

#print axioms shared_net
end PaperII.FChart
