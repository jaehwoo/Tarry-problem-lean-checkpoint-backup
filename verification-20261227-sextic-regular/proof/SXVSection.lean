import SXVRateNodes
import SXVMotion
import SXVOriginalBox
import SXVSlotTrace

/-! II1339–1360. Ratios of coarse scales on one key are at most four.
In the last row the first active index belongs to the product uw. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SVChart.Tag

def scale (r : Row) (H V W : ℝ) : Fin 3 → ℝ :=
  ![r.sx H V W,r.sy H W,r.sz H W]

theorem twice {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (he : index x = index y) : x ≤ 2*y := by
  have h := (index_bounds hx).2
  change DChart.index x = DChart.index y at he
  rw [he,pow_succ,mul_comm] at h
  exact h.le.trans (mul_le_mul_of_nonneg_left (index_bounds hy).1 (by norm_num))

theorem active_scale (r : Row) {H V W V' W' : ℝ}
    (hH : 1 ≤ H) (hV : 1 ≤ V) (hW : 1 ≤ W) (hV' : 1 ≤ V') (hW' : 1 ≤ W')
    (h1 : first r V = first r V') (h2 : second r W = second r W') :
    ∀ j, scale r H V W j ≤ 4 * scale r H V' W' j := by
  have hh := zero_le_one.trans hH
  have hw := zero_le_one.trans hW
  have hv' := zero_le_one.trans hV'
  have hw' := zero_le_one.trans hW'
  have h1' (h : index V = index V') : H*V ≤ 4*(H*V') := by
    linarith only [mul_le_mul_of_nonneg_left (twice hV hV' h) hh,show 0 ≤ H*V' by positivity]
  have h2' (h : index W = index W') : H*W ≤ 4*(H*W') ∧ H^2*W ≤ 4*(H^2*W') ∧ W ≤ 4*W' := by
    have ht := twice hW hW' h
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left ht hh,show 0 ≤ H*W' by positivity],
      by linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg H),show 0 ≤ H^2*W' by positivity],
      by linarith only [ht,hw']⟩
  have h12 (h : index V = index V') (k : index W = index W') :
      H*V*W ≤ 4*(H*V'*W') := by
    calc
      _ ≤ H*(2*V')*(2*W') :=
        mul_le_mul (mul_le_mul_of_nonneg_left (twice hV hV' h) hh)
          (twice hW hW' k) hw (by positivity)
      _ = _ := by ring
  have h00 : (1:ℝ) ≤ 4*1 := by norm_num
  have h01 : H ≤ 4*H := by linarith
  have h02 : H^2 ≤ 4*H^2 := by linarith [sq_nonneg H]
  intro j
  cases r <;> norm_num [first,second,Row.a,Row.b] at h1 h2 <;>
    fin_cases j <;>
    first | exact h00 | exact h01 | exact h02 | exact h1' h1 | exact (h2' h2).1
          | exact (h2' h2).2.1 | exact (h2' h2).2.2 | exact h12 h1 h2

private theorem scale_pos (r : Row) {H V W : ℝ} (hH : 1 ≤ H) (hV : 1 ≤ V) (hW : 1 ≤ W) :
    ∀ j, 0 < scale r H V W j := by
  obtain ⟨hx,hy,hz,_⟩ := r.scale_pos (zero_lt_one.trans_le hH)
    (zero_lt_one.trans_le hV) (zero_lt_one.trans_le hW)
  intro j
  fin_cases j
  · exact hx
  · exact hy
  · exact hz

private theorem ratio_bound {P x y : ℝ} (hP : 2 ≤ P) (hx : 0 < x) (hy : 0 < y)
    (h₁ : x ≤ 4*y) (h₂ : y ≤ 4*x) : TwoSidedPowerBound P 2 (x/y) := by
  have hp : (4:ℝ) ≤ P^(2:ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  refine ⟨by positivity,?_,?_⟩
  · rw [abs_of_pos (by positivity)]
    exact ((div_le_iff₀ hy).mpr h₁).trans hp
  · rw [inv_div,abs_of_pos (by positivity)]
    exact ((div_le_iff₀ hx).mpr h₂).trans hp

private theorem diag_mul (s t : Fin 3 → ℝ) (x : Gp) :
    diagonalState s (diagonalState t x) = diagonalState (fun j => s j * t j) x := by
  funext i
  fin_cases i <;> simp [diagonalState,div_eq_mul_inv] <;> ring

theorem retarget (r : Row) {K : ℕ} {P A H V W V' W' : ℝ} {p : Fin r.cert.m → Gp}
    (hP : 2 ≤ P) (hH : 1 ≤ H) (hV : 1 ≤ V) (hW : 1 ≤ W) (hV' : 1 ≤ V') (hW' : 1 ≤ W')
    (h1 : first r V = first r V') (h2 : second r W = second r W')
    (hn : Normal r K P A H V W p) :
    Normal r K P (A+2) H V' W' p := by
  obtain ⟨s,h,hs,hh,he⟩ := hn
  let x := scale r H V W
  let y := scale r H V' W'
  have hx : ∀ j, 0 < x j := scale_pos r hH hV hW
  have hy : ∀ j, 0 < y j := scale_pos r hH hV' hW'
  have hr (j) : TwoSidedPowerBound P 2 (x j / y j) := ratio_bound hP (hx j) (hy j)
    (active_scale r hH hV hW hV' hW' h1 h2 j)
    (active_scale r hH hV' hW' hV hW h1.symm h2.symm j)
  let t := fun j => s j * (x j / y j)
  have ht : ∀ j, TwoSidedPowerBound P (A+2) (t j) :=
    fun j => (hs j).mul (by linarith) (hr j)
  have heq : (fun j => y j * t j) = (fun j => x j * s j) := by
    funext j
    change y j * (s j * (x j / y j)) = x j * s j
    rw [mul_left_comm,mul_div_cancel₀ _ (hy j).ne',mul_comm]
  refine ⟨t,h,ht,hh,?_⟩
  change LinearAgreement r.cert p (fun i => diagonalState y (diagonalState t (h i)))
  change LinearAgreement r.cert p (fun i => diagonalState x (diagonalState s (h i))) at he
  simp only [diag_mul,heq] at he ⊢
  exact he

#print axioms twice
#print axioms active_scale
#print axioms retarget
#print axioms diag_mul
#print axioms ratio_bound
#print axioms scale_pos
end PaperII.SVChart.Tag
end

/-! II1339–1360. The unindexed first-shear width can cost H, as can
the unindexed terminal width. Set those widths to H. On mixedSmall
keep an actual pair, even when the two dyadic indices are equal. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.SVChart.Tag

def fixedU (r : Row) (H u : ℝ) : ℝ := match r with
  | .shear | .shearQ => H
  | _ => u

def fixedW (r : Row) (H w : ℝ) : ℝ := match r with
  | .terminal => H
  | _ => w

def adjust (H : ℝ) (d : Choice) : Choice :=
  ⟨d.row,fixedU d.row H d.u,fixedW d.row H d.w,d.q⟩

theorem same_key (H : ℝ) (d : Choice) : (adjust H d).key = d.key := by
  rcases d with ⟨r,u,w,q⟩
  cases r <;> norm_num [adjust,Choice.key,bandKey,Choice.V,Choice.W,Row.band,
    fixedU,fixedW,first,second,Row.a,Row.b,show Row.terminal ≠ Row.mixedR by decide,
    show Row.terminal ≠ Row.mixedSmall by decide]

theorem same_regime {C D H : ℝ} (hH : 1 ≤ H) (hc : 1 ≤ C) (hcd : C ≤ D)
    (d : Choice) (h : d.row.regime C H d.u d.w) :
    (adjust H d).row.regime D H (adjust H d).u (adjust H d).w := by
  have hd : 1 ≤ D := hc.trans hcd
  have hh := le_mul_of_one_le_left (zero_le_one.trans hH) hd
  rcases d with ⟨r,u,w,q⟩
  cases r <;> simp only [adjust,Row.regime,fixedU,fixedW,max_eq_right hH] at h ⊢
  · exact ⟨hh,h.2.trans hcd⟩
  · exact hh
  · exact ⟨h.1.trans hcd,hh⟩
  · exact h.trans (mul_le_mul_of_nonneg_right hcd (le_trans zero_le_one (le_max_left _ _)))
  · exact ⟨h.1.trans hcd,h.2.trans hcd⟩
  · exact h.trans hcd
  · exact ⟨h.1,h.2.trans hcd⟩
  · exact h
  · exact h

private theorem widths (r : Row) {C H u w v z : ℝ}
    (hc : 2 ≤ C) (hH : 1 ≤ H) (hu : 0 ≤ u) (hr : r.regime C H u w)
    (h1 : first r (r.band u w) = first r (r.band v z))
    (h2 : second r (max 1 w) = second r (max 1 z)) :
    max 1 u ≤ C * max 1 (fixedU r H v) ∧ max 1 w ≤ C * max 1 (fixedW r H z) := by
  have hc0 : 0 ≤ C := by linarith
  have h₁ (x : ℝ) : C ≤ C * max 1 x :=
    le_mul_of_one_le_right hc0 (le_max_left _ _)
  have h₂ (x y : ℝ) (he : index (max 1 x) = index (max 1 y)) :
      max 1 x ≤ C * max 1 y :=
    (twice (le_max_left _ _) (le_max_left _ _) he).trans
      (mul_le_mul_of_nonneg_right hc (zero_le_one.trans (le_max_left _ _)))
  cases r <;> norm_num [first,second,Row.a,Row.b,Row.band] at h1 h2 <;>
    simp only [Row.regime,fixedU,fixedW,max_eq_right hH] at hr ⊢
  · exact ⟨hr.1,hr.2.trans (h₁ _)⟩
  · exact ⟨hr,h₂ _ _ h2⟩
  · exact ⟨hr.1.trans (h₁ _),hr.2⟩
  · exact ⟨h₂ _ _ h1,h₂ _ _ h2⟩
  · exact ⟨hr.1.trans (h₁ _),hr.2.trans (h₁ _)⟩
  · exact ⟨h₂ _ _ h1,hr.trans (h₁ _)⟩
  · have hu' : u ≤ C := (le_mul_of_one_le_right hu hr.1).trans hr.2
    exact ⟨(max_le (by linarith) hu').trans (h₁ _),h₂ _ _ h2⟩
  · exact ⟨h₂ _ _ h1,h₂ _ _ h2⟩
  · have h : max 1 u ≤ C := max_le (by linarith) (hr.1.le.trans (by linarith))
    exact ⟨h.trans (h₁ _),h₂ _ _ h2⟩

theorem wider_box {P H U W V Z : ℝ} {b c : ℕ} {x : Gp}
    (hP : 2 ≤ P) (hH : 1 ≤ H) (hW : 1 ≤ W) (hV : 1 ≤ V) (hZ : 1 ≤ Z)
    (hu : U ≤ P^c*V) (hw : W ≤ P^c*Z)
    (h : Fits (P^b) (DBox H U W) x) : Fits (P^(b+c+c)) (DBox H V Z) x := by
  have hp : 0 < P := by linarith
  have hc : 1 ≤ P^c := one_le_pow₀ (by linarith)
  have hH0 := zero_le_one.trans hH
  have hW0 := zero_le_one.trans hW
  have hV0 := zero_le_one.trans hV
  have hZ0 := zero_le_one.trans hZ
  have hu' := hu.trans (le_mul_of_one_le_left (by positivity) hc)
  have hw' := hw.trans (le_mul_of_one_le_left (by positivity) hc)
  have hh : H ≤ P^c*(P^c*H) := (le_mul_of_one_le_left hH0 hc).trans
    (le_mul_of_one_le_left (by positivity) hc)
  intro i
  apply (h i).trans
  rw [pow_add,pow_add,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  fin_cases i
  · exact hu'
  · change H*U ≤ P^c*(P^c*(H*V))
    exact (mul_le_mul_of_nonneg_left hu' hH0).trans_eq (by ring)
  · change H*U*W ≤ P^c*(P^c*(H*V*Z))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hu hH0) hw hW0
      (by positivity)).trans_eq (by ring)
  · exact hh
  · change H*W ≤ P^c*(P^c*(H*Z))
    exact (mul_le_mul_of_nonneg_left hw' hH0).trans_eq (by ring)
  · exact hw'

def levels (spacing : Row → ℝ) (k : Fin 2) (d : Choice) : Prop :=
  ∀ i, d.q i = (if k = 0 then (1:ℝ) else -1) * ((i.val:ℝ)+1) * spacing d.row

theorem transfer {P H A : ℝ} {b c a K f : ℕ} {x : CoefficientSpace 6}
    {d d' : Choice} {spacing : Row → ℝ} {k : Fin 2}
    (hP : 2 ≤ P) (hH : 1 ≤ H) (hc : 2 ≤ P^c)
    (hr : d.row.regime (P^c) H d.u d.w) (hr' : d'.row.regime (P^c) H d'.u d'.w)
    (hu : 0 ≤ d.u) (hq : levels spacing k d) (hq' : levels spacing k d')
    (hk : d.key = d'.key) (ht : LeftWitness d K f b a A P H x) :
    LeftWitness (adjust H d') K f (b+c+c) a (A+2) P H x := by
  have hc' : 1 ≤ P^c := by linarith
  have hk' := hk.trans (same_key H d').symm
  have hr₀ := same_regime hH hc' le_rfl d' hr'
  rcases d with ⟨r,u,w,q⟩
  rcases d' with ⟨r',v,z,l⟩
  have he : r = r' := congrArg Prod.fst hk
  subst r'
  have heq : q = l := funext fun i => (hq i).trans (hq' i).symm
  subst l
  have h1 : first r (r.band u w) = first r (r.band v z) :=
    congrArg (fun k : Row × ℕ × ℕ => k.2.1) hk
  have h2 : second r (max 1 w) = second r (max 1 z) :=
    congrArg (fun k : Row × ℕ × ℕ => k.2.2) hk
  obtain ⟨hu',hw'⟩ := widths r hc hH hu hr h1 h2
  obtain ⟨g,h,p,hwin,hzero,hfit,⟨p₀,hn,hcmp⟩,h0,hm⟩ := ht
  refine ⟨g,h,p,hwin,hzero,?_,⟨p₀,?_,hcmp⟩,h0,hm⟩
  · exact fun i => ⟨wider_box hP hH (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      hu' hw' (hfit i).1,(hfit i).2⟩
  · exact retarget r hP hH (r.band_one hr) (le_max_left _ _) (r.band_one hr₀)
      (le_max_left _ _) (congrArg (fun k : Row × ℕ × ℕ => k.2.1) hk')
      (congrArg (fun k : Row × ℕ × ℕ => k.2.2) hk') hn

#print axioms same_key
#print axioms same_regime
#print axioms wider_box
#print axioms transfer
#print axioms widths
end PaperII.SVChart.Tag
end

/-! II1339–1360. The active dyadic indices, one spacing per row and
the sign of the section suffice to assemble the sampling cover. -/
noncomputable section
open PaperI
namespace PaperII.SVChart

def PointwiseLeft (K f b c a : ℕ) (A P H : ℝ) (U : Set (CoefficientSpace 6)) : Prop :=
  ∃ spacing : Row → ℝ, ∀ Z ∈ U, ∃ (d : Choice) (σ : ℝ),
    σ*σ = 1 ∧ (∀ i, d.q i = σ*((i.val:ℝ)+1)*spacing d.row) ∧
    0 ≤ d.u ∧ 0 ≤ d.w ∧ d.u ≤ P^c*H ∧ d.w ≤ P^c*H ∧
    d.row.regime (P^c) H d.u d.w ∧ LeftWitness d K f b a A P H Z

namespace Tag
variable {K f b c a : ℕ} {A P H : ℝ} {U : Set (CoefficientSpace 6)}

def Good (spacing : Row → ℝ) (C H : ℝ) (k : Fin 2) (d : Choice) : Prop :=
  levels spacing k d ∧ 0 ≤ d.u ∧ 0 ≤ d.w ∧ d.u ≤ C*H ∧ d.w ≤ C*H ∧
    d.row.regime C H d.u d.w

theorem sign_code (spacing : Row → ℝ) (d : Choice) (σ : ℝ) (hs : σ*σ = 1)
    (hq : ∀ i, d.q i = σ*((i.val:ℝ)+1)*spacing d.row) :
    ∃ k : Fin 2, levels spacing k d := by
  have h : (σ-1)*(σ+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with h|h
  · have hr : σ = 1 := by linarith
    subst σ
    exact ⟨0,hq⟩
  · have hr : σ = -1 := by linarith
    subst σ
    refine ⟨1,fun i => ?_⟩
    simpa only [if_neg (by decide : (1:Fin 2) ≠ 0)] using hq i

private theorem index_mono {x y : ℝ} (h : x ≤ y) : index x ≤ index y :=
  Nat.log_mono_right (Nat.floor_mono h)

private theorem size {C H : ℝ} {k : Fin 2} {d : Choice} {s : Row → ℝ}
    (hc : 1 ≤ C) (hH : 1 ≤ H) (hg : Good s C H k d) :
    d.key.2.1 ≤ index (C*H) ∧ d.key.2.2 ≤ index (C*H) := by
  obtain ⟨_,_,hw,hu',hw',hr⟩ := hg
  have h₁ := one_le_mul_of_one_le_of_one_le hc hH
  have hW : d.W ≤ C*H := max_le h₁ hw'
  have hV : d.V ≤ C*H := by
    rcases d with ⟨r,u,w,q⟩
    cases r <;> simp only [Choice.V,Row.band] <;> try exact max_le h₁ hu'
    have h : u < 1 := hr.1
    exact (mul_le_of_le_one_left hw h.le).trans hw'
  constructor
  · change first d.row d.V ≤ _
    unfold first
    split
    · exact index_mono hV
    · exact Nat.zero_le _
  · change second d.row d.W ≤ _
    unfold second
    split
    · exact index_mono hW
    · exact Nat.zero_le _

abbrev Code := (Row × ℕ × ℕ) × Fin 2

def occupied (s : Row → ℝ) (K f b c a : ℕ) (A P H : ℝ)
    (U : Set (CoefficientSpace 6)) : Set Code :=
  {z | ∃ d : Choice, d.key = z.1 ∧ Good s (P^c) H z.2 d ∧
    ∃ Z ∈ U, LeftWitness d K f b a A P H Z}

theorem finite_occupied (s : Row → ℝ) (hc : 1 ≤ P^c) (hH : 1 ≤ H) :
    (occupied s K f b c a A P H U).Finite := by
  let R := Finset.range (index (P^c*H) + 1)
  let T : Finset Code := (Finset.univ ×ˢ (R ×ˢ R)) ×ˢ Finset.univ
  refine T.finite_toSet.subset ?_
  rintro ⟨z,k⟩ ⟨d,hk,hg,_⟩
  change d.key = z at hk
  subst z
  obtain ⟨h1,h2⟩ := size hc hH hg
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1),
      Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩⟩,Finset.mem_univ _⟩

#print axioms size
#print axioms index_mono
end Tag
open Tag

theorem left_cover_of_pointwise {K f b c e a : ℕ} {A P Q H : ℝ} {U : Set (CoefficientSpace 6)}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hH : 1 ≤ H) (hc : 1 ≤ c) (he : c ≤ e)
    (h : PointwiseLeft K f b c a A P H U) :
    LeftCover K f (b+c+c) e a (A+2) P Q H U := by
  classical
  obtain ⟨s,hpoint⟩ := h
  have h2 : 2 ≤ P^c := hP.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ P) hc)
  have h1 : 1 ≤ P^c := by linarith
  have hPQ : P^c ≤ Q^e := (pow_le_pow_left₀ (by linarith) hQ c).trans
    (pow_le_pow_right₀ (by linarith) he)
  let S := occupied s K f b c a A P H U
  have hf : S.Finite := finite_occupied s h1 hH
  letI := hf.fintype
  let n := Fintype.card ↥S
  let φ : Fin n ≃ ↥S := (Fintype.equivFin ↥S).symm
  have rep (i : Fin n) : ∃ d : Choice, d.key = (φ i).val.1 ∧ Good s (P^c) H (φ i).val.2 d := by
    obtain ⟨d,hd,hg,_⟩ := (φ i).property
    exact ⟨d,hd,hg⟩
  choose D hk hg using rep
  refine ⟨n,2,fun i => adjust H (D i),fun i => (φ i).val.2,?_,?_,?_,?_,?_⟩
  · simpa using h2.trans hPQ
  · intro i j hkey htag
    apply φ.injective
    apply Subtype.ext
    refine Prod.ext ?_ htag
    exact ((same_key H (D i)).trans (hk i)).symm.trans
      (hkey.trans ((same_key H (D j)).trans (hk j)))
  · intro i
    exact same_regime hH h1 hPQ _ (hg i).2.2.2.2.2
  · intro i _
    have hw := (hg i).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hPQ (zero_le_one.trans hH))
    have hH' := le_mul_of_one_le_left (zero_le_one.trans hH) (h1.trans hPQ)
    change fixedW (D i).row H (D i).w ≤ Q^e*H
    cases (D i).row <;> first | exact hw | exact hH'
  · intro Z hZ
    obtain ⟨d,σ,hσ,hq,hu,hw,hu',hw',hr,ht⟩ := hpoint Z hZ
    obtain ⟨k,hk'⟩ := sign_code s d σ hσ hq
    have hz : (d.key,k) ∈ S := ⟨d,rfl,⟨hk',hu,hw,hu',hw',hr⟩,Z,hZ,ht⟩
    obtain ⟨i,hi⟩ := φ.surjective ⟨(d.key,k),hz⟩
    have heq : (D i).key = d.key := (hk i).trans (congrArg (fun x : ↥S => x.val.1) hi)
    have htag : (φ i).val.2 = k := congrArg (fun x : ↥S => x.val.2) hi
    have hlevels := (hg i).1
    rw [htag] at hlevels
    exact ⟨i,transfer hP hH h2 hr (hg i).2.2.2.2.2 hu hk' hlevels heq.symm ht⟩

#print axioms Tag.sign_code
#print axioms Tag.finite_occupied
#print axioms left_cover_of_pointwise
end PaperII.SVChart
end

/-! II1339–1360. In sample time the velocity includes the signed spacing.
The section is measured from the unchanged original frame, even at time
zero. Only the determinant comparison is made on the moved relative path. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.SVChart

def gridChoice (r : Row) (u w σ δ : ℝ) : Choice :=
  ⟨r,u,w,fun i => σ*((i.val:ℝ)+1)*δ⟩

def SampleRates (K c : ℕ) (A P H : ℝ) (r : Row) (u w : ℝ) (x : ℝ → Gp) : Prop :=
  ∃ (v : ℝ → Gp) (b e db de : ℝ → ℝ),
    (∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt x
      (originalUpperBodyVelocity (x t) (v t)) (Set.Icc (0:ℝ) 4) t) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 4,
      |v t 0| ≤ P^c*max 1 u ∧ |v t 1| ≤ P^c*H ∧ |v t 2| ≤ P^c*H ∧
      |v t 3| ≤ P^c*H ∧ |v t 4| ≤ P^c*H ∧ |v t 5| ≤ P^c*max 1 w) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 4, |b t| ≤ P^c ∧ |e t| ≤ P^c ∧
      HasDerivWithinAt b (db t) (Set.Icc (0:ℝ) 4) t ∧
      HasDerivWithinAt e (de t) (Set.Icc (0:ℝ) 4) t) ∧
    RateClose r K P A H (r.band u w) (max 1 w)
      (fun t => movedRate (v t) (b t) (e t) (db t) (de t))

def ShortRates (K c : ℕ) (A P H : ℝ) (spacing : Row → ℝ) (f : ℝ → Gp) : Prop :=
  ∃ (r : Row) (u w : ℝ), 0 < spacing r ∧ spacing r * 4 ≤ H/2 ∧
    0 ≤ u ∧ 0 ≤ w ∧ u ≤ P^c*H ∧ w ≤ P^c*H ∧ r.regime (P^c) H u w ∧
    SampleRates K c A P H r u w (fun t => f (spacing r * t))

theorem node_room (r : Row) (i : Fin (r.cert.m - 1)) :
    (i.val:ℝ)+1 ∈ Set.Icc (0:ℝ) 4 := by
  have h := Cert.arities r.cert
  exact ⟨by positivity,by exact_mod_cast (show i.val+1 ≤ 4 by omega)⟩

theorem gauge_bound {b e C : ℝ} (hb : |b| ≤ C) (he : |e| ≤ C) : ‖gauge b e‖ ≤ C := by
  have hc := (abs_nonneg _).trans hb
  apply (pi_norm_le_iff_of_nonneg hc).mpr
  intro i
  fin_cases i <;> simp [gauge,Real.norm_eq_abs,hb,he,hc]

theorem moving_bound {b e P : ℝ} {c : ℕ} {z : Gp} (hP : 2 ≤ P)
    (hz : ‖z‖ ≤ 1/2) (hb : |b| ≤ P^c) (he : |e| ≤ P^c) : ‖moving z b e‖ ≤ P^(c+2) := by
  have h1 : 1 ≤ P^c := one_le_pow₀ (by linarith)
  have h2 : 4*P^c ≤ P^(c+2) := by
    rw [pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hg := gauge_bound (b:=-b) (e:=-e) ((abs_neg b).le.trans hb) ((abs_neg e).le.trans he)
  exact (prod_bound hz hg).trans (by linarith)

theorem at_zero (Z : CoefficientSpace 6) : originalUpperCoefficientPullback Z 0 = Z := by
  exact congrArg Prod.fst (RegularCorrectionDerivative.augmentedPullback_zero
    (show AugmentedState 6 from (Z,0)))

def originalGrid (r : Row) (x : ℝ → Gp) : Tuple (r.cert.m - 1) :=
  Fin.cases 0 (fun i => x ((i.val:ℝ)+1))

theorem original_window {Z : CoefficientSpace 6} {f : ℝ → Gp} {R H σ δ : ℝ}
    (h : DTrace R H Z σ f) (r : Row) (hd : 0 < δ) (hroom : δ*4 ≤ H/2) :
    Window R Z (originalGrid r (fun t => f (δ*t))) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · change ∀ α, |originalUpperCoefficientPullback Z 0 α| ≤ 2*R
    rw [at_zero]
    exact h.fixed
  · intro j
    have hj := node_room r j
    exact h.window _ ⟨mul_nonneg hd.le hj.1,(mul_le_mul_of_nonneg_left hj.2 hd.le).trans hroom⟩

#print axioms node_room
#print axioms gauge_bound
#print axioms moving_bound
#print axioms at_zero
#print axioms original_window
end PaperII.SVChart
end
