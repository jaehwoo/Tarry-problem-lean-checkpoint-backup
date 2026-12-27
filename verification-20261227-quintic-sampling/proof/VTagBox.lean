import VTagScale
import VLeftData

/-! II1106–1152. The unindexed first-shear width can cost H, as can
the unindexed terminal width. Set those widths to H. On mixedSmall
keep an actual pair, even when the two dyadic indices are equal. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.VChart.Tag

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

theorem transfer {P H A : ℝ} {b c a K f : ℕ} {x : CoefficientSpace 5}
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
end PaperII.VChart.Tag
