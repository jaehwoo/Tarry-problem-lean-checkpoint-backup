import VTagBox

/-! II1106–1152. The active dyadic indices, one spacing per row and
the sign of the section suffice to assemble the sampling cover. -/
noncomputable section
open PaperI
namespace PaperII.VChart

def PointwiseLeft (K f b c a : ℕ) (A P H : ℝ) (U : Set (CoefficientSpace 5)) : Prop :=
  ∃ spacing : Row → ℝ, ∀ Z ∈ U, ∃ (d : Choice) (σ : ℝ),
    σ*σ = 1 ∧ (∀ i, d.q i = σ*((i.val:ℝ)+1)*spacing d.row) ∧
    0 ≤ d.u ∧ 0 ≤ d.w ∧ d.u ≤ P^c*H ∧ d.w ≤ P^c*H ∧
    d.row.regime (P^c) H d.u d.w ∧ LeftWitness d K f b a A P H Z

namespace Tag
variable {K f b c a : ℕ} {A P H : ℝ} {U : Set (CoefficientSpace 5)}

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
    (U : Set (CoefficientSpace 5)) : Set Code :=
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

theorem left_cover_of_pointwise {K f b c e a : ℕ} {A P Q H : ℝ} {U : Set (CoefficientSpace 5)}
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
end PaperII.VChart
