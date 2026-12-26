import Lemma43
import QuarticLog
import AnchorOrdinary

/-! Pass from the actual labels of the common allocation to finite
indices after fixing the phase. Only occupied pieces are numbered.
Repeated labels at the same representative are kept. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperII.LowDegrees PaperII.Anchors Finset MeasureTheory
open scoped Classical ENNReal
namespace PaperII.Quartic
variable {κ ι : Type}

theorem enumerate (J : Finset κ) (R : ι → κ → Prop) (hj : J.Nonempty)
    (h : ∀ j ∈ J, ∃ i, R i j) :
    ∃ (f : κ → ℕ) (z : ℕ → ι), Set.InjOn z (↑(J.image f)) ∧
      ∀ j ∈ J, R (z (f j)) j := by
  obtain ⟨j,hj⟩ := hj
  obtain ⟨i,_⟩ := h j hj
  letI : Nonempty ι := ⟨i⟩
  choose! v hv using h
  let T := J.image v
  letI : Nonempty ↥T := ⟨⟨v j,mem_image_of_mem _ hj⟩⟩
  let e : ↥T → ℕ := fun u => (Fintype.equivFin ↥T u).val
  have hin : Function.Injective e := fun _ _ he =>
    (Fintype.equivFin ↥T).injective (Fin.ext he)
  let f : κ → ℕ := fun u => if hu : u ∈ J then e ⟨v u,mem_image_of_mem _ hu⟩ else 0
  let z : ℕ → ι := fun n => (Function.invFun e n).val
  have hz (u) (hu : u ∈ J) : z (f u) = v u := by
    simp only [f,dif_pos hu,z,Function.leftInverse_invFun hin _]
  refine ⟨f,z,?_,fun u hu => by rw [hz u hu];exact hv u hu⟩
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  rw [hz u hu,hz w hw]
  intro he
  simp only [f,dif_pos hu,dif_pos hw]
  exact congrArg e (Subtype.ext he)

def height (e : Option ℕ) := (2:ℝ)^(e.getD 0)
def kind (e : Option ℕ) : Fin 3 := if e.isSome then 1 else 0
def dyadic (e : Option ℕ) : ℤ := (e.getD 0 : ℕ)

theorem height_eq (e : Option ℕ) : shell (dyadic e) = height e := by
  simp [shell,dyadic,height]

theorem index_resources {I : Finset ℕ} {Q d : ℝ} {t : ℕ} {e : ℕ → Option ℕ}
    {s : ℕ → ℝ} (hQ : 2 ≤ Q) (hd : 0 < d) (hd' : d ≤ 1)
    (he : ∀ i ∈ I, s i = height (e i))
    (hcount : ∀ m, ((I.filter (fun i => e i = m)).card : ℝ) ≤ Q^t) :
    Resources I s t 4 Q d := by
  have h1 : 1 ≤ Q := by linarith
  refine ⟨fun i => kind (e i),fun i => dyadic (e i),?_,?_⟩
  · intro i hi
    rw [he i hi,height_eq]
    refine ⟨(Real.rpow_le_one_of_one_le_of_nonpos h1 (by simp)).trans
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)),?_,?_⟩
    · change kind (e i) = 0 → dyadic (e i) = 0
      cases e i <;> simp [kind,dyadic]
    · change height (e i)^scalePower 4 (kind (e i)) ≤ height (e i)
      have ht (m : Option ℕ) : scalePower 4 (kind m) = 1 := by
        cases m <;> norm_num [kind,scalePower] <;> decide
      rw [ht,Real.rpow_one]
  · intro j n
    let J := I.filter (fun i => kind (e i) = j ∧ dyadic (e i) = n)
    have hJ : (J.card : ℝ) ≤ Q^t := by
      by_cases h : J.Nonempty
      · obtain ⟨x,hx⟩ := h
        obtain ⟨_,hj,hn⟩ := mem_filter.mp hx
        refine le_trans ?_ (hcount (e x))
        apply Nat.cast_le.mpr
        apply card_le_card
        intro i hi
        obtain ⟨hi',hj',hn'⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨hi',?_⟩
        have h1 := hj'.trans hj.symm
        have h2 := hn'.trans hn.symm
        have heq (r s : Option ℕ) (hr : kind r = kind s) (hs : dyadic r = dyadic s) : r = s := by
          cases r <;> cases s <;> simp [kind,dyadic] at hr hs ⊢; tauto
        exact heq _ _ h1 h2
      · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
        exact pow_nonneg (by linarith) _
    exact hJ.trans (le_mul_of_one_le_right (pow_nonneg (by linarith) _) (one_le_pow₀ (lg_one hQ hd hd')))

#print axioms enumerate
#print axioms index_resources
end PaperII.Quartic
