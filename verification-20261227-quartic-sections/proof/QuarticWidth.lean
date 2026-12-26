import QuarticCover
import AnchorOrdinary

/-! II2971–2980 and II5152–5158. Pass from the actual label covers
and individual coefficient estimates to ordinary grouped incidence.
The dyadic width counts the occupied pieces, while the coefficient
event is indexed by both area and aspect. -/
noncomputable section
open PaperI PaperII.LowDegrees PaperII.Anchors MeasureTheory Finset
open scoped Classical ENNReal
namespace PaperII.Quartic

variable {κ : Type} [Fintype κ] {c : κ → PhysicalSpace}
    {B : κ → Matrix (Fin 3) (Fin 3) ℝ}
    {sel : CoefficientSpace 4 → κ → Prop} {U : Set (CoefficientSpace 4)}
    {t : ℕ} {P Λ d₁ d₂ : ℝ}

theorem surface_ordinary (hP : 2 ≤ P) (hd : 0 < d₁) (hd' : d₁ ≤ 1)
    (h : Surface c B sel U t P Λ) : Ordinary c B sel U t P Λ d₁ d₂ := by
  obtain ⟨A,E,hA,hcost,hcert,hcover⟩ := h
  let V (j : κ) (z : Tag 4 t P d₂) : Set (CoefficientSpace 4) :=
    match z with
    | .inl _ => ∅
    | .inr a => if 0 ≤ a.val.2 then E j a.val.1 a.val.2 else ∅
  have hP1 : 1 ≤ P := by linarith
  have hL : 1 ≤ 1+Real.log P+Real.log d₁⁻¹ := by
    linarith [Real.log_nonneg hP1,Real.log_nonneg ((one_le_inv₀ hd).mpr hd')]
  refine ⟨V,?_,?_⟩
  · intro j z _
    rcases z with y|a
    · simp [V]
    by_cases hn : 0 ≤ a.val.2
    · have hu := exhaustion (shell_pos _) (aspect_lower hn) hA (hcert j a.val.1 a.val.2 hn)
      have hm := mul_le_mul_of_nonneg_right hcost (show 0 ≤ tail (shell a.val.1) (shell a.val.2)
        from mul_nonneg (Real.rpow_nonneg (shell_pos _).le _) (Real.rpow_nonneg (shell_pos _).le _))
      simp only [V,if_pos hn]
      exact hu.trans (ENNReal.ofReal_le_ofReal hm)
    · simp [V,hn]
  intro F hF
  obtain ⟨I,l,w,C,hdata,hw,hinc⟩ := hcover F hF
  let J := univ.filter (sel F)
  let belongs (j : κ) (i : ℕ) :=
    affineCoefficientMap 4 (c j) (B j) F ∈ E j (l i+w i) (l i-w i)
  obtain ⟨f,he,hsub,hcard,hm⟩ := select_cover J I C w belongs
    (fun j hj => hinc j (mem_filter.mp hj).2)
  have hs (i : ℕ) (hi : i ∈ I) :=
    width_scales hP (hdata i hi).1 (hdata i hi).2.1
  let z (i : ℕ) : Tag 4 t P d₂ :=
    if hi : i ∈ I then .inr ⟨(l i+w i,l i-w i), (hs i hi).2.1, (hs i hi).2.2.1⟩
    else .inl (.inl ())
  have hz (i : ℕ) (hi : i ∈ I) : size (z i) = shell (l i + w i) := by
    simp [z,hi,size]
  refine ⟨f,z,?_,?_,?_⟩
  · intro j hj _
    have hi := hsub (mem_image_of_mem f hj)
    have hn := sub_nonneg.mpr (hdata (f j) hi).1
    simpa only [z,dif_pos hi,V,if_pos hn,belongs] using he j hj
  · intro i hi
    have hi' := hsub hi
    rw [hz i hi',(hs i hi').2.2.2.2.1]
    exact (Nat.cast_le.mpr (hcard i)).trans (hdata i hi').2.2
  · refine ⟨fun _ => 2,w,?_,?_⟩
    · intro i hi
      have hi' := hsub hi
      refine ⟨(hs i hi').1, fun hh => False.elim ((by decide : (2:Fin 3) ≠ 0) hh), ?_⟩
      change shell (w i) ^ (2:ℝ) ≤ size (z i)
      exact (hs i hi').2.2.2.1.trans_eq (hz i hi').symm
    · intro j n
      have hf : ((J.image f).filter (fun i => (2:Fin 3) = j ∧ w i = n)) ⊆
          ((J.image f).filter (fun i => w i = n)) := by
        intro i hi
        obtain ⟨hi,_,hn⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi,hn⟩
      refine le_trans (Nat.cast_le.mpr ((card_le_card hf).trans (hm n))) ?_
      exact (hw n).trans (le_mul_of_one_le_right (pow_nonneg (by linarith) _) (one_le_pow₀ hL))

#print axioms surface_ordinary
end PaperII.Quartic
