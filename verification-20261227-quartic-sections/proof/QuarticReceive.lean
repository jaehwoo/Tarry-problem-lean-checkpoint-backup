import QuarticIndex

/-! II5149–5165. Read off the exact original-anchor images of each
occupied positive dyadic level. A missing level and the zero exponent
are both paid by the common bounded window. -/
noncomputable section
open PaperI PaperII.LowDegrees PaperII.Anchors Finset MeasureTheory
open scoped Classical ENNReal
namespace PaperII.Quartic

variable {κ ι : Type} {Q Λ d₁ d₂ : ℝ} {t : ℕ}

def Valid (Q d : ℝ) (t : ℕ) (e : Option ℕ) :=
  Q^(-(t:ℝ)) ≤ height e ∧ height e ≤ Q^(t:ℝ) / d

def label (Q d : ℝ) (t : ℕ) (e : Option ℕ) : Tag 4 t Q d :=
  if h : 0 < e.getD 0 ∧ Valid Q d t e then
    .inl (.inr ⟨dyadic e,by rw [height_eq];exact ⟨h.2.1,fun _ => h.2.2⟩⟩)
  else .inl (.inl ())

theorem label_size {e : Option ℕ} (h : Valid Q d₂ t e) :
    size (label Q d₂ t e) = height e := by
  by_cases he : 0 < e.getD 0
  · rw [label,dif_pos ⟨he,h⟩]
    exact height_eq e
  · rw [label,dif_neg (fun hm => he hm.1)]
    simp [height, Nat.eq_zero_of_not_pos he,size]

def Event (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (sel : CoefficientSpace 4 → κ → Prop) (U : Set (CoefficientSpace 4))
    (R : CoefficientSpace 4 → ι → κ → Prop) (lev : ι → Option ℕ)
    (j : κ) (n : ℕ) : Set (CoefficientSpace 4) :=
  affineCoefficientMap 4 (c j) (B j) '' {F | F ∈ U ∧ sel F j ∧ ∃ i, R F i j ∧ lev i = some n}

def Tails (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (sel : CoefficientSpace 4 → κ → Prop) (U : Set (CoefficientSpace 4))
    (R : CoefficientSpace 4 → ι → κ → Prop) (lev : ι → Option ℕ)
    (Q : ℝ) (t : ℕ) : Prop :=
  ∀ j n, 0 < n → coefficientMeasure 4 (Event c B sel U R lev j n) ≤
    ENNReal.ofReal (Q^t * ((2:ℝ)^n)^(-(36:ℝ)))

private theorem occupied_card {J : Finset κ} {f : κ → ℕ} {z : ℕ → ι}
    {lev : ι → Option ℕ} {R : ι → κ → Prop} {V : ℝ}
    (hz : Set.InjOn z (↑(J.image f))) (hr : ∀ j ∈ J, R (z (f j)) j)
    (hs : ∀ e, let S := {i | lev i = e ∧ ∃ j, R i j}
      S.Finite ∧ (S.ncard : ℝ) ≤ V) (e : Option ℕ) :
    (((J.image f).filter (fun i => lev (z i) = e)).card : ℝ) ≤ V := by
  let I := (J.image f).filter (fun i => lev (z i) = e)
  have hin : Set.InjOn z (↑I) := hz.mono (fun _ hi => (mem_filter.mp hi).1)
  have hsub : (↑(I.image z) : Set ι) ⊆ {i | lev i = e ∧ ∃ j, R i j} := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact ⟨he,j,hr j hj⟩
  have hle := Set.ncard_le_ncard hsub (hs e).1
  have hcard (T : Finset ι) : (T : Set ι).ncard = T.card := by simp
  rw [hcard,card_image_of_injOn hin] at hle
  exact (Nat.cast_le.mpr hle).trans (hs e).2

theorem received_ordinary [Fintype κ]
    {c : κ → PhysicalSpace} {B : κ → Matrix (Fin 3) (Fin 3) ℝ}
    {sel : CoefficientSpace 4 → κ → Prop} {U : Set (CoefficientSpace 4)}
    {R : CoefficientSpace 4 → ι → κ → Prop} {lev : ι → Option ℕ}
    (hQ : 2 ≤ Q) (hd : 0 < d₁) (hd' : d₁ ≤ 1)
    (hvol : Tails c B sel U R lev Q t)
    (hcover : ∀ F ∈ U, ∀ j, sel F j → ∃ i, R F i j)
    (hvl : ∀ F ∈ U, ∀ j, sel F j → ∀ i, R F i j → Valid Q d₂ t (lev i))
    (hc : ∀ F ∈ U, ∀ i, ((univ.filter (R F i)).card : ℝ) ≤ Q^t*Λ * height (lev i))
    (hs : ∀ F ∈ U, ∀ e, let S := {i | lev i = e ∧ ∃ j, R F i j}
      S.Finite ∧ (S.ncard : ℝ) ≤ Q^t) :
    Ordinary c B sel U t Q Λ d₁ d₂ := by
  let E (j : κ) (z : Tag 4 t Q d₂) : Set (CoefficientSpace 4) :=
    match z with
    | .inl (.inr i) => if 0 < i.val then Event c B sel U R lev j i.val.toNat else ∅
    | _ => ∅
  refine ⟨E,?_,?_⟩
  · intro j z _
    rcases z with ((_ | i) | a)
    · simp [E]
    · change coefficientMeasure 4 (if 0 < i.val then Event c B sel U R lev j i.val.toNat else ∅) ≤ _
      split
      · rename_i hi
        have h := hvol j i.val.toNat (by omega)
        simpa only [decay,regularExponent,shell,← zpow_natCast,Int.toNat_of_nonneg hi.le] using h
      · simp
    · simp [E]
  intro F hF
  let J := univ.filter (sel F)
  by_cases hJ : J.Nonempty
  · obtain ⟨f,z,hz,hr⟩ := enumerate J (R F) hJ
      (fun j hj => hcover F hF j (mem_filter.mp hj).2)
    let e := fun i => lev (z i)
    have he (i) (hi : i ∈ J.image f) : Valid Q d₂ t (e i) := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact hvl F hF j (mem_filter.mp hj).2 _ (hr j hj)
    refine ⟨f,fun i => label Q d₂ t (e i),?_,?_,?_⟩
    · intro j hj hn
      change label Q d₂ t (e (f j)) ≠ _ at hn
      by_cases hh : 0 < (e (f j)).getD 0
      · have hm := he (f j) (mem_image_of_mem _ hj)
        change affineCoefficientMap 4 (c j) (B j) F ∈ E j (label Q d₂ t (e (f j)))
        rw [label,dif_pos ⟨hh,hm⟩]
        have hh' : 0 < dyadic (e (f j)) := Int.ofNat_pos.mpr hh
        simp only [E,if_pos hh']
        refine ⟨F,⟨hF,(mem_filter.mp hj).2,z (f j),hr j hj,?_⟩,rfl⟩
        change e (f j) = some (dyadic (e (f j))).toNat
        cases heq : e (f j) <;> simp [heq,dyadic] at hh ⊢
      · exact False.elim (hn (by rw [label,dif_neg (fun hv => hh hv.1)]))
    · intro i hi
      rw [label_size (he i hi)]
      refine le_trans ?_ (hc F hF (z i))
      apply Nat.cast_le.mpr
      apply card_le_card
      intro j hj
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_univ _,hij ▸ hr j hj⟩
    · exact index_resources (e:=e) hQ hd hd' (fun i hi => label_size (he i hi))
        (occupied_card (z:=z) (lev:=lev) (R:=R F) hz hr (hs F hF))
  · have he : univ.filter (sel F) = ∅ := not_nonempty_iff_eq_empty.mp hJ
    refine ⟨fun _ => 0,fun _ => .inl (.inl ()),?_,?_,?_⟩
    · simp [he]
    · simp [he]
    · refine index_resources (e:=fun _ => none) hQ hd hd' ?_ ?_
      · simp [he]
      · simp only [he,image_empty,filter_empty,card_empty,Nat.cast_zero]
        exact fun _ => pow_nonneg (by linarith) _

#print axioms label_size
#print axioms received_ordinary
end PaperII.Quartic
