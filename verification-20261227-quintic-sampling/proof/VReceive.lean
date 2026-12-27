import DJoin

/-! II1092–1099 and II1154. Keep the original labels. A bounded piece
and level zero both use the single bounded window. The normalization
of the positive levels is specific to the stronger d-chart estimate. -/
noncomputable section
open PaperI PaperII.LowDegrees PaperII.Anchors PaperII.Quartic Finset MeasureTheory
open scoped Classical ENNReal
namespace PaperII.VChart

variable {κ ι : Type} {Q Λ d₁ : ℝ} {t : ℕ}

def Event (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (sel : CoefficientSpace 5 → κ → Prop) (U : Set (CoefficientSpace 5))
    (R : CoefficientSpace 5 → ι → κ → Prop) (lev : ι → Option ℕ)
    (j : κ) (n : ℕ) : Set (CoefficientSpace 5) :=
  affineCoefficientMap 5 (c j) (B j) '' {F | F ∈ U ∧ sel F j ∧ ∃ i, R F i j ∧ lev i = some n}

def Tails (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (sel : CoefficientSpace 5 → κ → Prop) (U : Set (CoefficientSpace 5))
    (R : CoefficientSpace 5 → ι → κ → Prop) (lev : ι → Option ℕ)
    (Q : ℝ) (t : ℕ) : Prop :=
  ∀ j n, 0 < n → coefficientMeasure 5 (VChart.Event c B sel U R lev j n) ≤
    ENNReal.ofReal (Q^t * ((2:ℝ)^n)^(-(89:ℝ)))

def Levels [Fintype κ] (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (sel : CoefficientSpace 5 → κ → Prop) (U : Set (CoefficientSpace 5))
    (t : ℕ) (P Λ d₁ : ℝ) : Prop :=
  ∃ E : κ → ℕ → Set (CoefficientSpace 5),
    (∀ j n, 0 < n → coefficientMeasure 5 (E j n) ≤
      ENNReal.ofReal (P^t * ((2:ℝ)^n)^(-(89:ℝ)))) ∧
    ∀ F ∈ U, ∃ (f : κ → ℕ) (z : ℕ → ℕ),
      let J := univ.filter (sel F)
      (∀ j ∈ J, 0 < z (f j) → affineCoefficientMap 5 (c j) (B j) F ∈ E j (z (f j))) ∧
      (∀ i ∈ J.image f, ((J.filter (fun j => f j = i)).card : ℝ) ≤ P^t*Λ * (2:ℝ)^(z i)) ∧
      Resources (J.image f) (fun i => (2:ℝ)^(z i)) t 5 P d₁

theorem occupied_card {J : Finset κ} {f : κ → ℕ} {z : ℕ → ι}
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

theorem curve_resources {I : Finset ℕ} {e : ℕ → Option ℕ}
    (hQ : 2 ≤ Q) (hd : 0 < d₁) (hd' : d₁ ≤ 1)
    (hc : ∀ m, ((I.filter (fun i => e i = m)).card : ℝ) ≤ Q^t) :
    Resources I (fun i => height (e i)) t 5 Q d₁ := by
  simpa [Resources,scalePower] using
    (index_resources (e:=e) (s:=fun i => height (e i)) hQ hd hd' (fun i _ => rfl) hc)

theorem received_levels [Fintype κ]
    {c : κ → PhysicalSpace} {B : κ → Matrix (Fin 3) (Fin 3) ℝ}
    {sel : CoefficientSpace 5 → κ → Prop} {U : Set (CoefficientSpace 5)}
    {R : CoefficientSpace 5 → ι → κ → Prop} {lev : ι → Option ℕ}
    (hQ : 2 ≤ Q) (hd : 0 < d₁) (hd' : d₁ ≤ 1)
    (hvol : VChart.Tails c B sel U R lev Q t)
    (hcover : ∀ F ∈ U, ∀ j, sel F j → ∃ i, R F i j)
    (hc : ∀ F ∈ U, ∀ i, ((univ.filter (R F i)).card : ℝ) ≤ Q^t*Λ * height (lev i))
    (hs : ∀ F ∈ U, ∀ e, let S := {i | lev i = e ∧ ∃ j, R F i j}
      S.Finite ∧ (S.ncard : ℝ) ≤ Q^t) :
    Levels c B sel U t Q Λ d₁ := by
  refine ⟨VChart.Event c B sel U R lev,hvol,?_⟩
  intro F hF
  let J := univ.filter (sel F)
  by_cases hJ : J.Nonempty
  · obtain ⟨f,z,hz,hr⟩ := enumerate J (R F) hJ
      (fun j hj => hcover F hF j (mem_filter.mp hj).2)
    let e := fun i => lev (z i)
    refine ⟨f,fun i => (e i).getD 0,?_,?_,?_⟩
    · intro j hj hn
      refine ⟨F,⟨hF,(mem_filter.mp hj).2,z (f j),hr j hj,?_⟩,rfl⟩
      change e (f j) = some ((e (f j)).getD 0)
      change 0 < (e (f j)).getD 0 at hn
      cases heq : e (f j) <;> simp [heq] at hn ⊢
    · intro i _
      refine le_trans ?_ (hc F hF (z i))
      apply Nat.cast_le.mpr
      apply card_le_card
      intro j hj
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_univ _,hij ▸ hr j hj⟩
    · exact curve_resources (e:=e) hQ hd hd'
        (occupied_card (z:=z) (lev:=lev) (R:=R F) hz hr (hs F hF))
  · have he : univ.filter (sel F) = ∅ := not_nonempty_iff_eq_empty.mp hJ
    refine ⟨fun _ => 0,fun _ => 0,?_,?_,?_⟩
    · simp [he]
    · simp [he]
    · refine curve_resources (e:=fun _ => none) hQ hd hd' ?_
      simp only [he,image_empty,filter_empty,card_empty,Nat.cast_zero]
      exact fun _ => pow_nonneg (by linarith) _

#print axioms occupied_card
#print axioms curve_resources
#print axioms received_levels
end PaperII.VChart
