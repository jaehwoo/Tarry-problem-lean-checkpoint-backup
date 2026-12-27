import DActualCover

/-! II785 with I1406. A lower bound at the specified deletion rules out
the secondary tests. The full mode still has priority at its closed cut. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical
namespace PaperII.DChart

variable {P δ τ β : ℝ} {T : Parameters 4} {r m a b v : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem pivot_residual_le (k b : ℕ) {n : ℕ} (hP : 2 ≤ P) (hrank : a ≤ n) :
    residualCut k (P^n) ((P^b)⁻¹) ≤ (P^a)⁻¹ := by
  have h1 : 1 ≤ P := by linarith
  have hK : 1 ≤ P^n := one_le_pow₀ h1
  have hK' := zero_lt_one.trans_le hK
  have hb : 0 < (P^b)⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans_le h1) _)
  have hb' : (P^b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have ht := fixed_thresholds k hK hb hb'
  refine le_trans ?_ (inv_anti₀ (pow_pos (zero_lt_one.trans_le h1) _)
    (pow_le_pow_right₀ h1 hrank))
  apply le_of_mul_le_mul_left _ hK'
  rw [mul_inv_cancel₀ hK'.ne']
  exact ht.mu_small.trans (ht.nu_small.trans ((margin_small k hK).trans (by norm_num)))

theorem pivot_tests
    (hres : Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A)
    (x : Input 4) (i : Mode 4) (hx : x ∈ A.E i) :
    modeEligible (P^T.rank) ((P^b)⁻¹) (current x) i := by
  have h := (A.legal i x hx).2.2.1
  rw [hres.chart] at h
  exact h

theorem pivot_inr
    (hres : Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A)
    (x : Input 4) (hp : residualCut 4 (P^T.rank) ((P^b)⁻¹) ≤ pivotMin (current x) 3)
    (t : Five 4) (hx : x ∈ A.E (.inr t)) :
    t.1.index = 3 ∧
      augmentedOrbitSingularValues 4 (current x) 5 < fullCut 4 (P^T.rank) ((P^b)⁻¹) := by
  have h := pivot_tests hres x _ hx
  rcases t with ⟨c,l⟩
  cases c with
  | D => exact ⟨rfl,h.1⟩
  | Tz => exact False.elim ((not_lt.mpr hp) h.1.2)
  | A => exact False.elim ((not_lt.mpr hp) h.1.1.2)
  | Ty => exact False.elim ((not_lt.mpr hp) h.1.1.2)

theorem pivot_mode (hP : 2 ≤ P) (hrank : a ≤ T.rank)
    (hres : Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A)
    (x : Input 4) (hp : (P^a)⁻¹ ≤ pivotMin (current x) 3)
    (t : Five 4) (hx : x ∈ A.E (.inr t)) : t.1.index = 3 :=
  (pivot_inr hres x ((pivot_residual_le 4 b hP hrank).trans hp) t hx).1

theorem pivot_split (hP : 2 ≤ P) (hrank : a ≤ T.rank)
    (hres : Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A)
    (x : Input 4) (hp : (P^a)⁻¹ ≤ pivotMin (current x) 3)
    (hd : x ∈ domain 4 (P^a) (P^(a+1)*δ⁻¹)) :
    ((∃ f : Six 4, x ∈ A.E (.inl f)) ↔
      fullCut 4 (P^T.rank) ((P^b)⁻¹) ≤ augmentedOrbitSingularValues 4 (current x) 5) ∧
    ((∃ t : Five 4, t.1.index = 3 ∧ x ∈ A.E (.inr t)) ↔
      augmentedOrbitSingularValues 4 (current x) 5 < fullCut 4 (P^T.rank) ((P^b)⁻¹)) := by
  have hd' := pivot_inr hres x ((pivot_residual_le 4 b hP hrank).trans hp)
  have he := ((A.unique x).mp hd).exists
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨f,hf⟩
    exact pivot_tests hres x _ hf
  · intro h
    rcases he with ⟨f|t,hx⟩
    · exact ⟨f,hx⟩
    · exact False.elim ((not_lt.mpr h) (hd' t hx).2)
  · rintro ⟨t,_,ht⟩
    exact (hd' t ht).2
  · intro h
    rcases he with ⟨f|t,hx⟩
    · exact False.elim ((not_lt.mpr (show fullCut 4 (P^T.rank) ((P^b)⁻¹) ≤
        augmentedOrbitSingularValues 4 (current x) 5 from pivot_tests hres x _ hx)) h)
    · exact ⟨t,(hd' t hx).1,hx⟩

#print axioms pivot_residual_le
#print axioms pivot_tests
#print axioms pivot_inr
#print axioms pivot_mode
#print axioms pivot_split
end PaperII.DChart
