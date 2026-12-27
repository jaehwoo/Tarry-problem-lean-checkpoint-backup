import TJointD
import DAllocatedTail

/-! The regular d branch of the joint assignment. Reuse the
seven-row stopped estimates and all the original volume bounds.
The only change at the selected label is the larger list of jets. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.DChart
open scoped Classical
namespace PaperII.FChart
section Cover
variable {κ ρ : Type} {r : ℕ}

theorem joint_d_cover {k e E : ℕ} {P Q δ τ β : ℝ} {T : Parameters 4}
    {m a b v : ℕ} {F : Charts T r a P δ} {A : Universal F (P^a)}
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {S : Set (CoefficientSpace 4)} {sub : CoefficientSpace 4 → κ → Prop} {j : κ}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hr : 1 ≤ r) (hU : 0 ≤ T.width)
    (hres : Result T (jointAgenda 4) r m a b v 24 τ β P δ F A)
    (hd : ∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y)
    (hE : needed k T.chartPower * 24 ≤ E)
    (hH : P^(needed k T.chartPower * 24) ≤ (2:ℝ)^e) :
    let n := needed k T.chartPower
    LeftCover k T.grid (boxPower n) E (n*24+2) (diagPower n+2) P Q
      ((2:ℝ)^e) (rqPart A q ℓ g S sub j e) := by
  intro n
  rw [pow_mul] at hH
  have hn : k+13 ≤ n := le_max_left _ _
  have h8 : 8 ≤ P^n := calc
    _ ≤ P^3 := (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hP _)
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hu : |T.width| ≤ P^n :=
    (abs_of_nonneg hU).le.trans (significant_width hres.compare hP (le_max_right _ _))
  have hK : 1 ≤ P^T.grid := one_le_pow₀ (by linarith)
  have hst : LongPoints (P^T.grid) T.width (P^n) r e := actual_long_points hP hK hU hr hres.compare hH
  have hsel := selected_of_branch A q ℓ g S sub j e hd
  apply rates_to_cover hP hQ (one_le_pow₀ (by norm_num))
    (by omega : 1 ≤ n*24) hE (stepSize (P^n) ((2:ℝ)^e))
  rintro _ ⟨Y,hY,rfl⟩
  obtain ⟨z,l,hz,hx,he⟩ := hsel Y hY
  obtain ⟨σ,f,ψ,ht,hs,_⟩ := actual_d_jet_slot_joint A
    (FollowLabel.diagonalState (ℓ (q j)) Y) (g j) z l e m hK hz (hres.roster z).1 hx he
  rw [representative_pullback] at ht
  exact ⟨σ,f,ht,hs.from_stop hz hr ht.sign hP rfl h8 hu hH hn hst⟩
end Cover

theorem joint_d_tail (T : Parameters 4) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P Q δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ),
      2 ≤ P → P ≤ Q → Result T (jointAgenda 4) r m a b v 24 τ β P δ F A →
      (∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) →
      ∀ e : ℕ, coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(36:ℝ))) := by
  obtain ⟨k,hk⟩ := uniform_stability
  let n := needed k T.chartPower
  obtain ⟨β₀,hsh⟩ := left_to_sheets (n*24+2)
  obtain ⟨E₀,hvol⟩ := uniform_tail T.grid a (boxPower n) (n*24) 0 β₀ le_rfl
  let E := max (max E₀ (n*24)) ⌈106*(diagPower n+2) + k⌉₊
  have hE : E₀ ≤ E := le_trans (le_max_left _ _) (le_max_left _ _)
  have he : n*24 ≤ E := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK : 106*(diagPower n+2) + k ≤ (E:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨6+E*32,?_⟩
  intro κ ρ P Q δ F A q ℓ g S sub j hP hQ hres hd e
  refine hvol E hE P Q hP hQ A (ℓ (q j)) (g j) e _ ?_ ?_
  · rintro _ ⟨Y,hY,rfl⟩
    have hm := hY.2.2
    rw [FollowLabel.phase_eq] at hm
    exact hm
  · intro hH
    have ha : 0 ≤ diagPower n + 2 := by unfold diagPower; positivity
    exact hsh hk hP hQ ha hK (by positivity) le_rfl
      (joint_d_cover hP hQ hr hU hres hd he hH.le)

#print axioms joint_d_cover
#print axioms joint_d_tail
end PaperII.FChart
