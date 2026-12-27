import AYReuseSlot
import TActual

/-! Reuse the regular d and Tz estimates with the same nine-entry
preparation and the same assignment as the significant-A chart.
Each branch reads its own sublist of jets on the selected slot. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.DChart
open scoped Classical
namespace PaperII.YChart.Reuse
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

section Tz
open Set RegularIntervalPreparation
open PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection
open PaperII.FChart (chartPart)

variable {P δ τ β : ℝ} {T : Parameters 4} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem joint_tz_assigned (hres : Result T (jointAgenda 4) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P) (hrank : a ≤ T.rank) (hacc : (P^v)⁻¹ ≤ ChartSelection.margin 4 (P^a) / 8)
    (b : Five 4) (hb : b.1 = .Tz) (l : (F b).Labels) (S : AugmentedState 4) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v+T.chartPower ≤ n)
    (hU : 0 ≤ T.width) (hbnd : 5*T.chartPower ≤ n) :
    ∃ (p : PaperII.FChart.RefRates) (σ : ℝ), PaperII.FChart.PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ
      (originalUpperCoefficientPullback S.1 z) ∧ σ*σ = 1 ∧
      |p.a| ≤ P^n ∧ |p.c| ≤ P^n ∧ |p.d| ≤ P^n ∧
      (1 ≤ P^n*|p.a| ∨ 1 ≤ P^n*|p.c|) := by
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb5 : b.1.index = 5 := by rw [hb]; rfl
  have hB : (P^T.chartPower)^5 ≤ P^n := by
    rw [← pow_mul,Nat.mul_comm]
    exact pow_le_pow_right₀ hp hbnd
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_f_jet_slot A S z b l e m hK hb5
    (hres.roster b).1 hx he
  obtain ⟨hpath,ha,hc,hd⟩ := hs.path_input ht hb5 hr hK hU hres.compare hB
  refine ⟨_,σ,hpath,ht.sign,ha,hc,hd,?_⟩
  obtain ⟨_,_,_,u,_,_,_,_,_,_,_,_,h0,hψ0,_⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  exact (PaperII.FChart.original_significant hres hP hrank hacc b hb l (input S z) hx e he hH
    hr hjet hn hu hs0).1

#print axioms joint_tz_assigned

end Tz

open PaperII.FChart (chartPart split_positive_level spare_decay short_event realized_bound)
section Event

variable {κ ρ : Type} {P δ τ β : ℝ} {T : Parameters 4} {r m a b v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem joint_tz_chart (hres : Result T (jointAgenda 4) r m a b v γ τ β P δ F A)
    (hP : 2 ≤ P) (hrank : a ≤ T.rank) (hacc : (P^v)⁻¹ ≤ ChartSelection.margin 4 (P^a) / 8)
    (hr : 1 ≤ r) (hU : 0 ≤ T.width) (hn : v+T.chartPower ≤ n)
    (hbnd : 5*T.chartPower ≤ n)
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp} {S : Set (CoefficientSpace 4)}
    {sub : CoefficientSpace 4 → κ → Prop} {j : κ} {e : ℕ}
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e)
    {J : CoefficientSpace 4} (hz : J ∈ chartPart A q ℓ g S sub j e .Tz) :
    ∃ (p : PaperII.FChart.RefRates) (σ : ℝ), PaperII.FChart.PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ J ∧
      σ*σ = 1 ∧ |p.a| ≤ P^n ∧ |p.c| ≤ P^n ∧ |p.d| ≤ P^n ∧
      (1 ≤ P^n*|p.a| ∨ 1 ≤ P^n*|p.c|) := by
  obtain ⟨Y,⟨_,⟨_,z,hz,hx'⟩,⟨_,t,l⟩,⟨_,hx⟩,he⟩,rfl⟩ := hz
  have hm := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  have h := joint_tz_assigned hres hP hrank hacc z hz l (FollowLabel.diagonalState (ℓ (q j)) Y)
    (g j) hx e he hH hr hjet hn hU hbnd
  rw [representative_pullback] at h
  exact h

#print axioms joint_tz_chart

end Event

open MeasureTheory

theorem adjoin_d (T : Parameters 4) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P Q δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ),
      2 ≤ P → P ≤ Q → Result T (jointAgenda 4) r m a b v 24 τ β P δ F A →
      ∀ (e : ℕ) (M : ENNReal), let V := chartPart A q ℓ g S sub j e
        coefficientMeasure 4 (V .Tz) ≤ M →
        coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
          ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(36:ℝ))) + M +
            coefficientMeasure 4 (V .A) + coefficientMeasure 4 (V .Ty) := by
  obtain ⟨s,ht⟩ := joint_d_tail T hU r m a b v hr τ β
  refine ⟨s,?_⟩
  intro κ ρ P Q δ F A q ℓ g S sub j hP hQ hres e M V hm
  have hd : coefficientMeasure 4 (V .D) ≤
      ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(36:ℝ))) := by
    unfold V chartPart
    apply ht q ℓ g S _ j hP hQ hres _ e
    rintro Y _ ⟨_,z,hz,hx⟩
    exact ⟨z,by rw [hz]; rfl,hx⟩
  rw [split_positive_level A q ℓ g S sub j e]
  refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
  refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
  exact (measure_union_le _ _).trans (add_le_add hd hm)

#print axioms adjoin_d


def TzLongBound (T : Parameters 4) (r a v : ℕ) : Prop :=
  ∃ s d : ℕ, ∀ {κ ρ : Type} {P δ τ β : ℝ} {m b : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 4) r m a b v 24 τ β P δ F A → P^d ≤ (2:ℝ)^e →
      coefficientMeasure 4 (chartPart A q ℓ g S sub j e .Tz) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(657:ℝ)/17))

theorem joint_tz_long (T : Parameters 4) (r a v : ℕ)
    (hr : 1 ≤ r) (hrank : a ≤ T.rank) (hU : 0 ≤ T.width)
    (hacc : ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ ChartSelection.margin 4 (P^a) / 8) :
    TzLongBound T r a v := by
  obtain ⟨n,s,hn,hs⟩ := realized_bound T.grid (v+5*T.chartPower)
  let d := n + T.longPower + (2*T.chartPower+v)
  refine ⟨s,d,?_⟩
  intro κ ρ P δ τ β m b F A q ℓ g S sub j e hP hres hH
  have hp : 1 ≤ P := by linarith
  have hpow (k : ℕ) (hk : k ≤ d) := (pow_le_pow_right₀ hp hk).trans hH
  have hn' : v+T.chartPower ≤ n := by omega
  have hn'' : 5*T.chartPower ≤ n := by omega
  have hl := hpow T.longPower (by unfold d; omega)
  have hj := hpow (2*T.chartPower+v) (by unfold d; omega)
  apply hs hP (hpow n (by unfold d; omega))
  intro J hJ
  exact joint_tz_chart hres hP hrank (hacc P hP) hr hU hn' hn'' hl hj hJ

#print axioms joint_tz_long

private theorem combined_loss {P H : ℝ} {s t n : ℕ}
    (hp : 2 ≤ P) (hh : 1 ≤ H) (hs : s ≤ n) (ht : t ≤ n) :
    ENNReal.ofReal (P^s * H^(-(36:ℝ))) + ENNReal.ofReal (P^t * H^(-(657:ℝ)/17)) ≤
      ENNReal.ofReal (P^(n+1) * H^(-(36:ℝ))) := by
  have hp1 : 1 ≤ P := by linarith
  have hz := (spare_decay (p:=36) hh (by norm_num)).2
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ P^s * H^(-(36:ℝ)) + P^t * H^(-(36:ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = (P^s + P^t) * H^(-(36:ℝ)) := by ring
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [pow_le_pow_right₀ hp1 hs,pow_le_pow_right₀ hp1 ht,
          mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ P^n)]) (by positivity)

theorem combined_levels (T : Parameters 4) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) (hrank : a ≤ T.rank)
    (hacc : ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ ChartSelection.margin 4 (P^a) / 8) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e : ℕ),
      2 ≤ P → Result T (jointAgenda 4) r m a b v 24 τ β P δ F A →
      let V := chartPart A q ℓ g S sub j e
      coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(36:ℝ))) +
          coefficientMeasure 4 (V .A) + coefficientMeasure 4 (V .Ty) := by
  obtain ⟨t,d,hz⟩ := joint_tz_long T r a v hr hrank hU hacc
  obtain ⟨s,hd⟩ := adjoin_d T hU r m a b v hr τ β
  let n := max (max s t) ((a+1)*dimension 4+d*36)
  refine ⟨n+1,?_⟩
  intro κ ρ P δ F A q ℓ g S sub j e hP hres V
  rcases le_total ((2:ℝ)^e) (P^d) with hshort|hl
  · refine (short_event (A:=A) q ℓ g S sub j e d hP hshort).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_right (zero_le _))
    refine le_trans ?_ (le_add_of_nonneg_right (zero_le _))
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith)
      (by unfold n; omega)) (by positivity)
  · have h := hd q ℓ g S sub j hP le_rfl hres e _ (hz q ℓ g S sub j e hP hres hl)
    refine h.trans (add_le_add_right (add_le_add_right ?_ _) _)
    exact combined_loss hP (one_le_pow₀ (by norm_num))
      (by unfold n; omega) (by unfold n; omega)

#print axioms combined_loss
#print axioms combined_levels
end PaperII.YChart.Reuse

