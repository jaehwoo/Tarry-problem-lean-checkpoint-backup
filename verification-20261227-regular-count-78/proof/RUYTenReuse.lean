import RUTAssigned
import RUYTenD
import RUTUnion
import RUMarginCore
import RUFResidual
import RUAYExtract
import RUASharpRealized
import ARankCatalogue

/-! Reuse the regular d and Tz estimates with the same ten-entry
preparation and the same assignment as the significant-A chart.
Each branch reads its own sublist of jets on the selected slot. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.UVChart
open scoped Classical
namespace PaperII.UYChart.Swap.Reuse
section Tz
open Set RegularIntervalPreparation
open PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection
open PaperII.UFChart (chartPart)

variable {P δ τ β : ℝ} {T : Parameters 7} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem joint_tz_assigned (hres : Result T (jointAgenda 7) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P) (hrank : a ≤ T.rank) (hacc : (P^v)⁻¹ ≤ ChartSelection.margin 7 (P^a) / 8)
    (b : Five 7) (hb : b.1 = .Tz) (l : (F b).Labels) (S : AugmentedState 7) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v+T.chartPower ≤ n)
    (hU : 0 ≤ T.width) (hbnd : 5*T.chartPower ≤ n) :
    ∃ (p : PaperII.FChart.RefRates) (σ : ℝ), PaperII.UFChart.PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ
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
  exact (PaperII.UFChart.original_significant hres hP hrank hacc b hb l (input S z) hx e he hH
    hr hjet hn hu hs0).1

#print axioms joint_tz_assigned

end Tz

open PaperII.UFChart (chartPart split_positive_level short_event realized_bound_of_margins)
section Event

variable {κ ρ : Type} {P δ τ β : ℝ} {T : Parameters 7} {r m a b v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem joint_tz_chart (hres : Result T (jointAgenda 7) r m a b v γ τ β P δ F A)
    (hP : 2 ≤ P) (hrank : a ≤ T.rank) (hacc : (P^v)⁻¹ ≤ ChartSelection.margin 7 (P^a) / 8)
    (hr : 1 ≤ r) (hU : 0 ≤ T.width) (hn : v+T.chartPower ≤ n)
    (hbnd : 5*T.chartPower ≤ n)
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp} {S : Set (CoefficientSpace 7)}
    {sub : CoefficientSpace 7 → κ → Prop} {j : κ} {e : ℕ}
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e)
    {J : CoefficientSpace 7} (hz : J ∈ chartPart A q ℓ g S sub j e .Tz) :
    ∃ (p : PaperII.FChart.RefRates) (σ : ℝ), PaperII.UFChart.PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ J ∧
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

theorem adjoin_d (hDTable : PaperII.UVChart.Table) (T : Parameters 7) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P Q δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 7)) (sub : CoefficientSpace 7 → κ → Prop) (j : κ),
      2 ≤ P → P ≤ Q → Result T (jointAgenda 7) r m a b v 24 τ β P δ F A →
      ∀ (e : ℕ) (M : ENNReal), let V := chartPart A q ℓ g S sub j e
        coefficientMeasure 7 (V .Tz) ≤ M →
        coefficientMeasure 7 (rqPart A q ℓ g S sub j e) ≤
          ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(243:ℝ))) + M +
            coefficientMeasure 7 (V .A) + coefficientMeasure 7 (V .Ty) := by
  obtain ⟨s,ht⟩ := joint_d_tail hDTable T hU r m a b v hr τ β
  refine ⟨s,?_⟩
  intro κ ρ P Q δ F A q ℓ g S sub j hP hQ hres e M V hm
  have hd : coefficientMeasure 7 (V .D) ≤
      ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(243:ℝ))) := by
    unfold V chartPart
    refine (ht q ℓ g S _ j hP hQ hres ?_ e).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)) (pow_nonneg (by linarith : 0 ≤ Q) s)))
    rintro Y _ ⟨_,z,hz,hx⟩
    exact ⟨z,by rw [hz]; rfl,hx⟩
  rw [split_positive_level A q ℓ g S sub j e]
  refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
  refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
  exact (measure_union_le _ _).trans (add_le_add hd hm)

#print axioms adjoin_d


def TzLongBound (T : Parameters 7) (r a v : ℕ) : Prop :=
  ∃ s d : ℕ, ∀ {κ ρ : Type} {P δ τ β : ℝ} {m b : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 7)) (sub : CoefficientSpace 7 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 7) r m a b v 24 τ β P δ F A → P^d ≤ (2:ℝ)^e →
      coefficientMeasure 7 (chartPart A q ℓ g S sub j e .Tz) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(243:ℝ)))

theorem joint_tz_long (hTable : PaperII.URChart.CorrectTable) (T : Parameters 7) (r a v : ℕ)
    (hr : 1 ≤ r) (hrank : a ≤ T.rank) (hU : 0 ≤ T.width)
    (hacc : ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ ChartSelection.margin 7 (P^a) / 8) :
    TzLongBound T r a v := by
  obtain ⟨n,s,hn,hs⟩ := realized_bound_of_margins (URChart.all_margins hTable) T.grid (v+5*T.chartPower)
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
    ENNReal.ofReal (P^s * H^(-(243:ℝ))) + ENNReal.ofReal (P^t * H^(-(243:ℝ))) ≤
      ENNReal.ofReal (P^(n+1) * H^(-(243:ℝ))) := by
  have hp1 : 1 ≤ P := by linarith
  have hz := Real.rpow_le_rpow_of_exponent_le hh (le_refl (-(243:ℝ)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ P^s * H^(-(243:ℝ)) + P^t * H^(-(243:ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = (P^s + P^t) * H^(-(243:ℝ)) := by ring
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [pow_le_pow_right₀ hp1 hs,pow_le_pow_right₀ hp1 ht,
          mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ P^n)]) (by positivity)

theorem combined_levels (hDTable : PaperII.UVChart.Table) (hTable : PaperII.URChart.CorrectTable) (T : Parameters 7) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) (hrank : a ≤ T.rank)
    (hacc : ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ ChartSelection.margin 7 (P^a) / 8) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 7)) (sub : CoefficientSpace 7 → κ → Prop) (j : κ) (e : ℕ),
      2 ≤ P → Result T (jointAgenda 7) r m a b v 24 τ β P δ F A →
      let V := chartPart A q ℓ g S sub j e
      coefficientMeasure 7 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(243:ℝ))) +
          coefficientMeasure 7 (V .A) + coefficientMeasure 7 (V .Ty) := by
  obtain ⟨t,d,hz⟩ := joint_tz_long hTable T r a v hr hrank hU hacc
  obtain ⟨s,hd⟩ := adjoin_d hDTable T hU r m a b v hr τ β
  let n := max (max s t) ((a+1)*dimension 7+d*243)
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
end PaperII.UYChart.Swap.Reuse

end

/-! II1425–1562. The lower test is applied to the same corrected
representative as the reference in the signed path estimate. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.UYChart.Swap.Reuse
variable {P δ τ β : ℝ} {T : Parameters 7} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem assigned_path (hres : Result T (jointAgenda 7) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 7, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 7 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 7 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 7 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 7 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 7) (hb : b.1 = .A) (l : (F b).Labels) (S : AugmentedState 7) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hU : 0 ≤ T.width) (hbnd : 5*T.chartPower ≤ n) :
    ∃ (p : PaperII.UAChart.RefRates) (σ : ℝ), PaperII.UAChart.PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ
      (originalUpperCoefficientPullback S.1 z) ∧ σ*σ = 1 ∧
      |p.d| ≤ P^n ∧ |p.e| ≤ P^n ∧ |p.f| ≤ P^n ∧
      1 ≤ P^n*|p.e| := by
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb0 : b.1.index = 0 := by rw [hb]; rfl
  have hB : (P^T.chartPower)^5 ≤ P^n := by
    rw [← pow_mul,Nat.mul_comm]
    exact pow_le_pow_right₀ hp hbnd
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_a_jet_slot A S z b l e m hK hb0
    (hres.roster b).1 hx he
  obtain ⟨hpath,ha,hc,hd⟩ := hs.path_input ht hb0 hr hK hU hres.compare hB
  refine ⟨_,σ,hpath,ht.sign,ha,hc,hd,?_⟩
  obtain ⟨_,_,_,u,_,_,_,_,_,_,_,_,h0,hψ0,_⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  exact PaperII.UAChart.original_significant hres hP hnrm hcut hv b hb l (input S z) hx e he hH
    hr hjet hn hu hs0

#print axioms assigned_path
end PaperII.UYChart.Swap.Reuse

/-! The original RQ event with the enlarged list of prepared entries.
Uniqueness identifies the mode supplied by chart membership with the
mode of the assigned piece at the specified level. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.UVChart (representative_pullback)
open PaperII.UFChart (chartPart)
open RegularIntervalPreparation PaperI.FollowLabel
open scoped Classical
namespace PaperII.UYChart.Swap.Reuse

variable {κ ρ : Type} {P δ τ β : ℝ} {T : Parameters 7} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem chart_path (hres : Result T (jointAgenda 7) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 7, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 7 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 7 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 7 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 7 (P^T.rank))^4/4096) (hv : d ≤ v)
    (hr : 1 ≤ r) (hU : 0 ≤ T.width) (hn : v ≤ n)
    (hbnd : 5*T.chartPower ≤ n)
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp} {S : Set (CoefficientSpace 7)}
    {sub : CoefficientSpace 7 → κ → Prop} {j : κ} {e : ℕ}
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e)
    {J : CoefficientSpace 7} (hz : J ∈ chartPart A q ℓ g S sub j e .A) :
    ∃ (p : PaperII.UAChart.RefRates) (σ : ℝ), PaperII.UAChart.PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ J ∧
      σ*σ = 1 ∧ |p.d| ≤ P^n ∧ |p.e| ≤ P^n ∧ |p.f| ≤ P^n ∧
      1 ≤ P^n*|p.e| := by
  obtain ⟨Y,⟨_,⟨_,z,hz,hx'⟩,⟨_,t,l⟩,⟨_,hx⟩,he⟩,rfl⟩ := hz
  have hm := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  have h := assigned_path hres hP hnrm hcut hv z hz l (FollowLabel.diagonalState (ℓ (q j)) Y)
    (g j) hx e he hH hr hjet hn hU hbnd
  rw [representative_pullback] at h
  exact h

#print axioms chart_path

end PaperII.UYChart.Swap.Reuse

end

/-! Use the original significant-A paths from the extended roster,
without changing the assignment used for Ty. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.UVChart
open PaperII.UFChart (chartPart)
open scoped Classical
namespace PaperII.UYChart.Swap.Reuse

def SharpBound (T : Parameters 7) (r a b v : ℕ) : Prop :=
  ∃ s d : ℕ, ∀ {κ ρ : Type} {P δ τ β : ℝ} {m : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 7)) (sub : CoefficientSpace 7 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 7) r m a b v 24 τ β P δ F A → P^d ≤ (2:ℝ)^e →
      coefficientMeasure 7 (chartPart A q ℓ g S sub j e .A) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(243:ℝ)))

theorem long_bound_sharp (hTable : PaperII.URChart.CorrectTable) (hQE : PublishedRealSemialgebraicity) (T : Parameters 7)
    (r a b v : ℕ) (hr : 1 ≤ r) (ha : 1 ≤ a) (hfix : T.rank = normalRank hQE 7 a ha)
    (hU : 0 ≤ T.width) (hcut : ∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 7 (P^T.rank))^4 / 4096)
    (hv : b ≤ v) : SharpBound T r a b v := by
  obtain ⟨n,s,hn,hs⟩ := PaperII.UAChart.sharp_realized hTable T.grid (v+5*T.chartPower)
  let d := n + T.longPower + (2*T.chartPower+v)
  refine ⟨s,d,?_⟩
  intro κ ρ P δ τ β m F A q ℓ g S sub j e hP hres hH
  have hp : 1 ≤ P := by linarith
  have hpow (k : ℕ) (hk : k ≤ d) := (pow_le_pow_right₀ hp hk).trans hH
  have hl := hpow T.longPower (by unfold d; omega)
  have hj := hpow (2*T.chartPower+v) (by unfold d; omega)
  have hnrm : ∀ Y : AugmentedState 7, AugmentedTranslationStopped (P^a) Y →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 7 Y 4 →
      AugmentedTranslationStopped (P^T.rank) Y ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 7 Y 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 7 Y 4 := by
    rw [hfix]
    exact (Classical.choose_spec (GlobalCoverage.normal_power hQE 7 a ha)).2 P hP
  apply hs hP (hpow n (by unfold d; omega))
  intro J hJ
  exact chart_path hres hP hnrm (hcut P hP) hv hr hU (by omega : v ≤ n) (by omega) hl hj hJ

#print axioms long_bound_sharp
end PaperII.UYChart.Swap.Reuse

end

/-! II1425–1562, II1425–1562 on the extended ten-entry agenda. The long A estimate consumes its own level
threshold. For shorter levels, use the original event bound. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.UVChart (rqPart)
open PaperII.UFChart (chartPart short_event)
namespace PaperII.UYChart.Swap.Reuse

private theorem combined_A_loss {P H : ℝ} {s t n : ℕ}
    (hp : 2 ≤ P) (hh : 1 ≤ H) (hs : s ≤ n) (ht : t ≤ n) :
    ENNReal.ofReal (P^s * H^(-(243:ℝ))) + ENNReal.ofReal (P^t * H^(-(243:ℝ))) ≤
      ENNReal.ofReal (P^(n+1) * H^(-(243:ℝ))) := by
  have hp1 : 1 ≤ P := by linarith
  have hz := Real.rpow_le_rpow_of_exponent_le hh (by norm_num : -(243:ℝ) ≤ -243)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ P^s * H^(-(243:ℝ)) + P^t * H^(-(243:ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = (P^s + P^t) * H^(-(243:ℝ)) := by ring
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [pow_le_pow_right₀ hp1 hs,pow_le_pow_right₀ hp1 ht,
          mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ P^n)]) (by positivity)

theorem residual_levels (hDTable : PaperII.UVChart.Table) (hTable : PaperII.URChart.CorrectTable) (T : Parameters 7) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) (hrank : a ≤ T.rank)
    (hacc : ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ ChartSelection.margin 7 (P^a) / 8)
    (hlong : SharpBound T r a b v) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 7)) (sub : CoefficientSpace 7 → κ → Prop) (j : κ) (e : ℕ),
      2 ≤ P → Result T (jointAgenda 7) r m a b v 24 τ β P δ F A →
      let V := chartPart A q ℓ g S sub j e
      coefficientMeasure 7 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(243:ℝ))) +
          coefficientMeasure 7 (V .Ty) := by
  obtain ⟨t,d,hz⟩ := hlong
  obtain ⟨s,hd⟩ := combined_levels hDTable hTable T hU r m a b v hr τ β hrank hacc
  let n := max (max s t) ((a+1)*dimension 7+d*243)
  refine ⟨n+1,?_⟩
  intro κ ρ P δ F A q ℓ g S sub j e hP hres V
  rcases le_total ((2:ℝ)^e) (P^d) with hshort|hl
  · refine (short_event (A:=A) q ℓ g S sub j e d hP hshort).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_right (zero_le _))
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith)
      (by unfold n; omega)) (by positivity)
  · refine (hd q ℓ g S sub j e hP hres).trans (add_le_add_right ?_ _)
    refine (add_le_add (le_refl _) (hz q ℓ g S sub j e hP hres hl)).trans ?_
    exact combined_A_loss hP (one_le_pow₀ (by norm_num))
      (by unfold n; omega) (by unfold n; omega)

#print axioms combined_A_loss
#print axioms residual_levels
end PaperII.UYChart.Swap.Reuse

end
