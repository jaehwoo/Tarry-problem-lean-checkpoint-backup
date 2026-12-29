import HLTAssigned
import HLFResidual

/-! The original RQ event with the enlarged list of prepared entries.
Uniqueness identifies the mode supplied by chart membership with the
mode of the assigned piece at the specified level. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.LVChart (rqPart representative_pullback)
open PaperII.FChart (RefRates jointAgenda)
open RegularIntervalPreparation PaperI.FollowLabel
open scoped Classical
namespace PaperII.LFChart

variable {κ ρ : Type} {P δ τ β : ℝ} {T : Parameters 11} {r m a b v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem chart_path (hres : Result T (jointAgenda 11) r m a b v γ τ β P δ F A)
    (hP : 2 ≤ P) (hrank : a ≤ T.rank) (hacc : (P^v)⁻¹ ≤ margin 11 (P^a) / 8)
    (hr : 1 ≤ r) (hU : 0 ≤ T.width) (hn : v+T.chartPower ≤ n)
    (hbnd : 5*T.chartPower ≤ n)
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp} {S : Set (CoefficientSpace 11)}
    {sub : CoefficientSpace 11 → κ → Prop} {j : κ} {e : ℕ}
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e)
    {J : CoefficientSpace 11} (hz : J ∈ chartPart A q ℓ g S sub j e .Tz) :
    ∃ (p : RefRates) (σ : ℝ), PathInput ((2:ℝ)^e) (P^T.grid) (P^n) p σ J ∧
      σ*σ = 1 ∧ |p.a| ≤ P^n ∧ |p.c| ≤ P^n ∧ |p.d| ≤ P^n ∧
      (1 ≤ P^n*|p.a| ∨ 1 ≤ P^n*|p.c|) := by
  obtain ⟨Y,⟨_,⟨_,z,hz,hx'⟩,⟨_,t,l⟩,⟨_,hx⟩,he⟩,rfl⟩ := hz
  have hm := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  have h := assigned_path hres hP hrank hacc z hz l (FollowLabel.diagonalState (ℓ (q j)) Y)
    (g j) hx e he hH hr hjet hn hU hbnd
  rw [representative_pullback] at h
  exact h

#print axioms chart_path

section Allocation
variable {Z : Agenda 11}

/-- The chart tests depend only on the mode selected at the input.
The agenda can contain the extra f rates without changing these tests. -/
theorem secondary_of_result (hres : Result T Z r m a b v γ τ β P δ F A)
    (x : Input 11) (i : Mode 11) (hx : x ∈ A.E i) :
    secondary (P^T.rank) ((P^b)⁻¹) (current x) ↔ residualMode i := by
  have h : modeEligible (P^T.rank) ((P^b)⁻¹) (current x) i := by
    have h' := (A.legal i x hx).2.2.1
    rw [hres.chart] at h'
    exact h'
  rcases i with f | ⟨c,l⟩
  · exact ⟨fun hs => (not_lt.mpr h) hs.1,False.elim⟩
  cases c with
  | D =>
    exact ⟨fun hs => False.elim ((not_lt.mpr h.2) hs.2),
      fun hr => by simp [residualMode] at hr⟩
  | Tz => exact ⟨fun _ => Or.inl rfl,fun _ => h.1⟩
  | A => exact ⟨fun _ => Or.inr (Or.inl rfl),fun _ => h.1.1⟩
  | Ty => exact ⟨fun _ => Or.inr (Or.inr rfl),fun _ => h.1.1⟩

theorem envelope_of_result (hres : Result T Z r m a b v γ τ β P δ F A)
    (q : κ → ρ) (x : κ → Input 11) (j : κ)
    (hcov : (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11 (current (x j)) 4 →
      ∃! l, receiveBin A q x l j) :
    envelope ((P^a)⁻¹) (P^T.rank) ((P^b)⁻¹) (current (x j)) ↔
      ∃! l, residualBin A q x l j := by
  have iff_at (l) (hj : receiveBin A q x l j) :
      envelope ((P^a)⁻¹) (P^T.rank) ((P^b)⁻¹) (current (x j)) ↔ residualMode l.2.1 := by
    have he := A.valid_mode l.2.1 l.2.2 (x j) hj.2
    exact (and_iff_right (A.legal _ _ he).1.2.2).trans (secondary_of_result hres (x j) _ he)
  constructor
  · intro h
    obtain ⟨l,hl,hu⟩ := hcov h.1
    exact ⟨l,⟨hl,(iff_at l hl).mp h⟩,fun i hi => hu i hi.1⟩
  · rintro ⟨l,⟨hl,hm⟩,_⟩
    exact (iff_at l hl).mpr hm

theorem split_chart_event (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ) (e : ℕ)
    (hres : Result T Z r m a b v γ τ β P δ F A)
    (hd : ∀ Y ∈ S, sub Y j → envelope ((P^a)⁻¹) (P^T.rank) ((P^b)⁻¹)
      (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j))) :
    let V := chartPart A q ℓ g S sub j e
    rqPart A q ℓ g S sub j e = V .Tz ∪ V .A ∪ V .Ty := by
  intro V
  have hs (w) : V w ⊆ rqPart A q ℓ g S sub j e := by
    rintro _ ⟨Y,⟨hy,⟨hsub,_⟩,hph⟩,rfl⟩
    exact ⟨Y,⟨hy,hsub,hph⟩,rfl⟩
  refine Set.Subset.antisymm ?_ (Set.union_subset (Set.union_subset (hs _) (hs _)) (hs _))
  rintro _ ⟨Y,⟨hy,hsub,hph⟩,rfl⟩
  let x := input (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)
  have hh : secondary (P^T.rank) ((P^b)⁻¹) (current x) := by
    simpa only [x,input,current,state,LinearEquiv.symm_apply_apply] using (hd Y hy hsub).2
  have hkeep := hph
  obtain ⟨⟨i,t,l⟩,⟨_,hx⟩,hl⟩ := hph
  have he := A.valid_mode t l x hx
  have hr := (secondary_of_result hres x t he).mp hh
  cases t with
  | inl f => exact False.elim hr
  | inr z =>
    have hw (w) (hz : z.1 = w) :
        FollowLabel.representative (ℓ (q j)) (g j) Y ∈ V w :=
      ⟨Y,⟨hy,⟨hsub,z,hz,he⟩,hkeep⟩,rfl⟩
    rcases hr with hz|hz|hz
    · exact Or.inl (Or.inl (hw _ hz))
    · exact Or.inl (Or.inr (hw _ hz))
    · exact Or.inr (hw _ hz)

#print axioms secondary_of_result
#print axioms envelope_of_result
#print axioms split_chart_event
end Allocation
end PaperII.LFChart
