import DReady
import DLongSlot

/-! II806–868. Every actual allocation on a long d branch supplies
the same reference level grid per row. No partition of the coefficient
event by a new choice of labels is made. -/
noncomputable section
open Set PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperI.RegularSectionDifferential PaperI.RegularArcExpressions
open PaperI.ShellAssembly PaperI.RegularOrdinarySheets
namespace PaperII.DChart

variable {R M U P B σ : ℝ} {b : Five 4} {k r N n m e : ℕ}
    {F : Family b R M r N U} {l : F.Labels} {x : Base 4} {z : Gp}
    {f : ℝ → Gp} {ψ : ℝ → ℝ}

def LongPoints (R U B : ℝ) (r e : ℕ) : Prop :=
  ∀ {M : ℝ} {b : Five 4} {q : Fin 5 → ℝ}
    (A : Sheet b R M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (t : Fin ((A.T j h).n+1)) (x : Base 4) (I : Set ℝ),
    b.1.index = 3 → AllJets A j h x r U e I → SlotEstimate A j h t x r U e I →
    ∀ y ∈ I, StoppedPoint B ((2:ℝ)^e) (slotRate A j h x y) (extrasAt A j h x y)

theorem OnJetSlot.from_stop (hslot : OnJetSlot F l x z e m σ f ψ) (hb : b.1.index = 3)
    (hr : 1 ≤ r) (hs : σ*σ = 1) (hP : 2 ≤ P) (hpow : B = P^n)
    (hB : 8 ≤ B) (hU : |U| ≤ B) (hH : B^24 ≤ (2:ℝ)^e) (hn : k+13 ≤ n)
    (hst : LongPoints R U B r e) :
    ShortRates k (n*24) (diagPower n) P ((2:ℝ)^e) (stepSize B ((2:ℝ)^e)) f := by
  apply hslot.short_rates hb hr hs hP hpow hB hU hH hn
  obtain ⟨t,d,_,y,p,q,_,_,_,hc,hj,_,_,hψ,_⟩ := hslot
  have hy : ψ 0 ∈ Icc (min p q) (max p q) := by rw [hψ]; exact hc.2.2.1
  have hp := hst _ _ _ t _ _ hb hj hc.2.2.2.2.1 _ hy
  have hU' := (le_abs_self _).trans hU
  obtain ⟨ρ,u,w,hready,_⟩ := choose_ready hP hB hpow hH hs hp
    (hj.rate_span hU' _ hy 0) (hj.rate_span hU' _ hy 5)
    (hj.mixed_span hU' _ hy 0) (hj.mixed_span hU' _ hy 1)
  exact ⟨ρ,u,w,hready⟩

theorem section_cover (samples : ℕ) {κ ρ : Type} {Q L : ℝ} {g₀ E : ℕ}
    {G : ∀ b : Five 4, Family b (P^g₀) M r N U} {A : Universal G L}
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {S : Set (CoefficientSpace 4)} {sub : CoefficientSpace 4 → κ → Prop} {j : κ}
    (hr : 1 ≤ r) (hP : 2 ≤ P) (hQ : P ≤ Q) (hpow : B = P^n)
    (hB : 8 ≤ B) (hU : |U| ≤ B) (hH : B^24 ≤ (2:ℝ)^e) (hn : k+13 ≤ n)
    (hE : n*24 ≤ E) (ha : ∀ b, (G b).agenda = mixedAgenda 4)
    (hst : LongPoints (P^g₀) U B r e) (hd : DSelected A q ℓ g S sub j e) :
    LeftCover k g₀ (9+3*(n*24)+n*24+n*24) E (n*24+2) (diagPower n+2) P Q
      ((2:ℝ)^e) (rqPart A q ℓ g S sub j e) := by
  apply assigned_jet_cover (m:=samples) hP hQ (by omega) hE ha
  refine ⟨hd,stepSize B ((2:ℝ)^e),?_⟩
  intro Y _ X b l hb _ _ σ f ψ ht hs
  exact hs.from_stop hb hr ht.sign hP hpow hB hU hH hn hst

#print axioms OnJetSlot.from_stop
#print axioms section_cover
end PaperII.DChart
