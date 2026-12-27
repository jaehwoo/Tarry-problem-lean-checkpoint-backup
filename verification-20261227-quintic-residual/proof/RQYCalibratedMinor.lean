import RQYRank
import RQYSIdentity
import RQYTrade
import RQYUniformSampling

noncomputable section
open PaperII.RChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RYChart.Swap

open PaperI.SamplingScaling PaperII.RAChart
open scoped Classical

attribute [local irreducible] fullMinor
theorem readout : ∃ d : ℝ, 1 ≤ d ∧ ∀ (m : Model) {a B Δ : ℝ}
    (p : ℕ → Gp) (r : ℕ → ℝ) (r₀ : ℝ)
    (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ),
    Kind m a → d ≤ B → (∀ i : Fin m.m, |r i.val| ≤ B) →
    L = (fun i => fullLinear r₀ (r i.val) (p i.val)) →
    b = (fun i => fullShift r₀ (p i.val)) →
    Δ*B^551 ≤ |(fullMinor m L b).det| →
    Minor 5 Δ (r:=3) (fun i => p i.val) := by
  obtain ⟨d,hd,h⟩ := transported
  refine ⟨d,hd,?_⟩
  intro m a B Δ p r r₀ L b ha hb hr hL hS hM
  have eq : swappedMinor m (fun i => p i.val) r₀ (fun i => r i.val) = fullMinor m L b := by
    rw [hL,hS]
    rfl
  have hx := @h m (fun i => p i.val) r₀ (fun i => r i.val) B Δ hb hr
  have he : Δ * B^551 ≤ |(swappedMinor m (fun i => p i.val) r₀ (fun i => r i.val)).det| := by
    rw [eq]
    exact hM
  specialize hx he
  rcases ha with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact hx

#print axioms readout
end PaperII.RYChart.Swap
end

/-! II1228–1273. Restore all corrections before comparing the original
gauge frames. No lower bound on the starred displacement is used in R. -/
noncomputable section
open PaperII.RChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RYChart.Swap

open PaperI.SamplingScaling PaperII.RAChart
open scoped Classical

theorem calibrated_minor (hTable : PaperII.RChart.CorrectTable) :
    ∃ (k : ℕ) (d₀ : ℝ), 1 ≤ d₀ ∧ ∀ P : ℝ, 2 ≤ P →
    ∀ {K M : ℝ} {b : Five 5} {q : Fin 5 → ℝ} {A : Sheet b K M q}
      {j : Fin 6} {h : Fin (A.F j).C.count} {x : Base 5} {δ : ℝ} {f : ℝ → Gp}
      {ψ : ℝ → ℝ} {H W B u a θ X Y Z : ℝ} {m : Model} {T : ℕ → ℝ},
    1 ≤ H → 1 ≤ W → W ≤ B*H → 8 ≤ B → d₀ ≤ B → Branch B (u*W) a θ → Kind m a →
    Signed A j h x ψ δ B H W u a X Y Z → TimeGrid (P^k)⁻¹ T →
    let g := swPath A j h x f ψ δ
    FullClose m (P^k)⁻¹
      (fun i => conjugateLinear (invScale X Y Z) (linearSamples m g T i))
      (fun i => conjugateShift (invScale X Y Z) (shiftSamples m g T i)) →
    Minor 5 (H^98*W^9/B^24000) (r:=3) (fun i => yPath A j h x f ψ δ (T i.val)) := by
  obtain ⟨k,hk⟩ := uniform_sampling hTable
  obtain ⟨d₀,hd₀,hr⟩ := readout
  refine ⟨k,d₀,hd₀,?_⟩
  intro P hP K M b q A j h x δ f ψ H W B u a θ X Y Z m T hH hW hcap hB hd ha hm hs hT g hw
  let Δ := H^98*W^9/B^24000
  let v := fun s => gaugeRate A j h x (ψ (δ*s))
  let r := fun s => v s 3 / v s 1
  let p := fun i : ℕ => yPath A j h x f ψ δ (T i)
  have hi : m.m ≤ 4 := by cases m <;> decide
  have hbound (i : Fin m.m) : |r (T i.val)| ≤ B := hs.1 _ (hT.2 i.val (by omega)).1
  have hb : 1 ≤ B^60 := one_le_pow₀ (by linarith)
  have hc : Δ * B^551 * 2^90 * (B^60)^370 ≤ m.gain H u 1 W :=
    (absorb_cost hB (by positivity : 0 ≤ H^98*W^9)).trans (common_gain hH hW hB hcap ha hm)
  obtain ⟨U,hu,hx,hy,hz,hg⟩ :
      ∃ U : ℝ, 0 < U ∧ AxisBounds (B^60) (m.first H U W) X ∧
        AxisBounds (B^60) (m.middle H U W) Y ∧ AxisBounds (B^60) (m.third H 1 W) Z ∧
        m.gain H u 1 W = m.gain H U 1 W := by
    rcases hm with ⟨rfl,h₀⟩ | ⟨rfl,h₁⟩
    · exact ⟨1,zero_lt_one,(hs.2.1 h₀).1,hs.2.2.2.1,hs.2.2.2.2,rfl⟩
    exact ⟨u,(hs.2.2.1 h₁).1,(hs.2.2.1 h₁).2.1,hs.2.2.2.1,hs.2.2.2.2,rfl⟩
  have hd' := hk m P hP H U 1 W (B^60) X Y Z (Δ*B^551)
    (by linarith) hu zero_lt_one (by linarith) hb hx hy hz (hc.trans_eq hg)
    (linearSamples m g T) (shiftSamples m g T) hw
  have he := samples_identity (A:=A) (j:=j) (h:=h) (x:=x) (ψ:=ψ) (δ:=δ) (f:=f) m T
  exact @hr m a B Δ p (fun i => r (T i)) (r 0) (linearSamples m g T) (shiftSamples m g T)
    hm hd hbound he.1 he.2 hd'

#print axioms calibrated_minor
end PaperII.RYChart.Swap
end
