import PaperILean.NullSliceCanonicalAtlas
import PaperILean.NullSliceActualGraph

/-! Connect the canonical degree-D graph with the original parent
polynomial, separately at m=2 and m≥3. -/

noncomputable section
namespace PaperI.NullSlice

open Filter
open scoped Topology
open ParentLift
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open DerivativeAtlasGraphParameter (GSpace gPart)
open DerivativeAtlasClosure (firstProjection firstProjection_apply)
open DifferentiationCoefficientChange (coefficientChangeEquiv)

def baseParentParameters (k : ℕ) : CoefficientSpace k × Tangent →L[ℝ] CoefficientParameters k :=
  (coefficientsInDegree k).toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ Tangent)

def liftedParentParameters (k r : ℕ) (hr : 1≤r) (hrk : r≤k) :
    CoefficientSpace k × Tangent →L[ℝ] CoefficientParameters (k-r) :=
  (graphParameters k r hrk).comp
    (((firstProjection : DerivativeAtlasGraphParameter.Coordinates k r →L[ℝ] GSpace k r).comp
      (coefficientChangeEquiv k r hr).toContinuousLinearEquiv.toContinuousLinearMap).prodMap
      (ContinuousLinearMap.id ℝ Tangent))

theorem baseParentParameters_phase (k : ℕ) (F : CoefficientSpace k) (v : Tangent)
    (n : ℕ) (x : ℝ) :
    normalAtParameter k (baseParentParameters k (F,v)) n x =
      originalNormalPhase F n ![x,v 0,v 1] := by
  exact baseNormal k F n _

theorem liftedParentParameters_phase (k r : ℕ) (hr : 1≤r) (hrk : r≤k)
    (F : CoefficientSpace k) (v : Tangent) (n : ℕ) (hn : n ≠ 0) (x : ℝ) :
    normalAtParameter (k-r) (liftedParentParameters k r hr hrk (F,v)) n x =
      originalNormalPhase F (r+n) ![x,v 0,v 1] := by
  let G := derivativeCoeffEquiv k r hrk (gPart (coefficientChangeEquiv k r hr F))
  change normalValue (k-r) _ n ![x,v 0,v 1] = _
  rw [show (liftedParentParameters k r hr hrk (F,v)).1 = dropConstant (k-r) G from rfl,
    normalValue_zeroInsert_drop _ _ _ hn]
  exact derivativeNormal k r hr hrk F n _

theorem parentGraph_pullback {k D m : ℕ}
    (P : CoefficientSpace k × Tangent →L[ℝ] CoefficientParameters D)
    (F : CoefficientSpace k) (c : Tangent → ℝ)
    (hc0 : c 0 = 0) (hc : ContinuousAt c 0)
    (hP1 : ∀ J v x, normalAtParameter D (P (J,v)) 1 x =
      originalNormalPhase J (m-1) ![x,v 0,v 1])
    (hP2 : normalAtParameter D (P (F,0)) 2 0 = originalNormalPhase F m 0)
    (hPcenter : (P (F,0)).2 = 0)
    (hPv : ∀ v, P (F,v) = ((P (F,0)).1,v))
    (hRoot : ∀ᶠ v in 𝓝 (0 : Tangent), originalNormalPhase F (m-1) ![c v,v 0,v 1] = 0)
    (hκ : originalNormalPhase F m 0 ≠ 0) :
    let Γ := centeredGraphRoot D ∘ P
    Γ (F,0) = 0 ∧ ContDiffAt ℝ (2*D+3 : ℕ) Γ (F,0) ∧
      (∀ᶠ p in 𝓝 (F,0), originalNormalPhase p.1 (m-1) ![Γ p,p.2 0,p.2 1] = 0) ∧
      ((fun v => Γ (F,v)) =ᶠ[𝓝 (0 : Tangent)] c) := by
  dsimp only
  let a := (P (F,0)).1
  have hCenter : P (F,0) = (a,0) := Prod.ext rfl hPcenter
  have hR : ∀ᶠ v in 𝓝 (0 : Tangent), normalAtParameter D (a,v) 1 (c v) = 0 := by
    filter_upwards [hRoot] with v hv
    rw [← hPv,hP1]
    exact hv
  have hPiv : normalAtParameter D (a,0) 2 0 ≠ 0 := by rwa [← hCenter,hP2]
  have h0 : normalAtParameter D (a,0) 1 0 = 0 := by
    have h := hR.self_of_nhds
    rwa [hc0] at h
  obtain ⟨hg,hSmooth,hRJoint⟩ := centeredGraphRoot_regular a h0 hPiv
  obtain ⟨_,_,_,_,_,he⟩ := centeredGraphRoot_open_data a c hc0 hc hR hPiv
  refine ⟨by simpa only [Function.comp_apply,hCenter] using hg,?_,?_,?_⟩
  · have h : ContDiffAt ℝ (2*D+3 : ℕ) (centeredGraphRoot D) (P (F,0)) := hCenter.symm ▸ hSmooth
    exact h.comp (F,0) P.contDiff.contDiffAt
  · have h : ∀ᶠ p in 𝓝 (F,0), normalAtParameter D (P p) 1 (centeredGraphRoot D (P p)) = 0 :=
      P.continuous.continuousAt (hCenter.symm ▸ hRJoint)
    filter_upwards [h] with p hp
    rcases p with ⟨J,v⟩
    rwa [hP1] at hp
  · have hg : (fun v => (centeredGraphRoot D ∘ P) (F,v)) =
        (fun v => centeredGraphRoot D (a,v)) := by
      funext v
      exact congrArg (centeredGraphRoot D) (hPv v)
    rw [hg]
    exact he

theorem physical_origin_vector : (![0, (0 : Tangent) 0, (0 : Tangent) 1] : PhysicalSpace) = 0 := by
  funext j
  fin_cases j <;> rfl

theorem centeredBaseParentGraph {k : ℕ} (F : CoefficientSpace k) (c : Tangent → ℝ)
    (hc0 : c 0 = 0) (hc : ContinuousAt c 0)
    (hRoot : ∀ᶠ v in 𝓝 (0 : Tangent), originalNormalPhase F 1 ![c v,v 0,v 1] = 0)
    (hκ : originalNormalPhase F 2 0 ≠ 0) :
    let Γ := centeredGraphRoot k ∘ baseParentParameters k
    Γ (F,0) = 0 ∧ ContDiffAt ℝ (2*k+3 : ℕ) Γ (F,0) ∧
      (∀ᶠ p in 𝓝 (F,0), originalNormalPhase p.1 1 ![Γ p,p.2 0,p.2 1] = 0) ∧
      ((fun v => Γ (F,v)) =ᶠ[𝓝 (0 : Tangent)] c) :=
  parentGraph_pullback (m:=2) (baseParentParameters k) F c hc0 hc
    (fun J v x => baseParentParameters_phase k J v 1 x) (by simpa only [physical_origin_vector] using baseParentParameters_phase k F 0 2 0)
    rfl (fun _ => rfl) hRoot hκ

theorem centeredLiftedParentGraph {k r : ℕ} (hr : 1≤r) (hrk : r≤k)
    (F : CoefficientSpace k) (c : Tangent → ℝ)
    (hc0 : c 0 = 0) (hc : ContinuousAt c 0)
    (hRoot : ∀ᶠ v in 𝓝 (0 : Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1] = 0)
    (hκ : originalNormalPhase F (r+2) 0 ≠ 0) :
    let Γ := centeredGraphRoot (k-r) ∘ liftedParentParameters k r hr hrk
    Γ (F,0) = 0 ∧ ContDiffAt ℝ (2*(k-r)+3 : ℕ) Γ (F,0) ∧
      (∀ᶠ p in 𝓝 (F,0), originalNormalPhase p.1 (r+1) ![Γ p,p.2 0,p.2 1] = 0) ∧
      ((fun v => Γ (F,v)) =ᶠ[𝓝 (0 : Tangent)] c) := by
  have he : r+2-1 = r+1 := by omega
  simpa only [he] using parentGraph_pullback (m:=r+2) (liftedParentParameters k r hr hrk) F c hc0 hc
    (fun J v x => by rw [he]; exact liftedParentParameters_phase k r hr hrk J v 1 (by decide) x)
    (by simpa only [physical_origin_vector] using liftedParentParameters_phase k r hr hrk F 0 2 (by decide) 0)
    rfl (fun _ => rfl) (by simpa only [he] using hRoot) hκ

end PaperI.NullSlice
