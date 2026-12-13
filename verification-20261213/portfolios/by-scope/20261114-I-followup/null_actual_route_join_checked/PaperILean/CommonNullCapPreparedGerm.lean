import PaperILean.CommonNullCapInjectivity
import PaperILean.CommonNullCapPreparation

noncomputable section

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory Filter
open scoped ContDiff ENNReal Topology
open PaperI.BoundedCharacteristic PaperI.ShortProjectionCaps
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

private theorem mixedJet_eqOn_cap {U : Set Plane} (ho : IsOpen U) {f g : Plane → ℝ}
    (h : EqOn f g U) (j k : ℕ) : EqOn (mixedJet f j k) (mixedJet g j k) U := by
  have first {a b : Plane → ℝ} (he : EqOn a b U) : EqOn (derivX a) (derivX b) U := by
    intro q hq
    have hc : Continuous (fun s : ℝ => (s,q.2)) := continuous_id.prodMk continuous_const
    have hn : ∀ᶠ s in 𝓝 q.1, (s,q.2) ∈ U := hc.continuousAt
      (ho.mem_nhds (by simpa only [Prod.mk.eta] using hq))
    exact (show (fun s => a (s,q.2)) =ᶠ[𝓝 q.1] (fun s => b (s,q.2)) from
      hn.mono (fun s hs => he hs)).deriv_eq
  have second {a b : Plane → ℝ} (he : EqOn a b U) : EqOn (derivY a) (derivY b) U := by
    intro q hq
    have hc : Continuous (fun t : ℝ => (q.1,t)) := continuous_const.prodMk continuous_id
    have hn : ∀ᶠ t in 𝓝 q.2, (q.1,t) ∈ U := hc.continuousAt
      (ho.mem_nhds (by simpa only [Prod.mk.eta] using hq))
    exact (show (fun t => a (q.1,t)) =ᶠ[𝓝 q.2] (fun t => b (q.1,t)) from
      hn.mono (fun t ht => he ht)).deriv_eq
  induction k with
  | zero =>
    rw [mixedJet_zero_right, mixedJet_zero_right]
    induction j with
    | zero => exact h
    | succ j hj => rw [horizontalJet_succ, horizontalJet_succ]; exact first hj
  | succ k hk => rw [mixedJet_succ_right, mixedJet_succ_right]; exact second hk

/-- Common preparation on the actual padded cap. The literal differential,
all four seed fields and all physical scalar fields use the same good set. -/
theorem prepare_joint_intrinsic_cap_germ
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) (J : ParabolicFieldIndex κ → Set ((σ ⊕ Fin 3) → ℝ)) (hJ : ∀ i, RD (J i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b z w : ℝ} {d v : Plane → ℝ} {E : Set Plane}
      {keep : Plane → Prop} {sOut DOut n : ℕ},
      let R := Ioo a b ×ˢ Ioo (-w) w
      let γ := horizontalSeed z
      (V : TransverseCollarGeometry γ γ d v E keep a b a b w sOut DOut n) →
      a < b → 0 < w →
      (∀ s ∈ Ioo a b, DifferentiableAt ℝ (fun r => d (γ r)) s) →
      (∀ s ∈ Ioo a b, DifferentiableAt ℝ (fun r => v (γ r)) s) →
      ∀ (p : σ → ℝ) (F : κ → Plane → ℝ) (B : ParabolicFieldIndex κ → ℝ) (ref y₀ z₀ : ℝ),
      let f := parabolicFields F id (fun _ => z) (d ∘ γ) (v ∘ γ) (fun _ => 1) ref y₀ z₀
      (∀ i, ContDiffOn ℝ ∞ (f i) R) →
      (∀ i, RealizesOn (J i) p (f i) R) → (∀ i q, q ∈ R → |f i q| ≤ B i) →
      ∃ G : Set Plane, MeasurableSet G ∧ G ⊆ R ∧
        MeasurableSet (parabolicEval γ d v '' G) ∧
        ENNReal.ofReal ((b-a)*w) ≤ (2*(n:ℝ≥0∞))*volume (parabolicEval γ d v '' G) ∧
        ∀ q ∈ G,
          let A := fun s => (γ s).1-ref*(γ s).2-y₀
          let Hb := fun s => (γ s).2-z₀
          let D := fun s => d (γ s)-ref
          let v' := v ∘ γ
          (∀ i j k, j+k ≤ N → |mixedJet (F i ∘ parabolicEval γ d v) j k q|
            ≤ C*B (Sum.inl i)/((b-a)^j*(2*w)^k)) ∧
          (∀ j, j ≤ N → |iteratedDeriv j A q.1| ≤ C*B (Sum.inr 0)/(b-a)^j ∧
            |iteratedDeriv j Hb q.1| ≤ C*B (Sum.inr 1)/(b-a)^j ∧
            |iteratedDeriv j D q.1| ≤ C*B (Sum.inr 2)/(b-a)^j ∧
            |iteratedDeriv j v' q.1| ≤ C*B (Sum.inr 3)/(b-a)^j) ∧
          (∀ j k, j+k ≤ N →
            |mixedJet (fun x : Plane => ((V.differential ![x.1,x.2]).det)⁻¹) j k q|
              ≤ C*B (Sum.inr 4)/((b-a)^j*(2*w)^k)) := by
  obtain ⟨C, hC, hPrep⟩ := prepare_cap_parameter_fields hDD hCell hHardt hQE N J hJ
  refine ⟨C, hC, ?_⟩
  intro a b z w d v E keep sOut DOut n R γ V hab hw hD hV p F B ref y₀ z₀ f hSm hRead hAmp
  obtain ⟨G,hGm,hGR,hIm,hGA,hJets⟩ := hPrep V hab hw p f B hSm hRead hAmp
  refine ⟨G,hGm,hGR,hIm,hGA,?_⟩
  intro q hq
  dsimp only
  have ho : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have read {i : ParabolicFieldIndex κ} {g : Plane → ℝ} (h : EqOn (f i) g R)
      (j k : ℕ) (hjk : j+k ≤ N) : |mixedJet g j k q| ≤ C*B i/((b-a)^j*(2*w)^k) := by
    rw [← mixedJet_eqOn_cap ho h j k (hGR hq)]
    exact hJets q hq i j k hjk
  have seed (i : Fin 4) (g : ℝ → ℝ) (h : EqOn (f (Sum.inr i.castSucc)) (g ∘ Prod.fst) R)
      (j : ℕ) (hj : j ≤ N) : |iteratedDeriv j g q.1| ≤ C*B (Sum.inr i.castSucc)/(b-a)^j := by
    have h' := read h j 0 (by simpa only [add_zero] using hj)
    simpa only [mixedJet_zero_right, horizontalJet_eq_iteratedDeriv, Function.comp_def, pow_zero, mul_one] using h'
  refine ⟨?_,?_,?_⟩
  · intro i j k hj
    exact read (i:=Sum.inl i) (fun _ _ => rfl) j k hj
  · intro j hj
    exact ⟨seed 0 _ (fun _ _ => rfl) j hj, seed 1 _ (fun _ _ => rfl) j hj,
      seed 2 _ (fun _ _ => rfl) j hj, seed 3 _ (fun _ _ => rfl) j hj⟩
  · intro j k hj
    apply read (i:=Sum.inr 4) _ j k hj
    intro x hx
    have he := horizontal_cap_det_readout V hD hV ![x.1,x.2]
      (show ![x.1,x.2] ∈ fluxRectangle a b w from hx)
    change (parabolicJacobian (fun _ => 1) (d ∘ γ) (v ∘ γ) (fun _ => z) x)⁻¹ =
      ((V.differential ![x.1,x.2]).det)⁻¹
    rw [he]
    simp [parabolicJacobian, horizontalCapDeterminant, Function.comp_def, γ]

end PaperI.CommonNullAssignment
