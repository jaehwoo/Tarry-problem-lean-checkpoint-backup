import PaperILean.CommonNullIntrinsicJets

/-! Read out centered germ bounds and true reciprocal determinant jets
from one simultaneous preparation. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory Filter
open scoped ContDiff ENNReal Topology
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

private theorem mixedJet_eq_of_eqOn_open {U : Set Plane} (ho : IsOpen U)
    {f g : Plane → ℝ} (hEq : EqOn f g U) (i j : ℕ) : EqOn (mixedJet f i j) (mixedJet g i j) U := by
  have first {a b : Plane → ℝ} (h : EqOn a b U) : EqOn (derivX a) (derivX b) U := by
    intro q hq
    have hc : Continuous (fun r : ℝ => (r,q.2)) := continuous_id.prodMk continuous_const
    have hS : ∀ᶠ r in 𝓝 q.1, (r,q.2)∈U := hc.continuousAt (ho.mem_nhds (by simpa only [Prod.mk.eta] using hq))
    have hE : (fun r => a (r,q.2)) =ᶠ[𝓝 q.1] (fun r => b (r,q.2)) := hS.mono (fun _ hx => h hx)
    exact hE.deriv_eq
  have second {a b : Plane → ℝ} (h : EqOn a b U) : EqOn (derivY a) (derivY b) U := by
    intro q hq
    have hc : Continuous (fun r : ℝ => (q.1,r)) := continuous_const.prodMk continuous_id
    have hS : ∀ᶠ r in 𝓝 q.2, (q.1,r)∈U := hc.continuousAt (ho.mem_nhds (by simpa only [Prod.mk.eta] using hq))
    have hE : (fun r => a (q.1,r)) =ᶠ[𝓝 q.2] (fun r => b (q.1,r)) := hS.mono (fun _ hx => h hx)
    exact hE.deriv_eq
  have hf (i : ℕ) : EqOn (horizontalJet f i) (horizontalJet g i) U := by
    induction i with
    | zero => exact hEq
    | succ n ih => rw [horizontalJet_succ,horizontalJet_succ]; exact first ih
  induction j with
  | zero => exact hf i
  | succ n ih => rw [mixedJet_succ_right,mixedJet_succ_right]; exact second ih

theorem centered_seed_estimates_from_relative_amplitudes
    {a b D V : ℝ → ℝ} {s t d₀ ref y₀ z₀ L C R : ℝ}
    {j : ℕ} (hj : 0<j) (hL : 1≤L) (hC : 0≤C) (hR : 0≤R)
    (ha : ContDiffAt ℝ j a s) (hb : ContDiffAt ℝ j b s)
    (hd : ContDiffAt ℝ j D s) (hv : ContDiffAt ℝ j V s)
    (ht : |t|≤R) (h0 : |d₀-ref|≤R*L)
    (hA : |iteratedDeriv j (fun u => a u-ref*b u-y₀) s|≤C*L^2/L^j)
    (hB : |iteratedDeriv j (fun u => b u-z₀) s|≤C*L/L^j)
    (hD : |iteratedDeriv j (fun u => D u-ref) s|≤C*L/L^j)
    (hV : |iteratedDeriv j V s|≤C/L^j) :
    |iteratedDeriv j (centeredCollarA a b D V s t d₀) 0|≤(1+2*R+R^2/2)*C*L^2/L^j ∧
    |iteratedDeriv j (centeredCollarB b s) 0|+|iteratedDeriv j (centeredCollarD D V s t d₀) 0|≤
      (2+R)*C*L/L^j ∧
    |iteratedDeriv j (centeredCollarV V s) 0|≤C/L^j := by
  let a' := fun u => a u-ref*b u-y₀
  let b' := fun u => b u-z₀
  let D' := fun u => D u-ref
  have hA' : ContDiffAt ℝ j a' s := (ha.sub (contDiffAt_const.mul hb)).sub contDiffAt_const
  have hB' : ContDiffAt ℝ j b' s := hb.sub contDiffAt_const
  have hD' : ContDiffAt ℝ j D' s := hd.sub contDiffAt_const
  obtain ⟨h₁,h₂,h₃⟩ := parabolic_seed_widths_from_amplitudes hj hL hC hR hA' hB' hD' hv ht h0 hA hB hD hV
  have hAA : centeredCollarA a' b' D' V s t (d₀-ref) = centeredCollarA a b D V s t d₀ := by
    funext u
    dsimp only [centeredCollarA,a',b',D']
    ring
  have hBB : centeredCollarB b' s = centeredCollarB b s := by
    funext u
    dsimp only [centeredCollarB,b']
    ring
  have hDD : centeredCollarD D' V s t (d₀-ref) = centeredCollarD D V s t d₀ := by
    funext u
    dsimp only [centeredCollarD,D']
    ring
  simpa only [hAA,hBB,hDD] using And.intro h₁ (And.intro h₂ h₃)

/-- The differential in the source parameters and the graph readout are
bound together before any of the jet estimates are used. -/
theorem prepare_joint_intrinsic_flux_germ
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) (J : ParabolicFieldIndex κ → Set ((σ ⊕ Fin 3) → ℝ))
    (Ja : Set ((σ ⊕ Fin 3) → ℝ)) (hJ : ∀ i,RD (J i)) (hJa : RD Ja) :
    ∃ C : ℝ,1≤C ∧ ∀ {a b w : ℝ} {Γ : ℝ → ℝ} {d v : Plane → ℝ}
      {E : Set Plane} {keep : Plane → Prop} {pos : Bool} {sOut DOut n : ℕ},
      let α := transverseResidual Γ d
      let ell := flux α a b
      let R := Ioo a b ×ˢ Ioo (-w) w
      let R' := Ioo 0 ell ×ˢ Ioo (-w) w
      (S : TransverseSeed Γ d a b pos) →
      (V : TransverseCollarGeometry S.point (fun z => (Γ z,z)) d v E keep 0 ell a b w sOut DOut n) →
      IntervalIntegrable α volume a b → ContDiffOn ℝ ∞ α (Ioo a b) →
      (∀ z∈Ioo a b,residualSign (α z) pos) → 0<ell → 0<w →
      (∀ z∈Ioo a b,DifferentiableAt ℝ (fun z => d (Γ z,z)) z) →
      (∀ z∈Ioo a b,DifferentiableAt ℝ (fun z => v (Γ z,z)) z) →
      ∀ (p : σ → ℝ) (F : κ → Plane → ℝ) (B : ParabolicFieldIndex κ → ℝ) (ref y₀ z₀ : ℝ),
      let f := parabolicFields F Γ id (fun z => d (Γ z,z)) (fun z => v (Γ z,z)) α ref y₀ z₀
      (∀ i,ContDiffOn ℝ ∞ (f i) R) →
      (∀ i,RealizesOn (J i) p (f i) R) → RealizesOn Ja p (fun q => α q.1) R →
      (∀ i q,q∈R → |f i q|≤B i) →
      ∃ G : Set Plane, MeasurableSet G ∧ G⊆R' ∧
        MeasurableSet (parabolicEval S.point d v '' G) ∧
        ENNReal.ofReal (ell*w)≤(2*(n:ℝ≥0∞))*volume (parabolicEval S.point d v '' G) ∧
        ∀ q∈G,
          let A := fun s => (S.point s).1-ref*(S.point s).2-y₀
          let Hb := fun s => (S.point s).2-z₀
          let D := fun s => d (S.point s)-ref
          let v' := v ∘ S.point
          (∀ i j k,j+k≤N → |mixedJet (F i ∘ parabolicEval S.point d v) j k q|
            ≤ C*B (Sum.inl i)/(ell^j*(2*w)^k)) ∧
          (∀ j,j≤N → |iteratedDeriv j A q.1|≤C*B (Sum.inr 0)/ell^j ∧
            |iteratedDeriv j Hb q.1|≤C*B (Sum.inr 1)/ell^j ∧
            |iteratedDeriv j D q.1|≤C*B (Sum.inr 2)/ell^j ∧
            |iteratedDeriv j v' q.1|≤C*B (Sum.inr 3)/ell^j) ∧
          (∀ j k,j+k≤N →
            |mixedJet (fun x : Plane => ((V.differential ![x.1,x.2]).det)⁻¹) j k q|
              ≤ C*B (Sum.inr 4)/(ell^j*(2*w)^k)) := by
  obtain ⟨C,hC,hPrep⟩ := prepare_transverse_collar_fields hDD hCell hHardt hQE N J Ja hJ hJa
  refine ⟨C,hC,?_⟩
  intro a b w Γ d v E keep pos sOut DOut n α ell R R' S V hI hSmooth hSign hell hw hD hV p F B ref y₀ z₀
    f hSm hRead hA hAmp
  obtain ⟨G,hGm,hGR,hIm,hGA,hJets⟩ := hPrep p S hI hSmooth hSign hell hw f B hSm hRead hA hAmp
    V.differential n V.derivative V.det_lower V.multiplicity
  refine ⟨G,hGm,hGR,hIm,hGA,?_⟩
  intro q hq
  dsimp only
  have ho : IsOpen R' := isOpen_Ioo.prod isOpen_Ioo
  have read {i : ParabolicFieldIndex κ} {g : Plane → ℝ} (h : EqOn (fluxPush S.clock.val.symm (f i)) g R')
      (j k : ℕ) (hjk : j+k≤N) : |mixedJet g j k q|≤C*B i/(ell^j*(2*w)^k) := by
    rw [← mixedJet_eq_of_eqOn_open ho h j k (hGR hq)]
    exact hJets q hq i j k hjk
  have seed (i : Fin 4) (g : ℝ → ℝ)
      (h : EqOn (fluxPush S.clock.val.symm (f (Sum.inr i.castSucc))) (g ∘ Prod.fst) R')
      (j : ℕ) (hj : j≤N) : |iteratedDeriv j g q.1|≤C*B (Sum.inr i.castSucc)/ell^j := by
    have h' := read h j 0 (by simpa only [add_zero] using hj)
    simpa only [mixedJet_zero_right,horizontalJet_eq_iteratedDeriv,Function.comp_def,pow_zero,mul_one] using h'
  refine ⟨?_,?_,?_⟩
  · intro i j k hj
    apply read (i:=Sum.inl i) _ j k hj
    intro x hx
    have he := S.original_height x.1 hx.1
    simp only [fluxPush,f,parabolicFields,Sum.elim_inl,parabolicEval,collarPoint,collarMap,
      Matrix.cons_val_zero,Matrix.cons_val_one,he,parabolicBaseMap,Function.comp_def,id_eq]
  · intro j hj
    refine ⟨seed 0 _ ?_ j hj,seed 1 _ ?_ j hj,seed 2 _ ?_ j hj,seed 3 _ ?_ j hj⟩
    all_goals intro x hx
    all_goals have he := S.original_height x.1 hx.1
    all_goals simp [fluxPush,f,parabolicFields,he,Function.comp_def]
  · intro j k hj
    apply read (i:=Sum.inr 4) _ j k hj
    intro x hx
    have he := flux_collar_det_readout S V hD hV ![x.1,x.2] (show ![x.1,x.2]∈fluxRectangle 0 ell w from hx)
    change (parabolicJacobian α (fun z => d (Γ z,z)) (fun z => v (Γ z,z)) id
      (S.clock.val.symm x.1,x.2))⁻¹ = ((V.differential ![x.1,x.2]).det)⁻¹
    exact (congrArg Inv.inv he).symm

end

end PaperI.CommonNullAssignment
