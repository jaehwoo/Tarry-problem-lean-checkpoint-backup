import PaperILean.CommonNullCapPreparedGerm
import PaperILean.CommonNullPreparedGerm

/-! Prepare the actual transverse parent derivative together with the raw
seed, physical scalars and reciprocal determinant on the same good set. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory Filter
open scoped ContDiff ENNReal Topology
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

private theorem mixedJet_eqOn_relative {U : Set Plane} (ho : IsOpen U)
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

theorem prepare_joint_relative_flux_germ
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) (parent : κ) (J : ParabolicFieldIndex κ → Set ((σ ⊕ Fin 3) → ℝ))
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
      ∀ U : ℝ, (∀ x∈R, |derivY (f (Sum.inl parent)) x|≤U) →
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
              ≤ C*B (Sum.inr 4)/(ell^j*(2*w)^k)) ∧
          (∀ j k,j+k≤N →
            |mixedJet (derivY (F parent ∘ parabolicEval S.point d v)) j k q|
              ≤ C*U/(ell^j*(2*w)^k)) := by
  let J' : ParabolicFieldIndex κ ⊕ Unit → Set ((σ ⊕ Fin 3) → ℝ) :=
    Sum.elim J (fun _ => partialGraph false (J (Sum.inl parent)))
  have hJ' : ∀ i,RD (J' i) := by
    rintro (i | i)
    · exact hJ i
    · exact partialGraph_definable false (hJ (Sum.inl parent))
  obtain ⟨C,hC,hPrep⟩ := prepare_transverse_collar_fields hDD hCell hHardt hQE N J' Ja hJ' hJa
  refine ⟨C,hC,?_⟩
  intro a b w Γ d v E keep pos sOut DOut n α ell R R' S V hI hSmooth hSign hell hw hD hV p F B ref y₀ z₀
    f hSm hRead hA hAmp U hU
  let f' : ParabolicFieldIndex κ ⊕ Unit → Plane → ℝ :=
    Sum.elim f (fun _ => derivY (f (Sum.inl parent)))
  let B' : ParabolicFieldIndex κ ⊕ Unit → ℝ := Sum.elim B (fun _ => U)
  have hoR : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hS' : ∀ i,ContDiffOn ℝ ∞ (f' i) R := by
    rintro (i | i)
    · exact hSm i
    · exact contDiffOn_derivY hoR (hSm (Sum.inl parent))
  have hR' : ∀ i,RealizesOn (J' i) p (f' i) R := by
    rintro (i | i)
    · exact hRead i
    · exact partialGraph_realizesOn hoR (hRead (Sum.inl parent)) false
  have hA' : ∀ i q,q∈R → |f' i q|≤B' i := by
    rintro (i | i)
    · exact hAmp i
    · exact hU
  obtain ⟨G,hGm,hGR,hIm,hGA,hJets⟩ := hPrep p S hI hSmooth hSign hell hw f' B' hS' hR' hA hA'
    V.differential n V.derivative V.det_lower V.multiplicity
  refine ⟨G,hGm,hGR,hIm,hGA,?_⟩
  intro q hq
  dsimp only
  have ho : IsOpen R' := isOpen_Ioo.prod isOpen_Ioo
  have read {i : ParabolicFieldIndex κ} {g : Plane → ℝ} (h : EqOn (fluxPush S.clock.val.symm (f i)) g R')
      (j k : ℕ) (hjk : j+k≤N) : |mixedJet g j k q|≤C*B i/(ell^j*(2*w)^k) := by
    rw [← mixedJet_eqOn_relative ho h j k (hGR hq)]
    exact hJets q hq (Sum.inl i) j k hjk
  have seed (i : Fin 4) (g : ℝ → ℝ)
      (h : EqOn (fluxPush S.clock.val.symm (f (Sum.inr i.castSucc))) (g ∘ Prod.fst) R')
      (j : ℕ) (hj : j≤N) : |iteratedDeriv j g q.1|≤C*B (Sum.inr i.castSucc)/ell^j := by
    have h' := read h j 0 (by simpa only [add_zero] using hj)
    simpa only [mixedJet_zero_right,horizontalJet_eq_iteratedDeriv,Function.comp_def,pow_zero,mul_one] using h'
  refine ⟨?_,?_,?_,?_⟩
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

  · intro j k hjk
    have hParent : EqOn (fluxPush S.clock.val.symm (f (Sum.inl parent)))
        (F parent ∘ parabolicEval S.point d v) R' := by
      intro x hx
      have he := S.original_height x.1 hx.1
      simp only [fluxPush,f,parabolicFields,Sum.elim_inl,parabolicEval,collarPoint,collarMap,
        Matrix.cons_val_zero,Matrix.cons_val_one,he,parabolicBaseMap,Function.comp_def,id_eq]
    have hDeriv : EqOn (fluxPush S.clock.val.symm (f' (Sum.inr ())))
        (derivY (F parent ∘ parabolicEval S.point d v)) R' := by
      intro x hx
      have hc : Continuous (fun t : ℝ => (x.1,t)) := continuous_const.prodMk continuous_id
      have hn : ∀ᶠ t in 𝓝 x.2, (x.1,t)∈R' := hc.continuousAt
        (ho.mem_nhds (by simpa only [Prod.mk.eta] using hx))
      have hEq : (fun t => fluxPush S.clock.val.symm (f (Sum.inl parent)) (x.1,t)) =ᶠ[𝓝 x.2]
          (fun t => (F parent ∘ parabolicEval S.point d v) (x.1,t)) :=
        hn.mono (fun t ht => hParent ht)
      exact hEq.deriv_eq
    rw [← mixedJet_eqOn_relative ho hDeriv j k (hGR hq)]
    exact hJets q hq (Sum.inr ()) j k hjk

theorem prepare_joint_relative_cap_germ
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) (parent : κ) (J : ParabolicFieldIndex κ → Set ((σ ⊕ Fin 3) → ℝ)) (hJ : ∀ i, RD (J i)) :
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
      ∀ U : ℝ, (∀ x∈R, |derivY (f (Sum.inl parent)) x|≤U) →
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
              ≤ C*B (Sum.inr 4)/((b-a)^j*(2*w)^k)) ∧
          (∀ j k,j+k≤N →
            |mixedJet (derivY (F parent ∘ parabolicEval γ d v)) j k q|
              ≤ C*U/((b-a)^j*(2*w)^k)) := by
  let J' : ParabolicFieldIndex κ ⊕ Unit → Set ((σ ⊕ Fin 3) → ℝ) :=
    Sum.elim J (fun _ => partialGraph false (J (Sum.inl parent)))
  have hJ' : ∀ i,RD (J' i) := by
    rintro (i | i)
    · exact hJ i
    · exact partialGraph_definable false (hJ (Sum.inl parent))
  obtain ⟨C, hC, hPrep⟩ := prepare_cap_parameter_fields hDD hCell hHardt hQE N J' hJ' 
  refine ⟨C, hC, ?_⟩
  intro a b z w d v E keep sOut DOut n R γ V hab hw hD hV p F B ref y₀ z₀ f hSm hRead hAmp U hU
  let f' : ParabolicFieldIndex κ ⊕ Unit → Plane → ℝ :=
    Sum.elim f (fun _ => derivY (f (Sum.inl parent)))
  let B' : ParabolicFieldIndex κ ⊕ Unit → ℝ := Sum.elim B (fun _ => U)
  have ho : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hS' : ∀ i,ContDiffOn ℝ ∞ (f' i) R := by
    rintro (i | i)
    · exact hSm i
    · exact contDiffOn_derivY ho (hSm (Sum.inl parent))
  have hR' : ∀ i,RealizesOn (J' i) p (f' i) R := by
    rintro (i | i)
    · exact hRead i
    · exact partialGraph_realizesOn ho (hRead (Sum.inl parent)) false
  have hA' : ∀ i q,q∈R → |f' i q|≤B' i := by
    rintro (i | i)
    · exact hAmp i
    · exact hU
  obtain ⟨G,hGm,hGR,hIm,hGA,hJets⟩ := hPrep V hab hw p f' B' hS' hR' hA' 
  refine ⟨G,hGm,hGR,hIm,hGA,?_⟩
  intro q hq
  dsimp only
  have read {i : ParabolicFieldIndex κ} {g : Plane → ℝ} (h : EqOn (f i) g R)
      (j k : ℕ) (hjk : j+k ≤ N) : |mixedJet g j k q| ≤ C*B i/((b-a)^j*(2*w)^k) := by
    rw [← mixedJet_eqOn_relative ho h j k (hGR hq)]
    exact hJets q hq (Sum.inl i) j k hjk
  have seed (i : Fin 4) (g : ℝ → ℝ) (h : EqOn (f (Sum.inr i.castSucc)) (g ∘ Prod.fst) R)
      (j : ℕ) (hj : j ≤ N) : |iteratedDeriv j g q.1| ≤ C*B (Sum.inr i.castSucc)/(b-a)^j := by
    have h' := read h j 0 (by simpa only [add_zero] using hj)
    simpa only [mixedJet_zero_right, horizontalJet_eq_iteratedDeriv, Function.comp_def, pow_zero, mul_one] using h'
  refine ⟨?_,?_,?_,?_⟩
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

  · intro j k hjk
    exact hJets q hq (Sum.inr ()) j k hjk

end

end PaperI.CommonNullAssignment
