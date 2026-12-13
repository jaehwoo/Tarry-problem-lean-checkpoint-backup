import PaperILean.CommonNullRelativeFromPhysical

/-! Read the actual bounded parent transverse derivative directly on the
cap or signed flux patch and use that same derivative in joint preparation. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory MvPolynomial
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem prepare_actual_buffered_cap_germ_local_relative
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) (parent : κ) {D V : Set ((σ ⊕ Fin 3) → ℝ)} {F : κ → Set ((σ ⊕ Fin 3) → ℝ)}
    (hD : RD D) (hV : RD V) (hF : ∀ i,RD (F i)) :
    ∃ C : ℝ,1≤C ∧ ∀ {a b z w L P δ M : ℝ} {d v : Plane → ℝ} {E : Set Plane}
      {keep : Plane → Prop} {frame : Plane → Fin 6 → ℝ} {sOut DOut n ratePow framePow : ℕ},
      let γ := horizontalSeed z
      let s₀ := (a+b)/2
      let ref := d (γ s₀)
      let y₀ := (γ s₀).1-ref*(γ s₀).2
      let z₀ := (γ s₀).2
      (Q : TransverseCollarGeometry γ γ d v E keep a b a b w sOut DOut n) →
      2≤P → δ≤1 → a<b → 0<w → 1≤L → b-a≤L →
      (∀ s∈Ioo a b,CertifiedBox P δ M ratePow framePow E d v frame (γ s)) →
      ContDiffOn ℝ ∞ d E → ContDiffOn ℝ ∞ v E →
      ∀ (p : σ → ℝ) (f : κ → Plane → ℝ) (B : κ → ℝ),
      RealizesOn D p d E → RealizesOn V p v E →
      (∀ i,RealizesOn (F i) p (f i) E) → (∀ i,ContDiffOn ℝ ∞ (f i) E) →
      (∀ i x, x∈fluxRectangle a b w → |f i (collarPoint γ d v x)|≤B i) →
      ∀ U : ℝ, (∀ q∈Ioo a b ×ˢ Ioo (-w) w,
        |derivY (f parent ∘ parabolicEval γ d v) q|≤U) →
      Nonempty (RelativeJointGerm N γ d v a b w C n (fun x => (Q.differential x).det) f
        (preparedSeedAmplitudes B (P^ratePow) L) ref y₀ z₀ parent U) := by
  let σ' := σ ⊕ Fin 4
  let D' := extendFieldCoefficients (β:=Fin 4) D
  let V' := extendFieldCoefficients (β:=Fin 4) V
  let F' := fun i => extendFieldCoefficients (β:=Fin 4) (F i)
  obtain ⟨C,hC,hPrep⟩ := prepare_original_cap_germ_from_physical_lists_relative hDD hCell hHardt hQE N parent
    (D:=D') (V:=V') (F:=F') (extendFieldCoefficients_definable hD)
    (extendFieldCoefficients_definable hV) (fun i => extendFieldCoefficients_definable (hF i))
    (X (Sum.inr 0)) (X (Sum.inr 1)) (X (Sum.inr 2)) (X (Sum.inr 3))
  refine ⟨C,hC,?_⟩
  intro a b z w L P δ M d v E keep frame sOut DOut n ratePow framePow γ s₀ ref y₀ z₀ Q
    hP hδ hab hw hL hLen box hd hv p f B hd' hv' hF' hf hAmp U hRel
  let u : Fin 4 → ℝ := ![z,ref,y₀,z₀]
  let p' : σ' → ℝ := Sum.elim p u
  have h₀ : s₀∈Ioo a b := ⟨by dsimp [s₀]; linarith,by dsimp [s₀]; linarith⟩
  have hP₁ : 1≤P := by linarith
  have hU : 1≤P^ratePow := one_le_pow₀ hP₁
  have hΓ (s : ℝ) (hs : s∈Ioo a b) : γ s∈E := (box s hs).carrier_subset (box s hs).mem_carrier
  have hγ : ContDiffOn ℝ ∞ γ (Ioo a b) := contDiff_id.contDiffOn.prodMk contDiffOn_const
  have hSD := hd.comp hγ hΓ
  have hSV := hv.comp hγ hΓ
  have hD₀ (s : ℝ) (hs : s∈Ioo a b) : DifferentiableAt ℝ (d ∘ γ) s :=
    (hSD.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
  have hV₀ (s : ℝ) (hs : s∈Ioo a b) : DifferentiableAt ℝ (v ∘ γ) s :=
    (hSV.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
  have hRate (s : ℝ) (hs : s∈Ioo a b) : DifferentiableAt ℝ d (γ s) ∧
      fderiv ℝ d (γ s) (d (γ s),1)=v (γ s) ∧
      |fderiv ℝ d (γ s) (1,0)|≤P^ratePow ∧ |v (γ s)|≤P^ratePow := by
    obtain ⟨hd₁,_,hZ,hY,_,_,hV₁⟩ := (box s hs).small_rates (γ s) (box s hs).mem_carrier
    exact ⟨hd₁.differentiableAt (by simp),hZ,hY.trans (mul_le_of_le_one_right (by positivity) hδ),hV₁⟩
  have hAmp' := prepared_cap_input_local_amplitudes Q hU hL hLen h₀ hD₀ hV₀ hRate hAmp
  have start := hPrep (a:=a) (b:=b) (w:=w) (d:=d) (v:=v) (E:=E) (keep:=keep)
    (sOut:=sOut) (DOut:=DOut) (n:=n) p'
  let result (z r y v₀ : ℝ) :=
    let γ := horizontalSeed z
    ∀ (Q : TransverseCollarGeometry γ γ d v E keep a b a b w sOut DOut n),
    (∀ s∈Ioo a b,γ s∈E) →
    (∀ i q,q∈Ioo a b ×ˢ Ioo (-w) w →
      |parabolicFields f id (fun _ => z) (d ∘ γ) (v ∘ γ) (fun _ => 1) r y v₀ i q|≤
        preparedSeedAmplitudes B (P^ratePow) L i) →
    (∀ q∈Ioo a b ×ˢ Ioo (-w) w,
      |derivY (f parent ∘ parabolicEval γ d v) q|≤U) →
    Nonempty (RelativeJointGerm N γ d v a b w C n (fun x => (Q.differential x).det) f
      (preparedSeedAmplitudes B (P^ratePow) L) r y v₀ parent U)
  have h : result (eval p' (X (Sum.inr 0))) (eval p' (X (Sum.inr 1)))
      (eval p' (X (Sum.inr 2))) (eval p' (X (Sum.inr 3))) := by
    intro Q' hh hAmp'' hRel'
    exact start Q' hab hw hh hd hv (extendFieldCoefficients_realize hd' u)
      (extendFieldCoefficients_realize hv' u) f (preparedSeedAmplitudes B (P^ratePow) L)
      (fun i => extendFieldCoefficients_realize (hF' i) u) hf hAmp'' U hRel'
  have he (i : Fin 4) : eval p' (X (Sum.inr i))=u i := by rw [eval_X]; rfl
  rw [he,he,he,he] at h
  exact h Q hΓ hAmp' hRel

theorem prepare_actual_buffered_flux_germ_local_relative
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ κ : Type} [Finite σ] [Fintype κ]
    (N : ℕ) (parent : κ) {G A : Set ((σ ⊕ Fin 2) → ℝ)} {D V : Set ((σ ⊕ Fin 3) → ℝ)}
    {F : κ → Set ((σ ⊕ Fin 3) → ℝ)} (hG : RD G) (hA : RD A)
    (hD : RD D) (hV : RD V) (hF : ∀ i,RD (F i)) :
    ∃ C : ℝ,1≤C ∧ ∀ {a b w L P δ M : ℝ} {Γ : ℝ → ℝ} {d v : Plane → ℝ}
      {E : Set Plane} {keep : Plane → Prop} {pos : Bool}
      {frame : Plane → Fin 6 → ℝ} {sOut DOut n ratePow framePow : ℕ},
      let α := transverseResidual Γ d
      let ell := flux α a b
      (S : TransverseSeed Γ d a b pos) →
      (Q : TransverseCollarGeometry S.point (fun z => (Γ z,z)) d v E keep 0 ell a b w sOut DOut n) →
      2≤P → δ≤1 → 0<ell → 0<w → 1≤L → ell≤L →
      IntervalIntegrable α volume a b → ContDiffOn ℝ ∞ α (Ioo a b) →
      (∀ z∈Ioo a b,residualSign (α z) pos) → ContDiffOn ℝ ∞ Γ (Ioo a b) →
      (∀ s∈Ioo 0 ell,CertifiedBox P δ M ratePow framePow E d v frame (S.point s)) →
      ContDiffOn ℝ ∞ d E → ContDiffOn ℝ ∞ v E →
      ∀ (p : σ → ℝ) (f : κ → Plane → ℝ) (B : κ → ℝ),
      (∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈G ↔ y=Γ z) →
      (∀ z∈Ioo a b,∀ y,Sum.elim p ![z,y]∈A ↔ y=α z) →
      RealizesOn D p d E → RealizesOn V p v E →
      (∀ i,RealizesOn (F i) p (f i) E) → (∀ i,ContDiffOn ℝ ∞ (f i) E) →
      (∀ i x, x∈fluxRectangle 0 ell w → |f i (collarPoint S.point d v x)|≤B i) →
      ∀ U : ℝ, (∀ q∈Ioo (0:ℝ) ell ×ˢ Ioo (-w) w,
        |derivY (f parent ∘ parabolicEval S.point d v) q|≤U) →
      let q₀ := S.point (ell/2)
      Nonempty (RelativeJointGerm N S.point d v 0 ell w C n (fun x => (Q.differential x).det) f
        (preparedSeedAmplitudes B (P^ratePow) L) (d q₀) (q₀.1-d q₀*q₀.2) q₀.2 parent U) := by
  let σ' := σ ⊕ Fin 3
  let G' := extendCurveCoefficients (β:=Fin 3) G
  let A' := extendCurveCoefficients (β:=Fin 3) A
  let D' := extendFieldCoefficients (β:=Fin 3) D
  let V' := extendFieldCoefficients (β:=Fin 3) V
  let F' := fun i => extendFieldCoefficients (β:=Fin 3) (F i)
  obtain ⟨C,hC,hPrep⟩ := prepare_original_slot_flux_germ_relative hDD hCell hHardt hQE N parent
    (M:=G') (αGraph:=A') (D:=D') (V:=V') (F:=F')
    (extendCurveCoefficients_definable hG) (extendCurveCoefficients_definable hA)
    (extendFieldCoefficients_definable hD) (extendFieldCoefficients_definable hV)
    (fun i => extendFieldCoefficients_definable (hF i)) (X (Sum.inr 0)) (X (Sum.inr 1)) (X (Sum.inr 2))
  refine ⟨C,hC,?_⟩
  intro a b w L P δ M Γ d v E keep pos frame sOut DOut n ratePow framePow α ell S Q
    hP hδ hEll hw hL hLen hInt hα hs hΓ box hd hv p f B hG' hA' hd' hv' hF' hf hAmp U hRel q₀
  let u : Fin 3 → ℝ := ![d q₀,q₀.1-d q₀*q₀.2,q₀.2]
  let p' : σ' → ℝ := Sum.elim p u
  have h₀ : ell/2∈Ioo 0 ell := ⟨by linarith,by linarith⟩
  have hU : 1≤P^ratePow := one_le_pow₀ (by linarith)
  have hArc : graphArc a b Γ⊆E := by
    rintro ⟨y,z⟩ ⟨hz,hy⟩
    have h := S.clock.val.map_source (show z∈S.clock.val.source by rw [S.clock.property.1]; exact hz)
    have hx : S.clock.val z∈Ioo 0 ell := by simpa only [S.clock.property.2.1] using h
    have hb := (box _ hx).carrier_subset (box _ hx).mem_carrier
    rw [S.graph _ hz] at hb
    change y=Γ z at hy
    rw [hy]
    exact hb
  have hSeed₀ (z : ℝ) (hz : z∈Ioo a b) : (Γ z,z)∈E := hArc ⟨hz,rfl⟩
  have hGeo := hΓ.prodMk contDiff_id.contDiffOn
  have hSD := hd.comp hGeo hSeed₀
  have hSV := hv.comp hGeo hSeed₀
  have hD₀ (z : ℝ) (hz : z∈Ioo a b) : DifferentiableAt ℝ (fun z => d (Γ z,z)) z :=
    (hSD.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have hV₀ (z : ℝ) (hz : z∈Ioo a b) : DifferentiableAt ℝ (fun z => v (Γ z,z)) z :=
    (hSV.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have hRate (s : ℝ) (hs : s∈Ioo 0 ell) : DifferentiableAt ℝ d (S.point s) ∧
      fderiv ℝ d (S.point s) (d (S.point s),1)=v (S.point s) ∧
      |fderiv ℝ d (S.point s) (1,0)|≤P^ratePow ∧ |v (S.point s)|≤P^ratePow := by
    obtain ⟨hd₁,_,hZ,hY,_,_,hV₁⟩ := (box s hs).small_rates (S.point s) (box s hs).mem_carrier
    exact ⟨hd₁.differentiableAt (by simp),hZ,hY.trans (mul_le_of_le_one_right (by positivity) hδ),hV₁⟩
  have hAmp' := prepared_flux_input_local_amplitudes S Q hU hL hLen h₀ hD₀ hV₀ hRate hAmp
  have start := hPrep S Q hInt hα hs hEll hw hΓ hd hv hArc p' f (preparedSeedAmplitudes B (P^ratePow) L)
    (extendCurveCoefficients_realize hG' u) (extendCurveCoefficients_realize hA' u)
    (extendFieldCoefficients_realize hd' u) (extendFieldCoefficients_realize hv' u)
    (fun i => extendFieldCoefficients_realize (hF' i) u) hf
  simp only [eval_X] at start
  have hSlot₀ : p' (Sum.inr 0)=d q₀ := rfl
  have hSlot₁ : p' (Sum.inr 1)=q₀.1-d q₀*q₀.2 := rfl
  have hSlot₂ : p' (Sum.inr 2)=q₀.2 := rfl
  rw [hSlot₀,hSlot₁,hSlot₂] at start
  apply start hAmp' U
  intro q hq
  have hIn : S.clock.val q.1∈Ioo 0 ell := by
    have h := S.clock.val.map_source (show q.1∈S.clock.val.source by
      rw [S.clock.property.1]
      exact hq.1)
    simpa only [S.clock.property.2.1] using h
  have hRaw : (fun t => parabolicFields f Γ id (fun z => d (Γ z,z)) (fun z => v (Γ z,z)) α
      (d q₀) (q₀.1-d q₀*q₀.2) q₀.2 (Sum.inl parent) (q.1,t)) =
      (fun t => f parent (parabolicEval S.point d v (S.clock.val q.1,t))) := by
    funext t
    have hSeed := S.graph q.1 hq.1
    simp only [parabolicFields,Sum.elim_inl,parabolicEval,collarPoint,collarMap,
      Matrix.cons_val_zero,Matrix.cons_val_one,hSeed,parabolicBaseMap,id_eq]
  change |deriv (fun t => parabolicFields f Γ id (fun z => d (Γ z,z)) (fun z => v (Γ z,z)) α
      (d q₀) (q₀.1-d q₀*q₀.2) q₀.2 (Sum.inl parent) (q.1,t)) q.2|≤U
  rw [hRaw]
  exact hRel (S.clock.val q.1,q.2) ⟨hIn,hq.2⟩


end

end PaperI.CommonNullAssignment
