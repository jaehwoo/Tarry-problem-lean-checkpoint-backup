import PaperILean.OriginalFullParentCoreOuterFormula

/-! The anchor condition chosen before coefficient integration. The reference
coordinates are quantified once, jointly for the complete original phase. -/

noncomputable section
namespace PaperI.FullParentCore
open Set FirstOrder PaperI.BoundedCharacteristic
open scoped Matrix Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def coreInnerModelRelation (k n : ℕ) (H δ : ℝ) :
    Set (((MonomialIndex k ⊕ Fin 6) ⊕ ModelDatumIndex k) → ℝ) :=
  {x | CoreInnerModelAt (modelDatumOfCoordinates (x ∘ Sum.inr))
    (fun i => x (Sum.inl (Sum.inl i))) n H δ (fun j => x (Sum.inl (Sum.inr j)))}

theorem coreInnerModelRelation_definable (k n : ℕ) (H δ : ℝ) (hH : 1 ≤ H) :
    (univ : Set ℝ).Definable Language.ring (coreInnerModelRelation k n H δ) := by
  let α := (MonomialIndex k ⊕ Fin 6) ⊕ ModelDatumIndex k
  let F : MonomialIndex k → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inl i))
  let g : Fin 6 → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inr i))
  let D : MonomialIndex k → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inr (Sum.inl i))
  let x : Fin 5 → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inr (Sum.inr i))
  let J := jointCoreFramePolynomial F g
  convert innerModelCertificate_definable n F J D g (x 0) (x 1) (x 2) (x 3) (x 4) H (1/H) δ hH rfl using 1
  ext v
  have hJ : (fun i => MvPolynomial.eval v (J i)) =
      originalUpperCoefficientPullback (fun i => v (Sum.inl (Sum.inl i))) (fun j => v (Sum.inl (Sum.inr j))) := by
    simpa only [F,g,MvPolynomial.eval_X] using jointCoreFramePolynomial_eval F g v
  simp only [coreInnerModelRelation,Set.mem_setOf_eq,CoreInnerModelAt,modelDatumOfCoordinates,Function.comp_def,
    F,g,D,x,MvPolynomial.eval_X,hJ]
  change _ ↔ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [hJ]

theorem coreInnerModel_fixed_format_and_choice {k : ℕ} (hQE : PublishedRealSemialgebraicity)
    (hHardt : PublishedSemialgebraicHardtTriviality) (n : ℕ) (H δ : ℝ) (hH : 1 ≤ H)
    (S : Set (((MonomialIndex k) ⊕ Fin 6) → ℝ))
    (hS : (univ : Set ℝ).Definable Language.ring S) :
    let C := coreInnerModelRelation k n H δ ∩ {x | x ∘ Sum.inl ∈ S}
    let A := projectionDomain C
    (∃ s d : ℕ, ∀ F : CoefficientSpace k, ∃ B : Finset (MvPolynomial (Fin 6) ℝ),
      B.card ≤ s ∧ (∀ q ∈ B, q.totalDegree ≤ d) ∧
      PolynomialSignDetermined B {g | Sum.elim F g ∈ S ∧ ∃ D, CoreInnerModelAt D F n H δ g}) ∧
    (∃ selector : A → (ModelDatumIndex k → ℝ), Measurable selector ∧ ∀ p : A,
      Sum.elim p.val (selector p) ∈ C) := by
  dsimp only
  let C := coreInnerModelRelation k n H δ ∩ {x | x ∘ Sum.inl ∈ S}
  have hc : (univ : Set ℝ).Definable Language.ring C := (coreInnerModelRelation_definable k n H δ hH).inter
    (hS.preimage_comp Sum.inl)
  have hA0 : (univ : Set ℝ).Definable Language.ring (projectionDomain C) := realDefinable_exists hc
  have hA := hQE.finite_sign_description (projectionDomain C) hA0
  have hEq (F : CoefficientSpace k) : projectionFiber (projectionDomain C) F =
      {g | Sum.elim F g ∈ S ∧ ∃ D, CoreInnerModelAt D F n H δ g} := by
    ext g
    change (∃ w : ModelDatumIndex k → ℝ, Sum.elim (Sum.elim F g) w ∈ C) ↔ _
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨hw.2,modelDatumOfCoordinates w,hw.1⟩
    · rintro ⟨hg,D,hD⟩
      refine ⟨modelDatumCoordinates D,?_,hg⟩
      change CoreInnerModelAt (modelDatumOfCoordinates (modelDatumCoordinates D)) F n H δ g
      rwa [modelDatumOfCoordinates_modelDatumCoordinates]
  refine ⟨?_,published_semialgebraic_borel_selection hQE hHardt C (hQE.finite_sign_description C hc)⟩
  simpa only [hEq] using hasPolynomialSignDescription_uniform_fiber_sign_format hA

def anchoredOuterBoxCertificate {k : ℕ} (D : CoreModelDatum k) (F : CoefficientSpace k) (n : ℕ)
    (q : PhysicalSpace) (C : PositiveFrame) (W : CoreOuterThresholds) (H M : ℝ) (g : Fin 6 → ℝ) : Prop :=
  ∀ p : Plane, p ∈ Metric.ball 0 (20*(1+M)) → ∃ u : Fin 6 → ℝ,
    algebraicBoxRoot (originalUpperCoefficientPullback F g) n D.r D.B D.gamma
      (originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H (1+M))) (originalModelBoxSlopeRadius H) p u ∧
    CoreOuterFrame F n q C W H (originalUpperAffineComp g u)

theorem anchoredOuterBoxCertificate_definable {k : ℕ} (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H M : ℝ) (hP : 2≤W.stop) (hpiv : 0≤W.pivot) :
    (univ : Set ℝ).Definable Language.ring {v : ((MonomialIndex k ⊕ Fin 6) ⊕ ModelDatumIndex k) → ℝ |
      anchoredOuterBoxCertificate (modelDatumOfCoordinates (v ∘ Sum.inr))
        (fun i => v (Sum.inl (Sum.inl i))) n q C W H M (fun j => v (Sum.inl (Sum.inr j)))} := by
  let α := (MonomialIndex k ⊕ Fin 6) ⊕ ModelDatumIndex k
  let β := (α ⊕ Fin 2) ⊕ Fin 6
  let x : Fin 2 → MvPolynomial β ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inr i))
  let u : Fin 6 → MvPolynomial β ℝ := fun i => MvPolynomial.X (Sum.inr i)
  let g : Fin 6 → MvPolynomial β ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
  let F : MonomialIndex k → MvPolynomial β ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
  let D : Fin 5 → MvPolynomial β ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))
  let J := jointCoreFramePolynomial F g
  let ρ := originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H (1+M))
  let σ := originalModelBoxSlopeRadius H
  have hLocal := algebraicBoxRoot_definable J n (D 0) (D 1) (D 2) (MvPolynomial.C ρ) (MvPolynomial.C σ) (x 0) (x 1) u
  have hFull := polynomialMap_preimage_definable (Sum.elim F (polynomialUpperComp g u))
    (coreOuterFrame_definable n q C W H hP hpiv)
  have hL : (univ : Set ℝ).Definable Language.ring {w : (α ⊕ Fin 2) → ℝ |
      ∃ u' : Fin 6 → ℝ,
        let v := w ∘ Sum.inl
        let Fv : CoefficientSpace k := fun i => v (Sum.inl (Sum.inl i))
        let gv : Fin 6 → ℝ := fun i => v (Sum.inl (Sum.inr i))
        let Dv := modelDatumOfCoordinates (v ∘ Sum.inr)
        algebraicBoxRoot (originalUpperCoefficientPullback Fv gv) n Dv.r Dv.B Dv.gamma ρ σ
          (w (Sum.inr 0),w (Sum.inr 1)) u' ∧ CoreOuterFrame Fv n q C W H (originalUpperAffineComp gv u')} := by
    convert realDefinable_exists (hLocal.inter hFull) using 1
    ext w
    apply exists_congr
    intro u'
    let z := Sum.elim w u'
    have he : (fun i => MvPolynomial.eval z (J i)) =
        originalUpperCoefficientPullback (fun i => w (Sum.inl (Sum.inl (Sum.inl i))))
          (fun i => w (Sum.inl (Sum.inl (Sum.inr i)))) := by
      simpa only [F,g,z,MvPolynomial.eval_X,Sum.elim_inl] using jointCoreFramePolynomial_eval F g z
    have hF : (fun i => MvPolynomial.eval z (Sum.elim F (polynomialUpperComp g u) (Sum.inl i))) =
        fun i => w (Sum.inl (Sum.inl (Sum.inl i))) := by
      funext i
      simp only [F,z,Sum.elim_inl,MvPolynomial.eval_X]
    have hg : (fun i => MvPolynomial.eval z (Sum.elim F (polynomialUpperComp g u) (Sum.inr i))) =
        originalUpperAffineComp (fun i => w (Sum.inl (Sum.inl (Sum.inr i)))) u' := by
      simpa only [F,g,u,z,MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr] using polynomialUpperComp_eval g u z
    change _ ↔ z ∈ _ ∩ _
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,he,modelDatumOfCoordinates,Function.comp_def,
      hF,hg,D,x,u,MvPolynomial.eval_X,MvPolynomial.eval_C]
    change _ ↔
      algebraicBoxRoot (fun i => MvPolynomial.eval z (J i)) n _ _ _ ρ σ _ _ ∧
      CoreOuterFrame (fun i => MvPolynomial.eval z (Sum.elim F (polynomialUpperComp g u) (Sum.inl i))) n q C W H
        (fun i => MvPolynomial.eval z (Sum.elim F (polynomialUpperComp g u) (Sum.inr i)))
    rw [he,hF,hg]
    rfl
  let rad : MvPolynomial (α ⊕ Fin 2) ℝ := MvPolynomial.C (20*(1+M))
  have hBox := (realPolynomial_lt_definable (MvPolynomial.X (Sum.inr (0 : Fin 2))) rad).inter
    ((realPolynomial_lt_definable (-MvPolynomial.X (Sum.inr (0 : Fin 2))) rad).inter
      ((realPolynomial_lt_definable (MvPolynomial.X (Sum.inr (1 : Fin 2))) rad).inter
        (realPolynomial_lt_definable (-MvPolynomial.X (Sum.inr (1 : Fin 2))) rad)))
  convert realDefinable_forall (hBox.compl.union hL) using 1
  ext v
  simp only [Set.mem_setOf_eq,anchoredOuterBoxCertificate,Set.mem_union,mem_compl_iff,or_iff_not_imp_left,not_not,Set.mem_inter_iff,
    rad,MvPolynomial.eval_X,MvPolynomial.eval_C,map_neg,Sum.elim_inr,Sum.elim_inl,Function.comp_def]
  constructor
  · intro hv w hw
    apply hv (w 0,w 1)
    simp only [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_eq_max_neg,max_lt_iff]
    exact ⟨⟨hw.1,hw.2.1⟩,hw.2.2⟩
  · intro hv p hp
    have h := hv ![p.1,p.2]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at h
    apply h
    simp only [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_eq_max_neg,max_lt_iff] at hp
    exact ⟨hp.1.1,hp.1.2,hp.2⟩

theorem anchoredOuterBoxCertificate_of_modelBox {k : ℕ} {F : CoefficientSpace k} {n N : ℕ}
    {q : PhysicalSpace} {C : PositiveFrame} {W : CoreOuterThresholds} {H M δ Ca Cp τ a : ℝ}
    {g : Fin 6 → ℝ} {D : CoreModelDatum k} {e : Fin 3 → ℝ} {b d : OriginalComplexNullParameters → ℂ}
    (h : OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n N D.r D.B D.gamma
      H (1+M) δ Ca Cp τ (originalModelBoxPhysicalCenter q C g) (originalModelBoxPhysicalFrame C g) e a b d)
    (hH : 1≤H) (hM : 0≤M) (hrγ : D.r*D.gamma=0)
    (hOuter : ∀ p : Plane, originalFrameModelParameters D.gamma g p ∈ Metric.ball 0 (20*(1+M)) →
      CoreOuterFrame F n q C W H (originalFrameModelChart g D.r D.B D.gamma b d p)) :
    anchoredOuterBoxCertificate D F n q C W H M g := by
  intro p hp
  let u := originalModelBoxActualFrame D.r D.B D.gamma b d p
  let q' := tangentPoint (originalUpperAffineComp g u)
  have hQ : originalFrameModelParameters D.gamma g q' = p := by
    have hU : tangentPoint u = originalNullModelParameters D.gamma p := by
      have he := originalModelBoxActualFrame_center D.r D.B D.gamma b d p
      exact Prod.ext (congrFun he 1) (congrFun he 2)
    change originalNullCartesianParameters D.gamma (modelCenterChart (g 3) (tangentPoint g)
      (tangentPoint (originalUpperAffineComp g u))) = p
    rw [originalComp_tangentPoint,hU,originalNullCartesianParameters_model]
  have hRoot' : tangentPoint u = originalNullModelParameters D.gamma p := by
    have he := originalModelBoxActualFrame_center D.r D.B D.gamma b d p
    exact Prod.ext (congrFun he 1) (congrFun he 2)
  have hRoot := (original_model_box_iff_frame_in_root_discs h hH (by linarith) hrγ p hp u
    ⟨congrArg Prod.fst hRoot',congrArg Prod.snd hRoot'⟩).mpr rfl
  refine ⟨u,⟨congrArg Prod.fst hRoot',congrArg Prod.snd hRoot',hRoot.1,hRoot.2.1,hRoot.2.2⟩,?_⟩
  have hO := hOuter q' (hQ.symm ▸ hp)
  unfold originalFrameModelChart at hO
  rwa [hQ] at hO

def quantifiedCoreRelation {k : ℕ} (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H M δ : ℝ) (S : Set ((MonomialIndex k ⊕ Fin 6) → ℝ)) :
    Set (((MonomialIndex k ⊕ Fin 6) ⊕ ModelDatumIndex k) → ℝ) :=
  (coreInnerModelRelation k n H δ ∩ {x | x ∘ Sum.inl ∈ S}) ∩
  {v | anchoredOuterBoxCertificate (modelDatumOfCoordinates (v ∘ Sum.inr))
    (fun i => v (Sum.inl (Sum.inl i))) n q C W H M (fun j => v (Sum.inl (Sum.inr j)))}

theorem quantifiedCore_semialgebraic_format {k : ℕ} (hQE : PublishedRealSemialgebraicity)
    (hHardt : PublishedSemialgebraicHardtTriviality) (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H M δ : ℝ) (hH : 1≤H) (hP : 2≤W.stop) (hpiv : 0≤W.pivot)
    (S : Set ((MonomialIndex k ⊕ Fin 6) → ℝ)) (hS : (univ : Set ℝ).Definable Language.ring S) :
    let R := quantifiedCoreRelation n q C W H M δ S
    let A := projectionDomain R
    (∃ s d : ℕ, ∀ F : CoefficientSpace k, ∃ B : Finset (MvPolynomial (Fin 6) ℝ), B.card≤s ∧
      (∀ P ∈ B, P.totalDegree≤d) ∧ PolynomialSignDetermined B (projectionFiber A F)) ∧
    (∃ f : A → (ModelDatumIndex k → ℝ), Measurable f ∧ ∀ w : A, Sum.elim w.val (f w) ∈ R) := by
  dsimp only
  let R := quantifiedCoreRelation n q C W H M δ S
  have hR : (univ : Set ℝ).Definable Language.ring R :=
    ((coreInnerModelRelation_definable k n H δ hH).inter (hS.preimage_comp Sum.inl)).inter
      (anchoredOuterBoxCertificate_definable n q C W H M hP hpiv)
  have hA : (univ : Set ℝ).Definable Language.ring (projectionDomain R) := realDefinable_exists hR
  exact ⟨hasPolynomialSignDescription_uniform_fiber_sign_format (hQE.finite_sign_description _ hA),
    published_semialgebraic_borel_selection hQE hHardt R (hQE.finite_sign_description R hR)⟩

theorem quantifiedCore_fiber_eq {k : ℕ} (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H M δ : ℝ) (S : Set ((MonomialIndex k ⊕ Fin 6) → ℝ))
    (F : CoefficientSpace k)
    (h : ∀ g, Sum.elim F g ∈ S → ∀ D : CoreModelDatum k, CoreInnerModelAt D F n H δ g →
      anchoredOuterBoxCertificate D F n q C W H M g) :
    projectionFiber (projectionDomain (quantifiedCoreRelation n q C W H M δ S)) F =
      {g | Sum.elim F g ∈ S ∧ ∃ D, CoreInnerModelAt D F n H δ g} := by
  ext g
  change (∃ w : ModelDatumIndex k → ℝ, Sum.elim (Sum.elim F g) w ∈ quantifiedCoreRelation n q C W H M δ S) ↔ _
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨hw.1.2,modelDatumOfCoordinates w,hw.1.1⟩
  · rintro ⟨hg,D,hD⟩
    refine ⟨modelDatumCoordinates D,⟨?_,hg⟩,?_⟩
    · change CoreInnerModelAt (modelDatumOfCoordinates (modelDatumCoordinates D)) F n H δ g
      rwa [modelDatumOfCoordinates_modelDatumCoordinates]
    · change anchoredOuterBoxCertificate (modelDatumOfCoordinates (modelDatumCoordinates D)) F n q C W H M g
      rw [modelDatumOfCoordinates_modelDatumCoordinates]
      exact h g hg D hD

end PaperI.FullParentCore
