import PaperILean.OriginalFullParentCoreSplitFormat

/-! Borel choice of the actual root frame over the joint anchor and model
parameters. The same root discs and outer phase and physical tests enter the
choice and the quantified whole-box certificate. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Metric FirstOrder PaperI.BoundedCharacteristic
open scoped Classical Matrix
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev CoreAnchorIndex (k : ℕ) := (MonomialIndex k ⊕ Fin 6) ⊕ ModelDatumIndex k

def coreRootAt {k : ℕ} (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H M : ℝ) (v : CoreAnchorIndex k → ℝ)
    (p : Plane) (u : Fin 6 → ℝ) : Prop :=
  let F : CoefficientSpace k := fun i => v (Sum.inl (Sum.inl i))
  let g : Fin 6 → ℝ := fun i => v (Sum.inl (Sum.inr i))
  let D := modelDatumOfCoordinates (v ∘ Sum.inr)
  algebraicBoxRoot (originalUpperCoefficientPullback F g) n D.r D.B D.gamma
    (originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H (1+M)))
    (originalModelBoxSlopeRadius H) p u ∧
    CoreOuterFrame F n q C W H (originalUpperAffineComp g u)

def coreRootChoices {k : ℕ} (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H M : ℝ) : Set (((CoreAnchorIndex k ⊕ Fin 2) ⊕ Fin 6) → ℝ) :=
  {z | coreRootAt n q C W H M (fun i => z (Sum.inl (Sum.inl i)))
    (z (Sum.inl (Sum.inr 0)),z (Sum.inl (Sum.inr 1))) (z ∘ Sum.inr)}

private def polynomialUpperComp {α : Type*} (g h : Fin 6 → MvPolynomial α ℝ) : Fin 6 → MvPolynomial α ℝ :=
  ![g 0+h 0,g 1+h 1+g 0*h 3,g 2+h 2+g 0*h 4+g 1*h 5,g 3+h 3,g 4+h 4+g 3*h 5,g 5+h 5]

private theorem polynomialUpperComp_eval {α : Type*} (g h : Fin 6 → MvPolynomial α ℝ) (v : α → ℝ) :
    (fun i => MvPolynomial.eval v (polynomialUpperComp g h i)) =
      originalUpperAffineComp (fun i => MvPolynomial.eval v (g i)) (fun i => MvPolynomial.eval v (h i)) := by
  funext i
  fin_cases i <;> simp [polynomialUpperComp,originalUpperAffineComp]

theorem coreRootChoices_definable {k : ℕ} (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H M : ℝ) (hP : 2≤W.stop) (hPivot : 0≤W.pivot) :
    (univ : Set ℝ).Definable Language.ring (coreRootChoices (k:=k) n q C W H M) := by
  let α := (CoreAnchorIndex k ⊕ Fin 2) ⊕ Fin 6
  let x : Fin 2 → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inr i))
  let u : Fin 6 → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inr i)
  let g : Fin 6 → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
  let F : MonomialIndex k → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
  let D : Fin 5 → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))
  let J := jointCoreFramePolynomial F g
  let ρ := originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H (1+M))
  let σ := originalModelBoxSlopeRadius H
  have hRoot := algebraicBoxRoot_definable J n (D 0) (D 1) (D 2) (MvPolynomial.C ρ) (MvPolynomial.C σ) (x 0) (x 1) u
  have hWindow := polynomialMap_preimage_definable (Sum.elim F (polynomialUpperComp g u))
    (coreOuterFrame_definable n q C W H hP hPivot)
  convert hRoot.inter hWindow using 1
  ext z
  have hJ : (fun i => MvPolynomial.eval z (J i)) =
      originalUpperCoefficientPullback (fun i => z (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))
        (fun i => z (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) := by
    simpa only [F,g,MvPolynomial.eval_X] using jointCoreFramePolynomial_eval F g z
  have hF : (fun i => MvPolynomial.eval z (Sum.elim F (polynomialUpperComp g u) (Sum.inl i))) =
      fun i => z (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) := by
    funext i
    simp only [F,Sum.elim_inl,MvPolynomial.eval_X]
  have hg : (fun i => MvPolynomial.eval z (Sum.elim F (polynomialUpperComp g u) (Sum.inr i))) =
      originalUpperAffineComp (fun i => z (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) (z ∘ Sum.inr) := by
    simpa only [g,u,MvPolynomial.eval_X,Sum.elim_inr,Function.comp_def] using polynomialUpperComp_eval g u z
  simp only [coreRootChoices,Set.mem_setOf_eq,Set.mem_inter_iff,coreRootAt,modelDatumOfCoordinates,Function.comp_def,
    hF,hg,D,x,u,MvPolynomial.eval_X,MvPolynomial.eval_C]
  rw [Set.mem_setOf_eq,Set.mem_setOf_eq]
  rw [hJ,hF,hg]
  rfl

def coreRootBoxDomain {k : ℕ} (Q : Set (CoreAnchorIndex k → ℝ)) (M : ℝ) :
    Set ((CoreAnchorIndex k ⊕ Fin 2) → ℝ) :=
  {x | x ∘ Sum.inl ∈ Q ∧ (x (Sum.inr 0),x (Sum.inr 1)) ∈ ball (0 : Plane) (20*(1+M))}

def HasCoreBorelRoots {k : ℕ} (Q : Set (CoreAnchorIndex k → ℝ)) (n : ℕ)
    (q : PhysicalSpace) (C : PositiveFrame) (W : CoreOuterThresholds) (H M : ℝ) : Prop :=
  ∃ select : coreRootBoxDomain Q M → (Fin 6 → ℝ), Measurable select ∧
    ∀ x : coreRootBoxDomain Q M, coreRootAt n q C W H M (x.val ∘ Sum.inl)
      (x.val (Sum.inr 0),x.val (Sum.inr 1)) (select x)

theorem quantifiedSplitCore_borel_roots {k : ℕ} (hQE : PublishedRealSemialgebraicity)
    (hHardt : PublishedSemialgebraicHardtTriviality) (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H T M δ : ℝ) (hP : 2≤W.stop) (hPivot : 0≤W.pivot)
    (S : Set ((MonomialIndex k ⊕ Fin 6) → ℝ)) :
    HasCoreBorelRoots (quantifiedSplitCoreRelation n q C W H T M δ S) n q C W H M := by
  let Q := quantifiedSplitCoreRelation n q C W H T M δ S
  let V := coreRootChoices (k:=k) n q C W H M
  have hV := coreRootChoices_definable (k:=k) n q C W H M hP hPivot
  obtain ⟨select,hMeas,hSelect⟩ := published_semialgebraic_borel_selection hQE hHardt V
    (hQE.finite_sign_description V hV)
  have hSub (x : coreRootBoxDomain Q M) : x.val ∈ projectionDomain V := by
    have hQ := x.property.1
    have hCert := hQ.2
    obtain ⟨u,hu⟩ := hCert _ x.property.2
    refine ⟨u,?_⟩
    exact hu
  let inc : coreRootBoxDomain Q M → projectionDomain V := fun x => ⟨x.val,hSub x⟩
  have hInc : Measurable inc := measurable_subtype_coe.subtype_mk
  exact ⟨select ∘ inc,hMeas.comp hInc,fun x => hSelect (inc x)⟩

end PaperI.FullParentCore
