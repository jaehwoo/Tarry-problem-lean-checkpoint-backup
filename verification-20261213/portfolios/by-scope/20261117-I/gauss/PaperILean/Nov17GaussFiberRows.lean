import PaperILean.Nov17GaussFiberRoots
import PaperILean.GaussAtlasFiniteJacobian
import PaperILean.OriginalFullParentCoreCoefficient
import PaperILean.OriginalWideRibbonAxisReadout

/-! Joint definable graphs for the un-restored row germs with literal
rounded data. The physical graph coordinates and scalar seed are separate. -/

noncomputable section
namespace PaperI.GaussAtlas

open Set Filter FirstOrder MvPolynomial
open StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open FullParentCore (polynomialMap_preimage_definable realPolynomial_eq_definable)
open scoped Topology BigOperators

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private abbrev RD {α : Type} (S : Set (α → ℝ)) :=
  (univ : Set ℝ).Definable Language.ring S

abbrev GaussRowParameters (k : ℕ) :=
  FullIndex k ⊕ (GaussSeedIndex (2*k) ⊕ GaussDirectionIndex)

def gaussRowParameters {k : ℕ} (F : FullCoefficients k) (d : GaussData (2*k)) :
    GaussRowParameters k → ℝ :=
  Sum.elim F (Sum.elim d.1 d.2)

private abbrev RowVars (k : ℕ) := GaussRowParameters k ⊕ Fin 3

private def rowSeedPolynomial (k : ℕ) (i : Fin 2) : MvPolynomial (RowVars k) ℝ :=
  ∑ e : TangentExponent (2*k),
    X (.inl (.inr (.inl (i,e)))) * (X (.inr 0))^(e.val 0) * (X (.inr 1))^(e.val 1)

private def rowReferencePolynomial (k : ℕ) (i : Fin 2) : MvPolynomial (RowVars k) ℝ :=
  ∑ j : Fin 2, X (.inl (.inr (.inr (i,j)))) * X (.inr ((![0,1] : Fin 2 → Fin 3) j))

private theorem rowSeedPolynomial_eval {k : ℕ} (F : FullCoefficients k) (d : GaussData (2*k))
    (v : Tangent) (t : ℝ) (i : Fin 2) :
    eval (Sum.elim (gaussRowParameters F d) ![v 0,v 1,t]) (rowSeedPolynomial k i) =
      fixedGaussSeed k (2*k) d v i := by
  simp only [rowSeedPolynomial,map_sum,map_mul,map_pow,eval_X,Sum.elim_inl,Sum.elim_inr,
    Matrix.cons_val_zero,Matrix.cons_val_one,gaussRowParameters,fixedGaussSeed,readGaussSeed_eq]

private theorem rowReferencePolynomial_eval {k : ℕ} (F : FullCoefficients k) (d : GaussData (2*k))
    (v : Tangent) (t : ℝ) (i : Fin 2) :
    eval (Sum.elim (gaussRowParameters F d) ![v 0,v 1,t]) (rowReferencePolynomial k i) =
      fixedGaussReference (2*k) d v i := by
  rw [congrFun (fixedGaussReference_applies k (2*k) F d v) i,readGaussReference_eq]
  simp only [rowReferencePolynomial,map_sum,map_mul,eval_X,Sum.elim_inl,Sum.elim_inr,gaussRowParameters]
  apply Finset.sum_congr rfl
  intro j _
  fin_cases j <;> rfl

private def fullPhaseCoordinate {k : ℕ} {β : Type} :
    FullIndex k → MvPolynomial (RowVars k ⊕ β) ℝ :=
  fun i => X (.inl (.inl (.inl i)))

private def graphGermCoordinates (k : ℕ) :
    FullIndex k ⊕ Fin 3 → MvPolynomial (RowVars k) ℝ :=
  Sum.elim (fun i => X (.inl (.inl i)))
    ![rowReferencePolynomial k 0,rowReferencePolynomial k 1,X (.inr 2)]

def physicalGraphGermRelation (k n : ℕ) : Set (RowVars k → ℝ) :=
  {v | (fun i => eval v (graphGermCoordinates k i)) ∈ leastRootGraph (normalEquationGraph k n)}

theorem physicalGraphGermRelation_definable (k n : ℕ) : RD (physicalGraphGermRelation k n) :=
  polynomialMap_preimage_definable _ (leastRootGraph_definable (normalEquationGraph_definable k n))

private abbrev ScalarVars (k : ℕ) := RowVars k ⊕ Fin 2

private def scalarGaussCoordinates (k : ℕ) :
    FullIndex k ⊕ Fin 3 → MvPolynomial (ScalarVars k) ℝ :=
  Sum.elim (fullPhaseCoordinate (k:=k))
    ![rename Sum.inl (rowSeedPolynomial k 0),rename Sum.inl (rowSeedPolynomial k 1),X (.inr 0)]

private def scalarPhysicalCoordinates (k : ℕ) :
    FullIndex k ⊕ Fin 3 → MvPolynomial (ScalarVars k) ℝ :=
  Sum.elim (fullPhaseCoordinate (k:=k))
    ![X (.inr 0),rename Sum.inl (rowSeedPolynomial k 1),X (.inr 1)]

private def scalarOutputPolynomial (k r : ℕ) : MvPolynomial (ScalarVars k) ℝ :=
  aeval (scalarPhysicalCoordinates k) (normalGraphPolynomial k r)

def scalarGermRelation (k n r : ℕ) : Set (RowVars k → ℝ) :=
  {v | ∃ u : Fin 2 → ℝ,
    (fun i => eval (Sum.elim v u) (scalarGaussCoordinates k i)) ∈
        leastRootGraph (gaussInverseEquationGraph k n) ∧
    (fun i => eval (Sum.elim v u) (scalarPhysicalCoordinates k i)) ∈
        leastRootGraph (normalEquationGraph k n) ∧
      eval (Sum.elim v u) (scalarOutputPolynomial k r)=v (.inr 2)}

theorem scalarGermRelation_definable (k n r : ℕ) : RD (scalarGermRelation k n r) := by
  have hG := polynomialMap_preimage_definable (scalarGaussCoordinates k)
    (leastRootGraph_definable (gaussInverseEquationGraph_definable k n))
  have hC := polynomialMap_preimage_definable (scalarPhysicalCoordinates k)
    (leastRootGraph_definable (normalEquationGraph_definable k n))
  have hV := realPolynomial_eq_definable (scalarOutputPolynomial k r)
    (X (Sum.inl (Sum.inr 2)))
  simpa only [scalarGermRelation,eval_X,Sum.elim_inl] using realDefinable_exists (hG.inter (hC.inter hV))

private theorem graphGermCoordinates_eval {k : ℕ} (F : FullCoefficients k) (d : GaussData (2*k))
    (v : Tangent) (r : ℝ) :
    (fun i => eval (Sum.elim (gaussRowParameters F d) ![v 0,v 1,r]) (graphGermCoordinates k i)) =
      Sum.elim F ![fixedGaussReference (2*k) d v 0,fixedGaussReference (2*k) d v 1,r] := by
  funext i
  rcases i with i | i
  · simp [graphGermCoordinates,gaussRowParameters,eval_X]
  · fin_cases i
    · exact rowReferencePolynomial_eval F d v r 0
    · exact rowReferencePolynomial_eval F d v r 1
    · simp [graphGermCoordinates,eval_X]

private theorem scalarGaussCoordinates_eval {k : ℕ} (F : FullCoefficients k) (d : GaussData (2*k))
    (v : Tangent) (r : ℝ) (u : Fin 2 → ℝ) :
    (fun i => eval (Sum.elim (Sum.elim (gaussRowParameters F d) ![v 0,v 1,r]) u)
      (scalarGaussCoordinates k i)) =
      Sum.elim F ![fixedGaussSeed k (2*k) d v 0,fixedGaussSeed k (2*k) d v 1,u 0] := by
  funext i
  rcases i with i | i
  · simp [scalarGaussCoordinates,fullPhaseCoordinate,gaussRowParameters,eval_X]
  · fin_cases i
    · exact (eval_rename _ _ _).trans (rowSeedPolynomial_eval F d v r 0)
    · exact (eval_rename _ _ _).trans (rowSeedPolynomial_eval F d v r 1)
    · simp [scalarGaussCoordinates,eval_X]

private theorem scalarPhysicalCoordinates_eval {k : ℕ} (F : FullCoefficients k) (d : GaussData (2*k))
    (v : Tangent) (r : ℝ) (u : Fin 2 → ℝ) :
    (fun i => eval (Sum.elim (Sum.elim (gaussRowParameters F d) ![v 0,v 1,r]) u)
      (scalarPhysicalCoordinates k i)) =
      Sum.elim F ![u 0,fixedGaussSeed k (2*k) d v 1,u 1] := by
  funext i
  rcases i with i | i
  · simp [scalarPhysicalCoordinates,fullPhaseCoordinate,gaussRowParameters,eval_X]
  · fin_cases i
    · simp [scalarPhysicalCoordinates,eval_X]
    · exact (eval_rename _ _ _).trans (rowSeedPolynomial_eval F d v r 1)
    · simp [scalarPhysicalCoordinates,eval_X]

private theorem scalarOutputPolynomial_eval {k r : ℕ} (F : FullCoefficients k) (d : GaussData (2*k))
    (v : Tangent) (t : ℝ) (u : Fin 2 → ℝ) :
    eval (Sum.elim (Sum.elim (gaussRowParameters F d) ![v 0,v 1,t]) u) (scalarOutputPolynomial k r) =
      normalValue k F r ![u 1,u 0,fixedGaussSeed k (2*k) d v 1] := by
  unfold scalarOutputPolynomial
  let V := Sum.elim (Sum.elim (gaussRowParameters F d) ![v 0,v 1,t]) u
  have hi : (eval V).comp (algebraMap ℝ (MvPolynomial (ScalarVars k) ℝ)) = RingHom.id ℝ := by
    ext a
    exact eval_C a
  rw [map_aeval,show (eval (Sum.elim (Sum.elim (gaussRowParameters F d) ![v 0,v 1,t]) u)).comp
    (algebraMap ℝ (MvPolynomial (ScalarVars k) ℝ)) = RingHom.id ℝ from hi]
  change eval (fun i => eval V (scalarPhysicalCoordinates k i)) (normalGraphPolynomial k r) = _
  rw [scalarPhysicalCoordinates_eval]
  exact normalGraphPolynomial_eval k r F ![u 0,fixedGaussSeed k (2*k) d v 1] (u 1)

theorem physicalGraphGermRelation_local {k n : ℕ} (F : FullCoefficients k) (d : GaussData (2*k))
    (h0 : normalEquation k n ((F,0),0)=0)
    (hκ : normalEquation k (n+1) ((F,0),0)≠0) :
    ∀ᶠ v in 𝓝 (0:Tangent), ∀ r,
      Sum.elim (gaussRowParameters F d) ![v 0,v 1,r] ∈ physicalGraphGermRelation k n ↔
        r=graphInReference (selectedPhysicalGraph k n) (fixedGaussReference (2*k) d) (F,v) := by
  have hRef : ContinuousAt (fixedGaussReference (2*k) d) 0 :=
    (fixedGaussReference (2*k) d).continuous.continuousAt
  have h := hRef.eventually (show ∀ᶠ v in 𝓝 (fixedGaussReference (2*k) d 0), ∀ r,
      Sum.elim F ![v 0,v 1,r] ∈ leastRootGraph (normalEquationGraph k n) ↔
        r=selectedPhysicalGraph k n (F,v) by
    rw [map_zero]
    exact normalLeastRootGraph_locally_realizes k n 1 le_rfl F h0 hκ)
  filter_upwards [h] with v hv r
  change (fun i => eval (Sum.elim (gaussRowParameters F d) ![v 0,v 1,r]) (graphGermCoordinates k i)) ∈
    leastRootGraph (normalEquationGraph k n) ↔ _
  rw [graphGermCoordinates_eval]
  exact hv r

theorem scalarGermRelation_local {k n r : ℕ} (F : FullCoefficients k) (d : GaussData (2*k))
    (h0 : normalEquation k n ((F,0),0)=0)
    (hκ : normalEquation k (n+1) ((F,0),0)≠0)
    (hCy : graphDy (selectedPhysicalGraph k n) F 0=0)
    (hr : fderiv ℝ (graphDy (selectedPhysicalGraph k n) F) 0 yDirection ≠ 0)
    (hd : fixedGaussSeed k (2*k) d 0=0) :
    ∀ᶠ v in 𝓝 (0:Tangent), ∀ t,
      Sum.elim (gaussRowParameters F d) ![v 0,v 1,t] ∈ scalarGermRelation k n r ↔
        t=gaussScalarInSeed r (selectedPhysicalGraph k n) (selectedGaussInverse k n)
          (fixedGaussSeed k (2*k) d) (F,v) := by
  let ψ := fixedGaussSeed k (2*k) d
  have hψ0 : ψ 0 = 0 := hd
  let C := selectedPhysicalGraph k n
  let Y := selectedGaussInverse k n
  have hψ : ContinuousAt ψ 0 := by
    apply continuousAt_pi.mpr
    intro i
    simp only [ψ,fixedGaussSeed,readGaussSeed_eq]
    exact (continuous_finset_sum _ fun j _ =>
      (continuous_const.mul ((continuous_apply 0).pow _)).mul ((continuous_apply 1).pow _)).continuousAt
  have hC := (selectedPhysicalGraph_at_normalized k n 2 (by norm_num) F h0 hκ).2.1
  obtain ⟨hY0,hY,_,_⟩ := selectedGaussInverse_at_normalized k n 1 le_rfl F hC hCy hr
  have hYc : ContinuousAt (fun v : Tangent => sectionGaussY Y F (ψ v)) 0 := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · change ContinuousAt (fun v : Tangent => Y (F,ψ v)) 0
      have hYC : ContinuousAt Y (F,ψ 0) := hψ0.symm ▸ hY.continuousAt
      have hArg : ContinuousAt (fun v : Tangent => (F,ψ v)) 0 := continuousAt_const.prodMk hψ
      show ContinuousAt (Y ∘ fun v : Tangent => (F,ψ v)) 0
      exact Filter.Tendsto.comp (g:=Y) (f:=fun v : Tangent => (F,ψ v)) hYC hArg
    · change ContinuousAt (fun v : Tangent => ψ v 1) 0
      have hEval : Continuous (fun v : Tangent => v 1) := continuous_apply 1
      exact hEval.continuousAt.comp hψ
  have hYc0 : sectionGaussY Y F (ψ 0)=0 := by
    rw [hψ0,sectionGaussY,show Y (F,0)=0 from hY0]
    ext i
    fin_cases i <;> rfl
  have h1 := hψ.eventually (show ∀ᶠ v in 𝓝 (ψ 0), ∀ r,
      Sum.elim F ![v 0,v 1,r] ∈ leastRootGraph (gaussInverseEquationGraph k n) ↔ r=Y (F,v) by
    rw [hψ0]
    exact gaussLeastRootGraph_locally_realizes k n 1 le_rfl F h0 hκ hCy hr)
  have h2 := hYc.eventually (show ∀ᶠ v in 𝓝 (sectionGaussY Y F (ψ 0)), ∀ r,
      Sum.elim F ![v 0,v 1,r] ∈ leastRootGraph (normalEquationGraph k n) ↔ r=C (F,v) by
    rw [hYc0]
    exact normalLeastRootGraph_locally_realizes k n 1 le_rfl F h0 hκ)
  filter_upwards [h1,h2] with v hv hc t
  change (∃ u : Fin 2 → ℝ, _ ∧ _ ∧
    eval (Sum.elim (Sum.elim (gaussRowParameters F d) ![v 0,v 1,t]) u)
      (scalarOutputPolynomial k r)=t) ↔ _
  simp only [scalarGaussCoordinates_eval,scalarPhysicalCoordinates_eval,scalarOutputPolynomial_eval]
  constructor
  · rintro ⟨u,hGu,hCu,hout⟩
    have hu0 : u 0=Y (F,ψ v) := (hv _).1 hGu
    have hu1 : u 1=C (F,sectionGaussY Y F (ψ v)) := (hc _).1 (by simpa [sectionGaussY,hu0] using hCu)
    change t = normalValue k F r ![C (F,sectionGaussY Y F (ψ v)),Y (F,ψ v),ψ v 1]
    rw [← hu1,← hu0]
    exact hout.symm
  · intro ht
    exact ⟨![Y (F,ψ v),C (F,sectionGaussY Y F (ψ v))],(hv _).2 rfl,(hc _).2 rfl,ht.symm⟩

private def taylorReadoutCoordinates {α : Type} (i j : ℕ) :
    α ⊕ Fin 3 → MvPolynomial (α ⊕ Unit) ℝ :=
  Sum.elim (fun a => X (.inl a))
    ![0,0,C ((i.factorial : ℝ)*j.factorial) * X (.inr ())]

def gaussTaylorReadoutGraph {α : Type} (Q : Set (α ⊕ Fin 3 → ℝ)) (i j : ℕ) :
    Set (α ⊕ Unit → ℝ) :=
  {v | (fun a => eval v (taylorReadoutCoordinates i j a)) ∈ GoodStrips.mixedJetGraph Q i j}

theorem gaussTaylorReadoutGraph_definable {α : Type} [Finite α]
    {Q : Set (α ⊕ Fin 3 → ℝ)} (hQ : RD Q) (i j : ℕ) :
    RD (gaussTaylorReadoutGraph Q i j) :=
  polynomialMap_preimage_definable _ (GoodStrips.mixedJetGraph_definable hQ i j)

theorem gaussTaylorReadoutGraph_agrees {α : Type} (Q : Set (α ⊕ Fin 3 → ℝ)) (p : α → ℝ)
    {f : Tangent → ℝ} {i j : ℕ} (hf : ContDiffAt ℝ (i+j : ℕ) f 0)
    (hQ : ∀ᶠ v in 𝓝 (0:Tangent), ∀ r, Sum.elim p ![v 0,v 1,r] ∈ Q ↔ r=f v)
    (y : ℝ) :
    Sum.elim p (fun _ : Unit => y) ∈ gaussTaylorReadoutGraph Q i j ↔
      y=spatialTaylorCoeff i j f := by
  have hMap : ContinuousAt WideRibbon.tangentOfPlane (0 : ℝ × ℝ) :=
    WideRibbon.tangentOfPlane.continuous.continuousAt
  have hLoc := hMap.eventually (show ∀ᶠ v in 𝓝 (WideRibbon.tangentOfPlane 0), ∀ r,
      Sum.elim p ![v 0,v 1,r] ∈ Q ↔ r=f v by rwa [map_zero])
  obtain ⟨A,hA,hOpen,hZ⟩ := eventually_nhds_iff.mp hLoc
  have hGoal : GoodStrips.RealizesOn Q p (f ∘ WideRibbon.tangentOfPlane) A := by
    intro v hv r
    simpa only [WideRibbon.tangentOfPlane_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Function.comp_apply] using hA v hv r
  let c : ℝ := (i.factorial : ℝ)*j.factorial
  have hc : 0<c := by positivity
  have hState := GoodStrips.mixedJetGraph_realizesOn hOpen hGoal i j 0 hZ (c*y)
  change Sum.elim p ![0,0,c*y] ∈ GoodStrips.mixedJetGraph Q i j ↔
    c*y=Preparation.mixedJet (f ∘ WideRibbon.tangentOfPlane) i j 0 at hState
  have hRead :
      (fun a => eval (Sum.elim p (fun _ : Unit => y)) (taylorReadoutCoordinates i j a)) =
        Sum.elim p ![0,0,c*y] := by
    funext a
    rcases a with a | a
    · simp [taylorReadoutCoordinates, eval_X]
    · fin_cases a <;> simp [taylorReadoutCoordinates, eval_X,eval_C,c]
  unfold gaussTaylorReadoutGraph
  rw [mem_setOf_eq,hRead,hState,WideRibbon.spatialTaylorCoeff_eq_mixedJet i j hf]
  change c*y = _ ↔ y = c⁻¹ * _
  rw [inv_mul_eq_div, eq_div_iff hc.ne',mul_comm y c]

def gaussRowTaylorGraph (k m : ℕ) (w : Bool) (a : Rows k) :
    Set (GaussRowParameters k ⊕ Unit → ℝ) :=
  let Q := if a.1.val = m-1 then physicalGraphGermRelation k (m-1)
    else scalarGermRelation k (m-1) a.1.val
  gaussTaylorReadoutGraph Q (rowPair w a).1 (rowPair w a).2

theorem gaussRowTaylorGraph_definable (k m : ℕ) (w : Bool) (a : Rows k) :
    RD (gaussRowTaylorGraph k m w a) := by
  apply gaussTaylorReadoutGraph_definable
  split
  · exact physicalGraphGermRelation_definable _ _
  · exact scalarGermRelation_definable _ _ _

theorem gaussRowTaylorGraph_agrees (k m : ℕ) (w : Bool) (a : Rows k)
    (F : FullCoefficients k) (d : GaussData (2*k))
    (h0 : normalEquation k (m-1) ((F,0),0)=0)
    (hκ : normalEquation k (m-1+1) ((F,0),0)≠0)
    (hCy : graphDy (selectedPhysicalGraph k (m-1)) F 0=0)
    (hr : fderiv ℝ (graphDy (selectedPhysicalGraph k (m-1)) F) 0 yDirection ≠ 0)
    (hd : fixedGaussSeed k (2*k) d 0=0) (y : ℝ) :
    Sum.elim (gaussRowParameters F d) (fun _ : Unit => y) ∈ gaussRowTaylorGraph k m w a ↔
      y=fullGaussAtlas k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
        (fixedGaussSeed k (2*k) d) (fixedGaussReference (2*k) d) F a := by
  let n := m-1
  let C := selectedPhysicalGraph k n
  let Y := selectedGaussInverse k n
  let ψ := fixedGaussSeed k (2*k) d
  let R := fixedGaussReference (2*k) d
  let N := (rowPair w a).1+(rowPair w a).2
  obtain ⟨_,hC,_,_⟩ := selectedPhysicalGraph_at_normalized k n (N+2) (by omega) F h0 hκ
  have hC' : ContDiffAt ℝ (N+1 : ℕ) C (F,0) :=
    hC.of_le (by exact_mod_cast (show N+1≤N+2 by omega))
  obtain ⟨hY0,hY,_,_⟩ := selectedGaussInverse_at_normalized k n (N+1) (by omega) F hC hCy hr
  have hC₀ : ContDiffAt ℝ (N : ℕ) C (F,0) :=
    hC'.of_le (by exact_mod_cast (show N≤N+1 by omega))
  have hY₀ : ContDiffAt ℝ (N : ℕ) Y (F,ψ 0) := by
    rw [show ψ 0=0 from hd]
    exact hY.of_le (by exact_mod_cast (show N≤N+1 by omega))
  have hψ : ContDiffAt ℝ (N : ℕ) ψ 0 := by
    apply contDiffAt_pi.mpr
    intro i
    simp only [ψ,fixedGaussSeed,readGaussSeed_eq]
    apply ContDiffAt.sum
    intro e _
    exact (contDiffAt_const.mul ((contDiff_apply _ _ 0).contDiffAt.pow _)).mul
      ((contDiff_apply _ _ 1).contDiffAt.pow _)
  have hCY : ContDiffAt ℝ (N : ℕ) C (F,sectionGaussY Y F (ψ 0)) := by
    have hCent : sectionGaussY Y F (ψ 0) = 0 := by
      rw [show ψ 0=0 from hd,sectionGaussY,show Y (F,0)=0 from hY0]
      ext i
      fin_cases i <;> rfl
    rwa [hCent]
  have hG := rowGerm_contDiffAt (m:=m) C Y ψ R F a hψ hY₀ hC₀ hCY
  unfold gaussRowTaylorGraph fullGaussAtlas
  apply gaussTaylorReadoutGraph_agrees _ _ (hG.comp 0 (contDiffAt_const.prodMk contDiffAt_id))
  unfold rowGerm
  split
  · exact physicalGraphGermRelation_local F d h0 hκ
  · exact scalarGermRelation_local F d h0 hκ hCy hr hd

end PaperI.GaussAtlas
