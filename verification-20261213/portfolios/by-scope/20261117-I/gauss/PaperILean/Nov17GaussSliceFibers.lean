import PaperILean.Nov17GaussFiberRows
import PaperILean.Nov17GaussFiberTopology
import PaperILean.GaussAtlasCanonicalComparison
import PaperILean.GaussAtlasSliceActual

/-! One fixed definable family for the rounded physical Gauss slice.
The four coefficients are zero-completed in their original slots. The
output restoration is finite linear parameter data shared by the fiber. -/

noncomputable section
namespace PaperI.GaussAtlas

open Set Filter FirstOrder MvPolynomial
open StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open FullParentCore (polynomialMap_preimage_definable realPolynomial_eq_definable)
open NormalFiltrationComplete (Orders)
open scoped Topology BigOperators

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private abbrev RD {α : Type} (S : Set (α → ℝ)) :=
  (univ : Set ℝ).Definable Language.ring S

def regularGaussPhase (k n : ℕ) (F : FullCoefficients k) : Prop :=
  F ∈ physicalGaussSlice k n ∧ normalPivotLinear k n F ≠ 0 ∧ gaussNumeratorLinear k n F ≠ 0

private def linearFormPolynomial {α : Type} [Fintype α] (A : (α → ℝ) →ₗ[ℝ] ℝ) :
    MvPolynomial α ℝ := by
  classical
  exact ∑ a, C (A (Pi.single a 1)) * X a

private theorem linearFormPolynomial_eval {α : Type} [Fintype α] (A : (α → ℝ) →ₗ[ℝ] ℝ)
    (v : α → ℝ) : eval v (linearFormPolynomial A)=A v := by
  classical
  have hv : v = ∑ a : α, v a • (Pi.single a 1 : α → ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  rw [linearFormPolynomial,map_sum]
  conv_rhs => rw [hv,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul,eval_C,eval_X,map_smul,smul_eq_mul,mul_comm]

theorem regularGaussPhase_definable (k n : ℕ) :
    RD {F : FullCoefficients k | regularGaussPhase k n F} := by
  have hConstraints : ∀ j : Fin 4, RD {F : FullCoefficients k | rawGaussConstraints k n F j=0} := by
    intro j
    simpa only [linearFormPolynomial_eval,LinearMap.comp_apply,LinearMap.proj_apply] using
      realPolynomial_zero_definable (linearFormPolynomial ((LinearMap.proj j).comp (rawGaussConstraints k n)))
  have hPiv := (realPolynomial_zero_definable (linearFormPolynomial (normalPivotLinear k n))).compl
  have hCurv := (realPolynomial_zero_definable (linearFormPolynomial (gaussNumeratorLinear k n))).compl
  convert (realDefinable_finite_all hConstraints).inter (hPiv.inter hCurv) using 1
  ext F
  simp only [regularGaussPhase,physicalGaussSlice,LinearMap.mem_ker,mem_setOf_eq, mem_inter_iff,
    mem_compl_iff,linearFormPolynomial_eval,funext_iff,Pi.zero_apply]

theorem regularGaussPhase_selected_roots {k n : ℕ} (F : FullCoefficients k)
    (hF : regularGaussPhase k n F) (N : ℕ) (hN : 1≤N) :
    selectedPhysicalGraph k n (F,0)=0 ∧ selectedGaussInverse k n (F,0)=0 ∧
      ContDiffAt ℝ (N+1 : ℕ) (selectedPhysicalGraph k n) (F,0) ∧
      ContDiffAt ℝ (N : ℕ) (selectedGaussInverse k n) (F,0) := by
  rcases hF with ⟨hSl,hκ,hR⟩
  have h0 := physicalGaussSlice_root F hSl
  have hκ' : normalEquation k (n+1) ((F,0),0)≠0 := normalPivotLinear_apply F ▸ hκ
  obtain ⟨hC₀,hC,hRt,_⟩ := selectedPhysicalGraph_at_normalized k n (N+1) (by omega) F h0 hκ'
  have hc : ContDiffAt ℝ 2 (selectedPhysicalGraph k n) (F,0) :=
    hC.of_le (by exact_mod_cast (show 2≤N+1 by omega))
  obtain ⟨hCy,hCurv⟩ := graph_curvature_eq_raw F _ hSl hc hC₀ hRt hκ
  have hr : fderiv ℝ (graphDy (selectedPhysicalGraph k n) F) 0 yDirection ≠ 0 := by
    rw [hCurv]
    exact div_ne_zero (neg_ne_zero.mpr hR) hκ
  obtain ⟨hY₀,hY,_,_⟩ := selectedGaussInverse_at_normalized k n N hN F hC hCy hr
  exact ⟨hC₀,hY₀,hC,hY⟩

theorem gaussRowTaylorGraph_agrees_regular (k m : ℕ) (w : Bool) (a : Rows k)
    (F : FullCoefficients k) (d : GaussData (2*k))
    (hF : regularGaussPhase k (m-1) F) (hd : fixedGaussSeed k (2*k) d 0=0) (y : ℝ) :
    Sum.elim (gaussRowParameters F d) (fun _ : Unit => y) ∈ gaussRowTaylorGraph k m w a ↔
      y=fullGaussAtlas k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
        (fixedGaussSeed k (2*k) d) (fixedGaussReference (2*k) d) F a := by
  rcases hF with ⟨hSl,hκ,hR⟩
  have h0 := physicalGaussSlice_root F hSl
  have hκ' : normalEquation k (m-1+1) ((F,0),0)≠0 := normalPivotLinear_apply F ▸ hκ
  obtain ⟨hC₀,hC,hRt,_⟩ := selectedPhysicalGraph_at_normalized k (m-1) 2 (by norm_num) F h0 hκ'
  obtain ⟨hCy,hCurv⟩ := graph_curvature_eq_raw F _ hSl hC hC₀ hRt hκ
  apply gaussRowTaylorGraph_agrees k m w a F d h0 hκ' hCy _ hd y
  rw [hCurv]
  exact div_ne_zero (neg_ne_zero.mpr hR) hκ

private abbrev Input (eI : Fin 4 ↪ NonconstantIndex k) := EmbeddingComplement eI
private abbrev Output (eO : Fin 4 ↪ RetainedRows k w) := EmbeddingComplement eO

def sliceFullCoefficients {k : ℕ} (eI : Fin 4 ↪ NonconstantIndex k) (x : Input eI → ℝ) :
    FullCoefficients k := by
  classical
  exact zeroInsert (zeroIndex k) fun a =>
    if h : a ∈ range eI then 0 else x ⟨a,h⟩

theorem sliceFullCoefficients_of_physical {k n : ℕ} (hn : 1≤n) (hdeg : n+2≤k)
    (a : NonconstantCoefficients k) (hF : zeroInsert (zeroIndex k) a ∈ physicalGaussSlice k n) :
    sliceFullCoefficients (physicalGaussInputRows k n hdeg hn) (fun i => a i.val) =
      zeroInsert (zeroIndex k) a := by
  classical
  let e := physicalGaussInputRows k n hdeg hn
  apply congrArg (zeroInsert (zeroIndex k))
  funext j
  by_cases hj : j ∈ range e
  · obtain ⟨i,rfl⟩ := hj
    have h0 := congrFun ((physicalGaussSlice_mem _).mp hF) i
    change rawGaussConstraints k n (zeroInsert (zeroIndex k) a) i=0 at h0
    rw [rawGaussConstraints_eq_monomial hdeg] at h0
    have hh := (mul_eq_zero.mp h0).resolve_left (by positivity : (n.factorial:ℝ)≠0)
    change zeroInsert (zeroIndex k) a (e i).val=0 at hh
    rw [StrongAtlasFixedQuotientAlgebra.zeroInsert_complement] at hh
    rw [dif_pos (Set.mem_range_self i),hh]
  · rw [dif_neg hj]


abbrev GaussSliceTag (k : ℕ) (w : Bool) (Out : Type) :=
  (GaussSeedIndex (2*k) ⊕ GaussDirectionIndex) ⊕ (Out × RetainedRows k w)

private abbrev FiberVars (eI : Fin 4 ↪ NonconstantIndex k) (eO : Fin 4 ↪ RetainedRows k w) :=
  (GaussSliceTag k w (Output eO) ⊕ Output eO) ⊕ Input eI

private abbrev LiftVars (eI : Fin 4 ↪ NonconstantIndex k) (eO : Fin 4 ↪ RetainedRows k w) :=
  FiberVars eI eO ⊕ RetainedRows k w

private def inputPolynomial {k : ℕ} {w : Bool} (eI : Fin 4 ↪ NonconstantIndex k)
    (eO : Fin 4 ↪ RetainedRows k w) (i : FullIndex k) : MvPolynomial (LiftVars eI eO) ℝ := by
  classical
  exact if h : i=zeroIndex k then 0 else
    let a : NonconstantIndex k := ⟨i,h⟩
    if ha : a ∈ range eI then 0 else X (.inl (.inr ⟨a,ha⟩))

private theorem inputPolynomial_eval {k : ℕ} {w : Bool} (eI : Fin 4 ↪ NonconstantIndex k)
    (eO : Fin 4 ↪ RetainedRows k w) (p : GaussSliceTag k w (Output eO) → ℝ)
    (y : Output eO → ℝ) (x : Input eI → ℝ) (u : RetainedRows k w → ℝ) (i : FullIndex k) :
    eval (Sum.elim (Sum.elim (Sum.elim p y) x) u) (inputPolynomial eI eO i) =
      sliceFullCoefficients eI x i := by
  classical
  by_cases h : i=zeroIndex k
  · subst i
    simp [inputPolynomial,sliceFullCoefficients, StrongAtlasFixedQuotientAlgebra.zeroInsert_at]
  · simp only [inputPolynomial,dif_neg h, sliceFullCoefficients]
    rw [show zeroInsert (zeroIndex k) (fun a =>
      if ha : a ∈ range eI then 0 else x ⟨a,ha⟩) i =
      if ha : (⟨i,h⟩ : NonconstantIndex k) ∈ range eI then 0 else x ⟨⟨i,h⟩,ha⟩ from
      StrongAtlasFixedQuotientAlgebra.zeroInsert_complement (zeroIndex k)
        (fun a => if ha : a ∈ range eI then 0 else x ⟨a,ha⟩) ⟨i,h⟩]
    by_cases hh : (⟨i,h⟩ : NonconstantIndex k) ∈ range eI
    · simp [hh]
    · simp [hh,eval_X]

private def rowLiftCoordinates {k : ℕ} {w : Bool} (eI : Fin 4 ↪ NonconstantIndex k)
    (eO : Fin 4 ↪ RetainedRows k w) (a : RetainedRows k w) :
    GaussRowParameters k ⊕ Unit → MvPolynomial (LiftVars eI eO) ℝ :=
  Sum.elim (Sum.elim (inputPolynomial eI eO)
    (fun j => X (.inl (.inl (.inl (.inl j)))))) (fun _ => X (.inr a))

private theorem rowLiftCoordinates_eval {k : ℕ} {w : Bool} (eI : Fin 4 ↪ NonconstantIndex k)
    (eO : Fin 4 ↪ RetainedRows k w) (d : GaussData (2*k))
    (B : Output eO × RetainedRows k w → ℝ) (y : Output eO → ℝ) (x : Input eI → ℝ)
    (u : RetainedRows k w → ℝ) (a : RetainedRows k w) :
    (fun j => eval (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim d.1 d.2) B) y) x) u)
      (rowLiftCoordinates eI eO a j)) =
      Sum.elim (gaussRowParameters (sliceFullCoefficients eI x) d) (fun _ : Unit => u a) := by
  funext j
  rcases j with (j | j) | j
  · exact inputPolynomial_eval eI eO _ y x u j
  · rcases j with j | j <;> simp [rowLiftCoordinates,gaussRowParameters,eval_X]
  · simp [rowLiftCoordinates,eval_X]

private def outputPolynomial {k : ℕ} {w : Bool} (eI : Fin 4 ↪ NonconstantIndex k)
    (eO : Fin 4 ↪ RetainedRows k w) (i : Output eO) : MvPolynomial (LiftVars eI eO) ℝ :=
  ∑ a : RetainedRows k w, X (.inl (.inl (.inl (.inr (i,a))))) * X (.inr a)

def gaussSliceFiberRelation {k : ℕ} {w : Bool} (m : ℕ) (eI : Fin 4 ↪ NonconstantIndex k)
    (eO : Fin 4 ↪ RetainedRows k w) : Set (FiberVars eI eO → ℝ) :=
  {v | ∃ u : RetainedRows k w → ℝ,
    regularGaussPhase k (m-1) (fun i => eval (Sum.elim v u) (inputPolynomial eI eO i)) ∧
    (∀ a : RetainedRows k w, (fun j => eval (Sum.elim v u) (rowLiftCoordinates eI eO a j)) ∈
      gaussRowTaylorGraph k m w a.val) ∧
    ∀ i : Output eO, eval (Sum.elim v u) (outputPolynomial eI eO i) = v (.inl (.inr i))}

theorem gaussSliceFiberRelation_definable {k : ℕ} {w : Bool} (m : ℕ)
    (eI : Fin 4 ↪ NonconstantIndex k) (eO : Fin 4 ↪ RetainedRows k w) :
    RD (gaussSliceFiberRelation m eI eO) := by
  have hP := polynomialMap_preimage_definable (inputPolynomial eI eO) (regularGaussPhase_definable k (m-1))
  have hR (a : RetainedRows k w) := polynomialMap_preimage_definable (rowLiftCoordinates eI eO a)
    (gaussRowTaylorGraph_definable k m w a.val)
  have hT (a : Output eO) := realPolynomial_eq_definable (outputPolynomial eI eO a)
    (X (.inl (.inl (.inr a))))
  simpa only [gaussSliceFiberRelation,eval_X,Sum.elim_inl] using
    realDefinable_exists (hP.inter ((realDefinable_finite_all hR).inter (realDefinable_finite_all hT)))

theorem gaussSliceFiberRelation_agrees {k : ℕ} {w : Bool} (m : ℕ)
    (eI : Fin 4 ↪ NonconstantIndex k) (eO : Fin 4 ↪ RetainedRows k w)
    (d : GaussData (2*k)) (hd : fixedGaussSeed k (2*k) d 0=0)
    (B : Output eO × RetainedRows k w → ℝ) (y : Output eO → ℝ) (x : Input eI → ℝ) :
    x ∈ projectionFiber (gaussSliceFiberRelation m eI eO) (Sum.elim (Sum.elim (Sum.elim d.1 d.2) B) y) ↔
      regularGaussPhase k (m-1) (sliceFullCoefficients eI x) ∧
      ∀ i : Output eO, (∑ a : RetainedRows k w, B (i,a) *
        fullGaussAtlas k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
          (fixedGaussSeed k (2*k) d) (fixedGaussReference (2*k) d) (sliceFullCoefficients eI x) a.val) = y i := by
  let p : GaussSliceTag k w (Output eO) → ℝ := Sum.elim (Sum.elim d.1 d.2) B
  let v : FiberVars eI eO → ℝ := Sum.elim (Sum.elim p y) x
  let F := sliceFullCoefficients eI x
  let f := fullGaussAtlas k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
    (fixedGaussSeed k (2*k) d) (fixedGaussReference (2*k) d) F
  change (∃ u : RetainedRows k w → ℝ,
    regularGaussPhase k (m-1) (fun i => eval (Sum.elim v u) (inputPolynomial eI eO i)) ∧
    (∀ a : RetainedRows k w, (fun j => eval (Sum.elim v u) (rowLiftCoordinates eI eO a j)) ∈
      gaussRowTaylorGraph k m w a.val) ∧
    ∀ i : Output eO, eval (Sum.elim v u) (outputPolynomial eI eO i) = y i) ↔ _
  have hF (u : RetainedRows k w → ℝ) :
      (fun i => eval (Sum.elim v u) (inputPolynomial eI eO i)) = F :=
    funext (inputPolynomial_eval eI eO p y x u)
  simp only [hF, v, p, rowLiftCoordinates_eval, outputPolynomial,map_sum,map_mul,eval_X,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨u,hReg,hRaw,hOut⟩
    have hu : u = fun a => f a.val := by
      funext a
      exact (gaussRowTaylorGraph_agrees_regular k m w a.val F d hReg hd (u a)).1 (hRaw a)
    refine ⟨hReg,?_⟩
    simpa only [hu,f,F] using hOut
  · rintro ⟨hReg,hOut⟩
    exact ⟨fun a => f a.val,hReg,fun a =>
      (gaussRowTaylorGraph_agrees_regular k m w a.val F d hReg hd (f a.val)).2 rfl,hOut⟩

private def sliceRestorationMatrix {k : ℕ} (w : Bool) (n : Orders k) (hn : n.val ≠ 0)
    (hg : 2 ≤ k-2*n.val) (R : Tangent ≃L[ℝ] Tangent) :
    Output (physicalGaussOutputRows k n hn hg w) × RetainedRows k w → ℝ :=
  fun (i,a) => restoreOutputJet (quadraticGraphRowEmbedding k n hn hg w) R (Pi.single a 1) i.val

open private PaperI.GaussAtlas.zeroEmbedComplement from PaperILean.GaussAtlasSliceActual in
private theorem zeroEmbedComplement_read {k : ℕ} (eI : Fin 4 ↪ NonconstantIndex k)
    (x : Input eI → ℝ) :
    PaperI.GaussAtlas.zeroEmbedComplement eI x = (fun a => if h : a ∈ range eI then 0 else x ⟨a,h⟩) := by
  funext a
  classical
  unfold PaperI.GaussAtlas.zeroEmbedComplement
  rw [ContinuousLinearMap.pi_apply]
  by_cases ha : a ∈ range eI
  · rw [dif_pos ha,dif_pos ha,ContinuousLinearMap.zero_apply]
  · rw [dif_neg ha,dif_neg ha,ContinuousLinearMap.proj_apply]

open private PaperI.GaussAtlas.restrictEmbedComplement PaperI.GaussAtlas.zeroEmbedComplement
  from PaperILean.GaussAtlasSliceActual in
theorem actualGaussSliceFiberRelation_agrees {k m : ℕ} (w : Bool)
    (n : Orders k) (hn : 1 ≤ n.val) (hdeg : n.val+2 ≤ k) (hg : 2 ≤ k-2*n.val)
    (d : GaussData (2*k)) (hd : fixedGaussSeed k (2*k) d 0 = 0) (R : Tangent ≃L[ℝ] Tangent) :
    let eI := physicalGaussInputRows k n.val hdeg hn
    let eO := physicalGaussOutputRows k n (by omega) hg w
    let p := Sum.elim (Sum.elim d.1 d.2) (sliceRestorationMatrix w n (by omega) hg R)
    ∀ (x : Input eI → ℝ) (y : Output eO → ℝ),
    x ∈ projectionFiber (gaussSliceFiberRelation m eI eO) (Sum.elim p y) ↔
      regularGaussPhase k (m-1) (sliceFullCoefficients eI x) ∧
        actualGaussSliceOutput (m:=m) n hn hdeg hg w d R x = y := by
  intro eI eO p x y
  rw [gaussSliceFiberRelation_agrees m eI eO d hd _ y x,← funext_iff]
  let f : RetainedRows k w → ℝ := fun a =>
    fullGaussAtlas k m w (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
      (fixedGaussSeed k (2*k) d) (fixedGaussReference (2*k) d) (sliceFullCoefficients eI x) a.val
  let L := (restoreOutputJet (quadraticGraphRowEmbedding k n (by omega) hg w) R :
    (RetainedRows k w → ℝ) →L[ℝ] (RetainedRows k w → ℝ))
  suffices h : (fun i : Output eO => ∑ a, L (Pi.single a 1) i.val * f a) =
      actualGaussSliceOutput (m:=m) n hn hdeg hg w d R x by rw [← h]; rfl
  funext i
  have hAct : actualGaussSliceOutput (m:=m) n hn hdeg hg w d R x i = L f i.val := by
    unfold actualGaussSliceOutput actualRestoredGaussOutput actualGaussOutput gaussAtlas
    simp only [Function.comp_apply]
    unfold L f sliceFullCoefficients
    simp only [PaperI.GaussAtlas.restrictEmbedComplement, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply]
    rw [zeroEmbedComplement_read]
    rfl
  rw [hAct]
  classical
  have hf : f = ∑ a : RetainedRows k w, f a • (Pi.single a 1 : RetainedRows k w → ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  conv_rhs => rw [hf,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem actualGaussSlice_fixedGraph_definable {k m : ℕ} (w : Bool)
    (n : Orders k) (hn : 1≤n.val) (hdeg : n.val+2≤k) (hg : 2≤k-2*n.val)
    (d : GaussData (2*k)) (hd : fixedGaussSeed k (2*k) d 0=0) (R : Tangent ≃L[ℝ] Tangent) :
    let eI := physicalGaussInputRows k n.val hdeg hn
    let eO := physicalGaussOutputRows k n (by omega) hg w
    let T := actualGaussSliceOutput (m:=m) n hn hdeg hg w d R
    RD {x : Input eI ⊕ Output eO → ℝ |
      regularGaussPhase k (m-1) (sliceFullCoefficients eI (x ∘ Sum.inl)) ∧
        T (x ∘ Sum.inl) = x ∘ Sum.inr} := by
  intro eI eO T
  let p := Sum.elim (Sum.elim d.1 d.2) (sliceRestorationMatrix w n (by omega) hg R)
  let V : FiberVars eI eO → MvPolynomial (Input eI ⊕ Output eO) ℝ :=
    Sum.elim (Sum.elim (fun i => C (p i)) (fun j => X (.inr j))) (fun j => X (.inl j))
  convert polynomialMap_preimage_definable V (gaussSliceFiberRelation_definable m eI eO) using 1
  ext x
  have he : (fun i => eval x (V i)) =
      Sum.elim (Sum.elim p (x ∘ Sum.inr)) (x ∘ Sum.inl) := by
    funext i
    rcases i with (i | i) | i <;> simp [V,eval_C,eval_X]
  rw [mem_setOf_eq,mem_setOf_eq,he]
  exact (actualGaussSliceFiberRelation_agrees (m:=m) w n hn hdeg hg d hd R
    (x ∘ Sum.inl) (x ∘ Sum.inr)).symm

theorem actualGaussSlice_measurable_regular {k m : ℕ} (w : Bool)
    (n : Orders k) (hn : 1≤n.val) (hdeg : n.val+2≤k) (hg : 2≤k-2*n.val)
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    (d : GaussData (2*k)) (hd : fixedGaussSeed k (2*k) d 0=0) (R : Tangent ≃L[ℝ] Tangent) :
    let eI := physicalGaussInputRows k n.val hdeg hn
    let T := actualGaussSliceOutput (m:=m) n hn hdeg hg w d R
    Measurable fun x : {x : Input eI → ℝ // regularGaussPhase k (m-1) (sliceFullCoefficients eI x)} => T x.val := by
  intro eI T
  let eO := physicalGaussOutputRows k n (by omega) hg w
  let B := {x : Input eI → ℝ | regularGaussPhase k (m-1) (sliceFullCoefficients eI x)}
  let G := {x : Input eI ⊕ Output eO → ℝ | x ∘ Sum.inl ∈ B ∧ T (x ∘ Sum.inl) = x ∘ Sum.inr}
  have hG : RD G := actualGaussSlice_fixedGraph_definable (m:=m) w n hn hdeg hg d hd R
  have hB : B ⊆ projectionDomain G := by
    intro x hx
    exact ⟨T x,hx,rfl⟩
  obtain ⟨s,hs,hG'⟩ := published_semialgebraic_borel_selection hQE hHardt G
      (hQE.finite_sign_description G hG)
  let i : B → projectionDomain G := fun x => ⟨x.val,hB x.property⟩
  have hi : Measurable i := measurable_subtype_coe.subtype_mk
  have hsT : (fun x : B => T x.val) = s ∘ i := by
    funext x
    exact (hG' (i x)).2
  change Measurable (fun x : B => T x.val)
  rw [hsT]
  exact hs.comp hi

theorem actualGaussOutput_contDiffAt_regular {k m : ℕ} (w : Bool) (d : GaussData (2*k))
    (hd : fixedGaussSeed k (2*k) d 0=0) (a : NonconstantCoefficients k)
    (ha : regularGaussPhase k (m-1) (zeroInsert (zeroIndex k) a)) :
    ContDiffAt ℝ 1 (actualGaussOutput k m w d) a := by
  let F := zeroInsert (zeroIndex k) a
  let C := selectedPhysicalGraph k (m-1)
  let Y := selectedGaussInverse k (m-1)
  let ψ := fixedGaussSeed k (2*k) d
  let R := fixedGaussReference (2*k) d
  obtain ⟨_,hY0,hC,hY⟩ := regularGaussPhase_selected_roots F ha (2*k+1) (by omega)
  have hψ : ContDiffAt ℝ (2*k+1 : ℕ) ψ 0 := by
    let I : Tangent → GaussJointInput k (GaussData (2*k)) := fun u => ((0,d),u)
    have hI : ContDiff ℝ (2*k+1 : ℕ) I := contDiff_const.prodMk contDiff_id
    exact ((readGaussSeed_polynomial_bound k (2*k) (2*k+1)).1.comp hI).contDiffAt
  have hC₀ : ContDiffAt ℝ (2*k+1 : ℕ) C (F,0) :=
    hC.of_le (by exact_mod_cast (show 2*k+1≤2*k+1+1 by omega))
  have hY' : ContDiffAt ℝ (2*k+1 : ℕ) Y (F,ψ 0) := by
    rw [show ψ 0=0 from hd]
    exact hY
  have hC' : ContDiffAt ℝ (2*k+1 : ℕ) C (F,sectionGaussY Y F (ψ 0)) := by
    have hCent : sectionGaussY Y F (ψ 0)=0 := by
      rw [show ψ 0=0 from hd,sectionGaussY,show Y (F,0)=0 from hY0]
      ext i
      fin_cases i <;> rfl
    rwa [hCent]
  have hFull := fullGaussAtlas_contDiffAt (m:=m) w C Y ψ R F hψ hY' hC₀ hC'
  have hIn : ContDiffAt ℝ 1 (fun u : NonconstantCoefficients k => zeroInsert (zeroIndex k) u) a := by
    rw [← funext (zeroInsertContinuous_apply k)]
    exact (zeroInsertContinuous k).contDiff.contDiffAt
  exact (keepGaussRows k w).contDiff.contDiffAt.comp a (hFull.comp a hIn)

open private PaperI.GaussAtlas.restrictEmbedComplement PaperI.GaussAtlas.zeroEmbedComplement
  from PaperILean.GaussAtlasSliceActual in
theorem actualGaussSliceOutput_contDiffAt_regular {k m : ℕ} (w : Bool)
    (n : Orders k) (hn : 1≤n.val) (hdeg : n.val+2≤k) (hg : 2≤k-2*n.val)
    (d : GaussData (2*k)) (hd : fixedGaussSeed k (2*k) d 0=0)
    (R : Tangent ≃L[ℝ] Tangent) (x : Input (physicalGaussInputRows k n.val hdeg hn) → ℝ)
    (hx : regularGaussPhase k (m-1) (sliceFullCoefficients (physicalGaussInputRows k n.val hdeg hn) x)) :
    ContDiffAt ℝ 1 (actualGaussSliceOutput (m:=m) n hn hdeg hg w d R) x := by
  let eI := physicalGaussInputRows k n.val hdeg hn
  let eO := physicalGaussOutputRows k n (by omega) hg w
  let I := PaperI.GaussAtlas.zeroEmbedComplement eI
  let O := PaperI.GaussAtlas.restrictEmbedComplement eO
  let L := (restoreOutputJet (quadraticGraphRowEmbedding k n (by omega) hg w) R :
    (RetainedRows k w → ℝ) →L[ℝ] (RetainedRows k w → ℝ))
  have hF : zeroInsert (zeroIndex k) (I x) = sliceFullCoefficients eI x := by
    unfold I sliceFullCoefficients
    rw [zeroEmbedComplement_read]
  have hA := actualGaussOutput_contDiffAt_regular (m:=m) w d hd (I x) (hF.symm ▸ hx)
  change ContDiffAt ℝ 1 (O ∘ L ∘ actualGaussOutput k m w d ∘ I) x
  exact O.contDiff.contDiffAt.comp x
    (L.contDiff.contDiffAt.comp x (hA.comp x I.contDiff.contDiffAt))

private theorem rectangular_fderiv_near_injective {I O : Type} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O]
    (e : O ≃ I) (T : (I → ℝ) → O → ℝ) (x : I → ℝ)
    (hD : DifferentiableAt ℝ T x)
    (hDet : atlasDet e (fun i j => fderiv ℝ T x (Pi.single j 1) i) ≠ 0) :
    ∀ᶠ z in 𝓝 x, T z = T x → z=x := by
  classical
  let C : (I → ℝ) ≃L[ℝ] (O → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ e).toContinuousLinearEquiv
  let L := (fderiv ℝ T x).comp C.symm.toContinuousLinearMap
  have hC : C.symm (C x) = x := C.symm_apply_apply x
  have hX : HasFDerivAt (T ∘ C.symm) L (C x) := by
    have ht : HasFDerivAt T (fderiv ℝ T x) (C.symm (C x)) := by
      rw [hC]
      exact hD.hasFDerivAt
    exact ht.comp (C x) C.symm.hasFDerivAt
  have hMat : LinearMap.toMatrix' L.toLinearMap =
      (Matrix.of (fun i : O => fun j : I => fderiv ℝ T x (Pi.single j 1) i)).submatrix id e := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    have hOne : (fun j' : O => if j'=j then (1:ℝ) else 0) = Pi.single j 1 := by
      funext j'
      simp [Pi.single_apply]
    rw [hOne]
    have hsingle : C.symm (Pi.single j 1) = (Pi.single (e j) 1 : I → ℝ) := by
      funext a
      change (Pi.single j 1 : O → ℝ) (e.symm a) = (Pi.single (e j) 1 : I → ℝ) a
      simp [Pi.single_apply,← e.symm_apply_eq]
    change fderiv ℝ T x (C.symm (Pi.single j 1)) i = _
    rw [hsingle]
    rfl
  have hL : L.det ≠ 0 := by
    change LinearMap.det L.toLinearMap ≠ 0
    rw [← LinearMap.det_toMatrix',hMat]
    exact hDet
  have hNear := hasFDerivAt_eventually_eq_at_regular hX hL
  have hCont : ContinuousAt C x := C.continuous.continuousAt
  filter_upwards [hCont.eventually hNear] with z hz h
  apply C.injective
  exact hz (by simpa only [Function.comp_apply,C.symm_apply_apply] using h)

theorem actualGaussSlice_uniform_regular_fibers_fixed {k m : ℕ} (w : Bool)
    (n : Orders k) (hn : 1 ≤ n.val) (hdeg : n.val+2 ≤ k) (hg : 2 ≤ k-2*n.val)
    (hCells : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQQE : PublishedQuantitativeRealQE) :
    let eI := physicalGaussInputRows k n.val hdeg hn
    let eO := physicalGaussOutputRows k n (by omega) hg w
    let e := sliceComplementEquiv eO eI (retainedCoefficientGauge k w)
    ∃ N : ℕ, ∀ (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
      (U : Set (Input eI → ℝ)),
      fixedGaussSeed k (2*k) d 0 = 0 →
      let T := actualGaussSliceOutput (m:=m) n hn hdeg hg w d R
      (∀ x ∈ U, regularGaussPhase k (m-1) (sliceFullCoefficients eI x) ∧
        DifferentiableAt ℝ T x ∧ atlasDet e (fun i j => fderiv ℝ T x (Pi.single j 1) i) ≠ 0) →
      ∀ y, (U ∩ T ⁻¹' {y}).encard ≤ N := by
  intro eI eO e
  classical
  obtain ⟨N,hN⟩ := uniform_isolated_fiber_cardinality hCells hHardt hQQE
    (gaussSliceFiberRelation m eI eO) (gaussSliceFiberRelation_definable m eI eO)
  refine ⟨N,?_⟩
  intro d R U hd T hReg y
  let p := Sum.elim (Sum.elim d.1 d.2) (sliceRestorationMatrix w n (by omega) hg R)
  have hF := actualGaussSliceFiberRelation_agrees (m:=m) w n hn hdeg hg d hd R
  refine hN (Sum.elim p y) _ ?_ ?_
  · intro x hx
    exact (hF x y).mpr ⟨(hReg x hx.1).1,mem_singleton_iff.mp hx.2⟩
  · intro x hx
    obtain ⟨_,hD,hDet⟩ := hReg x hx.1
    have hx' : T x = y := mem_singleton_iff.mp hx.2
    apply (rectangular_fderiv_near_injective e T x hD hDet).mono
    exact fun z hz h => hz (((hF z y).mp h).2.trans hx'.symm)

theorem actualGaussSlice_uniform_regular_fibers {k m : ℕ}
    (n : Orders k) (hn : 1 ≤ n.val) (hdeg : n.val+2 ≤ k) (hg : 2 ≤ k-2*n.val)
    (hCells : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQQE : PublishedQuantitativeRealQE) :
    let eI := physicalGaussInputRows k n.val hdeg hn
    ∃ N : ℕ, ∀ (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
      (U : Set (Input eI → ℝ)),
      fixedGaussSeed k (2*k) d 0 = 0 →
      let eO := physicalGaussOutputRows k n (by omega) hg w
      let e := sliceComplementEquiv eO eI (retainedCoefficientGauge k w)
      let T := actualGaussSliceOutput (m:=m) n hn hdeg hg w d R
      (∀ x ∈ U, regularGaussPhase k (m-1) (sliceFullCoefficients eI x) ∧
        DifferentiableAt ℝ T x ∧ atlasDet e (fun i j => fderiv ℝ T x (Pi.single j 1) i) ≠ 0) →
      ∀ y, (U ∩ T ⁻¹' {y}).encard ≤ N := by
  intro eI
  obtain ⟨Ng,hg'⟩ := actualGaussSlice_uniform_regular_fibers_fixed (m:=m) false n hn hdeg hg hCells hHardt hQQE
  obtain ⟨Nw,hw'⟩ := actualGaussSlice_uniform_regular_fibers_fixed (m:=m) true n hn hdeg hg hCells hHardt hQQE
  refine ⟨max Ng Nw,?_⟩
  intro w d R U hd eO e T hReg y
  cases w
  · exact (hg' d R U hd hReg y).trans (by exact_mod_cast le_max_left Ng Nw)
  · exact (hw' d R U hd hReg y).trans (by exact_mod_cast le_max_right Ng Nw)

end PaperI.GaussAtlas
