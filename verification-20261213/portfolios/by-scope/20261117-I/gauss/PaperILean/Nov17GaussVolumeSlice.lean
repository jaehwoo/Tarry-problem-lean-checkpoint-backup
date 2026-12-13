import PaperILean.GaussAtlasStoppedComparison
import PaperILean.GaussAtlasComplete
import PaperILean.CompleteCoefficientPointDisintegration

/-! Identify the exact free monomial coordinates of the Gauss atlas with the
ones used in the all-orders Gauss coefficient–point disintegration. -/

noncomputable section
namespace PaperI.GaussVolume

open Filter Set Matrix GaussAtlas OrderMSlice OrderMIncidence StrongAtlas
open StrongAtlasActualConstantColumn NormalFiltrationComplete
open StrongAtlasFixedQuotientInterfaces (zeroIndex nonconstantIndexEquiv)
open StrongAtlasFixedQuotientAlgebra (zeroInsert zeroInsert_complement)
open DerivativeAtlasClosure (coordinateJacobian)
open ParentLift (coefficientsInDegree coordinateJacobian_reindex coordinateJacobian_eq_toMatrix)
open scoped Topology

theorem gaussOutput_contDiffAt_centered {k m : ℕ} (w : Bool) (d : GaussData (2*k))
    (a : NonconstantCoefficients k)
    (hseed : fixedGaussSeed k (2*k) d 0=0)
    (hY0 : selectedGaussInverse k (m-1) (zeroInsert (zeroIndex k) a,0)=0)
    (hY : ContDiffAt ℝ (2*k+1 : ℕ) (selectedGaussInverse k (m-1)) (zeroInsert (zeroIndex k) a,0))
    (hC : ContDiffAt ℝ (2*k+1 : ℕ) (selectedPhysicalGraph k (m-1)) (zeroInsert (zeroIndex k) a,0)) :
    ContDiffAt ℝ 1 (actualGaussOutput k m w d) a := by
  let F := zeroInsert (zeroIndex k) a
  let Y := selectedGaussInverse k (m-1)
  let C := selectedPhysicalGraph k (m-1)
  let ψ := fixedGaussSeed k (2*k) d
  let R := fixedGaussReference (2*k) d
  have hψ : ContDiffAt ℝ (2*k+1 : ℕ) ψ 0 := by
    let I : Tangent → GaussJointInput k (GaussData (2*k)) := fun u => ((0,d),u)
    have hI : ContDiff ℝ (2*k+1 : ℕ) I := contDiff_const.prodMk contDiff_id
    exact ((readGaussSeed_polynomial_bound k (2*k) (2*k+1)).1.comp hI).contDiffAt
  have hψ0 : ψ 0=0 := hseed
  have hY' : ContDiffAt ℝ (2*k+1 : ℕ) Y (F,ψ 0) := by rwa [hψ0]
  have hC' : ContDiffAt ℝ (2*k+1 : ℕ) C (F,sectionGaussY Y F (ψ 0)) := by
    rw [hψ0,show sectionGaussY Y F 0=0 by ext i; fin_cases i <;> simp [sectionGaussY,Y,F,hY0]]
    exact hC
  have hF := fullGaussAtlas_contDiffAt (m:=m) w C Y ψ R F hψ hY' hC hC'
  have hin : ContDiffAt ℝ 1 (fun u : NonconstantCoefficients k => zeroInsert (zeroIndex k) u) a := by
    rw [← funext (zeroInsertContinuous_apply k)]
    exact (zeroInsertContinuous k).contDiff.contDiffAt
  exact (keepGaussRows k w).contDiff.contDiffAt.comp a (hF.comp a hin)

theorem gaussDisintegrationRowIndex_eq {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (j : Fin 4) :
    nonconstantIndexEquiv k (rowIndex .gauss hm hk j) =
      physicalGaussInputRows k (m-1) (by omega) (by omega) j := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change monomialExponent (rowIndex .gauss hm hk j) i = _
  rw [monomialExponent_rowIndex]
  fin_cases j <;> fin_cases i <;>
    simp [rowExponent,Chart.yOrders,Chart.zOrders,physicalGaussInputRows,physicalConstraintIndex,physicalConstraintPair,
      Finsupp.single_apply]

def gaussFreeIndexEquiv {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) :
    FreeIndex (rowIndex .gauss hm hk) ≃
      EmbeddingComplement (physicalGaussInputRows k (m-1) (by omega) (by omega)) := by
  apply (nonconstantIndexEquiv k).subtypeEquiv
  intro a
  apply not_congr
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,(gaussDisintegrationRowIndex_eq hm hk j).symm.trans (congrArg (nonconstantIndexEquiv k) hj)⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,(nonconstantIndexEquiv k).injective ((gaussDisintegrationRowIndex_eq hm hk j).trans hj)⟩

theorem gaussFreeIndexEquiv_apply {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (i : FreeIndex (rowIndex .gauss hm hk)) :
    (gaussFreeIndexEquiv hm hk i).val = nonconstantIndexEquiv k i.val := rfl

theorem physicalGaussSlice_iff_disintegration_rows {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (J : CoefficientSpace k) :
    stoppedAtlasCoefficients k J ∈ physicalGaussSlice k (m-1) ↔
      ∀ j : Fin 4, J (rowIndex .gauss hm hk j)=0 := by
  rw [physicalGaussSlice_mem]
  change rawGaussConstraints k (m-1) (stoppedAtlasCoefficients k J) = 0 ↔ _
  have hRaw (j : Fin 4) :
      rawGaussConstraints k (m-1) (stoppedAtlasCoefficients k J) j =
        ((m-1).factorial : ℝ)*J (rowIndex .gauss hm hk j) := by
    rw [rawGaussConstraints_eq_monomial (by omega : (m-1)+2≤k),stoppedAtlasCoefficients_apply]
    congr 1
    let c := physicalGaussInputRows k (m-1) (by omega) (by omega) j
    change zeroInsert (zeroIndex k) (coefficientsInDegree k J) c.val = _
    rw [zeroInsert_complement]
    change J ((nonconstantIndexEquiv k).symm c) = _
    have hc : c = nonconstantIndexEquiv k (rowIndex .gauss hm hk j) :=
      (gaussDisintegrationRowIndex_eq hm hk j).symm
    rw [hc,Equiv.symm_apply_apply]
  constructor
  · intro h j
    have hz := congrFun h j
    rw [hRaw] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  · intro h
    funext j
    rw [hRaw,h j,mul_zero]
    rfl

private theorem reindexedJacobian_abs {I O : Type} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (E : O ≃ I) (f : (I→ℝ) → (O→ℝ)) (x : I→ℝ)
    (hf : DifferentiableAt ℝ f x) :
    |(coordinateJacobian (fun u i => f u (E.symm i)) x).det| =
      |atlasDet E (fun (i : O) (j : I) => fderiv ℝ f x (Pi.single j 1) i)| := by
  let M : Matrix O I ℝ := fun i j => fderiv ℝ f x (Pi.single j 1) i
  have hM : coordinateJacobian (fun u i => f u (E.symm i)) x = M.submatrix E.symm id := by
    ext i j
    have h := (ContinuousLinearMap.proj (E.symm i) : (O→ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x
      hf.hasFDerivAt
    change HasFDerivAt (fun u => f u (E.symm i)) _ x at h
    change fderiv ℝ (fun u => f u (E.symm i)) x (Pi.single j 1) = _
    rw [h.fderiv]
    rfl
  have he : M.submatrix E.symm id = (M.submatrix id E).submatrix E.symm E.symm := by
    ext i j
    simp
  rw [hM,he,Matrix.det_submatrix_equiv_self]
  rfl

abbrev gaussOrder (k m : ℕ) (hmk : m≤k/2) : Orders k := ⟨m-1,by omega⟩

def gaussSliceInputGauge {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) :
    FreeCoordinates (rowIndex .gauss hm hk) ≃L[ℝ]
      (EmbeddingComplement (physicalGaussInputRows k (m-1) (by omega) (by omega))→ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (gaussFreeIndexEquiv hm hk).symm).toContinuousLinearEquiv

theorem gaussSliceInputGauge_eq_coefficients {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (u : FreeCoordinates (rowIndex .gauss hm hk)) :
    gaussSliceInputGauge hm hk u = fun i =>
      coefficientsInDegree k (zeroNormal (rowIndex .gauss hm hk) u) i.val := by
  let e := gaussFreeIndexEquiv hm hk
  have hs : splitCoefficients (rowIndex .gauss hm hk) (zeroNormal (rowIndex .gauss hm hk) u) = (u,0) :=
    (splitCoefficients (rowIndex .gauss hm hk)).apply_symm_apply _
  funext i
  let j := e.symm i
  have he : (nonconstantIndexEquiv k).symm i.val = j.val := by
    apply (nonconstantIndexEquiv k).injective
    rw [Equiv.apply_symm_apply]
    exact (congrArg Subtype.val (e.apply_symm_apply i)).symm
  change u j = zeroNormal (rowIndex .gauss hm hk) u ((nonconstantIndexEquiv k).symm i.val)
  rw [he]
  exact (congrArg (fun x => x.1 j) hs).symm.trans (splitCoefficients_free _ _ j)

def gaussSliceOutputIndexEquiv {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2) (w : Bool) :
    let n := gaussOrder k m hmk
    let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
    FreeIndex (rowIndex .gauss hm hk) ≃
      EmbeddingComplement (physicalGaussOutputRows k n (by dsimp [n,gaussOrder]; omega) hg w) :=
  let n := gaussOrder k m hmk
  let hn : 1≤n.val := by dsimp [n,gaussOrder]; omega
  let hdeg : n.val+2≤k := by dsimp [n,gaussOrder]; omega
  let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
  (gaussFreeIndexEquiv hm hk).trans (sliceComplementEquiv
    (physicalGaussOutputRows k n (by omega) hg w)
    (physicalGaussInputRows k n.val hdeg hn) (retainedCoefficientGauge k w)).symm

def gaussSliceOutputOnFree {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent) :
    FreeCoordinates (rowIndex .gauss hm hk) → FreeCoordinates (rowIndex .gauss hm hk) :=
  let n := gaussOrder k m hmk
  let hn : 1≤n.val := by dsimp [n,gaussOrder]; omega
  let hdeg : n.val+2≤k := by dsimp [n,gaussOrder]; omega
  let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
  fun u i => actualGaussSliceOutput (m:=m) n hn hdeg hg w d R
    (gaussSliceInputGauge hm hk u) (gaussSliceOutputIndexEquiv hm hk hmk w i)

theorem gaussSliceOutputOnFree_smooth {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
    (u : FreeCoordinates (rowIndex .gauss hm hk))
    (h : let n := gaussOrder k m hmk
      ContDiffAt ℝ 1 (actualGaussSliceOutput (m:=m) n (by dsimp [n,gaussOrder]; omega)
        (by dsimp [n,gaussOrder]; omega) (by dsimp [n,gaussOrder]; omega) w d R)
        (gaussSliceInputGauge hm hk u)) :
    ContDiffAt ℝ 1 (gaussSliceOutputOnFree hm hk hmk w d R) u := by
  apply contDiffAt_pi.mpr
  intro i
  let n := gaussOrder k m hmk
  let hn : 1≤n.val := by dsimp [n,gaussOrder]; omega
  let hdeg : n.val+2≤k := by dsimp [n,gaussOrder]; omega
  let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
  let e := gaussFreeIndexEquiv hm hk
  let E := sliceComplementEquiv (physicalGaussOutputRows k n (by omega) hg w)
    (physicalGaussInputRows k n.val hdeg hn) (retainedCoefficientGauge k w)
  let T := actualGaussSliceOutput (m:=m) n hn hdeg hg w d R
  have h' := (contDiffAt_pi.mp (show ContDiffAt ℝ 1 T (gaussSliceInputGauge hm hk u) from h)) (E.symm (e i))
  exact h'.comp u (gaussSliceInputGauge hm hk).contDiff.contDiffAt

theorem gaussSliceOutputOnFree_det {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
    (u : FreeCoordinates (rowIndex .gauss hm hk))
    (h : let n := gaussOrder k m hmk
      DifferentiableAt ℝ (actualGaussSliceOutput (m:=m) n (by dsimp [n,gaussOrder]; omega)
        (by dsimp [n,gaussOrder]; omega) (by dsimp [n,gaussOrder]; omega) w d R)
        (gaussSliceInputGauge hm hk u)) :
    let n := gaussOrder k m hmk
    let hn : 1≤n.val := by dsimp [n,gaussOrder]; omega
    let hdeg : n.val+2≤k := by dsimp [n,gaussOrder]; omega
    let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
    let eI := physicalGaussInputRows k n.val hdeg hn
    let eO := physicalGaussOutputRows k n (by omega) hg w
    let E := sliceComplementEquiv eO eI (retainedCoefficientGauge k w)
    let x := coefficientsInDegree k (zeroNormal (rowIndex .gauss hm hk) u)
    |(fderiv ℝ (gaussSliceOutputOnFree hm hk hmk w d R) u).det| =
      |atlasDet E (actualGaussSliceJacobian (m:=m) n hn hdeg hg w x d R)| := by
  classical
  intro n hn hdeg hg eI eO E x
  let e := gaussFreeIndexEquiv hm hk
  let T := actualGaussSliceOutput (m:=m) n hn hdeg hg w d R
  let square (v : EmbeddingComplement eI→ℝ) i := T v (E.symm i)
  have hsplit : splitCoefficients (rowIndex .gauss hm hk) (zeroNormal (rowIndex .gauss hm hk) u) = (u,0) :=
    (splitCoefficients (rowIndex .gauss hm hk)).apply_symm_apply _
  have hpoint : u∘e.symm = fun i : EmbeddingComplement eI => x i.val := by
    funext i
    let j := e.symm i
    have hi : e j = i := e.apply_symm_apply i
    have he : (nonconstantIndexEquiv k).symm i.val = j.val := by
      apply (nonconstantIndexEquiv k).injective
      rw [Equiv.apply_symm_apply]
      exact (congrArg Subtype.val hi).symm
    change u j = zeroNormal (rowIndex .gauss hm hk) u ((nonconstantIndexEquiv k).symm i.val)
    rw [he]
    exact (congrArg (fun x => x.1 j) hsplit).symm.trans (splitCoefficients_free _ _ j)
  have hd : DifferentiableAt ℝ T (u∘e.symm) := h
  have hs : DifferentiableAt ℝ square (u∘e.symm) := by
    apply differentiableAt_pi.mpr
    intro i
    exact (differentiableAt_apply (E.symm i) _).comp _ hd
  have hc : DifferentiableAt ℝ (gaussSliceOutputOnFree hm hk hmk w d R) u := by
    apply differentiableAt_pi.mpr
    intro i
    exact ((differentiableAt_apply (E.symm (e i)) _).comp _ hd).comp u
      (gaussSliceInputGauge hm hk).differentiableAt
  have hMat := coordinateJacobian_reindex e.symm square u hs
  change (coordinateJacobian (gaussSliceOutputOnFree hm hk hmk w d R) u).det = _ at hMat
  rw [coordinateJacobian_eq_toMatrix _ _ hc, LinearMap.det_toMatrix'] at hMat
  change |LinearMap.det (fderiv ℝ (gaussSliceOutputOnFree hm hk hmk w d R) u).toLinearMap| = _
  rw [hMat]
  have habs := reindexedJacobian_abs E T (u∘e.symm) hd
  rw [hpoint] at habs
  rw [hpoint]
  exact habs

end PaperI.GaussVolume
