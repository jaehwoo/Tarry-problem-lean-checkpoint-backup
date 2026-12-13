import PaperILean.GaussAtlasPhysicalRows

/-! The literal physical Gauss slice map has the free original monomial
coordinates as its domain and removes the four physical graph rows. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Set Matrix StrongAtlas StrongAtlasActualConstantColumn CollarNet
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert zeroInsert_complement)
open NormalFiltrationComplete (Orders)
open scoped Topology BigOperators

private def zeroEmbedComplement {I : Type} {n : ℕ} (e : Fin n ↪ I) : (EmbeddingComplement e → ℝ) →L[ℝ] (I → ℝ) := by
  classical
  exact ContinuousLinearMap.pi fun x => if h : x∈Set.range e then 0 else ContinuousLinearMap.proj ⟨x,h⟩

private theorem zeroEmbedComplement_in {I : Type} {n : ℕ} (e : Fin n ↪ I) (v : EmbeddingComplement e → ℝ)
    (x : I) (h : x ∈ Set.range e) : zeroEmbedComplement e v x = 0 := by
  classical
  simp only [zeroEmbedComplement,ContinuousLinearMap.pi_apply,dif_pos h,ContinuousLinearMap.zero_apply]

private theorem zeroEmbedComplement_out {I : Type} {n : ℕ} (e : Fin n ↪ I) (v : EmbeddingComplement e → ℝ)
    (x : I) (h : x ∉ Set.range e) : zeroEmbedComplement e v x = v ⟨x,h⟩ := by
  classical
  simp only [zeroEmbedComplement,ContinuousLinearMap.pi_apply,dif_neg h,ContinuousLinearMap.proj_apply]

private theorem zeroEmbedComplement_single {I : Type} [DecidableEq I] {n : ℕ} (e : Fin n ↪ I)
    (c : EmbeddingComplement e) : zeroEmbedComplement e (Pi.single c 1) = (Pi.single c.val (1:ℝ) : I → ℝ) := by
  classical
  funext i
  by_cases hi : i∈Set.range e
  · have h : i≠c.val := fun he => c.property (he ▸ hi)
    rw [zeroEmbedComplement_in e _ i hi]
    simp [Pi.single_apply,h]
  · rw [zeroEmbedComplement_out e _ i hi]
    by_cases hc : i=c.val
    · have hc' : (⟨i,hi⟩ : EmbeddingComplement e) = c := Subtype.ext hc
      simp [Pi.single_apply,hc,hc']
    · have hc' : (⟨i,hi⟩ : EmbeddingComplement e) ≠ c := fun h => hc (congrArg Subtype.val h)
      simp [Pi.single_apply,hc,hc']

private def restrictEmbedComplement {I : Type} {n : ℕ} (e : Fin n ↪ I) : (I → ℝ) →L[ℝ] (EmbeddingComplement e → ℝ) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj x.val

private theorem input_constraint_zero {k n : ℕ} (hdeg : n+2 ≤ k) (hn : 1 ≤ n)
    (a : NonconstantCoefficients k) (hSlice : zeroInsert (zeroIndex k) a ∈ physicalGaussSlice k n) (j : Fin 4) :
    a (physicalGaussInputRows k n hdeg hn j)=0 := by
  let F := zeroInsert (zeroIndex k) a
  have hh : rawGaussConstraints k n F j=0 := congrFun ((physicalGaussSlice_mem F).mp hSlice) j
  rw [rawGaussConstraints_eq_monomial hdeg F j] at hh
  have hy : F (physicalConstraintIndex k n hdeg j)=0 :=
    (mul_eq_zero.mp hh).resolve_left (by positivity)
  exact (zeroInsert_complement (zeroIndex k) a (physicalGaussInputRows k n hdeg hn j)).symm.trans hy

private theorem zeroEmbed_actualSlice {k n : ℕ} (hdeg : n+2 ≤ k) (hn : 1 ≤ n)
    (a : NonconstantCoefficients k) (hSlice : zeroInsert (zeroIndex k) a ∈ physicalGaussSlice k n) :
    zeroEmbedComplement (physicalGaussInputRows k n hdeg hn) (fun c => a c.val) = a := by
  classical
  funext c
  by_cases h : c ∈ Set.range (physicalGaussInputRows k n hdeg hn)
  · obtain ⟨j,rfl⟩ := h
    rw [zeroEmbedComplement_in _ _ _ (Set.mem_range_self j),input_constraint_zero hdeg hn a hSlice]
  · rw [zeroEmbedComplement_out _ _ _ h]

def actualGaussSliceOutput {k m : ℕ} (n : Orders k) (hn : 1 ≤ n.val) (hdeg : n.val+2 ≤ k)
    (hg : 2 ≤ k-2*n.val) (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent) :
    (EmbeddingComplement (physicalGaussInputRows k n.val hdeg hn) → ℝ) →
      (EmbeddingComplement (physicalGaussOutputRows k n (by omega) hg w) → ℝ) :=
  restrictEmbedComplement (physicalGaussOutputRows k n (by omega) hg w) ∘
    actualRestoredGaussOutput (m := m) n (by omega) hg w d R ∘
      zeroEmbedComplement (physicalGaussInputRows k n.val hdeg hn)

def actualGaussSliceJacobian {k m : ℕ} (n : Orders k) (hn : 1 ≤ n.val) (hdeg : n.val+2 ≤ k)
    (hg : 2 ≤ k-2*n.val) (w : Bool) (a : NonconstantCoefficients k) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent) :
    Matrix (EmbeddingComplement (physicalGaussOutputRows k n (by omega) hg w))
      (EmbeddingComplement (physicalGaussInputRows k n.val hdeg hn)) ℝ :=
  fun i j => fderiv ℝ (actualGaussSliceOutput (m := m) n hn hdeg hg w d R)
    (fun c => a c.val) (Pi.single j 1) i

theorem actualGaussSliceJacobian_eq_submatrix {k m : ℕ} (n : Orders k) (hn : 1 ≤ n.val) (hdeg : n.val+2 ≤ k)
    (hg : 2 ≤ k-2*n.val) (w : Bool) (a : NonconstantCoefficients k) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
    (hSlice : zeroInsert (zeroIndex k) a ∈ physicalGaussSlice k n.val)
    (hD : DifferentiableAt ℝ (actualGaussOutput k m w d) a) :
    actualGaussSliceJacobian (m := m) n hn hdeg hg w a d R =
      embeddedSliceMatrix (physicalGaussOutputRows k n (by omega) hg w) (physicalGaussInputRows k n.val hdeg hn)
        (actualRestoredGaussJacobian (m := m) n (by omega) hg w d R a) := by
  let eI := physicalGaussInputRows k n.val hdeg hn
  let eO := physicalGaussOutputRows k n (by omega) hg w
  let I := zeroEmbedComplement eI
  let O := restrictEmbedComplement eO
  let T := restoreOutputJet (quadraticGraphRowEmbedding k n (by omega) hg w) R
  let g := actualRestoredGaussOutput (m := m) n (by omega) hg w d R
  let x : EmbeddingComplement eI → ℝ := fun c => a c.val
  have hi : I x=a := zeroEmbed_actualSlice hdeg hn a hSlice
  have ha : DifferentiableAt ℝ g a :=
    (T : (RetainedRows k w → ℝ) →L[ℝ] (RetainedRows k w → ℝ)).differentiableAt.comp a hD
  have ht : DifferentiableAt ℝ g (I x) := by rwa [hi]
  have hd := O.hasFDerivAt.comp x (ht.hasFDerivAt.comp x I.hasFDerivAt)
  ext i j
  change fderiv ℝ (O ∘ g ∘ I) x (Pi.single j 1) i = fderiv ℝ g a (Pi.single j.val 1) i.val
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hi,
    show I (Pi.single j 1)=Pi.single j.val 1 from zeroEmbedComplement_single eI j]
  rfl

private theorem constraint_basis_raw {k n : ℕ} (hdeg : n+2 ≤ k) (hn : 1 ≤ n) (j : Fin 4) :
    rawGaussConstraints k n (Pi.single (physicalGaussInputRows k n hdeg hn j).val 1) =
      (n.factorial : ℝ) • (Pi.single j 1 : Fin 4 → ℝ) := by
  classical
  ext i
  rw [rawGaussConstraints_eq_monomial hdeg]
  simp only [physicalGaussInputRows,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  by_cases h : i=j
  · subst i
    simp
  · exact congrArg ((n.factorial : ℝ) * ·) (by simp [h,(physicalConstraintIndex_injective hdeg).ne h])

private theorem complement_basis_raw {k n : ℕ} (hdeg : n+2 ≤ k) (hn : 1 ≤ n)
    (j : EmbeddingComplement (physicalGaussInputRows k n hdeg hn)) :
    rawGaussConstraints k n (Pi.single j.val.val 1)=0 := by
  classical
  ext i
  rw [rawGaussConstraints_eq_monomial hdeg]
  have h : (physicalGaussInputRows k n hdeg hn i).val ≠ j.val.val := by
    intro he
    apply j.property
    exact ⟨i,Subtype.ext he⟩
  simp [Pi.single_apply,show physicalConstraintIndex k n hdeg i ≠ j.val.val from h]

/-- The actual free-coefficient Jacobian after the physical row deletion.
The raw normalization block has exact absolute determinant
`(n!)^4 |κ|⁻⁴`, and the remaining square map uses every other row. -/
theorem actualGaussSliceJacobian_det_factor {k m : ℕ} (n : Orders k) (hnm : n.val=m-1) (hn : 1 ≤ n.val)
    (hdeg : n.val+2 ≤ k) (hg : 2 ≤ k-2*n.val) (w : Bool)
    (a : NonconstantCoefficients k) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
    (hR : fixedGaussReference (2*k) d = (R : Tangent →L[ℝ] Tangent))
    (hD : DifferentiableAt ℝ (actualGaussOutput k m w d) a)
    (H : ℝ) (K : Set (GaussParameters k (GaussData (2*k))))
    (hK : NormalizedGaussComparison k (m-1) (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) H K)
    (hq : (zeroInsert (zeroIndex k) a,d) ∈ K) (hSlice : zeroInsert (zeroIndex k) a ∈ physicalGaussSlice k n.val) :
    let eI := physicalGaussInputRows k n.val hdeg hn
    let eO := physicalGaussOutputRows k n (by omega) hg w
    let e := retainedCoefficientGauge k w
    let κ := normalValue k (zeroInsert (zeroIndex k) a) (n.val+1) 0
    |atlasDet e (actualRestoredGaussJacobian (m := m) n (by omega) hg w d R a)| =
      (((n.val.factorial : ℝ)^4)*(|κ⁻¹|^4)) *
        |atlasDet (sliceComplementEquiv eO eI e) (actualGaussSliceJacobian (m := m) n hn hdeg hg w a d R)| := by
  intro eI eO e κ
  let C := selectedPhysicalGraph k (m-1)
  let F := zeroInsert (zeroIndex k) a
  let κg := fun v => physicalScalar (n.val+1) C (F,v)
  let J := actualRestoredGaussJacobian (m := m) n (by omega) hg w d R a
  have hFour (i : Fin 4) (j : NonconstantIndex k) := actualRestoredGaussJacobian_four_rows n hnm (by omega)
    hg w a d R hR hD H K hK hq hSlice i j
  have hZero (i : Fin 4) (j : EmbeddingComplement eI) : J (eO i) j.val=0 := by
    change J (eO i) j.val = 0
    rw [show J (eO i) j.val = _ from hFour i j.val, complement_basis_raw hdeg hn j]
    simp
  have hBlock : J.submatrix eO eI = (n.val.factorial : ℝ) • physicalGraphBlock κg := by
    ext i j
    change J (eO i) (eI j) = _
    rw [show J (eO i) (eI j) = _ from hFour i (eI j), constraint_basis_raw hdeg hn j]
    simp [Matrix.mulVec_smul,Matrix.mulVec_single]
    exact Or.inl rfl
  have hCg : C (F,0)=0 := hK.graphCenter (F,d) hq
  have hκg : κg 0=κ := by
    have hz : (![0,0,0] : Fin 3 → ℝ)=0 := by ext j; fin_cases j <;> rfl
    simp [κg,physicalScalar,graphPhysicalPoint,hCg,hz,κ,F]
  rw [atlasDet_split_embedded_zero eO eI e J hZero,hBlock,Matrix.det_smul,Fintype.card_fin,physicalGraphBlock_det,hκg,abs_mul,
    actualGaussSliceJacobian_eq_submatrix n hn hdeg hg w a d R hSlice hD]
  rw [abs_of_nonneg (pow_nonneg (by positivity : (0:ℝ) ≤ (n.val.factorial : ℝ)) _),← abs_pow]

end PaperI.GaussAtlas
