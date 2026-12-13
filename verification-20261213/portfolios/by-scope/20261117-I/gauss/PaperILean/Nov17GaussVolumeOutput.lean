import PaperILean.Nov17GaussVolumeAssembly
import PaperILean.GaussAtlasFiniteJacobian

/-! Bounds and readout for the actual restored Gauss output. -/

noncomputable section
namespace PaperI.GaussVolume

open Filter Set MeasureTheory GaussAtlas CollarNet StrongAtlas StrongAtlasActualConstantColumn
open NormalFiltrationComplete OrderMSlice OrderMIncidence
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open ParentLift (coefficientsInDegree)
open scoped BigOperators ENNReal Topology ContDiff

private theorem spatialTaylorCoeff_abs_le_of_JetLE {f : Tangent → ℝ} {i j N : ℕ} {B : ℝ}
    (hij : i+j≤N) (hJ : JetLE N f 0 B) : |spatialTaylorCoeff i j f|≤B := by
  have hSlot (s : Fin (i+j)) : ‖spatialSlots i j s‖≤1 := by
    unfold spatialSlots
    split <;> apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr <;>
      intro l <;> fin_cases l <;> simp
  have hProd : (∏ l : Fin (i+j), ‖spatialSlots i j l‖) ≤ 1 := by
    calc
      _ ≤ ∏ _ : Fin (i+j), (1:ℝ) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun l _ => hSlot l)
      _ = 1 := by simp
  have hFactor : ((i.factorial:ℝ)*(j.factorial:ℝ))⁻¹≤1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.factorial_pos i) (by exact_mod_cast Nat.factorial_pos j))
  rw [spatialTaylorCoeff,abs_mul,abs_of_nonneg (by positivity),← Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hFactor).trans
    (((iteratedFDeriv ℝ (i+j) f 0).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hProd).trans (hJ _ hij)))

private theorem restrictJointJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {S : E × Tangent → ℝ} {q : E} {B : ℝ}
    (hS : ContDiffAt ℝ (N:ℕ) S (q,0)) (hJ : JetLE N S (q,0) B) :
    JetLE N (fun u => S (q,u)) 0 B := by
  let v : E × Tangent := (q,0)
  let S₀ := fun u => S (v+u)
  let A := ContinuousLinearMap.inr ℝ E Tangent
  have hS₀ : ContDiffAt ℝ (N:ℕ) S₀ 0 := by
    have h : ContDiffAt ℝ (N:ℕ) S (v+(0:E×Tangent)) := by simpa [v] using hS
    exact h.comp 0 (contDiffAt_const.add contDiffAt_id)
  have hJ₀ : JetLE N S₀ 0 B := by
    intro j hj
    rw [show S₀=fun u => S (v+u) from rfl,iteratedFDeriv_comp_add_left (f:=S),add_zero]
    exact hJ j hj
  have hA : ‖A‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simp [A, ContinuousLinearMap.inr_apply]
  have h := JetLE.pre A (by simpa using hS₀) (by simpa using hJ₀) hA
  have he : S₀ ∘ A = fun u => S (q,u) := by
    funext u
    simp [S₀,A,v,ContinuousLinearMap.inr_apply]
  rwa [he] at h

private theorem rowPair_total_bound {k : ℕ} (w : Bool) (a : Rows k) :
    (rowPair w a).1+(rowPair w a).2≤2*k := by
  have h := rowPair_bounds w a
  cases w <;> simp only [Bool.false_eq_true, if_false,if_true] at h
  · omega
  · omega

theorem actualGauss_atlas_uniform_row_bound (k m : ℕ) :
    ∃ D : ℝ, 1≤D ∧ ∃ s : ℕ,
    ∀ (H : ℝ) (K : Set (GaussParameters k (GaussData (2*k))))
      (hComp : NormalizedGaussComparison k (m-1) (selectedPhysicalGraph k (m-1))
        (selectedGaussInverse k (m-1)) H K) (w : Bool)
      (a : NonconstantCoefficients k) (d : GaussData (2*k)),
      (zeroInsert (zeroIndex k) a,d)∈K → ∀ r, |actualGaussOutput k m w d a r|≤D*H^s := by
  classical
  let C := selectedPhysicalGraph k (m-1)
  let Y := selectedGaussInverse k (m-1)
  choose D hD s hJ using fun j : Orders k => actualGauss_JointJetBound k (m-1) j.val
  refine ⟨1+∑ j,D j,?_,∑ j,s j,?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => zero_le_one.trans (hD j)))
  intro H K hComp w a d hq r
  let F := zeroInsert (zeroIndex k) a
  let q := (F,d)
  let j := r.val.1
  have h := hJ j F d H C Y hComp.Hbound (hComp.parameters q hq) (hComp.seedCenter q hq)
    (hComp.graphCenter q hq) (hComp.gaussCenter q hq) (hComp.graphSmooth q hq) (hComp.gaussSmooth q hq)
    (hComp.graphRoot q hq) (hComp.gaussRoot q hq) (hComp.normalNonzero q hq) (hComp.normalInverse q hq)
    (hComp.curvatureNonzero q hq) (hComp.curvatureInverse q hq)
  have he : (fun u => parametricAtlasRow k (m-1) j.val C Y (q,u)) =
      fun u => rowGerm m C Y (fixedGaussSeed k (2*k) d) (fixedGaussReference (2*k) d) r.val (F,u) :=
    funext (fun u => parametricAtlasRow_eq_fixed k m (m-1) rfl C Y d F u r.val)
  have hh := restrictJointJet h.1 h.2
  rw [he] at hh
  change |spatialTaylorCoeff (rowPair w r.val).1 (rowPair w r.val).2
    (fun u => rowGerm m C Y (fixedGaussSeed k (2*k) d) (fixedGaussReference (2*k) d) r.val (F,u))|≤_
  refine (spatialTaylorCoeff_abs_le_of_JetLE ((rowPair_total_bound w r.val).trans (by omega)) hh).trans ?_
  apply mul_le_mul
  · exact (Finset.single_le_sum (fun i _ => zero_le_one.trans (hD i)) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact pow_le_pow_right₀ hComp.Hbound (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  · exact pow_nonneg (zero_le_one.trans hComp.Hbound) _
  · exact zero_le_one.trans ((hD j).trans ((Finset.single_le_sum (fun i _ => zero_le_one.trans (hD i))
        (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)))

private theorem restored_gauss_row_abs_le {k m : ℕ} (w : Bool) (n : Orders k) (hn : n.val≠0)
    (hg : 2≤k-2*n.val) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
    (a : NonconstantCoefficients k) (H B : ℝ) (hH : 1≤H) (hB : 0≤B)
    (hR : ‖(R : Tangent→L[ℝ] Tangent)‖≤H) (hRi : ‖(R.symm : Tangent→L[ℝ] Tangent)‖≤H)
    (hRows : ∀ r, |actualGaussOutput k m w d a r|≤B) (r : RetainedRows k w) :
    |actualRestoredGaussOutput (m:=m) n hn hg w d R a r| ≤ 6*H^2*B := by
  let e := quadraticGraphRowEmbedding k n hn hg w
  let v := actualGaussOutput k m w d a
  have hH' : 1≤6*H^2 := by nlinarith
  change |restoreOutputJet e R v r|≤_
  by_cases hr : r∈range e
  · obtain ⟨i,rfl⟩ := hr
    rw [restoreOutputJet_apply_in]
    let L := (quadraticGraphRestorationContinuous R : (Fin 6→ℝ)→L[ℝ](Fin 6→ℝ))
    let b := fun j => v (e j)
    change |L b i|≤_
    have hb : ‖b‖≤B := (pi_norm_le_iff_of_nonneg hB).mpr (fun i => by simpa [Real.norm_eq_abs] using hRows (e i))
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans ((L.le_opNorm b).trans
      (mul_le_mul (quadraticGraphRestoration_bounds R H hH hR hRi).1 hb (norm_nonneg _) (by positivity)))
  · rw [restoreOutputJet_apply_out e R v r hr]
    exact (hRows r).trans (le_mul_of_one_le_left hB hH')

/-- The exact higher graph rows are uniformly bounded on the frozen
comparison window supplied by the original complete-chart lemma. -/
theorem actualGauss_restored_uniform_row_bound (k m : ℕ) :
    ∃ D : ℝ, 1≤D ∧ ∃ s : ℕ,
    ∀ (H : ℝ) (K : Set (GaussParameters k (GaussData (2*k))))
      (hComp : NormalizedGaussComparison k (m-1) (selectedPhysicalGraph k (m-1))
        (selectedGaussInverse k (m-1)) H K) (w : Bool) (n : Orders k) (hn : n.val≠0)
      (hg : 2≤k-2*n.val) (a : NonconstantCoefficients k) (d : GaussData (2*k))
      (R : Tangent ≃L[ℝ] Tangent),
      (zeroInsert (zeroIndex k) a,d)∈K → ‖(R : Tangent→L[ℝ] Tangent)‖≤H →
      ‖(R.symm : Tangent→L[ℝ] Tangent)‖≤H →
      ∀ r, |actualRestoredGaussOutput (m:=m) n hn hg w d R a r| ≤ D*H^s := by
  obtain ⟨D,hD,s,h⟩ := actualGauss_atlas_uniform_row_bound k m
  refine ⟨6*D,by linarith,s+2,?_⟩
  intro H K hK w n hn hg a d R hq hR hRi r
  have hh := restored_gauss_row_abs_le w n hn hg d R a H (D*H^s) hK.Hbound (by have := hK.Hbound; positivity)
    hR hRi (h H K hK w a d hq) r
  convert hh using 1
  rw [pow_add H s 2]
  ring

theorem actualRestoredGaussOutput_scalar_row {k m : ℕ} (w : Bool) (n : Orders k) (hnm : n.val=m-1)
    (hn : n.val≠0) (hg : 2≤k-2*n.val) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
    (a : NonconstantCoefficients k) (i : RetainedRows k w) (hi : i.val.1.val≠m-1) :
    actualRestoredGaussOutput (m:=m) n hn hg w d R a i =
      spatialTaylorCoeff (rowPair w i.val).1 (rowPair w i.val).2 (fun u =>
        gaussScalarInSeed i.val.1.val (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
          (fixedGaussSeed k (2*k) d) (zeroInsert (zeroIndex k) a,u)) := by
  let e := quadraticGraphRowEmbedding k n hn hg w
  have hi' : i∉range e := by
    rintro ⟨j,he⟩
    have hh := (congrArg (fun r : RetainedRows k w => r.val.1.val) he).symm
    exact hi (hh.trans ((congrArg Fin.val (quadraticGraphRowEmbedding_order k n hn hg w j)).trans hnm))
  change restoreOutputJet e R (actualGaussOutput k m w d a) i=_
  rw [restoreOutputJet_apply_out _ _ _ _ hi']
  change spatialTaylorCoeff _ _ (fun u =>
    rowGerm m (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) (fixedGaussSeed k (2*k) d)
      (fixedGaussReference (2*k) d) i.val (zeroInsert (zeroIndex k) a,u))=_
  simp only [rowGerm,if_neg hi]

open private PaperI.GaussAtlas.restrictEmbedComplement PaperI.GaussAtlas.zeroEmbed_actualSlice
  from PaperILean.GaussAtlasSliceActual in
theorem actualGaussSliceOutput_physical_apply {k m : ℕ} (w : Bool) (n : Orders k)
    (hn : 1≤n.val) (hd : n.val+2≤k) (hg : 2≤k-2*n.val)
    (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
    (a : NonconstantCoefficients k) (hSlice : zeroInsert (zeroIndex k) a∈physicalGaussSlice k n.val)
    (r : GaussVolumeRows n (by omega) hg w) :
    actualGaussSliceOutput (m:=m) n hn hd hg w d R (fun i => a i.val) r =
      actualRestoredGaussOutput (m:=m) n (by omega) hg w d R a r.val := by
  unfold actualGaussSliceOutput
  simp only [Function.comp_apply]
  rw [PaperI.GaussAtlas.zeroEmbed_actualSlice hd hn a hSlice]
  rfl

def gaussPhysicalWidth (m r i j : ℕ) (B L W : ℝ) : ℝ :=
  if r=m-1 then B
  else if r=0 then
    if j=0 then B*L^(1-(i:ℝ))
    else B*(L^(-(i:ℝ))*W^(1-(j:ℝ)))
  else B*(L^(-(i:ℝ))*W^(-(j:ℝ)))

theorem gaussVolumeBoxOnFree_of_restored_rows {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent) (B L W : ℝ)
    (u : FreeCoordinates (rowIndex .gauss hm hk))
    (hRows : let n := gaussOrder k m hmk
      let hn : n.val≠0 := by dsimp [n,gaussOrder]; omega
      let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
      ∀ i : GaussVolumeRows n hn hg w,
        let a := coefficientsInDegree k (zeroNormal (rowIndex .gauss hm hk) u)
        let r := i.val.val.1.val
        let p := rowPair w i.val.val
        |actualRestoredGaussOutput (m:=m) n hn hg w d R a i.val|≤gaussPhysicalWidth m r p.1 p.2 B L W) :
    gaussSliceOutputOnFree hm hk hmk w d R u∈gaussVolumeBoxOnFree hm hk hmk w B L W := by
  let n := gaussOrder k m hmk
  let hn : 1≤n.val := by dsimp [n,gaussOrder]; omega
  let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
  let hdeg : n.val+2≤k := by dsimp [n,gaussOrder]; omega
  let e := gaussSliceOutputIndexEquiv hm hk hmk w
  let a := coefficientsInDegree k (zeroNormal (rowIndex .gauss hm hk) u)
  let x := gaussSliceInputGauge hm hk u
  have hx : x = fun j => a j.val := gaussSliceInputGauge_eq_coefficients hm hk u
  have hF : gaussFreePhase hm hk u=zeroInsert (zeroIndex k) a := stoppedAtlasCoefficients_apply _
  have hSlice : zeroInsert (zeroIndex k) a∈physicalGaussSlice k n.val := hF ▸ gaussFreePhase_mem hm hk u
  change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) (gaussSliceOutputOnFree hm hk hmk w d R u)
    ∈ gaussVolumeOutputBox B L W
  apply WideRibbon.mem_symmetricOutputBox.mpr
  intro r
  have he : (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) (gaussSliceOutputOnFree hm hk hmk w d R u) r =
      gaussSliceOutputOnFree hm hk hmk w d R u (e.symm r) := by
    conv_lhs => rw [← e.apply_symm_apply r,MeasurableEquiv.piCongrLeft_apply_apply]
  rw [he]
  change |gaussSliceOutputOnFree hm hk hmk w d R u (e.symm r)|≤gaussVolumeRowRadius (m:=m) B L W r
  change |actualGaussSliceOutput (m:=m) n hn hdeg hg w d R x (e (e.symm r))|≤_
  rw [e.apply_symm_apply,hx,actualGaussSliceOutput_physical_apply w n hn hdeg hg d R a hSlice,
    gaussVolumeRowRadius_formula]
  exact hRows r

theorem gaussFreePhase_exact_at_rows {k m : ℕ} (hm : 2≤m) (hk : m+1≤k)
    (J : CoefficientSpace k) (hrows : ∀ i,J (rowIndex .gauss hm hk i)=0) :
    let u := (splitCoefficients (rowIndex .gauss hm hk) J).1
    zeroNormal (rowIndex .gauss hm hk) u=J ∧ gaussFreePhase hm hk u=stoppedAtlasCoefficients k J := by
  intro u
  have hZ := WideRibbon.zeroNormal_split_of_rows (rowIndex .gauss hm hk) J hrows
  exact ⟨hZ,congrArg (stoppedAtlasCoefficients k) hZ⟩

theorem gaussFixedTagDomain_of_sliced_det_rows {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) (hmk : m≤k/2)
    (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent) (B δ N L W : ℝ)
    (u : FreeCoordinates (rowIndex .gauss hm hk)) (hd : fixedGaussSeed k (2*k) d 0=0)
    (hReg : u∈gaussRegularFreeSet hm hk)
    (hNorm : coefficientEuclideanNorm (zeroNormal (rowIndex .gauss hm hk) u)≤N)
    (hDet :
      let n := gaussOrder k m hmk
      let hn : 1≤n.val := by dsimp [n,gaussOrder]; omega
      let hdeg : n.val+2≤k := by dsimp [n,gaussOrder]; omega
      let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
      let eI := physicalGaussInputRows k n.val hdeg hn
      let eO := physicalGaussOutputRows k n (by omega) hg w
      let a := coefficientsInDegree k (zeroNormal (rowIndex .gauss hm hk) u)
      δ ≤ |atlasDet (sliceComplementEquiv eO eI (retainedCoefficientGauge k w))
        (actualGaussSliceJacobian (m:=m) n hn hdeg hg w a d R)|)
    (hBox : gaussSliceOutputOnFree hm hk hmk w d R u∈gaussVolumeBoxOnFree hm hk hmk w B L W) :
    u∈gaussFixedTagDomain hm hk hmk w d R B δ N L W := by
  let n := gaussOrder k m hmk
  let hn : 1≤n.val := by dsimp [n,gaussOrder]; omega
  let hg : 2≤k-2*n.val := by dsimp [n,gaussOrder]; omega
  let hdeg : n.val+2≤k := by dsimp [n,gaussOrder]; omega
  let x := gaussSliceInputGauge hm hk u
  have hReg' : regularGaussPhase k (m-1)
      (sliceFullCoefficients (physicalGaussInputRows k n.val hdeg hn) x) := by
    change regularGaussPhase k (m-1) (gaussFreePhase hm hk u) at hReg
    rwa [gaussFreePhase_eq_native]
  have hSmooth := actualGaussSliceOutput_contDiffAt_regular (m:=m) w n hn hdeg hg d hd R x hReg'
  refine ⟨hReg,hNorm,?_,hBox⟩
  rw [gaussSliceOutputOnFree_det hm hk hmk w d R u (hSmooth.differentiableAt le_rfl)]
  exact hDet

end PaperI.GaussVolume
