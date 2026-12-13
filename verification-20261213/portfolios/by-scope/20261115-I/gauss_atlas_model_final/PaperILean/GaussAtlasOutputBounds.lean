import PaperILean.GaussAtlasCenteredBounds

/-! Joint output jet bounds for arbitrary external finite data. The seed and
reference maps are allowed to vary as external parameters for comparison.
A coefficient direction in the atlas itself has zero components in those
external parameters. -/

namespace PaperI.GaussAtlas

open CollarNet StrongAtlas StrongAtlasActualConstantColumn
noncomputable section

private theorem clm_JetLE_at {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (L : E →L[ℝ] V) (q : E) (H : ℝ) (hL : ‖L‖ ≤ 1) (hq : ‖q‖ ≤ H) :
    JetLE N L q (H+1) := by
  have h₀ : ‖L q‖ ≤ H := (L.le_opNorm q).trans
    ((mul_le_of_le_one_left (norm_nonneg q) hL).trans hq)
  have hc : JetLE N (fun _ : E => L q) 0 H := JetLE.const h₀
  have h := hc.add contDiffAt_const L.contDiff.contDiffAt (JetLE.linear hL)
  intro i hi
  have hh := h i hi
  simp only [← map_add] at hh
  rw [iteratedFDeriv_comp_add_left (f := L),add_zero] at hh
  exact hh

private def combineGauss : (ℝ × ℝ) →L[ℝ] Tangent :=
  ContinuousLinearMap.pi (fun i : Fin 2 => if i=0 then ContinuousLinearMap.fst ℝ ℝ ℝ
    else ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem combineGauss_apply (q : ℝ × ℝ) : combineGauss q = ![q.1,q.2] := by
  ext i
  fin_cases i <;> simp [combineGauss]

private theorem combineGauss_norm : ‖combineGauss‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  rw [one_mul,combineGauss_apply]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr
  intro i
  fin_cases i
  · exact norm_fst_le q
  · exact norm_snd_le q

theorem tangent_JetLE_of_coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (f : E → Tangent) (q : E) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i, ContDiffAt ℝ (N : ℕ) (fun x => f x i) q)
    (hJ : ∀ i, JetLE N (fun x => f x i) q B) : JetLE N f q B := by
  have hP := (hJ 0).prodMk (hf 0) (hf 1) (hJ 1)
  have h := (hP.post combineGauss ((hf 0).prodMk (hf 1))).mono
    (mul_le_of_le_one_left hB combineGauss_norm)
  have he : combineGauss ∘ (fun x => (f x 0,f x 1)) = f := by
    funext x
    rw [Function.comp_apply,combineGauss_apply]
    ext i
    fin_cases i <;> rfl
  rwa [he] at h

private theorem proj_z_norm : ‖(ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 => ℝ) 1)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  simpa using norm_le_pi_norm q 1

variable {k : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev GaussParameters (k : ℕ) (Z : Type) := FullCoefficients k × Z
abbrev GaussJointInput (k : ℕ) (Z : Type) := GaussParameters k Z × Tangent

def parametricGraph (C : FullCoefficients k × Tangent → ℝ)
    (graph : GaussJointInput k Z → Tangent) (q : GaussJointInput k Z) : ℝ :=
  C (q.1.1,graph q)

def parametricScalar (j : ℕ) (C Y : FullCoefficients k × Tangent → ℝ)
    (seed : GaussJointInput k Z → Tangent) (q : GaussJointInput k Z) : ℝ :=
  let v := sectionGaussY Y q.1.1 (seed q)
  normalEquation k j ((q.1.1,v),C (q.1.1,v))

private def coefficientRead (k : ℕ) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    GaussJointInput k Z →L[ℝ] FullCoefficients k :=
  (ContinuousLinearMap.fst ℝ (FullCoefficients k) Z).comp
    (ContinuousLinearMap.fst ℝ (GaussParameters k Z) Tangent)

private theorem coefficientRead_norm : ‖coefficientRead k Z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  simpa [coefficientRead] using (norm_fst_le q.1).trans (norm_fst_le q)

def outputJetInnerBound (N : ℕ) (M : ℝ) := partitionBound N*M*(M+1)^N

def outputJetGraphBound (N : ℕ) (M : ℝ) :=
  partitionBound N*M*(M+outputJetInnerBound N M+1)^N

def outputJetScalarBound (N : ℕ) (M : ℝ) :=
  partitionBound N*M*(M+outputJetInnerBound N M+outputJetGraphBound N M+1)^N

/-- At a normalized endpoint the scalar composition and its first two
coefficient derivatives are bounded using the same complete input space.
`seed` may include its fixed finite Taylor coefficients as parameters. -/
theorem parametricScalar_JetLE (N j : ℕ) (C Y : FullCoefficients k × Tangent → ℝ)
    (seed : GaussJointInput k Z → Tangent) (F : FullCoefficients k) (z : Z) (M : ℝ)
    (hM : 1 ≤ M) (hq : ‖((F,z),(0:Tangent))‖ ≤ M) (hseed0 : seed ((F,z),0)=0)
    (hseed : ContDiffAt ℝ (N : ℕ) seed ((F,z),0)) (hseedJ : JetLE N seed ((F,z),0) M)
    (hY0 : Y (F,0)=0) (hY : ContDiffAt ℝ (N : ℕ) Y (F,0)) (hYJ : JetLE N Y (F,0) M)
    (hC0 : C (F,0)=0) (hC : ContDiffAt ℝ (N : ℕ) C (F,0)) (hCJ : JetLE N C (F,0) M)
    (hgJ : JetLE N (normalEquation k j) ((F,0),0) M) :
    ContDiffAt ℝ (N : ℕ) (parametricScalar j C Y seed) ((F,z),0) ∧
    JetLE N (parametricScalar j C Y seed) ((F,z),0) (outputJetScalarBound N M) := by
  let q : GaussJointInput k Z := ((F,z),0)
  let L := coefficientRead k Z
  have hFJ := clm_JetLE_at N L q M coefficientRead_norm hq
  have hF : ContDiffAt ℝ (N : ℕ) L q := L.contDiff.contDiffAt
  let InGauss := fun u : GaussJointInput k Z => (L u,seed u)
  have hI : ContDiffAt ℝ (N : ℕ) InGauss q := hF.prodMk hseed
  have hIJ : JetLE N InGauss q (M+1) := hFJ.prodMk hF hseed (hseedJ.mono (by linarith))
  have hqI : InGauss q = (F,0) := Prod.ext rfl hseed0
  let vY := Y ∘ InGauss
  have hY' : ContDiffAt ℝ (N : ℕ) Y (InGauss q) := by rwa [hqI]
  have hYJ' : JetLE N Y (InGauss q) M := by rwa [hqI]
  have hvY : ContDiffAt ℝ (N : ℕ) vY q := hY'.comp q hI
  have hvYJ : JetLE N vY q (outputJetInnerBound N M) := hIJ.comp hI hY' hYJ' (by linarith)
  let vZ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) ∘ seed
  have hvZ : ContDiffAt ℝ (N : ℕ) vZ q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.contDiffAt.comp q hseed
  have hvZJ : JetLE N vZ q M := (hseedJ.post _ hseed).mono
    (by exact mul_le_of_le_one_left (zero_le_one.trans hM) proj_z_norm)
  have hW : 1 ≤ outputJetInnerBound N M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_partitionBound N) hM)
      (one_le_pow₀ (by linarith))
  let B := M+outputJetInnerBound N M+1
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  let v := fun u => combineGauss (vY u,vZ u)
  have hvPair := hvY.prodMk hvZ
  have hv : ContDiffAt ℝ (N : ℕ) v q := combineGauss.contDiff.contDiffAt.comp q hvPair
  have hvJ : JetLE N v q B := by
    have hV := (hvYJ.mono (show outputJetInnerBound N M ≤ B by dsimp only [B]; linarith)).prodMk
      hvY hvZ (hvZJ.mono (show M ≤ B by dsimp only [B]; linarith))
    exact (hV.post combineGauss hvPair).mono (mul_le_of_le_one_left (zero_le_one.trans hB) combineGauss_norm)
  have hv0 : v q = 0 := by
    rw [show v q = ![Y (InGauss q),seed q 1] from combineGauss_apply _]
    rw [hqI,hY0,hseed0]
    ext i
    fin_cases i <;> rfl
  let InGraph := fun u : GaussJointInput k Z => (L u,v u)
  have hIg : ContDiffAt ℝ (N : ℕ) InGraph q := hF.prodMk hv
  have hIgJ : JetLE N InGraph q B := (hFJ.mono (show M+1 ≤ B by dsimp only [B]; linarith)).prodMk hF hv hvJ
  have hIg0 : InGraph q = (F,0) := Prod.ext rfl hv0
  have hC' : ContDiffAt ℝ (N : ℕ) C (InGraph q) := by rwa [hIg0]
  have hCJ' : JetLE N C (InGraph q) M := by rwa [hIg0]
  let x := C ∘ InGraph
  have hx : ContDiffAt ℝ (N : ℕ) x q := hC'.comp q hIg
  have hxJ : JetLE N x q (outputJetGraphBound N M) := hIgJ.comp hIg hC' hCJ' hB
  have hX : 1 ≤ outputJetGraphBound N M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_partitionBound N) hM)
      (one_le_pow₀ hB)
  let B' := M+outputJetInnerBound N M+outputJetGraphBound N M+1
  have hB' : 1 ≤ B' := by dsimp only [B']; linarith
  let U := fun u : GaussJointInput k Z => (InGraph u,x u)
  have hU : ContDiffAt ℝ (N : ℕ) U q := hIg.prodMk hx
  have hUJ : JetLE N U q B' := (hIgJ.mono (show B ≤ B' by dsimp only [B,B']; linarith)).prodMk hIg hx
    (hxJ.mono (show outputJetGraphBound N M ≤ B' by dsimp only [B']; linarith))
  have hU0 : U q = ((F,0),0) := Prod.ext hIg0 (by change C (InGraph q)=0; rwa [hIg0])
  have hgJ' : JetLE N (normalEquation k j) (U q) M := by rwa [hU0]
  have hg : ContDiffAt ℝ (N : ℕ) (normalEquation k j) (U q) := (normalEquation_contDiff k j _).contDiffAt
  have he : parametricScalar j C Y seed = normalEquation k j ∘ U := by
    funext u
    unfold parametricScalar
    change normalEquation k j ((L u,sectionGaussY Y (L u) (seed u)),C (L u,sectionGaussY Y (L u) (seed u))) = _
    have h : v u = sectionGaussY Y (L u) (seed u) := combineGauss_apply _
    rw [← h]
    rfl
  rw [he]
  exact ⟨hg.comp q hU,hUJ.comp hU hg hgJ' hB'⟩

theorem parametricGraph_JetLE (N : ℕ) (C : FullCoefficients k × Tangent → ℝ)
    (reference : GaussJointInput k Z → Tangent) (F : FullCoefficients k) (z : Z) (M : ℝ)
    (hM : 1 ≤ M) (hq : ‖((F,z),(0:Tangent))‖ ≤ M) (href0 : reference ((F,z),0)=0)
    (href : ContDiffAt ℝ (N : ℕ) reference ((F,z),0)) (hrefJ : JetLE N reference ((F,z),0) M)
    (hC : ContDiffAt ℝ (N : ℕ) C (F,0)) (hCJ : JetLE N C (F,0) M) :
    ContDiffAt ℝ (N : ℕ) (parametricGraph C reference) ((F,z),0) ∧
    JetLE N (parametricGraph C reference) ((F,z),0) (outputJetInnerBound N M) := by
  let L := coefficientRead k Z
  let q : GaussJointInput k Z := ((F,z),0)
  have hFJ := clm_JetLE_at N L q M coefficientRead_norm hq
  have hF : ContDiffAt ℝ (N : ℕ) L q := L.contDiff.contDiffAt
  let U := fun u : GaussJointInput k Z => (L u,reference u)
  have hU : ContDiffAt ℝ (N : ℕ) U q := hF.prodMk href
  have hUJ : JetLE N U q (M+1) := hFJ.prodMk hF href (hrefJ.mono (by linarith))
  have h0 : U q = (F,0) := Prod.ext rfl href0
  have hC' : ContDiffAt ℝ (N : ℕ) C (U q) := by rwa [h0]
  have hCJ' : JetLE N C (U q) M := by rwa [h0]
  exact ⟨hC'.comp q hU,hUJ.comp hU hC' hCJ' (by linarith)⟩

end
end PaperI.GaussAtlas
