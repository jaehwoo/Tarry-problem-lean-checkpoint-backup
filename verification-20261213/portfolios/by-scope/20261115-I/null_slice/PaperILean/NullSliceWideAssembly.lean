import PaperILean.NullSliceOutputChange
import PaperILean.NullSliceParentGraph

/-! A fixed wide ribbon's output change and its passage to the exact
four-row slice. It leaves all scalar coordinates and every higher
curved graph entry in the coefficient box. -/

noncomputable section
namespace PaperI.NullSlice

open Filter Set MeasureTheory Matrix MvPolynomial OrderMIncidence OrderMSlice
open scoped Topology Matrix
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity StrongAtlas
open NormalFibers (FrameSpace)

private theorem physicalRowOrder (i : Fin 4) :
    nullGraphExponent i 0 + nullGraphExponent i 1 ≤ 2 := by
  fin_cases i <;> simp [nullGraphExponent,OrderMSlice.Chart.yOrders,OrderMSlice.Chart.zOrders,
    (rowExponent_coordinates _ _).1,(rowExponent_coordinates _ _).2]

def widePhysicalGraphRow (D : ℕ) (hD : 6≤D) (i : Fin 4) : GraphRows false D :=
  let e := nullGraphExponent i
  ⟨⟨(1,e 0,e 1),Or.inr (Or.inr (Or.inl ⟨rfl,
    graphBound_of_total hD false ((physicalRowOrder i).trans (by omega))⟩))⟩,rfl⟩

@[simp] theorem widePhysicalGraphRow_exponent {D : ℕ} (hD : 6≤D) (i : Fin 4) :
    graphIndex (widePhysicalGraphRow D hD i) = nullGraphExponent i :=
  rowExponent_expand _

def widePhysicalGraphRows (D : ℕ) (hD : 6≤D) : Fin 4 ↪ GraphRows false D :=
  ⟨widePhysicalGraphRow D hD,fun i j h => nullGraphExponent_injective (by
    simpa only [widePhysicalGraphRow_exponent] using congrArg graphIndex h)⟩

theorem widePhysicalGraphRow_restored {D : ℕ} (hD : 6≤D) (i : Fin 4) :
    restoreWideGraphRow (widePhysicalGraphRow D hD i) = true := by
  unfold restoreWideGraphRow
  rw [widePhysicalGraphRow_exponent]
  fin_cases i <;> simp [nullGraphExponent,OrderMSlice.Chart.yOrders,(rowExponent_coordinates _ _).1]

theorem widePhysicalGraphRow_value {k D : ℕ} (hD : 6≤D)
    (Γ : CoefficientSpace k × Tangent → ℝ) (F : CoefficientSpace k) (i : Fin 4)
    (hΓ : ContDiffAt ℝ 2 (fun v => Γ (F,v)) 0) :
    graphTaylorReadout (fun v => Γ (F,v)) (widePhysicalGraphRow D hD i) = fourGraphRows Γ F i := by
  have h := coeff_tangentTaylorPolynomial 2 (fun v => Γ (F,v)) hΓ
    (nullGraphExponent i 0) (nullGraphExponent i 1) (physicalRowOrder i)
  rw [rowExponent_expand] at h
  exact h.symm

def wideOutputChange {k D : ℕ} (hD : 6≤D) (r : Fin 4 ↪ MonomialIndex k)
    (j : GraphRows false D ↪ MonomialIndex k) (P : SeedPolynomial) :
    CoefficientSpace k →L[ℝ] CoefficientSpace k :=
  (reorderOutput r ((widePhysicalGraphRows D hD).trans j)).toContinuousLinearMap.comp
    (changeGraphOutput j (wideGraphRowMatrix P))

theorem wideOutputChange_abs_det {k D : ℕ} (hD : 6≤D) (r : Fin 4 ↪ MonomialIndex k)
    (j : GraphRows false D ↪ MonomialIndex k) (P : SeedPolynomial) :
    |(wideOutputChange hD r j P).det| = 1 := by
  change |LinearMap.det ((reorderOutput r ((widePhysicalGraphRows D hD).trans j)).toLinearEquiv.toLinearMap.comp
    (changeGraphOutput j (wideGraphRowMatrix P)).toLinearMap)| = 1
  rw [LinearMap.det_comp, abs_mul]
  change |(reorderOutput r ((widePhysicalGraphRows D hD).trans j)).toContinuousLinearMap.det| *
    |(changeGraphOutput j (wideGraphRowMatrix P)).det| = 1
  rw [reorderOutput_abs_det, changeGraphOutput_det, wideGraphRowMatrix_det, abs_one,one_mul]

theorem wideOutputChange_restore {k D : ℕ} (hD : 6≤D) (r : Fin 4 ↪ MonomialIndex k)
    (j : GraphRows false D ↪ MonomialIndex k) (P : SeedPolynomial) (hP : coeff 0 P = 0)
    (Γ : CoefficientSpace k × Tangent → ℝ) (F : CoefficientSpace k) (Y : CoefficientSpace k)
    (hΓ : ContDiffAt ℝ (2*D : ℕ) (fun v => Γ (F,v)) 0)
    (hY : ∀ a, Y (j a) = graphTaylorReadout ((fun v => Γ (F,v)) ∘ shearCoordinates P) a) :
    (splitCoefficients r (wideOutputChange hD r j P Y)).2 = fourGraphRows Γ F := by
  funext i
  let s := (widePhysicalGraphRows D hD).trans j
  change (splitCoefficients r (reorderOutput r s (changeGraphOutput j (wideGraphRowMatrix P) Y))).2 i = _
  rw [reorderOutput_readNormal]
  change (changeGraphOutput j (wideGraphRowMatrix P) Y) (j (widePhysicalGraphRow D hD i)) = _
  rw [changeGraphOutput_readGraph j,show (fun a => Y (j a)) = _ from funext hY]
  have hread := congrFun (wideGraphRowMatrix_actual hD P hP (fun v => Γ (F,v)) hΓ)
    (widePhysicalGraphRow D hD i)
  rw [if_pos (widePhysicalGraphRow_restored hD i)] at hread
  rw [hread]
  exact widePhysicalGraphRow_value hD Γ F i (hΓ.of_le (by exact_mod_cast (show 2 ≤ 2*D by omega)))

theorem fixedOutput_fiber_le {A B C : Type*} (f : A → B) (L : B → C)
    (hL : Function.Injective L) (U : Set A) (N : ℕ)
    (hN : ∀ y, (U ∩ f ⁻¹' {y}).encard ≤ N) :
    ∀ z, (U ∩ (L ∘ f) ⁻¹' {z}).encard ≤ N := by
  intro z
  let S := U ∩ (L ∘ f) ⁻¹' {z}
  rcases S.eq_empty_or_nonempty with hs | ⟨a,ha⟩
  · change S.encard ≤ N
    simp [hs]
  refine (Set.encard_le_encard (t := U ∩ f ⁻¹' {f a}) ?_).trans (hN (f a))
  intro b hb
  exact ⟨hb.1,hL (hb.2.trans ha.2.symm)⟩

/-- Instantiation of the previously verified point-factor inputs for one
fixed wide seed. The raw atlas is supplied with its full I2294 estimate,
its actual graph row correspondence, and the uniform full-fiber count. -/
def wideRestoredPointFactor {k m D : ℕ} {hm : 2≤m} {hk : m+1≤k} (hD : 6≤D)
    (X : CoefficientPointSheet k m .null hm hk)
    (U : Set (FreeCoordinates (rowIndex .null hm hk))) (V : Set (CoefficientSpace k))
    (raw : CoefficientSpace k → CoefficientSpace k)
    (j : GraphRows false D ↪ MonomialIndex k)
    (P : SeedPolynomial) (hP : coeff 0 P = 0)
    (Γ : CoefficientSpace k × Tangent → ℝ)
    (B : Set (FreeCoordinates (rowIndex .null hm hk)))
    (δ η : ℝ) (N : ℕ) (hδ : 0 < δ) (hη : 0 < η)
    (hUmeas : MeasurableSet U) (hBmeas : MeasurableSet B)
    (hU : ∀ p ∈ X.S, p.1.1 ∈ U)
    (hImage : nullSlicedOutput hm hk
      (splitCoefficients (rowIndex .null hm hk) ∘ wideOutputChange hD (rowIndex .null hm hk) j P ∘ raw) '' U ⊆ B)
    (hV : ∀ u ∈ U, zeroNormal (rowIndex .null hm hk) u ∈ V)
    (hSmooth : ∀ u ∈ U, ContDiffAt ℝ 1 raw (zeroNormal (rowIndex .null hm hk) u))
    (hΓ : ∀ u ∈ U, ContDiffAt ℝ (2*D+1 : ℕ) Γ (zeroNormal (rowIndex .null hm hk) u,0))
    (hRows : ∀ F a, raw F (j a) = graphTaylorReadout ((fun v => Γ (F,v)) ∘ shearCoordinates P) a)
    (hΓ0 : ∀ u ∈ U, Γ (zeroNormal (rowIndex .null hm hk) u,0) = 0)
    (hRoot : ∀ u ∈ U, ∀ᶠ p in 𝓝 (zeroNormal (rowIndex .null hm hk) u,0),
      originalNormalPhase p.1 (m-1) ![Γ p,p.2 0,p.2 1] = 0)
    (hκ : ∀ u ∈ U, η ≤ |originalNormalPhase (zeroNormal (rowIndex .null hm hk) u) m 0|)
    (hDet : ∀ u ∈ U, δ ≤ |(fderiv ℝ raw (zeroNormal (rowIndex .null hm hk) u)).det|)
    (hFiber : ∀ y, (V ∩ raw ⁻¹' {y}).encard ≤ N) :
    PointFactorInputs k m .null hm hk := by
  let r := rowIndex .null hm hk
  let L := wideOutputChange hD r j P
  let T := splitCoefficients r ∘ L ∘ raw
  have hL := wideOutputChange_abs_det hD r j P
  have hL' : L.det ≠ 0 := fun h => by
    change |L.det| = 1 at hL
    rw [h,abs_zero] at hL
    exact zero_ne_one hL
  let LEquiv := L.toContinuousLinearEquivOfDetNeZero hL'
  refine pointFactorOfRestoredGraph X U V T Γ B δ η N hδ hη hUmeas hBmeas hU hImage hV
    ?_ ?_ ?_ hΓ0 hRoot hκ ?_ ?_
  · intro u hu
    exact (splitCoefficients r).contDiff.contDiffAt.comp _ (L.contDiff.contDiffAt.comp _ (hSmooth u hu))
  · intro u hu
    have hNear : ∀ᶠ F in 𝓝 (zeroNormal r u), ContDiffAt ℝ (2*D+1 : ℕ) Γ (F,0) :=
      (continuousAt_id.prodMk continuousAt_const) ((hΓ u hu).eventually (ENat.natCast_ne_coe_top (2*D+1)))
    filter_upwards [hNear] with F hF
    have hs : ContDiffAt ℝ (2*D : ℕ) (fun v => Γ (F,v)) 0 :=
      (hF.of_le (by exact_mod_cast (Nat.le_succ (2*D)))).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)
    exact wideOutputChange_restore hD r j P hP Γ F (raw F) hs (hRows F)
  · intro u hu
    exact (hΓ u hu).of_le (by exact_mod_cast (show 3 ≤ 2*D+1 by omega))
  · intro u hu
    have hAbs := split_output_abs_det r L hL raw u ((hSmooth u hu).differentiableAt le_rfl)
    exact (hDet u hu).trans_eq hAbs.symm
  · exact fixedOutput_fiber_le raw (splitCoefficients r ∘ L)
      ((splitCoefficients r).injective.comp LEquiv.injective) V N hFiber

end PaperI.NullSlice
