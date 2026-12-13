import PaperILean.StrongAtlasFiniteJetCoordinates
import PaperILean.OriginalWideRibbonAxisReadout
import PaperILean.VerticalRibbonNativeSlots
import PaperILean.NullSliceParentGraphWidths

noncomputable section
namespace PaperI.CollarGraph

open MvPolynomial Matrix StrongAtlas
open StrongAtlasActualConstantColumn (spatialTaylorCoeff)
open NullSlice BinaryExternalJetTransport DerivativeAtlasLayerIndex
open scoped Matrix Topology BigOperators

private theorem degree_sum (e : Fin 2 →₀ ℕ) : e.degree = ∑ i, e i := by
  change e.sum (fun _ a => a) = _
  exact Finsupp.sum_fintype _ _ (fun _ => rfl)

private def exponentEquiv (n : ℕ) : FullIndex n ≃ TangentExponent n :=
  (fullNaturalIndexEquiv n).trans
    { toFun := fun a => ⟨Finsupp.equivFunOnFinite.symm a.val, by rw [degree_sum]; exact a.property⟩
      invFun := fun a => ⟨a.val,by rw [← degree_sum]; exact a.property⟩
      left_inv := fun a => Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply _)
      right_inv := fun a => Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply _) }

private theorem exponentEquiv_val {n : ℕ} (a : FullIndex n) :
    (exponentEquiv n a).val = fullExponent a := (fullNaturalIndexEquiv_exponent a).symm

theorem fullExponent_order {n : ℕ} (a : FullIndex n) :
    fullExponent a 0 + fullExponent a 1 ≤ n := by
  have h := (exponentEquiv n a).property
  rwa [exponentEquiv_val,degree_sum,Fin.sum_univ_two] at h

private theorem fullExponent_length {n : ℕ} (a : FullIndex n) :
    (BinaryExternalJetTransport.coordinateDerivativeOrder (fullExponent a)).length ≤ n := by
  simpa [BinaryExternalJetTransport.coordinateDerivativeOrder, Nat.add_comm] using fullExponent_order a

def spatialJet (n : ℕ) (f : Tangent → ℝ) (a : FullIndex n) : ℝ :=
  spatialTaylorCoeff (fullExponent a 0) (fullExponent a 1) f

private theorem spatialJet_eq_jetCoeff {n : ℕ} {f : Tangent → ℝ}
    (hf : ContDiffAt ℝ n f 0) (a : FullIndex n) :
    spatialJet n f a = jetCoeff (fullExponent a) f :=
  (WideRibbon.jetCoeff_eq_spatialTaylorCoeff _ (hf.of_le (by exact_mod_cast fullExponent_order a))).symm

private theorem taylor_expansion (n : ℕ) (f : Tangent → ℝ) (hf : ContDiffAt ℝ n f 0) :
    tangentTaylorPolynomial n f =
      ∑ a : FullIndex n, monomial (fullExponent a) (spatialJet n f a) := by
  classical
  conv_lhs => rw [tangentTaylorPolynomial_eq_tangentJetPolynomial]
  unfold tangentJetPolynomial
  rw [← (exponentEquiv n).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  simp only [exponentEquiv_val]
  congr 1
  change coeff _ _ = spatialTaylorCoeff _ _ _
  conv_lhs => rw [← rowExponent_expand (fullExponent a)]
  exact coeff_tangentTaylorPolynomial n f hf _ _ (fullExponent_order a)

/-- Finite pullback of the actual Taylor coefficients of an arbitrary smooth graph.
The columns include both the constant graph coordinate and all first-order terms. -/
theorem spatialJet_comp {n : ℕ} {f : Tangent → ℝ} {ψ : Tangent → Tangent}
    (hf : ContDiffAt ℝ n f 0) (hψ : ContDiffAt ℝ n ψ 0) (h0 : ψ 0 = 0) :
    spatialJet n (f ∘ ψ) = fullJetMatrix n ψ *ᵥ spatialJet n f := by
  classical
  let p := tangentTaylorPolynomial n f
  let g : Tangent → ℝ := fun v => eval v p
  let b := fun (j : FullIndex n) (v : Tangent) => eval (ψ v) (monomial (fullExponent j) 1)
  have hg : ContDiff ℝ n g := BinaryExternalJetTransport.contDiff_evalPolynomial p _
  have hfs : ContDiffAt ℝ n f (ψ 0) := by rwa [h0]
  have he (e : FullIndex n) :
      jetCoeff (fullExponent e) (f ∘ ψ) = jetCoeff (fullExponent e) (g ∘ ψ) := by
    let d := (BinaryExternalJetTransport.coordinateDerivativeOrder (fullExponent e)).length
    have hd : d ≤ n := fullExponent_length e
    have hle : (d : WithTop ℕ∞) ≤ n := by exact_mod_cast hd
    have ht : iteratedFDeriv ℝ d (f ∘ ψ) 0 = iteratedFDeriv ℝ d (g ∘ ψ) 0 := by
      rw [iteratedFDeriv_comp_of_contDiffAt 0 (hfs.of_le hle) (hψ.of_le hle),
        iteratedFDeriv_comp_of_contDiffAt 0 (hg.contDiffAt.of_le hle) (hψ.of_le hle),h0]
      exact taylorComp_congr_to_order _ _ _ _ _
        (fun j hj => (tangentTaylorPolynomial_derivative n f hf j (hj.trans hd)).symm) (fun _ _ => rfl)
    unfold jetCoeff
    rw [ht]
  have heval : g ∘ ψ = fun v => ∑ j : FullIndex n, spatialJet n f j * b j v := by
    funext v
    change eval (ψ v) (tangentTaylorPolynomial n f) = _
    rw [taylor_expansion n f hf,eval_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [b,eval_monomial,one_mul]
  funext e
  have hle : ((BinaryExternalJetTransport.coordinateDerivativeOrder (fullExponent e)).length : WithTop ℕ∞) ≤ n := by
    exact_mod_cast fullExponent_length e
  have hb (j : FullIndex n) : ContDiffAt ℝ (BinaryExternalJetTransport.coordinateDerivativeOrder (fullExponent e)).length (b j) 0 :=
    (BinaryExternalJetTransport.contDiff_evalPolynomial _ _).contDiffAt.comp 0 (hψ.of_le hle)
  rw [spatialJet_eq_jetCoeff (hfs.comp 0 hψ),he,heval,jetCoeff_sum _ Finset.univ (fun j v => spatialJet n f j * b j v) (fun j _ => by simpa only [smul_eq_mul] using (hb j).const_smul (spatialJet n f j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [jetCoeff_smul _ _ _ (hb j),mul_comm]
  rfl

/-- The complete degree-two block occurs among the actual graph readouts. -/
def quadraticSlots {D : ℕ} (hD : 6≤D) (w : Bool) : FullIndex 2 ↪ GraphRows w D where
  toFun a := ⟨⟨(1,fullExponent a 0,fullExponent a 1),Or.inr (Or.inr (Or.inl ⟨rfl,
    graphBound_of_total hD w ((fullExponent_order a).trans (by omega))⟩))⟩,rfl⟩
  inj' a b hab := by
    apply (exponentEquiv 2).injective
    apply Subtype.ext
    simp only [exponentEquiv_val]
    have h := congrArg graphIndex hab
    change StrongAtlasFixedInjectivity.rowExponent (fullExponent a 0) (fullExponent a 1) =
      StrongAtlasFixedInjectivity.rowExponent (fullExponent b 0) (fullExponent b 1) at h
    rwa [rowExponent_expand,rowExponent_expand] at h

def restoreQuadratic {I : Type} [Fintype I] {D : ℕ} (hD : 6≤D) (w : Bool)
    (j : GraphRows w D ↪ I) (ψ : Tangent → Tangent) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  changeGraphOutput ((quadraticSlots hD w).trans j) (fullJetMatrix 2 ψ)⁻¹

theorem restoreQuadratic_det {I : Type} [Fintype I] {D : ℕ} (hD : 6≤D) (w : Bool)
    (j : GraphRows w D ↪ I) {ψ : Tangent → Tangent} (hψ : ContDiffAt ℝ 2 ψ 0) (h0 : ψ 0 = 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : HasFDerivAt ψ (matrixLinear M) 0) :
    (restoreQuadratic hD w j ψ).det * M.det^4 = 1 ↔ M.det ≠ 0 := by
  have he : (fullJetMatrix 2 ψ).det = M.det^4 := actual_full_binary_jet_determinant 2 ψ hψ h0 M hM
  rw [restoreQuadratic,changeGraphOutput_det,← he]
  constructor
  · intro h hz
    rw [he,hz,zero_pow (by decide : (4:ℕ)≠0),mul_zero] at h
    exact zero_ne_one h
  · intro h
    exact Matrix.det_nonsing_inv_mul_det _ (isUnit_iff_ne_zero.mpr (he ▸ pow_ne_zero _ h))

theorem restoreQuadratic_read {I : Type} [Fintype I] {D : ℕ} (hD : 6≤D) (w : Bool)
    (j : GraphRows w D ↪ I) {ψ : Tangent → Tangent} (hψ : ContDiffAt ℝ 2 ψ 0) (h0 : ψ 0 = 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : HasFDerivAt ψ (matrixLinear M) 0) (hdet : M.det ≠ 0)
    (c : Tangent → ℝ) (hc : ContDiffAt ℝ 2 c 0) (Y : I → ℝ)
    (hY : ∀ s, Y (j s) = graphTaylorReadout (c ∘ ψ) s) (a : FullIndex 2) :
    restoreQuadratic hD w j ψ Y (j (quadraticSlots hD w a)) = spatialJet 2 c a := by
  let e := (quadraticSlots hD w).trans j
  have h : (fun i => Y (e i)) = spatialJet 2 (c ∘ ψ) := funext (fun i => hY (quadraticSlots hD w i))
  have he : (fullJetMatrix 2 ψ).det = M.det^4 := actual_full_binary_jet_determinant 2 ψ hψ h0 M hM
  change changeGraphOutput e _ Y (e a) = _
  rw [changeGraphOutput_readGraph,h,spatialJet_comp hc hψ h0,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (he ▸ pow_ne_zero _ hdet)),Matrix.one_mulVec]

theorem restoreQuadratic_other {I : Type} [Fintype I] {D : ℕ} (hD : 6≤D) (w : Bool)
    (j : GraphRows w D ↪ I) (ψ : Tangent → Tangent) (Y : I → ℝ)
    (i : I) (hi : i ∉ Set.range ((quadraticSlots hD w).trans j)) :
    restoreQuadratic hD w j ψ Y i = Y i :=
  changeGraphOutput_readScalar _ _ Y ⟨i,hi⟩


private theorem nullDegree (i : Fin 4) : (nullGraphExponent i).degree ≤ 2 := by
  rw [degree_sum,Fin.sum_univ_two]
  fin_cases i <;> simp [nullGraphExponent,OrderMSlice.Chart.yOrders,OrderMSlice.Chart.zOrders,
    (rowExponent_coordinates _ _).1,(rowExponent_coordinates _ _).2]

def nullQuadraticIndex (i : Fin 4) : FullIndex 2 :=
  (exponentEquiv 2).symm ⟨nullGraphExponent i,nullDegree i⟩

theorem nullQuadraticIndex_exponent (i : Fin 4) : fullExponent (nullQuadraticIndex i) = nullGraphExponent i := by
  rw [← exponentEquiv_val,nullQuadraticIndex,Equiv.apply_symm_apply]

theorem nullQuadraticIndex_slot {D : ℕ} (hD : 6≤D) (i : Fin 4) :
    quadraticSlots hD false (nullQuadraticIndex i) = widePhysicalGraphRow D hD i := by
  apply graphIndex_injective
  rw [widePhysicalGraphRow_exponent]
  change StrongAtlasFixedInjectivity.rowExponent (fullExponent (nullQuadraticIndex i) 0) (fullExponent (nullQuadraticIndex i) 1) = _
  rw [nullQuadraticIndex_exponent,rowExponent_expand]

theorem restoreQuadratic_four {k D : ℕ} (hD : 6≤D) (j : GraphRows false D ↪ MonomialIndex k)
    {ψ : Tangent → Tangent} (hψ : ContDiffAt ℝ 2 ψ 0) (h0 : ψ 0 = 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : HasFDerivAt ψ (matrixLinear M) 0) (hdet : M.det ≠ 0)
    (Γ : CoefficientSpace k × Tangent → ℝ) (F : CoefficientSpace k) (Y : CoefficientSpace k)
    (hΓ : ContDiffAt ℝ 2 (fun v => Γ (F,v)) 0)
    (hY : ∀ s, Y (j s) = graphTaylorReadout ((fun v => Γ (F,v)) ∘ ψ) s) (i : Fin 4) :
    restoreQuadratic hD false j ψ Y (j (widePhysicalGraphRow D hD i)) = fourGraphRows Γ F i := by
  have h := restoreQuadratic_read hD false j hψ h0 M hM hdet _ hΓ Y hY (nullQuadraticIndex i)
  rw [nullQuadraticIndex_slot,spatialJet,nullQuadraticIndex_exponent] at h
  exact h.trans (widePhysicalGraphRow_value hD Γ F i hΓ)

end PaperI.CollarGraph
