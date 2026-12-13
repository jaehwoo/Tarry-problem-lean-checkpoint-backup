import PaperILean.OriginalWideRibbonRowBounds
import PaperILean.OriginalWideRibbonOutputBox
import PaperILean.OriginalWideRibbonTagPointInputs

/-! The actual restored coefficient output lies in the native widths from the
common sampled seed. The four discarded rows play no role in this bound. -/

noncomputable section
namespace PaperI.WideRibbon
open Set Filter Preparation NullSlice MvPolynomial
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotientInterfaces StrongAtlasFixedQuotient
open ParentLift DerivativeAtlasClosure DifferentiationCoefficientChange
open DerivativeAtlasLayerIndex (degree_split tangentExponent)
open scoped Topology Matrix

structure SampledWideWidths {k : ℕ} (D : ℕ) (F : CoefficientSpace k) (c : Tangent → ℝ)
    (P : SeedPolynomial) (w H K : ℝ) : Prop where
  scalar : ∀ n, 1≤n → n≤k → ∀ i j, i+j≤2*k → j≤k →
    |mixedJet ((graphRestriction F c n ∘ tangentOfPlane) ∘
      shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P)) i j 0| * (w^i*H^j) ≤ K
  parent : ∀ i j, i+j≤2*k → j≤k →
    |mixedJet ((graphRestriction F c 0 ∘ tangentOfPlane) ∘
      shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P)) i j 0| * (w^i*H^j) ≤
      K*w*(if i=0 then H else 1)
  curvature : ∀ i j, i+j≤2*k → j≤k →
    |mixedJet (horizontalJet (c ∘ tangentOfPlane) 2 ∘
      shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P)) i j 0| * (w^i*H^j) ≤ K
  restored : ∀ i j, i≤1 → i+j≤2*D → |spatialTaylorCoeff i j c| ≤ K

theorem graphRestriction_contDiffAt {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    {c : Tangent → ℝ} {N : WithTop ℕ∞} (hc : ContDiffAt ℝ N c 0) :
    ContDiffAt ℝ N (graphRestriction F c n) 0 := by
  unfold graphRestriction
  apply ContDiffAt.comp 0 (originalNormalPhase_contDiff F n N).contDiffAt
  apply contDiffAt_pi.mpr
  intro a
  fin_cases a
  · simpa only [Matrix.cons_val_zero] using hc
  · simpa only [Matrix.cons_val_one] using ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2 => ℝ) 0).contDiff.contDiffAt)
  · simpa only [Matrix.cons_val_two] using ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2 => ℝ) 1).contDiff.contDiffAt)

private theorem sampled_shear_smooth {P : SeedPolynomial} (hP : coeff 0 P=0)
    {f : Tangent → ℝ} {N : WithTop ℕ∞} (hf : ContDiffAt ℝ N f 0) :
    ContDiffAt ℝ N (f ∘ shearCoordinates P) 0 := by
  exact (show ContDiffAt ℝ N f (shearCoordinates P 0) by rwa [shearCoordinates_center P hP]).comp 0
    (shearCoordinates_contDiff P N).contDiffAt

private theorem selected_normal_order {D : ℕ} (a : SelectedRow false D) (hD : 6≤D) :
    a.val.1≤D := by
  have ha := a.property
  unfold selectedRow at ha
  rcases ha with ⟨ha,_⟩ | ⟨ha,_⟩ | ⟨ha,_⟩ | ⟨_,ha,_⟩ <;> omega

private theorem lower_orders {k r : ℕ} (a : HIndex k r) :
    a.val 0≤k ∧ a.val 1+a.val 2≤k := by
  have h := a.property.2.2
  rw [degree_split,Fin.sum_univ_two] at h
  change a.val 0 + (a.val 1+a.val 2) ≤ k at h
  omega

private theorem wide_graph_row_bound {k D : ℕ} (hD : 6≤D) (hDk : D≤k)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (P : SeedPolynomial) (hP : coeff 0 P=0)
    {w H K : ℝ} (hw : 0<w) (hH : 0<H) (hK : 0≤K)
    (hc : ContDiffAt ℝ (2*k:ℕ) c 0)
    (hW : SampledWideWidths D F c P w H K) (a : GraphRows false D) :
    |if restoreWideGraphRow a then graphTaylorReadout c a
      else graphTaylorReadout (c ∘ shearCoordinates P) a| ≤
      K*graphNativeWidth w H a.val.val.2.1 a.val.val.2.2 := by
  have ht := selectedRow_tangent_order_le D hD false a.val
  have hj := (ordinary_selected_vertical_order a.val).trans hDk
  have htot : a.val.val.2.1+a.val.val.2.2≤2*k := by omega
  have hrel : graphIndex a 0 = a.val.val.2.1 := (rowExponent_coordinates _ _).1
  by_cases h : a.val.val.2.1≤1
  · have he : restoreWideGraphRow a = true := by
      unfold restoreWideGraphRow
      exact decide_eq_true (by rwa [hrel])
    rw [if_pos he,graphNativeWidth,if_pos h,mul_one]
    exact hW.restored _ _ h ht
  · have he : restoreWideGraphRow a ≠ true := by
      unfold restoreWideGraphRow
      intro hh
      exact h (hrel ▸ of_decide_eq_true hh)
    rw [if_neg he]
    exact original_curved_graph_width (by omega)
      (sampled_shear_smooth hP (hc.of_le (by exact_mod_cast htot))) hw hH hK
      (hW.curvature _ _ (by omega) hj)

private theorem wide_scalar_row_bound {k D : ℕ}
    (F : CoefficientSpace k) (c : Tangent → ℝ) (P : SeedPolynomial) (hP : coeff 0 P=0)
    {w H K : ℝ} (hw : 0<w) (hH : 0<H) (hK : 0≤K)
    (hc : ContDiffAt ℝ (2*k:ℕ) c 0)
    (hW : SampledWideWidths D F c P w H K) {n i j : ℕ} (hn : n≤k)
    (ht : i+j≤2*k) (hj : j≤k) :
    |spatialTaylorCoeff i j (graphRestriction F c n ∘ shearCoordinates P)| ≤
      K*(if n=0 then parentNativeWidth w H i j else boundedNativeWidth w H i j) := by
  have hLoc : ContDiffAt ℝ (i+j:ℕ) c 0 := hc.of_le (by exact_mod_cast ht)
  have hs := sampled_shear_smooth hP (graphRestriction_contDiffAt F n hLoc)
  by_cases hn0 : n=0
  · subst n
    simp only [if_pos rfl]
    exact actual_parent_native_width i j hs hw hH hK (hW.parent i j ht hj)
  · rw [if_neg hn0]
    exact actual_bounded_native_width i j hs hw hH hK (hW.scalar n (by omega) hn i j ht hj)

private theorem graph_readout_germ {D : ℕ} {c₁ c₂ : Tangent → ℝ}
    {P : SeedPolynomial} (hP : coeff 0 P=0) (h : c₁ =ᶠ[𝓝 (0:Tangent)] c₂)
    (a : GraphRows false D) :
    graphTaylorReadout (c₁ ∘ shearCoordinates P) a = graphTaylorReadout (c₂ ∘ shearCoordinates P) a := by
  unfold graphTaylorReadout
  apply spatialTaylorCoeff_eq_of_germ
  exact h.comp_tendsto (((shearCoordinates_contDiff P 0).continuous.continuousAt :
    ContinuousAt (shearCoordinates P) 0).tendsto.trans (by rw [shearCoordinates_center P hP]))

private theorem restored_graph_readout {k D : ℕ} (hD : 6≤D)
    (j : GraphRows false D ↪ MonomialIndex k) (P : SeedPolynomial) (hP : coeff 0 P=0)
    (c : Tangent → ℝ) (hc : ContDiffAt ℝ (2*D:ℕ) c 0) (Y : CoefficientSpace k)
    (hY : ∀ a, Y (j a)=graphTaylorReadout (c ∘ shearCoordinates P) a)
    (a : GraphRows false D) :
    changeGraphOutput j (wideGraphRowMatrix P) Y (j a) =
      if restoreWideGraphRow a then graphTaylorReadout c a
      else graphTaylorReadout (c ∘ shearCoordinates P) a := by
  rw [changeGraphOutput_readGraph,show (fun a => Y (j a))=graphTaylorReadout (c ∘ shearCoordinates P)
    from funext hY]
  exact congrFun (wideGraphRowMatrix_actual hD P hP c hc) a

theorem base_native_output_widths {k : ℕ} (hD : 6≤k)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (P : SeedPolynomial) (hP : coeff 0 P=0)
    {w H K : ℝ} (hw : 0<w) (hH : 0<H) (hK : 0≤K)
    (hc : ContDiffAt ℝ (2*k:ℕ) c 0)
    (hRoot : (fun v => centeredGraphRoot k (coefficientsInDegree k F,v)) =ᶠ[𝓝 (0:Tangent)] c)
    (hW : SampledWideWidths k F c P w H K)
    (q : MonomialIndex k) :
    let raw := baseAtlas k hD false (shearCoordinates P) (centeredGraphRoot k)
    |changeGraphOutput (baseWideGraphSlots k hD) (wideGraphRowMatrix P) (raw F) q| ≤
      K*baseWideRowWidth k hD w H q := by
  classical
  dsimp only
  let j := baseWideGraphSlots k hD
  let raw := baseAtlas k hD false (shearCoordinates P) (centeredGraphRoot k)
  by_cases hq : q∈range j
  · obtain ⟨a,rfl⟩ := hq
    rw [baseWideRowWidth_at_graph]
    rw [restored_graph_readout hD j P hP c hc (raw F) (fun b =>
      (baseAtlas_graph_slots hD P F b).trans (graph_readout_germ hP hRoot b)) a]
    exact wide_graph_row_bound hD le_rfl F c P hP hw hH hK hc hW a
  let a := baseWideRows k hD q
  have ha : (baseWideRows k hD).symm a=q := Equiv.symm_apply_apply _ _
  have hn : a.val.val.1≠1 := by
    intro hn
    let g : GraphRows false k := ⟨a.val,hn⟩
    have he : j g=(baseWideRows k hD).symm a := by
      unfold j baseWideGraphSlots baseWideRows
      rfl
    exact hq ⟨g,he.trans ha⟩
  have hread : changeGraphOutput j (wideGraphRowMatrix P) (raw F) q = raw F q :=
    changeGraphOutput_readScalar j (wideGraphRowMatrix P) (raw F) ⟨q,hq⟩
  change |changeGraphOutput j (wideGraphRowMatrix P) (raw F) q| ≤ _ 
  rw [hread,← ha,baseWideRowWidth_at_selected]
  dsimp only [raw]
  rw [base_wide_readout hD F c (shearCoordinates P)
    (shearCoordinates_contDiff P 0).continuous.continuousAt (shearCoordinates_center P hP) hRoot a hn]
  unfold baseSelectedRowWidth
  simp only [hn,if_false]
  exact wide_scalar_row_bound F c P hP hw hH hK hc hW (selected_normal_order a.val hD)
    (selectedRow_tangent_order_le k hD false a.val) (ordinary_selected_vertical_order a.val)


theorem lifted_native_output_widths {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (P : SeedPolynomial) (hP : coeff 0 P=0)
    {w H K : ℝ} (hw : 0<w) (hH : 0<H) (hK : 0≤K)
    (hc : ContDiffAt ℝ (2*k:ℕ) c 0)
    (hRoot : (fun v => (centeredGraphRoot (k-r) ∘ liftedParentParameters k r hr hrk) (F,v)) =ᶠ[𝓝 (0:Tangent)] c)
    (hW : SampledWideWidths (k-r) F c P w H K)
    (q : MonomialIndex k) :
    let Γ := centeredGraphRoot (k-r)
    let ψ := shearCoordinates P
    let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD false ψ Γ) (Γ ∘ graphParameters k r hrk) ψ
    |changeGraphOutput (liftedWideGraphSlots k r hr hrk hD) (wideGraphRowMatrix P) (raw F) q| ≤
      K*liftedWideRowWidth k r hr hrk hD w H q := by
  classical
  dsimp only
  let D := k-r
  let Γ := centeredGraphRoot D
  let ψ := shearCoordinates P
  let j := liftedWideGraphSlots k r hr hrk hD
  let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD false ψ Γ) (Γ ∘ graphParameters k r hrk) ψ
  let e := liftedWideRows k r hr hrk hD
  have hDk : D≤k := Nat.sub_le _ _
  have hψ0 : ψ 0=0 := shearCoordinates_center P hP
  have hψ : ContinuousAt ψ 0 := (shearCoordinates_contDiff P 0).continuous.continuousAt
  have he (a : GraphRows false D) : j a = e.symm (.inl a.val) := by
    unfold j e liftedWideGraphSlots liftedWideRows
    simp [Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply]
  by_cases hq : q∈range j
  · obtain ⟨a,rfl⟩ := hq
    rw [liftedWideRowWidth_at_graph]
    have hc' : ContDiffAt ℝ (2*D:ℕ) c 0 := hc.of_le (by exact_mod_cast Nat.mul_le_mul_left 2 hDk)
    rw [restored_graph_readout hD j P hP c hc' (raw F) (fun b =>
      (liftedAtlas_graph_slots hr hrk hD P F b).trans (graph_readout_germ hP hRoot b)) a]
    exact wide_graph_row_bound hD hDk F c P hP hw hH hK hc hW a
  have hread : changeGraphOutput j (wideGraphRowMatrix P) (raw F) q = raw F q :=
    changeGraphOutput_readScalar j (wideGraphRowMatrix P) (raw F) ⟨q,hq⟩
  change |changeGraphOutput j (wideGraphRowMatrix P) (raw F) q| ≤ _
  rw [hread]
  generalize ha : e q = a
  have ha' : e.symm a=q := by rw [← ha,Equiv.symm_apply_apply]
  cases a with
  | inl a =>
      have hn : a.val.1≠1 := fun h => hq ⟨⟨a,h⟩,(he ⟨a,h⟩).trans ha'⟩
      rw [← ha',liftedWideRowWidth_at_selected]
      dsimp only [raw,e,Γ,D]
      rw [lifted_wide_readout hr hrk hD F c ψ hψ hψ0 hRoot a hn]
      have hd := selected_normal_order a hD
      have hnr : 1≤r+a.val.1 := by omega
      have hnk : r+a.val.1≤k := by omega
      have ht := selectedRow_tangent_order_le D hD false a
      have hj := (ordinary_selected_vertical_order a).trans hDk
      unfold liftedSelectedRowWidth
      simp only [hn,if_false]
      simpa only [if_neg (by omega : r+a.val.1≠0)] using
        (wide_scalar_row_bound F c P hP hw hH hK hc hW hnk (by omega : a.val.2.1+a.val.2.2≤2*k) hj)
  | inr a =>
      rw [← ha',liftedWideRowWidth_at_lower]
      dsimp only [raw,e,Γ,D]
      rw [lifted_wide_lower_readout hr hrk hD F ψ a]
      have hn := (lower_orders a).1
      have ht := (lower_orders a).2
      let c' := fun v => (Γ ∘ liftedParentParameters k r hr hrk) (F,v)
      have hE0 : tangentExponent a 0 = a.val 1 := rfl
      have hE1 : tangentExponent a 1 = a.val 2 := rfl
      have hc' : ContDiffAt ℝ (2*k:ℕ) c' 0 := hc.congr_of_eventuallyEq hRoot
      have hLoc : ContDiffAt ℝ (tangentExponent a 0+tangentExponent a 1:ℕ) c' 0 :=
        hc'.of_le (by rw [hE0,hE1]; exact_mod_cast (show a.val 1+a.val 2≤2*k by omega))
      rw [jetCoeff_eq_spatialTaylorCoeff _ (sampled_shear_smooth hP
        (graphRestriction_contDiffAt F (a.val 0) hLoc)),hE0,hE1]
      have hG : graphRestriction F c' (a.val 0) ∘ ψ =ᶠ[𝓝 (0:Tangent)]
          graphRestriction F c (a.val 0) ∘ ψ := by
        have hT : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hψ0] using hψ.tendsto
        filter_upwards [hRoot.comp_tendsto hT] with v hv
        simp only [Function.comp_apply,graphRestriction]
        exact congrArg (fun x : ℝ => originalNormalPhase F (a.val 0) ![x,ψ v 0,ψ v 1]) hv
      rw [spatialTaylorCoeff_eq_of_germ _ _ hG]
      exact wide_scalar_row_bound F c P hP hw hH hK hc hW hn (by omega) (by omega)

end PaperI.WideRibbon
