import PaperILean.Nov18CollarRaw
import PaperILean.Nov18CollarBoxes
import PaperILean.OriginalWideRibbonNativeBoxRows
import PaperILean.Nov18CollarTransport

noncomputable section
namespace PaperI.CollarScalar
open CollarVolume CollarNet WideRibbon StrongAtlas StrongAtlasActualConstantColumn NullSlice
open StrongAtlasFixedInjectivity StrongAtlasFixedQuotientInterfaces StrongAtlasFixedQuotient
open ParentLift DerivativeAtlasClosure DifferentiationCoefficientChange
open DerivativeAtlasLayerIndex (degree_split tangentExponent)
open Set Filter
open scoped Topology

def ScalarTaylorBounds {k : ℕ} (J : CoefficientSpace k) (G : Tangent → ℝ) (T : Seed)
    (L A : ℝ) : Prop := ∀ n≤k, ∀ i j, i≤k → i+j≤2*k →
    |spatialTaylorCoeff i j (graphRestriction J G n ∘ tangentMap T)| ≤
      A*(if n=0 then parentWidth L i j else scalarWidth L i j)

private theorem selected_normal {D : ℕ} (a : SelectedRow false D) (hD : 6≤D) :
    a.val.1≤D := by
  have ha := a.property
  unfold selectedRow at ha
  rcases ha with ⟨ha,_⟩ | ⟨ha,_⟩ | ⟨ha,_⟩ | ⟨_,ha,_⟩ <;> omega

theorem selected_long_order {D : ℕ} (a : SelectedRow false D) : a.val.2.1 ≤ D := by
  have ha := a.property
  unfold selectedRow indexBound graphBound at ha
  simp only [Bool.false_eq_true,if_false] at ha
  rcases ha with ⟨_,ha⟩ | ⟨_,ha⟩ | ⟨_,ha⟩ | ⟨_,_,ha⟩
  · exact ha.1
  · exact ha.1.trans (Nat.sub_le _ _)
  · rcases ha with ha | ha | ha
    · exact ha.1.trans (Nat.sub_le _ _)
    · omega
    · omega
  · exact ha.1.trans (Nat.sub_le _ _)

private theorem lower_orders {k r : ℕ} (a : HIndex k r) :
    a.val 0≤k ∧ a.val 1+a.val 2≤k := by
  have h := a.property.2.2
  rw [degree_split,Fin.sum_univ_two] at h
  change a.val 0 + (a.val 1+a.val 2) ≤ k at h
  omega

theorem base_scalar_native {k : ℕ} (hD : 6≤k) (J : CoefficientSpace k) (G : Tangent → ℝ)
    {T : Seed} (hT : T.Smooth (2*k)) (hT0 : T.Centered) {L A : ℝ}
    (hRoot : (fun v => centeredGraphRoot k (coefficientsInDegree k J,v)) =ᶠ[𝓝 (0:Tangent)] G)
    (hW : ScalarTaylorBounds J G T L A) (q : MonomialIndex k) (hq : q∉range (baseWideGraphSlots k hD)) :
    |baseRaw k hD T J q| ≤ A*baseCollarRowWidth k hD L q := by
  let a := baseWideRows k hD q
  have ha : (baseWideRows k hD).symm a=q := Equiv.symm_apply_apply _ _
  have hn : a.val.val.1≠1 := by
    intro hn
    let g : GraphRows false k := ⟨a.val,hn⟩
    exact hq ⟨g,(show baseWideGraphSlots k hD g=(baseWideRows k hD).symm a from rfl).trans ha⟩
  rw [← ha,baseRaw,base_wide_readout hD J G (tangentMap T)
    (tangentMap_smooth hT).continuousAt (tangentMap_center hT0) hRoot a hn]
  simp only [baseCollarRowWidth,Equiv.apply_symm_apply,selectedWidth,hn,if_false]
  simpa using hW _ (selected_normal a.val hD) _ _ (selected_long_order a.val)
    (selectedRow_tangent_order_le k hD false a.val)

theorem lifted_scalar_native {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (J : CoefficientSpace k) (G : Tangent → ℝ) (hG : ContDiffAt ℝ (2*k:ℕ) G 0)
    {T : Seed} (hT : T.Smooth (2*k)) (hT0 : T.Centered) {L A : ℝ}
    (hRoot : (fun v => (centeredGraphRoot (k-r) ∘ liftedParentParameters k r hr hrk) (J,v))
      =ᶠ[𝓝 (0:Tangent)] G)
    (hW : ScalarTaylorBounds J G T L A) (q : MonomialIndex k)
    (hq : q∉range (liftedWideGraphSlots k r hr hrk hD)) :
    |liftedRaw k r hr hrk hD T J q| ≤ A*liftedCollarRowWidth k r hr hrk hD L q := by
  let e := liftedWideRows k r hr hrk hD
  have hDk : k-r≤k := Nat.sub_le _ _
  have hψ0 := tangentMap_center hT0
  have hψ := (tangentMap_smooth hT).continuousAt
  have he (a : GraphRows false (k-r)) : liftedWideGraphSlots k r hr hrk hD a = e.symm (.inl a.val) := by
    unfold e liftedWideGraphSlots liftedWideRows
    simp [Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply]
  generalize hh : e q = a
  have ha' : e.symm a=q := by rw [← hh,Equiv.symm_apply_apply]
  cases a with
  | inl a =>
    have hn : a.val.1≠1 := fun h => hq ⟨⟨a,h⟩,(he ⟨a,h⟩).trans ha'⟩
    have hW' := hW (r+a.val.1) (by have := selected_normal a hD; omega) _ _
      ((selected_long_order a).trans hDk)
      ((selectedRow_tangent_order_le (k-r) hD false a).trans (Nat.mul_le_mul_left 2 hDk))
    rw [←ha',liftedRaw,lifted_wide_readout hr hrk hD J G (tangentMap T) hψ hψ0 hRoot a hn]
    simpa [liftedCollarRowWidth,e,selectedWidth,hn,show r≠0 by omega] using hW'
  | inr a =>
    rw [←ha',liftedRaw,lifted_wide_lower_readout hr hrk hD J (tangentMap T) a]
    obtain ⟨hn,ht⟩ := lower_orders a
    let G' := fun v => (centeredGraphRoot (k-r) ∘ liftedParentParameters k r hr hrk) (J,v)
    have hE0 : tangentExponent a 0 = a.val 1 := rfl
    have hE1 : tangentExponent a 1 = a.val 2 := rfl
    have hLoc : ContDiffAt ℝ (tangentExponent a 0+tangentExponent a 1:ℕ) G' 0 :=
      (hG.congr_of_eventuallyEq hRoot).of_le (by rw [hE0,hE1]; exact_mod_cast (show a.val 1+a.val 2≤2*k by omega))
    have hs := graphRestriction_contDiffAt J (a.val 0) hLoc
    have hs' : ContDiffAt ℝ (tangentExponent a 0+tangentExponent a 1:ℕ)
        (graphRestriction J G' (a.val 0) ∘ tangentMap T) 0 :=
      (show ContDiffAt ℝ _ _ (tangentMap T 0) by rwa [hψ0]).comp 0
        ((tangentMap_smooth hT).of_le (by rw [hE0,hE1]; exact_mod_cast (show a.val 1+a.val 2≤2*k by omega)))
    rw [jetCoeff_eq_spatialTaylorCoeff _ hs',hE0,hE1]
    have hEq : (graphRestriction J G' (a.val 0) ∘ tangentMap T) =ᶠ[𝓝 (0:Tangent)]
        (graphRestriction J G (a.val 0) ∘ tangentMap T) := by
      filter_upwards [hRoot.comp_tendsto (hψ.tendsto.trans (by rw [hψ0]))] with v hv
      exact congrArg (fun x : ℝ => originalNormalPhase J (a.val 0) ![x,tangentMap T v 0,tangentMap T v 1]) hv
    rw [spatialTaylorCoeff_eq_of_germ _ _ hEq]
    simpa [liftedCollarRowWidth,e,lowerWidth] using hW _ hn (a.val 1) (a.val 2) (by omega) (by omega)

end PaperI.CollarScalar
