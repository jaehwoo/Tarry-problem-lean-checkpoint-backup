import PaperILean.VerticalRibbonRowBounds
import PaperILean.VerticalRibbonNativeDeterminant

noncomputable section
namespace PaperI.VerticalRibbon

open MvPolynomial Matrix Filter Set NullSlice WideRibbon ParentLift
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open DerivativeAtlasClosure (parentAtlas)
open DerivativeAtlasLayerIndex (degree_split tangentExponent)
open DifferentiationCoefficientChange (HIndex)
open scoped Topology

private theorem selected_normal_order {w : Bool} {D : ℕ} (a : SelectedRow w D) (hD : 6≤D) :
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

private theorem selected_ordinary_longitudinal_order {D : ℕ} (a : SelectedRow false D) :
    a.val.2.1≤D := by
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

theorem vertical_selected_longitudinal_order {w : Bool} {D k : ℕ} (hD : 6≤D) (hDk : D≤k)
    (a : SelectedRow w D) : a.val.2.1 ≤ (if w then 2*D else k) := by
  cases w
  · exact (selected_ordinary_longitudinal_order a).trans hDk
  · have h := selectedRow_tangent_order_le D hD true a
    simp only [if_true]
    omega

theorem base_vertical_native_intervals {k : ℕ} {w : Bool} (hD : 6≤k)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (P : SeedPolynomial) (hP : coeff 0 P=0)
    (A : Matrix (GraphRows w k) (GraphRows w k) ℝ) (L W e K : ℝ)
    (hψ : ContinuousAt (verticalCoordinates P) 0) (hψ0 : verticalCoordinates P 0=0)
    (hRoot : (fun v => centeredGraphRoot k (coefficientsInDegree k F,v)) =ᶠ[𝓝 (0:Tangent)] c)
    (hScalar : ∀ n i j, n≤k → i+j≤2*k → i≤(if w then 2*k else k) →
      |spatialTaylorCoeff i j (graphRestriction F c n ∘ verticalCoordinates P)| ≤
        K*(if n=0 then parentVerticalWidth L W i j else boundedVerticalWidth L W i j))
    (hGraph : ∀ a : GraphRows w k,
      |(A *ᵥ graphTaylorReadout (c ∘ verticalCoordinates P)) a|≤
        K*graphVerticalWidth w k L W e a.val.val.2.1 a.val.val.2.2) :
    let raw := baseAtlas k hD w (verticalCoordinates P) (centeredGraphRoot k)
    ∀ q, |changeGraphOutput (baseVerticalGraphSlots w k hD) A (raw F) q| ≤
      K*baseVerticalRowWidth w k hD L W e q := by
  classical
  dsimp only
  let j := baseVerticalGraphSlots w k hD
  let raw := baseAtlas k hD w (verticalCoordinates P) (centeredGraphRoot k)
  intro q
  by_cases hq : q∈range j
  · obtain ⟨a,rfl⟩ := hq
    rw [baseVerticalRowWidth_at_graph,changeGraphOutput_readGraph]
    have hRead (b : GraphRows w k) :
        raw F (j b)=graphTaylorReadout (c ∘ verticalCoordinates P) b :=
      (baseAtlas_vertical_graph_slots hD w (verticalCoordinates P) F b).trans
        (vertical_graph_readout_germ hP hRoot b)
    rw [funext hRead]
    exact hGraph a
  let a := baseVerticalRows w k hD q
  have ha : (baseVerticalRows w k hD).symm a=q := Equiv.symm_apply_apply _ _
  have hn : a.val.val.1≠1 := by
    intro hn
    let g : GraphRows w k := ⟨a.val,hn⟩
    have he : j g=(baseVerticalRows w k hD).symm a := by
      unfold j baseVerticalGraphSlots baseVerticalRows
      rfl
    exact hq ⟨g,he.trans ha⟩
  have hread : changeGraphOutput j A (raw F) q = raw F q :=
    changeGraphOutput_readScalar j A (raw F) ⟨q,hq⟩
  change |changeGraphOutput j A (raw F) q| ≤ _
  rw [hread,← ha]
  dsimp only [raw]
  rw [base_vertical_readout hD w F c (verticalCoordinates P) hψ hψ0 hRoot a hn]
  unfold baseVerticalRowWidth
  rw [Equiv.apply_symm_apply]
  change _ ≤ K*(if a.val.val.1=0 then _ else if a.val.val.1=1 then _ else _)
  simp only [if_neg hn]
  exact hScalar _ _ _ (selected_normal_order a.val hD) (selectedRow_tangent_order_le k hD w a.val)
    (vertical_selected_longitudinal_order hD le_rfl a.val)

theorem lifted_vertical_native_intervals {k r : ℕ} {w : Bool} (hr : 1≤r) (hrk : r≤k)
    (hD : 6≤k-r) (hJ : k≤2*(k-r)) (F : CoefficientSpace k) (c : Tangent → ℝ)
    (P : SeedPolynomial) (hP : coeff 0 P=0)
    (A : Matrix (GraphRows w (k-r)) (GraphRows w (k-r)) ℝ) (L W e K : ℝ)
    (hψ : ContDiffAt ℝ (2*k : ℕ) (verticalCoordinates P) 0) (hψ0 : verticalCoordinates P 0=0)
    (hc : ContDiffAt ℝ (2*k : ℕ) c 0)
    (hRoot : (fun v => (centeredGraphRoot (k-r) ∘ liftedParentParameters k r hr hrk) (F,v)) =ᶠ[𝓝 (0:Tangent)] c)
    (hScalar : ∀ n i j, n≤k → i+j≤2*k → i≤(if w then 2*(k-r) else k) →
      |spatialTaylorCoeff i j (graphRestriction F c n ∘ verticalCoordinates P)| ≤
        K*(if n=0 then parentVerticalWidth L W i j else boundedVerticalWidth L W i j))
    (hGraph : ∀ a : GraphRows w (k-r),
      |(A *ᵥ graphTaylorReadout (c ∘ verticalCoordinates P)) a|≤
        K*graphVerticalWidth w (k-r) L W e a.val.val.2.1 a.val.val.2.2) :
    let Γ := centeredGraphRoot (k-r)
    let ψ := verticalCoordinates P
    let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD w ψ Γ) (Γ ∘ graphParameters k r hrk) ψ
    ∀ q, |changeGraphOutput (liftedVerticalGraphSlots w k r hr hrk hD) A (raw F) q| ≤
      K*liftedVerticalRowWidth w k r hr hrk hD L W e q := by
  classical
  dsimp only
  let D := k-r
  let Γ := centeredGraphRoot D
  let ψ := verticalCoordinates P
  let j := liftedVerticalGraphSlots w k r hr hrk hD
  let raw := parentAtlas k r hr (derivativeAtlas k r hrk hD w ψ Γ) (Γ ∘ graphParameters k r hrk) ψ
  let rows := liftedVerticalRows w k r hr hrk hD
  have hDk : D≤k := Nat.sub_le _ _
  have he (a : GraphRows w D) : j a = rows.symm (.inl a.val) := by
    unfold j rows liftedVerticalGraphSlots liftedVerticalRows
    simp [Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply]
  intro q
  by_cases hq : q∈range j
  · obtain ⟨a,rfl⟩ := hq
    rw [liftedVerticalRowWidth_at_graph,changeGraphOutput_readGraph]
    have hRead (b : GraphRows w D) : raw F (j b) = graphTaylorReadout (c ∘ ψ) b :=
      (liftedAtlas_vertical_graph_slots hr hrk hD w ψ F b).trans
        (vertical_graph_readout_germ hP hRoot b)
    rw [funext hRead]
    exact hGraph a
  have hread : changeGraphOutput j A (raw F) q = raw F q :=
    changeGraphOutput_readScalar j A (raw F) ⟨q,hq⟩
  change |changeGraphOutput j A (raw F) q| ≤ _
  rw [hread]
  generalize ha : rows q = a
  have ha' : rows.symm a=q := by rw [← ha,Equiv.symm_apply_apply]
  cases a with
  | inl a =>
      have hn : a.val.1≠1 := fun h => hq ⟨⟨a,h⟩,(he ⟨a,h⟩).trans ha'⟩
      rw [← ha']
      dsimp only [raw,rows,Γ,D]
      rw [lifted_vertical_readout hr hrk hD w F c ψ hψ.continuousAt hψ0 hRoot a hn]
      unfold liftedVerticalRowWidth
      rw [Equiv.apply_symm_apply]
      change _ ≤ K*(if a.val.1=1 then _ else _)
      simp only [if_neg hn]
      have hd := selected_normal_order a hD
      have ht := selectedRow_tangent_order_le D hD w a
      simpa only [if_neg (by omega : r+a.val.1≠0)] using
        (hScalar (r+a.val.1) _ _ (by omega) (by omega) (vertical_selected_longitudinal_order hD hDk a))
  | inr a =>
      rw [← ha']
      dsimp only [raw,rows,Γ,D]
      rw [lifted_vertical_lower_readout hr hrk hD w F ψ a]
      have hn := (lower_orders a).1
      have ht := (lower_orders a).2
      let c' := fun v => (Γ ∘ liftedParentParameters k r hr hrk) (F,v)
      have hE0 : tangentExponent a 0 = a.val 1 := rfl
      have hE1 : tangentExponent a 1 = a.val 2 := rfl
      have hc' : ContDiffAt ℝ (2*k:ℕ) c' 0 := hc.congr_of_eventuallyEq hRoot
      have hOrd : tangentExponent a 0+tangentExponent a 1≤2*k := by rw [hE0,hE1]; omega
      have hn' : ContDiffAt ℝ (tangentExponent a 0+tangentExponent a 1:ℕ)
          (graphRestriction F c' (a.val 0) ∘ ψ) 0 := by
        apply ContDiffAt.comp 0 _ (hψ.of_le (by exact_mod_cast hOrd))
        rw [hψ0]
        exact graphRestriction_contDiffAt F _ (hc'.of_le (by exact_mod_cast hOrd))
      rw [jetCoeff_eq_spatialTaylorCoeff _ hn',hE0,hE1]
      have hG : graphRestriction F c' (a.val 0) ∘ ψ =ᶠ[𝓝 (0:Tangent)]
          graphRestriction F c (a.val 0) ∘ ψ := by
        have hT : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hψ0] using hψ.continuousAt.tendsto
        filter_upwards [hRoot.comp_tendsto hT] with v hv
        simp only [Function.comp_apply,graphRestriction]
        exact congrArg (fun x : ℝ => originalNormalPhase F (a.val 0) ![x,ψ v 0,ψ v 1]) hv
      rw [spatialTaylorCoeff_eq_of_germ _ _ hG]
      unfold liftedVerticalRowWidth
      rw [Equiv.apply_symm_apply]
      have haOrder : a.val 1≤(if w then 2*(k-r) else k) := by
        cases w <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
      exact hScalar _ _ _ hn (by omega) haOrder

end PaperI.VerticalRibbon
