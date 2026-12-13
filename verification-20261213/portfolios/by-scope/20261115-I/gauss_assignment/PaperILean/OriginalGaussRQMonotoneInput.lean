import PaperILean.OriginalGaussRQCutSupports
import PaperILean.OriginalGaussOpenCutModel

/-! Exact entrance to the saved monotone tag construction. The two endpoints
are determined by the original directional support, prior to any label. -/
noncomputable section
namespace PaperI
open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def gaussCutAxis (d : Fin 2) (x : Fin 2 → ℝ) : OriginalGaussPlane := fun i => x (if i = d then 0 else 1)

theorem gaussCutAxis_apply (d : Fin 2) (t y : ℝ) : (gaussCutAxis d ![t,y]) d = t := by
  simp [gaussCutAxis]

theorem gaussCutAxis_apply_rev (d : Fin 2) (t y : ℝ) : (gaussCutAxis d ![t,y]) (Fin.rev d) = y := by
  fin_cases d <;> rfl

theorem gaussCutAxis_repack (d : Fin 2) (a : OriginalGaussPlane) :
    gaussCutAxis d ![a d,a (Fin.rev d)] = a := by
  ext i
  fin_cases d <;> fin_cases i <;> rfl

def gaussCutAxisGraph {α : Type} (S : Set ((α ⊕ Fin 2) → ℝ)) (d : Fin 2) : Set ((α ⊕ Fin 2) → ℝ) :=
  {x | Sum.elim (x ∘ Sum.inl) (gaussCutAxis d (x ∘ Sum.inr)) ∈ S}

theorem gauss_cutAxisGraph_definable {α : Type} [Finite α] {S : Set ((α ⊕ Fin 2) → ℝ)}
    (hS : (univ : Set ℝ).Definable Language.ring S) (d : Fin 2) :
    (univ : Set ℝ).Definable Language.ring (gaussCutAxisGraph S d) := by
  let j : α ⊕ Fin 2 → α ⊕ Fin 2 := Sum.elim Sum.inl (fun i => .inr (if i = d then 0 else 1))
  have H (x : (α ⊕ Fin 2) → ℝ) : x ∘ j = Sum.elim (x ∘ Sum.inl) (gaussCutAxis d (x ∘ Sum.inr)) := by
    ext i
    cases i <;> rfl
  simpa only [gaussCutAxisGraph,H] using hS.preimage_comp j

theorem gauss_cut_axis_unique_endpoints {α : Type} (S : Set ((α ⊕ Fin 2) → ℝ))
    (d : Fin 2) (p : α → ℝ) {a b : ℝ} {γ : ℝ → OriginalGaussPlane}
    (hl : ∀ t ∈ Ioo a b, γ t d = t) (hs : projectionFiber S p = γ '' Ioo a b) :
    scalarProjectionFiber (originalGaussLongitudinalProjection S d) p = Ioo a b := by
  rw [originalGauss_cut_model_actual_projection,hs,image_image]
  convert Set.image_id (Ioo a b) using 1
  apply Set.image_congr
  exact hl

theorem gauss_cut_axisData {α : Type} (S : Set ((α ⊕ Fin 2) → ℝ))
    (d : Fin 2) (hS : ∀ p, projectionFiber S p = ∅ ∨ GaussDirectedCutGraph d (projectionFiber S p)) :
    ∀ (p : α → ℝ) (ab : Fin 2 → ℝ), Sum.elim p ab ∈ originalGaussOpenCutModel
      (originalGaussLongitudinalProjection S d) →
      ab 0 ≤ ab 1 ∧ ∃ f : ℝ → ℝ, ContinuousOn f (Ioo (ab 0) (ab 1)) ∧
        ∀ t ∈ Ioo (ab 0) (ab 1), ∀ y, Sum.elim p ![t,y] ∈ gaussCutAxisGraph S d ↔ y = f t := by
  intro p ab hp
  have hlt : ab 0 < ab 1 := hp.1
  have hP : scalarProjectionFiber (originalGaussLongitudinalProjection S d) p = Ioo (ab 0) (ab 1) := hp.2
  rcases hS p with h0 | ⟨a,b,γ,hab,hγ,hl,hS'⟩
  · rw [originalGauss_cut_model_actual_projection,h0,image_empty] at hP
    exact False.elim ((nonempty_Ioo.mpr hlt).ne_empty hP.symm)
  have he : Ioo a b = Ioo (ab 0) (ab 1) := (gauss_cut_axis_unique_endpoints S d p hl hS').symm.trans hP
  rw [he] at hγ hl hS'
  refine ⟨hlt.le,fun t => γ t (Fin.rev d),(continuous_apply _).comp_continuousOn hγ,?_⟩
  intro t ht y
  change gaussCutAxis d ![t,y] ∈ projectionFiber S p ↔ y = γ t (Fin.rev d)
  rw [hS']
  constructor
  · rintro ⟨x,hx,hxy⟩
    have hxt : x = t := by simpa only [hl x hx,gaussCutAxis_apply] using congrFun hxy d
    simpa only [hxt,gaussCutAxis_apply_rev] using (congrFun hxy (Fin.rev d)).symm
  · intro hy
    refine ⟨t,ht,?_⟩
    rw [hy]
    exact (gaussCutAxis_repack d (γ t)).symm.trans (congrArg (fun z => gaussCutAxis d ![z,(γ t) (Fin.rev d)]) (hl t ht))

end PaperI
