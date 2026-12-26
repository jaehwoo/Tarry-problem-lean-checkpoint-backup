import FiberInput

/-! The same order and color index the sheet assertion, the marked
key and the active model. Choose all formats before the defect. -/
noncomputable section
namespace PaperI.Incidence
open FullParentCore FullParentCore.Planar BoundedCharacteristic OriginalNets
open CommonNullAssignment PhysicalFiber ThinSource SurfaceAssembly
open scoped Classical

variable {k B e b D C N t defect : ℕ}

abbrev Channels (T : ∀ j : Orders k, SheetPlan k j.val) :=
  Σ j : Orders k, (T j).Color

def jointFormat (T : ∀ j : Orders k, SheetPlan k j.val)
    (hQE : PublishedRealSemialgebraicity) (a : Orders k → ℕ) (C : ℕ)
    (i : Channels T) : NullChartFormat k :=
  (T i.1).format i.2 hQE (Finset.mem_Icc.mp i.1.property) (a i.1) C

theorem joint_atlas (T : ∀ j : Orders k, SheetPlan k j.val)
    (hQE : PublishedRealSemialgebraicity) (a : Orders k → ℕ)
    (h : ∀ j, (T j).Full e b D B t N)
    (supply : ∀ {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp},
      BinDomain d ℓ labels P Λ fixed → ∀ j (c : (T j).Color),
        (T j).Charted c hQE (Finset.mem_Icc.mp j.property) (a j) C t defect d ℓ labels P Λ fixed) :
    NullAtlas B N e b D C (jointFormat T hQE a C) hQE defect := by
  intro d ℓ labels P Λ fixed X
  let NF := jointFormat T hQE a C
  let R : ∀ i, PhysicalFiber (NullScalarParameters k (NF i).σ) :=
    fun i => (T i.1).regionAt t d ℓ P
  let Z : ∀ i, NullChartInput ((NF i).atFiber hQE (R i)) ℕ P fixed :=
    fun i => Classical.choose (supply X i.1 i.2)
  let params : ∀ i, CoefficientSpace k → (NF i).parameters :=
    fun i => (T i.1).specialize t d ℓ P
  refine ⟨R,Z,params,?_,?_⟩
  · intro i
    obtain ⟨hl,hΛ,hδ⟩ := (Classical.choose_spec (supply X i.1 i.2)).1
    exact ⟨hl,hΛ,hδ,fun _ => rfl⟩
  · intro F i w _ hs
    let j : Orders k := ⟨w.root.m,Finset.mem_Icc.mpr ⟨w.root.lower,w.root.upper⟩⟩
    obtain ⟨c,ha⟩ := (T j).covers_key (h j) X F i w rfl hs
    obtain ⟨hz,hkey⟩ := (Classical.choose_spec (supply X j c)).2 F
    exact ⟨⟨j,c⟩,le_rfl,hz,hkey i.val i.property ha⟩

#print axioms joint_atlas
end PaperI.Incidence
