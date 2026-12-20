import ThinPhysical
import ThinLaunch
import ThinGaussInput

/-! I906–918, I1200–1217, I1268–1275, I3018–3035. Isolate the
geometric requirement on real-null sheets. It contains no counting
or volume assertion and no original coefficient pivot hypotheses. -/
noncomputable section
namespace PaperI.Incidence
open SurfaceAssembly CommonNullAssignment BoundedCharacteristic OriginalNets GaussVolume GaussNull
open scoped Classical

variable {k B N a e b D C L W M defect : ℕ} {ν : Type}
    {NF : ν → NullChartFormat k} {hQE : PublishedRealSemialgebraicity}

def NullAtlas (B N e b D C : ℕ) (NF : ν → NullChartFormat k)
    (hQE : PublishedRealSemialgebraicity) (defect : ℕ) : Prop :=
  ∀ (d ℓ : Fin 3 → ℝ) (labels : Finset ℕ) (P Λ : ℝ) (fixed : ℕ → Gp),
    BinDomain d ℓ labels P Λ fixed →
    ∃ (R : ∀ i, PhysicalFiber (NullScalarParameters k (NF i).σ))
      (X : ∀ i, NullChartInput ((NF i).atFiber hQE (R i)) ℕ P fixed)
      (params : ∀ i, CoefficientSpace k → (NF i).parameters),
      (∀ i, d 0/4 ≤ (X i).d₁ ∧ (X i).Λ ≤ Λ ∧ (X i).δ ≤ (P^defect)⁻¹ ∧
        ∀ F, (params i F) ∘ Sum.inl = F) ∧
      ∀ H j, ∀ w : ChartWitness e b D C B N P (normalizedState ℓ H (fixed (j : ↥labels).val)),
        |originalGaussR w.actual.graph 0| < chartPivotBound (P^b) ((P^e)⁻¹) →
        NullChartAt w.actual.graph 0 (P^b) ((P^e)⁻¹) →
        ∃ i, C ≤ (NF i).windowPow ∧ (X i).sheet (params i H) ∧
          j.val ∈ ((X i).rq.model (X i).localScale.P_ge (X i).core).active (params i H)

theorem split_inputs (hp : PublishedSemialgebraicHardtTriviality)
    (hx : ∀ {P : ℝ} {S : AugmentedState k}, 2 ≤ P → AugmentedTranslationStopped P S →
      AxisData B N P S → Nonempty (ChartWitness e b D C B N P S))
    (hg : CanLaunch k B e b D C L W M) (hc : C ≤ L) {A : ℕ}
    (ha : L+1 ≤ A) (hd : defect+1 ≤ A) (hN : M+A ≤ N)
    (hn : NullAtlas B N e b D C NF hQE defect) :
    BinInputs B N a NF (fun m : GaussNormalOrder k => binFormat m L A W) hQE defect := by
  intro d ℓ labels P Λ fixed X _
  obtain ⟨R,Y,params,hr,hs⟩ := hn d ℓ labels P Λ fixed X
  let Z := fun m : GaussNormalOrder k => (X.gaussSetup m W ha).input hQE hp X.base
  refine ⟨R,Y,params,Z,hr,fun i => ⟨le_rfl,le_rfl,pivot_defect (L:=L) X.base hd⟩,?_⟩
  intro H j hj
  obtain ⟨w⟩ := hx X.base hj.1 hj.2.2
  rcases w.split with g|n
  · let m : GaussNormalOrder k := ⟨w.root.m,Finset.mem_Icc.mpr ⟨w.root.lower,w.root.upper⟩⟩
    exact Or.inr ⟨m,hg hN X H j w g.1 ha,X.gauss_point (W:=W) m ha w hc g.1⟩
  · obtain ⟨i,hc',hy,hi⟩ := hs H j w n.1 n.2
    exact Or.inl ⟨i,hy,w.null_point (Y i) H j.val rfl X.base hc',hi⟩

#print axioms NullAtlas
#print axioms split_inputs
end PaperI.Incidence
