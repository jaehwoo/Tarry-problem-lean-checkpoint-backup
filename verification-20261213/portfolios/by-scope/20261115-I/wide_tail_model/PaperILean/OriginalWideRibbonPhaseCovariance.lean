import PaperILean.OriginalUpperNormalPullback
import PaperILean.StrongAtlasActualJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The literal ribbon viewed in its normalized original endpoint frame.
Positive normal restrictions are unchanged, and only the parent constant
is lost. The seed derivative of order one is the relative slope. -/

noncomputable section
namespace PaperI.WideRibbon
open scoped Matrix

def centeredSeed (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) (t : ℝ) : ℝ :=
  Γ (g 5+t)-Γ (g 5)-g 3*t

theorem centeredSeed_at_zero (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) : centeredSeed Γ g 0=0 := by
  simp [centeredSeed]

theorem centeredSeed_first (Γ : ℝ → ℝ) (g : Fin 6 → ℝ)
    (hΓ : DifferentiableAt ℝ Γ (g 5)) :
    deriv (centeredSeed Γ g) 0=deriv Γ (g 5)-g 3 := by
  have hAt : HasDerivAt Γ (deriv Γ (g 5)) (g 5+(0:ℝ)) := by
    simpa only [add_zero] using hΓ.hasDerivAt
  have h := (hAt.comp 0 ((hasDerivAt_id (0:ℝ)).const_add (g 5)))
  have h' : HasDerivAt (fun t : ℝ => Γ (g 5+t)) (deriv Γ (g 5)) 0 := by
    simpa only [add_zero,Function.comp_def,id_eq,one_mul,mul_one] using h
  exact ((h'.sub_const (Γ (g 5))).sub ((hasDerivAt_id (0:ℝ)).const_mul (g 3))).deriv.trans
    (by simp)

def normalizedRibbonCoordinates (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) (v : (Fin 2 → ℝ)) : (Fin 2 → ℝ) :=
  ![v 0+centeredSeed Γ g (v 1),v 1]

def physicalRibbonCoordinates (Γ : ℝ → ℝ) (ξ τ : ℝ) (v : (Fin 2 → ℝ)) : (Fin 2 → ℝ) :=
  ![ξ+v 0+Γ (τ+v 1),τ+v 1]

theorem physicalRibbonCoordinates_normalized (Γ : ℝ → ℝ) (g : Fin 6 → ℝ)
    {ξ τ : ℝ} (hy : g 4=ξ+Γ τ) (hz : g 5=τ) (v : (Fin 2 → ℝ)) :
    originalGaussGraphBaseChange g (normalizedRibbonCoordinates Γ g v) =
      physicalRibbonCoordinates Γ ξ τ v := by
  funext i
  fin_cases i <;>
    simp only [originalGaussGraphBaseChange,normalizedRibbonCoordinates,physicalRibbonCoordinates,
      centeredSeed,Matrix.cons_val_zero,Matrix.cons_val_one,hy,hz] <;> ring

def graphRestriction {k : ℕ} (F : CoefficientSpace k) (c : (Fin 2 → ℝ) → ℝ)
    (n : ℕ) (v : (Fin 2 → ℝ)) : ℝ :=
  originalNormalPhase F n ![c v,v 0,v 1]

def graphValue {k : ℕ} (F : CoefficientSpace k) (c : (Fin 2 → ℝ) → ℝ) (v : (Fin 2 → ℝ)) : ℝ :=
  phase F ![c v,v 0,v 1]

theorem normalizedRibbonGraphRestriction {k : ℕ} (F : CoefficientSpace k) (c : (Fin 2 → ℝ) → ℝ)
    (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) {ξ τ : ℝ} (hy : g 4=ξ+Γ τ) (hz : g 5=τ)
    {n : ℕ} (hn : 1≤n) :
    graphRestriction (originalUpperCoefficientPullback F g) (originalGaussGraphPullback g c) n ∘
        normalizedRibbonCoordinates Γ g =
      graphRestriction F c n ∘ physicalRibbonCoordinates Γ ξ τ := by
  funext v
  simp only [Function.comp_apply,graphRestriction]
  rw [originalUpperCoefficientPullback_graph_root F g n hn,
    physicalRibbonCoordinates_normalized Γ g hy hz]

theorem normalizedRibbonGraphValue {k : ℕ} (F : CoefficientSpace k) (c : (Fin 2 → ℝ) → ℝ)
    (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) {ξ τ : ℝ} (hy : g 4=ξ+Γ τ) (hz : g 5=τ)
    (hx : g 2=c ![g 4,g 5]) :
    graphValue (originalUpperCoefficientPullback F g) (originalGaussGraphPullback g c) ∘
        normalizedRibbonCoordinates Γ g =
      fun v => graphValue F c (physicalRibbonCoordinates Γ ξ τ v) -
        graphValue F c (physicalRibbonCoordinates Γ ξ τ 0) := by
  funext v
  simp only [Function.comp_apply,graphValue]
  rw [originalUpperCoefficientPullback_phase,originalGaussGraphPullback_point,
    physicalRibbonCoordinates_normalized Γ g hy hz]
  congr 1
  have hpt : physicalRibbonCoordinates Γ ξ τ 0 = ![g 4,g 5] := by
    funext i
    fin_cases i <;> simp [physicalRibbonCoordinates,hy,hz]
  rw [hpt,Matrix.cons_val_zero,Matrix.cons_val_one,← hx]
  simp

end PaperI.WideRibbon
