import FBody
import FResidual

/-! II875–888. Select the actual corrected slot on the original RQ
image before the spacing, number of nodes and determinant test are chosen. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.DChart (representative_pullback at_zero)
namespace PaperII.FChart

def grid (c : Model) (f : ℝ → Gp) (s : ℝ) : Tuple (c.m-1) :=
  Fin.cases 0 (fun i => f (s*((i.val:ℝ)+1)))

theorem original_nodes {Z : CoefficientSpace 4} {f : ℝ → Gp} {K H σ s : ℝ}
    (h : FTrace K H Z σ f) (c : Model) (hs : 0 < s) (hroom : s*4 ≤ H/2) :
    Window K Z (grid c f s) ∧ (grid c f s 0 = 0) ∧
      ∀ i : Fin (c.m-1), grid c f s i.succ 5 = σ*s*((i.val:ℝ)+1) := by
  have ht (i : Fin (c.m-1)) : s*((i.val:ℝ)+1) ∈ Set.Icc 0 (H/2) := by
    have hm : c.m ≤ 5 := by cases c <;> decide
    have hi : (i.val:ℝ)+1 ≤ 4 := by exact_mod_cast (show i.val+1 ≤ 4 by omega)
    exact ⟨by positivity,(mul_le_mul_of_nonneg_left hi hs.le).trans hroom⟩
  refine ⟨?_,rfl,?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · change ∀ α, |originalUpperCoefficientPullback Z 0 α| ≤ 2*K
      rw [at_zero]
      exact h.fixed
    · exact fun j => h.window _ (ht j)
  · intro i
    rw [mul_assoc]
    exact h.level _ (ht i)

theorem original_f_trace {κ ρ : Type} {P δ : ℝ} {T : Parameters 4} {r a : ℕ}
    {F : Charts T r a P δ} (A : Universal F (P^a)) (q : κ → ρ)
    (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp) (S : Set (CoefficientSpace 4))
    (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e m : ℕ)
    (hP : 2 ≤ P) {Z : CoefficientSpace 4} (hz : Z ∈ chartPart A q ℓ g S sub j e .Tz) :
    ∃ Y ∈ S, sub Y j ∧ FollowLabel.representative (ℓ (q j)) (g j) Y = Z ∧
      ∃ (b : Five 4) (l : (F b).Labels), b.1 = .Tz ∧
        input (FollowLabel.diagonalState (ℓ (q j)) Y) (g j) ∈ A.receive ⟨.inr b,l⟩ ∧
        GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e ∧
        ∃ σ f, FTrace (P^T.grid) ((2:ℝ)^e) Z σ f ∧
          OnSlot (F b) l (augmentedStateCoordinates 4 (FollowLabel.diagonalState (ℓ (q j)) Y))
            (g j) e m σ f ∧ ‖f 0‖ ≤ (2*P^T.grid)⁻¹ ∧
          ∀ (c : Model) (s : ℝ), 0 < s → s*4 ≤ ((2:ℝ)^e)/2 →
            Window (P^T.grid) Z (grid c f s) ∧ grid c f s 0 = 0 ∧
            ∀ i : Fin (c.m-1), grid c f s i.succ 5 = σ*s*((i.val:ℝ)+1) := by
  obtain ⟨Y,⟨hy,⟨hsub,b,hb,hx'⟩,⟨_,t,l⟩,⟨_,hx⟩,he⟩,rfl⟩ := hz
  have hm := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  have hK : 1 ≤ P^T.grid := one_le_pow₀ (by linarith)
  have hi : b.1.index = 5 := by rw [hb]; rfl
  obtain ⟨σ,f,ht,hs,_,_,hn⟩ := selected_f_slot A (FollowLabel.diagonalState (ℓ (q j)) Y)
    (g j) b l e m hK hi hx he
  rw [representative_pullback] at ht
  exact ⟨Y,hy,hsub,rfl,b,l,hb,hx,he,σ,f,ht,hs,hn,fun c _ => original_nodes ht c⟩

#print axioms original_nodes
#print axioms original_f_trace
end PaperII.FChart
