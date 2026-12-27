import YSBridge

/-! II1037. Physical linear and shift samples of the actual propagator
after signed diagonal conjugation satisfy the full matrix criterion. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span ScaledSlot)
open PaperII.FChart (firstRate)
namespace PaperII.YChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 4} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 4} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

open PaperI.SamplingScaling PaperII.AChart

theorem physical_close {a X Y Z η ε : ℝ} {m : Model} (hm : Kind m a)
    (hv : ∀ (p : Row) (s : ℝ), s ∈ Icc 0 4 →
      ‖normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ ε*‖p‖)
    (τ : Fin m.m → ℝ) (hτ : ∀ i, τ i ∈ Icc 0 4)
    (hη : ∀ i, |τ i-i.val| ≤ η) :
    let g := fun i p => swPath A j h x f ψ δ p (τ i)
    FullClose m (ε+8*η)
      (fun i => conjugateLinear (invScale X Y Z) (physicalLinear (g i)))
      (fun i => conjugateShift (invScale X Y Z) (physicalShift (g i))) := by
  intro g
  have hn : 0 ≤ ε := by
    have ht := (norm_nonneg _).trans (hv (basisRow 0) 0 ⟨le_rfl,by norm_num⟩)
    exact nonneg_of_mul_nonneg_left ht (norm_pos_iff.mpr (by
      intro hz
      have he := congrFun hz 0
      simp [basisRow] at he))
  have ha : a = 0 ∨ a = 1 := hm.imp And.right And.right
  have hs (i : Fin m.m) : (i.val:ℝ) ∈ Icc (0:ℝ) 4 := by
    have h4 : m.m = 4 := by rcases hm with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
    exact ⟨by positivity,by exact_mod_cast (le_trans (Nat.le_of_lt i.isLt) h4.le)⟩
  have he (i : Fin m.m) (l : Fin 3) (k : Fin 4) :
      |normalized A j h x f ψ δ X Y Z (basisRow l) (τ i) k -
        model a i.val (basisRow l) k| ≤ ε+8*η := by
    refine (abs_sub_le _ (model a (τ i) (basisRow l) k) _).trans
      (add_le_add ?_ (sample_time ha (hτ i) (hs i) (hη i) l k))
    exact (component _ k).trans ((hv _ _ (hτ i)).trans
      ((mul_le_mul_of_nonneg_left (basis_bound l) hn).trans_eq (mul_one ε)))
  have w (i : Fin m.m) (l : Fin 3) := matrix_identity
    (A:=A) (j:=j) (h:=h) (x:=x) (f:=f) (ψ:=ψ) (δ:=δ) X Y Z (τ i) l
  constructor
  · intro i l k
    have hv' := he i l k.castSucc
    rw [(w i l).1 k,(model_entries hm i l).1 k] at hv'
    exact hv'
  · intro i l
    have hv' := he i l 3
    rw [(w i l).2,(model_entries hm i l).2] at hv'
    exact hv'

#print axioms physical_close
end PaperII.YChart.Swap

