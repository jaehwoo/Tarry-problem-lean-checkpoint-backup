import RetainResolved
import FiberCoupled

/-! S607–617. The quadratic midpoint together with the first cubic block
belongs to the same enlarged cell. No proximity of different angles is used. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open Retained Matrix

def entry (J : Raw) := planarHigherJetEncode J.2.1 J.2.2

def sym (J : Raw) : Prop :=
  Matrix.IsSymm (J.2.1 : BinaryQuad) ∧ BinaryCubicSymmetric J.2.2

def inside (L K h : ℝ) (k : Label) (J : Raw) : Prop :=
  coordinateL2Norm J.1 ≤ L*K ∧ entry J ∈ planarHigherJetCell3 h k

theorem midpoint_cell {h : ℝ} {k : Label} {J J' : Raw}
    (hu : entry J ∈ planarHigherJetCell3 h k) (hv : entry J' ∈ planarHigherJetCell3 h k) :
    planarHigherJetEncode (midQ J J') J.2.2 ∈ planarHigherJetCell3 h k := by
  intro i
  have h₁ := hu i
  have h₂ := hv i
  fin_cases i <;> simp [entry,planarHigherJetEncode,midQ] at h₁ h₂ ⊢
  all_goals constructor <;> linarith

theorem cell_midpoint {T : Finset Label} {M h A δ τ : ℝ} {k : Label}
    (he : Enlarged T M (1/4) h A) (hk : k ∈ keep T M (1/4) h (δ/τ))
    {J J' : Raw} (hj : sym J) (hj' : sym J')
    (hu : entry J ∈ planarHigherJetCell3 h k) (hv : entry J' ∈ planarHigherJetCell3 h k) :
    midpointStop (1/16) δ τ J J' := by
  have hq : (midQ J J').IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    unfold midQ
    rw [hj.1.apply,hj'.1.apply]
  obtain ⟨_,hf,hs⟩ := he _ _ hk _ _ hq hj.2 (Or.inl (midpoint_cell hu hv))
  exact ⟨fun hd => le_trans (by norm_num) (hf hd), fun hd => le_trans (by norm_num) (hs hd)⟩

#print axioms midpoint_cell
#print axioms cell_midpoint
end PaperI.PlanarPacket.Projected
