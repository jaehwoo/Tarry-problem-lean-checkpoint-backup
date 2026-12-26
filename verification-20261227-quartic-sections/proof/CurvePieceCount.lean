import QuarticSection
import CurvePacking

/-! II5150–5156. Count the exact occupied quartic labels before fixing
an anchor, with the same time interval and correction witnesses as the cutoff. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperII.Anchors PaperII.LowDegrees
namespace PaperII.Quartic

theorem piece_count {κ ρ : Type} [Fintype κ] {P Λ δ : ℝ} {w : ℕ}
    {S : AugmentedState 4} {q : κ → ρ} {x : κ → Gp} {i : ρ} {J : Finset κ} {n : ℤ}
    (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hp : BinPacking q x Finset.univ Λ 24)
    (hq : ∀ j ∈ J, q j = i) (h : Piece P δ w S x J n) :
    (J.card : ℝ) ≤ P^(packingExponent w)*Λ*shell n := by
  obtain ⟨hn,a,b,g,_,hlen,hd,hv,hs,hc,_⟩ := h
  have hH : 1 ≤ shell n := by
    rw [shell, ← Int.toNat_of_nonneg hn, zpow_natCast]
    exact one_le_pow₀ (by norm_num)
  exact regular_packing q x i J hP hΛ hp hq g (deriv g) hH hlen
    (fun t ht => (hd t ht).hasDerivAt) hv hs hc

#print axioms piece_count
end PaperII.Quartic
