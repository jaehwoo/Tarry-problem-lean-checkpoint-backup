import FOrdered

/-! II1578–1590. More precise per-scale charges before passing to
the common large box. B bounds the chart-dependent losses. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (OrderedBox orderedRadius ordered_net orderedCost)
namespace PaperII.NFChart
variable {H U v r B : ℝ}

/-- The actual ordered original-coordinate net for the three extra samples.
With X = H U its widths are H, U, H U, U/H, U. Taking X = H v or X = r U
instead produces the two ordered boxes of I1582. -/
theorem four_samples {X : ℝ} (hH : 1 ≤ H) (hB : 1 ≤ B) (hX : U ≤ B*X) (hU : H ≤ B*U)
    (levels : Fin 3 → ℝ) :
    ∃ (N : ℕ) (net : Fin 3 → Finset Gp),
      (N : ℝ) ≤ orderedCost B * (X^3*U/H^2) ∧
      (∀ i, (net i).card ≤ N) ∧ (∀ i, ∀ g ∈ net i, g 5 = levels i) ∧
      ∀ l : Gp, ‖l‖ ≤ B → ∀ h : Tuple 3, ‖h 0‖ ≤ B →
        (∀ i, ∃ x y, OrderedBox X U H B (levels i) x ∧ ‖y‖ ≤ B ∧
          h i.succ = originalUpperAffineComp (originalUpperAffineComp l x) y) →
        Rounded net (orderedRadius B) h :=
  ordered_net hH hB hX hU levels

theorem mixed_charge (h : 0 < H) (_hb : 0 < B) (hu : 0 < U) (hh : U ≤ B*H^2) :
    (H*U)^3*U/H^2 = H*U^4 ∧ (H^585)⁻¹*(H^5)^3 = (H^570)⁻¹ ∧
    (H^585)⁻¹*(H*U^4)^3 = (H^582)⁻¹*U^12 ∧ (H^582)⁻¹*U^12 ≤ B^12/H^558 := by
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · calc
      _ ≤ (H^582)⁻¹*(B*H^2)^12 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hu.le hh _) (by positivity)
      _ = _ := by field_simp; ring

theorem ordered_charge (h : 0 < H) (hb : 0 < B) (hu : 0 < U) (hv : 0 < v)
    (hh : H ≤ B*v) (hl : v ≤ B*U) (hm : U ≤ B*H^2) :
    (H*v)^3*U/H^2 ≤ B*(H*v^2*U^2) ∧
    (H^388*v^341)⁻¹*(H^5)^3 ≤ B^341/H^714 ∧
    (H^388*v^341)⁻¹*(H*v^2*U^2)^3 = U^6/(H^385*v^335) ∧
    U^6/(H^385*v^335) ≤ B^341/H^708 := by
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ = H*v^2*U*v := by field_simp; ring
      _ ≤ H*v^2*U*(B*U) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring
  · calc
      _ = H^341/(H^714*v^341) := by field_simp; ring
      _ ≤ (B*v)^341/(H^714*v^341) := by gcongr
      _ = _ := by field_simp; ring
  · field_simp
    ring
  · calc
      _ = U^6*H^335/(H^720*v^335) := by field_simp; ring
      _ ≤ (B*H^2)^6*(B*v)^335/(H^720*v^335) := by gcongr
      _ = _ := by field_simp; ring

theorem cubic_charge (h : 0 < H) (hb : 0 < B) (hu : 0 < U) (hr : 0 < r)
    (hru : H^2 ≤ B*(r*U)) (hl : H ≤ B*U) :
    (r*U)^3*U/H^2 = r^3*U^4/H^2 ∧
    (r^341*U^490/H^70)⁻¹*(r^3*U^4/H^2)^3 = H^64/(r^332*U^478) ∧
    H^64/(r^332*U^478) ≤ B^332/(H^600*U^146) ∧ B^332/(H^600*U^146) ≤ B^478/H^746 := by
  refine ⟨by ring,?_,?_,?_⟩
  · field_simp
    ring
  · calc
      _ = (H^2)^332/(H^600*r^332*U^478) := by field_simp; ring
      _ ≤ (B*(r*U))^332/(H^600*r^332*U^478) := by gcongr
      _ = _ := by field_simp; ring
  · calc
      _ = B^332*H^146/(H^746*U^146) := by field_simp; ring
      _ ≤ B^332*(B*U)^146/(H^746*U^146) := by gcongr
      _ = _ := by field_simp; ring

#print axioms four_samples
#print axioms mixed_charge
#print axioms ordered_charge
#print axioms cubic_charge
end PaperII.NFChart
