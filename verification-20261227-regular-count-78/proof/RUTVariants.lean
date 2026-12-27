import FOrdered

/-! II1419, II1451, II1481. More precise per-scale charges before passing to
the common large box. B bounds the chart-dependent losses. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (OrderedBox orderedRadius ordered_net orderedCost)
namespace PaperII.UFChart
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
    (H*U)^3*U/H^2 = H*U^4 ∧ (H^290)⁻¹*(H^5)^3 = (H^275)⁻¹ ∧
    (H^290)⁻¹*(H*U^4)^3 = (H^287)⁻¹*U^12 ∧ (H^287)⁻¹*U^12 ≤ B^12/H^263 := by
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · calc
      _ ≤ (H^287)⁻¹*(B*H^2)^12 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hu.le hh _) (by positivity)
      _ = _ := by field_simp; ring

theorem ordered_charge (h : 0 < H) (hb : 0 < B) (hu : 0 < U) (hv : 0 < v)
    (hh : H ≤ B*v) (hl : v ≤ B*U) (hm : U ≤ B*H^2) :
    (H*v)^3*U/H^2 ≤ B*(H*v^2*U^2) ∧
    (H^249*v^130)⁻¹*(H^5)^3 ≤ B^130/H^364 ∧
    (H^249*v^130)⁻¹*(H*v^2*U^2)^3 = U^6/(H^246*v^124) ∧
    U^6/(H^246*v^124) ≤ B^130/H^358 := by
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ = H*v^2*U*v := by field_simp; ring
      _ ≤ H*v^2*U*(B*U) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring
  · calc
      _ = H^130/(H^364*v^130) := by field_simp; ring
      _ ≤ (B*v)^130/(H^364*v^130) := by gcongr
      _ = _ := by field_simp; ring
  · field_simp
    ring
  · calc
      _ = U^6*H^124/(H^370*v^124) := by field_simp; ring
      _ ≤ (B*H^2)^6*(B*v)^124/(H^370*v^124) := by gcongr
      _ = _ := by field_simp; ring

theorem cubic_charge (h : 0 < H) (hb : 0 < B) (hu : 0 < U) (hr : 0 < r)
    (hru : H^2 ≤ B*(r*U)) (hl : H ≤ B*U) :
    (r*U)^3*U/H^2 = r^3*U^4/H^2 ∧
    (H^44*r^132*U^225)⁻¹*(r^3*U^4/H^2)^3 = (H^50*r^123*U^213)⁻¹ ∧
    (H^50*r^123*U^213)⁻¹ ≤ B^123/(H^296*U^90) ∧ B^123/(H^296*U^90) ≤ B^213/H^386 := by
  refine ⟨by ring,?_,?_,?_⟩
  · field_simp
    ring
  · calc
      _ = (H^2)^123/(H^296*r^123*U^213) := by field_simp; ring
      _ ≤ (B*(r*U))^123/(H^296*r^123*U^213) := by gcongr
      _ = _ := by field_simp; ring
  · calc
      _ = B^123*H^90/(H^386*U^90) := by field_simp; ring
      _ ≤ B^123*(B*U)^90/(H^386*U^90) := by gcongr
      _ = _ := by field_simp; ring

#print axioms four_samples
#print axioms mixed_charge
#print axioms ordered_charge
#print axioms cubic_charge
end PaperII.UFChart
