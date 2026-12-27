import DDyadic

/-! II801, II870. Uniform convergence for the actual assigned regular d
selection and its subcollections. The incidence and summation conclusions
are on the same family of rules, fixed before any amplitude or weights. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.CurveSection
open scoped Classical ENNReal
namespace PaperII.DChart

theorem quartic_interval {p : ℝ} (hp : 38 < p) (hp' : p < 39) :
    0 < (39-p)/(p-1) ∧ ∀ η : ℝ, 0 < η → η < (39-p)/(p-1) →
      (1+η)*(p-1) < 38 ∧ 0 < 1-η*(p-1) := by
  have h : 0 < p-1 := by linarith
  refine ⟨div_pos (by linarith) h,?_⟩
  intro η _ hη
  have hm := (lt_div_iff₀ h).mp hη
  constructor <;> linarith

theorem regular_d_physical_sum
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p η : ℝ) (hp : 38 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 38) :
    ∃ T : Parameters 4, ∃ l E s : ℕ, ∃ U V : ℝ,
      (∃ Z : ℝ, 0 < Z ∧ ∃ D : MainAssemblyDecember.Family 4 p U V Z,
        physicalIncidence D (middleLoss 4 ((1+η)*(p-1))) → SmoothUniformBound 4 p) ∧
      ∀ {Z : ℝ} (D : MainAssemblyDecember.Family 4 p U V Z), 0 ≤ Z →
        ∃ σ : ℝ, 0 < σ ∧ ∀ (K : Set PhysicalSpace) (hK : IsCompact K),
        ∃ C W B : ℝ, 2 ≤ C ∧ 0 < W ∧ 0 ≤ B ∧
        ∃ e : ∀ R hR, Rule D K hK R hR,
          (∀ R hR, PhysicalAllocation T m r a b v l E s τ β η D K hK C W B R hR (e R hR)) ∧
          Summed D K hK e σ := by
  have hp' : (chi 4 : ℝ)+3 < p := by norm_num [show chi 4 = 35 by decide]; exact hp
  have hq' : (1+η)*(p-1) < surfaceExponent 4 := hq
  obtain ⟨T,l,E,s,U,V,h⟩ :=
    physical_allocation hCAD hCell hQE m r a b v τ β hm hr ha p η hp' hη hq'
  obtain ⟨Z₀,hZ₀,hsrc⟩ := physical_reduction
  refine ⟨T,l,E,s,U,V,⟨Z₀,hZ₀,hsrc 4 le_rfl p η hp' hη hq' U V⟩,?_⟩
  intro Z D hZ
  obtain ⟨σ,hσ,hd⟩ := sum_of_allocation (T:=T) (m:=m) (r:=r) (a:=a) (b:=b) (v:=v)
    (l:=l) (E:=E) (s:=s) (τ:=τ) (β:=β) D hp hη hq hZ
  refine ⟨σ,hσ,?_⟩
  intro K hK
  obtain ⟨C,W,B,hC,hW,hB,halloc⟩ := h D K hK
  choose e he using halloc
  exact ⟨C,W,B,hC,hW,hB,e,he,hd K hK hB e he⟩

#print axioms quartic_interval
#print axioms regular_d_physical_sum
end PaperII.DChart
