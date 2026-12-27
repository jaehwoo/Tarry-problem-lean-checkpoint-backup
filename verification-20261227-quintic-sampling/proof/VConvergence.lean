import VDyadic

/-! II1092–1104 and II1154. Uniform convergence for the actual assigned regular d
selection and its subcollections. The incidence and summation conclusions
are on the same family of rules, fixed before any amplitude or weights. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.CurveSection
open scoped Classical ENNReal
namespace PaperII.VChart

theorem quintic_interval {p : ℝ} (hp : 73 < p) (hp' : p < 74) :
    0 < (90-p)/(p-1) ∧ ∀ η : ℝ, 0 < η → η < (90-p)/(p-1) →
      (1+η)*(p-1) < 89 := by
  have h : 0 < p-1 := by linarith
  refine ⟨div_pos (by linarith) h,?_⟩
  intro η _ hη
  have hm := (lt_div_iff₀ h).mp hη
  linarith

theorem quintic_reduction :
    ∃ Cnet : ℝ, 0 < Cnet ∧
    ∀ p η : ℝ, (chi 5 : ℝ)+3 < p →
    ∀ Ap Bp : ℝ, ∃ D : MainAssemblyDecember.Family 5 p Ap Bp Cnet,
      physicalIncidence D (middleLoss 5 ((1+η)*(p-1))) → SmoothUniformBound 5 p := by
  obtain ⟨Cnet,hCnet,h⟩ := source_smoothUniformBound_incidence_reduction
  refine ⟨Cnet,hCnet,?_⟩
  intro p η hp Ap Bp
  obtain ⟨hp1,hγ,hu,hv,hw⟩ := quintic_powers p η hp
  obtain ⟨δ,σ,m,hm,hδ,hδ',hσ,low,high,hfam⟩ :=
    h 5 (by decide) p Ap Bp _ hp1 hγ hu hv hw
  obtain ⟨X,hX,enlarge,Kstar,CU,hKstar,hCU,c_len,θ,c0,hc_len,hθ,hc0,len_le,mesh,N,cover,hbound⟩ :=
    hfam 2 2 le_rfl le_rfl
  refine ⟨⟨δ,σ,m,hm,hδ,hδ',hσ,low,high,X,hX,enlarge,Kstar,CU,hKstar,hCU,
    c_len,θ,c0,hc_len,hθ,hc0,len_le,mesh,N,cover⟩, ?_⟩
  exact fun hinc => (hbound hinc).1

#print axioms quintic_reduction

theorem regular_d_physical_sum (tail : AnchorEstimate)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p η : ℝ) (hp : 73 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 89) :
    ∃ T : Parameters 5, ∃ l E s : ℕ, ∃ U V : ℝ,
      (∃ Z : ℝ, 0 < Z ∧ ∃ D : MainAssemblyDecember.Family 5 p U V Z,
        physicalIncidence D (middleLoss 5 ((1+η)*(p-1))) → SmoothUniformBound 5 p) ∧
      ∀ {Z : ℝ} (D : MainAssemblyDecember.Family 5 p U V Z), 0 ≤ Z →
        ∃ σ : ℝ, 0 < σ ∧ ∀ (K : Set PhysicalSpace) (hK : IsCompact K),
        ∃ C W B : ℝ, 2 ≤ C ∧ 0 < W ∧ 0 ≤ B ∧
        ∃ e : ∀ R hR, Rule D K hK R hR,
          (∀ R hR, PhysicalAllocation T m r a b v l E s τ β η D K hK C W B R hR (e R hR)) ∧
          Summed D K hK e σ := by
  have hp' : (chi 5 : ℝ)+3 < p := by norm_num [show chi 5 = 70 by decide]; exact hp
  have hq' : (1+η)*(p-1) < 89 := hq
  obtain ⟨T,l,E,s,U,V,h⟩ :=
    physical_allocation tail hCAD hCell hQE m r a b v τ β hm hr ha p η hp' hη hq'
  obtain ⟨Z₀,hZ₀,hsrc⟩ := quintic_reduction
  refine ⟨T,l,E,s,U,V,⟨Z₀,hZ₀,hsrc p η hp' U V⟩,?_⟩
  intro Z D hZ
  obtain ⟨σ,hσ,hd⟩ := sum_of_allocation (T:=T) (m:=m) (r:=r) (a:=a) (b:=b) (v:=v)
    (l:=l) (E:=E) (s:=s) (τ:=τ) (β:=β) D hp hη hq hZ
  refine ⟨σ,hσ,?_⟩
  intro K hK
  obtain ⟨C,W,B,hC,hW,hB,halloc⟩ := h D K hK
  choose e he using halloc
  exact ⟨C,W,B,hC,hW,hB,e,he,hd K hK hB e he⟩

#print axioms quintic_interval
#print axioms regular_d_physical_sum
end PaperII.VChart
