import VAllBins
import VSource

/-! II1092–1104 and II1154. Specialize to the original coarse family, keeping one RQ
allocation per shape. The powers precede the family. Its own δ fixes the
cutoff simultaneously for all amplitudes and all weights. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection
open PaperII.Quartic (budget budget_ge lg lg_one double_cost)
open scoped Classical ENNReal
namespace PaperII.VChart

variable {p Ap Bp Cnet : ℝ}

abbrev Rule (D : MainAssemblyDecember.Family 5 p Ap Bp Cnet)
    (K : Set PhysicalSpace) (hK : IsCompact K) (R : ℝ) (hR : 2 ≤ R) :=
      let L := D.c_len K hK / R
      let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
      let θ := D.θ K hK
      let lam := sourceRegularization 2 2 R
      let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
      let ρ := D.c0 K hK * Real.sqrt lam
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
        (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
      let N := D.N K hK R hR
      let X := D.X K hK
      let hX := D.hX K hK
      ∀ d : CoarseShapeIndex L hL, CoefficientSpace 5 →
        ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX) → Prop

def PhysicalAllocation (T : Parameters 5) (m r a b v l E s : ℕ) (τ β η : ℝ)
    (D : MainAssemblyDecember.Family 5 p Ap Bp Cnet)
    (K : Set PhysicalSpace) (hK : IsCompact K)
    (C W B R : ℝ) (hR : 2 ≤ R) (e : Rule D K hK R hR) : Prop :=
      let L := D.c_len K hK / R
      let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
      let θ := D.θ K hK
      let lam := sourceRegularization 2 2 R
      let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
      let ρ := D.c0 K hK * Real.sqrt lam
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
        (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
      let N := D.N K hK R hR
      let X := D.X K hK
      let hX := D.hX K hK
      let sel := fun (Y : CoefficientSpace 5) j =>
        CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam Y (R^D.δ) j
      ∀ d : CoarseShapeIndex L hL,
        let J := fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX
        let priceR := B*(R^D.δ)^Ap*(sourceLogScale 2 R)^Bp*(d.val 1)^(-middleLoss 5 ((1+η)*(p-1)))
        Realizes T m r a b v l E s τ β d (N d) γ hγ X hX (coefficientAnnulus 5 R)
          sel (C*R^D.δ) (W*(sourceLogScale 2 R)^3) (e d) ∧
        (∀ Y j, e d Y j → sel Y ⟨d,j.val⟩) ∧
        ∀ sub : CoefficientSpace 5 → ↥J → Prop,
          (∀ Y ∈ coefficientAnnulus 5 R, ∀ j, sub Y j → e d Y j) →
          Dominated (fun j => |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det|)
            sub (coefficientAnnulus 5 R) p priceR

theorem physical_allocation (tail : AnchorEstimate)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p η : ℝ) (hp : (chi 5 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < 89) :
    ∃ T : Parameters 5, ∃ l E s : ℕ, ∃ U V : ℝ,
    ∀ {Z : ℝ} (D : MainAssemblyDecember.Family 5 p U V Z)
      (K : Set PhysicalSpace) (hK : IsCompact K),
      ∃ C W B : ℝ, 2 ≤ C ∧ 0 < W ∧ 0 ≤ B ∧
      ∀ R : ℝ, ∀ hR : 2 ≤ R, ∃ e : Rule D K hK R hR,
        PhysicalAllocation T m r a b v l E s τ β η D K hK C W B R hR e := by
  obtain ⟨T,C₀,u,w,l,E,s,h₀,H⟩ := all_bins tail hCAD hCell hQE m r a b v τ β hm hr ha p η hp hη hs
  have hp1 := (quintic_powers p η hp).1
  refine ⟨T,l,E,s,((u+w : ℕ):ℝ),3*(p-1)+(w:ℝ),?_⟩
  intro Z D K hK
  obtain ⟨C,W,hC,hW,prep⟩ := source_prepared_at D K hK
  obtain ⟨B,hB,hb⟩ := Incidence.radius_uniform hp1 u w h₀.le hC hW.le
    (D.hc_len K hK) (D.len_le K hK)
  refine ⟨C,W,B,hC,hW,hB,?_⟩
  intro R hR
  have hT : 1 ≤ R^D.δ := Real.one_le_rpow (by linarith) D.hδ.le
  let hrule := fun (d : CoarseShapeIndex (D.c_len K hK / R)
      (div_pos (D.hc_len K hK) (show 0 < R by linarith))) =>
    let pr := prep R hR d _ hT
    H d _ _ _ _ _ _ _ _ _ pr.2.2.2.1 pr.2.2.2.2.1 pr.2.2.2.2.2.1 pr.2.2.2.2.2.2.1 pr.2.2.2.2.2.2.2
  choose e he hsel hdom using hrule
  refine ⟨e,?_⟩
  intro d J priceR
  refine ⟨he d,hsel d,?_⟩
  intro sub hsub
  obtain ⟨hd,hd1,hd₂,_⟩ := prep R hR d _ hT
  exact DChart.dom_mono (fun _ => abs_nonneg _)
    (mul_le_mul_of_nonneg_right (hb hT hR hd hd1) (Real.rpow_nonneg hd₂.le _)) (hdom d sub hsub)

#print axioms physical_allocation
end PaperII.VChart
