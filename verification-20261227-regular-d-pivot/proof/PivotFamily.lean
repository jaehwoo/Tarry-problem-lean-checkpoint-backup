import PivotEstimate

/-! II801. Keep exactly the original low-linear labels satisfying II785.
The original physical family supplies the fixed RQ data at all radii. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical ENNReal
namespace PaperII.DChart.Pivot

variable {p Ap Bp Cnet : ℝ}

def PivotAllocation (T : Parameters 4) (m r a b v l E s : ℕ) (τ β η : ℝ)
    (D : MainAssemblyDecember.Family 4 p Ap Bp Cnet)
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
      let sel := fun (Y : CoefficientSpace 4) j =>
        CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam Y (R^D.δ) j
      ∀ d : CoarseShapeIndex L hL,
        let J := fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX
        let priceR := B*(R^D.δ)^Ap*(sourceLogScale 2 R)^Bp*(d.val 1)^(-middleLoss 4 ((1+η)*(p-1)))
        PivotRule T m r a b v l E s τ β d (N d) γ hγ X hX (coefficientAnnulus 4 R)
          sel (C*R^D.δ) (W*(sourceLogScale 2 R)^3) (e d) ∧
        (∀ Y j, e d Y j → sel Y ⟨d,j.val⟩) ∧
        ∀ sub : CoefficientSpace 4 → ↥J → Prop,
          (∀ Y ∈ coefficientAnnulus 4 R, ∀ j, sub Y j → e d Y j) →
          Dominated (fun j => |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det|)
            sub (coefficientAnnulus 4 R) p priceR

theorem pivot_allocation
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p η : ℝ) (hp : (chi 4 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent 4) :
    ∃ T : Parameters 4, ∃ l E s : ℕ, ∃ U V : ℝ,
    ∀ {Z : ℝ} (D : MainAssemblyDecember.Family 4 p U V Z)
      (K : Set PhysicalSpace) (hK : IsCompact K),
      ∃ C W B : ℝ, 2 ≤ C ∧ 0 < W ∧ 0 ≤ B ∧
      ∀ R : ℝ, ∀ hR : 2 ≤ R, ∃ e : Rule D K hK R hR,
        PivotAllocation T m r a b v l E s τ β η D K hK C W B R hR e := by
  obtain ⟨T,C₀,u,w,l,E,s,h₀,H⟩ := fixed_shape hCAD hCell hQE m r a b v τ β hm hr ha p η hp hη hs
  have hp1 := (physical_powers 4 p η hp hη hs).1
  refine ⟨T,l,E,s,((u+w : ℕ):ℝ),3*(p-1)+(w:ℝ),?_⟩
  intro Z D K hK
  obtain ⟨C,W,hC,hW,prep⟩ := source_prepared_at D K hK
  obtain ⟨B,hB,hb⟩ := Incidence.radius_uniform hp1 u w h₀.le hC hW.le
    (D.hc_len K hK) (D.len_le K hK)
  refine ⟨C,W,B,hC,hW,hB,?_⟩
  intro R hR
  have hT : 1 ≤ R^D.δ := Real.one_le_rpow (by linarith) D.hδ.le
  choose q g G hf hpack hstop using fun d => (prep R hR d _ hT).2.2.2.2.2.2.2
  let L := D.c_len K hK / R
  let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
  let lam := sourceRegularization 2 2 R
  let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
  let ρ := D.c0 K hK * Real.sqrt lam
  let γ := 1 * D.θ K hK * ρ
  let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
    (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
  have aux := fun (d : CoarseShapeIndex (D.c_len K hK / R)
      (div_pos (D.hc_len K hK) (show 0 < R by linarith))) =>
    let pr := prep R hR d _ hT
    H d (D.N K hK R hR d) γ hγ (D.X K hK) (D.hX K hK) (coefficientAnnulus 4 R)
      (fun Y i => CoarseLowLinearSelected L (D.θ K hK) hL (D.N K hK R hR) γ hγ
        (D.X K hK) (D.hX K hK) ρ 1 lam hlam Y (R^D.δ) i)
      (C*R^D.δ) (W*(sourceLogScale 2 R)^3) pr.2.2.2.1 pr.2.2.2.2.1 pr.2.2.2.2.2.1 pr.2.2.2.2.2.2.1
  let e : Rule D K hK R hR := fun d Y j =>
    CoarseLowLinearSelected L (D.θ K hK) hL (D.N K hK R hR) γ hγ (D.X K hK) (D.hX K hK)
      ρ 1 lam hlam Y (R^D.δ) ⟨d,j.val⟩ ∧
    window (C*R^D.δ) a (RQBins.bigScale (δ:=d.val 0) (l:=2) (q d j)) (g d j) Y
  refine ⟨e,?_⟩
  intro d J priceR
  obtain ⟨he,hdom⟩ := aux d (q d) (g d) (G d) (hf d) (hpack d) (hstop d)
  refine ⟨he,fun _ _ h => h.1,?_⟩
  intro sub hsub
  obtain ⟨hd,hd1,hd₂,_⟩ := prep R hR d _ hT
  exact dom_mono (fun _ => abs_nonneg _)
    (mul_le_mul_of_nonneg_right (hb hT hR hd hd1) (Real.rpow_nonneg hd₂.le _)) (hdom sub hsub)

#print axioms pivot_allocation

theorem pivot_measurable {p U V Z η : ℝ} {T : Parameters 4} {m r a b v l E s : ℕ}
    {τ β : ℝ} {D : MainAssemblyDecember.Family 4 p U V Z}
    {K : Set PhysicalSpace} {hK : IsCompact K} {C W B R : ℝ} {hR : 2 ≤ R}
    {e : Rule D K hK R hR}
    (he : PivotAllocation T m r a b v l E s τ β η D K hK C W B R hR e) :
    ∀ d j, MeasurableSet {Y | e d Y j} := by
  intro d j
  obtain ⟨F,A,q,g,H,_,_,_,_,_,_,_,_,_,heq⟩ := (he d).1
  let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
  simp_rw [fun Y => heq Y j]
  rw [Set.setOf_and]
  exact (measurableSet_coarseLowLinearSelected _ _ _ _ _ _ _ _ _ _ _ _ _ _).inter
    (window_closed _ _ (ℓ (q j)) (g j)).measurableSet

#print axioms pivot_measurable
end PaperII.DChart.Pivot
