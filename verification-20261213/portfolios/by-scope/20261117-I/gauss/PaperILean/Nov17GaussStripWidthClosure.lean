import PaperILean.Nov17GaussSelectedRootGraph
import PaperILean.Nov17GaussStripScalarGraph

/-! Uniform simultaneous preparation on the native rectangle of a literal
retained Gauss chart, with constants fixed before the physical phase. -/
noncomputable section
namespace PaperI.GaussWidths
open Set MeasureTheory FirstOrder Preparation
open scoped ContDiff ENNReal
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private theorem signedGaussStrip_contDiffOn (dir : Fin 4) (Γ : ℝ→ℝ) (x0 x1 y0 y1 : ℝ)
    (hΓ : ContDiffOn ℝ ∞ Γ (Ioo y0 y1)) :
    ContDiffOn ℝ ∞ (signedGaussStripReadout dir Γ) (Ioo x0 x1 ×ˢ Ioo y0 y1) := by
  have hlong : ContDiffOn ℝ ∞ (fun u : ℝ × ℝ => Γ u.2) (Ioo x0 x1 ×ˢ Ioo y0 y1) :=
    hΓ.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  apply contDiffOn_pi.mpr
  intro i
  by_cases hi : i=planarDirectionI dir
  · simpa [signedGaussStripReadout,signedPlanarDecode,hi] using
      (contDiff_const.mul contDiff_snd : ContDiff ℝ ∞ (fun u : ℝ × ℝ => planarDirectionSign dir*u.2)).contDiffOn
  · simpa [signedGaussStripReadout,signedPlanarDecode,hi] using hlong.add contDiff_fst.contDiffOn

private theorem stripNormalReadout_contDiffOn {k : ℕ} (F : CoefficientSpace k)
    (b : OriginalGaussPlane → OriginalGaussPlane) (Γ : ℝ→ℝ) (dir : Fin 4) (r : ℕ)
    (x0 x1 y0 y1 : ℝ) (V : Set OriginalGaussPlane)
    (hΓ : ContDiffOn ℝ ∞ Γ (Ioo y0 y1))
    (hb : ContDiffOn ℝ ∞ b V)
    (hsub : ∀ u∈Ioo x0 x1 ×ˢ Ioo y0 y1, signedGaussStripReadout dir Γ u∈V) :
    ContDiffOn ℝ ∞ (gaussStripNormalReadout F b Γ dir r) (Ioo x0 x1 ×ˢ Ioo y0 y1) := by
  have ha := signedGaussStrip_contDiffOn dir Γ x0 x1 y0 y1 hΓ
  have hc := hb.comp ha hsub
  apply (originalNormalPhase_contDiff F r ∞).contDiffOn.comp _ (fun _ _ => mem_univ _)
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact contDiffOn_pi.mp hc 0
  · exact contDiffOn_pi.mp hc 1
  · exact contDiffOn_pi.mp ha 1

def PreparedGaussWidthSet {k : ℕ} (F : CoefficientSpace k)
    (b : OriginalGaussPlane → OriginalGaussPlane) (Γ : ℝ→ℝ) (dir : Fin 4)
    (B Mx My x0 x1 y0 y1 C : ℝ) (N : ℕ) : Prop :=
  let D := Ioo x0 x1 ×ˢ Ioo y0 y1
  let W := x1-x0
  let L := y1-y0
  let f := fun i : Fin k => gaussStripNormalReadout F b Γ dir (i.val+1)
  let parent := gaussStripNormalReadout F b Γ dir 0
  ∃ U : Set (ℝ × ℝ), MeasurableSet U ∧ U ⊆ D ∧
    volume (D \ U) ≤ ENNReal.ofReal ((1/2 : ℝ)*W*L) ∧
    (∀ u∈U, ∀ l (i j : ℕ), i+j≤N → |mixedJet (f l) i j u| *(W^i*L^j)≤C*B) ∧
    (∀ u∈U, ∀ j : ℕ, 0 < j → j≤N+1 → |mixedJet parent 0 j u| *L^j≤C*My*L) ∧
    (∀ u∈U, ∀ i j : ℕ, 0 < i → i+j≤N+1 → |mixedJet parent i j u| *(W^i*L^j)≤C*Mx*W)

private theorem preparedGaussWidthSet_mono {k : ℕ} {F : CoefficientSpace k}
    {b : OriginalGaussPlane → OriginalGaussPlane} {Γ : ℝ→ℝ} {dir : Fin 4}
    {B Mx My x0 x1 y0 y1 C C' : ℝ} {N : ℕ}
    (h : PreparedGaussWidthSet F b Γ dir B Mx My x0 x1 y0 y1 C N)
    (hC : C≤C') (hB : 0≤B) (hMx : 0≤Mx) (hMy : 0≤My)
    (hx : x0<x1) (hy : y0<y1) :
    PreparedGaussWidthSet F b Γ dir B Mx My x0 x1 y0 y1 C' N := by
  obtain ⟨U,hU,hsub,hVol,hf,hLy,hLx⟩ := h
  refine ⟨U,hU,hsub,hVol,?_,?_,?_⟩
  · intro u hu l i j hij
    exact (hf u hu l i j hij).trans (mul_le_mul_of_nonneg_right hC hB)
  · intro u hu j hj hjN
    exact (hLy u hu j hj hjN).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hMy) (sub_pos.mpr hy).le)
  · intro u hu i j hi hjN
    exact (hLx u hu i j hi hjN).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hMx) (sub_pos.mpr hx).le)

theorem uniform_native_gauss_strip_widths
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    {k : ℕ} {β : Type} [Finite β] {s : ℕ}
    (G : Fin s → Set ((β ⊕ Fin 2)→ℝ))
    (hG : ∀ j, (univ : Set ℝ).Definable Language.ring (G j))
    (n N : ℕ) :
    ∃ C : ℝ, 1≤C ∧
    ∀ (tag : Fin s) (dir : Fin 4) (F : CoefficientSpace k) (q : β→ℝ) (Γ : ℝ→ℝ)
      (b : OriginalGaussPlane → OriginalGaussPlane) (V : Set OriginalGaussPlane)
      (B Mx My x0 x1 y0 y1 : ℝ),
      let D := Ioo x0 x1 ×ˢ Ioo y0 y1
      x0<x1 → y0<y1 → 0≤B → 0≤Mx → 0≤My →
      AnalyticOnNhd ℝ Γ (Icc y0 y1) →
      (∀ y∈Ioo y0 y1, ∀ z, Sum.elim q ![y,z]∈G tag ↔ z=Γ y) →
      IsOpen V → ContinuousOn b V →
      (∀ a∈V, b a∈originalGaussRegularRootSet F n (a 0) (a 1)) →
      (∀ u∈D, signedGaussStripReadout dir Γ u∈V) →
      (∀ i : Fin k, ∀ u∈D, |gaussStripNormalReadout F b Γ dir (i.val+1) u|≤B) →
      (∀ u∈D, |derivX (gaussStripNormalReadout F b Γ dir 0) u|≤Mx ∧
        |derivY (gaussStripNormalReadout F b Γ dir 0) u|≤My) →
      PreparedGaussWidthSet F b Γ dir B Mx My x0 x1 y0 y1 C N := by
  classical
  choose count R hR hReal using fun (tag : Fin s) (d : Fin 4) =>
    fixed_actual_gauss_strip_root_graph (k:=k) hCell hHardt hQE (hG tag) d n
  choose A hA hPrep using fun (tag : Fin s) (d : Fin 4) (i : Fin (count tag d)) =>
    prepared_gauss_widths_from_graphs hDD hCell.toFiniteConnectedCover
      hHardt.toHardtTriviality hQE (hR tag d i) (hG tag) d N
  let I := Σ p : Fin s × Fin 4, Fin (count p.1 p.2)
  let c : I → ℝ := fun i => A i.1.1 i.1.2 i.2
  let C := 1 + ∑ i, c i
  have hcn (i : I) : 0≤c i := (by norm_num : (0:ℝ)≤1).trans (hA i.1.1 i.1.2 i.2)
  have hS : 0≤∑ i, c i := Finset.sum_nonneg (fun i _ => hcn i)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro tag dir F q Γ b V B Mx My x0 x1 y0 y1 D hx hy hB hMx hMy hΓ hGraph hV hb hroot hsub hBound hGrad
  have hΓd : ContDiffOn ℝ ∞ Γ (Ioo y0 y1) :=
    (hΓ.mono Ioo_subset_Icc_self).contDiffOn_of_completeSpace
  have hsub' : (signedGaussStripReadout dir Γ '' D) ⊆ V := by
    rintro _ ⟨u,hu,rfl⟩
    exact hsub u hu
  obtain ⟨i,hi⟩ := hReal tag dir F q Γ b x0 x1 y0 y1 hx hy hΓd.continuousOn
    (hb.mono hsub') hGraph (fun a ha => hroot a (hsub' ha))
  let p := Sum.elim F (Sum.elim q ![x0,x1,y0,y1])
  have hbD := retained_root_contDiffOn F n V hV b hb hroot
  have hread (r : ℕ) : ContDiffOn ℝ ∞ (gaussStripNormalReadout F b Γ dir r) D :=
    stripNormalReadout_contDiffOn F b Γ dir r x0 x1 y0 y1 V hΓd hbD hsub
  have h : PreparedGaussWidthSet F b Γ dir B Mx My x0 x1 y0 y1 (A tag dir i) N :=
    hPrep tag dir i p q Γ b B Mx My x0 x1 y0 y1 hx hy hGraph hi
      (fun l => hread (l.val+1)) (hread 0) hBound hGrad
  let j : I := ⟨(tag,dir),i⟩
  have hj : c j ≤ ∑ q, c q := Finset.single_le_sum (fun q _ => hcn q) (Finset.mem_univ j)
  have hp : A tag dir i ≤ C := by
    change c j ≤ 1 + ∑ q, c q
    linarith
  exact preparedGaussWidthSet_mono h hp hB hMx hMy hx hy

end PaperI.GaussWidths
