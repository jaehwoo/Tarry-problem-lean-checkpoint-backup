import PaperILean.Nov18CollarFullMembership
import PaperILean.Nov18CollarTagFibers

noncomputable section
namespace PaperI.CollarH3

open Set Filter MeasureTheory OrderMSlice OrderMIncidence WideRibbon NullSlice
open ParentLift StrongAtlas StrongAtlasActualConstantColumn CollarNet CollarVolume VerticalRibbon
open scoped ENNReal Topology

private theorem full_section_cost (σ m n pp q w N : ℕ) :
    ∃ C : ℕ, ∀ {P J Ω : ℝ}, 2≤P → 1/2≤J → J≤3/2 → 0≤Ω →
      ENNReal.ofReal ((((|J|^σ)⁻¹*(P^q)⁻¹/(((m-1).factorial:ℝ)/(P^pp)⁻¹)^4))⁻¹) *
        N * ENNReal.ofReal ((2*P^w)^n*Ω) ≤ ENNReal.ofReal (P^C*Ω) := by
  let f := ((m-1).factorial:ℝ)
  obtain ⟨a,ha⟩ := uniform_constant_le_power ((2:ℝ)^σ*f^4*N*2^n)
  refine ⟨a+(q+pp*4+w*n),?_⟩
  intro P J Ω hP hJ hJu hΩ
  have hp : 0<P := by linarith
  have hj : 0<J := by linarith
  have hf : 0<f := by dsimp [f]; positivity
  have hv : ((((|J|^σ)⁻¹*(P^q)⁻¹/(f/(P^pp)⁻¹)^4))⁻¹) = |J|^σ*P^q*(f*P^pp)^4 := by
    simp [div_eq_mul_inv,mul_inv]
    ring
  change ENNReal.ofReal ((((|J|^σ)⁻¹*(P^q)⁻¹/(f/(P^pp)⁻¹)^4))⁻¹) * _ * _ ≤ _
  rw [hv,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hJσ : |J|^σ≤(2:ℝ)^σ := by
    apply pow_le_pow_left₀ (abs_nonneg _) _ _
    rw [abs_of_pos hj]
    linarith
  calc
    _ = (|J|^σ*f^4*N*2^n) * P^(q+pp*4+w*n)*Ω := by simp only [mul_pow,pow_add,pow_mul]; ring
    _ ≤ ((2:ℝ)^σ*f^4*N*2^n) * P^(q+pp*4+w*n)*Ω := by gcongr
    _ ≤ P^a * P^(q+pp*4+w*n)*Ω := by gcongr; exact ha P hP
    _ = _ := by simp only [pow_add]

open private PaperI.NullSlice.matrixLinear_tangential from PaperILean.NullSliceNativeDet in
private theorem actual_derivative {T : Seed} (h : T.Smooth 1) :
    HasFDerivAt (tangentMap T) (BinaryExternalJetTransport.matrixLinear (tangentialMatrix (collarMatrix T))) 0 := by
  rw [PaperI.NullSlice.matrixLinear_tangential]
  exact tangentMap_derivative h

theorem base_full_section {k : ℕ} (hk : 6≤k) (pp q w : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ C : ℕ, ∀ {P L : ℝ}, 2≤P → 1≤L → ∀ (a : SeedIndex k → ℝ),
      let T := seedFromCoeffs k a
      let A := baseFullDomain hk T L (P^w) (P^pp)⁻¹ (P^q)⁻¹ (P^pp)
      1/2≤T.jac 0 → T.jac 0≤3/2 →
      MeasurableSet A ∧ volume A≤ENNReal.ofReal (P^C * L^(-scalarIndexSum k 2+k)) ∧
        ∀ u∈A, RegularGraph .null 2 (zeroNormal _ u) ∧ coefficientEuclideanNorm (zeroNormal _ u)≤P^pp := by
  let hm : 2≤2 := by decide
  let he : 2+1≤k := by omega
  let p := rowIndex .null hm he
  let j := baseWideGraphSlots k hk
  let Γ := centeredGraphRoot k ∘ baseParentParameters k
  obtain ⟨N,hN⟩ := base_tag_fibers hk hCell hHardt hQE
  obtain ⟨C,hC⟩ := full_section_cost (k.choose 3) 2 (Fintype.card (FreeIndex p)) pp q w N
  refine ⟨C,?_⟩
  intro P L hP hL a
  dsimp only
  intro hJ hu
  let T := seedFromCoeffs k a
  let A := baseFullDomain hk T L (P^w) (P^pp)⁻¹ (P^q)⁻¹ (P^pp)
  let B := wideOutputBox p hk j (P^w) (baseCollarRowWidth k hk L)
  let raw := baseRaw k hk T
  have hp : 0<P := by linarith
  have hl : 0<L := by linarith
  have hη : 0<(P^pp)⁻¹ := by positivity
  have hδ : 0<(P^q)⁻¹ := by positivity
  have hn : T.jac 0 ≠ 0 := by change (seedFromCoeffs k a).jac 0 ≠ 0; linarith
  have hs (n : ℕ) : T.Smooth n := seedFromCoeffs_smooth k a n
  have hc : T.Centered := seedFromCoeffs_centered k a
  obtain ⟨hB,hbv⟩ := base_box_volume hk p (widePhysicalGraphRows k hk) (A:=P^w) hl (by positivity)
  change MeasurableSet B at hB
  change volume B = _ at hbv
  have hf := hN T (zeroNormal p '' A) hc (hs _) hn (by
    rintro _ ⟨u,hh,rfl⟩
    exact fullDomain_fiber_regular hm he hk raw j (tangentMap T) Γ B hη hδ u hh)
  have hdet : (tangentialMatrix (collarMatrix T)).det ≠ 0 := by rwa [collarMatrix_det (hs 1)]
  have hv := fullDomain_volume hm (by omega : 2+2≤k) hk raw j (tangentMap T) (tangentMap_smooth (hs _))
    (tangentMap_center hc) _ (actual_derivative (hs 1)) hdet Γ
    (fun F _ i => baseAtlas_vertical_graph_slots hk false _ F i) B _ _ _ hη hδ hB N hf
  rw [collarMatrix_det (hs 1),hbv] at hv
  exact ⟨fullDomain_measurable hm (by omega) hk raw j _ Γ B _ _ _ hB,
    hv.trans (hC hP hJ hu (Real.rpow_nonneg hl.le _)),
    fun u h => fullDomain_regular hm he hk raw j _ Γ B hη u h⟩

theorem lifted_full_section {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) (hord : k+2≤2*(k-r))
    (hmk : r+2+2≤k) (pp q w : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) :
    ∃ C : ℕ, ∀ {P L : ℝ}, 2≤P → 1≤L → ∀ (a : SeedIndex k → ℝ),
      let T := seedFromCoeffs k a
      let A := liftFullDomain hr hrk hD T L (P^w) (P^pp)⁻¹ (P^q)⁻¹ (P^pp)
      1/2≤T.jac 0 → T.jac 0≤3/2 →
      MeasurableSet A ∧ volume A≤ENNReal.ofReal (P^C * L^(-scalarIndexSum k (r+2)+k)) ∧
        ∀ u∈A, RegularGraph .null (r+2) (zeroNormal _ u) ∧ coefficientEuclideanNorm (zeroNormal _ u)≤P^pp := by
  let hm : 2≤r+2 := by omega
  let he : r+2+1≤k := by omega
  let p := rowIndex .null hm he
  let j := liftedWideGraphSlots k r hr hrk hD
  let Γ := centeredGraphRoot (k-r) ∘ liftedParentParameters k r hr hrk
  obtain ⟨N,hN⟩ := lifted_tag_fibers hr hrk hD hord hCell hHardt hQE
  obtain ⟨C,hC⟩ := full_section_cost ((k-r).choose 3) (r+2) (Fintype.card (FreeIndex p)) pp q w N
  refine ⟨C,?_⟩
  intro P L hP hL a
  dsimp only
  intro hJ hu
  let T := seedFromCoeffs k a
  let A := liftFullDomain hr hrk hD T L (P^w) (P^pp)⁻¹ (P^q)⁻¹ (P^pp)
  let B := wideOutputBox p hD j (P^w) (liftedCollarRowWidth k r hr hrk hD L)
  let raw := liftedRaw k r hr hrk hD T
  have hp : 0<P := by linarith
  have hl : 0<L := by linarith
  have hη : 0<(P^pp)⁻¹ := by positivity
  have hδ : 0<(P^q)⁻¹ := by positivity
  have hn : T.jac 0 ≠ 0 := by change (seedFromCoeffs k a).jac 0 ≠ 0; linarith
  have hs (n : ℕ) : T.Smooth n := seedFromCoeffs_smooth k a n
  have hc : T.Centered := seedFromCoeffs_centered k a
  obtain ⟨hB,hbv⟩ := lifted_box_volume hr hrk hD p (widePhysicalGraphRows (k-r) hD) (A:=P^w) hl (by positivity)
  change MeasurableSet B at hB
  change volume B = _ at hbv
  have hf := hN T (zeroNormal p '' A) hc (hs _) hn (by
    rintro _ ⟨u,hh,rfl⟩
    exact fullDomain_fiber_regular hm he hD raw j (tangentMap T) Γ B hη hδ u hh)
  have hdet : (tangentialMatrix (collarMatrix T)).det ≠ 0 := by rwa [collarMatrix_det (hs 1)]
  have hv := fullDomain_volume hm hmk hD raw j (tangentMap T) (tangentMap_smooth (hs _))
    (tangentMap_center hc) _ (actual_derivative (hs 1)) hdet Γ
    (fun F _ i => liftedAtlas_vertical_graph_slots hr hrk hD false _ F i) B _ _ _ hη hδ hB N hf
  rw [collarMatrix_det (hs 1),hbv] at hv
  exact ⟨fullDomain_measurable hm hmk hD raw j _ Γ B _ _ _ hB,
    hv.trans (hC hP hJ hu (Real.rpow_nonneg hl.le _)),
    fun u h => fullDomain_regular hm he hD raw j _ Γ B hη u h⟩

end PaperI.CollarH3
