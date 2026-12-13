import PaperILean.Nov17GaussActualAmplitudes
import PaperILean.Nov17GaussStripArea
import PaperILean.OriginalStripFamilyBranches

/-! Simultaneous finite-format derivative preparation and physical-area
transfer on the original assigned closed Gauss strip. -/

noncomputable section
namespace PaperI.GaussWidths
open Set Filter MeasureTheory FirstOrder Preparation
open scoped Topology ENNReal ContDiff
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private theorem signedGaussStrip_open_image (dir : Fin 4) (Γ : ℝ→ℝ)
    (w a b : ℝ) (hΓ : ContinuousOn Γ (Ioo a b)) :
    IsOpen (signedGaussStripReadout dir Γ '' (Ioo (-w) w ×ˢ Ioo a b)) := by
  let E := signedGaussStripReadout dir Γ '' (Ioo (-w) w ×ˢ Ioo a b)
  let κ := fun x : OriginalGaussPlane => nativeGaussStripCoordinates dir Γ
    ((WithLp.equiv 2 (Fin 2→ℝ)).symm x)
  let long := fun x : OriginalGaussPlane => if planarDirectionI dir=0 then planarDirectionSign dir*x 0
    else planarDirectionSign dir*x 1
  let short := fun x : OriginalGaussPlane => if planarDirectionI dir=0 then x 1 else x 0
  have hκ : κ=fun x => (short x-Γ (long x),long x) := by
    ext x <;> simp [κ,nativeGaussStripCoordinates,signedPlanarCoordinates,long,short] <;> split <;> rfl
  have hLong : Continuous long := by
    unfold long
    split <;> exact continuous_const.mul (continuous_apply _)
  have hShort : Continuous short := by
    unfold short
    split <;> exact continuous_apply _
  have hD : IsOpen (Ioo (-w) w ×ˢ Ioo a b) := isOpen_Ioo.prod isOpen_Ioo
  have hE : E=κ ⁻¹' (Ioo (-w) w ×ˢ Ioo a b) := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      change nativeGaussStripCoordinates dir Γ ((WithLp.equiv 2 (Fin 2→ℝ)).symm
        (signedGaussStripReadout dir Γ u)) ∈ Ioo (-w) w ×ˢ Ioo a b
      rwa [nativeGaussStripCoordinates_readout]
    · intro hx
      refine ⟨κ x,hx,?_⟩
      apply (WithLp.equiv 2 (Fin 2→ℝ)).symm.injective
      apply nativeGaussStripCoordinates_injective dir Γ
      exact nativeGaussStripCoordinates_readout dir Γ (κ x)
  change IsOpen E
  rw [hE,isOpen_iff_mem_nhds]
  intro x hx
  have hL : long x∈Ioo a b := by
    have hh : κ x∈Ioo (-w) w ×ˢ Ioo a b := hx
    rw [hκ] at hh
    exact hh.2
  have hGC : ContinuousAt Γ (long x) := (hΓ _ hL).continuousAt (isOpen_Ioo.mem_nhds hL)
  have hc : ContinuousAt κ x := by
    rw [hκ]
    exact (hShort.continuousAt.sub (hGC.comp hLong.continuousAt)).prodMk hLong.continuousAt
  exact hc.preimage_mem_nhds (hD.mem_nhds hx)

def PreparedGaussAssignedStrip {Ω : Type} [MeasurableSpace Ω] {k : ℕ}
    (F : CoefficientSpace k) (b : OriginalGaussPlane→OriginalGaussPlane)
    (S : OriginalBorelStripFamily Ω) (phaseIndex : Ω)
    (W0 L W Q B K C : ℝ) (N : ℕ) : Prop :=
  let w := W0/4
  let dir := S.direction phaseIndex
  let Γ := fun x => S.graph (phaseIndex,x)
  let D := Ioo (-w) w ×ˢ Ioo (S.left phaseIndex) (S.right phaseIndex)
  let f := fun i : Fin k => gaussStripNormalReadout F b Γ dir (i.val+1)
  let parent := gaussStripNormalReadout F b Γ dir 0
  let A := 2*C*(2*Q)^(N+1)
  ∃ U : Set (ℝ × ℝ), MeasurableSet U ∧ U ⊆ D ∧
    (let E := nativeGaussStripCoordinates dir Γ ⁻¹' U
     MeasurableSet E ∧ E ⊆ S.strip phaseIndex W0 ∧ ENNReal.ofReal (L*W/(2*Q)) ≤ volume E) ∧
    (∀ u∈U, ∀ l (i j : ℕ), i+j≤N →
      |mixedJet (f l) i j u| *(W^i*L^j)≤A*(CommonNullAssignment.nullOriginalNormalBudget k*B)) ∧
    (∀ u∈U, ∀ j : ℕ, 0<j → j≤N+1 →
      |mixedJet parent 0 j u| *L^j≤A*(2*(B*K))*L) ∧
    (∀ u∈U, ∀ i j : ℕ, 0 < i → i+j≤N+1 →
      |mixedJet parent i j u| *(W^i*L^j)≤A*(2*(B*K))*W)

theorem uniform_original_assigned_gauss_strip_preparation
    (hDD : PublishedEquispacedDividedDifferenceMeanValue)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    {k : ℕ} (hk : 1≤k) (n N : ℕ)
    {β : Type} [Finite β] {s : ℕ}
    (G : Fin s→Set ((β ⊕ Fin 2)→ℝ))
    (hG : ∀ j, (univ : Set ℝ).Definable Language.ring (G j)) :
    ∃ C : ℝ, 1≤C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω]
      (S : OriginalBorelStripFamily Ω) (phaseIndex : Ω) (tag : Fin s) (q : β→ℝ)
      (F : CoefficientSpace k) (b : OriginalGaussPlane→OriginalGaussPlane) (V : Set OriginalGaussPlane)
      (W0 L W Q B K : ℝ), 0<W0 → 1≤W → 1≤Q → 0≤B → 1≤K →
      S.PhysicalPreparedAt N Q L phaseIndex →
      LipschitzOnWith 1 (fun x => S.graph (phaseIndex,x)) (Icc (S.left phaseIndex) (S.right phaseIndex)) →
      L/Q≤S.right phaseIndex-S.left phaseIndex → S.right phaseIndex-S.left phaseIndex≤L →
      W/Q≤W0/4 → W0/4≤W →
      L*W/Q≤volume.real (S.strip phaseIndex W0) →
      (∀ y∈Icc (S.left phaseIndex) (S.right phaseIndex), ∀ z, Sum.elim q ![y,z]∈G tag↔z=S.graph (phaseIndex,y)) →
      ContinuousOn b V →
      (∀ z∈S.strip phaseIndex W0, let a := (WithLp.equiv 2 (Fin 2→ℝ)) z
        a∈V ∧ b a∈originalGaussRegularRootSet F n (a 0) (a 1) ∧
        gaussRootNormalPivot F n a (b a)≠0 ∧
        gaussRootFirstCurvature F n a (b a)≠0 ∧
        |(gaussRootFirstCurvature F n a (b a))⁻¹|≤K ∧
        coefficientEuclideanNorm (originalUpperCoefficientPullback F
          (originalGaussLiftFrame (n:=n) F a (b a)))≤B) →
      PreparedGaussAssignedStrip F b S phaseIndex W0 L W Q B K C N := by
  obtain ⟨C,hC,hprep⟩ := uniform_native_gauss_strip_widths (k:=k) hDD hCell hHardt hQE G hG n N
  refine ⟨C,hC,?_⟩
  intro Ω _ S phaseIndex tag q F b V W0 L W Q B K hW0 hW hQ hB hK hP hSlope hLlo hL hWlo hW' hArea hGraph hb hRet
  let w := W0/4
  let H := S.right phaseIndex-S.left phaseIndex
  let Γ := fun x => S.graph (phaseIndex,x)
  let dir := S.direction phaseIndex
  let D := Ioo (-w) w ×ˢ Ioo (S.left phaseIndex) (S.right phaseIndex)
  let E := signedGaussStripReadout dir Γ '' D
  let Bpositive := CommonNullAssignment.nullOriginalNormalBudget k*B
  let M := 2*(B*K)
  have hw : 0<w := by dsimp [w]; positivity
  have hH : 0<H := sub_pos.mpr hP.1
  have hLp : 0<L := hH.trans_le hL
  have hQp : 0<Q := zero_lt_one.trans_le hQ
  have hWp : 0<W := zero_lt_one.trans_le hW
  have hM : 0≤M := by dsimp [M]; positivity
  have hBp : 0≤Bpositive := mul_nonneg (CommonNullAssignment.nullOriginalNormalBudget_pos k).le hB
  have hΓ : ContinuousOn Γ (Icc (S.left phaseIndex) (S.right phaseIndex)) := hP.2.1.continuousOn
  have hΓm : Measurable Γ := S.measurable_graph.comp (measurable_const.prodMk measurable_id)
  have hE : IsOpen E := signedGaussStrip_open_image dir Γ w _ _ (hΓ.mono Ioo_subset_Icc_self)
  have hDStrip (u : ℝ × ℝ) (hu : u∈D) :
      (WithLp.equiv 2 (Fin 2→ℝ)).symm (signedGaussStripReadout dir Γ u)∈S.strip phaseIndex W0 := by
    exact ⟨u.2,Ioo_subset_Icc_self hu.2,u.1,abs_le.mpr ⟨hu.1.1.le,hu.1.2.le⟩,rfl⟩
  have hdu (u : ℝ × ℝ) (hu : u∈D) := by
    have hh := hRet _ (hDStrip u hu)
    rw [Equiv.apply_symm_apply] at hh
    exact hh
  have hEV : E⊆V := by
    rintro _ ⟨u,hu,rfl⟩
    exact (hdu u hu).1
  have hReg : ∀ a∈E, b a∈originalGaussRegularRootSet F n (a 0) (a 1) := by
    rintro _ ⟨u,hu,rfl⟩
    exact (hdu u hu).2.1
  have hdir := planarDirection_sign dir
  have hGT (u : ℝ × ℝ) (hu : u∈D) :
      HasDerivAt Γ (deriv Γ u.2) u.2 ∧ |deriv Γ u.2|≤1 := by
    have hx := Ioo_subset_Icc_self hu.2
    have hder := (hP.2.1 u.2 hx).differentiableAt.hasDerivAt
    have hBound := norm_deriv_le_of_lipschitzOn (show Icc (S.left phaseIndex) (S.right phaseIndex) ∈ 𝓝 u.2 from
      mem_of_superset (isOpen_Ioo.mem_nhds hu.2) Ioo_subset_Icc_self) hSlope
    exact ⟨hder,by simpa only [Real.norm_eq_abs,NNReal.coe_one] using hBound⟩
  have hScalar (u : ℝ × ℝ) (hu : u∈D) :=
    signed_actual_gauss_strip_amplitudes hk F E hE b (hb.mono hEV) hReg dir Γ u
      (deriv Γ u.2) B K 1 hB hK (hGT u hu).1 (hGT u hu).2
      ⟨u,hu,rfl⟩ (hdu u hu).2.2.1 (hdu u hu).2.2.2.1
      (hdu u hu).2.2.2.2.1 (hdu u hu).2.2.2.2.2
  have hBM : B*K≤ M := by
    dsimp [M]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hg : ∀ y∈Ioo (S.left phaseIndex) (S.right phaseIndex), ∀ z, Sum.elim q ![y,z]∈G tag↔z=Γ y :=
    fun y hy z => hGraph y (Ioo_subset_Icc_self hy) z
  obtain ⟨U,hU,hUD,hBad,hf,hPure,hMix⟩ :=
    hprep tag dir F q Γ b E Bpositive M M (-w) w (S.left phaseIndex) (S.right phaseIndex)
      (by linarith) hP.1 hBp hM hM hP.2.1 hg hE (hb.mono hEV) hReg
      (fun u hu => ⟨u,hu,rfl⟩) (fun i u hu => (hScalar u hu).1 i)
      (fun u hu => ⟨(hScalar u hu).2.1.trans hBM,by
        simpa only [M,one_add_one_eq_two] using (hScalar u hu).2.2⟩)
  have hClosed : volume.real (S.strip phaseIndex W0)=H*(2*w) :=
    volume_real_signedPlanarStrip _ _ hdir Γ (S.left phaseIndex) (S.right phaseIndex) w hΓ hP.1.le hw.le
  have hArea' : L*W/Q≤H*(2*w) := hArea.trans_eq hClosed
  have hGood : L*W/(2*Q)≤w*H := by
    calc
      L*W/(2*Q)=(L*W/Q)/2 := by field_simp; ring
      _ ≤ (H*(2*w))/2 := div_le_div_of_nonneg_right hArea' (by norm_num)
      _ = w*H := by ring
  obtain ⟨hUp,hUS,_,hUarea⟩ := physical_gauss_strip_prepared_area dir Γ hΓm w
    (S.left phaseIndex) (S.right phaseIndex) hw hP.1 U hU hUD hBad
  have hLong : L≤(2*Q)*H := by
    have h := (div_le_iff₀ hQp).mp hLlo
    change L≤H*Q at h
    nlinarith only [h,mul_nonneg hH.le hQp.le]
  have hShort : W≤(2*Q)*(2*w) := by
    have h := (div_le_iff₀ hQp).mp hWlo
    change W≤w*Q at h
    nlinarith only [h,mul_nonneg hw.le hQp.le]
  have hR : 1≤2*Q := by linarith
  have hRescale (i j : ℕ) (hij : i+j≤N+1) :
      W^i*L^j ≤ (2*Q)^(N+1)*((w-(-w))^i*H^j) := by
    have hh : w-(-w)=2*w := by ring
    rw [hh]
    calc
      W^i*L^j ≤ ((2*Q)*(2*w))^i * ((2*Q)*H)^j :=
        mul_le_mul (pow_le_pow_left₀ hWp.le hShort _) (pow_le_pow_left₀ hLp.le hLong _)
          (pow_nonneg hLp.le _) (by positivity)
      _ = (2*Q)^(i+j)*((2*w)^i*H^j) := by rw [mul_pow,mul_pow,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hij) (by positivity)
  have haR : 0≤(2*Q)^(N+1) := by positivity
  let A := (2*Q)^(N+1)*C
  have hA : 0≤A := mul_nonneg haR (zero_le_one.trans hC)
  have hTwo : A≤2*A := by linarith only [hA]
  refine ⟨U,hU,hUD,⟨hUp,hUS,(ENNReal.ofReal_le_ofReal hGood).trans hUarea⟩,?_,?_,?_⟩
  · intro u hu l i j hij
    have h := mul_le_mul_of_nonneg_left (hRescale i j (by omega))
      (abs_nonneg (mixedJet (gaussStripNormalReadout F b Γ dir (l.val+1)) i j u))
    apply h.trans
    rw [← mul_left_comm]
    have ht := mul_le_mul_of_nonneg_left (hf u hu l i j hij) haR
    apply ht.trans
    change (2*Q)^(N+1)*(C*Bpositive)≤2*C*(2*Q)^(N+1)*Bpositive
    calc
      _ = A*Bpositive := by dsimp [A]; ring
      _ ≤ (2*A)*Bpositive := mul_le_mul_of_nonneg_right hTwo hBp
      _ = _ := by dsimp [A]; ring
  · intro u hu j hj hjN
    have he := hRescale 0 j (by omega)
    rw [pow_zero,pow_zero,one_mul,one_mul] at he
    have h := mul_le_mul_of_nonneg_left he (abs_nonneg (mixedJet (gaussStripNormalReadout F b Γ dir 0) 0 j u))
    apply h.trans
    rw [← mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (hPure u hu j hj hjN) haR).trans
    change (2*Q)^(N+1)*(C*M*H)≤2*C*(2*Q)^(N+1)*M*L
    calc
      _ = A*M*H := by dsimp [A]; ring
      _ ≤ A*M*L := mul_le_mul_of_nonneg_left hL (mul_nonneg hA hM)
      _ ≤ 2*A*M*L := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hTwo hM) hLp.le
      _ = _ := by dsimp [A]; ring
  · intro u hu i j hi hij
    have h := mul_le_mul_of_nonneg_left (hRescale i j hij)
      (abs_nonneg (mixedJet (gaussStripNormalReadout F b Γ dir 0) i j u))
    apply h.trans
    rw [← mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (hMix u hu i j hi hij) haR).trans
    change (2*Q)^(N+1)*(C*M*(w-(-w)))≤2*C*(2*Q)^(N+1)*M*W
    have hw' : w-(-w)≤2*W := by change w≤W at hW'; linarith only [hW']
    calc
      _ = A*M*(w-(-w)) := by dsimp [A]; ring
      _ ≤ A*M*(2*W) := mul_le_mul_of_nonneg_left hw' (mul_nonneg hA hM)
      _ = _ := by dsimp [A]; ring

end PaperI.GaussWidths
