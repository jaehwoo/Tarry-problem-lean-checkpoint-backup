import PaperILean.Nov17GaussVolumeSourceModel
import PaperILean.Nov17GaussAssignedPreparation
import PaperILean.Nov17GaussActualCovariance
import PaperILean.Nov17GaussWidthReadout

/-! The jointly prepared original physical derivative estimates give the
native scalar output intervals after literal rounding. -/

noncomputable section
namespace PaperI.GaussVolume

open Set Filter GaussAtlas GaussWidths CollarNet Preparation WideRibbon StrongAtlas StrongAtlasActualConstantColumn
open NormalFiltrationComplete
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open scoped Topology ContDiff

private theorem signed_centered_seed_translate (dir : Fin 4) (Γ : ℝ→ℝ) (u v : Plane) :
    signedGaussStripReadout dir Γ u+
      gaussShortDirection dir (shear (centeredGaussCenterline Γ u.2) v) =
        signedGaussStripReadout dir Γ (u+v) := by
  funext i
  by_cases hi : i=planarDirectionI dir
  · simp [signedGaussStripReadout,gaussShortDirection,shear,signedPlanarDecode,hi]
    ring
  · simp [signedGaussStripReadout,gaussShortDirection,shear,signedPlanarDecode,hi,centeredGaussCenterline]
    ring

private theorem shortDirection_contDiff (dir : Fin 4) (N : WithTop ℕ∞) :
    ContDiff ℝ N (gaussShortDirection dir) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i=planarDirectionI dir
  · simpa [gaussShortDirection,signedPlanarDecode,hi] using
      (contDiff_const.mul contDiff_snd : ContDiff ℝ N (fun u : Plane => planarDirectionSign dir*u.2))
  · simpa [gaussShortDirection,signedPlanarDecode,hi] using (contDiff_fst : ContDiff ℝ N (Prod.fst : Plane→ℝ))

private theorem mixedJet_add_center {f : Plane→ℝ} {u : Plane} {i j : ℕ} (c : ℝ)
    (hf : ContDiffAt ℝ (i+j : ℕ) f u) (hc : i+j≠0 ∨ c=0) :
    mixedJet (fun v => f (u+v)-c) i j 0 = mixedJet f i j u := by
  let F := fun v => f (u+v)
  let C := fun _ : Plane => -c
  have he : (fun v => f (u+v)-c)=F+C := by funext v; simp [F,C,sub_eq_add_neg]
  have hF : ContDiffAt ℝ (i+j : ℕ) F 0 := by
    have h : ContDiffAt ℝ (i+j : ℕ) f (u+0) := by simpa only [add_zero] using hf
    exact h.comp 0 (contDiffAt_const.add contDiffAt_id)
  rw [he,mixedJet_eq_axisTensor (F+C) i j 0 (hF.add (contDiffAt_const (c:=-c))),
    mixedJet_eq_axisTensor f i j u hf]
  change iteratedFDeriv ℝ (i+j) (fun v => F v+C v) 0 _ = _
  rw [iteratedFDeriv_add_apply' hF (show ContDiffAt ℝ (i+j : ℕ) C 0 from contDiffAt_const)]
  have hC : iteratedFDeriv ℝ (i+j) C 0 = 0 := by
    rcases hc with hn|rfl
    · exact congrFun (iteratedFDeriv_const_of_ne hn (-c)) 0
    · simp [C,iteratedFDeriv_zero_fun]
  rw [hC,add_zero]
  change iteratedFDeriv ℝ (i+j) (fun v => f (u+v)) 0 _ = _
  rw [iteratedFDeriv_comp_add_left (f:=f),add_zero]

private theorem factCoeff_factor_bound (i j : ℕ) : ((i.factorial:ℝ)*(j.factorial:ℝ))⁻¹≤1 :=
  inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos i) (by exact_mod_cast Nat.factorial_pos j))

/-- Physical width factors in their unrounded multiplication form. -/
def GaussScalarWidthAt (r i j : ℕ) (B L W v : ℝ) : Prop :=
  |v| *(W^j*L^i)≤B*(if r=0 then if j=0 then L else W else 1)

theorem GaussScalarWidthAt.le_radius {m r i j : ℕ} {B L W v : ℝ}
    (hL : 0<L) (hW : 0<W) (hn : r≠m-1) (h : GaussScalarWidthAt r i j B L W v) :
    |v|≤gaussPhysicalWidth m r i j B L W := by
  have hWj : 0<W^j := pow_pos hW _
  have hLi : 0<L^i := pow_pos hL _
  have hh : |v|≤B*(if r=0 then if j=0 then L else W else 1)/(W^j*L^i) :=
    (le_div_iff₀ (mul_pos hWj hLi)).2 h
  apply hh.trans_eq
  rw [gaussPhysicalWidth,if_neg hn]
  by_cases hr : r=0
  · simp only [hr,if_true]
    by_cases hj : j=0
    · subst j
      simp only [if_true,pow_zero,one_mul]
      rw [show 1-(i:ℝ)=1+ -(i:ℝ) by ring,Real.rpow_add hL,Real.rpow_one,Real.rpow_neg hL.le,Real.rpow_natCast]
      rw [div_eq_mul_inv,mul_assoc]
    · simp only [if_neg hj]
      rw [show 1-(j:ℝ)=1+ -(j:ℝ) by ring,Real.rpow_add hW,Real.rpow_one,Real.rpow_neg hL.le,
        Real.rpow_neg hW.le,Real.rpow_natCast,Real.rpow_natCast,div_eq_mul_inv,mul_inv]
      ring
  · simp only [if_neg hr,mul_one]
    rw [Real.rpow_neg hL.le,Real.rpow_neg hW.le,Real.rpow_natCast,Real.rpow_natCast,div_eq_mul_inv,mul_inv]
    ring

open private PaperI.GaussWidths.actualGaussScalar_contDiffAt
  from PaperILean.Nov17GaussActualAmplitudes in
theorem actual_rounded_gauss_scalar_widths {k m : ℕ} (hk : 1≤k) (hm : 2≤m)
    (F : CoefficientSpace k) (V : Set OriginalGaussPlane) (hV : IsOpen V)
    (b : OriginalGaussPlane→OriginalGaussPlane) (hb : ContinuousOn b V)
    (hReg : ∀ a∈V, b a∈originalGaussRegularRootSet F (m-1) (a 0) (a 1))
    (dir : Fin 4) (Γ : ℝ→ℝ) (u : Plane)
    (hΓ : ContDiffAt ℝ (2*k : ℕ) Γ u.2)
    (a : OriginalGaussPlane) (ha : a=signedGaussStripReadout dir Γ u) (haV : a∈V)
    (hκ : gaussRootNormalPivot F (m-1) a (b a)≠0) (hr : gaussRootFirstCurvature F (m-1) a (b a)≠0)
    (L W c B M : ℝ) (hW : 0<W) (hWL : W≤L) (hL : 1≤L) (hc : 0≤c) (hB : 0≤B) (hM : 0≤M)
    (hScalars : ∀ l : Fin k, ∀ i j : ℕ, i+j≤2*k →
      |mixedJet (gaussStripNormalReadout F b Γ dir (l.val+1)) i j u| *(W^i*L^j)≤B)
    (hPure : ∀ j : ℕ, 0<j → j≤2*k →
      |mixedJet (gaussStripNormalReadout F b Γ dir 0) 0 j u| *L^j≤M*L)
    (hMixed : ∀ i j : ℕ, 0 < i → i + j ≤ 2 * k →
      |mixedJet (gaussStripNormalReadout F b Γ dir 0) i j u| *(W^i*L^j)≤M*W)
    (p : Fin (2*k)→ℝ) (R : GaussDirectionIndex→ℝ)
    (hRound : ∀ j, |p j-stripCenterlineTaylor (2*k) Γ u.2 j|≤stripCenterlineMesh (2*k) L W c j) :
    let J := stoppedAtlasCoefficients k (originalUpperCoefficientPullback F
      (originalGaussLiftFrame (n:=m-1) F a (b a)))
    let d := finiteGaussStripData (2*k) (by omega) dir p R
    let Z := partitionBound (2*k)*(2:ℝ)^(2*k)*(((2*k).factorial:ℝ)*c+2)^(2*k)
    J∈physicalGaussSlice k (m-1) →
    ∀ r ≤ k, ∀ i j, i + j ≤ 2 * k →
      GaussScalarWidthAt r i j (((2:ℝ)^(2*k)+Z)*(B+M)) L W
      (spatialTaylorCoeff i j (fun t =>
        gaussScalarInSeed r (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
          (fixedGaussSeed k (2*k) d) (J,t))) := by
  intro J d Z hSlice
  let C0 := fun r => if r=0 then actualGaussScalar F b 0 a else 0
  let f := fun r (v : Tangent) => actualGaussScalar F b r (a+v)-C0 r
  let g := fun r => f r ∘ gaussShortDirection dir
  let old := centeredGaussCenterline Γ u.2
  let seed := taylor (2*k) (gaussRoundedRaw p)
  have hf (r) : ContDiffAt ℝ (2*k : ℕ) (f r) 0 := by
    have h : ContDiffAt ℝ (2*k : ℕ) (actualGaussScalar F b r) a := (PaperI.GaussWidths.actualGaussScalar_contDiffAt F V hV b hb hReg haV r).of_le
      (WithTop.coe_le_coe.mpr le_top)
    have h' : ContDiffAt ℝ (2*k : ℕ) (actualGaussScalar F b r) (a+(0:Tangent)) := by
      simpa only [add_zero] using h
    exact (h'.comp 0 (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const
  have hg (r) : ContDiffAt ℝ (2*k : ℕ) (g r) 0 := by
    have hz : gaussShortDirection dir 0=0 := by
      funext i
      by_cases hi : i=planarDirectionI dir <;>
        simp [gaussShortDirection,signedPlanarDecode,hi]
    exact (show ContDiffAt ℝ (2*k : ℕ) (f r) (gaussShortDirection dir 0) by rw [hz]; exact hf r).comp
      0 (shortDirection_contDiff dir _).contDiffAt
  have hSmoothRead (r) : ContDiffAt ℝ (2*k : ℕ) (gaussStripNormalReadout F b Γ dir r) u := by
    have hA : ContDiffAt ℝ (2*k : ℕ) (signedGaussStripReadout dir Γ) u := by
      apply contDiffAt_pi.mpr
      intro i
      by_cases hi : i=planarDirectionI dir
      · simpa [signedGaussStripReadout,signedPlanarDecode,hi] using
          (contDiffAt_const.mul contDiffAt_snd : ContDiffAt ℝ (2*k : ℕ) (fun v : Plane => planarDirectionSign dir*v.2) u)
      · simpa [signedGaussStripReadout,signedPlanarDecode,hi] using (hΓ.comp u contDiffAt_snd).add contDiffAt_fst
    have hS : ContDiffAt ℝ (2*k : ℕ) (actualGaussScalar F b r) a := (PaperI.GaussWidths.actualGaussScalar_contDiffAt F V hV b hb hReg haV r).of_le
      (WithTop.coe_le_coe.mpr le_top)
    have hB : ContDiffAt ℝ (2*k : ℕ) (actualGaussScalar F b r) (signedGaussStripReadout dir Γ u) := ha ▸ hS
    exact hB.comp u hA
  have hTrans (r i j : ℕ) (hij : i+j≤2*k) (h : i+j≠0 ∨ r≠0) :
      mixedJet (g r ∘ shear old) i j 0 = mixedJet (gaussStripNormalReadout F b Γ dir r) i j u := by
    have he : g r ∘ shear old = fun v => gaussStripNormalReadout F b Γ dir r (u+v)-C0 r := by
      funext v
      change actualGaussScalar F b r (a+gaussShortDirection dir (shear old v))-C0 r=_
      rw [ha,signed_centered_seed_translate]
      rfl
    rw [he]
    exact mixedJet_add_center (C0 r) ((hSmoothRead r).of_le (coe_order_le hij))
      (h.imp_right (fun hr => if_neg hr))
  obtain ⟨e,he,he0,hE,hNear⟩ := gauss_rounding_displacement_of_strip (N:=2*k) (J:=2*k) (T:=2*k)
    le_rfl le_rfl hW (hW.trans_le hWL) hc Γ u.2 hΓ p (fun j _ => hRound j)
  have hOld : ContDiffAt ℝ (2*k : ℕ) old 0 := centeredGaussCenterline_smooth hΓ
  have hOld0 : old 0=0 := by simp [old,centeredGaussCenterline]
  have hs : ContDiffAt ℝ (2*k : ℕ) seed 0 := (taylor_smooth (2*k) _ _).contDiffAt
  have hs0 : seed 0=0 := by simp [seed,taylor_center,gaussRoundedRaw]
  have hg0 : g 0 0=0 := by
    have hz : gaussShortDirection dir 0=0 := by
      funext i
      by_cases hi : i=planarDirectionI dir <;>
        simp [gaussShortDirection,signedPlanarDecode,hi]
    simp [g,f,C0,hz]
  obtain ⟨hPositive,hParentPure,hParentMixed⟩ := fixed_gauss_seed_widths (N:=2*k) (J:=2*k)
    (w:=W) (H:=L) (M:=M) (B:=B) (Q:=((2*k).factorial:ℝ)*c)
    le_rfl hW hWL hL hM hB (by positivity) hOld hOld0 hs hs0 he he0 hE hNear
    (fun l : Fin k => g (l.val+1)) (fun l => hg (l.val+1))
    (fun l i j hij => by rw [hTrans _ _ _ hij (Or.inr (by omega))]; exact hScalars l i j hij)
    (g 0) (hg 0) hg0
    (fun j hj hjK => by rw [hTrans 0 0 j (by omega) (Or.inl (by omega))]; exact hPure j hj hjK)
    (fun i j hi hij => by rw [hTrans 0 i j hij (Or.inl (by omega))]; exact hMixed i j hi hij)
  have hZ : 0≤Z := by dsimp [Z]; have := one_le_partitionBound (2*k); positivity
  intro r hrK i j hij
  let ψ := fixedGaussSeed k (2*k) d
  have hψ0 : ψ 0=0 := finiteGaussStripData_seed_centered _ _ _ _ _ _
  have hψ : ContinuousAt ψ 0 := by
    let I : Tangent→GaussJointInput k (GaussData (2*k)) := fun v => ((0,d),v)
    have hI : ContDiff ℝ 1 I := contDiff_const.prodMk contDiff_id
    exact (((readGaussSeed_polynomial_bound k (2*k) 1).1.comp hI).continuous).continuousAt
  have hGerm := actual_gauss_scalar_germ_in_fixed_seed (by omega : 1≤m-1) F V hV b hb hReg
    a haV hκ hr ψ hψ hψ0 hSlice r
  have hGerm' : (fun t => gaussScalarInSeed r (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
      ψ (J,t)) =ᶠ[𝓝 (0:Tangent)] f r ∘ ψ := hGerm
  unfold GaussScalarWidthAt
  rw [spatialTaylorCoeff_eq_of_germ _ _ hGerm',
    literal_rounded_gauss_scalar_row (k:=k) (by omega) dir p R (f r) ((hf r).of_le (coe_order_le hij)),
    abs_mul,abs_of_nonneg (by positivity)]
  have hFactor := mul_le_of_le_one_left (abs_nonneg (mixedJet (g r ∘ shear seed) j i 0)) (factCoeff_factor_bound i j)
  apply (mul_le_mul_of_nonneg_right hFactor (by positivity)).trans
  by_cases hr0 : r=0
  · subst r
    by_cases hj : j=0
    · subst j
      simp only [if_true,pow_zero,one_mul]
      exact (hParentPure i (by omega)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB) (by positivity))
          (by positivity))
    · simp only [if_true,if_neg hj]
      apply (hParentMixed j i (by omega) (by omega) (by omega)).trans
      have hZ' : Z≤(2:ℝ)^(2*k)+Z := le_add_of_nonneg_left (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul hZ' (le_add_of_nonneg_left hB) hM (by positivity)) hW.le
  · simp only [if_neg hr0,mul_one]
    let l : Fin k := ⟨r-1,by omega⟩
    have hl : l.val+1=r := by dsimp [l]; omega
    have hP := hPositive l j i (by omega) (by omega : i≤2*k)
    rw [hl] at hP
    have hZ' : Z≤(2:ℝ)^(2*k)+Z := le_add_of_nonneg_left (by positivity)
    exact hP.trans (mul_le_mul hZ' (le_add_of_nonneg_right hM) hB (by positivity))

end PaperI.GaussVolume
