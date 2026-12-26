import ThinGaussModels

/-! I911–915. On a full chart the slope is a constant plus a slope in
centered coordinates. The fixed affine change of variables intertwines
both first-order fields. Applying it again to the transported value of
v gives the two second-order estimates on the glued planar field. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set Metric Filter BoundedCharacteristic
open scoped Topology Classical

/-- The affine shear is invertible. This version of the chain rule also
handles the zero convention for Fréchet derivatives off their domain. -/
theorem pull_fderiv (a : ℝ) (o p : Plane) (f : Plane → ℝ) (v : Plane) :
    fderiv ℝ (fun x => f (modelCenterChart a o x)) p v =
    fderiv ℝ f (modelCenterChart a o p) (v.1-a*v.2,v.2) := by
  by_cases hf : DifferentiableAt ℝ f (modelCenterChart a o p)
  · exact congrArg (fun D : Plane →L[ℝ] ℝ => D v)
      (hf.hasFDerivAt.comp p (modelCenterChart_hasFDerivAt a o p)).fderiv
  have hn : ¬DifferentiableAt ℝ (fun x => f (modelCenterChart a o x)) p := by
    intro hp
    let i : Plane → Plane := fun y => (y.1+o.1+a*y.2,y.2+o.2)
    have hi : DifferentiableAt ℝ i (modelCenterChart a o p) := by unfold i; fun_prop
    have hpi : i (modelCenterChart a o p) = p := by
      ext <;> dsimp [i,modelCenterChart] <;> ring
    have he : (fun x => f (modelCenterChart a o x)) ∘ i = f := by
      funext y
      change f (modelCenterChart a o (i y)) = f y
      congr 1
      ext <;> dsimp [i,modelCenterChart] <;> ring
    rw [← hpi] at hp
    have h := hp.comp _ hi
    rw [he] at h
    exact hf h
  simp only [fderiv_zero_of_not_differentiableAt hn,fderiv_zero_of_not_differentiableAt hf,
    ContinuousLinearMap.zero_apply]

theorem pull_fields (a c : ℝ) (o p : Plane) (d d' g f : Plane → ℝ)
    (he : g =ᶠ[𝓝 p] fun x => c+f (modelCenterChart a o x))
    (hd : d p = a+d' (modelCenterChart a o p)) :
    originalNullRealDs g p = originalNullRealDs f (modelCenterChart a o p) ∧
    actualZ d g p = actualZ d' f (modelCenterChart a o p) := by
  have h (v : Plane) : fderiv ℝ g p v =
      fderiv ℝ f (modelCenterChart a o p) (v.1-a*v.2,v.2) := by
    rw [he.fderiv_eq,fderiv_const_add]
    exact pull_fderiv a o p f v
  constructor
  · change fderiv ℝ g p (1,0) = fderiv ℝ f _ (1,0)
    rw [h]
    simp
  · change fderiv ℝ g p (d p,1) = fderiv ℝ f _ (d' _,1)
    rw [h,hd]
    simp

def Rates (d : Plane → ℝ) (p : Plane) (L V : ℝ) : Prop :=
  let v := actualZ d d
  |originalNullRealDs d p| + |originalNullRealDs v p| + |actualZ d v p| ≤ L ∧ |v p| ≤ V

theorem pull_rates {a L V : ℝ} {o p : Plane} {d f : Plane → ℝ}
    (he : d =ᶠ[𝓝 p] fun x => a+f (modelCenterChart a o x))
    (hf : Rates f (modelCenterChart a o p) L V) : Rates d p L V := by
  obtain ⟨hu,hv⟩ := pull_fields a a o p d f d f he he.eq_of_nhds
  have he' : actualZ d d =ᶠ[𝓝 p] fun x => 0+actualZ f f (modelCenterChart a o x) := by
    filter_upwards [he.eventuallyEq_nhds] with x hx
    rw [zero_add]
    exact (pull_fields a a o x d f d f hx hx.eq_of_nhds).2
  obtain ⟨hy,hz⟩ := pull_fields a 0 o p d f (actualZ d d) (actualZ f f) he' he.eq_of_nhds
  unfold Rates
  dsimp only
  rw [hu,hy,hz,hv]
  exact hf

/-- For the same glued choice that gives the first-exit buffer, the
slope enjoys the two unaltered model bounds at every
point of the open domain, including overlaps. -/
theorem Buffered.rates {J K ι : Type} [TopologicalSpace K] [DiscreteTopology K]
    {k n : ℕ} {F : CoefficientSpace k} {L : Horizontal J K}
    {q : PhysicalSpace} {Q : PositiveFrame} {W : CoreOuterThresholds}
    {H M δ Ca Cp τ a U V Y : ℝ} {g : ι → Frame} {Z : ι → Box L (20*(1+M))}
    (hZ : Buffered F n q Q W H M δ Ca Cp τ a U V Y g Z)
    (c : J → Option K) (p : Plane) (hp : p ∈ outer Z c) :
    Rates (slope Z c) p V Y := by
  obtain ⟨i,hi,hp⟩ := hp
  obtain ⟨A,_,_,d,_,_,_,hsec,ho⟩ := hZ.model i
  have he : slope Z c =ᶠ[𝓝 p] fun x => g i 3 +
      actualSlope A.gamma (originalNullRealRestriction d)
        (modelCenterChart (g i 3) (tangentPoint (g i)) x) := by
    filter_upwards [on_nhds Z c hi hp] with x hx'
    change glued Z c x 3 = _
    rw [hx',hsec]
    exact originalFrameModelChart_slope _ _ _ _ _ _ x
  exact pull_rates he (ho p hp).2.2

#print axioms pull_fderiv
#print axioms pull_fields
#print axioms Rates
#print axioms pull_rates
#print axioms Buffered.rates
end PaperI.FullParentCore.Planar
