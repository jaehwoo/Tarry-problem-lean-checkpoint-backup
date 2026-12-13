import PaperILean.CollarNetWhole
import PaperILean.StrongAtlasExternalCharacter

noncomputable section
namespace PaperI.CollarVolume

open CollarNet StrongAtlas StrongAtlasActualConstantColumn

def planeIn : Tangent →L[ℝ] CollarPlane :=
  (ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj 1)

def planeOut : CollarPlane →L[ℝ] Tangent :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ,ContinuousLinearMap.snd ℝ ℝ ℝ]

def tangentMap (S : Seed) : Tangent → Tangent :=
  planeOut ∘ S.map ∘ planeIn

theorem tangentMap_apply (S : Seed) (v : Tangent) :
    tangentMap S v = ![(S.map (v 0,v 1)).1,(S.map (v 0,v 1)).2] := by
  ext i
  fin_cases i <;> rfl

theorem tangentMap_center {S : Seed} (h : S.Centered) : tangentMap S 0=0 := by
  simp [tangentMap,Seed.centered_map h]

theorem tangentMap_smooth {S : Seed} {n : ℕ} (h : S.Smooth n) :
    ContDiffAt ℝ n (tangentMap S) 0 := by
  apply planeOut.contDiff.contDiffAt.comp
  exact (show ContDiffAt ℝ n S.map (planeIn 0) by rw [map_zero]; exact Seed.map_smooth h).comp 0
    planeIn.contDiff.contDiffAt

def collarMatrix (S : Seed) : Tangent →L[ℝ] Tangent :=
  planeOut.comp ((fderiv ℝ S.map 0).comp planeIn)

theorem tangentMap_derivative {S : Seed} (h : S.Smooth 1) :
    HasFDerivAt (tangentMap S) (collarMatrix S) 0 := by
  have hh := (Seed.map_smooth h).differentiableAt (by norm_num)
  have hp := hh.hasFDerivAt
  have hq : HasFDerivAt S.map (fderiv ℝ S.map 0) (planeIn 0) := by rwa [map_zero]
  exact planeOut.hasFDerivAt.comp 0 (hq.comp 0 planeIn.hasFDerivAt)

theorem collarMatrix_apply {S : Seed} (h : S.Smooth 1) (v : Tangent) :
    collarMatrix S v = ![deriv S.a 0*v 0+S.d 0*v 1,deriv S.b 0*v 0+v 1] := by
  have he := Seed.linear_part (n:=0) h (planeIn v)
  ext i
  fin_cases i
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem collarMatrix_det {S : Seed} (h : S.Smooth 1) :
    (tangentialMatrix (collarMatrix S)).det = S.jac 0 := by
  rw [Matrix.det_fin_two]
  simp [tangentialMatrix,collarMatrix_apply h,Pi.single_apply,Seed.jac]

theorem collarMatrix_equiv {S : Seed} (h : S.Smooth 1) (hJ : S.jac 0≠0) :
    ∃ M : Tangent ≃L[ℝ] Tangent,
      (M : Tangent →L[ℝ] Tangent)=collarMatrix S := by
  let L := (collarMatrix S).toLinearMap
  let b := Pi.basisFun ℝ (Fin 2)
  have he : LinearMap.toMatrix b b L = tangentialMatrix (collarMatrix S) := by
    ext i j
    simp [L,b,LinearMap.toMatrix_apply,tangentialMatrix]
  have hd : IsUnit (LinearMap.toMatrix b b L).det := by
    rw [he,collarMatrix_det h]
    exact isUnit_iff_ne_zero.mpr hJ
  exact ⟨(LinearEquiv.ofIsUnitDet hd).toContinuousLinearEquiv,rfl⟩

end PaperI.CollarVolume
