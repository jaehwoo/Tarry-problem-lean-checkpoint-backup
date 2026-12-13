import PaperILean.OriginalWideSeedWidths

/-! Return from normalized ribbon jets to the two physical widths; this
keeps horizontal and longitudinal order separate. -/

namespace PaperI.WideRibbon

open PaperI.CollarNet
open scoped BigOperators
noncomputable section

def ribbonStretch (w H : ℝ) : Plane →L[ℝ] Plane :=
  (w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (H • ContinuousLinearMap.snd ℝ ℝ ℝ)

def verticalCount {n : ℕ} (v : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => v i=true).card

theorem ribbonStretch_axisJet {N n : ℕ} {f : Plane → ℝ} (w H : ℝ)
    (hf : ContDiffAt ℝ N f 0) (hn : n ≤ N) (v : Fin n → Bool) :
    axisJet (f ∘ ribbonStretch w H) n v =
      (w^horizontalCount v * H^verticalCount v) * axisJet f n v := by
  classical
  have hfs : ContDiffAt ℝ N f (ribbonStretch w H 0) := by rwa [map_zero]
  have h := congrArg (fun T : Plane [×n]→L[ℝ] ℝ => T (axis ∘ v))
    (linear_pre_iterated (ribbonStretch w H) hfs hn)
  change axisJet (f ∘ ribbonStretch w H) n v =
    iteratedFDeriv ℝ n f (ribbonStretch w H 0) (fun i => ribbonStretch w H (axis (v i))) at h
  rw [h,map_zero]
  have ha (i : Fin n) : ribbonStretch w H (axis (v i)) =
      ((if v i=false then w else 1) * (if v i=true then H else 1)) • axis (v i) := by
    cases hv : v i <;> simp [ribbonStretch,hv,axis]
  simp_rw [ha, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
  simp [horizontalCount,verticalCount,axisJet,Function.comp_def]

/-- In raw `(ξ,τ)` coordinates, a normalized short shear `e` becomes
`ξ ↦ ξ+w e(τ/H)`. The full jet scales by the two physical lengths. -/
theorem original_shear_normalized_readout {N n : ℕ} {f : Plane → ℝ} {e : ℝ → ℝ} {w H : ℝ}
    (hH : H ≠ 0) (hf : ContDiffAt ℝ N (f ∘ shear (fun t => w * e (t/H))) 0)
    (hn : n ≤ N) (v : Fin n → Bool) :
    axisJet ((f ∘ ribbonStretch w H) ∘ shear e) n v =
      (w^horizontalCount v * H^verticalCount v) *
        axisJet (f ∘ shear (fun t => w * e (t/H))) n v := by
  have hg : (f ∘ ribbonStretch w H) ∘ shear e =
      (f ∘ shear (fun t => w * e (t/H))) ∘ ribbonStretch w H := by
    funext x
    have ht : H * x.2 / H = x.2 := by field_simp
    change f (w*(x.1+e x.2),H*x.2) = f (w*x.1+w*e (H*x.2/H),H*x.2)
    rw [ht,mul_add]
  rw [hg,ribbonStretch_axisJet w H hf hn]

end
end PaperI.WideRibbon
