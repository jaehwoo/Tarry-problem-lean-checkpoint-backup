import PaperILean.OriginalWideMixedAxes
import PaperILean.OriginalWideSeedTransfer

namespace PaperI.WideRibbon

open PaperI.CollarNet PaperI.Preparation
noncomputable section

private theorem phys_shear_contDiffAt {N : ℕ} {e : ℝ → ℝ} {f : Plane → ℝ} (w H : ℝ)
    (he : ContDiffAt ℝ N e 0) (he₀ : e 0 = 0) (hf : ContDiffAt ℝ N f 0) :
    ContDiffAt ℝ N (f ∘ shear (fun z => w*e (z/H))) 0 := by
  have hz : ContDiffAt ℝ N (fun z : ℝ => z/H) 0 := contDiffAt_id.div_const _
  have he' : ContDiffAt ℝ N e ((0:ℝ)/H) := by simpa only [zero_div]
  have hu : ContDiffAt ℝ N (fun z => w*e (z/H)) 0 := contDiffAt_const.mul (he'.comp 0 hz)
  have hu' : ContDiffAt ℝ N (fun z => w*e (z/H)) ((0:Plane).2) := hu
  have hσ : ContDiffAt ℝ N (shear (fun z => w*e (z/H))) 0 :=
    (contDiffAt_fst.add (hu'.comp 0 contDiffAt_snd)).prodMk contDiffAt_snd
  have hf' : ContDiffAt ℝ N f (shear (fun z => w*e (z/H)) 0) := by
    simpa [shear,he₀] using hf
  exact hf'.comp 0 hσ

private theorem phys_shear_conjugate {f : Plane → ℝ} {e : ℝ → ℝ} {w H : ℝ} (hH : H ≠ 0) :
    (f ∘ ribbonStretch w H) ∘ shear e = (f ∘ shear (fun z => w*e (z/H))) ∘ ribbonStretch w H := by
  funext x
  have ht : H * x.2 / H = x.2 := by field_simp
  change f (w*(x.1+e x.2),H*x.2) = f (w*x.1+w*e (H*x.2/H),H*x.2)
  rw [ht,mul_add]

theorem mixedJet_original_shear_readout {N i j : ℕ} {f : Plane → ℝ} {e : ℝ → ℝ} {w H : ℝ}
    (hH : H ≠ 0) (he : ContDiffAt ℝ N e 0) (he₀ : e 0 = 0) (hf : ContDiffAt ℝ N f 0)
    (hij : i+j ≤ N) :
    mixedJet ((f ∘ ribbonStretch w H) ∘ shear e) i j 0 =
      (w^i*H^j) * mixedJet (f ∘ shear (fun z => w*e (z/H))) i j 0 := by
  rw [phys_shear_conjugate hH]
  exact mixedJet_ribbonStretch w H ((phys_shear_contDiffAt w H he he₀ hf).of_le (coe_order_le hij))

/-- A centered displacement with bounded normalized jets preserves the prepared
mixed rows in the two actual ribbon lengths, including the parent amplitude. -/
theorem physical_mixed_widths_of_seed {ι : Type*} {N : ℕ} {Q w H A B : ℝ} {e : ℝ → ℝ}
    (he : ContDiffAt ℝ N e 0) (he₀ : e 0 = 0) (hQ : 0 ≤ Q) (hje : JetLE N e 0 Q)
    (hw : 0 < w) (hH : 1 ≤ H) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f : ι → Plane → ℝ) (hf : ∀ l, ContDiffAt ℝ N (f l) 0)
    (hbf : ∀ l i j, i+j ≤ N → |mixedJet (f l) i j 0| * (w^i*H^j) ≤ B)
    (parent : Plane → ℝ) (hpf : ContDiffAt ℝ N parent 0)
    (hpPure : ∀ j ≤ N, |mixedJet parent 0 j 0| * H^j ≤ A*H)
    (hpMixed : ∀ i j, 0 < i → i+j ≤ N → |mixedJet parent i j 0| * (w^i*H^j) ≤ A) :
    let σ := shear (fun z => w*e (z/H))
    let C := partitionBound N * ((2:ℝ)^N * A) * (Q+2)^N
    (∀ l i j, i+j ≤ N → |mixedJet (f l ∘ σ) i j 0| * (w^i*H^j) ≤
      partitionBound N * ((2:ℝ)^N * B) * (Q+2)^N) ∧
    (∀ j ≤ N, |mixedJet (parent ∘ σ) 0 j 0| * H^j ≤ ((2:ℝ)^N * A + C)*H) ∧
    ∀ i j, 0 < i → i+j ≤ N → |mixedJet (parent ∘ σ) i j 0| * (w^i*H^j) ≤ C := by
  let g (l : ι) := f l ∘ ribbonStretch w H
  let p := parent ∘ ribbonStretch w H
  have hx : 0 < H := by linarith
  have hs (h : Plane → ℝ) (hh : ContDiffAt ℝ N h 0) : ContDiffAt ℝ N (h ∘ ribbonStretch w H) 0 :=
    (show ContDiffAt ℝ N h (ribbonStretch w H 0) by rwa [map_zero]).comp 0 (ribbonStretch w H).contDiff.contDiffAt
  have ha (h : Plane → ℝ) (hh : ContDiffAt ℝ N h 0) (i j : ℕ) (hij : i+j≤N) :
      |mixedJet (h ∘ ribbonStretch w H) i j 0| = |mixedJet h i j 0| * (w^i*H^j) := by
    rw [mixedJet_ribbonStretch w H (hh.of_le (coe_order_le hij)),abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ w^i*H^j),mul_comm]
  have hg (l : ι) := hs (f l) (hf l)
  have hG (l : ι) : JetLE N (g l) 0 ((2:ℝ)^N*B) :=
    mixedJet_operator_bound (hg l) hB (fun i j hij => (ha (f l) (hf l) i j hij).trans_le (hbf l i j hij))
  have hp := hs parent hpf
  have hpPure' (j : ℕ) (hj : j≤N) : |mixedJet p 0 j 0|≤A*H := by
    rw [ha parent hpf 0 j (by omega),pow_zero,one_mul]
    exact hpPure j hj
  have hpMixed' (i j : ℕ) (hi : 0 < i) (hij : i+j ≤ N) : |mixedJet p i j 0| ≤ A :=
    (ha parent hpf i j hij).trans_le (hpMixed i j hi hij)
  obtain ⟨hPp,hPm⟩ := centered_parent_axes hp hpPure' hpMixed'
  obtain ⟨hbounded,hpure,hmixed⟩ := normalized_widths_of_shift he he₀ hQ hje hH hA g hg hG p hp hPp hPm
  have hread (h : Plane → ℝ) (hh : ContDiffAt ℝ N h 0) (i j : ℕ) (hij : i+j≤N) :
      |axisJet ((h ∘ ribbonStretch w H) ∘ shear e) (i+j) (mixedAxisWord i j)| =
      |mixedJet (h ∘ shear (fun z => w*e (z/H))) i j 0| * (w^i*H^j) := by
    have hn := hs _ (phys_shear_contDiffAt w H he he₀ hh)
    have hn' : ContDiffAt ℝ N ((h ∘ ribbonStretch w H) ∘ shear e) 0 :=
      (phys_shear_conjugate hx.ne').symm ▸ hn
    rw [← mixedJet_eq_axisJet _ i j (hn'.of_le (coe_order_le hij)),
      mixedJet_original_shear_readout hx.ne' he he₀ hh hij, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ w^i*H^j),mul_comm]
  refine ⟨?_,?_,?_⟩
  · intro l i j hij
    rw [← hread (f l) (hf l) i j hij]
    have hs := (iteratedFDeriv ℝ (i+j) (g l ∘ shear e) 0).le_opNorm
      (axis ∘ mixedAxisWord i j)
    exact (by simpa [axisJet,Real.norm_eq_abs] using hs :
      |axisJet (g l ∘ shear e) (i+j) (mixedAxisWord i j)| ≤ _).trans ((hbounded l).2 _ hij)
  · intro j hj
    rw [← one_mul (H^j),← pow_zero w,← hread parent hpf 0 j (by omega)]
    exact hpure _ (by omega) _
  · intro i j hi hij
    rw [← hread parent hpf i j hij]
    obtain ⟨hEq,_⟩ := mixedAxisWord_counts i j
    have hpos : 0 < horizontalCount (mixedAxisWord i j) := by rwa [hEq]
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
    exact hmixed _ hij _ ⟨x,(Finset.mem_filter.mp hx).2⟩

/-- A fixed sample tilt adds its normalized slope size to the jet budget. Its
physical displacement is the slope increment times `w/H`. -/
theorem seed_jet_add_linear {N : ℕ} {e : ℝ → ℝ} {Q R s : ℝ}
    (he : ContDiffAt ℝ N e 0) (he₀ : e 0 = 0) (hje : JetLE N e 0 Q) (hs : |s| ≤ R) :
    let d := fun z : ℝ => e z+s*z
    d 0 = 0 ∧ ContDiffAt ℝ N d 0 ∧ JetLE N d 0 (Q+R) := by
  let L : ℝ →L[ℝ] ℝ := s • ContinuousLinearMap.id ℝ ℝ
  have hL : ‖L‖ ≤ R := by
    apply ContinuousLinearMap.opNorm_le_bound L ((abs_nonneg _).trans hs)
    intro z
    change |s*z| ≤ R * |z|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have hS : ContDiffAt ℝ N L 0 := L.contDiff.contDiffAt
  have hLj : JetLE N L 0 R := JetLE.linear hL
  change e 0 + s*0 = 0 ∧ ContDiffAt ℝ N (fun z => e z + L z) 0 ∧
    JetLE N (fun z => e z + L z) 0 (Q+R)
  exact ⟨by simp only [he₀,mul_zero,add_zero],he.add hS,JetLE.add he hS hje hLj⟩

end
end PaperI.WideRibbon
