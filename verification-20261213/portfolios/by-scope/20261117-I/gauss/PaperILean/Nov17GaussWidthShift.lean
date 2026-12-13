import PaperILean.OriginalWideRibbonActualWidths
import PaperILean.OriginalWideRibbonAxisReadout

/-! Gauss-strip widths under one and the same fixed displacement.
The offset is centered, and for the parent the pure long budget is
allowed to be larger than the positive-short budget by `H/w`. -/

noncomputable section
namespace PaperI.GaussWidths

open Preparation CollarNet WideRibbon MvPolynomial NullSlice Set
open scoped Matrix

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

theorem gauss_mixed_widths_of_seed {ι : Type*} {N : ℕ} {Q w H A B R : ℝ} {e : ℝ → ℝ}
    (he : ContDiffAt ℝ N e 0) (he₀ : e 0 = 0) (hQ : 0 ≤ Q) (hje : JetLE N e 0 Q)
    (hw : 0 < w) (hH : 1 ≤ H) (hR : 1 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f : ι → Plane → ℝ) (hf : ∀ l, ContDiffAt ℝ N (f l) 0)
    (hbf : ∀ l i j, i+j ≤ N → |mixedJet (f l) i j 0| * (w^i*H^j) ≤ B)
    (parent : Plane → ℝ) (hpf : ContDiffAt ℝ N parent 0)
    (hpPure : ∀ j ≤ N, |mixedJet parent 0 j 0| * H^j ≤ A*R)
    (hpMixed : ∀ i j, 0 < i → i+j ≤ N → |mixedJet parent i j 0| * (w^i*H^j) ≤ A) :
    let σ := shear (fun z => w*e (z/H))
    let C := partitionBound N * ((2:ℝ)^N * A) * (Q+2)^N
    (∀ l i j, i+j ≤ N → |mixedJet (f l ∘ σ) i j 0| * (w^i*H^j) ≤
      partitionBound N * ((2:ℝ)^N * B) * (Q+2)^N) ∧
    (∀ j ≤ N, |mixedJet (parent ∘ σ) 0 j 0| * H^j ≤ ((2:ℝ)^N * A + C)*R) ∧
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
  have hpPure' (j : ℕ) (hj : j≤N) : |mixedJet p 0 j 0|≤A*R := by
    rw [ha parent hpf 0 j (by omega),pow_zero,one_mul]
    exact hpPure j hj
  have hpMixed' (i j : ℕ) (hi : 0 < i) (hij : i+j ≤ N) : |mixedJet p i j 0| ≤ A :=
    (ha parent hpf i j hij).trans_le (hpMixed i j hi hij)
  obtain ⟨hPp,hPm⟩ := centered_parent_axes hp hpPure' hpMixed'
  obtain ⟨hbounded,hpure,hmixed⟩ := normalized_widths_of_shift he he₀ hQ hje hR hA g hg hG p hp hPp hPm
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

/-- Bounds in the original physical units after fixing a polynomial
representative. Equality of its one-variable seed derivatives is needed
only through the longitudinal index of the chosen output. -/
theorem fixed_gauss_seed_widths {ι : Type*} {N J : ℕ}
    {w H M B Q : ℝ} {old seed e : ℝ → ℝ}
    (hN : J≤N) (hw : 0<w) (hWL : w≤H) (hH : 1≤H)
    (hM : 0≤M) (hB : 0≤B) (hQ : 0≤Q)
    (hOld : ContDiffAt ℝ N old 0) (hOld0 : old 0=0)
    (hSeed : ContDiffAt ℝ N seed 0) (hSeed0 : seed 0=0)
    (he : ContDiffAt ℝ N e 0) (he0 : e 0=0) (hE : JetLE N e 0 Q)
    (hNear : ∀ b≤J, iteratedDeriv b seed 0 =
      iteratedDeriv b (fun z => old z+w*e (z/H)) 0)
    (f : ι → Plane → ℝ) (hf : ∀ l, ContDiffAt ℝ N (f l) 0)
    (hF : ∀ l i j, i+j≤N → |mixedJet (f l ∘ shear old) i j 0| *(w^i*H^j)≤B)
    (parent : Plane → ℝ) (hP : ContDiffAt ℝ N parent 0) (hP0 : parent 0=0)
    (hPure : ∀ j, 0<j → j≤N → |mixedJet (parent ∘ shear old) 0 j 0| *H^j≤M*H)
    (hMix : ∀ i j : ℕ, 0 < i → i+j≤N → |mixedJet (parent ∘ shear old) i j 0| *(w^i*H^j)≤M*w) :
    let A := partitionBound N * (2:ℝ)^N * (Q+2)^N
    (∀ l i j, i+j≤N → j≤J → |mixedJet (f l ∘ shear seed) i j 0| *(w^i*H^j)≤A*B) ∧
    (∀ j≤J, |mixedJet (parent ∘ shear seed) 0 j 0| *H^j≤((2:ℝ)^N+A)*M*H) ∧
    (∀ (i j : ℕ), 0 < i → i+j≤N → j≤J →
      |mixedJet (parent ∘ shear seed) i j 0| *(w^i*H^j)≤A*M*w) := by
  intro A
  let delta := fun z : ℝ => w*e (z/H)
  let sumSeed := fun z : ℝ => old z + delta z
  have hHpos : 0<H := by linarith
  have hR : 1 ≤ H/w := (le_div_iff₀ hw).2 (by simpa using hWL)
  have hMW : 0≤M*w := mul_nonneg hM hw.le
  have he' : ContDiffAt ℝ N e ((0:ℝ)/H) := by simpa only [zero_div] using he
  have hδ : ContDiffAt ℝ N delta 0 := contDiffAt_const.mul (he'.comp 0 (contDiffAt_id.div_const _))
  have hs : ContDiffAt ℝ N sumSeed 0 := hOld.add hδ
  have hs0 : sumSeed 0=0 := by simp [sumSeed,delta,hOld0,he0]
  have hσ : ContDiffAt ℝ N (shear old) 0 :=
    (contDiffAt_fst.add (hOld.comp 0 contDiffAt_snd)).prodMk contDiffAt_snd
  have hsLocal (v : Plane → ℝ) (hv : ContDiffAt ℝ N v 0) :
      ContDiffAt ℝ N (v ∘ shear old) 0 := by
    exact (show ContDiffAt ℝ N v (shear old 0) by simpa [shear,hOld0] using hv).comp 0 hσ
  have hAmp : (M*w)*(H/w)=M*H := by field_simp; ring
  have hPold (j : ℕ) (hj : j≤N) : |mixedJet (parent ∘ shear old) 0 j 0| *H^j≤(M*w)*(H/w) := by
    rw [hAmp]
    by_cases h : 0<j
    · exact hPure j h hj
    · obtain rfl : j=0 := by omega
      simpa [Function.comp_apply,shear,hOld0,hP0] using (mul_nonneg hM hHpos.le)
  obtain ⟨hOut,hPpure,hPmixed⟩ := gauss_mixed_widths_of_seed he he0 hQ hE hw hH hR hMW hB
    (fun l => f l ∘ shear old) (fun l => hsLocal _ (hf l)) hF
    (parent ∘ shear old) (hsLocal _ hP) hPold hMix
  have hRead (v : Plane → ℝ) (hv : ContDiffAt ℝ N v 0) (i j : ℕ) (hij : i+j≤N) (hj : j≤J) :
      mixedJet (v ∘ shear seed) i j 0 = mixedJet ((v ∘ shear old) ∘ shear delta) i j 0 := by
    rw [Function.comp_assoc,shear_comp_add]
    exact mixedJet_shear_seed_congr hSeed hs hSeed0 hs0 hv hij
      (fun b hb => hNear b (hb.trans hj))
  refine ⟨?_,?_,?_⟩
  · intro l i j hij hj
    rw [hRead (f l) (hf l) i j hij hj]
    convert hOut l i j hij using 1
    unfold A
    ring
  · intro j hj
    rw [hRead parent hP 0 j (by omega) hj]
    convert hPpure j (hj.trans hN) using 1
    unfold A
    field_simp
    ring
  · intro i j hi hij hj
    rw [hRead parent hP i j hij hj]
    convert hPmixed i j hi hij using 1
    unfold A
    ring

/-- A centered polynomial whose derivative coordinates have been rounded
on the anisotropic meshes defines one bounded normalized displacement. -/
theorem gauss_raw_seed_displacement {J N : ℕ} (hJN : J≤N)
    {w H Q : ℝ} (hw : 0<w) (hH : 0<H) (hQ : 0≤Q)
    {old : ℝ → ℝ} (hOld : ContDiffAt ℝ N old 0) (hOld0 : old 0=0)
    (data : ℕ → ℝ) (hData0 : data 0=0)
    (hMesh : ∀ i≤J, |data i-iteratedDeriv i old 0| *H^i≤Q*w) :
    ∃ e : ℝ → ℝ, ContDiffAt ℝ N e 0 ∧ e 0=0 ∧ JetLE N e 0 Q ∧
      ∀ b≤J, iteratedDeriv b (taylor J data) 0 =
        iteratedDeriv b (fun z => old z+w*e (z/H)) 0 := by
  let err (i : ℕ) := data i-iteratedDeriv i old 0
  let e := taylor J (fun i => err i*H^i/w)
  have hEs : ContDiffAt ℝ N e 0 := (taylor_smooth _ _ _).contDiffAt
  have he0 : e 0=0 := by simp [e,err,taylor_center,hData0,hOld0]
  have hEJ : JetLE N e 0 Q := by
    intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    change |iteratedDeriv i (taylor J _) 0| ≤ Q
    rw [taylor_raw]
    split_ifs with hi
    · rw [abs_div,abs_mul,abs_of_pos hw,abs_of_nonneg (pow_nonneg hH.le _),div_le_iff₀ hw]
      exact hMesh i hi
    · simpa using hQ
  have hScale : (fun z : ℝ => w*e (z/H)) = taylor J err := by
    funext z
    unfold e taylor
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow]
    have hHi : H^i ≠ 0 := pow_ne_zero _ hH.ne'
    have hfi : (i.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨e,hEs,he0,hEJ,?_⟩
  intro b hb
  have hb' : b≤N := hb.trans hJN
  rw [taylor_raw,if_pos hb]
  change data b = iteratedDeriv b (old+fun z => w*e (z/H)) 0
  rw [hScale,iteratedDeriv_add (hOld.of_le (coe_order_le hb')) (taylor_smooth _ _ _).contDiffAt,
    taylor_raw,if_pos hb]
  dsimp [err]
  ring

end PaperI.GaussWidths
