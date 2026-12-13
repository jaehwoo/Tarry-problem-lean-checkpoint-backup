import PaperILean.OriginalWideRibbonActualWidths

/-! The vertical parent has independent mixed and pure amplitudes.
In short-first notation the physical widths are `w,H`, while the
ratio between the parent amplitudes may be `H^2/w`. The normalized
shear theorem depends on this amplitude ratio only through `1 ≤ R`. -/

noncomputable section
namespace PaperI.VerticalRibbon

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

theorem vertical_mixed_widths_of_seed {ι : Type*} {N : ℕ} {Q w H A B R : ℝ} {e : ℝ → ℝ}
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

theorem actual_fixed_vertical_widths {ι : Type*} {k N : ℕ} (hk : 1 ≤ k) (hN : k ≤ N)
    {M cs w H A B R : ℝ} (hcs : 0<cs) (hw : 0<w) (hH : 1 ≤ H) (hR : 1 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (old : ℝ → ℝ) (hOld : ContDiffAt ℝ N old 0) (hOld₀ : old 0=0)
    (hSeed : ∀ i : SeedOrder k, |iteratedDeriv (derivativeOrder i) old 0| *H^derivativeOrder i ≤ 
      M*w*H^countOrder i)
    (f : ι → Plane → ℝ) (hf : ∀ l, ContDiffAt ℝ N (f l) 0)
    (hbf : ∀ l i j, i+j ≤ N → |mixedJet (f l ∘ shear old) i j 0| *(w^i*H^j) ≤ B)
    (parent : Plane → ℝ) (hpf : ContDiffAt ℝ N parent 0)
    (hpPure : ∀ j ≤ N, |mixedJet (parent ∘ shear old) 0 j 0| *H^j ≤ A*R)
    (hpMixed : ∀ i j, 0 < i → i+j ≤ N → |mixedJet (parent ∘ shear old) i j 0| *(w^i*H^j) ≤ A) :
    ∃ a ∈ WideRibbon.seedGrid k M cs H,
      |rounded cs w H a (.inl ())-deriv old 0| *H ≤ cs*w ∧
      ∀ t : ℝ, |t| ≤ 1 →
        let P := fixedWideSeedPolynomial cs w H a t
        let q := fun z : ℝ => eval (fun _ : Fin 1 => z) P
        let C := partitionBound N * ((2:ℝ)^N*A) * (cs+1+2)^N
        (∀ l i j, i+j ≤ N → j ≤ k → |mixedJet (f l ∘ shear q) i j 0| *(w^i*H^j) ≤ 
          partitionBound N * ((2:ℝ)^N*B) * (cs+1+2)^N) ∧
        (∀ j ≤ k, |mixedJet (parent ∘ shear q) 0 j 0| *H^j ≤ ((2:ℝ)^N*A+C)*R) ∧
        ∀ i j, 0 < i → i+j ≤ N → j ≤ k → |mixedJet (parent ∘ shear q) i j 0| *(w^i*H^j) ≤ C := by
  obtain ⟨a,ha,e,he₀,he,hE,hOn⟩ := seedGrid_interpolate (N:=N) hk hcs hw hH
    (fun i => iteratedDeriv (derivativeOrder i) old 0) hSeed
  have hHpos : 0<H := by linarith
  obtain ⟨_,hJe⟩ := hOn 1 zero_le_one le_rfl
  simp only [one_mul] at hJe
  have hFirst : |iteratedDeriv 1 e 0| ≤ cs := by
    have ht := hJe 1 (show 1 ≤ N by omega)
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using ht
  have hRounded : |rounded cs w H a (.inl ())-deriv old 0| *H ≤ cs*w := by
    have hd := hE (.inl ())
    simp only [derivativeOrder,iteratedDeriv_one,pow_one] at hd
    simp only [iteratedDeriv_one] at hFirst
    rw [hd,abs_div,abs_mul,abs_of_pos hw,abs_of_pos hHpos] at hFirst
    exact (div_le_iff₀ hw).mp hFirst
  refine ⟨a,ha,hRounded,?_⟩
  intro t ht
  let P := fixedWideSeedPolynomial cs w H a t
  let q := fun z : ℝ => eval (fun _ : Fin 1 => z) P
  let shifted := fun z : ℝ => old z+w*e (z/H)+(t*w/H)*z
  let e' := fun z : ℝ => e z+t*z
  let Δ := fun z : ℝ => w*e' (z/H)
  have hqF : q = taylor k (fixedSeedDerivative cs w H a t) :=
    funext (fixedWideSeedPolynomial_eval cs w H a t)
  have hq : ContDiffAt ℝ N q 0 := hqF.symm ▸ (taylor_smooth k _ N).contDiffAt
  have hq₀ : q 0=0 := by rw [hqF,taylor_center,fixedSeedDerivative_zero]
  have hShift0 : shifted 0=0 := by simp [shifted,hOld₀,he₀]
  have hH₀ : (0:ℝ)/H=0 := by simp
  have heS : ContDiffAt ℝ N e ((0:ℝ)/H) := hH₀.symm ▸ he.contDiffAt
  have hShift : ContDiffAt ℝ N shifted 0 :=
    (hOld.add (contDiffAt_const.mul (heS.comp 0 (contDiffAt_id.div_const H)))).add
      (contDiffAt_const.mul contDiffAt_id)
  have hMatch := fixedWideSeedPolynomial_matching old e a t hHpos.ne' hw.ne' hOld₀ he₀ hOld he hN hE
  obtain ⟨he'₀,he',hJe'⟩ := seed_jet_add_linear he.contDiffAt he₀ hJe ht
  have hσ : ContDiffAt ℝ N (shear old) 0 :=
    (contDiffAt_fst.add (hOld.comp 0 contDiffAt_snd)).prodMk contDiffAt_snd
  have hS (z : Plane → ℝ) (hz : ContDiffAt ℝ N z 0) : ContDiffAt ℝ N (z ∘ shear old) 0 := by
    exact (show ContDiffAt ℝ N z (shear old 0) by simpa [shear,hOld₀] using hz).comp 0 hσ
  have hread (z : Plane → ℝ) (hz : ContDiffAt ℝ N z 0) (i j : ℕ) (hij : i+j ≤ N) (hj : j ≤ k) :
      mixedJet (z ∘ shear q) i j 0 = mixedJet ((z ∘ shear old) ∘ shear Δ) i j 0 := by
    have hs : (z ∘ shear old) ∘ shear Δ = z ∘ shear shifted := by
      have hAdd : (fun s => old s+Δ s)=shifted := by
        funext v
        dsimp [Δ,e',shifted]
        ring
      rw [Function.comp_assoc,shear_comp_add,hAdd]
    rw [hs]
    exact mixedJet_shear_seed_congr hq hShift hq₀ hShift0 hz hij
      (fun b hb => hMatch b (hb.trans hj))
  obtain ⟨hW,hPure,hMix⟩ := vertical_mixed_widths_of_seed he' he'₀ (by linarith) hJe' hw hH hR hA hB
    (fun l => f l ∘ shear old) (fun l => hS _ (hf l)) hbf (parent ∘ shear old) (hS _ hpf) hpPure hpMixed
  refine ⟨?_,?_,?_⟩
  · intro l i j hij hj
    rw [hread (f l) (hf l) i j hij hj]
    exact hW l i j hij
  · intro j hj
    rw [hread parent hpf 0 j (by omega) hj]
    exact hPure j (hj.trans hN)
  · intro i j hi hij hj
    rw [hread parent hpf i j hij hj]
    exact hMix i j hi hij

end PaperI.VerticalRibbon
