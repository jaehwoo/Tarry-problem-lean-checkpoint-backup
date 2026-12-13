import PaperILean.OriginalWideRibbonFixedSeed
import PaperILean.OriginalWidePhysicalWidths
import PaperILean.OriginalWideSeedMatch

/-! Use the same rounded seed for the literal prepared scalar and curvature
list, including the later finite sample of the first derivative. -/

noncomputable section
namespace PaperI.WideRibbon
open Preparation CollarNet MvPolynomial NullSlice Set
open scoped Matrix

theorem actual_fixed_wide_widths {ι : Type*} {k N : ℕ} (hk : 1 ≤ k) (hN : k ≤ N)
    {M cs w H A B : ℝ} (hcs : 0<cs) (hw : 0<w) (hH : 1 ≤ H) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (old : ℝ → ℝ) (hOld : ContDiffAt ℝ N old 0) (hOld₀ : old 0=0)
    (hSeed : ∀ i : SeedOrder k, |iteratedDeriv (derivativeOrder i) old 0| *H^derivativeOrder i ≤ 
      M*w*H^countOrder i)
    (f : ι → Plane → ℝ) (hf : ∀ l, ContDiffAt ℝ N (f l) 0)
    (hbf : ∀ l i j, i+j ≤ N → |mixedJet (f l ∘ shear old) i j 0| *(w^i*H^j) ≤ B)
    (parent : Plane → ℝ) (hpf : ContDiffAt ℝ N parent 0)
    (hpPure : ∀ j ≤ N, |mixedJet (parent ∘ shear old) 0 j 0| *H^j ≤ A*H)
    (hpMixed : ∀ i j, 0 < i → i+j ≤ N → |mixedJet (parent ∘ shear old) i j 0| *(w^i*H^j) ≤ A) :
    ∃ a ∈ seedGrid k M cs H,
      |rounded cs w H a (.inl ())-deriv old 0| *H ≤ cs*w ∧
      ∀ t : ℝ, |t| ≤ 1 →
        let P := fixedWideSeedPolynomial cs w H a t
        let q := fun z : ℝ => eval (fun _ : Fin 1 => z) P
        let C := partitionBound N * ((2:ℝ)^N*A) * (cs+1+2)^N
        (∀ l i j, i+j ≤ N → j ≤ k → |mixedJet (f l ∘ shear q) i j 0| *(w^i*H^j) ≤ 
          partitionBound N * ((2:ℝ)^N*B) * (cs+1+2)^N) ∧
        (∀ j ≤ k, |mixedJet (parent ∘ shear q) 0 j 0| *H^j ≤ ((2:ℝ)^N*A+C)*H) ∧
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
  obtain ⟨hW,hPure,hMix⟩ := physical_mixed_widths_of_seed he' he'₀ (by linarith) hJe' hw hH hA hB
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

end PaperI.WideRibbon
