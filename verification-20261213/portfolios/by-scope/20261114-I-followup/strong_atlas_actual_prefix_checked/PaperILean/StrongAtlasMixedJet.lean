import PaperILean.StrongAtlasActualConstantColumn
import PaperILean.DerivativeAtlasGraphParameter
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

namespace PaperI.StrongAtlas

open Filter Function
open scoped Topology
open StrongAtlasActualConstantColumn

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual tangent derivative tensor of a parameterized germ is the
restriction of its joint tensor to the tangent directions. -/
theorem iteratedFDeriv_section_apply (S : E × Tangent → ℝ) (b : ℕ)
    (p : E) (v : Tangent) (m : Fin b → Tangent)
    (hS : ContDiffAt ℝ (b : ℕ) S (p,v)) :
    iteratedFDeriv ℝ b (fun w => S (p,w)) v m =
      iteratedFDeriv ℝ b S (p,v) (fun j => (0,m j)) := by
  let translate : E × Tangent → E × Tangent := fun q => (p+q.1,q.2)
  have htranslate : ContDiffAt ℝ b translate (0,v) := by
    exact (contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd
  have hS' : ContDiffAt ℝ b (S ∘ translate) (0,v) := by
    apply ContDiffAt.comp
    · simpa only [translate, add_zero] using hS
    · exact htranslate
  have htranslateD : iteratedFDeriv ℝ b (S ∘ translate) (0,v) =
      iteratedFDeriv ℝ b S (p,v) := by
    have he : translate = fun q => (p,0) + q := by
      funext q
      exact Prod.ext rfl (zero_add q.2).symm
    rw [he]
    change iteratedFDeriv ℝ b (fun q => S ((p,0) + q)) (0,v) = _
    rw [iteratedFDeriv_comp_add_left]
    congr 1
    exact Prod.ext (add_zero p) (zero_add v)
  obtain ⟨W,hW,hPt,hSW⟩ := hS'.contDiffOn' (m := (b : WithTop ℕ∞)) le_rfl (by simp)
  have hW' := hW.preimage (ContinuousLinearMap.inr ℝ E Tangent).continuous
  have hPt' : v ∈ (ContinuousLinearMap.inr ℝ E Tangent) ⁻¹' W := hPt
  have hsec := (ContinuousLinearMap.inr ℝ E Tangent).iteratedFDerivWithin_comp_right
    (by simpa only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] using hSW)
    hW.uniqueDiffOn hW'.uniqueDiffOn hPt' (i := b) le_rfl
  rw [iteratedFDerivWithin_of_isOpen b hW' hPt'] at hsec
  change _ = (iteratedFDerivWithin ℝ b (S ∘ translate) W (0,v)).compContinuousLinearMap _ at hsec
  rw [iteratedFDerivWithin_of_isOpen b hW hPt,htranslateD] at hsec
  have hh := congrArg (fun A' : Tangent[×b]→L[ℝ] ℝ => A' m) hsec
  have hfn : ((S ∘ translate) ∘ ⇑(ContinuousLinearMap.inr ℝ E Tangent)) =
      (fun w => S (p,w)) := by
    funext w
    change S (p+0,w) = S (p,w)
    rw [add_zero]
  rw [hfn] at hh
  simpa only [translate, ContinuousLinearMap.inr_apply, zero_add, Function.comp_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,add_zero] using hh



private theorem iteratedFDeriv_clm_const_at {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : X → Y →L[ℝ] ℝ} {p : X} {b : ℕ}
    (hQ : ContDiffAt ℝ b Q p) (m : Fin b → X) (a : Y) :
    iteratedFDeriv ℝ b (fun q => Q q a) p m = iteratedFDeriv ℝ b Q p m a := by
  let L : (Y →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ) a
  have h := L.iteratedFDeriv_comp_left hQ (i := b) le_rfl
  exact congrArg (fun Z : X[×b]→L[ℝ] ℝ => Z m) h

private theorem fderiv_iterated_apply_cons {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : X → ℝ) (p a : X) (b : ℕ) (m : Fin b → X)
    (hS : ContDiffAt ℝ ((b+1 : ℕ) : WithTop ℕ∞) S p) :
    fderiv ℝ (fun q => iteratedFDeriv ℝ b S q m) p a =
      iteratedFDeriv ℝ (b+1) S p (Fin.cons a m) := by
  have hT : DifferentiableAt ℝ (iteratedFDeriv ℝ b S) p :=
    (hS.iteratedFDeriv_right (by exact_mod_cast (show 1+b ≤ b+1 by omega))).differentiableAt le_rfl
  rw [fderiv_continuousMultilinear_apply_const_apply hT,
    iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons]



private theorem tensor_apply_contDiffAt {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℕ} {d : WithTop ℕ∞} {T : X → X[×b]→L[ℝ] ℝ} {p : X}
    (hT : ContDiffAt ℝ d T p) (m : Fin b → X) :
    ContDiffAt ℝ d (fun q => T q m) p := by
  let L : (X[×b]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ (X[×b]→L[ℝ] ℝ)).flipMultilinear m
  exact L.contDiff.contDiffAt.comp p hT

private theorem eventually_contDiffAt_of_finite {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : X → Y} {p : X} {b : ℕ} (hS : ContDiffAt ℝ b S p) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ b S q := by
  obtain ⟨U,hU,hPt,hSU⟩ := hS.contDiffOn'
    (m := (b : WithTop ℕ∞)) le_rfl (by simp)
  have hSU' : ContDiffOn ℝ b S U := by
    simpa only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] using hSU
  exact (hU.eventually_mem hPt).mono (fun q hq => hSU'.contDiffAt (hU.mem_nhds hq))

/-- Move the first direction to the last slot of the actual (b+1)-th
iterated derivative under finite real smoothness. No analyticity assumption
on a chosen external germ is used. -/
theorem iteratedFDeriv_cons_eq_snoc {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : X → ℝ) (p a : X) (b : ℕ) (m : Fin b → X)
    (hS : ContDiffAt ℝ ((b+1 : ℕ) : WithTop ℕ∞) S p) :
    iteratedFDeriv ℝ (b+1) S p (Fin.cons a m) =
      iteratedFDeriv ℝ (b+1) S p (Fin.snoc m a) := by
  induction b generalizing p with
  | zero =>
    have he : Fin.cons a m = Fin.snoc (α := fun _ : Fin (0+1) => X) m a := by
      funext i
      fin_cases i
      rfl
    rw [he]
  | succ b ih =>
    let w := m 0
    let m' := Fin.tail m
    have hN : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ((b+1 : ℕ) : WithTop ℕ∞) S q :=
      (eventually_contDiffAt_of_finite hS).mono (fun q hq =>
        hq.of_le (by exact_mod_cast Nat.le_succ (b+1)))
    have hswap : iteratedFDeriv ℝ (b+2) S p (Fin.cons a (Fin.cons w m')) =
        iteratedFDeriv ℝ (b+2) S p (Fin.cons w (Fin.cons a m')) := by
      let g : X → ℝ := fun q => iteratedFDeriv ℝ b S q m'
      have hg : ContDiffAt ℝ 2 g p :=
        tensor_apply_contDiffAt (hS.iteratedFDeriv_right (m := 2) (by
          exact_mod_cast (show 2 + b ≤ b+2 by omega))) m'
      have hgrewrite (a' : X) :
          (fun q => fderiv ℝ g q a') =ᶠ[𝓝 p]
            (fun q => iteratedFDeriv ℝ (b+1) S q (Fin.cons a' m')) :=
        hN.mono (fun q hq => fderiv_iterated_apply_cons S q a' b m' hq)
      have hs := hg.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
      have h1 := hs.eq a w
      have h2 (a' : X) :
          fderiv ℝ (fun q => fderiv ℝ g q a') p =
            (ContinuousLinearMap.apply ℝ ℝ a').comp (fderiv ℝ (fderiv ℝ g) p) := by
        have hd : DifferentiableAt ℝ (fderiv ℝ g) p :=
          (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
        exact ((ContinuousLinearMap.apply ℝ ℝ a').hasFDerivAt.comp p hd.hasFDerivAt).fderiv
      have h3 :
          fderiv ℝ (fun q => fderiv ℝ g q w) p a =
            fderiv ℝ (fun q => fderiv ℝ g q a) p w := by
        rw [h2,h2]
        exact h1
      rw [(hgrewrite w).fderiv_eq,(hgrewrite a).fderiv_eq] at h3
      rw [fderiv_iterated_apply_cons S p a (b+1) (Fin.cons w m') hS,
        fderiv_iterated_apply_cons S p w (b+1) (Fin.cons a m') hS] at h3
      exact h3
    have hRot : (fun q => iteratedFDeriv ℝ (b+1) S q (Fin.cons a m')) =ᶠ[𝓝 p]
        (fun q => iteratedFDeriv ℝ (b+1) S q (Fin.snoc m' a)) :=
      hN.mono (fun q hq => ih q m' hq)
    have hGrad := congrArg (fun D : X →L[ℝ] ℝ => D w) hRot.fderiv_eq
    dsimp only at hGrad
    rw [fderiv_iterated_apply_cons S p w (b+1) (Fin.cons a m') hS,
      fderiv_iterated_apply_cons S p w (b+1) (Fin.snoc m' a) hS] at hGrad
    calc
      _ = iteratedFDeriv ℝ (b+2) S p (Fin.cons w (Fin.cons a m')) := by
        simpa only [w,m',Fin.cons_self_tail] using hswap
      _ = iteratedFDeriv ℝ (b+2) S p (Fin.cons w (Fin.snoc m' a)) := hGrad
      _ = _ := by
        rw [Fin.cons_snoc_eq_snoc_cons]
        simp only [w,m',Fin.cons_self_tail]


private theorem fderiv_parameter_section_apply (S : E × Tangent → ℝ)
    (p r : E) (v : Tangent) (hS : DifferentiableAt ℝ S (p,v)) :
    fderiv ℝ (fun q => S (q,v)) p r = fderiv ℝ S (p,v) (r,0) := by
  let L : E →L[ℝ] E × Tangent := ContinuousLinearMap.inl ℝ E Tangent
  have hL : HasFDerivAt (fun q : E => (q,v)) L p := by
    convert (L.hasFDerivAt.add_const (0,v)) using 1
    funext q
    exact Prod.ext (add_zero q).symm (zero_add v).symm
  exact congrArg (fun D : E →L[ℝ] ℝ => D r) (hS.hasFDerivAt.comp p hL).fderiv

/-- The coefficient derivative of an actual fixed tangential tensor reads the
same tensor of the coefficient-direction derivative of the joint germ. -/
theorem fderiv_parameter_spatialTensor (S : E × Tangent → ℝ) (p r : E)
    (v : Tangent) (b : ℕ) (m : Fin b → Tangent)
    (hS : ContDiffAt ℝ ((b+1 : ℕ) : WithTop ℕ∞) S (p,v)) :
    fderiv ℝ (fun q => iteratedFDeriv ℝ b (fun w => S (q,w)) v m) p r =
      iteratedFDeriv ℝ b (fun w => fderiv ℝ (fun q => S (q,w)) p r) v m := by
  let V : Fin b → E × Tangent := fun j => (0,m j)
  let r' : E × Tangent := (r,0)
  have hSnear := eventually_contDiffAt_of_finite hS
  have hparam : ContinuousAt (fun q : E => (q,v)) p := continuousAt_id.prodMk continuousAt_const
  have hleft : (fun q => iteratedFDeriv ℝ b (fun w => S (q,w)) v m) =ᶠ[𝓝 p]
      (fun q => iteratedFDeriv ℝ b S (q,v) V) := by
    filter_upwards [hparam.eventually hSnear] with q hq
    exact iteratedFDeriv_section_apply S b q v m (hq.of_le (by exact_mod_cast Nat.le_succ b))
  rw [hleft.fderiv_eq]
  let T : E × Tangent → ℝ := fun q => iteratedFDeriv ℝ b S q V
  have hT : ContDiffAt ℝ 1 T (p,v) :=
    tensor_apply_contDiffAt (hS.iteratedFDeriv_right (by exact_mod_cast (show 1+b ≤ b+1 by omega))) V
  rw [fderiv_parameter_section_apply T p r v (hT.differentiableAt le_rfl)]
  rw [show fderiv ℝ T (p,v) r' = iteratedFDeriv ℝ (b+1) S (p,v) (Fin.cons r' V) from
    fderiv_iterated_apply_cons S (p,v) r' b V hS]
  rw [iteratedFDeriv_cons_eq_snoc S (p,v) r' b V hS]
  have hQ : ContDiffAt ℝ b (fderiv ℝ S) (p,v) := hS.fderiv_right (by
    exact_mod_cast (show b+1 ≤ b+1 by rfl))
  have hSmooth : ContDiffAt ℝ b (fun q => (fderiv ℝ S q) r') (p,v) :=
    hQ.clm_apply contDiffAt_const
  have hRight : (fun w => fderiv ℝ (fun q => S (q,w)) p r) =ᶠ[𝓝 v]
      (fun w => (fderiv ℝ S (p,w)) r') := by
    have hw : ContinuousAt (fun w : Tangent => (p,w)) v := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hw.eventually hSnear] with w hw
    exact fderiv_parameter_section_apply S p r w (hw.differentiableAt (by
      exact_mod_cast (show 1 ≤ b+1 by omega)))
  have hRightU : (fun w => fderiv ℝ (fun q => S (q,w)) p r) =ᶠ[𝓝[Set.univ] v]
      (fun w => (fderiv ℝ S (p,w)) r') := by simpa using hRight
  have hRightD := hRightU.iteratedFDerivWithin_eq (𝕜 := ℝ) hRight.self_of_nhds b
  simp only [iteratedFDerivWithin_univ] at hRightD
  rw [hRightD,
    iteratedFDeriv_section_apply (fun q => (fderiv ℝ S q) r') b p v m hSmooth,
    iteratedFDeriv_clm_const_at hQ V r',iteratedFDeriv_succ_apply_right,
    Fin.init_snoc,Fin.snoc_last]

/-- The same interchange for the manuscript's normalized spatial Taylor readout. -/
theorem fderiv_parameter_spatialTaylorCoeff (S : E × Tangent → ℝ) (p r : E)
    (i j : ℕ) (hS : ContDiffAt ℝ ((i+j+1 : ℕ) : WithTop ℕ∞) S (p,0)) :
    fderiv ℝ (fun q => spatialTaylorCoeff i j (fun v => S (q,v))) p r =
      spatialTaylorCoeff i j (fun v => fderiv ℝ (fun q => S (q,v)) p r) := by
  let T : E → ℝ := fun q => iteratedFDeriv ℝ (i+j) (fun v => S (q,v)) 0 (spatialSlots i j)
  let c : ℝ := (((i.factorial : ℝ) * (j.factorial : ℝ))⁻¹)
  have hT : DifferentiableAt ℝ T p := by
    have hI := DerivativeAtlasGraphParameter.contDiffAt_parameter_iteratedFDeriv S (p,0) 1 (i+j)
      (by simpa only [Nat.add_comm 1 (i+j)] using hS)
    have hJ := DerivativeAtlasGraphParameter.contDiffAt_tensor_apply_const hI (spatialSlots i j)
    exact (hJ.comp p (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt le_rfl
  have h := hT.hasFDerivAt.const_mul c
  change fderiv ℝ (fun q => c * T q) p r = _
  rw [h.fderiv]
  change c * fderiv ℝ T p r = _
  rw [show fderiv ℝ T p r = _ from fderiv_parameter_spatialTensor S p r 0 (i+j)
    (spatialSlots i j) hS]
  rfl

end PaperI.StrongAtlas
