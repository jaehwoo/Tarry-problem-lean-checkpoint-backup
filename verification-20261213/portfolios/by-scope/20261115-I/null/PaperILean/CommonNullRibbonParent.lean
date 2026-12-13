import PaperILean.CommonNullGraphOperations
import PaperILean.CommonNullParabolicParent
import PaperILean.ModerateCorridorWhole

/-! The parent coframe derivatives in actual ribbon coordinates, with
separate control for the two axes on a single algebraic pullback. -/

namespace PaperI.CommonNullAssignment

open Set
open scoped ContDiff
open PaperI.BoundedCharacteristic (Plane)
open PaperI.ModerateCorridor PaperI.Preparation

noncomputable section

def ribbonParentHorizontal (f : Plane → ℝ) (q : Plane) : ℝ := fderiv ℝ f q (1,0)

def ribbonParentVertical (f d : Plane → ℝ) (Γ : ℝ → ℝ) (q : Plane) : ℝ :=
  fderiv ℝ f q (d q,1)+(deriv Γ q.2-d q)*ribbonParentHorizontal f q

theorem ribbonParentHorizontal_eq {f : Plane → ℝ} {Γ : ℝ → ℝ} {q : Plane}
    (hf : DifferentiableAt ℝ f (point Γ q)) :
    derivY (f ∘ point Γ) q = ribbonParentHorizontal f (point Γ q) := by
  have h : HasDerivAt (fun t => point Γ (q.1,t)) (1,0) q.2 :=
    ((hasDerivAt_id q.2).const_add (Γ q.1)).prodMk (hasDerivAt_const q.2 q.1)
  exact (hf.hasFDerivAt.comp_hasDerivAt q.2 h).deriv

theorem ribbonParentVertical_eq {f d : Plane → ℝ} {Γ : ℝ → ℝ} {q : Plane}
    (hf : DifferentiableAt ℝ f (point Γ q)) (hΓ : DifferentiableAt ℝ Γ q.1) :
    derivX (f ∘ point Γ) q = ribbonParentVertical f d Γ (point Γ q) := by
  have h : HasDerivAt (fun z => point Γ (z,q.2)) (deriv Γ q.1,1) q.1 :=
    (hΓ.hasDerivAt.add_const q.2).prodMk (hasDerivAt_id q.1)
  have he : HasDerivAt (fun z => f (point Γ (z,q.2)))
      (fderiv ℝ f (point Γ q) (deriv Γ q.1,1)) q.1 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq q.1 h (by cases q; rfl)
  change deriv (fun z => f (point Γ (z,q.2))) q.1 = _
  rw [he.deriv]
  let p := point Γ q
  have hV : (deriv Γ q.1,1) = (d p,1) + (deriv Γ q.1-d p) • ((1,0) : Plane) := by
    apply Prod.ext
    · simp [smul_eq_mul]
    · simp [smul_eq_mul]
  rw [hV]
  simp only [map_add,map_smul,smul_eq_mul]
  rfl

theorem ribbonParentVertical_bound {f d : Plane → ℝ} {Γ : ℝ → ℝ} {q : Plane} {U H : ℝ}
    (hy : |fderiv ℝ f (point Γ q) (1,0)|≤U)
    (hz : |fderiv ℝ f (point Γ q) (d (point Γ q),1)|≤U)
    (hH : |deriv Γ q.1-d (point Γ q)|≤H) :
    |ribbonParentVertical f d Γ (point Γ q)|≤U*(1+H) := by
  have hU : 0≤U := (abs_nonneg _).trans hy
  let p := point Γ q
  change |fderiv ℝ f p (d p,1)+(deriv Γ q.1-d p)*fderiv ℝ f p (1,0)|≤U*(1+H)
  calc
    _ ≤ |fderiv ℝ f p (d p,1)| + |(deriv Γ q.1-d p)*fderiv ℝ f p (1,0)| := abs_add_le _ _
    _ ≤ U+H*U := by
      rw [abs_mul]
      exact add_le_add hz (mul_le_mul hH hy (abs_nonneg _) ((abs_nonneg _).trans hH))
    _ = _ := by ring

theorem ribbonParentFields_realize {σ : Type} {J : Set ((σ ⊕ Fin 3) → ℝ)}
    {p : σ → ℝ} {a b w : ℝ} {f d : Plane → ℝ} {Γ : ℝ → ℝ}
    (hRead : GoodStrips.RealizesOn J p (f ∘ point Γ) (ribbonParams a b w))
    (hf : ∀ q∈ribbonParams a b w,DifferentiableAt ℝ f (point Γ q))
    (hΓ : ∀ z∈Ioo a b,DifferentiableAt ℝ Γ z) :
    GoodStrips.RealizesOn (GoodStrips.partialGraph false J) p
      (ribbonParentHorizontal f ∘ point Γ) (ribbonParams a b w) ∧
    GoodStrips.RealizesOn (GoodStrips.partialGraph true J) p
      (ribbonParentVertical f d Γ ∘ point Γ) (ribbonParams a b w) := by
  have ho : IsOpen (ribbonParams a b w) := isOpen_Ioo.prod isOpen_Ioo
  refine ⟨?_,?_⟩
  · intro q hq z
    rw [GoodStrips.partialGraph_realizesOn ho hRead false q hq]
    simp only [Bool.false_eq_true,if_false,Function.comp_apply,ribbonParentHorizontal_eq (hf _ hq)]
  · intro q hq z
    rw [GoodStrips.partialGraph_realizesOn ho hRead true q hq]
    simp only [if_true,Function.comp_apply,ribbonParentVertical_eq (d:=d) (hf _ hq) (hΓ _ hq.1)]

theorem ribbonParentFields_contDiffOn {f d : Plane → ℝ} {Γ : ℝ → ℝ} {E : Set Plane}
    {a b w : ℝ} (hE : IsOpen E) (hf : ContDiffOn ℝ ∞ f E) (hΓ : ContDiffOn ℝ ∞ Γ (Ioo a b))
    (hMap : MapsTo (point Γ) (ribbonParams a b w) E) :
    ContDiffOn ℝ ∞ (ribbonParentHorizontal f ∘ point Γ) (ribbonParams a b w) ∧
    ContDiffOn ℝ ∞ (ribbonParentVertical f d Γ ∘ point Γ) (ribbonParams a b w) := by
  have hp : ContDiffOn ℝ ∞ (point Γ) (ribbonParams a b w) := by
    have h := hΓ.comp contDiff_fst.contDiffOn
      (show MapsTo Prod.fst (ribbonParams a b w) (Ioo a b) from fun _ h => h.1)
    exact (h.add contDiff_snd.contDiffOn).prodMk contDiff_fst.contDiffOn
  have h := hf.comp hp hMap
  have ho : IsOpen (ribbonParams a b w) := isOpen_Ioo.prod isOpen_Ioo
  have hF (q : Plane) (hq : q∈ribbonParams a b w) : DifferentiableAt ℝ f (point Γ q) :=
    (hf.contDiffAt (hE.mem_nhds (hMap hq))).differentiableAt (by simp)
  refine ⟨(contDiffOn_derivY ho h).congr ?_,(contDiffOn_derivX ho h).congr ?_⟩
  · intro q hq
    exact (ribbonParentHorizontal_eq (hF q hq)).symm
  · intro q hq
    exact (ribbonParentVertical_eq (d:=d) (hF q hq)
      ((hΓ.contDiffAt (isOpen_Ioo.mem_nhds hq.1)).differentiableAt (by simp))).symm

theorem ribbonParent_centered_bound {f d : Plane → ℝ} {Γ : ℝ → ℝ} {a b w R h U : ℝ}
    (hab : a<b) (hR : 0<R) (hRw : R≤w) (hh : 0≤h) (hU : 0≤U)
    (hΓ : ∀ z∈Ioo a b,DifferentiableAt ℝ Γ z)
    (hres : ∀ z∈Ioo a b,|deriv Γ z-d (Γ z,z)|≤2*h)
    (hf : ∀ q∈ribbonParams a b R,DifferentiableAt ℝ f (point Γ q) ∧
      |fderiv ℝ f (point Γ q) (1,0)|≤U ∧ |fderiv ℝ f (point Γ q) (d (point Γ q),1)|≤U) :
    ∀ q∈ribbonParams a b R,
      |f (point Γ q)-f (point Γ ((a+b)/2,0))|≤4*U*geomLength w (b-a) h := by
  intro q hq
  let s₀ := (a+b)/2
  have hs₀ : s₀∈Ioo a b := ⟨by dsimp [s₀]; linarith,by dsimp [s₀]; linarith⟩
  have hz : (0:ℝ)∈Ioo (-R) R := ⟨by linarith,hR⟩
  have hv (s : ℝ) (hs : s∈Ioo a b) :
      HasDerivAt (fun r => f (point Γ (r,0)))
        (ribbonParentVertical f d Γ (point Γ (s,0))) s := by
    have hp : (s,0)∈ribbonParams a b R := ⟨hs,hz⟩
    have h : HasDerivAt (fun r => point Γ (r,0)) (deriv Γ s,1) s :=
      ((hΓ s hs).hasDerivAt.add_const 0).prodMk (hasDerivAt_id s)
    have he := (hf _ hp).1.hasFDerivAt.comp_hasDerivAt_of_eq s h rfl
    have he' := ribbonParentVertical_eq (d:=d) (hf _ hp).1 (hΓ s hs)
    change deriv (fun r => f (point Γ (r,0))) s = _ at he'
    exact he.deriv.symm.trans he' ▸ he
  have hVB (s : ℝ) (hs : s∈Ioo a b) : ‖deriv (fun r => f (point Γ (r,0))) s‖≤U*(1+2*h) := by
    rw [(hv s hs).deriv,Real.norm_eq_abs]
    have hp : (s,0)∈ribbonParams a b R := ⟨hs,hz⟩
    apply ribbonParentVertical_bound (hf _ hp).2.1 (hf _ hp).2.2
    simpa only [point,add_zero] using hres s hs
  have ht (t : ℝ) (ht : t∈Ioo (-R) R) :
      HasDerivAt (fun r => f (point Γ (q.1,r))) (fderiv ℝ f (point Γ (q.1,t)) (1,0)) t := by
    have hp : (q.1,t)∈ribbonParams a b R := ⟨hq.1,ht⟩
    have h : HasDerivAt (fun r => point Γ (q.1,r)) (1,0) t :=
      ((hasDerivAt_id t).const_add (Γ q.1)).prodMk (hasDerivAt_const t q.1)
    exact (hf _ hp).1.hasFDerivAt.comp_hasDerivAt_of_eq t h rfl
  have hTB (t : ℝ) (ht₀ : t∈Ioo (-R) R) : ‖deriv (fun r => f (point Γ (q.1,r))) t‖≤U := by
    rw [(ht t ht₀).deriv,Real.norm_eq_abs]
    exact (hf (q.1,t) ⟨hq.1,ht₀⟩).2.1
  have hTrans := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht₀ => (ht t ht₀).differentiableAt) hTB (convex_Ioo (-R) R) hz hq.2
  have hs := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hv s hs).differentiableAt) hVB (convex_Ioo a b) hs₀ hq.1
  simp only [Real.norm_eq_abs,sub_zero] at hTrans hs
  have hT : |q.2|≤w := (abs_lt.mpr hq.2).le.trans hRw
  have hS : |q.1-s₀|≤b-a := abs_le.mpr ⟨by linarith [hq.1.1,hs₀.2],by linarith [hq.1.2,hs₀.1]⟩
  have hLw : w≤geomLength w (b-a) h := le_max_left ..
  have hLH : b-a≤geomLength w (b-a) h := (le_max_left ..).trans (le_max_right ..)
  have hLh : h*(b-a)≤geomLength w (b-a) h := (le_max_right ..).trans (le_max_right ..)
  change |f (point Γ q)-f (point Γ (s₀,0))|≤_
  have hEq : f (point Γ q)-f (point Γ (s₀,0)) =
      (f (point Γ q)-f (point Γ (q.1,0)))+(f (point Γ (q.1,0))-f (point Γ (s₀,0))) := by ring
  rw [hEq]
  have hTrans' : |f (point Γ q)-f (point Γ (q.1,0))|≤U*|q.2| := by
    simpa only [Prod.mk.eta] using hTrans
  calc
    _ ≤ |f (point Γ q)-f (point Γ (q.1,0))|+|f (point Γ (q.1,0))-f (point Γ (s₀,0))| := abs_add_le _ _
    _ ≤ U*w+U*(1+2*h)*(b-a) := add_le_add
      (hTrans'.trans (mul_le_mul_of_nonneg_left hT hU))
      (hs.trans (mul_le_mul_of_nonneg_left hS (by positivity)))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hLw hU,
        mul_le_mul_of_nonneg_left hLH hU,mul_le_mul_of_nonneg_left hLh hU]

end

end PaperI.CommonNullAssignment
