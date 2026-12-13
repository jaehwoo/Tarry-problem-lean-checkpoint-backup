import PaperILean.OriginalWideSeedNormalization
import PaperILean.PreparationMixedJets

namespace PaperI.WideRibbon

open Filter PaperI.CollarNet PaperI.Preparation
open scoped Topology
noncomputable section

private def directionDeriv (d : Bool) (f : Plane → ℝ) : Plane → ℝ := if d then derivY f else derivX f

private theorem directionDeriv_read {f : Plane → ℝ} {p : Plane} (h : DifferentiableAt ℝ f p) (d : Bool) :
    directionDeriv d f p = fderiv ℝ f p (axis d) := by
  cases d
  · have hl : HasDerivAt (fun x : ℝ => (x,p.2)) ((1,0):Plane) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (h.hasFDerivAt.comp_hasDerivAt p.1 hl).deriv
  · have hl : HasDerivAt (fun x : ℝ => (p.1,x)) ((0,1):Plane) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (h.hasFDerivAt.comp_hasDerivAt p.2 hl).deriv

private theorem directionDeriv_germ {f g : Plane → ℝ} {p : Plane} (h : f =ᶠ[𝓝 p] g) (d : Bool) :
    directionDeriv d f p = directionDeriv d g p := by
  cases d
  · exact (h.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto).deriv_eq
  · exact (h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto).deriv_eq

private theorem direction_tensor {f : Plane → ℝ} {p : Plane} {n : ℕ}
    (hf : ContDiffAt ℝ (n+1 : ℕ) f p) (v : Fin n → Bool) (d : Bool) :
    directionDeriv d (fun q => iteratedFDeriv ℝ n f q (axis ∘ v)) p =
      iteratedFDeriv ℝ (n+1) f p (axis ∘ Fin.cons d v) := by
  have hT : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) p :=
    (hf.iteratedFDeriv_right (m:=1) (by exact_mod_cast (show 1+n ≤ n+1 by omega))).differentiableAt le_rfl
  let E : (Plane[×n]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ (Plane[×n]→L[ℝ] ℝ)).flipMultilinear (axis ∘ v)
  have hd : DifferentiableAt ℝ (fun q => iteratedFDeriv ℝ n f q (axis ∘ v)) p :=
    E.differentiableAt.comp p hT
  have hcons : axis ∘ Fin.cons d v = Fin.cons (axis d) (axis ∘ v) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
  rw [directionDeriv_read hd, fderiv_continuousMultilinear_apply_const_apply hT,
    hcons, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]

private theorem smooth_lower_eventually {f : Plane → ℝ} {p : Plane} {n : ℕ}
    (hf : ContDiffAt ℝ (n+1 : ℕ) f p) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ n f q := by
  obtain ⟨U,hU,hp,hfU⟩ := hf.contDiffOn' (m:=(n : WithTop ℕ∞)) (by exact_mod_cast Nat.le_succ n) (by simp)
  have hUf : ContDiffOn ℝ n f U := by simpa using hfU
  exact (hU.eventually_mem hp).mono (fun q hq => hUf.contDiffAt (hU.mem_nhds hq))

private theorem horizontal_tensor (f : Plane → ℝ) (a : ℕ) (p : Plane) (hf : ContDiffAt ℝ a f p) :
    horizontalJet f a p = iteratedFDeriv ℝ a f p (fun _ => axis false) := by
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    have he : horizontalJet f a =ᶠ[𝓝 p] fun q => iteratedFDeriv ℝ a f q (axis ∘ (fun _ => false)) :=
      (smooth_lower_eventually hf).mono (fun q hq => ih q hq)
    rw [horizontalJet_succ]
    change directionDeriv false (horizontalJet f a) p = _
    rw [directionDeriv_germ he false, direction_tensor hf]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]

/-- The actual mixed derivative first applies the horizontal derivative `i`
times and then the longitudinal derivative `j` times. -/
def mixedAxisWord (i j : ℕ) (slot : Fin (i+j)) : Bool := decide (slot.val < j)

private theorem mixedAxisWord_zero (i : ℕ) : mixedAxisWord i 0 = fun _ => false := by
  funext slot
  simp [mixedAxisWord]

private theorem mixedAxisWord_succ (i j : ℕ) :
    mixedAxisWord i (j+1) = Fin.cons true (mixedAxisWord i j) := by
  funext slot
  refine Fin.cases ?_ (fun t => ?_) slot
  · simp [mixedAxisWord]
  · simp [mixedAxisWord,Fin.val_succ]

theorem mixedJet_eq_axisTensor (f : Plane → ℝ) (i j : ℕ) (p : Plane)
    (hf : ContDiffAt ℝ (i+j : ℕ) f p) :
    mixedJet f i j p = iteratedFDeriv ℝ (i+j) f p (axis ∘ mixedAxisWord i j) := by
  induction j generalizing p with
  | zero => simpa only [mixedJet_zero_right,mixedAxisWord_zero,Function.comp_def] using horizontal_tensor f i p hf
  | succ j ih =>
    have he : mixedJet f i j =ᶠ[𝓝 p] fun q =>
        iteratedFDeriv ℝ (i+j) f q (axis ∘ mixedAxisWord i j) :=
      (smooth_lower_eventually hf).mono (fun q hq => ih q hq)
    rw [mixedJet_succ_right]
    change directionDeriv true (mixedJet f i j) p = _
    rw [directionDeriv_germ he true, mixedAxisWord_succ]
    exact direction_tensor (n:=i+j) hf (mixedAxisWord i j) true

theorem mixedJet_eq_axisJet (f : Plane → ℝ) (i j : ℕ) (hf : ContDiffAt ℝ (i+j : ℕ) f 0) :
    mixedJet f i j 0 = axisJet f (i+j) (mixedAxisWord i j) := mixedJet_eq_axisTensor f i j 0 hf

theorem mixedAxisWord_counts (i j : ℕ) :
    horizontalCount (mixedAxisWord i j) = i ∧ verticalCount (mixedAxisWord i j) = j := by
  induction j with
  | zero => simp [mixedAxisWord_zero,horizontalCount,verticalCount]
  | succ j ih =>
    obtain ⟨hH,hV⟩ := ih
    constructor
    · rw [mixedAxisWord_succ]
      unfold horizontalCount
      rw [Finset.card_filter]
      change (∑ k : Fin (i+j+1), if Fin.cons (α:=fun _ => Bool) true (mixedAxisWord i j) k = false then 1 else 0) = i
      rw [Fin.sum_univ_succ (n:=i+j)]
      simpa only [Fin.cons_zero,Fin.cons_succ,Bool.true_eq_false,if_false,zero_add,
        Finset.sum_boole] using hH
    · rw [mixedAxisWord_succ]
      unfold verticalCount
      rw [Finset.card_filter]
      change (∑ k : Fin (i+j+1), if Fin.cons (α:=fun _ => Bool) true (mixedAxisWord i j) k = true then 1 else 0) = j+1
      rw [Fin.sum_univ_succ (n:=i+j)]
      simp only [Fin.cons_zero,Fin.cons_succ,if_true,Finset.sum_boole]
      rw [show (Finset.univ.filter fun k => mixedAxisWord i j k = true).card = j from hV, Nat.add_comm]
      simp

theorem axisCounts_total {n : ℕ} (v : Fin n → Bool) : horizontalCount v + verticalCount v = n := by
  simpa only [horizontalCount,verticalCount,Bool.not_eq_false,Finset.card_univ,Fintype.card_fin] using
    (Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.univ) (fun i => v i = false))

theorem axisJet_eq_mixedJet_of_counts {f : Plane → ℝ} {n i j : ℕ} (hn : n = i+j)
    (hf : ContDiffAt ℝ n f 0) (v : Fin n → Bool) (hH : horizontalCount v = i) (hV : verticalCount v = j) :
    axisJet f n v = mixedJet f i j 0 := by
  subst n
  classical
  let w := mixedAxisWord i j
  obtain ⟨hwH,hwV⟩ := mixedAxisWord_counts i j
  have hcard (b : Bool) : Fintype.card {a // v a = b} = Fintype.card {a // w a = b} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    cases b
    · exact hH.trans hwH.symm
    · exact hV.trans hwV.symm
  let e : (d : Bool) → {a // v a = d} ≃ {a // w a = d} := fun d => Fintype.equivOfCardEq (hcard d)
  let σ := Equiv.ofFiberEquiv e
  have he : (axis ∘ w) ∘ σ = axis ∘ v := by
    funext a
    exact congrArg axis (Equiv.ofFiberEquiv_map e a)
  unfold axisJet
  rw [← he, collarIteratedPerm hf le_rfl, mixedJet_eq_axisJet f i j hf]
  rfl

theorem mixedJet_operator_bound {N : ℕ} {f : Plane → ℝ} {A : ℝ}
    (hf : ContDiffAt ℝ N f 0) (hA : 0 ≤ A)
    (h : ∀ i j, i+j ≤ N → |mixedJet f i j 0| ≤ A) : JetLE N f 0 ((2:ℝ)^N*A) := by
  have hb : boundedWidth N f 1 A := by
    intro n hn v
    have he := axisJet_eq_mixedJet_of_counts (axisCounts_total v).symm
      (hf.of_le (coe_order_le hn)) v rfl rfl
    rw [one_pow,mul_one,he]
    exact h _ _ ((axisCounts_total v).trans_le hn)
  have hs : stretch 1 = ContinuousLinearMap.id ℝ Plane := by ext <;> simp [stretch]
  have hj := boundedWidth_norm (show (1:ℝ) ≤ 1 by rfl) hA hf hb
  simpa only [hs,ContinuousLinearMap.id_apply,Function.comp_id] using hj

theorem mixedJet_ribbonStretch {f : Plane → ℝ} {i j : ℕ} (w H : ℝ)
    (hf : ContDiffAt ℝ (i+j : ℕ) f 0) :
    mixedJet (f ∘ ribbonStretch w H) i j 0 = (w^i * H^j) * mixedJet f i j 0 := by
  have hfs : ContDiffAt ℝ (i+j : ℕ) f (ribbonStretch w H 0) := by rwa [map_zero]
  have hg := hfs.comp 0 (ribbonStretch w H).contDiff.contDiffAt
  obtain ⟨hH,hV⟩ := mixedAxisWord_counts i j
  rw [mixedJet_eq_axisJet _ i j hg, mixedJet_eq_axisJet _ i j hf,
    ribbonStretch_axisJet w H hf le_rfl, hH, hV]

theorem centered_parent_axes {N : ℕ} {f : Plane → ℝ} {A H : ℝ}
    (hf : ContDiffAt ℝ N f 0)
    (hp : ∀ j ≤ N, |mixedJet f 0 j 0| ≤ A*H)
    (hm : ∀ i j, 0 < i → i+j ≤ N → |mixedJet f i j 0| ≤ A) :
    (∀ n ≤ N, |axisJet f n (fun _ => true)| ≤ A*H) ∧
    ∀ n ≤ N, ∀ v : Fin n → Bool, (∃ i, v i = false) → |axisJet f n v| ≤ A := by
  constructor
  · intro n hn
    rw [axisJet_eq_mixedJet_of_counts (show n = 0+n by simp) (hf.of_le (coe_order_le hn))
      (fun _ => true) (by simp [horizontalCount]) (by simp [verticalCount])]
    exact hp n hn
  · intro n hn v hv
    rw [axisJet_eq_mixedJet_of_counts (axisCounts_total v).symm (hf.of_le (coe_order_le hn)) v rfl rfl]
    have hH : 0 < horizontalCount v := by
      obtain ⟨i,hi⟩ := hv
      exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact hm _ _ hH ((axisCounts_total v).trans_le hn)

end
end PaperI.WideRibbon
