import PaperILean.PaperIIRelativeSeedGrids
import PaperILean.PaperIIOrdinaryScalarWidths
import PaperILean.PolynomialLineTaylor
import PaperILean.OriginalNormalImplicitFunction
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Paper II II4695–4703. Finite differentiation at the original evaluation
point keeps each transverse derivative when rounding the external seed. -/

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace PaperII.RelativeSeedGridsWhole

open PaperI.Preparation
open PaperII.RelativeSeedGrids

abbrev Plane := ℝ × ℝ

/-- The difference of the actual and rounded seeds changes only the transverse coordinate. -/
def shear (d : ℝ → ℝ) (p : Plane) : Plane := (p.1, p.2 + d p.1)

private theorem derivX_germ {f g : Plane → ℝ} {p : Plane} (h : f =ᶠ[𝓝 p] g) :
    derivX f p = derivX g p :=
  (h.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto).deriv_eq

private theorem derivY_germ {f g : Plane → ℝ} {p : Plane} (h : f =ᶠ[𝓝 p] g) :
    derivY f p = derivY g p :=
  (h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto).deriv_eq

private theorem derivX_read {f : Plane → ℝ} {p : Plane} (hf : DifferentiableAt ℝ f p) :
    derivX f p = fderiv ℝ f p (1,0) :=
  (hf.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

private theorem derivY_read {f : Plane → ℝ} {p : Plane} (hf : DifferentiableAt ℝ f p) :
    derivY f p = fderiv ℝ f p (0,1) :=
  (hf.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

private theorem partial_commute {U : Set Plane} (ho : IsOpen U) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {p : Plane} (hp : p ∈ U) :
    derivX (derivY f) p = derivY (derivX f) p := by
  have hsm := hf.contDiffAt (ho.mem_nhds hp)
  have hs : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hsmBound : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by exact mod_cast (show (1 : WithTop ℕ∞) + 1 ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) from by norm_cast)
  have hff : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hsm.fderiv_right (m := 1) hsmBound).differentiableAt le_rfl
  have hev (v : Plane) : HasFDerivAt (fun q => fderiv ℝ f q v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hff.hasFDerivAt
  have hY : derivY f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (0,1) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact derivY_read ((hf.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp))
  have hX : derivX f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (1,0) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    exact derivX_read ((hf.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp))
  rw [derivX_germ hY, derivY_germ hX, derivX_read (hev (0,1)).differentiableAt,
    derivY_read (hev (1,0)).differentiableAt, (hev (0,1)).fderiv, (hev (1,0)).fderiv]
  exact (hsm.isSymmSndFDerivAt hs).eq (1,0) (0,1)

private theorem horizontal_of_mixed {U : Set Plane} (ho : IsOpen U) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (a b : ℕ) :
    EqOn (derivX (mixedJet f a b)) (mixedJet f (a+1) b) U := by
  induction b with
  | zero =>
    intro p _
    simp [horizontalJet_succ]
  | succ b ih =>
    intro p hp
    rw [mixedJet_succ_right, mixedJet_succ_right,
      partial_commute ho (contDiffOn_mixedJet ho hf a b) hp]
    exact derivY_germ (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,ho.mem_nhds hp,ih⟩)

private theorem vertical_axis {f : Plane → ℝ} (b : ℕ) :
    derivY^[b] f = fun p => iteratedDeriv b (fun y => f (p.1,y)) p.2 := by
  funext p
  simpa [horizontalJet_zero] using mixedJet_eq_iteratedDeriv f 0 b p

private theorem vertical_shear (f : Plane → ℝ) (d : ℝ → ℝ) (b : ℕ) :
    derivY^[b] (f ∘ shear d) = (derivY^[b] f) ∘ shear d := by
  funext p
  rw [vertical_axis, vertical_axis]
  change iteratedDeriv b (fun y => f (p.1,y + d p.1)) p.2 =
    iteratedDeriv b (fun y => f (p.1,y)) (p.2 + d p.1)
  exact congrFun (iteratedDeriv_comp_add_const b (fun y => f (p.1,y)) (d p.1)) p.2

private theorem mixed_vertical_first {U : Set Plane} (ho : IsOpen U) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (a b : ℕ) :
    EqOn (horizontalJet (derivY^[b] f) a) (mixedJet f a b) U := by
  induction a with
  | zero => exact fun p hp => rfl
  | succ a ih =>
    intro p hp
    rw [horizontalJet_succ,
      derivX_germ (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,ho.mem_nhds hp,ih⟩)]
    exact horizontal_of_mixed ho hf a b hp

private theorem iterated_smooth {d : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ ∞ d x) (j : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv j d) x := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [iteratedDeriv_succ]
    change ContDiffAt ℝ ∞ (fun p => fderiv ℝ (iteratedDeriv j d) p (1 : ℝ)) x
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem shear_smooth {d : ℝ → ℝ} {p : Plane} (h : ContDiffAt ℝ ∞ d p.1) :
    ContDiffAt ℝ ∞ (shear d) p :=
  contDiffAt_fst.prodMk (contDiffAt_snd.add (h.comp p contDiffAt_fst))

private theorem derivative_shear {d : ℝ → ℝ} {f : Plane → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (shear d (x,y))) (hd : DifferentiableAt ℝ d x) :
    HasDerivAt (fun t => f (shear d (t,y)))
      (derivX f (shear d (x,y)) + deriv d x * derivY f (shear d (x,y))) x := by
  have hmap : HasDerivAt (fun t => shear d (t,y)) ((1 : ℝ),deriv d x) x :=
    (hasDerivAt_id x).prodMk (by simpa only [zero_add] using (hasDerivAt_const x y).add hd.hasDerivAt)
  have h := hf.hasFDerivAt.comp_hasDerivAt x hmap
  have hv : ((1 : ℝ), deriv d x) = (1,0) + deriv d x • ((0,1) : Plane) := by
    ext <;> simp
  rw [hv, map_add, map_smul, smul_eq_mul, ← derivX_read hf, ← derivY_read hf] at h
  exact h

private theorem hasDerivAt_list_sum {α : Type*} (xs : List α)
    {f g : α → ℝ → ℝ} {x : ℝ} (h : ∀ k ∈ xs, HasDerivAt (f k) (g k x) x) :
    HasDerivAt (fun y => (xs.map (fun k => f k y)).sum) ((xs.map (fun k => g k x)).sum) x := by
  induction xs with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons k rest ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h k (List.mem_cons_self ..)).add (ih fun j hj => h j (List.mem_cons_of_mem k hj))

private abbrev ChainTerm := ℕ × List ℕ

private def raiseFactors : List ℕ → List (List ℕ)
  := List.rec [] (fun k ks raised => ((k+1) :: ks) :: raised.map (k :: ·))

private theorem raiseFactors_nil : raiseFactors [] = [] := rfl

private theorem raiseFactors_cons (k : ℕ) (ks : List ℕ) :
    raiseFactors (k :: ks) = ((k+1) :: ks) :: (raiseFactors ks).map (k :: ·) := rfl

private def factorProduct (d : ℝ → ℝ) (ks : List ℕ) (x : ℝ) : ℝ :=
  (ks.map (fun k => iteratedDeriv k d x)).prod

private theorem sum_list_mul (a : ℝ) (xs : List ℝ) :
    (xs.map (a * ·)).sum = a * xs.sum := by
  induction xs with
  | nil => simp
  | cons b bs ih => simp [ih,mul_add]

private theorem sum_map_mul {α : Type*} (a : ℝ) (f : α → ℝ) (xs : List α) :
    (xs.map (fun x => a*f x)).sum = a*(xs.map f).sum := by
  simpa only [List.map_map,Function.comp_def] using sum_list_mul a (xs.map f)

private theorem sum_flatMap_eq {α : Type*} (xs : List α) (f : α → List ℝ) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,List.sum_append,ih]

private theorem raise_length (ks : List ℕ) (js : List ℕ) (h : js ∈ raiseFactors ks) :
    js.length = ks.length := by
  induction ks generalizing js with
  | nil => simp [raiseFactors_nil] at h
  | cons k ks ih =>
    simp only [raiseFactors_cons,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨l,hl,rfl⟩
    · rfl
    · simp [ih l hl]

private theorem hasDerivAt_factorProduct {d : ℝ → ℝ} {x : ℝ}
    (hd : ContDiffAt ℝ ∞ d x) (ks : List ℕ) :
    HasDerivAt (factorProduct d ks)
      (((raiseFactors ks).map (fun js => factorProduct d js x)).sum) x := by
  induction ks with
  | nil => simpa [factorProduct,raiseFactors_nil] using hasDerivAt_const x (1 : ℝ)
  | cons k ks ih =>
    have hk := (iterated_smooth hd k).differentiableAt (by simp)
    have hder : HasDerivAt (iteratedDeriv k d) (iteratedDeriv (k+1) d x) x := by
      rw [iteratedDeriv_succ]
      exact hk.hasDerivAt
    have hp := hder.mul ih
    change HasDerivAt (fun y => iteratedDeriv k d y * factorProduct d ks y) _ x
    convert hp using 1
    simp only [raiseFactors_cons,List.map_cons,List.sum_cons,List.map_map]
    change iteratedDeriv (k + 1) d x * factorProduct d ks x +
      ((raiseFactors ks).map (fun js => iteratedDeriv k d x * factorProduct d js x)).sum = _
    rw [sum_map_mul]

private def nextTerms (t : ChainTerm) : List ChainTerm :=
  (t.1+1,t.2) :: (t.1,1 :: t.2) :: (raiseFactors t.2).map (fun ks => (t.1,ks))

private def terms : ℕ → List ChainTerm
  := Nat.rec [(0,[])] (fun _ previous => previous.flatMap nextTerms)

private theorem terms_zero : terms 0 = [(0,[])] := rfl

private theorem terms_succ (a : ℕ) : terms (a+1) = (terms a).flatMap nextTerms := rfl

private def termValue (f : Plane → ℝ) (d : ℝ → ℝ) (b : ℕ) (y : ℝ) (t : ChainTerm) (x : ℝ) : ℝ :=
  mixedJet f t.1 (b+t.2.length) (shear d (x,y)) * factorProduct d t.2 x

private theorem hasDerivAt_termValue {U : Set Plane} (ho : IsOpen U) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {d : ℝ → ℝ} {x y : ℝ} (hd : ContDiffAt ℝ ∞ d x)
    (hx : shear d (x,y) ∈ U) (b : ℕ) (t : ChainTerm) :
    HasDerivAt (termValue f d b y t)
      (((nextTerms t).map (fun u => termValue f d b y u x)).sum) x := by
  obtain ⟨i,ks⟩ := t
  have hh := derivative_shear
    ((contDiffOn_mixedJet ho hf i (b+ks.length)).contDiffAt (ho.mem_nhds hx)
      |>.differentiableAt (by simp)) (hd.differentiableAt (by simp))
  have rot := horizontal_of_mixed ho hf i (b+ks.length) hx
  rw [rot, ← mixedJet_succ_right] at hh
  have hp := hh.mul (hasDerivAt_factorProduct hd ks)
  have hmap := List.map_congr_left (l := raiseFactors ks)
    (f := fun js => termValue f d b y (i,js) x)
    (g := fun js => mixedJet f i (b+ks.length) (shear d (x,y)) * factorProduct d js x)
    (fun js hj => by simp [termValue,raise_length ks js hj])
  change HasDerivAt (fun z => mixedJet f i (b+ks.length) (shear d (z,y)) *
      factorProduct d ks z) _ x
  convert hp using 1
  simp only [nextTerms,List.map_cons,List.sum_cons,List.map_map]
  change termValue f d b y (i+1,ks) x + (termValue f d b y (i,1::ks) x +
    ((raiseFactors ks).map (fun js => termValue f d b y (i,js) x)).sum) = _
  rw [hmap,sum_map_mul]
  simp only [termValue,factorProduct,List.map_cons,List.prod_cons,List.length_cons]
  rw [iteratedDeriv_succ' (n := 0),iteratedDeriv_zero]
  rw [show b + (ks.length+1) = b+ks.length+1 by omega]
  ring

private theorem longitudinal_chain {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {d : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hd : ContDiffOn ℝ ∞ d V) (a b : ℕ) (y : ℝ) :
    EqOn (iteratedDeriv a (fun x => mixedJet f 0 b (shear d (x,y))))
      (fun x => ((terms a).map (fun t => termValue f d b y t x)).sum)
      {x ∈ V | shear d (x,y) ∈ U} := by
  induction a with
  | zero => intro x hx; simp [terms_zero,termValue,factorProduct]
  | succ a ih =>
    intro x hx
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z ∈ V | shear d (z,y) ∈ U}, ?_, ih⟩)]
    · have h := hasDerivAt_list_sum (terms a)
        (f := termValue f d b y) (g := fun t z =>
          ((nextTerms t).map (fun u => termValue f d b y u z)).sum) (x := x)
        (fun t _ => hasDerivAt_termValue hU hf
          (hd.contDiffAt (hV.mem_nhds hx.1)) hx.2 b t)
      rw [h.deriv]
      simp [terms_succ, List.map_flatMap, sum_flatMap_eq]
    · have hloc := (shear_smooth (p := (x,y)) (hd.contDiffAt (hV.mem_nhds hx.1))).continuousAt
      have hin : ContinuousAt (fun t : ℝ => (t,y)) x := continuous_id.prodMk continuous_const |>.continuousAt
      have h := (ContinuousAt.comp (f := fun t : ℝ => (t,y)) hloc hin).preimage_mem_nhds (hU.mem_nhds hx.2)
      exact inter_mem (hV.mem_nhds hx.1) h

private theorem shear_open {d : ℝ → ℝ} {V : Set ℝ} {U : Set Plane}
    (hV : IsOpen V) (hU : IsOpen U) (hd : ContDiffOn ℝ ∞ d V) :
    IsOpen {p : Plane | p.1 ∈ V ∧ shear d p ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  exact inter_mem (continuous_fst.continuousAt.preimage_mem_nhds (hV.mem_nhds hp.1))
    ((shear_smooth (hd.contDiffAt (hV.mem_nhds hp.1))).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hp.2))

/-- The exact finite chain rule for the actual mixed derivatives of the pullback. -/
private theorem mixed_chain {f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {d : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hd : ContDiffOn ℝ ∞ d V) (a b : ℕ) (p : Plane) (hp : p.1 ∈ V)
    (hup : shear d p ∈ U) :
    mixedJet (f ∘ shear d) a b p =
      ((terms a).map (fun t => termValue f d b p.2 t p.1)).sum := by
  let R : Set Plane := {q | q.1 ∈ V ∧ shear d q ∈ U}
  have ho : IsOpen R := shear_open hV hU hd
  have hh : ContDiffOn ℝ ∞ (f ∘ shear d) R := by
    intro q hq
    exact ((hf.contDiffAt (hU.mem_nhds hq.2)).comp q
      (shear_smooth (hd.contDiffAt (hV.mem_nhds hq.1)))).contDiffWithinAt
  calc
    _ = horizontalJet (derivY^[b] (f ∘ shear d)) a p :=
      (mixed_vertical_first ho hh a b (show p ∈ R from ⟨hp,hup⟩)).symm
    _ = _ := by
      rw [vertical_shear,horizontalJet_eq_iteratedDeriv]
      exact longitudinal_chain hU hf hV hd a b p.2 ⟨hp,hup⟩

private theorem raise_indices (ks : List ℕ) (hpos : ∀ k ∈ ks, 0 < k)
    (js : List ℕ) (h : js ∈ raiseFactors ks) :
    js.sum = ks.sum+1 ∧ ∀ k ∈ js, 0 < k := by
  induction ks generalizing js with
  | nil => simp [raiseFactors_nil] at h
  | cons k ks ih =>
    simp only [raiseFactors_cons,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨l,hl,rfl⟩
    · constructor
      · simp only [List.sum_cons]
        omega
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · omega
        · exact hpos j (List.mem_cons_of_mem k hj)
    · obtain ⟨hs,hp⟩ := ih (fun j hj => hpos j (List.mem_cons_of_mem k hj)) l hl
      refine ⟨by simp only [List.sum_cons,hs]; omega, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hpos j (List.mem_cons_self ..)
      · exact hp j hj

private theorem indices (a : ℕ) (t : ChainTerm) (ht : t ∈ terms a) :
    t.1 + t.2.sum = a ∧ ∀ k ∈ t.2, 0 < k := by
  induction a generalizing t with
  | zero =>
    simp [terms_zero] at ht
    subst t
    simp
  | succ a ih =>
    obtain ⟨u,hu,hstep⟩ := List.mem_flatMap.mp ht
    obtain ⟨hs,hpos⟩ := ih u hu
    simp only [nextTerms,List.mem_cons,List.mem_map] at hstep
    rcases hstep with rfl | rfl | ⟨ks,hks,rfl⟩
    · exact ⟨by change u.1+1+u.2.sum = a+1; omega,hpos⟩
    · refine ⟨by change u.1+(1::u.2).sum = a+1; simp only [List.sum_cons]; omega,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · decide
      · exact hpos k hk
    · have h := raise_indices u.2 hpos ks hks
      exact ⟨by change u.1+ks.sum = a+1; omega, h.2⟩

private theorem length_le_sum (ks : List ℕ) (h : ∀ k ∈ ks, 0 < k) : ks.length ≤ ks.sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hp := h k (List.mem_cons_self ..)
    have hh := ih (fun j hj => h j (List.mem_cons_of_mem k hj))
    simp only [List.length_cons,List.sum_cons]
    omega

private theorem le_sum_index {ks : List ℕ} {k : ℕ} (hk : k ∈ ks) : k ≤ ks.sum := by
  induction ks with
  | nil => simp at hk
  | cons j ks ih =>
    rcases List.mem_cons.mp hk with rfl | hk
    · simp
    · have h := ih hk
      simp only [List.sum_cons]
      omega

/-- Only seed derivatives through the longitudinal index enter a row.
The two shears fix the evaluation point because both constants vanish. -/
theorem shear_jet_locality {f : Plane → ℝ} {d e : ℝ → ℝ} {U : Set Plane} {V : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hV : IsOpen V)
    (hd : ContDiffOn ℝ ∞ d V) (he : ContDiffOn ℝ ∞ e V) (hp : (0 : Plane) ∈ U)
    (hV0 : (0 : ℝ) ∈ V) (hd0 : d 0 = 0) (he0 : e 0 = 0)
    (a b : ℕ) (hjets : ∀ k, 0 < k → k ≤ a → iteratedDeriv k d 0 = iteratedDeriv k e 0) :
    mixedJet (f ∘ shear d) a b 0 = mixedJet (f ∘ shear e) a b 0 := by
  have hsd : shear d 0 = 0 := by simp [shear,hd0]
  have hse : shear e 0 = 0 := by simp [shear,he0]
  rw [mixed_chain hU hf hV hd a b 0 hV0 (by rw [hsd]; exact hp),
    mixed_chain hU hf hV he a b 0 hV0 (by rw [hse]; exact hp)]
  congr 1
  apply List.map_congr_left
  intro t ht
  have ht' := indices a t ht
  have hprod : factorProduct d t.2 0 = factorProduct e t.2 0 := by
    unfold factorProduct
    congr 1
    exact List.map_congr_left (fun k hk =>
      hjets k (ht'.2 k hk) (by have h := le_sum_index hk; omega))
  change mixedJet f t.1 (b+t.2.length) (shear d 0) * factorProduct d t.2 0 =
    mixedJet f t.1 (b+t.2.length) (shear e 0) * factorProduct e t.2 0
  rw [hsd,hse,hprod]

private theorem abs_list_sum_bound {xs : List ℝ} {B : ℝ}
    (h : ∀ x ∈ xs, |x| ≤ B) : |xs.sum| ≤ (xs.length : ℝ) * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((xs.length : ℝ)*B)]
    exact (abs_add_le _ _).trans (add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy))))

private theorem abs_factorProduct_le {d : ℝ → ℝ} {L W : ℝ} (hL : 0 < L) (hW : 0 < W)
    (ks : List ℕ) (h : ∀ k ∈ ks, |iteratedDeriv k d 0| ≤ W/L^k) :
    |factorProduct d ks 0| ≤ W^ks.length / L^ks.sum := by
  induction ks with
  | nil => simp [factorProduct]
  | cons k ks ih =>
    rw [factorProduct,List.map_cons,List.prod_cons,abs_mul,List.length_cons,List.sum_cons,
      pow_succ,pow_add]
    have hi := ih (fun j hj => h j (List.mem_cons_of_mem k hj))
    unfold factorProduct at hi
    have hk := h k (List.mem_cons_self ..)
    refine (mul_le_mul hk hi (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [div_mul_div_comm,mul_comm W]

private theorem term_scale {L W A : ℝ} (hL : 0 < L) (hW : 0 < W) {a b i : ℕ}
    (ks : List ℕ) (hs : i + ks.sum = a) {x y : ℝ}
    (hx : |x| ≤ A/(L^i*W^(b+ks.length))) (hy : |y| ≤ W^ks.length/L^ks.sum) :
    |x*y| ≤ A/(L^a*W^b) := by
  rw [abs_mul]
  refine (mul_le_mul hx hy (abs_nonneg _) ?_).trans_eq ?_
  · exact (abs_nonneg _).trans hx
  · have hL0 : L ≠ 0 := hL.ne'
    have hW0 : W ≠ 0 := hW.ne'
    rw [← hs,pow_add L,pow_add W]
    field_simp
    ring

/-- A smooth scalar shear has the anisotropic width bound at the original endpoint.
The input only uses the derivatives that can occur in its chain formula. -/
theorem shear_preserves_width {f : Plane → ℝ} {d : ℝ → ℝ} {U : Set Plane} {V : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hV : IsOpen V)
    (hd : ContDiffOn ℝ ∞ d V) (hp : (0 : Plane) ∈ U) (hV0 : (0 : ℝ) ∈ V)
    (hd0 : d 0 = 0) (L W A : ℝ) (hL : 0 < L) (hW : 0 < W)
    (a b : ℕ) (hseed : ∀ k, 0 < k → k ≤ a → |iteratedDeriv k d 0| ≤ W/L^k)
    (hscalar : ∀ i j, b ≤ j → i+j ≤ a+b → (b=0 → a>0 → i+j>0) →
      |mixedJet f i j 0| ≤ A/(L^i*W^j)) :
    |mixedJet (f ∘ shear d) a b 0| ≤ ((terms a).length : ℝ) * A/(L^a*W^b) := by
  have hsd : shear d 0 = 0 := by simp [shear,hd0]
  rw [mixed_chain hU hf hV hd a b 0 hV0 (by rw [hsd]; exact hp)]
  have hterms : ∀ x ∈ (terms a).map (fun t => termValue f d b 0 t 0),
      |x| ≤ A/(L^a*W^b) := by
    intro x hx
    obtain ⟨⟨i,ks⟩,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨ht',htpos⟩ := indices a (i,ks) ht
    have hsum : i+ks.sum = a := ht'
    have hlen : ks.length ≤ ks.sum := length_le_sum ks htpos
    have hnz : b=0 → a>0 → i+(b+ks.length)>0 := by
      intro hb ha
      cases ks with
      | nil => simp at hsum; simp [hsum,ha]
      | cons k ks => simp
    have hpw := hscalar i (b+ks.length) (by omega) (by omega) hnz
    have hpr := abs_factorProduct_le hL hW ks (fun k hk =>
      hseed k (htpos k hk) (by have hh := le_sum_index hk; omega))
    change |mixedJet f i (b+ks.length) (shear d 0) * factorProduct d ks 0| ≤ _
    rw [hsd]
    exact term_scale hL hW ks hsum hpw hpr
  simpa only [List.length_map,mul_div_assoc] using abs_list_sum_bound hterms

/-- Use raw seed derivatives, so each polynomial coefficient has its Taylor factorial. -/
def gridSeed {m : ℕ} (c L W : ℝ) (k : Fin m → ℤ) : ℝ → ℝ :=
  fun ξ => (∑ j, Polynomial.monomial (order j) (rounded c L W k j / (order j).factorial)).eval ξ

private theorem gridSeed_smooth {m : ℕ} (c L W : ℝ) (k : Fin m → ℤ) :
    ContDiff ℝ ω (gridSeed c L W k) := by
  change ContDiff ℝ ω (fun ξ => (∑ j : Fin m,
    Polynomial.monomial (order j) (rounded c L W k j / (order j).factorial)).eval ξ)
  simp_rw [Polynomial.eval_finset_sum,Polynomial.eval_monomial]
  exact ContDiff.sum (fun j _ => contDiff_const.mul (contDiff_id.pow (order j)))

private theorem gridSeed_zero {m : ℕ} (c L W : ℝ) (k : Fin m → ℤ) :
    gridSeed c L W k 0 = 0 := by
  simp only [gridSeed,Polynomial.eval_finset_sum,Polynomial.eval_monomial,order]
  simp

private theorem gridSeed_derivative {m : ℕ} (c L W : ℝ) (k : Fin m → ℤ) (j : Fin m) :
    iteratedDeriv (order j) (gridSeed c L W k) 0 = rounded c L W k j := by
  change iteratedDeriv (order j) (fun ξ => (∑ i : Fin m,
    Polynomial.monomial (order i) (rounded c L W k i / (order i).factorial)).eval ξ) 0 = _
  rw [PaperI.iteratedDeriv_polynomial_eval_zero,Polynomial.finset_sum_coeff,
    Finset.sum_eq_single j]
  · simp only [Polynomial.coeff_monomial,if_pos rfl]
    exact mul_div_cancel₀ _ (by positivity)
  · intro i hi hij
    have hn : order i ≠ order j := by
      intro h
      apply hij
      apply Fin.ext
      unfold order at h
      omega
    simp [Polynomial.coeff_monomial,hn]
  · simp

private theorem local_root_germ (J : PaperI.CoefficientSpace 6) (g h : Plane → ℝ)
    (hg : ContinuousAt g 0) (hh : ContinuousAt h 0) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hrootg : ∀ᶠ p in 𝓝 (0 : Plane), MvPolynomial.eval
      (PaperII.QuarticConnection.graphLift g p) (MvPolynomial.pderiv 0 (PaperI.coefficientPolynomial J)) = 0)
    (hrooth : ∀ᶠ p in 𝓝 (0 : Plane), MvPolynomial.eval
      (PaperII.QuarticConnection.graphLift h p) (MvPolynomial.pderiv 0 (PaperI.coefficientPolynomial J)) = 0)
    (pivot : MvPolynomial.eval (0 : PaperI.PhysicalSpace)
      (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (PaperI.coefficientPolynomial J))) ≠ 0) :
    g =ᶠ[𝓝 (0 : Plane)] h := by
  let Q := MvPolynomial.pderiv 0 (PaperI.coefficientPolynomial J)
  let L := MvPolynomial.eval (0 : PaperI.PhysicalSpace) (MvPolynomial.pderiv 0 Q)
  have hL : L ≠ 0 := pivot
  let A : Plane × ℝ → PaperI.PhysicalSpace := fun z => ![z.2,z.1.1,z.1.2]
  let P : Plane × ℝ → ℝ := fun z => MvPolynomial.eval (A z) Q
  have hP : ContDiff ℝ 1 P :=
    (PaperI.contDiff_evalPolynomial Q 1).comp
      (by apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [A] <;> fun_prop)
  have hA0 : A (0,0) = 0 := by
    ext i
    fin_cases i <;> simp [A]
  have hzero : P (0,0) = 0 := by
    have h := hrootg.self_of_nhds
    have hz : PaperII.QuarticConnection.graphLift g 0 = 0 := by
      ext i
      fin_cases i <;> simp [PaperII.QuarticConnection.graphLift,hg0]
    change MvPolynomial.eval (A (0,0)) Q = 0
    rw [hA0]
    simpa only [hz] using h
  let E : ℝ ≃L[ℝ] ℝ :=
    { toFun := (L * ·)
      invFun := (L⁻¹ * ·)
      left_inv := by intro x; simp [← mul_assoc,hL]
      right_inv := by intro x; simp [← mul_assoc,hL]
      map_add' := by intro x y; ring
      map_smul' := by intro x y; simp [smul_eq_mul]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hs : HasDerivAt (fun t : ℝ => A (0,t)) ![1,0,0] 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa only [A,Matrix.cons_val_zero] using hasDerivAt_id (0 : ℝ)
    · simpa [A] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [A] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hD : HasDerivAt (fun t : ℝ => P (0,t)) L 0 := by
    have hp := (PaperI.hasFDerivAt_evalPolynomial Q (A (0,0))).comp_hasDerivAt 0 hs
    convert hp using 1
    rw [PaperI.polynomialDifferential_apply, Fin.sum_univ_three,hA0]
    simp [L]
  have hDE : HasFDerivAt (fun t : ℝ => P (0,t)) (E : ℝ →L[ℝ] ℝ) 0 := by
    have he : (E : ℝ →L[ℝ] ℝ) = (1 : ℝ →L[ℝ] ℝ).smulRight L := by
      apply ContinuousLinearMap.ext
      intro x
      change L*x = x*L
      ring
    rw [he]
    exact hD.hasFDerivAt
  obtain ⟨c, hc0, hcsm, hcz, huniq⟩ := PaperI.original_parameter_local_zero P
    (0 : Plane) (0 : ℝ) 1 le_rfl hP.contDiffAt hzero E hDE
  have ht (f : Plane → ℝ) (hf : ContinuousAt f 0) (hf0 : f 0 = 0) :
      Tendsto (fun p : Plane => (p,f p)) (𝓝 0) (𝓝 (0,0)) := by
    simpa [hf0] using (continuousAt_id.prodMk hf).tendsto
  filter_upwards [(ht g hg hg0).eventually huniq,(ht h hh hh0).eventually huniq,hrootg,hrooth]
    with p hpg hph hpzg hpzh
  exact (hpg hpzg).trans (hph hpzh).symm

private theorem eventual_mixedJet {f g : Plane → ℝ} {p : Plane} (h : f =ᶠ[𝓝 p] g)
    (a b : ℕ) : mixedJet f a b p = mixedJet g a b p := by
  have hX (q₁ q₂ : Plane → ℝ) (hh : q₁ =ᶠ[𝓝 p] q₂) :
      derivX q₁ =ᶠ[𝓝 p] derivX q₂ := by
    filter_upwards [eventually_eventually_nhds.mpr hh] with q hq using derivX_germ hq
  have hY (q₁ q₂ : Plane → ℝ) (hh : q₁ =ᶠ[𝓝 p] q₂) :
      derivY q₁ =ᶠ[𝓝 p] derivY q₂ := by
    filter_upwards [eventually_eventually_nhds.mpr hh] with q hq using derivY_germ hq
  have h₁ : horizontalJet f a =ᶠ[𝓝 p] horizontalJet g a := by
    induction a with
    | zero => exact h
    | succ a ih => rw [horizontalJet_succ,horizontalJet_succ]; exact hX _ _ ih
  have h₂ : mixedJet f a b =ᶠ[𝓝 p] mixedJet g a b := by
    induction b with
    | zero => exact h₁
    | succ b ih => rw [mixedJet_succ_right,mixedJet_succ_right]; exact hY _ _ ih
  exact h₂.self_of_nhds

private theorem local_shear_germ {f g : Plane → ℝ} (h : f =ᶠ[𝓝 (0 : Plane)] g)
    {d : ℝ → ℝ} (hd : ContinuousAt d 0) (hd0 : d 0 = 0) :
    f ∘ shear d =ᶠ[𝓝 (0 : Plane)] g ∘ shear d := by
  have hd' : ContinuousAt d (0 : Plane).1 := hd
  have hcont : ContinuousAt (shear d) (0 : Plane) :=
    continuous_fst.continuousAt.prodMk
      (continuous_snd.continuousAt.add (hd'.comp continuous_fst.continuousAt))
  apply h.comp_tendsto
  have hh : shear d 0 = 0 := by simp [shear,hd0]
  simpa only [hh] using hcont.tendsto

/-- A supplied selected graph germ at the normalized origin of the actual sextic.
The normal root is simple. The other three endpoint normalizations place it in the
manuscript's coefficient slice and do not enter the local uniqueness argument. -/
def IsRootGerm (J : PaperI.CoefficientSpace 6) (g : Plane → ℝ) : Prop :=
  ContDiffAt ℝ ω g 0 ∧ g 0 = 0 ∧ PaperII.VOutputBand.graphY g 0 = 0 ∧
    PaperII.VOutputBand.graphZ g 0 = 0 ∧ PaperII.VOutputBand.graphZ (PaperII.VOutputBand.graphZ g) 0 = 0 ∧
    (∀ᶠ p in 𝓝 (0 : Plane), MvPolynomial.eval (PaperII.QuarticConnection.graphLift g p)
      (MvPolynomial.pderiv 0 (PaperI.coefficientPolynomial J)) = 0) ∧
    MvPolynomial.eval (0 : PaperI.PhysicalSpace)
      (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (PaperI.coefficientPolynomial J))) ≠ 0

/-- The actual scalar and graph functions in the three nontrivial coefficient blocks. -/
def coefficientBlocks (J : PaperI.CoefficientSpace 6) (g : Plane → ℝ) : Fin 3 → Plane → ℝ :=
  ![PaperII.OrdinaryScalarWidths.criticalScalar (PaperI.coefficientPolynomial J) g,
    PaperII.OrdinaryScalarWidths.normalScalar (PaperI.coefficientPolynomial J) g,g]

/-- Pullback by the actual seed has variables in (longitudinal, transverse) order. -/
def originalSeedBlock (J : PaperI.CoefficientSpace 6) (g : Plane → ℝ)
    (seed : ℝ → ℝ) (k : Fin 3) : Plane → ℝ :=
  coefficientBlocks J g k ∘ Prod.swap ∘ shear seed

def thirdNormalValue (J : PaperI.CoefficientSpace 6) : ℝ :=
  MvPolynomial.eval (0 : PaperI.PhysicalSpace)
    (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0
      (PaperI.coefficientPolynomial J))))

private theorem coefficientBlocks_smooth (J : PaperI.CoefficientSpace 6) (g : Plane → ℝ)
    (hg : ContDiffAt ℝ ω g 0) (k : Fin 3) :
    ContDiffAt ℝ ω (coefficientBlocks J g k) 0 := by
  have hl : ContDiffAt ℝ ω (PaperII.QuarticConnection.graphLift g) (0 : Plane) := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hg
    · exact contDiffAt_fst
    · exact contDiffAt_snd
  fin_cases k
  · exact (PaperI.contDiff_evalPolynomial (PaperI.coefficientPolynomial J) ω).contDiffAt.comp 0 hl
  · exact (PaperI.contDiff_evalPolynomial
      (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (PaperI.coefficientPolynomial J))) ω).contDiffAt.comp 0 hl
  · exact hg

private theorem originalSeedBlock_smooth (J : PaperI.CoefficientSpace 6) (g : Plane → ℝ)
    (hg : ContDiffAt ℝ ω g 0) (seed : ℝ → ℝ) (hs : ContDiffAt ℝ ω seed 0) (hs0 : seed 0 = 0)
    (k : Fin 3) :
    ContDiffAt ℝ ω (originalSeedBlock J g seed k) 0 := by
  have hh : ContDiffAt ℝ ω (shear seed) (0 : Plane) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.add (hs.comp (0 : Plane) contDiffAt_fst))
  have hz : shear seed 0 = 0 := by simp [shear,hs0]
  have hswap : ContDiffAt ℝ ω (Prod.swap : Plane → Plane) (0 : Plane) :=
    contDiffAt_snd.prodMk contDiffAt_fst
  unfold originalSeedBlock
  rw [← Function.comp_assoc]
  apply ContDiffAt.comp _ _ hh
  rw [hz]
  exact ContDiffAt.comp (f := Prod.swap) (0 : Plane) (coefficientBlocks_smooth J g hg k) hswap

private theorem smooth_neighborhood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ω f x) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U := by
  obtain ⟨V,hV,hfV⟩ := hf.contDiffOn (m := ∞) (by simp) (fun _ => rfl)
  obtain ⟨U,hUV,hU,hx⟩ := mem_nhds_iff.mp hV
  exact ⟨U,hU,hx,hfV.mono hUV⟩

private theorem common_smooth_neighborhood {f g : Plane → ℝ} (hf : ContDiffAt ℝ ω f 0)
    (hg : ContDiffAt ℝ ω g 0) :
    ∃ U : Set Plane, IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g U := by
  obtain ⟨V,hV,hV0,hfV⟩ := smooth_neighborhood hf
  obtain ⟨W,hW,hW0,hgW⟩ := smooth_neighborhood hg
  exact ⟨V∩W,hV.inter hW,⟨hV0,hW0⟩,hfV.mono inter_subset_left,hgW.mono inter_subset_right⟩

theorem fixed_seed_output_germ (J : PaperI.CoefficientSpace 6) (g h : Plane → ℝ)
    (hg : IsRootGerm J g) (hh : IsRootGerm J h)
    {d : ℝ → ℝ} (hd : ContinuousAt d 0) (hd0 : d 0 = 0)
    (k : Fin 3) (i j : ℕ) :
    mixedJet (originalSeedBlock J g d k) i j 0 =
      mixedJet (originalSeedBlock J h d k) i j 0 := by
  have he := local_root_germ J g h hg.1.continuousAt hh.1.continuousAt
    hg.2.1 hh.2.1 hg.2.2.2.2.2.1 hh.2.2.2.2.2.1 hg.2.2.2.2.2.2
  have heq : coefficientBlocks J g k =ᶠ[𝓝 (0 : Plane)] coefficientBlocks J h k := by
    filter_upwards [he] with p hp
    fin_cases k <;> simp [coefficientBlocks,PaperII.OrdinaryScalarWidths.criticalScalar,
      PaperII.OrdinaryScalarWidths.normalScalar,PaperII.QuarticConnection.graphLift,hp]
  have hswap : Tendsto (Prod.swap : Plane → Plane) (𝓝 0) (𝓝 0) := continuous_swap.continuousAt
  have hhe := local_shear_germ (heq.comp_tendsto hswap) hd hd0
  exact eventual_mixedJet hhe i j

private theorem widths_separation {f lam : Plane → ℝ} {d : ℝ → ℝ} {U : Set Plane} {V : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hlam : ContDiffOn ℝ ∞ lam U)
    (hV : IsOpen V) (hd : ContDiffOn ℝ ∞ d V) (hU0 : (0 : Plane) ∈ U) (hV0 : (0 : ℝ) ∈ V)
    (hd0 : d 0 = 0) (L W K E : ℝ) (hL : 0 < L) (hW : 0 < W) (hWL : W ≤ L) (hK : 0 ≤ K)
    (hE : 0 ≤ E) (i j : ℕ)
    (hseed : ∀ k, 0 < k → k ≤ i → |iteratedDeriv k d 0| ≤ W/L^k)
    (hmixed : ∀ a b, 0 < b → a+b ≤ i+j →
      |mixedJet f a b 0| ≤ K*W/(L^a*W^b))
    (hpure : ∀ a, 0 < a → a ≤ i+j →
      |mixedJet f a 0 0| ≤ K*((1+E)*L)/L^a)
    (hnormal : ∀ a b, a+b ≤ i+j → |mixedJet lam a b 0| ≤ K/(L^a*W^b)) :
    (0 < j → |mixedJet (f ∘ shear d) i j 0| ≤ ((terms i).length : ℝ) * (K*W)/(L^i*W^j)) ∧
    (j = 0 → 0 < i →
      |mixedJet (f ∘ shear d) i 0 0| ≤ ((terms i).length : ℝ) * (K*((1+E)*L))/L^i) ∧
    |mixedJet (lam ∘ shear d) i j 0| ≤ ((terms i).length : ℝ) * K/(L^i*W^j) := by
  refine ⟨?_,?_,?_⟩
  · intro hj
    apply shear_preserves_width hU hf hV hd hU0 hV0 hd0 L W (K*W) hL hW i j hseed
    intro a b hab hn _
    exact hmixed a b (hj.trans_le hab) hn
  · intro hj hi
    subst j
    have h := shear_preserves_width hU hf hV hd hU0 hV0 hd0 L W (K*((1+E)*L))
      hL hW i 0 hseed
    simp only [pow_zero,mul_one] at h
    apply h
    intro a b _ hn hpos
    by_cases hb : b = 0
    · subst b
      simpa using hpure a (by simpa using hpos trivial hi) (by omega)
    · refine (hmixed a b (Nat.pos_of_ne_zero hb) hn).trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hK
      nlinarith [mul_nonneg hE hL.le]
  · apply shear_preserves_width hU hlam hV hd hU0 hV0 hd0 L W K hL hW i j hseed
    intro a b _ hab _
    exact hnormal a b hab

/-- Sum of the finitely many order-dependent chain constants through the maximum output index. -/
def roundingConstant : ℝ := ∑ a ∈ Finset.range 13, ((terms a).length : ℝ)

private theorem length_le_roundingConstant (i : ℕ) (hi : i ≤ 12) :
    ((terms i).length : ℝ) ≤ roundingConstant :=
  Finset.single_le_sum (f := fun a => ((terms a).length : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))

/-- The supplied preparation from II4584, including the additional fixed derivatives
explicitly prepared at II4707 on the same endpoint. -/
def PreparedWidths (J : PaperI.CoefficientSpace 6) (g : Plane → ℝ)
    (seed : ℝ → ℝ) (K L W E : ℝ) : Prop :=
  (∀ a b, 0 < b → a+b ≤ 12 →
    |mixedJet (originalSeedBlock J g seed 0) a b 0| ≤ K*W/(L^a*W^b)) ∧
  (∀ a, 0 < a → a ≤ 12 →
    |mixedJet (originalSeedBlock J g seed 0) a 0 0| ≤ K*((1+E)*L)/L^a) ∧
  (∀ a b, a+b ≤ 12 →
    |mixedJet (originalSeedBlock J g seed 1) a b 0| ≤ K/(L^a*W^b))

def RoundedWidths (J : PaperI.CoefficientSpace 6) (g : Plane → ℝ)
    (seed : ℝ → ℝ) (K L W E : ℝ) (m : ℕ) : Prop :=
  (∀ i j, i ≤ m → 0 < j → i+j ≤ 12 →
    |mixedJet (originalSeedBlock J g seed 0) i j 0| ≤ roundingConstant*(K*W)/(L^i*W^j)) ∧
  (∀ i, i ≤ m → 0 < i → i ≤ 12 →
    |mixedJet (originalSeedBlock J g seed 0) i 0 0| ≤ roundingConstant*(K*((1+E)*L))/L^i) ∧
  (∀ i j, i ≤ m → i+j ≤ 12 →
    |mixedJet (originalSeedBlock J g seed 1) i j 0| ≤ roundingConstant*K/(L^i*W^j))

private theorem rounded_widths (J : PaperI.CoefficientSpace 6) (g : Plane → ℝ)
    (hg : IsRootGerm J g) (seed roundedSeed : ℝ → ℝ)
    (hs : ContDiffAt ℝ ω seed 0) (hr : ContDiffAt ℝ ω roundedSeed 0)
    (hs0 : seed 0 = 0) (hr0 : roundedSeed 0 = 0)
    {K L W E : ℝ} (hW : 1 ≤ W) (hWL : W ≤ L) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (m : ℕ)
    (herror : ∀ k, 0 < k → k ≤ m →
      |iteratedDeriv k roundedSeed 0 - iteratedDeriv k seed 0| ≤ W/L^k)
    (hwidth : PreparedWidths J g seed K L W E) :
    RoundedWidths J g roundedSeed K L W E m := by
  let d := fun x => roundedSeed x - seed x
  let f := originalSeedBlock J g seed 0
  let lam := originalSeedBlock J g seed 1
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) (hW.trans hWL)
  have hWpos : 0 < W := lt_of_lt_of_le (by norm_num) hW
  have hzero : d 0 = 0 := by simp [d,hr0,hs0]
  have hds : ContDiffAt ℝ ω d 0 := hr.sub hs
  obtain ⟨V,hV,hV0,hdV⟩ := smooth_neighborhood hds
  obtain ⟨U,hU,hU0,hfU,hlamU⟩ := common_smooth_neighborhood
    (originalSeedBlock_smooth J g hg.1 seed hs hs0 0)
    (originalSeedBlock_smooth J g hg.1 seed hs hs0 1)
  have hsub (k : ℕ) : iteratedDeriv k d 0 = iteratedDeriv k roundedSeed 0 - iteratedDeriv k seed 0 :=
    iteratedDeriv_sub (hr.of_le le_top) (hs.of_le le_top)
  have hactual (k : Fin 3) :
      originalSeedBlock J g seed k ∘ shear d = originalSeedBlock J g roundedSeed k := by
    funext p
    have hp : shear seed (shear d p) = shear roundedSeed p := by
      apply Prod.ext
      · rfl
      · simp [shear,d]
        ring
    change coefficientBlocks J g k (Prod.swap (shear seed (shear d p))) =
      coefficientBlocks J g k (Prod.swap (shear roundedSeed p))
    rw [hp]
  have hall (i j : ℕ) (hi : i ≤ m) (hn : i+j ≤ 12) :=
    widths_separation hU hfU hlamU hV hdV hU0 hV0 hzero L W K E hLpos hWpos hWL hK hE i j
      (fun k hk hlo => by rw [hsub]; exact herror k hk (hlo.trans hi))
      (fun a b hb h => hwidth.1 a b hb (h.trans hn))
      (fun a ha h => hwidth.2.1 a ha (h.trans hn))
      (fun a b h => hwidth.2.2 a b (h.trans hn))
  refine ⟨?_,?_,?_⟩
  · intro i j hi hj hn
    have h := (hall i j hi hn).1 hj
    change |mixedJet (originalSeedBlock J g seed 0 ∘ shear d) i j 0| ≤ _ at h
    rw [hactual] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (length_le_roundingConstant i (by omega)) (by positivity))
      (by positivity))
  · intro i hi ip hn
    have h := (hall i 0 hi (by simpa using hn)).2.1 rfl ip
    change |mixedJet (originalSeedBlock J g seed 0 ∘ shear d) i 0 0| ≤ _ at h
    rw [hactual] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (length_le_roundingConstant i hn) (by positivity))
      (by positivity))
  · intro i j hi hn
    have h := (hall i j hi hn).2.2
    change |mixedJet (originalSeedBlock J g seed 1 ∘ shear d) i j 0| ≤ _ at h
    rw [hactual] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (length_le_roundingConstant i (by omega)) hK)
      (by positivity))

def criticalRows (weighted : Bool) : Finset (ℕ × ℕ) :=
  if weighted then PaperII.OrdinaryScalarWidths.weightedRows
  else PaperII.OrdinaryScalarWidths.gridRows

def normalRows (weighted : Bool) : Finset (ℕ × ℕ) :=
  if weighted then
    ((Finset.range 7).product (Finset.range 4)).filter (fun r => r.1+2*r.2 ≤ 6)
  else (Finset.range 4).product (Finset.range 4)

def graphRows (weighted : Bool) : Finset (ℕ × ℕ) :=
  ((Finset.range 5).product (Finset.range 5)).filter (fun r => r.1+r.2 ≤ 4) ∪
    if weighted then {(5,0),(4,1),(6,0)} else {(3,2),(2,3),(3,3)}

def chartOrder (weighted : Bool) : ℕ := if weighted then 12 else 6

def outputRows (weighted : Bool) (k : Fin 3) : Finset (ℕ × ℕ) :=
  ![criticalRows weighted,normalRows weighted,graphRows weighted] k

theorem chart_output_indices (weighted : Bool) :
    (criticalRows weighted).card = 48 ∧ (normalRows weighted).card = 16 ∧
    (graphRows weighted).card = 18 ∧
    ∀ (k : Fin 3) (r : ℕ × ℕ), r ∈ outputRows weighted k →
      r.1 ≤ chartOrder weighted ∧ r.1+r.2 ≤ 12 := by
  have hb : ∀ (weighted : Bool) (k : Fin 3),
      ∀ r ∈ outputRows weighted k,
        r.1 ≤ chartOrder weighted ∧ r.1+r.2 ≤ 12 := by
    decide
  cases weighted
  · exact ⟨by decide,by decide,by decide,hb false⟩
  · exact ⟨by decide,by decide,by decide,hb true⟩

/-- A single fixed net, with both stated sizes and exact indexed width preservation. -/
theorem fixed_relative_endpoint_seed_grids {A c L W : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (hc₁ : c ≤ 1) (hW : 1 ≤ W) (hWL : W ≤ L) :
    ((seedGrid (m := 6) A c L W).card : ℝ) ≤ (2*(A/c)+3)^6*L^11*(L/W)^6 ∧
    ((seedGrid (m := 12) A c L W).card : ℝ) ≤ (2*(A/c)+3)^12*L^23*(L/W)^12 ∧
    ∀ (weighted : Bool) (J : PaperI.CoefficientSpace 6) (g : Plane → ℝ) (_hg : IsRootGerm J g)
      (seed : ℝ → ℝ) (_hs : ContDiffAt ℝ ω seed 0) (_hs0 : seed 0 = 0) (K E : ℝ),
      0 ≤ K → 0 ≤ E →
      (∀ j : Fin (chartOrder weighted), |iteratedDeriv (order j) seed 0| ≤ seedRadius A L j) →
      PreparedWidths J g seed K L W E →
      ∃ k ∈ seedGrid (m := chartOrder weighted) A c L W,
        (∀ j : Fin (chartOrder weighted),
          |iteratedDeriv (order j) (gridSeed c L W k) 0 - iteratedDeriv (order j) seed 0| *
            L^order j / W ≤ c) ∧
        (∀ j : Fin (chartOrder weighted), order j ≤ 2 →
          |iteratedDeriv (order j) (gridSeed c L W k) 0 - iteratedDeriv (order j) seed 0| ≤ 1) ∧
        RoundedWidths J g (gridSeed c L W k) K L W E (chartOrder weighted) := by
  obtain ⟨h6,h12,hnet⟩ := fixed_grid_counts hA hc hc₁ hW hWL
  refine ⟨h6,h12,?_⟩
  intro weighted J g hg seed hs hs0 K E hK hE hsize hwidth
  obtain ⟨k,hk,herror,hrough⟩ := hnet (chartOrder weighted)
    (fun j => iteratedDeriv (order j) seed 0) hsize
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) (hW.trans hWL)
  have hw : 0 < W := lt_of_lt_of_le (by norm_num) hW
  refine ⟨k,hk,?_,?_,?_⟩
  · intro j
    simpa only [gridSeed_derivative] using herror j
  · intro j hj
    simpa only [gridSeed_derivative] using hrough j hj
  · apply rounded_widths J g hg seed (gridSeed c L W k) hs
      (gridSeed_smooth c L W k).contDiffAt hs0 (gridSeed_zero c L W k)
      hW hWL hK hE (chartOrder weighted) _ hwidth
    intro n hn hnm
    let j : Fin (chartOrder weighted) := ⟨n-1,by omega⟩
    have hj : order j = n := by unfold order; dsimp only [j]; omega
    have h := herror j
    rw [hj] at h
    have hh := (div_le_iff₀ hw).mp (h.trans hc₁)
    apply (le_div_iff₀ (pow_pos hl _)).mpr
    have hright := gridSeed_derivative c L W k j
    rw [hj] at hright
    simpa only [hright, one_mul] using hh

/-- Every actual selected chart row uses only the first six or twelve seed derivatives,
and at a fixed seed the value is determined by the actual normalized sextic. -/
theorem chart_rows_fixed_by_seed_and_phase (weighted : Bool)
    {J : PaperI.CoefficientSpace 6} {g g' : Plane → ℝ}
    (hg : IsRootGerm J g) (hg' : IsRootGerm J g')
    (seed seed' : ℝ → ℝ) (hs : ContDiffAt ℝ ω seed 0) (hs' : ContDiffAt ℝ ω seed' 0)
    (h0 : seed 0 = 0) (h0' : seed' 0 = 0)
    (hjet : ∀ j : Fin (chartOrder weighted),
      iteratedDeriv (order j) seed 0 = iteratedDeriv (order j) seed' 0)
    (k : Fin 3) (r : ℕ × ℕ) (hr : r ∈ outputRows weighted k) :
    mixedJet (originalSeedBlock J g seed k) r.1 r.2 0 =
      mixedJet (originalSeedBlock J g' seed' k) r.1 r.2 0 := by
  have hi := (chart_output_indices weighted).2.2.2 k r hr
  have hfg : ContDiffAt ℝ ω (coefficientBlocks J g k ∘ Prod.swap) 0 :=
    ContDiffAt.comp (f := Prod.swap) (0 : Plane) (coefficientBlocks_smooth J g hg.1 k)
      (contDiffAt_snd.prodMk contDiffAt_fst)
  obtain ⟨U,hU,hU0,hfU⟩ := smooth_neighborhood hfg
  obtain ⟨V,hV,hV0,hsV⟩ := smooth_neighborhood hs
  obtain ⟨V',hV',hV0',hsV'⟩ := smooth_neighborhood hs'
  have h := shear_jet_locality hU hfU (hV.inter hV') (hsV.mono inter_subset_left)
    (hsV'.mono inter_subset_right) hU0 ⟨hV0,hV0'⟩ h0 h0' r.1 r.2
    (fun j hj hji => by
      let l : Fin (chartOrder weighted) := ⟨j-1,by omega⟩
      have hl : order l = j := by unfold order; dsimp only [l]; omega
      simpa only [hl] using hjet l)
  exact h.trans (fixed_seed_output_germ J g g' hg hg' hs'.continuousAt h0' k r.1 r.2)

/-- The external seed and the normalized sextic determine all the ordinary output rows.
A realizer is used only to evaluate the uniquely determined local graph. -/
def coefficientOutputs (weighted : Bool) (seed : ℝ → ℝ)
    (J : PaperI.CoefficientSpace 6) (hJ : ∃ g, IsRootGerm J g) :
    ((k : Fin 3) → {r : ℕ × ℕ // r ∈ outputRows weighted k} → ℝ) × ℝ :=
  (fun k r => mixedJet (originalSeedBlock J (Classical.choose hJ) seed k) r.1.1 r.1.2 0,
    thirdNormalValue J)

/-- The choice of a local realizer has no effect on this phase-only map. -/
theorem coefficient_outputs_readout (weighted : Bool) (J : PaperI.CoefficientSpace 6)
    (hJ : ∃ g, IsRootGerm J g) (g : Plane → ℝ) (hg : IsRootGerm J g)
    (seed : ℝ → ℝ) (hs : ContinuousAt seed 0) (hs0 : seed 0 = 0) :
    coefficientOutputs weighted seed J hJ =
      (fun (k : Fin 3) (r : {r : ℕ × ℕ // r ∈ outputRows weighted k}) =>
        mixedJet (originalSeedBlock J g seed k) r.1.1 r.1.2 0, thirdNormalValue J) := by
  apply Prod.ext
  · funext k r
    exact fixed_seed_output_germ J (Classical.choose hJ) g (Classical.choose_spec hJ) hg
      hs hs0 k r.1.1 r.1.2
  · rfl

/-- Rounding retains the permitted polynomial ranges of the relative slope and
the second Taylor coefficient. The latter change is at most cW/(2L²). -/
theorem rounded_slope_and_quadratic_ranges {A c L W : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (hc₁ : c ≤ 1) (hW : 1 ≤ W) (hWL : W ≤ L)
    {m : ℕ} (hm : 2 ≤ m) (seed : ℝ → ℝ)
    (hsize : ∀ j : Fin m, |iteratedDeriv (order j) seed 0| ≤ seedRadius A L j) :
    ∃ k ∈ seedGrid (m := m) A c L W,
      (∀ j : Fin m, |iteratedDeriv (order j) (gridSeed c L W k) 0 - iteratedDeriv (order j) seed 0| *
        L^order j / W ≤ c) ∧
      |iteratedDeriv 1 (gridSeed c L W k) 0| ≤ (A+1)*L ∧
      |iteratedDeriv 2 (gridSeed c L W k) 0 / 2| ≤ (A+1)*L ∧
      |iteratedDeriv 2 (gridSeed c L W k) 0 / 2 - iteratedDeriv 2 seed 0 / 2| ≤ c*W/(2*L^2) := by
  obtain ⟨_,_,hnet⟩ := fixed_grid_counts hA hc hc₁ hW hWL
  obtain ⟨k,hk,hscale,hsmall⟩ := hnet m (fun j => iteratedDeriv (order j) seed 0) hsize
  have hL : 1 ≤ L := hW.trans hWL
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hWpos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  let j₀ : Fin m := ⟨0,by omega⟩
  let j₁ : Fin m := ⟨1,by omega⟩
  have hseed0 : |iteratedDeriv 1 seed 0| ≤ A*L := by
    simpa [seedRadius,order,j₀] using hsize j₀
  have hseed1 : |iteratedDeriv 2 seed 0| ≤ A*L := by
    have hh := hsize j₁
    change |iteratedDeriv 2 seed 0| ≤ A*L^((3 : ℤ)-2) at hh
    norm_num at hh
    simpa using hh
  have herr (j : Fin m) : |iteratedDeriv (order j) (gridSeed c L W k) 0 -
      iteratedDeriv (order j) seed 0| * L^order j / W ≤ c := by
    simpa only [gridSeed_derivative] using hscale j
  have h₁ : |iteratedDeriv 1 (gridSeed c L W k) 0 - iteratedDeriv 1 seed 0| ≤ 1 := by
    have h := hsmall j₀ (by simp [j₀,order])
    rw [← gridSeed_derivative] at h
    exact h
  have h₂ : |iteratedDeriv 2 (gridSeed c L W k) 0 - iteratedDeriv 2 seed 0| ≤ 1 := by
    have h := hsmall j₁ (by simp [j₁,order])
    rw [← gridSeed_derivative] at h
    exact h
  have habs (x y : ℝ) : |x| ≤ |x-y|+|y| := by
    nth_rw 1 [show x = (x-y)+y by ring]
    exact abs_add_le _ _
  have hslope := (habs _ _).trans (add_le_add h₁ hseed0)
  have hquad := (habs _ _).trans (add_le_add h₂ hseed1)
  refine ⟨k,hk,herr,?_,?_,?_⟩
  · linarith only [hslope,hL]
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    nlinarith only [hquad,hL,mul_nonneg hA hLpos.le]
  · have h := herr j₁
    change |iteratedDeriv 2 (gridSeed c L W k) 0 - iteratedDeriv 2 seed 0| * L^2 / W ≤ c at h
    have ht := (div_le_iff₀ hWpos).mp h
    have hdiff : iteratedDeriv 2 (gridSeed c L W k) 0 / 2 - iteratedDeriv 2 seed 0 / 2 =
        (iteratedDeriv 2 (gridSeed c L W k) 0 - iteratedDeriv 2 seed 0) / 2 := by ring
    rw [hdiff,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (le_div_iff₀ (by positivity : 0 < 2*L^2)).mpr
    convert ht using 1
    ring

end PaperII.RelativeSeedGridsWhole
