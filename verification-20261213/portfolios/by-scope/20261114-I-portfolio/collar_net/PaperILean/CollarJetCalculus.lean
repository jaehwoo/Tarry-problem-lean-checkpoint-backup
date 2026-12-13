import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

namespace PaperI.CollarNet

open Filter Function Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The endpoint operator norm through one fixed total order. -/
def JetLE (N : ℕ) (f : E → F) (x : E) (B : ℝ) : Prop :=
  ∀ i ≤ N, ‖iteratedFDeriv ℝ i f x‖ ≤ B

theorem JetLE.mono {N : ℕ} {f : E → F} {x : E} {B C : ℝ}
    (hf : JetLE N f x B) (hB : B ≤ C) : JetLE N f x C :=
  fun i hi => (hf i hi).trans hB

theorem JetLE.value {N : ℕ} {f : E → F} {x : E} {B : ℝ} (hf : JetLE N f x B) : ‖f x‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_zero] using hf 0 (Nat.zero_le N)

theorem coe_order_le {i N : ℕ} (h : i ≤ N) : (i : WithTop ℕ∞) ≤ N := by
  exact_mod_cast h

theorem JetLE.congr {N : ℕ} {f g : E → F} {x : E} {B : ℝ}
    (hf : JetLE N f x B) (he : g =ᶠ[𝓝 x] f) : JetLE N g x B := fun i hi => by
  have he' : g =ᶠ[𝓝[Set.univ] x] f := by simpa using he
  have hiter := he'.iteratedFDerivWithin_eq (𝕜 := ℝ) (he.eq_of_nhds) i
  rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hiter
  rw [hiter]
  exact hf i hi

theorem JetLE.add {N : ℕ} {f g : E → F} {x : E} {B C : ℝ}
    (hfs : ContDiffAt ℝ N f x) (hgs : ContDiffAt ℝ N g x)
    (hf : JetLE N f x B) (hg : JetLE N g x C) : JetLE N (fun y => f y + g y) x (B+C) := by
  intro i hi
  rw [iteratedFDeriv_add_apply' (hfs.of_le (coe_order_le hi)) (hgs.of_le (coe_order_le hi))]
  exact (norm_add_le _ _).trans (add_le_add (hf i hi) (hg i hi))

theorem JetLE.post {N : ℕ} {f : E → F} {x : E} {B : ℝ} (A : F →L[ℝ] G)
    (hfs : ContDiffAt ℝ N f x) (hf : JetLE N f x B) : JetLE N (A ∘ f) x (‖A‖ * B) := by
  intro i hi
  rw [A.iteratedFDeriv_comp_left hfs (coe_order_le hi)]
  exact (A.norm_compContinuousMultilinearMap_le _).trans (by gcongr; exact hf i hi)

theorem JetLE.neg {N : ℕ} {f : E → F} {x : E} {B : ℝ}
    (hfs : ContDiffAt ℝ N f x) (hf : JetLE N f x B) : JetLE N (fun y => -f y) x B := by
  intro i hi
  have he : (fun y => -f y) = fun y => (-1 : ℝ) • f y := by ext y; simp
  rw [he, iteratedFDeriv_const_smul_apply' (hfs.of_le (coe_order_le hi)), neg_one_smul, norm_neg]
  exact hf i hi

theorem JetLE.sub {N : ℕ} {f g : E → F} {x : E} {B C : ℝ}
    (hfs : ContDiffAt ℝ N f x) (hgs : ContDiffAt ℝ N g x)
    (hf : JetLE N f x B) (hg : JetLE N g x C) : JetLE N (fun y => f y - g y) x (B+C) := by
  simpa only [sub_eq_add_neg] using hf.add hfs hgs.neg (hg.neg hgs)

theorem JetLE.const_smul {N : ℕ} {f : E → F} {x : E} {B : ℝ} (a : ℝ)
    (hfs : ContDiffAt ℝ N f x) (hf : JetLE N f x B) : JetLE N (fun y => a • f y) x (‖a‖ * B) := by
  intro i hi
  rw [iteratedFDeriv_const_smul_apply' (hfs.of_le (coe_order_le hi))]
  exact (norm_smul_le a _).trans (mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _))

theorem JetLE.prodMk {N : ℕ} {f : E → F} {g : E → G} {x : E} {B : ℝ}
    (hfs : ContDiffAt ℝ N f x) (hgs : ContDiffAt ℝ N g x)
    (hf : JetLE N f x B) (hg : JetLE N g x B) : JetLE N (fun y => (f y,g y)) x B := by
  intro i hi
  have hs := hfs.prodMk hgs
  have hfst := (ContinuousLinearMap.fst ℝ F G).iteratedFDeriv_comp_left hs (coe_order_le hi)
  have hsnd := (ContinuousLinearMap.snd ℝ F G).iteratedFDeriv_comp_left hs (coe_order_le hi)
  let T := iteratedFDeriv ℝ i (fun y => (f y, g y)) x
  have h₁ : (ContinuousLinearMap.fst ℝ F G).compContinuousMultilinearMap T =
      iteratedFDeriv ℝ i f x := hfst.symm
  have h₂ : (ContinuousLinearMap.snd ℝ F G).compContinuousMultilinearMap T =
      iteratedFDeriv ℝ i g x := hsnd.symm
  change ‖T‖ ≤ B
  apply T.opNorm_le_bound ((norm_nonneg _).trans (hf i hi))
  intro v
  change max ‖(T v).1‖ ‖(T v).2‖ ≤ B * ∏ j, ‖v j‖
  rw [max_le_iff]
  have hpos : 0 ≤ ∏ j, ‖v j‖ := by positivity
  constructor
  · have he := congrArg (fun S : E [×i]→L[ℝ] F => S v) h₁
    change (T v).1 = _ at he
    rw [he]
    exact ((iteratedFDeriv ℝ i f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hf i hi) hpos)
  · have he := congrArg (fun S : E [×i]→L[ℝ] G => S v) h₂
    change (T v).2 = _ at he
    rw [he]
    exact ((iteratedFDeriv ℝ i g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hg i hi) hpos)

/-- One fixed real constant for the number of derivative partitions through `N`. -/
def partitionBound (N : ℕ) : ℝ :=
  1 + ∑ i ∈ Finset.range (N+1), (Fintype.card (OrderedFinpartition i) : ℝ)

theorem one_le_partitionBound (N : ℕ) : 1 ≤ partitionBound N := by
  unfold partitionBound
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

theorem JetLE.comp {N : ℕ} {f : E → F} {g : F → G} {x : E} {B C : ℝ}
    (hfs : ContDiffAt ℝ N f x) (hgs : ContDiffAt ℝ N g (f x))
    (hf : JetLE N f x B) (hg : JetLE N g (f x) C) (hB : 1 ≤ B) :
    JetLE N (g ∘ f) x (partitionBound N * C * B ^ N) := by
  classical
  intro i hi
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg 0 (Nat.zero_le _))
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  rw [iteratedFDeriv_comp hgs hfs (coe_order_le hi), FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : OrderedFinpartition i, C * B ^ N := by
      apply Finset.sum_le_sum
      intro p _
      rw [FormalMultilinearSeries.compAlongOrderedFinpartition]
      refine (p.norm_compAlongOrderedFinpartition_le _ _).trans ?_
      have hprod : ∏ j : Fin p.length, ‖ftaylorSeries ℝ f x (p.partSize j)‖ ≤ B ^ p.length := by
        have he : (∏ _ : Fin p.length, B) = B ^ p.length := by simp
        rw [← he]
        apply Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hf _ ((p.partSize_le j).trans hi))
      exact mul_le_mul (hg _ (p.length_le.trans hi)) (hprod.trans
        (pow_le_pow_right₀ hB (p.length_le.trans hi))) (by positivity) hC
    _ = Fintype.card (OrderedFinpartition i) * (C * B ^ N) := by simp
    _ ≤ partitionBound N * C * B ^ N := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC (pow_nonneg hB₀ _))
      have hs := Finset.single_le_sum (f := fun j => (Fintype.card (OrderedFinpartition j) : ℝ))
        (fun j _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      have he : (∑ j ∈ Finset.range (N+1), (Fintype.card (OrderedFinpartition j) : ℝ)) ≤
          partitionBound N := by
        unfold partitionBound
        exact le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 from zero_le_one)
      exact hs.trans he

theorem iterated_linear_succ_succ (A : E →L[ℝ] F) (i : ℕ) (x : E) :
    iteratedFDeriv ℝ (i+2) A x = 0 := by
  ext v
  rw [iteratedFDeriv_succ_apply_right]
  simp [ContinuousLinearMap.fderiv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]

theorem JetLE.linear {N : ℕ} {A : E →L[ℝ] F} {B : ℝ} (hA : ‖A‖ ≤ B) :
    JetLE N A 0 B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hA
  intro i hi
  obtain _ | _ | i := i
  · simpa [norm_iteratedFDeriv_zero] using hB
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, A.fderiv]
    exact hA
  · simpa [iterated_linear_succ_succ] using hB

theorem JetLE.const {N : ℕ} {a : F} {x : E} {B : ℝ} (ha : ‖a‖ ≤ B) :
    JetLE N (fun _ : E => a) x B := by
  intro i hi
  obtain _ | i := i
  · simpa only [norm_iteratedFDeriv_zero] using ha
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
    exact (norm_nonneg _).trans ha

theorem JetLE.fderiv {N : ℕ} {f : E → F} {x : E} {B : ℝ}
    (hf : JetLE (N+1) f x B) : JetLE N (fderiv ℝ f) x B := fun i hi => by
  rw [norm_iteratedFDeriv_fderiv]
  exact hf _ (Nat.succ_le_succ hi)

theorem JetLE.lower {N K : ℕ} {f : E → F} {x : E} {B : ℝ}
    (hf : JetLE N f x B) (hK : K ≤ N) : JetLE K f x B :=
  fun i hi => hf i (hi.trans hK)

theorem linear_pre_iterated {N i : ℕ} {f : E → F} {y : G} (A : G →L[ℝ] E)
    (hfs : ContDiffAt ℝ N f (A y)) (hi : i ≤ N) :
    iteratedFDeriv ℝ i (f ∘ A) y =
      (iteratedFDeriv ℝ i f (A y)).compContinuousLinearMap fun _ => A := by
  obtain ⟨U,hU,hfu⟩ := hfs.contDiffOn le_rfl (by simp)
  obtain ⟨V,hVU,hV,hyV⟩ := mem_nhds_iff.mp hU
  have hAV : IsOpen (A ⁻¹' V) := hV.preimage A.continuous
  have h := A.iteratedFDerivWithin_comp_right (hfu.mono hVU) hV.uniqueDiffOn
    hAV.uniqueDiffOn hyV (coe_order_le hi)
  rwa [iteratedFDerivWithin_of_isOpen _ hAV hyV, iteratedFDerivWithin_of_isOpen _ hV hyV] at h

theorem JetLE.pre {N : ℕ} {f : E → F} {y : G} {B : ℝ} (A : G →L[ℝ] E)
    (hfs : ContDiffAt ℝ N f (A y)) (hf : JetLE N f (A y) B) (hA : ‖A‖ ≤ 1) :
    JetLE N (f ∘ A) y B := by
  intro i hi
  rw [linear_pre_iterated A hfs hi]
  have hprod : (∏ _ : Fin i, ‖A‖) ≤ 1 := by
    simpa using Finset.prod_le_prod (f := fun _ : Fin i => ‖A‖) (g := fun _ => (1 : ℝ))
      (fun _ _ => norm_nonneg _) (fun _ _ => hA) (s := Finset.univ)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) hprod).trans (hf i hi)

/-- A local bilinear endpoint bound, valid for finite regularity. -/
theorem JetLE.bilinear {N : ℕ} {f : E → F} {g : E → G} {x : E} {B C : ℝ}
    (A : F →L[ℝ] G →L[ℝ] H) (hA : ‖A‖ ≤ 1)
    (hfs : ContDiffAt ℝ N f x) (hgs : ContDiffAt ℝ N g x)
    (hf : JetLE N f x B) (hg : JetLE N g x C) :
    JetLE N (fun y => A (f y) (g y)) x ((2 : ℝ)^N * B * C) := by
  intro i hi
  have hB : 0 ≤ B := (norm_nonneg _).trans hf.value
  have hC : 0 ≤ C := (norm_nonneg _).trans hg.value
  obtain ⟨U,hU,hfu⟩ := hfs.contDiffOn le_rfl (by simp)
  obtain ⟨V,hV,hgv⟩ := hgs.contDiffOn le_rfl (by simp)
  obtain ⟨W,hWuv,hW,hxW⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  have hfd : ContDiffOn ℝ N f W := hfu.mono (hWuv.trans inter_subset_left)
  have hgd : ContDiffOn ℝ N g W := hgv.mono (hWuv.trans inter_subset_right)
  have hbound := A.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hfd hgd
    hW.uniqueDiffOn hxW (coe_order_le hi) hA
  simp_rw [iteratedFDerivWithin_of_isOpen _ hW hxW] at hbound
  refine hbound.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * B * C := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf j (hj'.trans hi)) (Nat.cast_nonneg _))
        (hg (i-j) ((Nat.sub_le _ _).trans hi)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ)^i * B * C := by
      simp_rw [← Finset.sum_mul]
      have he : (∑ j ∈ Finset.range (i+1), (i.choose j : ℝ)) = (2 : ℝ)^i := by exact_mod_cast Nat.sum_range_choose i
      rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hB) hC

theorem JetLE.mul {N : ℕ} {f g : E → ℝ} {x : E} {B C : ℝ}
    (hfs : ContDiffAt ℝ N f x) (hgs : ContDiffAt ℝ N g x)
    (hf : JetLE N f x B) (hg : JetLE N g x C) :
    JetLE N (fun y => f y * g y) x ((2 : ℝ)^N * B * C) :=
  hf.bilinear (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.opNorm_mul_le _ _) hfs hgs hg

/-- Dependence of reciprocal jets on the zeroth-order pivot is polynomial. -/
theorem reciprocalJetBound {N : ℕ} {a B : ℝ} (hB : 1 ≤ B)
    (hai : |a⁻¹| ≤ B) : JetLE N (Inv.inv : ℝ → ℝ) a (N.factorial * B^(N+1)) := by
  intro i hi
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, show (-1 : ℤ) - ↑i = -((i+1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, ← inv_pow, abs_pow]
  exact mul_le_mul (by exact_mod_cast Nat.factorial_le hi)
    ((pow_le_pow_left₀ (abs_nonneg _) hai _).trans (pow_le_pow_right₀ hB (Nat.succ_le_succ hi)))
    (by positivity) (by positivity)

theorem JetLE.inv {N : ℕ} {f : E → ℝ} {x : E} {B C : ℝ}
    (hfs : ContDiffAt ℝ N f x) (hf : JetLE N f x B) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (h₀ : f x ≠ 0) (hi : |(f x)⁻¹| ≤ C) :
    JetLE N (fun y => (f y)⁻¹) x (partitionBound N * (N.factorial * C^(N+1)) * B^N) :=
  hf.comp hfs (contDiffAt_id.inv h₀) (reciprocalJetBound hC hi) hB

private theorem iterated_eval_fderiv {i : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ (↑i+1) f x) (e : E) (v : Fin i → E) :
    iteratedFDeriv ℝ i (fun y => fderiv ℝ f y e) x v =
      iteratedFDeriv ℝ (i+1) f x (Fin.snoc v e) := by
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  have h := (ContinuousLinearMap.apply ℝ F e).iteratedFDeriv_comp_left
    (hf.fderiv_right (m := i) le_rfl) (by rfl : (i : WithTop ℕ∞) ≤ i)
  exact congrArg (fun S : E [×i]→L[ℝ] F => S v) h

private theorem iterated_eval_two {i : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ (↑i+2) f x) (e₀ e₁ : E) (v : Fin i → E) :
    iteratedFDeriv ℝ (i+2) f x (Fin.snoc (Fin.snoc v e₀) e₁) =
      iteratedFDeriv ℝ (i+2) f x (Fin.snoc (Fin.snoc v e₁) e₀) := by
  have hdif (z : E) (e : E) (hz : ContDiffAt ℝ (↑i+2) f z) :
      fderiv ℝ (fun y => fderiv ℝ f y e) z =
        (ContinuousLinearMap.apply ℝ F e).comp (fderiv ℝ (fderiv ℝ f) z) := by
    exact ((ContinuousLinearMap.apply ℝ F e).hasFDerivAt.comp z
      ((hz.fderiv_right (m:=↑i+1) (by rw [add_assoc]; rfl)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hsym : (fun z => fderiv ℝ (fun y => fderiv ℝ f y e₁) z e₀) =ᶠ[𝓝 x]
      (fun z => fderiv ℝ (fun y => fderiv ℝ f y e₀) z e₁) := by
    have hn : (↑i+2 : WithTop ℕ∞) ≠ ∞ := by
      rw [← show (↑(i+2) : WithTop ℕ∞) = ↑i + 2 by push_cast; rfl]
      intro hh
      exact ENat.coe_ne_top _ (WithTop.coe_eq_coe.mp hh)
    filter_upwards [hf.eventually hn] with z hz
    rw [hdif z e₁ hz, hdif z e₀ hz]
    exact hz.isSymmSndFDerivAt (by simp [minSmoothness]) _ _
  rw [← iterated_eval_fderiv (i := i+1) (by simpa [Nat.cast_add, add_assoc] using hf) e₁,
    ← iterated_eval_fderiv (i := i+1) (by simpa [Nat.cast_add, add_assoc] using hf) e₀]
  have hdiff (e : E) : ContDiffAt ℝ (↑i+1) (fun y => fderiv ℝ f y e) x :=
    (ContinuousLinearMap.apply ℝ F e).contDiff.contDiffAt.comp x
      (hf.fderiv_right (m := ↑i+1) (by rw [add_assoc]; rfl))
  rw [← iterated_eval_fderiv (hdiff e₁) e₀, ← iterated_eval_fderiv (hdiff e₀) e₁]
  have he : (fun z => fderiv ℝ (fun y => fderiv ℝ f y e₁) z e₀) =ᶠ[𝓝[univ] x]
      (fun z => fderiv ℝ (fun y => fderiv ℝ f y e₀) z e₁) := by simpa using hsym
  have hh := he.iteratedFDerivWithin_eq (𝕜 := ℝ) hsym.eq_of_nhds i
  simpa only [iteratedFDerivWithin_univ] using congrArg (fun S : E [×i]→L[ℝ] F => S v) hh

private theorem iterated_adjacent_perm {n : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ (n+1:ℕ) f x) (v : Fin (n+1) → E) (j : Fin n) :
    iteratedFDeriv ℝ (n+1) f x (v ∘ Equiv.swap j.castSucc j.succ) = iteratedFDeriv ℝ (n+1) f x v := by
  induction n generalizing f with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let σ := Equiv.swap j.castSucc j.succ
    let b := v (Fin.last (n+1))
    by_cases h : j = Fin.last n
    · subst j
      let e := v (Fin.last n).castSucc
      let u := Fin.init (Fin.init v)
      have hv : v = Fin.snoc (Fin.snoc u e) b := by
        change v = Fin.snoc (Fin.snoc (Fin.init (Fin.init v)) ((Fin.init v) (Fin.last n))) b
        unfold b
        rw [Fin.snoc_init_self, Fin.snoc_init_self]
      have hw : v ∘ Equiv.swap (Fin.last n).castSucc (Fin.last n).succ = Fin.snoc (Fin.snoc u b) e := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, comp_apply, ← Fin.succ_last, Equiv.swap_apply_right]
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · rw [Fin.snoc_castSucc, Fin.snoc_last, comp_apply, Equiv.swap_apply_left, Fin.succ_last]
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, comp_apply, Equiv.swap_apply_of_ne_of_ne]
            · rfl
            · intro he; exact Fin.castSucc_ne_last i (Fin.castSucc_injective _ he)
            · rw [Fin.succ_last]; exact Fin.castSucc_ne_last _
      rw [hw, hv]
      exact iterated_eval_two (by simpa [Nat.cast_add, add_assoc] using hf) b e u
    · let i : Fin n := j.castPred h
      have hji : i.castSucc = j := Fin.castSucc_castPred j h
      have hi' : i.succ.castSucc = j.succ := by ext; rfl
      have h₀ : (v ∘ σ) (Fin.last (n+1)) = b := by
        apply congrArg v
        exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
          (by rw [← hi']; exact (Fin.castSucc_ne_last _).symm)
      have hinit : Fin.init (v ∘ σ) = Fin.init v ∘ Equiv.swap i.castSucc i.succ := by
        funext r
        change v (Equiv.swap j.castSucc j.succ r.castSucc) =
          v ((Equiv.swap i.castSucc i.succ r).castSucc)
        rw [← hi', ← hji]
        exact congrArg v ((Fin.castSucc_injective _).map_swap _ _ _).symm
      have hf' : ContDiffAt ℝ (↑(n+1)+1) f x := by simpa [Nat.cast_add, add_assoc] using hf
      have hdiff : ContDiffAt ℝ (n+1:ℕ) (fun y => fderiv ℝ f y b) x :=
        (ContinuousLinearMap.apply ℝ F b).contDiff.contDiffAt.comp x
          (hf'.fderiv_right (m := ↑(n+1:ℕ)) le_rfl)
      change iteratedFDeriv ℝ (n+2) f x (v ∘ σ) = iteratedFDeriv ℝ (n+2) f x v
      conv_lhs => rw [← Fin.snoc_init_self (v ∘ σ), h₀, ← iterated_eval_fderiv hf' b, hinit]
      conv_rhs => rw [← Fin.snoc_init_self v, ← iterated_eval_fderiv hf' b]
      exact ih hdiff (Fin.init v) i

/-- Symmetry for finite regularity over the reals. This is needed for
prepared mixed derivatives of a smooth collar, with no analyticity premise. -/
theorem collarIteratedPerm {N n : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ N f x) (hn : n ≤ N) (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  cases n with
  | zero => congr; ext i : 1; exact Fin.elim0 i
  | succ n =>
    let T := iteratedFDeriv ℝ (n+1) f x
    let S : Submonoid (Equiv.Perm (Fin (n+1))) :=
      { carrier := {τ | ∀ w, T (w ∘ τ) = T w}
        one_mem' := fun _ => rfl
        mul_mem' := fun ha hb w => (hb _).trans (ha w) }
    have hin : Submonoid.closure (Set.range fun j : Fin n => Equiv.swap j.castSucc j.succ) ≤ S := by
      rw [Submonoid.closure_le]
      rintro _ ⟨j,rfl⟩ w
      exact iterated_adjacent_perm (hf.of_le (coe_order_le hn)) w j
    rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hin
    exact hin (show σ ∈ ⊤ from trivial) v

private theorem card_le_partitionBound {N i : ℕ} (hi : i ≤ N) :
    (Fintype.card (OrderedFinpartition i) : ℝ) ≤ partitionBound N := by
  have h := Finset.single_le_sum (f := fun j => (Fintype.card (OrderedFinpartition j) : ℝ))
    (fun j _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact h.trans (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 from zero_le_one))

/-- Difference of a finite scalar jet under two parameter maps with the same center. -/
theorem jet_comp_difference {N : ℕ} {f g : E → F} {a : F → G} {x : E} {B C ip : ℝ}
    (hf : ContDiffAt ℝ N f x) (hg : ContDiffAt ℝ N g x) (ha : ContDiffAt ℝ N a (f x))
    (he : f x = g x) (hB : 1 ≤ B) (hC : 0 ≤ C) (hip : 0 ≤ ip)
    (hfj : JetLE N f x B) (hgj : JetLE N g x B) (haj : JetLE N a (f x) C)
    (hd : ∀ i ≤ N, ‖iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i g x‖ ≤ ip)
    {i : ℕ} (hi : i ≤ N) (v : Fin i → E) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖iteratedFDeriv ℝ i (a ∘ f) x v - iteratedFDeriv ℝ i (a ∘ g) x v‖ ≤
      partitionBound N * (C * N * B^N * ip) := by
  classical
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have ha' : ContDiffAt ℝ N a (g x) := he ▸ ha
  rw [iteratedFDeriv_comp ha hf (coe_order_le hi), iteratedFDeriv_comp ha' hg (coe_order_le hi),
    ← he]
  simp only [FormalMultilinearSeries.taylorComp, ContinuousMultilinearMap.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : OrderedFinpartition i, C * N * B^N * ip := by
      apply Finset.sum_le_sum
      intro p _
      let fB : Fin p.length → F := fun b => ftaylorSeries ℝ f x (p.partSize b) (v ∘ p.emb b)
      let gB : Fin p.length → F := fun b => ftaylorSeries ℝ g x (p.partSize b) (v ∘ p.emb b)
      have hprod (b : Fin p.length) : ∏ j, ‖(v ∘ p.emb b) j‖ ≤ 1 := by
        simpa using Finset.prod_le_prod (g := fun _ : Fin (p.partSize b) => (1:ℝ))
          (fun _ _ => norm_nonneg _) (fun j _ => hv (p.emb b j)) (s := Finset.univ)
      have hfj' (b : Fin p.length) : ‖fB b‖ ≤ B := by
        exact ((iteratedFDeriv ℝ (p.partSize b) f x).le_opNorm (v ∘ p.emb b)).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (hprod b)).trans (hfj _ ((p.partSize_le b).trans hi)))
      have hgj' (b : Fin p.length) : ‖gB b‖ ≤ B := by
        exact ((iteratedFDeriv ℝ (p.partSize b) g x).le_opNorm (v ∘ p.emb b)).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (hprod b)).trans (hgj _ ((p.partSize_le b).trans hi)))
      have hdb (b : Fin p.length) : ‖(fB-gB) b‖ ≤ ip := by
        let T := iteratedFDeriv ℝ (p.partSize b) f x - iteratedFDeriv ℝ (p.partSize b) g x
        change ‖T (v ∘ p.emb b)‖ ≤ ip
        exact (T.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hprod b)).trans
          (hd _ ((p.partSize_le b).trans hi)))
      have hnv : ‖fB-gB‖ ≤ ip := (pi_norm_le_iff_of_nonneg hip).mpr hdb
      have hmax : max ‖fB‖ ‖gB‖ ≤ B := max_le_iff.mpr ⟨
        (pi_norm_le_iff_of_nonneg hB₀).mpr hfj', (pi_norm_le_iff_of_nonneg hB₀).mpr hgj'⟩
      let T := iteratedFDeriv ℝ p.length a (f x)
      change ‖T fB - T gB‖ ≤ _
      refine (T.norm_image_sub_le _ _).trans ?_
      rw [Fintype.card_fin]
      have hp : p.length ≤ N := p.length_le.trans hi
      have he : max ‖fB‖ ‖gB‖ ^ (p.length-1) ≤ B^N :=
        (pow_le_pow_left₀ (by positivity) hmax _).trans
          (pow_le_pow_right₀ hB ((Nat.sub_le _ _).trans hp))
      gcongr
      exact haj _ hp
    _ = (Fintype.card (OrderedFinpartition i) : ℝ) * (C * N * B^N * ip) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_partitionBound hi) (by positivity)

end
end PaperI.CollarNet
