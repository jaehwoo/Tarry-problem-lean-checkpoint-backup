import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import PaperILean.PaperIIVOutputBand
import Mathlib.Tactic

open Filter Set Asymptotics
open scoped Topology ContDiff BigOperators

namespace PaperII.MovingCurve

open VOutputBand

noncomputable section

private theorem local_taylor {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) :
    (fun t => f t - ∑ k ∈ Finset.range (n+1), iteratedDeriv k f x / (k.factorial : ℝ) *
      (t-x)^k) =o[𝓝 x] (fun t => (t-x)^n) := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hu
  have hb := Metric.ball_mem_nhds x hr
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hball := convex_ball x r
  have H := taylor_isLittleO hball hx (hfu.mono hru)
  rw [nhdsWithin_eq_nhds.mpr hb] at H
  apply H.congr_left
  intro t
  rw [taylor_within_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have he : iteratedDerivWithin k f (Metric.ball x r) x = iteratedDeriv k f x := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (Metric.isOpen_ball.uniqueDiffOn)
        (hf.of_le (by exact_mod_cast hk')) hx]
  rw [he, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem iterated_zero_of_remainder {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (h : f =o[𝓝 x] (fun t => (t-x)^n)) :
    iteratedDeriv n f x = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hl (k : ℕ) (hk : k < n) : iteratedDeriv k f x = 0 := by
      have hsub : (fun t : ℝ => (t-x)^n) =o[𝓝 x] (fun t => (t-x)^k) := by
        have HT : Tendsto (fun t : ℝ => t-x) (𝓝 x) (𝓝 0) := by
          simpa using (continuousAt_id.sub (show ContinuousAt (fun _ : ℝ => x) x from continuousAt_const)).tendsto
        exact (isLittleO_pow_pow hk).comp_tendsto HT
      exact ih k hk (hf.of_le (by exact_mod_cast hk.le)) (h.isBigO.trans_isLittleO hsub)
    have HR := local_taylor hf
    have ht : (fun t => ∑ k ∈ Finset.range (n+1), iteratedDeriv k f x / (k.factorial : ℝ) *
        (t-x)^k) =o[𝓝 x] (fun t => (t-x)^n) :=
      (h.sub HR).congr_left (fun t => by ring)
    have hsingle (t : ℝ) : (∑ k ∈ Finset.range (n+1),
        iteratedDeriv k f x / (k.factorial : ℝ) * (t-x)^k) =
          iteratedDeriv n f x / (n.factorial : ℝ) * (t-x)^n := by
      apply Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))
      intro k hk hne
      rw [hl k (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne), zero_div, zero_mul]
    have hsmall := ht.congr_left hsingle
    apply Classical.byContradiction
    intro hne
    have hcoef : iteratedDeriv n f x / (n.factorial : ℝ) ≠ 0 :=
      div_ne_zero hne (by exact_mod_cast Nat.factorial_ne_zero n)
    have hh := (isLittleO_const_mul_left_iff hcoef).mp hsmall
    exact (isLittleO_irrefl ((frequently_gt_nhds x).mono fun t ht =>
      pow_ne_zero _ (sub_ne_zero.mpr ht.ne'))) hh

private theorem deriv_iterated_smooth {f : ℝ → ℝ} {x : ℝ} {n k : ℕ}
    (h : ContDiffAt ℝ ((n : WithTop ℕ∞) + k) f x) :
    ContDiffAt ℝ n (iteratedDeriv k f) x :=
  (h.iteratedFDeriv_right le_rfl).continuousLinearMap_comp
    ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.toLinearIsometry.toContinuousLinearMap)

private theorem horizontal_affine_deriv {f : GraphPlane → ℝ} {y z a s : ℝ}
    (hf : DifferentiableAt ℝ f (y + a*s,z)) :
    deriv (fun t => f (y+a*t,z)) s = a * graphY f (y+a*s,z) := by
  have hline : HasDerivAt (fun t : ℝ => ((y+a*t : ℝ), z)) (a,0) s := by
    simpa using (((hasDerivAt_id s).const_mul a).const_add y).prodMk (hasDerivAt_const s z)
  rw [show deriv (fun t => f (y+a*t,z)) s =
    fderiv ℝ f (y+a*s,z) (a,0) from (hf.hasFDerivAt.comp_hasDerivAt s hline).deriv]
  have hvec : ((a,0) : GraphPlane) = a • ((1,0) : GraphPlane) := by ext <;> simp
  rw [hvec, map_smul]
  rfl

private theorem horizontal_repeat_smooth {f : GraphPlane → ℝ} {p : GraphPlane} {n k : ℕ}
    (hf : ContDiffAt ℝ ((n : WithTop ℕ∞) + k) f p) :
    ContDiffAt ℝ n (graphY^[k] f) p := by
  induction k generalizing n f with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hp := ih (n := n+1) (by
      simpa only [Nat.cast_succ, add_assoc, add_comm (1 : WithTop ℕ∞) k] using hf)
    exact (hp.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem horizontal_affine_iterated {f : GraphPlane → ℝ} {y z a s : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f (y+a*s,z)) :
    iteratedDeriv n (fun t => f (y+a*t,z)) s = a^n * (graphY^[n] f) (y+a*s,z) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hline : ContinuousAt (fun t : ℝ => ((y+a*t : ℝ),z)) s := by fun_prop
    have hex : deriv (fun t => f (y+a*t,z)) =ᶠ[𝓝 s]
      fun t => a * graphY f (y+a*t,z) := by
      have H := hline.tendsto.eventually (hf.eventually (by simp))
      filter_upwards [H] with t ht
      exact horizontal_affine_deriv (ht.differentiableAt (by exact_mod_cast (Nat.succ_pos n)))
    rw [hex.iteratedDeriv_eq n]
    have hY : ContDiffAt ℝ n (graphY f) (y+a*s,z) := by
      apply (hf.fderiv_right (by push_cast; rfl)).clm_apply
      exact contDiffAt_const
    have hline' : ContDiffAt ℝ n (fun t : ℝ => ((y+a*t : ℝ),z)) s := by fun_prop
    have hcomp : ContDiffAt ℝ n (fun t => graphY f (y+a*t,z)) s := hY.comp s hline'
    rw [iteratedDeriv_const_mul hcomp, ih hY, pow_succ]
    ring

private theorem transverse_remainder {φ : GraphPlane → ℝ} {y δ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 4 φ (y t₀,t₀))
    (hy : ContinuousAt y t₀) (hδ : ContinuousAt δ t₀) (hzero : δ t₀ = 0) :
    (fun t => φ (y t-δ t,t) -
      (φ (y t,t) - δ t * graphY φ (y t,t) +
       δ t^2/2 * graphY (graphY φ) (y t,t) -
       δ t^3/6 * graphY (graphY (graphY φ)) (y t,t))) =O[𝓝 t₀] (fun t => δ t^4) := by
  let p : GraphPlane := (y t₀,t₀)
  let D := graphY^[4] φ
  have hD : ContinuousAt D p := (horizontal_repeat_smooth
    (n := 0) (k := 4) (by simpa using hφ)).continuousAt
  let C : ℝ := ‖D p‖ + 1

  have hDclose : ∀ᶠ q in 𝓝 p, ‖D q‖ < C :=
    hD.norm.eventually_lt continuousAt_const (by dsimp [C]; linarith)
  have hreg := (hφ.eventually (by simp)).and hDclose
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hreg
  have hγ : ContinuousAt (fun t => ((y t,t) : GraphPlane)) t₀ :=
    hy.prodMk continuousAt_id
  have hn : ∀ᶠ t in 𝓝 t₀, (y t,t) ∈ Metric.ball p (r / 2) :=
    hγ.tendsto.eventually (Metric.ball_mem_nhds p (by positivity))
  have hd : ∀ᶠ t in 𝓝 t₀, ‖δ t‖ < r/2 :=
    hδ.norm.eventually_lt continuousAt_const (by simp [hzero, hr])
  apply (IsBigOWith.of_bound (c := C / 6) ?_).isBigO
  filter_upwards [hn,hd] with t ht hdt
  let line : ℝ → GraphPlane := fun u => (y t + (-δ t)*u,t)
  have hu : ∀ u ∈ Icc (0:ℝ) 1, line u ∈ Metric.ball p r := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm]
    have ht' : ‖((y t,t):GraphPlane)-p‖ < r/2 := by simpa [Metric.mem_ball, dist_eq_norm] using ht
    have hshift : ‖(((-δ t)*u,0):GraphPlane)‖ ≤ ‖δ t‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_mul, norm_neg]
      have hnorm : ‖u‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hu.1] using hu.2
      exact mul_le_of_le_one_right (norm_nonneg _) hnorm
    have he : line u-p = (((-δ t)*u,0):GraphPlane)+((y t,t)-p) := by
      ext
      · simp [line]
        ring
      · simp [line]
    rw [he]
    linarith only [norm_add_le (((-δ t)*u,0):GraphPlane) ((y t,t)-p), hshift, ht', hdt]
  have H (u : ℝ) (hu' : u ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 4 φ (line u) :=
    (hball (hu u hu')).1
  have hsmooth : ContDiffOn ℝ 4 (φ ∘ line) (Icc (0:ℝ) 1) := by
    intro u hu'
    have hline : ContDiffAt ℝ 4 line u := by dsimp [line]; fun_prop
    exact ((H u hu').comp u hline).contDiffWithinAt
  have het {k : ℕ} (hk : k ≤ 4) {u : ℝ} (hu' : u ∈ Icc (0:ℝ) 1) :
      iteratedDerivWithin k (φ ∘ line) (Icc (0:ℝ) 1) u =
        (-δ t)^k * (graphY^[k] φ) (line u) := by
    have hi : ContDiffAt ℝ k φ (line u) := (H u hu').of_le (by exact_mod_cast hk)
    have hline : ContDiffAt ℝ k line u := by dsimp [line]; fun_prop
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one) (hi.comp u hline) hu',
      ← iteratedDeriv_eq_iteratedFDeriv]
    exact horizontal_affine_iterated hi
  have Hbound (u : ℝ) (hu' : u ∈ Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin 4 (φ ∘ line) (Icc (0:ℝ) 1) u‖ ≤ C * ‖δ t‖^4 := by
    rw [het (le_refl 4) hu', norm_mul, norm_pow, norm_neg, mul_comm C]
    exact mul_le_mul_of_nonneg_left ((hball (hu u hu')).2.le) (pow_nonneg (norm_nonneg _) _)
  have hmem : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have HR := taylor_mean_remainder_bound (n := 3) (x := 1) (C := C * ‖δ t‖^4)
    (show (0:ℝ) ≤ 1 by norm_num) hsmooth (by simp) Hbound
  have Hev : taylorWithinEval (φ ∘ line) 3 (Icc (0:ℝ) 1) 0 1 =
      φ (y t,t) - δ t * graphY φ (y t,t) +
       δ t^2/2 * graphY (graphY φ) (y t,t) -
       δ t^3/6 * graphY (graphY (graphY φ)) (y t,t) := by
    simp only [taylor_within_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [het (k := 0) (by decide) hmem, het (k := 1) (by decide) hmem,
      het (k := 2) (by decide) hmem, het (k := 3) (by decide) hmem]
    norm_num [line, Function.iterate_succ_apply', smul_eq_mul]
    ring
  rw [Hev] at HR
  convert HR using 1
  · simp [line, Function.comp_def, sub_eq_add_neg]
  · rw [norm_pow]
    norm_num
    ring

private theorem iterated_prod_sum {f g : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    iteratedDeriv n (fun t => f t * g t) x =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        iteratedDeriv k f x * iteratedDeriv (n-k) g x := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    have hf' : ContDiffAt ℝ n (deriv f) x := by
      simpa [iteratedDeriv_one] using deriv_iterated_smooth (k := 1)
        (by exact_mod_cast hf)
    have hg' : ContDiffAt ℝ n (deriv g) x := by
      simpa [iteratedDeriv_one] using deriv_iterated_smooth (k := 1)
        (by exact_mod_cast hg)
    rw [iteratedDeriv_succ']
    have heq : deriv (fun t => f t * g t) =ᶠ[𝓝 x] fun t => deriv f t * g t + f t * deriv g t := by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with t hft hgt
      exact deriv_mul (hft.differentiableAt (by exact_mod_cast Nat.succ_pos n))
        (hgt.differentiableAt (by exact_mod_cast Nat.succ_pos n))
    rw [heq.iteratedDeriv_eq n]
    have hfₙ := hf.of_le (show (n : WithTop ℕ∞) ≤ ((n+1 : ℕ) : WithTop ℕ∞) by exact_mod_cast n.le_succ)
    have hgₙ := hg.of_le (show (n : WithTop ℕ∞) ≤ ((n+1 : ℕ) : WithTop ℕ∞) by exact_mod_cast n.le_succ)
    rw [show (fun t => deriv f t * g t + f t * deriv g t) =
        (fun t => deriv f t * g t) + (fun t => f t * deriv g t) from rfl,
      iteratedDeriv_add (hf'.mul hgₙ) (hfₙ.mul hg'), ih hf' hgₙ, ih hfₙ hg']
    simp only [← iteratedDeriv_succ']
    let F := fun (k : ℕ) => iteratedDeriv k f x
    let G := fun (k : ℕ) => iteratedDeriv k g x
    change (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * F (k+1) * G (n-k)) +
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * F k * G (n-k+1)) =
      ∑ k ∈ Finset.range (n+1+1), ((n+1).choose k : ℝ) * F k * G (n+1-k)
    rw [Finset.sum_range_succ' (f := fun k =>
      ((n+1).choose k : ℝ) * F k * G (n+1-k)),
      Finset.sum_range_succ' (f := fun k =>
        (n.choose k : ℝ) * F k * G (n-k+1))]
    have h0 : (n.choose 0 : ℝ) * F 0 * G (n-0+1) =
        ((n+1).choose 0 : ℝ) * F 0 * G (n+1-0) := by simp
    rw [h0, ← add_assoc]
    apply (add_left_inj (↑((n + 1).choose 0) * F 0 * G (n + 1 - 0))).mpr
    let A := fun k => (n.choose k : ℝ) * F (k+1) * G (n-k)
    let B := fun k => (n.choose (k+1) : ℝ) * F (k+1) * G (n-(k+1)+1)
    let T := fun k => ((n+1).choose (k+1) : ℝ) * F (k+1) * G (n+1-(k+1))
    change (∑ k ∈ Finset.range (n+1), A k) + (∑ k ∈ Finset.range n, B k) =
      ∑ k ∈ Finset.range (n+1), T k
    rw [Finset.sum_range_succ A, Finset.sum_range_succ T,
      add_right_comm, ← Finset.sum_add_distrib]
    have htop : A n = T n := by simp [A,T]
    rw [htop]
    apply (add_left_inj (T n)).mpr
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range.mp hk
    have hsub : n - (k+1) + 1 = n-k := by omega
    simp only [A, B, T, Nat.add_sub_add_right, hsub, Nat.choose_succ_succ, Nat.cast_add]
    ring

private theorem displacement_deriv {y d : ℝ → ℝ} {t₀ : ℝ} {n : ℕ}
    (hy : ContDiffAt ℝ 1 y t₀) (hchar : deriv y =ᶠ[𝓝 t₀] d) :
    iteratedDeriv (n+2) (fun t => y t - (y t₀ + d t₀*(t-t₀))) t₀ =
      iteratedDeriv n (deriv d) t₀ := by
  have heq : deriv (fun t => y t - (y t₀ + d t₀*(t-t₀))) =ᶠ[𝓝 t₀] fun t => d t - d t₀ := by
    filter_upwards [hy.eventually (by simp), hchar] with t ht hch
    have hline : HasDerivAt (fun t : ℝ => y t₀ + d t₀*(t-t₀)) (d t₀) t := by
      simpa using (((hasDerivAt_id t).sub_const t₀).const_mul (d t₀)).const_add (y t₀)
    exact (((ht.differentiableAt le_rfl).hasDerivAt.sub hline).deriv).trans (by rw [hch])
  rw [show n+2 = n+1+1 by omega, iteratedDeriv_succ', heq.iteratedDeriv_eq (n+1),
    iteratedDeriv_succ']
  have he : deriv (fun t => d t - d t₀) = deriv d := by
    ext t
    simp [sub_eq_add_neg, deriv_add_const]
  rw [he]

private theorem characteristic_rate {d : GraphPlane → ℝ} {y : ℝ → ℝ} {t₀ : ℝ}
    (hd : ContDiffAt ℝ 1 d (y t₀,t₀)) (hy : ContDiffAt ℝ 1 y t₀)
    (hchar : deriv y =ᶠ[𝓝 t₀] fun t => d (y t,t)) :
    deriv (fun t => d (y t,t)) =ᶠ[𝓝 t₀] fun t => nullRate d (y t,t) := by
  have hγ : ContinuousAt (fun t : ℝ => ((y t,t):GraphPlane)) t₀ :=
    hy.continuousAt.prodMk continuousAt_id
  have hn := hγ.tendsto.eventually (hd.eventually (by simp))
  filter_upwards [hn, hy.eventually (by simp), hchar] with t hdt hyt hch
  have hline : HasDerivAt (fun u : ℝ => ((y u,u):GraphPlane)) (d (y t,t), 1) t := by
    simpa only [hch] using (hyt.differentiableAt le_rfl).hasDerivAt.prodMk (hasDerivAt_id t)
  exact (((hdt.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt t (f := fun u : ℝ => ((y u,u):GraphPlane)) hline).deriv :
    deriv (fun u => d (y u,u)) t = nullRate d (y t,t))

/-- II3104–3110. The frozen line uses the initial characteristic slope for its
entire parameter interval. The transverse partials on the right are evaluated
on the actual characteristic. All conditions are on germs at the base point. -/
theorem moving_curve_identity {φ d : GraphPlane → ℝ} {y : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 9 φ (y t₀,t₀)) (hy : ContDiffAt ℝ 6 y t₀)
    (hd : ContDiffAt ℝ 1 d (y t₀,t₀)) (hchar : deriv y =ᶠ[𝓝 t₀] fun t => d (y t,t)) :
    let γ : ℝ → GraphPlane := fun t => (y t,t)
    let v := nullRate d ∘ γ
    let P := graphY φ ∘ γ
    let R := graphY (graphY φ) ∘ γ
    let T := graphY (graphY (graphY φ)) ∘ γ
    iteratedDeriv 6 (fun s => φ (y t₀ + d (γ t₀)*s,t₀+s)) 0 =
      iteratedDeriv 6 (φ ∘ γ) t₀
       - 15 * v t₀ * iteratedDeriv 4 P t₀
       - 20 * deriv v t₀ * iteratedDeriv 3 P t₀
       - 15 * iteratedDeriv 2 v t₀ * iteratedDeriv 2 P t₀
       - 6 * iteratedDeriv 3 v t₀ * deriv P t₀
       - iteratedDeriv 4 v t₀ * P t₀
       + 45 * v t₀^2 * iteratedDeriv 2 R t₀
       + 60 * v t₀ * deriv v t₀ * deriv R t₀
       + (15 * v t₀ * iteratedDeriv 2 v t₀ + 10 * (deriv v t₀)^2) * R t₀
       - 15 * v t₀^3 * T t₀ := by
  intro γ v P R T
  let dγ : ℝ → ℝ := fun t => d (γ t)
  let δ : ℝ → ℝ := fun t => y t - (y t₀ + dγ t₀*(t-t₀))
  let frozen : ℝ → ℝ := fun t => φ (y t₀ + dγ t₀*(t-t₀),t)
  have hγ : ContDiffAt ℝ 6 γ t₀ := hy.prodMk contDiffAt_id
  have hδ : ContDiffAt ℝ 6 δ t₀ := by dsimp [δ]; fun_prop
  have hzero : δ t₀ = 0 := by simp [δ]
  have hchar₀ : deriv y t₀ = dγ t₀ := hchar.eq_of_nhds
  have hδ₁ : deriv δ t₀ = 0 := by
    have hline : HasDerivAt (fun t : ℝ => y t₀ + dγ t₀*(t-t₀)) (dγ t₀) t₀ := by
      simpa using (((hasDerivAt_id t₀).sub_const t₀).const_mul (dγ t₀)).const_add (y t₀)
    exact (((hy.differentiableAt (by decide)).hasDerivAt.sub hline).deriv).trans (sub_eq_zero.mpr hchar₀)
  have hpow : δ =O[𝓝 t₀] (fun t => (t-t₀)^2) := by
    have H := local_taylor (hδ.of_le (show (2 : WithTop ℕ∞) ≤ 6 by decide))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedDeriv_zero, iteratedDeriv_one, hzero, hδ₁, zero_div, zero_mul,
      zero_add] at H
    have H₂ := isBigO_const_mul_self (iteratedDeriv 2 δ t₀ / (2 : ℕ).factorial)
      (fun t => (t-t₀)^2) (𝓝 t₀)
    exact (H.isBigO.add H₂).congr_left (fun t => by ring)
  -- A fourth-order transverse error is eighth-order in the curve parameter.
  have hrem := transverse_remainder (hφ.of_le (by decide)) hy.continuousAt hδ.continuousAt hzero
  have hpow₈ : (fun t => δ t^4) =O[𝓝 t₀] (fun t => (t-t₀)^8) :=
    (hpow.pow 4).congr_right (fun t => by ring)
  have hrem₆ := (hrem.trans hpow₈).trans_isLittleO
    ((isLittleO_pow_pow (show 6 < 8 by decide) (𝕜 := ℝ)).comp_tendsto
       (show Tendsto (fun t : ℝ => t-t₀) (𝓝 t₀) (𝓝 0) by
          simpa using (continuousAt_id.sub (show ContinuousAt (fun _ : ℝ => t₀) t₀ from continuousAt_const)).tendsto))
  have hfv : ContDiffAt ℝ 6 frozen t₀ := by
    have hfrozen : ContDiffAt ℝ 6 (fun t : ℝ => ((y t₀ + dγ t₀*(t-t₀),t):GraphPlane)) t₀ := by
      fun_prop
    have hφ' : ContDiffAt ℝ 6 φ ((y t₀ + dγ t₀*(t₀-t₀),t₀):GraphPlane) := by
      simpa using hφ.of_le (show (6 : WithTop ℕ∞) ≤ 9 by decide)
    exact (hφ'.comp t₀ (f := fun t : ℝ => ((y t₀ + dγ t₀*(t-t₀),t):GraphPlane)) hfrozen : ContDiffAt ℝ 6 frozen t₀)

  have hcv : ContDiffAt ℝ 6 (φ ∘ γ) t₀ := (hφ.of_le (show (6 : WithTop ℕ∞) ≤ 9 by decide)).comp t₀ (f := γ) hγ
  have hP : ContDiffAt ℝ 6 P t₀ := by
    exact (horizontal_repeat_smooth (n := 6) (k := 1)
      (hφ.of_le (by decide))).comp t₀ (f := γ) hγ
  have hR : ContDiffAt ℝ 6 R t₀ := by
    exact (horizontal_repeat_smooth (n := 6) (k := 2)
      (hφ.of_le (by decide))).comp t₀ (f := γ) hγ
  have hT : ContDiffAt ℝ 6 T t₀ := by
    exact (horizontal_repeat_smooth (n := 6) (k := 3) (by simpa using hφ)).comp t₀ (f := γ) hγ
  let correction : ℝ → ℝ := fun t =>
    (φ ∘ γ) t - δ t * P t + δ t^2/2 * R t - δ t^3/6 * T t
  have hcorr : ContDiffAt ℝ 6 correction t₀ :=
    ((hcv.sub (hδ.mul hP)).add (((hδ.pow 2).div_const 2).mul hR)).sub
      (((hδ.pow 3).div_const 6).mul hT)
  have hremainder : (frozen - correction) =o[𝓝 t₀] (fun t => (t-t₀)^6) := by
    refine hrem₆.congr_left ?_
    intro t
    dsimp [frozen, correction, δ, P, R, T, γ]
    congr 2
    ring_nf
  have hderiv : iteratedDeriv 6 frozen t₀ = iteratedDeriv 6 correction t₀ := by
    have H := iterated_zero_of_remainder (hfv.sub hcorr) hremainder
    change iteratedDeriv 6 (frozen - correction) t₀ = 0 at H
    rw [iteratedDeriv_sub hfv hcorr] at H
    exact sub_eq_zero.mp H
  have hshift : iteratedDeriv 6 (fun s => φ (y t₀ + d (γ t₀)*s,t₀+s)) 0 =
      iteratedDeriv 6 frozen t₀ := by
    rw [← show iteratedDeriv 6 frozen (t₀ + 0) = iteratedDeriv 6 frozen t₀ by simp,
      ← congr_fun (iteratedDeriv_comp_const_add 6 frozen t₀) 0]
    congr 2
    funext s
    dsimp [frozen, dγ]
    ring_nf
  rw [hshift, hderiv]
  have hδ₀ : iteratedDeriv 0 δ t₀ = 0 := by simpa using hzero
  have hδone : iteratedDeriv 1 δ t₀ = 0 := by simpa using hδ₁
  have hv : deriv dγ =ᶠ[𝓝 t₀] v :=
    characteristic_rate hd (hy.of_le (by decide)) hchar
  have hδrate (n : ℕ) : iteratedDeriv (n+2) δ t₀ = iteratedDeriv n v t₀ :=
    (displacement_deriv (hy.of_le (by decide)) hchar).trans (hv.iteratedDeriv_eq n)
  let s₁ := fun t => δ t * P t
  let s₂ := fun t => δ t * δ t
  let s₃ := fun t => s₂ t * δ t
  have hs₁ : ContDiffAt ℝ 6 s₁ t₀ := hδ.mul hP
  have hs₂ : ContDiffAt ℝ 6 s₂ t₀ := hδ.mul hδ
  have hs₃ : ContDiffAt ℝ 6 s₃ t₀ := hs₂.mul hδ
  have h₂ (n : ℕ) (hn : n ≤ 6) : iteratedDeriv n s₂ t₀ =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        iteratedDeriv k δ t₀ * iteratedDeriv (n-k) δ t₀ :=
    iterated_prod_sum (hδ.of_le (by exact_mod_cast hn)) (hδ.of_le (by exact_mod_cast hn))
  have h₃ (n : ℕ) (hn : n ≤ 6) : iteratedDeriv n s₃ t₀ =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) *
        iteratedDeriv k s₂ t₀ * iteratedDeriv (n-k) δ t₀ :=
    iterated_prod_sum (hs₂.of_le (by exact_mod_cast hn)) (hδ.of_le (by exact_mod_cast hn))
  have hsplit : iteratedDeriv 6 correction t₀ =
      iteratedDeriv 6 (φ ∘ γ) t₀ - iteratedDeriv 6 s₁ t₀
        + (1/2:ℝ) * iteratedDeriv 6 (fun t => s₂ t * R t) t₀
        - (1/6:ℝ) * iteratedDeriv 6 (fun t => s₃ t * T t) t₀ := by
    have hc : correction = (φ ∘ γ) - s₁ +
        ((fun t => (1/2:ℝ) * (s₂ t * R t)) : ℝ → ℝ) -
        ((fun t => (1/6:ℝ) * (s₃ t * T t)) : ℝ → ℝ) := by
      funext t
      simp only [correction, Function.comp_apply, Pi.sub_apply, Pi.add_apply, s₁, s₂, s₃]
      ring
    have h₂c : ContDiffAt ℝ 6 (fun t => (1/2:ℝ) * (s₂ t * R t)) t₀ :=
      contDiffAt_const.mul (hs₂.mul hR)
    have h₃c : ContDiffAt ℝ 6 (fun t => (1/6:ℝ) * (s₃ t * T t)) t₀ :=
      contDiffAt_const.mul (hs₃.mul hT)
    have hcv₁ : ContDiffAt ℝ 6 ((φ ∘ γ) - s₁) t₀ := hcv.sub hs₁
    have hcv₂ : ContDiffAt ℝ 6 ((φ ∘ γ) - s₁ + fun t => (1/2:ℝ) * (s₂ t * R t)) t₀ :=
      hcv₁.add h₂c
    rw [hc, iteratedDeriv_sub hcv₂ h₃c, iteratedDeriv_add hcv₁ h₂c,
      iteratedDeriv_sub hcv hs₁]
    have h₂r : ContDiffAt ℝ 6 (fun t => s₂ t * R t) t₀ := hs₂.mul hR
    have h₃r : ContDiffAt ℝ 6 (fun t => s₃ t * T t) t₀ := hs₃.mul hT
    rw [iteratedDeriv_const_mul h₂r, iteratedDeriv_const_mul h₃r]
  -- Expand only the finite sixth-order Leibniz sums and discard zero first jets.
  have h₁ := iterated_prod_sum hδ hP
  change iteratedDeriv 6 s₁ t₀ = _ at h₁
  rw [hsplit, h₁, iterated_prod_sum hs₂ hR, iterated_prod_sum hs₃ hT]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  rw [h₃ 0 (by decide), h₃ 1 (by decide), h₃ 2 (by decide), h₃ 3 (by decide),
    h₃ 4 (by decide), h₃ 5 (by decide), h₃ 6 (by decide)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  simp only [h₂ 0 (by decide), h₂ 1 (by decide), h₂ 2 (by decide), h₂ 3 (by decide),
    h₂ 4 (by decide), h₂ 5 (by decide), h₂ 6 (by decide)]
  norm_num [Finset.sum_range_succ, Nat.choose, hδ₀, hδone]
  rw [show iteratedDeriv 2 δ t₀ = _ from hδrate 0,
    show iteratedDeriv 3 δ t₀ = _ from hδrate 1,
    show iteratedDeriv 4 δ t₀ = _ from hδrate 2,
    show iteratedDeriv 5 δ t₀ = _ from hδrate 3,
    show iteratedDeriv 6 δ t₀ = _ from hδrate 4]
  simp only [iteratedDeriv_zero, iteratedDeriv_one]
  ring

end
end PaperII.MovingCurve
