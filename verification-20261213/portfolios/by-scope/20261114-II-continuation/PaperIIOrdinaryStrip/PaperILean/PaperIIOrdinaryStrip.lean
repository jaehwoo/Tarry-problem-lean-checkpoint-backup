import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic

/-! Paper II II3267–II3287. The ruled coordinates are evaluated at fixed geometric
height. The recentered certificate keeps its original straight rulings. -/

noncomputable section
open Set Filter
open scoped Topology

namespace PaperII.OrdinaryStrip

abbrev Plane := ℝ × ℝ

def ruler (η d₀ : ℝ → ℝ) (s t : ℝ) : Plane :=
  (η s + d₀ s * t, s + t)

private def onHeight (η d₀ : ℝ → ℝ) (u s : ℝ) : ℝ :=
  η s + d₀ s * (u - s)

private theorem onHeight_derivative (η d₀ : ℝ → ℝ) {s u a b : ℝ}
    (hη : HasDerivAt η a s) (hd : HasDerivAt d₀ b s) :
    HasDerivAt (onHeight η d₀ u) (a - d₀ s + b * (u - s)) s := by
  have hh := hη.add (hd.mul ((hasDerivAt_const s u).sub (hasDerivAt_id s)))
  convert hh using 1
  simp [onHeight, id]
  ring

private theorem mvt_difference {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s) :
    ∃ w ∈ Ioo a b, f b - f a = f' w * (b - a) := by
  have hc : ContinuousOn f (Icc a b) :=
    fun x hx => (h x hx).continuousAt.continuousWithinAt
  obtain ⟨w, hw, he⟩ := exists_hasDerivAt_eq_slope f f' hab hc
    (fun x hx => h x (Ioo_subset_Icc_self hx))
  exact ⟨w, hw, ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩

private theorem derivative_image_width {f f' : ℝ → ℝ} {u r m y : ℝ}
    (hr : 0 < r) (_hm : 0 < m)
    (h : ∀ s ∈ Icc (u-r) (u+r), HasDerivAt f (f' s) s)
    (hd : (∀ s ∈ Icc (u-r) (u+r), m ≤ f' s) ∨
           (∀ s ∈ Icc (u-r) (u+r), f' s ≤ -m))
    (hy : |y - f u| < m*r) :
    ∃ s ∈ Icc (u-r) (u+r), f s = y := by
  have hmonoL : Icc (u-r) u ⊆ Icc (u-r) (u+r) :=
    Icc_subset_Icc le_rfl (by linarith)
  have hmonoR : Icc u (u+r) ⊆ Icc (u-r) (u+r) :=
    Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨l, hl, hleft⟩ := mvt_difference (show u-r < u by linarith)
    (fun s hs => h s (hmonoL hs))
  obtain ⟨k, hk, hright⟩ := mvt_difference (show u < u+r by linarith)
    (fun s hs => h s (hmonoR hs))
  have hcl := hmonoL (Ioo_subset_Icc_self hl)
  have hck := hmonoR (Ioo_subset_Icc_self hk)
  have hc : ContinuousOn f (Icc (u-r) (u+r)) :=
    fun x hx => (h x hx).continuousAt.continuousWithinAt
  rcases hd with hp | hn
  · apply intermediate_value_Icc (show u-r ≤ u+r by linarith) hc
    have hml := mul_le_mul_of_nonneg_right (hp l hcl) hr.le
    have hmk := mul_le_mul_of_nonneg_right (hp k hck) hr.le
    have hyb := abs_lt.mp hy
    exact ⟨by linarith, by linarith⟩
  · apply intermediate_value_Icc' (show u-r ≤ u+r by linarith) hc
    have hml := mul_le_mul_of_nonneg_right (hn l hcl) hr.le
    have hmk := mul_le_mul_of_nonneg_right (hn k hck) hr.le
    have hyb := abs_lt.mp hy
    exact ⟨by linarith, by linarith⟩

private theorem absolute_derivative_difference {f f' : ℝ → ℝ} {a b K : ℝ}
    (h : ∀ s ∈ uIcc a b, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ uIcc a b, |f' s| ≤ K) :
    |f b - f a| ≤ K * |b-a| := by
  rcases lt_trichotomy a b with hab | e | hba
  · rw [uIcc_of_le hab.le] at h hb
    obtain ⟨w, hw, he⟩ := mvt_difference hab h
    rw [he, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb w (Ioo_subset_Icc_self hw)) (abs_nonneg _)
  · subst b
    simp
  · rw [uIcc_of_ge hba.le] at h hb
    obtain ⟨w, hw, he⟩ := mvt_difference hba h
    rw [abs_sub_comm (f b) (f a), he, abs_mul, abs_sub_comm a b]
    exact mul_le_mul_of_nonneg_right (hb w (Ioo_subset_Icc_self hw)) (abs_nonneg _)

def widthFraction (c b K : ℝ) : ℝ :=
  min (1/8) (min (c/2) (b/(4*(K+1))))

private theorem widthFraction_bounds {c b K : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hK : 0 ≤ K) :
    0 < widthFraction c b K ∧ widthFraction c b K ≤ 1/8 ∧
      widthFraction c b K ≤ c/2 ∧ K * widthFraction c b K ≤ b/4 := by
  unfold widthFraction
  refine ⟨lt_min (by norm_num) (lt_min (by positivity) (by positivity)),
    min_le_left .., (min_le_right ..).trans (min_le_left ..), ?_⟩
  have hh : min (1/8 : ℝ) (min (c/2) (b/(4*(K+1)))) ≤ b/(4*(K+1)) :=
    (min_le_right ..).trans (min_le_right ..)
  have he := (le_div_iff₀ (by positivity : 0 < (4 : ℝ) * (K+1))).mp hh
  have hn : 0 ≤ min (1/8 : ℝ) (min (c/2) (b/(4*(K+1)))) :=
    (lt_min (by norm_num) (lt_min (by positivity) (by positivity))).le
  nlinarith only [he, hn]

private theorem derivative_sign {f f' : ℝ → ℝ} {a b m : ℝ}
    (hab : a ≤ b) (hm : 0 < m)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hl : ∀ s ∈ Icc a b, m ≤ |f' s|) :
    (∀ s ∈ Icc a b, m ≤ f' s) ∨ (∀ s ∈ Icc a b, f' s ≤ -m) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hD := ordConnected_Icc.image_hasDerivWithinAt
    (f := f) (f' := f') (fun s hs => (hf s hs).hasDerivWithinAt)
  have h0 : (0 : ℝ) ∉ f' '' Icc a b := by
    rintro ⟨s, hs, e⟩
    have hh := hl s hs
    rw [e, abs_zero] at hh
    exact hm.not_le hh
  by_cases hp : 0 < f' a
  · left
    intro s hs
    by_cases hx : 0 ≤ f' s
    · simpa [abs_of_nonneg hx] using hl s hs
    · exact False.elim (h0 (hD.out (mem_image_of_mem f' hs) (mem_image_of_mem f' ha)
        ⟨le_of_not_ge hx, hp.le⟩))
  · right
    intro s hs
    by_cases hx : f' s ≤ 0
    · linarith [hl s hs, abs_of_nonpos hx]
    · exact False.elim (h0 (hD.out (mem_image_of_mem f' ha) (mem_image_of_mem f' hs)
        ⟨le_of_not_gt hp, le_of_not_ge hx⟩))

/-- II3268–II3276. A literal contained ordinary strip with middle-half length
and fixed-fraction width, transporting the actual shear difference. -/
theorem ordinary_strip_part_one (c b K : ℝ)
    (hc : 0 < c) (hb : 0 < b) (hK : 0 ≤ K) :
    ∃ awidth : ℝ, 0 < awidth ∧
      ∀ (A B W : ℝ) (_hW : 0 < W) (_hL : W ≤ B-A)
        (η d₀ η' d₀' : ℝ → ℝ) (d : Plane → ℝ),
        (∀ s ∈ Ioo A B, HasDerivAt η (η' s) s) →
        (∀ s ∈ Ioo A B, HasDerivAt d₀ (d₀' s) s) →
        (∀ s ∈ Ioo A B, b ≤ |η' s - d₀ s|) →
        (∀ s ∈ Ioo A B, |d₀' s| ≤ K/W) →
        ∀ u ∈ Ioo (A+(B-A)/4) (B-(B-A)/4), ∀ v, |v| < awidth*W →
          (∃ s ∈ Ioo A B, ∃ t, |t| < c*W ∧ ruler η d₀ s t = (η u + v,u)) ∧
          ∀ δ : ℝ, (∀ s ∈ Ioo A B, ∀ t, |t| < c*W → |d (ruler η d₀ s t) - d₀ s| ≤ δ) →
          |d (η u + v,u) - d₀ u| ≤ δ + K * widthFraction c b K ∧
          b - (δ + K * widthFraction c b K) ≤ |η' u - d (η u + v,u)| := by
  let c₀ := widthFraction c b K
  obtain ⟨hc₀, hsmall, hcut, hpert⟩ := widthFraction_bounds hc hb hK
  refine ⟨(b/2)*c₀, by positivity, ?_⟩
  intro A B W hW hL η d₀ η' d₀' d hη hd hlo hcDer u hu v hv
  let r := c₀ * W
  have hr : 0 < r := mul_pos hc₀ hW
  have hrW : r ≤ W/8 := by
    dsimp [r]
    nlinarith [mul_le_mul_of_nonneg_right hsmall hW.le]
  have hI : Icc (u-r) (u+r) ⊆ Ioo A B :=
    Icc_subset_Ioo (by linarith [hu.1]) (by linarith [hu.2])
  have huI : u ∈ Ioo A B := hI ⟨by linarith, by linarith⟩
  have hder : ∀ s ∈ Icc (u-r) (u+r), HasDerivAt (onHeight η d₀ u)
      (η' s - d₀ s + d₀' s * (u-s)) s :=
    fun s hs => onHeight_derivative η d₀ (hη s (hI hs)) (hd s (hI hs))
  have hbound (s : ℝ) (hs : s ∈ Icc (u-r) (u+r)) : |d₀' s*(u-s)| ≤ b/4 := by
    have hdist : |u-s| ≤ r := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [abs_mul]
    refine (mul_le_mul (hcDer s (hI hs)) hdist (abs_nonneg _) (div_nonneg hK hW.le)).trans ?_
    calc
      _ = K*c₀ := by dsimp [r]; field_simp; ring
      _ ≤ _ := hpert
  have fixedSign :
      (∀ s ∈ Icc (u-r) (u+r), b/2 ≤ η' s - d₀ s + d₀' s*(u-s)) ∨
      (∀ s ∈ Icc (u-r) (u+r), η' s - d₀ s + d₀' s*(u-s) ≤ -(b/2)) := by
    apply derivative_sign (by linarith) (by positivity) hder
    intro s hs
    have hrel := hlo s (hI hs)
    have hA := abs_sub_le (η' s - d₀ s) (η' s - d₀ s + d₀' s * (u-s)) 0
    have hB := hbound s hs
    simp only [sub_zero, show η' s - d₀ s - (η' s - d₀ s + d₀' s*(u-s)) =
      -(d₀' s*(u-s)) by ring, abs_neg] at hA
    linarith
  have hv' : |η u + v - onHeight η d₀ u u| < (b/2)*r := by
    simpa [onHeight, r, mul_assoc] using hv
  obtain ⟨s, hs, hys⟩ := derivative_image_width hr (by positivity) hder fixedSign hv'
  have hsI := hI hs
  let t := u-s
  have hdist : |t| ≤ r := abs_le.mpr ⟨by dsimp [t]; linarith [hs.2],
    by dsimp [t]; linarith [hs.1]⟩
  have ht : |t| < c*W := by
    refine hdist.trans_lt ?_
    dsimp [r]
    exact mul_lt_mul_of_pos_right (hcut.trans_lt (by linarith)) hW
  have hpoint : ruler η d₀ s t = (η u + v,u) := by
    refine Prod.ext hys ?_
    dsimp [ruler, t]
    ring
  refine ⟨⟨s, hsI, t, ht, hpoint⟩, ?_⟩
  intro δ hshear
  have hcap : uIcc u s ⊆ Icc (u-r) (u+r) := by
    rcases le_total u s with hus | hsu
    · rw [uIcc_of_le hus]
      exact Icc_subset_Icc (by linarith) hs.2
    · rw [uIcc_of_ge hsu]
      exact Icc_subset_Icc hs.1 (by linarith)
  have hdiff := absolute_derivative_difference
    (fun x hx => hd x (hI (hcap hx))) (fun x hx => hcDer x (hI (hcap hx)))
  have hdiff' : |d₀ s - d₀ u| ≤ K*c₀ := by
    refine hdiff.trans ?_
    rw [abs_sub_comm s u]
    calc
      _ ≤ (K/W)*r := mul_le_mul_of_nonneg_left hdist (div_nonneg hK hW.le)
      _ = _ := by dsimp [r]; field_simp; ring
  have hactual := hshear s hsI t ht
  rw [hpoint] at hactual
  have hshear' := (abs_sub_le (d (η u + v,u)) (d₀ s) (d₀ u)).trans
    (add_le_add hactual hdiff')
  refine ⟨hshear', ?_⟩
  have hlower := (hlo u huI).trans
    (abs_sub_le (η' u) (d (η u + v,u)) (d₀ u))
  linarith


private theorem height_interval
    (Z Z' : ℝ → ℝ) (A B m M : ℝ) (hab : A < B) (hm : 0 < m)
    (hZ : ∀ s ∈ Icc A B, HasDerivAt Z (Z' s) s)
    (hb : ∀ s ∈ Icc A B, m ≤ |Z' s| ∧ |Z' s| ≤ M) :
    ∃ U V : ℝ, m*(B-A) ≤ V-U ∧ V-U ≤ M*(B-A) ∧
      InjOn Z (Ioo A B) ∧ Z '' Ioo A B = Ioo U V := by
  have hZc : ContinuousOn Z (Icc A B) :=
    fun s hs => (hZ s hs).continuousAt.continuousWithinAt
  have hsign := derivative_sign hab.le hm hZ (fun s hs => (hb s hs).1)
  obtain ⟨w, hw, hdiff⟩ := mvt_difference hab hZ
  have hbw := hb w (Ioo_subset_Icc_self hw)
  have hbounds : m*(B-A) ≤ |Z B - Z A| ∧ |Z B - Z A| ≤ M*(B-A) := by
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    exact ⟨mul_le_mul_of_nonneg_right hbw.1 (sub_nonneg.mpr hab.le),
      mul_le_mul_of_nonneg_right hbw.2 (sub_nonneg.mpr hab.le)⟩
  rcases hsign with hpos | hneg
  · have hmono : StrictMonoOn Z (Icc A B) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc A B) hZc
        (fun s hs => (hZ s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => hm.trans_le (hpos s (interior_subset hs)))
    have he : Z A < Z B := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    refine ⟨Z A, Z B, ?_, ?_, ?_, ?_⟩
    · simpa [abs_of_pos (sub_pos.mpr he)] using hbounds.1
    · simpa [abs_of_pos (sub_pos.mpr he)] using hbounds.2
    · exact hmono.injOn.mono Ioo_subset_Icc_self
    · ext u
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨hmono ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self hs) hs.1,
          hmono (Ioo_subset_Icc_self hs) ⟨hab.le, le_rfl⟩ hs.2⟩
      · intro hu
        obtain ⟨s, hs, e⟩ := intermediate_value_Icc hab.le hZc (Ioo_subset_Icc_self hu)
        exact ⟨s, ⟨lt_of_le_of_ne hs.1 (by intro h; rw [← h] at e; exact hu.1.ne e),
          lt_of_le_of_ne hs.2 (by intro h; rw [h] at e; exact hu.2.ne e.symm)⟩, e⟩
  · have hmono : StrictAntiOn Z (Icc A B) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc A B) hZc
        (fun s hs => (hZ s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => (hneg s (interior_subset hs)).trans_lt (neg_neg_of_pos hm))
    have he : Z B < Z A := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    refine ⟨Z B, Z A, ?_, ?_, ?_, ?_⟩
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr he)] at hbounds
      exact hbounds.1
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr he)] at hbounds
      exact hbounds.2
    · exact hmono.injOn.mono Ioo_subset_Icc_self
    · ext u
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨hmono (Ioo_subset_Icc_self hs) ⟨hab.le, le_rfl⟩ hs.2,
          hmono ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self hs) hs.1⟩
      · intro hu
        obtain ⟨s, hs, e⟩ := intermediate_value_Icc' hab.le hZc (Ioo_subset_Icc_self hu)
        exact ⟨s, ⟨lt_of_le_of_ne hs.1 (by intro h; rw [← h] at e; exact hu.2.ne e.symm),
          lt_of_le_of_ne hs.2 (by intro h; rw [h] at e; exact hu.1.ne e)⟩, e⟩

def oldRibbon (y z d : ℝ → ℝ) (s t : ℝ) : Plane :=
  (y s + d s * t, z s + t)

def scaled (h : ℝ) (w : Plane) : Plane := (h*w.1,w.2)

private theorem conditioned_recenter {A B W h K : ℝ}
    {n τ' : ℝ → ℝ} (hh : 0 < h) (hK : 1 ≤ K)
    (hn : ∀ s ∈ Icc A B, h/K ≤ |n s| ∧ |n s| ≤ K*h)
    (hτ : ∀ s ∈ Icc A B, |τ' s| ≤ K*W/(B-A))
    (haspect : 2*K^2*W ≤ h*(B-A)) (hab : A < B) :
    ∀ s ∈ Icc A B, h/(2*K) ≤ |n s + τ' s| ∧ |n s + τ' s| ≤ 2*K*h := by
  intro s hs
  have hKp : 0 < K := by linarith
  have hsmall : K*W/(B-A) ≤ h/(2*K) := by
    apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
    linarith only [haspect]
  have hsm := (hτ s hs).trans hsmall
  have hl := (abs_sub_abs_le_abs_sub (n s) (n s + τ' s))
  rw [show n s - (n s + τ' s) = -τ' s by ring, abs_neg] at hl
  have hu := abs_add (n s) (τ' s)
  have he' : h/K = 2*(h/(2*K)) := by field_simp; ring
  have hsmallK : h/(2*K) ≤ K*h := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) hh.le]
  constructor
  · linarith only [hl, hsm, (hn s hs).1, he']
  · nlinarith only [hu, hsm, (hn s hs).2, hsmallK]

private theorem recenter_coefficients {W h K Zp τ ds' : ℝ}
    (hW : 0 < W) (hh : 0 < h) (hK : 1 ≤ K)
    (hz1 : h/(2*K) ≤ |Zp|) (hz2 : |Zp| ≤ 2*K*h)
    (hτsmall : |τ * ds'| ≤ 1/4) (hd' : |ds'| ≤ K/W) :
    3/(8*K) ≤ |h*(1+τ*ds')/Zp| ∧
    |h*ds'/Zp| ≤ (2*K^2)/W ∧ |h*(1+τ*ds')/Zp| ≤ 5*K/2 := by
  have hKp : 0 < K := by linarith
  have hzp : 0 < |Zp| := (by positivity : 0 < h/(2*K)).trans_le hz1
  have ht := abs_le.mp hτsmall
  have hnum : 3/4 ≤ 1+τ*ds' := by linarith
  have hnump : 0 < 1+τ*ds' := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos hnump]
    apply (le_div_iff₀ hzp).mpr
    have ha : (3/(8*K)) * |Zp| ≤ (3/(8*K)) * (2*K*h) :=
      mul_le_mul_of_nonneg_left hz2 (by positivity)
    have he : (3/(8*K)) * (2*K*h) = (3/4)*h := by field_simp; ring
    rw [he] at ha
    exact ha.trans (by nlinarith only [mul_le_mul_of_nonneg_left hnum hh.le])
  · rw [abs_div, abs_mul, abs_of_pos hh]
    apply (div_le_iff₀ hzp).mpr
    have ha := mul_le_mul_of_nonneg_left hd' hh.le
    have hb := mul_le_mul_of_nonneg_left hz1 (show 0 ≤ (2*K^2)/W by positivity)
    have he : (2*K^2)/W * (h/(2*K)) = h*(K/W) := by field_simp; ring
    rw [he] at hb
    exact ha.trans hb
  · rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos hnump]
    apply (div_le_iff₀ hzp).mpr
    have ha := mul_le_mul_of_nonneg_left hz1 (show 0 ≤ 5*K/2 by positivity)
    have he : 5*K/2 * (h/(2*K)) = h*(5/4) := by field_simp; ring
    rw [he] at ha
    exact (mul_le_mul_of_nonneg_left (show 1+τ*ds' ≤ 5/4 by linarith) hh.le).trans ha

private theorem recentered_inverse
    {Z Z' : ℝ → ℝ} {A B U V : ℝ}
    (hinj : InjOn Z (Ioo A B)) (himage : Z '' Ioo A B = Ioo U V)
    (hZ : ∀ s ∈ Ioo A B, HasDerivAt Z (Z' s) s)
    (hC : ContDiffOn ℝ 1 Z (Ioo A B))
    (hnon : ∀ s ∈ Ioo A B, Z' s ≠ 0) :
    ∀ u ∈ Ioo U V, ∃ s ∈ Ioo A B, Z s = u ∧
      Function.invFunOn Z (Ioo A B) u = s ∧
      HasDerivAt (Function.invFunOn Z (Ioo A B)) (Z' s)⁻¹ u := by
  intro u hu
  rw [← himage] at hu
  obtain ⟨s, hs, rfl⟩ := hu
  have hl := hinj.leftInvOn_invFunOn
  refine ⟨s, hs, rfl, hl hs, ?_⟩
  have hn := isOpen_Ioo.mem_nhds hs
  have hd := (hC.contDiffAt hn).hasStrictDerivAt' (hZ s hs) le_rfl
  exact (hd.to_local_left_inverse (hnon s hs) (eventually_of_mem hn hl)).hasDerivAt

private theorem recenter_point_deriv
    (y τ d y' n τ' d' : ℝ → ℝ) (h s : ℝ)
    (hy : HasDerivAt y (y' s) s) (hd : HasDerivAt d (d' s) s)
    (ht : HasDerivAt τ (τ' s) s) (hflux : y' s - d s * n s = 1) :
    HasDerivAt (fun s => h * (y s + d s * τ s))
      (h * (1 + τ s * d' s + d s * (n s + τ' s))) s := by
  convert (hy.add (hd.mul ht)).const_mul h using 1
  linear_combination -h*hflux


/-- II3278–II3286. The actual translated cell is retained. Its new height
coordinate ranges over a genuine interval of length comparable to h L₀.
The unscaled points on the resulting strip come from the original cell,
using the translated width margin of II2767. The true rescaled shear
is measured in the original physical variables. -/
theorem ordinary_strip_part_two (K c : ℝ) (hK : 1 ≤ K) (hc : 0 < c) :
    ∃ hmax wmin : ℝ, 0 < hmax ∧ 0 < wmin ∧
      ∀ (A B W h : ℝ) (y z dₛ τ dy n dd dτ : ℝ → ℝ) (d : Plane → ℝ),
        0 < W → 0 < h → h ≤ hmax → 2*K^2*W ≤ h*(B-A) →
        (∀ s ∈ Icc A B, HasDerivAt y (dy s) s ∧ HasDerivAt z (n s) s ∧
          HasDerivAt dₛ (dd s) s ∧ HasDerivAt τ (dτ s) s) →
        ContDiffOn ℝ 1 (fun s => z s + τ s) (Ioo A B) →
        (∀ s ∈ Icc A B, dy s - dₛ s * n s = 1 ∧
          h/K ≤ |n s| ∧ |n s| ≤ K*h ∧ |dτ s| ≤ K*W/(B-A) ∧
          |dd s| ≤ K/W ∧ |τ s * dd s| ≤ 1/4) →
        (∀ s ∈ Ioo A B, ∀ t, |t| < c*W →
          |d (oldRibbon y z dₛ s (τ s+t)) - dₛ s| ≤ K) →
        ∃ U V : ℝ, (h/(2*K))*(B-A) ≤ V-U ∧ V-U ≤ (2*K*h)*(B-A) ∧
          ∃ η η' q : ℝ → ℝ, (∀ u ∈ Ioo U V, HasDerivAt η (η' u) u) ∧
          (∀ u ∈ Ioo U V, ∃ s ∈ Ioo A B, z s + τ s = u ∧
            η u = h*(y s + dₛ s*τ s) ∧ q u = h*dₛ s) ∧
          ∀ u ∈ Ioo (U+(V-U)/4) (V-(V-U)/4), ∀ v, |v| < wmin*W →
            (∃ s ∈ Ioo A B, ∃ t, |t| < c*W ∧
              scaled h (oldRibbon y z dₛ s (τ s+t)) = (η u+v,u)) ∧
            |h*d ((η u+v)/h,u) - q u| ≤ h*K + 2*K^2*widthFraction c (3/(8*K)) (2*K^2) ∧
            3/(16*K) ≤ |η' u - h*d ((η u+v)/h,u)| ∧
            |η' u - h*d ((η u+v)/h,u)| ≤ 3*K := by
  have hKp : 0 < K := by linarith
  let b := 3/(8*K)
  let R := 2*K^2
  let δ := b/4
  have hb : 0 < b := by positivity
  have hR : 0 ≤ R := by positivity
  obtain ⟨wmin, hwmin, hstrip⟩ := ordinary_strip_part_one c b R hc hb hR
  refine ⟨δ/K, wmin, by positivity, hwmin, ?_⟩
  intro A B W h y z dₛ τ dy n dd dτ d hW hh hsmall haspect
    hder hZC hdata hshear
  have hab : A < B := by
    have hp : 0 < 2*K^2*W := by positivity
    exact sub_pos.mp (pos_of_mul_pos_right (hp.trans_le haspect) hh.le)
  let Z := fun s => z s + τ s
  let Zp := fun s => n s + dτ s
  have hZ : ∀ s ∈ Icc A B, HasDerivAt Z (Zp s) s :=
    fun s hs => (hder s hs).2.1.add (hder s hs).2.2.2
  have hZbound : ∀ s ∈ Icc A B, h/(2*K) ≤ |Zp s| ∧ |Zp s| ≤ 2*K*h :=
    conditioned_recenter (n := n) (τ' := dτ) hh hK
      (fun s hs => ⟨(hdata s hs).2.1, (hdata s hs).2.2.1⟩)
      (fun s hs => (hdata s hs).2.2.2.1) haspect hab
  obtain ⟨U, V, huvL, huvH, hinj, himage⟩ :=
    height_interval Z Zp A B _ _ hab (by positivity) hZ hZbound
  have hL : W ≤ V-U := by
    refine le_trans ?_ huvL
    calc
      W ≤ K*W := by nlinarith only [mul_le_mul_of_nonneg_right hK hW.le]
      _ ≤ h/(2*K)*(B-A) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith only [haspect]
  have hnon (s : ℝ) (hs : s ∈ Ioo A B) : Zp s ≠ 0 := by
    have hp : 0 < |Zp s| := (by positivity : 0 < h/(2*K)).trans_le
      (hZbound s (Ioo_subset_Icc_self hs)).1
    exact abs_pos.mp hp
  let i := Function.invFunOn Z (Ioo A B)
  have hi : ∀ u ∈ Ioo U V, ∃ s ∈ Ioo A B, Z s = u ∧ i u = s ∧
      HasDerivAt i (Zp s)⁻¹ u :=
    recentered_inverse hinj himage (fun s hs => hZ s (Ioo_subset_Icc_self hs)) hZC hnon
  have hiIn (u : ℝ) (hu : u ∈ Ioo U V) : i u ∈ Ioo A B := by
    obtain ⟨s, hs, hz, he, hiD⟩ := hi u hu
    exact he ▸ hs
  let η := fun u => h*(y (i u) + dₛ (i u)*τ (i u))
  let q := fun u => h*dₛ (i u)
  let η' := fun u => (h*(1 + τ (i u)*dd (i u) + dₛ (i u)*Zp (i u)))/Zp (i u)
  let q' := fun u => (h*dd (i u))/Zp (i u)
  let dnew := fun p : Plane => h*d (p.1/h,p.2)
  have hη' (u : ℝ) (hu : u ∈ Ioo U V) : HasDerivAt η (η' u) u := by
    obtain ⟨s, hs, hz, he, hiD⟩ := hi u hu
    have hs' := Ioo_subset_Icc_self hs
    have hy := recenter_point_deriv y τ dₛ dy n dτ dd h s
      (hder s hs').1 (hder s hs').2.2.1 (hder s hs').2.2.2 (hdata s hs').1
    have hy' : HasDerivAt (fun s => h * (y s + dₛ s * τ s))
        (h * (1 + τ s * dd s + dₛ s * (n s + dτ s))) (i u) := by rwa [he]
    have hh' := hy'.comp u hiD
    simpa [η, η', he, Zp, div_eq_mul_inv, Function.comp_def] using hh'
  have hq' (u : ℝ) (hu : u ∈ Ioo U V) : HasDerivAt q (q' u) u := by
    obtain ⟨s, hs, hz, he, hiD⟩ := hi u hu
    have hs' := Ioo_subset_Icc_self hs
    have hqAt : HasDerivAt (fun s => h*dₛ s) (h*dd s) (i u) := by
      rw [he]
      exact (hder s hs').2.2.1.const_mul h
    have hq := hqAt.comp u hiD
    simpa [q, q', he, div_eq_mul_inv, Function.comp_def] using hq
  have hcond (u : ℝ) (hu : u ∈ Ioo U V) :
      b ≤ |η' u - q u| ∧ |q' u| ≤ R/W ∧ |η' u - q u| ≤ 5*K/2 := by
    let s := i u
    have hs := hiIn u hu
    have hs' := Ioo_subset_Icc_self hs
    have hzp : Zp s ≠ 0 := hnon s hs
    have heq : η' u - q u = h*(1+τ s*dd s)/Zp s := by
      dsimp only [η', q, s] at *
      field_simp
      ring
    rw [heq]
    exact recenter_coefficients hW hh hK (hZbound s hs').1 (hZbound s hs').2
      (hdata s hs').2.2.2.2.2 (hdata s hs').2.2.2.2.1
  have hrepr (s u t : ℝ) (hz : Z s = u) (he : i u = s) :
      scaled h (oldRibbon y z dₛ s (τ s+t)) = ruler η q u t := by
    simp only [scaled, oldRibbon, ruler, η, q, he]
    change z s + τ s = u at hz
    rw [← hz]
    congr 1 <;> ring
  have hS (u : ℝ) (hu : u ∈ Ioo U V) (t : ℝ) (ht : |t| < c*W) :
      |dnew (ruler η q u t) - q u| ≤ h*K := by
    obtain ⟨s, hs, hz, he, hiD⟩ := hi u hu
    rw [← hrepr s u t hz he]
    simp only [dnew, scaled, q, he, mul_div_cancel_left₀ _ hh.ne']
    change |h*d (oldRibbon y z dₛ s (τ s+t)) - h*dₛ s| ≤ h*K
    rw [← mul_sub, abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (hshear s hs t ht) hh.le
  have hδR := (widthFraction_bounds hc hb hR).2.2.2
  have hhK : h*K ≤ δ := (le_div_iff₀ hKp).mp hsmall
  refine ⟨U, V, huvL, huvH, η, η', q, hη', ?_, ?_⟩
  · intro u hu
    obtain ⟨s, hs, hz, he, hiD⟩ := hi u hu
    exact ⟨s, hs, hz, by simp [η, he], by simp [q, he]⟩
  · intro u hu v hv
    have huI : u ∈ Ioo U V := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨⟨r, hr, t, ht, hrpoint⟩, hdopt⟩ :=
      hstrip U V W hW hL η q η' q' dnew hη' hq'
        (fun u hu => (hcond u hu).1) (fun u hu => (hcond u hu).2.1) u hu v hv
    have ⟨hclose, hrel⟩ := hdopt (h*K) hS
    obtain ⟨s, hs, hz, he, hiD⟩ := hi r hr
    refine ⟨⟨s, hs, t, ht, (hrepr s r t hz he).trans hrpoint⟩, hclose, ?_, ?_⟩
    · change 3/(16*K) ≤ |η' u - dnew (η u+v,u)|
      have hnum : 3/(16*K) = b/2 := by dsimp [b]; ring
      rw [hnum]
      dsimp [δ] at hhK
      linarith only [hrel, hδR, hhK]
    · change |η' u - dnew (η u+v,u)| ≤ 3*K
      have hup := (abs_sub_le (η' u) (q u) (dnew (η u+v,u))).trans
        (add_le_add_left (show |q u - dnew (η u+v,u)| ≤
          h*K + R*widthFraction c b R from by rwa [abs_sub_comm]) _)
      have hrelU := (hcond u huI).2.2
      have hbK : b ≤ K := by
        dsimp [b]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hK) hKp.le]
      dsimp [δ] at hhK
      linarith only [hup, hrelU, hbK, hδR, hhK]

end PaperII.OrdinaryStrip
