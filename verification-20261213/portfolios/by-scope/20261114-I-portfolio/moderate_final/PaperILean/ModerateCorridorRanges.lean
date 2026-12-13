import PaperILean.ModerateCorridorGeometry

/-! Sharp fixed-frame bounds in both coordinate regimes of I1162–I1175. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace PaperI.ModerateCorridor
open PaperI.BoundedCharacteristic PaperI.CorridorBands

private abbrev fixedFrame := PaperII.EndpointRangesWhole.fixedEndpointFrame
private abbrev endpointFrame := PaperII.EndpointRangesWhole.endpointFrame
private abbrev endpointProjection := PaperII.EndpointRangesWhole.fixedEndpointProjection
open PaperI

/-- The physical horizontal and null directional derivatives on the selected branch. -/
def uRate (d : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ d p (1,0)
def vRate (d : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ d p (d p,1)

private theorem horizontal_deriv {d : Plane → ℝ} {y z : ℝ}
    (hd : DifferentiableAt ℝ d (y,z)) : HasDerivAt (fun t => d (t,z)) (uRate d (y,z)) y :=
  hd.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))

private theorem midpoint_deriv {Γ : ℝ → ℝ} {d : Plane → ℝ} {z : ℝ}
    (hg : DifferentiableAt ℝ Γ z) (hd : DifferentiableAt ℝ d (Γ z,z)) :
    HasDerivAt (fun s => d (Γ s,s))
      (vRate d (Γ z,z) + (deriv Γ z - d (Γ z,z))*uRate d (Γ z,z)) z := by
  have hp := hg.hasDerivAt.prodMk (hasDerivAt_id z)
  have h := HasFDerivAt.comp_hasDerivAt_of_eq z hd.hasFDerivAt hp rfl
  have he : ((deriv Γ z,1) : Plane) = (d (Γ z,z),1) +
      (deriv Γ z-d (Γ z,z)) • ((1,0) : Plane) := by ext <;> simp
  rw [he, map_add, map_smul, smul_eq_mul] at h
  exact h

private theorem interval_difference {a b x y B : ℝ} {g : ℝ → ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hg : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t)
    (hB : ∀ t ∈ Ioo a b, |deriv g t| ≤ B) : |g y-g x| ≤ B * |y-x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le hg
      (fun t ht => by simpa only [Real.norm_eq_abs] using hB t ht) hx hy

private theorem section_difference {a b y₀ y₁ A z : ℝ} {l r : ℝ → ℝ} {d : Plane → ℝ}
    (hz : z ∈ Ioo a b) (hx : y₀ ∈ Ioo (l z) (r z)) (hy : y₁ ∈ Ioo (l z) (r z))
    (hd : ∀ p ∈ graphCorridor a b l r, DifferentiableAt ℝ d p)
    (hU : ∀ p ∈ graphCorridor a b l r, |uRate d p| ≤ A) :
    |d (y₁,z)-d (y₀,z)| ≤ A*|y₁-y₀| := by
  apply interval_difference hx hy
  · intro t ht
    exact (horizontal_deriv (hd (t,z) ⟨hz,ht⟩)).differentiableAt
  · intro t ht
    rw [(horizontal_deriv (hd (t,z) ⟨hz,ht⟩)).deriv]
    exact hU (t,z) ⟨hz,ht⟩

private theorem center_mem {a b z w : ℝ} {l r : ℝ → ℝ} (hz : z ∈ Ioo a b)
    (hw : 0 < w) (h : w ≤ corridorWidth l r z) :
    (corridorMid l r z,z) ∈ graphCorridor a b l r := by
  refine ⟨hz,?_,?_⟩
  · change l z < (l z+r z)/2
    unfold corridorWidth at h
    linarith
  · change (l z+r z)/2 < r z
    unfold corridorWidth at h
    linarith

private theorem center_distance {a b w : ℝ} {l r : ℝ → ℝ} {p : Plane}
    (hp : p ∈ graphCorridor a b l r) (h : corridorWidth l r p.2 ≤ 2*w) :
    |p.1 - corridorMid l r p.2| ≤ 2*w := by
  have h₁ := hp.2.1
  have h₂ := hp.2.2
  unfold corridorWidth at h
  apply abs_le.mpr
  simp only [corridorMid]
  constructor <;> linarith

private theorem vertical_distance {a b z z₀ : ℝ} (hz : z ∈ Ioo a b) (hz₀ : z₀ ∈ Ioo a b) :
    |z-z₀| ≤ b-a := by
  obtain ⟨hzl,hzr⟩ := hz
  obtain ⟨hz₀l,hz₀r⟩ := hz₀
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem relative_discrepancy {a b w h A R : ℝ} {l r : ℝ → ℝ} {d : Plane → ℝ}
    (hA : 1 ≤ A) (hw : 0 < w) (hR : R ≤ w) (hh : h ≤ w)
    (hwidth : ∀ z ∈ Ioo a b, w ≤ corridorWidth l r z)
    (hd : ∀ p ∈ graphCorridor a b l r, DifferentiableAt ℝ d p)
    (hU : ∀ p ∈ graphCorridor a b l r, |uRate d p| ≤ A)
    (hα : ∀ z ∈ Ioo a b, |corridorResidual d l r z| ≤ 2*h) :
    ∀ q ∈ ribbonParams a b R, |deriv (corridorMid l r) q.1 - d (point (corridorMid l r) q)| ≤ 3*A*w := by
  intro q hq
  let Γ := corridorMid l r
  have hp : point Γ q ∈ graphCorridor a b l r :=
    ribbon_contained (fun z hz => hR.trans (hwidth z hz)) (mem_image_of_mem _ hq)
  have hm := center_mem hq.1 hw (hwidth q.1 hq.1)
  have hb := section_difference hq.1 hp.2 hm.2 hd hU
  change |d (Γ q.1,q.1)-d (point Γ q)| ≤ A*|Γ q.1-(Γ q.1+q.2)| at hb
  rw [show Γ q.1-(Γ q.1+q.2) = -q.2 by ring, abs_neg] at hb
  have hqW : |q.2| ≤ w := (abs_le.mpr ⟨hq.2.1.le,hq.2.2.le⟩).trans hR
  have hstep : |d (Γ q.1,q.1)-d (point Γ q)| ≤ A*w :=
    hb.trans (mul_le_mul_of_nonneg_left hqW (by linarith))
  calc
    _ = |corridorResidual d l r q.1 + (d (Γ q.1,q.1)-d (point Γ q))| := by
      unfold corridorResidual
      change |deriv Γ q.1 - d (point Γ q)| =
        |(deriv Γ q.1 - d (Γ q.1,q.1)) + (d (Γ q.1,q.1)-d (point Γ q))|
      congr 1
      ring
    _ ≤ |corridorResidual d l r q.1| + |d (Γ q.1,q.1)-d (point Γ q)| := abs_add_le _ _
    _ ≤ 3*A*w := by nlinarith only [hα q.1 hq.1,hstep,hh,mul_nonneg (sub_nonneg.mpr hA) hw.le]

/-- A common seed envelope in the actual anchor shear. The original label can be
outside the retained ribbon. The range depends on `w+hH`, including at `h=0`. -/
theorem anchored_ranges {a b w h A R : ℝ} {l r : ℝ → ℝ} {d : Plane → ℝ} {p : Plane}
    (hw : 1 ≤ w) (hH : 1 ≤ b-a) (hA : 1 ≤ A) (hh : 0 ≤ h) (hR : R ≤ w)
    (hwidth : ∀ z ∈ Ioo a b, w ≤ corridorWidth l r z ∧ corridorWidth l r z ≤ 2*w)
    (hd : ∀ p ∈ graphCorridor a b l r, DifferentiableAt ℝ d p)
    (hU : ∀ p ∈ graphCorridor a b l r, |uRate d p| ≤ A)
    (hV : ∀ p ∈ graphCorridor a b l r, |vRate d p| ≤ A)
    (hΓ : ∀ z ∈ Ioo a b, DifferentiableAt ℝ (corridorMid l r) z)
    (hα : ∀ z ∈ Ioo a b, |corridorResidual d l r z| ≤ 2*h)
    (hp : p ∈ graphCorridor a b l r) :
    let H := b-a
    let D := w + (1+h)*H
    (∀ z ∈ Ioo a b, |deriv (corridorMid l r) z - d p| ≤ 5*A*D) ∧
    ∀ q ∈ ribbonParams a b R,
      |q.1 - p.2| ≤ H ∧ |d (point (corridorMid l r) q) - d p| ≤ 5*A*D ∧
      |(point (corridorMid l r) q).1 - p.1 - d p*(q.1-p.2)| ≤ 8*A*D*H := by
  dsimp only
  let Γ := corridorMid l r
  let H := b-a
  let D := w + (1+h)*H
  have hA₀ : 0 ≤ A := by linarith
  have hwp : 0 < w := by linarith
  have hHw : 0 ≤ H := by dsimp [H]; linarith
  have hDpos : 0 ≤ D := by dsimp [D]; positivity
  have hm (z : ℝ) (hz : z ∈ Ioo a b) := center_mem hz hwp (hwidth z hz).1
  have hinit := section_difference hp.1 hp.2 (hm p.2 hp.1).2 hd hU
  have hstart : |d (Γ p.2,p.2)-d p| ≤ 2*A*w := by
    refine hinit.trans ?_
    rw [abs_sub_comm]
    have he := mul_le_mul_of_nonneg_left (center_distance hp (hwidth p.2 hp.1).2) hA₀
    nlinarith only [he]
  have hM (z : ℝ) (hz : z ∈ Ioo a b) := midpoint_deriv (hΓ z hz) (hd _ (hm z hz))
  have hD (z : ℝ) (hz : z ∈ Ioo a b) :
      |d (Γ z,z)-d (Γ p.2,p.2)| ≤ A*(1+2*h)*H := by
    have hzH := vertical_distance hz hp.1
    have hder (t : ℝ) (ht : t ∈ Ioo a b) :
        |deriv (fun s => d (Γ s,s)) t| ≤ A*(1+2*h) := by
      rw [(hM t ht).deriv]
      have hh' : |deriv Γ t-d (Γ t,t)| ≤ 2*h := hα t ht
      have hprod := mul_le_mul hh' (hU _ (hm t ht)) (abs_nonneg _) (by positivity : 0 ≤ 2*h)
      calc
        _ ≤ |vRate d (Γ t,t)| + |(deriv Γ t-d (Γ t,t))*uRate d (Γ t,t)| := abs_add_le _ _
        _ ≤ A*(1+2*h) := by rw [abs_mul]; nlinarith only [hprod,hV _ (hm t ht)]
    exact (interval_difference hp.1 hz (fun t ht => (hM t ht).differentiableAt) hder).trans
      (mul_le_mul_of_nonneg_left hzH (by positivity))
  have hseedSlope (z : ℝ) (hz : z ∈ Ioo a b) : |d (Γ z,z)-d p| ≤ 2*A*D := by
    have he := abs_sub_le (d (Γ z,z)) (d (Γ p.2,p.2)) (d p)
    have hneg := mul_nonneg hA₀ hHw
    change _ ≤ 2*A*D
    dsimp [D]
    nlinarith only [he,hD z hz,hstart,hneg]
  have hΓsmall (z : ℝ) (hz : z ∈ Ioo a b) : |deriv Γ z-d p| ≤ 5*A*D := by
    have h₁ := abs_sub_le (deriv Γ z) (d (Γ z,z)) (d p)
    have hα' : |deriv Γ z-d (Γ z,z)| ≤ 2*h := hα z hz
    have hb : h ≤ A*D := by
      have hHone : 1 ≤ H := hH
      have hRel := mul_le_mul_of_nonneg_right hHone hh
      have hAD := mul_le_mul_of_nonneg_right hA hDpos
      have hSum : h*H ≤ D := by dsimp [D]; linarith
      nlinarith only [hRel,hAD,hSum]
    linarith only [h₁,hα',hseedSlope z hz,hb,mul_nonneg hA₀ hDpos]
  refine ⟨hΓsmall,?_⟩
  intro q hq
  have hqpoint : point Γ q ∈ graphCorridor a b l r :=
    ribbon_contained (fun z hz => hR.trans (hwidth z hz).1) (mem_image_of_mem _ hq)
  have hx := section_difference hq.1 (hm q.1 hq.1).2 hqpoint.2 hd hU
  have hξ : |q.2| ≤ w := (abs_le.mpr ⟨hq.2.1.le,hq.2.2.le⟩).trans hR
  have hsx : |d (point Γ q)-d (Γ q.1,q.1)| ≤ A*w := by
    change |d (point Γ q)-d (Γ q.1,q.1)| ≤ _
    have he : (point Γ q).1 - Γ q.1 = q.2 := by simp [point]
    rw [he] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left hξ hA₀)
  have hS : |d (point Γ q)-d p| ≤ 5*A*D := by
    have h₁ := abs_sub_le (d (point Γ q)) (d (Γ q.1,q.1)) (d p)
    have hwD : w ≤ D := by
      exact le_add_of_nonneg_right (by positivity : 0 ≤ (1+h)*H)
    nlinarith only [h₁,hsx,hseedSlope q.1 hq.1,mul_le_mul_of_nonneg_left hwD hA₀,
      mul_nonneg hA₀ hDpos]
  have hf := vertical_distance hq.1 hp.1
  refine ⟨hf,hS,?_⟩
  let g (z : ℝ) := Γ z-d p*z
  have hgn (z : ℝ) (hz : z ∈ Ioo a b) : HasDerivAt g (deriv Γ z-d p) z := by
    have h := (hΓ z hz).hasDerivAt.sub ((hasDerivAt_id z).const_mul (d p))
    simpa [g] using h
  have hg := interval_difference hp.1 hq.1 (fun z hz => (hgn z hz).differentiableAt)
    (fun z hz => by rw [(hgn z hz).deriv]; exact hΓsmall z hz)
  have hb : |g q.1-g p.2| ≤ 5*A*D*H :=
    hg.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  have h₁ := (abs_add_le (g q.1-g p.2) (q.2 + (Γ p.2-p.1))).trans
    (add_le_add hb ((abs_add_le _ _).trans (add_le_add hξ
      ((abs_sub_comm _ _).le.trans (center_distance hp (hwidth p.2 hp.1).2)))))
  have he : (point Γ q).1-p.1-d p*(q.1-p.2) = (g q.1-g p.2)+(q.2+(Γ p.2-p.1)) := by
    simp only [point,g]
    ring
  rw [he]
  have hwD : w ≤ D := le_add_of_nonneg_right (by positivity : 0 ≤ (1+h)*H)
  have hH1 : 1 ≤ H := hH
  have hAW : w ≤ A*D := hwD.trans (by nlinarith only [mul_le_mul_of_nonneg_right hA hDpos])
  have hAH : A*D ≤ A*D*H := by nlinarith only [mul_le_mul_of_nonneg_left hH1 (mul_nonneg hA₀ hDpos)]
  have hdCenter : |p.1 - Γ p.2| ≤ 2*w := center_distance hp (hwidth p.2 hp.1).2
  change _ ≤ 8*A*D*H
  linarith only [h₁,hAW,hAH,hdCenter]

end PaperI.ModerateCorridor
