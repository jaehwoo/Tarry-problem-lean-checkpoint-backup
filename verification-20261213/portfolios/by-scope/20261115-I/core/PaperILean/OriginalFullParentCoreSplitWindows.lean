import PaperILean.OriginalFullParentCoreAbsoluteFrames
import PaperILean.CommonNullRQWindow

/-! The common physical windows and RQ coordinate range. The raw shape gaps
are measured in the actual positive dyadic scales of each ordered axis. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Matrix
open scoped Classical

def coreRQPositiveFrame (D : Fin 3 → ℝ) (hD : ∀ i, 0<D i) : PositiveFrame :=
  ⟨Matrix.diagonal D, by rw [Matrix.det_diagonal]; exact Finset.prod_pos (fun i _ => hD i)⟩

theorem core_coordinate_abs_le_l2 {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i|≤coordinateL2Norm v := by
  classical
  apply (sq_le_sq₀ (abs_nonneg _) (coordinateL2Norm_nonneg v)).mp
  rw [sq_abs,coordinateL2Norm_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

def coreRQCoordinateCeiling (P d₁ : ℝ) (a : ℕ) : ℝ := P^(a+5)*d₁⁻¹

theorem core_rq_coordinate_ceiling (D : Fin 3 → ℝ) (hD : ∀ i, 0<D i)
    {P d₁ H : ℝ} (a : ℕ) (hP : 2≤P) (hd₁ : 0<d₁) (hThin : d₁≤1)
    (hInv : ∀ i, (D i)⁻¹≤2*d₁⁻¹) (hH : H≤P^a) (g : Fin 6 → ℝ)
    (hCenter : physicalEuclideanNorm (originalModelBoxPhysicalCenter 0 (coreRQPositiveFrame D hD) g)≤H)
    (hMatrix : matrixFullHSNorm (originalModelBoxPhysicalFrame (coreRQPositiveFrame D hD) g).val≤H) :
    let T := coreRQCoordinateCeiling P d₁ a
    2≤T ∧ ‖g‖≤T ∧ |g 3|≤T := by
  dsimp only
  let T := coreRQCoordinateCeiling P d₁ a
  have hm (i j : Fin 3) : |(Matrix.diagonal D * originalUpperLinearMatrix g) i j|≤P^a :=
    (core_coordinate_abs_le_l2
      (fun p : Fin 3 × Fin 3 => (Matrix.diagonal D * originalUpperLinearMatrix g) p.1 p.2)
      (i,j)).trans (hMatrix.trans hH)
  have hcNorm : physicalEuclideanNorm (Matrix.diagonal D *ᵥ (![g 2,g 4,g 5] : PhysicalSpace))≤H := by
    simpa [originalModelBoxPhysicalCenter,coreRQPositiveFrame] using hCenter
  have hc (i : Fin 3) : |(Matrix.diagonal D *ᵥ (![g 2,g 4,g 5] : PhysicalSpace)) i|≤P^a :=
    (core_coordinate_abs_le_l2 (Matrix.diagonal D *ᵥ (![g 2,g 4,g 5] : PhysicalSpace)) i).trans
      (hcNorm.trans hH)
  have hr (i : Fin 6) : |(0 : Fin 6 → ℝ) i|≤P^(0 : ℕ) := by simp
  obtain ⟨hT,hCoords,_,_⟩ := CommonNullAssignment.actual_rq_physical_coordinate_window
    (g:=g) (r:=0) (physPow:=a) (qPow:=0) hP hd₁ hThin hD hInv hm hc hr
  have ht : 2≤T := by simpa [T,coreRQCoordinateCeiling] using hT
  have hCoord (i : Fin 6) : |g i|≤T :=
    by simpa [T,coreRQCoordinateCeiling] using (hCoords i).1
  exact ⟨ht,(pi_norm_le_iff_of_nonneg (show 0≤T by linarith)).mpr
    (fun i => by simpa only [Real.norm_eq_abs] using hCoord i),hCoord 3⟩

structure CoreInitialPhysical {k : ℕ} (F : CoefficientSpace k) (q : PhysicalSpace)
    (C : PositiveFrame) (g : Fin 6 → ℝ) (H a : ℝ) (lo hi : Fin 3 → ℝ) : Prop where
  center : physicalEuclideanNorm (originalModelBoxPhysicalCenter q C g)≤H
  matrix : matrixFullHSNorm (originalModelBoxPhysicalFrame C g).val≤H
  translation : ∀ u : PhysicalSpace, a^2*physicalEuclideanNorm u^2 ≤
    coefficientEuclideanNorm (directionalCoefficientMap k u (originalUpperCoefficientPullback F g))^2+
    physicalEuclideanNorm ((originalModelBoxPhysicalFrame C g).val *ᵥ u)^2
  shape : ∃ e : Fin 3 → ℝ, HasFrameSingularValues (originalModelBoxPhysicalFrame C g) e ∧
    e 0≤e 1 ∧ e 1≤e 2 ∧ ∀ i, lo i≤e i ∧ e i≤hi i

def coreSafeThresholds (k : ℕ) (C : PositiveFrame) (H T R τ a Cp : ℝ)
    (lo hi : Fin 3 → ℝ) : CoreOuterThresholds :=
  let L := originalModelBoxPhysicalFactor H R
  let J := originalModelBoxCoefficientFactor k Cp H R * L
  ⟨τ/2,T+originalModelBoxOuterSlope H R,1/(2*H),(1+L)*H,L*H,
    1+H+τ+(1+2*L)*H+J/a,a/J,C.val.det,fun i => lo i/L,fun i => L*hi i⟩

def coreOuterEnlargement (W : CoreOuterThresholds) (ε : ℝ) (scale : Fin 3 → ℝ) :
    CoreOuterThresholds :=
  ⟨W.defect+ε,W.slope+ε,W.pivot-ε,W.center+ε,W.matrix+ε,W.stop+ε,
    W.additionalStop-ε,W.determinant,fun i => W.lo i-ε*scale i,
    fun i => W.hi i+ε*scale i⟩

theorem coreOuterEnlargement_slack (W : CoreOuterThresholds) (ε : ℝ) (scale : Fin 3 → ℝ)
    (hScale : ∀ i, 0<scale i) : CoreWindowSlack W (coreOuterEnlargement W ε scale) ε scale := by
  constructor <;> simp [coreOuterEnlargement,hScale]

theorem core_safe_thresholds_contain_from_inner {k : ℕ} {F : CoefficientSpace k}
    {q : PhysicalSpace} {C : PositiveFrame} {g : Fin 6 → ℝ} {H T R τ a Cp : ℝ}
    {lo hi : Fin 3 → ℝ} (hH : 1≤H) (hR : 0≤R) (hg : |g 3|≤T)
    (hp : CoreInitialPhysical F q C g H a lo hi) :
    ChosenCoreWindows F q C g H R τ a Cp (coreSafeThresholds k C H T R τ a Cp lo hi) := by
  have hL : 0<originalModelBoxPhysicalFactor H R :=
    zero_lt_one.trans_le (originalModelBoxPhysicalFactor_one H R hH hR)
  obtain ⟨e,he,h₀,h₁,hshape⟩ := hp.shape
  refine ⟨hp.center,hp.matrix,hp.translation,e,he,h₀,h₁,le_rfl,add_le_add_right hg _,le_rfl,
    le_rfl,le_rfl,rfl,?_,rfl,rfl⟩
  intro i
  exact ⟨div_le_div_of_nonneg_right (hshape i).1 hL.le,
    mul_le_mul_of_nonneg_left (hshape i).2 hL.le⟩

theorem core_fixed_windows_of_margin (k : ℕ) (C : PositiveFrame) (H T R τ a Cp : ℝ)
    (lo hi : Fin 3 → ℝ) (hH : 1≤H) (hR : 0≤R) (hτ : 0<τ) (ha : 0<a)
    (hCp : 1≤Cp) (hLo : ∀ i, 0<lo i) {ε : ℝ} :
    let Ws := coreSafeThresholds k C H T R τ a Cp lo hi
    ε≤τ/2 → ε≤Ws.pivot/2 → ε≤Ws.additionalStop/2 →
    ε≤1/(2*originalModelBoxPhysicalFactor H R) →
    2≤Ws.stop ∧
      let Wo := coreOuterEnlargement Ws ε lo
      CoreWindowSlack Ws Wo ε lo ∧
      0<Wo.pivot ∧ 0<Wo.additionalStop ∧ Wo.defect≤τ ∧ ∀ i, 0<Wo.lo i := by
  dsimp only
  intro hετ hεp hεs hεL
  let Ws := coreSafeThresholds k C H T R τ a Cp lo hi
  let L := originalModelBoxPhysicalFactor H R
  let J := originalModelBoxCoefficientFactor k Cp H R * L
  have hH' : 0<H := by linarith
  have hL : 0<L :=
    zero_lt_one.trans_le (originalModelBoxPhysicalFactor_one H R hH hR)
  have hJ : 0<J := mul_pos
    (zero_lt_one.trans_le (originalModelBoxCoefficientFactor_one k Cp H R hCp hH hR)) hL
  have hp : 0<Ws.pivot := by change 0<1/(2*H); positivity
  have hs : 0<Ws.additionalStop := by change 0<a/J; positivity
  have hStop : 2≤Ws.stop := by
    change 2≤1+H+τ+(1+2*L)*H+J/a
    have hn : 0≤(1+2*L)*H := by positivity
    have hn' : 0≤J/a := by positivity
    linarith
  refine ⟨hStop,coreOuterEnlargement_slack Ws ε lo hLo,?_,?_,?_,?_⟩
  · change 0<Ws.pivot-ε
    linarith only [hεp,hp]
  · change 0<Ws.additionalStop-ε
    linarith only [hεs,hs]
  · change τ/2+ε≤τ
    linarith only [hετ]
  · intro i
    change 0<lo i/L-ε*lo i
    have hh := mul_le_mul_of_nonneg_right hεL (hLo i).le
    have hh' : 1/(2*L)*lo i = (lo i/L)/2 := by ring
    rw [hh'] at hh
    have hd : 0<lo i/L := div_pos (hLo i) hL
    linarith only [hh,hd]

end PaperI.FullParentCore
