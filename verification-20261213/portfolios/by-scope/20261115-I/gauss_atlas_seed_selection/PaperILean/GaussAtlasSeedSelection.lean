import PaperILean.GaussAtlasComplete
import PaperILean.GaussAtlasOriginalSeed
import PaperILean.GaussAtlasRounding
import PaperILean.OriginalBorelStripFamily
import PaperILean.OriginalStripFamilyBranches

/-! Centering and selection of the actual external Taylor data for the
physical Gauss atlas. The strip coordinate choice is independent of the
coefficient directions differentiated by the atlas. -/

noncomputable section
namespace PaperI.GaussAtlas

open Set Metric CollarNet StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedInjectivity (rowExponent)
open scoped BigOperators

private abbrev coordinate (i : Fin 2) : Tangent →L[ℝ] ℝ := ContinuousLinearMap.proj i
private abbrev axis (i : Fin 2) : Tangent := Pi.single i 1

/-- The signed original strip in Gauss coordinates, centered at its actual
endpoint `(s,t)`, which need not lie on the centerline. -/
def centeredGaussStrip (dir : Fin 4) (Γ : ℝ → ℝ) (s t : ℝ) (u : Tangent) : Tangent :=
  (WithLp.equiv 2 Tangent)
    (signedPlanarStripPoint (planarDirectionI dir) (planarDirectionSign dir) Γ (s+u 0) (t+u 1)) -
  (WithLp.equiv 2 Tangent)
    (signedPlanarStripPoint (planarDirectionI dir) (planarDirectionSign dir) Γ s t)

theorem centeredGaussStrip_zero (dir : Fin 4) (Γ : ℝ → ℝ) (s t : ℝ) :
    centeredGaussStrip dir Γ s t 0 = 0 := by
  simp [centeredGaussStrip]

/-- The transverse position within the strip cancels in this centered germ. -/
theorem centeredGaussStrip_coordinate (dir : Fin 4) (Γ : ℝ → ℝ) (s t : ℝ)
    (u : Tangent) (j : Fin 2) : centeredGaussStrip dir Γ s t u j =
    if j=planarDirectionI dir then planarDirectionSign dir*u 0 else Γ (s+u 0)-Γ s+u 1 := by
  change signedPlanarDecode (planarDirectionI dir) (planarDirectionSign dir) ![s+u 0,Γ (s+u 0)+(t+u 1)] j -
    signedPlanarDecode (planarDirectionI dir) (planarDirectionSign dir) ![s,Γ s+t] j = _
  by_cases h : j=planarDirectionI dir <;> simp [signedPlanarDecode,h] <;> ring

def stripFirstLinear (dir : Fin 4) (slope : ℝ) : Tangent →L[ℝ] Tangent :=
  ContinuousLinearMap.pi fun j => if j=planarDirectionI dir then planarDirectionSign dir • coordinate 0
    else slope • coordinate 0 + coordinate 1

theorem stripFirstLinear_apply (dir : Fin 4) (slope : ℝ) (u : Tangent) (j : Fin 2) :
    stripFirstLinear dir slope u j =
      if j=planarDirectionI dir then planarDirectionSign dir*u 0 else slope*u 0+u 1 := by
  by_cases h : j=planarDirectionI dir <;> simp [stripFirstLinear,h]

theorem centeredGaussStrip_hasFDerivAt (dir : Fin 4) (Γ : ℝ → ℝ) (s t slope : ℝ)
    (h : HasDerivAt Γ slope s) : HasFDerivAt (centeredGaussStrip dir Γ s t) (stripFirstLinear dir slope) 0 := by
  apply hasFDerivAt_pi''
  intro j
  have hShift : HasFDerivAt (fun u : Tangent => s+u 0) (coordinate 0) 0 :=
    (coordinate 0).hasFDerivAt.const_add s
  have hΓ := h.comp_hasFDerivAt_of_eq 0 hShift (by simp)
  by_cases hi : j=planarDirectionI dir
  · have he : (fun u => centeredGaussStrip dir Γ s t u j) =
        fun u => planarDirectionSign dir*u 0 := by
      funext u
      rw [centeredGaussStrip_coordinate,if_pos hi]
    rw [he]
    have hD := (coordinate 0).hasFDerivAt.const_mul (planarDirectionSign dir) (x := (0:Tangent))
    convert hD using 1
    ext u
    simp [stripFirstLinear_apply,hi]
  · have he : (fun u => centeredGaussStrip dir Γ s t u j) =
        fun u => Γ (s+u 0)-Γ s+u 1 := by
      funext u
      rw [centeredGaussStrip_coordinate,if_neg hi]
    rw [he]
    have hD := (hΓ.sub_const (Γ s)).add ((coordinate 1).hasFDerivAt (x := (0:Tangent)))
    convert hD using 1
    ext u
    simp [stripFirstLinear_apply,hi,Function.comp_def]

/-- The real strip's full first derivative, invertible in either orientation. -/
def stripFirstEquiv (dir : Fin 4) (slope : ℝ) : Tangent ≃L[ℝ] Tangent :=
  (show Tangent ≃ₗ[ℝ] Tangent from
    { (stripFirstLinear dir slope).toLinearMap with
      invFun := fun u => ![planarDirectionSign dir*u (planarDirectionI dir),
        u (planarDirectionK dir)-slope*(planarDirectionSign dir*u (planarDirectionI dir))]
      left_inv := fun u => by
        funext j
        fin_cases j <;> fin_cases dir <;>
          simp [stripFirstLinear_apply,planarDirectionI,planarDirectionK,planarDirectionSign]
      right_inv := fun u => by
        funext j
        fin_cases j <;> fin_cases dir <;>
          simp [stripFirstLinear_apply,planarDirectionI,planarDirectionK,planarDirectionSign] }).toContinuousLinearEquiv

theorem stripFirstEquiv_coe (dir : Fin 4) (slope : ℝ) :
    (stripFirstEquiv dir slope : Tangent →L[ℝ] Tangent) = stripFirstLinear dir slope := by
  rfl

/-- The Gauss projection linear map at the physical quadratic profile. -/
def physicalGaussLinearEquiv (r b : ℝ) (hr : r ≠ 0) : Tangent ≃L[ℝ] Tangent :=
  (show Tangent ≃ₗ[ℝ] Tangent from
    { (affineGaussSeedLinear r b (ContinuousLinearEquiv.refl ℝ Tangent)).toLinearMap with
      invFun := fun u => ![(u 0-b*u 1)/r,u 1]
      left_inv := fun u => by
        funext j
        fin_cases j <;> simp [affineGaussSeedLinear_apply,affineGaussSeed,hr]
      right_inv := fun u => by
        funext j
        fin_cases j
        · simp [affineGaussSeedLinear_apply,affineGaussSeed,hr]
          field_simp
        · simp [affineGaussSeedLinear_apply,affineGaussSeed] }).toContinuousLinearEquiv

theorem physicalGaussLinearEquiv_apply (r b : ℝ) (hr : r ≠ 0) (u : Tangent) :
    physicalGaussLinearEquiv r b hr u = ![r*u 0+b*u 1,u 1] :=
  affineGaussSeedLinear_apply r b (ContinuousLinearEquiv.refl ℝ Tangent) u

/-- Choose the model's physical reference after reading the exact first
external strip jet, by composing it with the model Gauss inverse. -/
def matchedGaussStripReference (dir : Fin 4) (slope r b : ℝ) (hr : r ≠ 0) : Tangent ≃L[ℝ] Tangent :=
  (stripFirstEquiv dir slope).trans (physicalGaussLinearEquiv r b hr).symm

theorem matchedGaussStripReference_exact (dir : Fin 4) (slope r b : ℝ) (hr : r ≠ 0) :
    affineGaussSeedLinear r b (matchedGaussStripReference dir slope r b hr) = stripFirstLinear dir slope := by
  ext u j
  have h := congrFun ((physicalGaussLinearEquiv r b hr).apply_symm_apply (stripFirstEquiv dir slope u)) j
  rw [physicalGaussLinearEquiv_apply] at h
  rw [affineGaussSeedLinear_apply]
  exact h

/-- Read the first jet from the literal prepared strip, in the reference
frame used by the model comparison. -/
theorem preparedGaussStrip_matchedAffine {Ω : Type*} [MeasurableSpace Ω] {B : OriginalBorelStripFamily Ω}
    {N : ℕ} {Q L : ℝ} {ω : Ω} (hPrep : B.PhysicalPreparedAt N Q L ω) (hN : 1 ≤ N)
    (s t r b : ℝ) (hr : r ≠ 0) (hs : s ∈ Icc (B.left ω) (B.right ω)) (hL : 0 < L) :
    let Γ := fun x => B.graph (ω,x)
    let slope := deriv Γ s
    let G := matchedGaussStripReference (B.direction ω) slope r b hr
    |slope| ≤ Q ∧ centeredGaussStrip (B.direction ω) Γ s t 0=0 ∧
    HasFDerivAt (centeredGaussStrip (B.direction ω) Γ s t) (affineGaussSeedLinear r b G) 0 := by
  intro Γ slope G
  have hD : DifferentiableAt ℝ Γ s := (hPrep.2.1 s hs).differentiableAt
  have hBound := hPrep.2.2.2 s hs 1 (by decide) hN
  rw [iteratedDeriv_one, pow_one, mul_div_cancel_right₀ _ (ne_of_gt hL)] at hBound
  refine ⟨hBound,centeredGaussStrip_zero _ _ _ _,?_⟩
  rw [matchedGaussStripReference_exact]
  exact centeredGaussStrip_hasFDerivAt _ _ _ _ _ hD.hasDerivAt

/-- The positive longitudinal Taylor coordinates in the original strip. -/
def stripCenterlineTaylor (N : ℕ) (Γ : ℝ → ℝ) (s : ℝ) (j : Fin N) : ℝ :=
  iteratedDeriv (j.val+1) Γ s / ((j.val+1).factorial : ℝ)

def stripCenterlineRange (N : ℕ) (Q L : ℝ) (j : Fin N) : ℝ := Q*L/L^(j.val+1)

def stripCenterlineMesh (N : ℕ) (L W c : ℝ) (j : Fin N) : ℝ := c*W/L^(j.val+1)

def stripCenterlineCatalogue (N : ℕ) (Q L W c : ℝ) : Finset (Fin N → ℤ) :=
  roundedBox (stripCenterlineRange N Q L) (stripCenterlineMesh N L W c)

theorem stripCenterlineCatalogue_card (N : ℕ) (Q L W c : ℝ)
    (hQ : 0 ≤ Q) (hL : 0 < L) (hW : 0 < W) (hc : 0 < c) :
    ((stripCenterlineCatalogue N Q L W c).card : ℝ) ≤ (2*Q*L/(c*W)+3)^N := by
  have hR (j : Fin N) : 0 ≤ stripCenterlineRange N Q L j := by
    unfold stripCenterlineRange
    positivity
  have hM (j : Fin N) : 0 < stripCenterlineMesh N L W c j := by
    unfold stripCenterlineMesh
    positivity
  have h := roundedBox_card (stripCenterlineRange N Q L) (stripCenterlineMesh N L W c) hR hM
  have hFactor (j : Fin N) : 2*stripCenterlineRange N Q L j / stripCenterlineMesh N L W c j+3 =
      2*Q*L/(c*W)+3 := by
    unfold stripCenterlineRange stripCenterlineMesh
    field_simp [ne_of_gt hL,ne_of_gt hW,ne_of_gt hc]
    ring
  simp only [hFactor,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h

theorem physicalPrepared_stripCenterline_bound {Ω : Type*} [MeasurableSpace Ω]
    {B : OriginalBorelStripFamily Ω} {N : ℕ} {Q L : ℝ} {ω : Ω} (hPrep : B.PhysicalPreparedAt N Q L ω)
    (s : ℝ) (hs : s ∈ Icc (B.left ω) (B.right ω)) (j : Fin N) :
    |stripCenterlineTaylor N (fun x => B.graph (ω,x)) s j| ≤ stripCenterlineRange N Q L j := by
  have hp := hPrep.2.2.2 s hs (j.val+1) (by omega) (by omega)
  have hFac : 1 ≤ ((j.val+1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (j.val+1)
  unfold stripCenterlineRange stripCenterlineTaylor
  rw [abs_div,abs_of_nonneg (zero_le_one.trans hFac)]
  exact (div_le_self (abs_nonneg _) hFac).trans hp

/-- Round the actual prepared centerline jets with the original anisotropic
meshes, after the catalogue has been fixed independently of the endpoint. -/
theorem physicalPrepared_round_centerline {Ω : Type*} [MeasurableSpace Ω]
    {B : OriginalBorelStripFamily Ω} {N : ℕ} {Q L : ℝ} {ω : Ω} (hPrep : B.PhysicalPreparedAt N Q L ω)
    (s W c : ℝ) (hs : s ∈ Icc (B.left ω) (B.right ω)) (hL : 0 < L) (hW : 0 < W) (hc : 0 < c) :
    ∃ z ∈ stripCenterlineCatalogue N Q L W c, ∀ j : Fin N,
      |roundedBoxPoint (stripCenterlineMesh N L W c) z j -
        stripCenterlineTaylor N (fun x => B.graph (ω,x)) s j| < stripCenterlineMesh N L W c j := by
  apply roundedBox_select
  · intro j
    unfold stripCenterlineMesh
    positivity
  · exact physicalPrepared_stripCenterline_bound hPrep s hs

theorem roundedStripCenterline_high {N : ℕ} (Q L W c ε : ℝ) (hQ : 0 ≤ Q) (hL : 1 ≤ L)
    (hWL : W ≤ L) (hc : 0 ≤ c) (hce : c ≤ ε/2) (hQL : Q ≤ ε/2*L)
    (x z : Fin N → ℝ) (hx : ∀ j, |x j| ≤ stripCenterlineRange N Q L j)
    (hz : ∀ j, |z j-x j| ≤ stripCenterlineMesh N L W c j) (j : Fin N) (hj : 1 ≤ j.val) :
    |z j| ≤ ε := by
  have hL0 := zero_lt_one.trans_le hL
  have hX : |x j| ≤ Q/L^((j.val+1)-1) := by
    have h := hx j
    unfold stripCenterlineRange at h
    rw [pow_succ] at h
    have he : Q*L/(L^j.val*L) = Q/L^j.val := by
      field_simp
      ring
    simpa only [he,Nat.add_sub_cancel] using h
  exact higherSeed_small_after_rounding (j.val+1) (by omega) Q L W c ε (x j) (z j)
    hQ hL hWL hc hce hQL hX (hz j)

private theorem axis_norm_le (i : Fin 2) : ‖axis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases h : j=i
  · subst j
    simp
  · simp [axis,Pi.single_eq_of_ne h]

private theorem map_axis_coordinate_bound (G : Tangent →L[ℝ] Tangent) (i j : Fin 2) :
    |G (axis j) i| ≤ ‖G‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans ((G.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (axis_norm_le j)))

/-- A fixed four-coordinate reference grid. Its count does not depend on
the strip scales, phase, model or endpoint. -/
def stripReferenceCatalogue (B ε : ℝ) : Finset (GaussDirectionIndex → ℤ) :=
  roundedBox (fun _ => B) (fun _ => ε)

theorem stripReferenceCatalogue_card (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) :
    ((stripReferenceCatalogue B ε).card : ℝ) ≤ (2*B/ε+3)^4 := by
  have h := roundedBox_card (fun _ : GaussDirectionIndex => B) (fun _ => ε) (fun _ => hB) (fun _ => hε)
  simpa [stripReferenceCatalogue, Fintype.card_prod] using h

theorem stripReferenceCatalogue_select (G : Tangent →L[ℝ] Tangent) (B ε : ℝ) (hG : ‖G‖ ≤ B) (hε : 0 < ε) :
    ∃ z ∈ stripReferenceCatalogue B ε, ∀ e : GaussDirectionIndex,
      |roundedBoxPoint (fun _ => ε) z e - G (axis e.2) e.1| < ε := by
  apply roundedBox_select (fun _ => B) (fun _ => ε)
  · exact fun _ => hε
  · exact fun e => (map_axis_coordinate_bound G e.1 e.2).trans hG

private theorem finiteReference_difference {N : ℕ} (hN : 1 ≤ N) (d : GaussData N)
    (G : Tangent →L[ℝ] Tangent) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ i j, |d.2 (i,j)-G (axis j) i| ≤ ε) :
    ‖fixedGaussReference N d-G‖ ≤ 2*ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hFormula (j : Fin 2) : |(d.2 (i,j)-G (axis j) i)*u j| ≤ ε*‖u‖ := by
    rw [abs_mul,← Real.norm_eq_abs (u j)]
    exact mul_le_mul (h i j) (norm_le_pi_norm _ j) (norm_nonneg _) hε
  have hG : G u i = ∑ j : Fin 2, G (axis j) i*u j := by
    have he := congrFun (congrArg DFunLike.coe (fixedGaussReference_dataOfLinear N hN 0 G)) u
    rw [← congrFun he i, fixedGaussReference_applies 0 N (0 : FullCoefficients 0), readGaussReference_eq]
    rfl
  change |fixedGaussReference N d u i-G u i| ≤ _
  rw [hG,fixedGaussReference_applies 0 N (0 : FullCoefficients 0),readGaussReference_eq,← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [Fin.sum_univ_two]
  exact (abs_add_le _ _).trans (by linarith [hFormula 0,hFormula 1])

/-- A nearby reference matrix is invertible with inverse norm at most twice
the original reference inverse norm bound. -/
theorem nearbyGaussReference_invertible (G : Tangent ≃L[ℝ] Tangent) (D : Tangent →L[ℝ] Tangent)
    (H : ℝ) (hH : 0 < H) (hGi : ‖(G.symm : Tangent →L[ℝ] Tangent)‖ ≤ H)
    (hClose : ‖D-(G : Tangent →L[ℝ] Tangent)‖ ≤ (2*H)⁻¹) :
    ∃ R : Tangent ≃L[ℝ] Tangent, (R : Tangent →L[ℝ] Tangent)=D ∧
      ‖(R.symm : Tangent →L[ℝ] Tangent)‖ ≤ 2*H := by
  have hLower (u : Tangent) : ‖u‖ ≤ (2*H)*‖D u‖ := by
    have hG : ‖u‖ ≤ H*‖G u‖ := by
      have he : ‖(G.symm : Tangent →L[ℝ] Tangent) (G u)‖ ≤ H*‖G u‖ :=
        ((G.symm : Tangent →L[ℝ] Tangent).le_opNorm (G u)).trans
          (mul_le_mul_of_nonneg_right hGi (norm_nonneg _))
      simpa only [ContinuousLinearEquiv.coe_coe,G.symm_apply_apply] using he
    have hD : ‖D u-G u‖ ≤ (2*H)⁻¹*‖u‖ :=
      (((D-(G : Tangent →L[ℝ] Tangent))).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hClose (norm_nonneg _))
    have hMax : ‖G u‖ ≤ ‖D u‖ + (2*H)⁻¹*‖u‖ := by
      calc
        ‖G u‖ = ‖D u+(G u-D u)‖ := by rw [add_comm,sub_add_cancel]
        _ ≤ ‖D u‖+‖G u-D u‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_left ((norm_sub_rev _ _).trans_le hD) _
    have h := hG.trans (mul_le_mul_of_nonneg_left hMax hH.le)
    have hHalf : H*(2*H)⁻¹=(1:ℝ)/2 := by
      field_simp
      ring
    rw [mul_add,← mul_assoc,hHalf] at h
    linarith
  have hi : Function.Injective D := by
    intro u v hv
    have h := hLower (u-v)
    rw [map_sub,hv,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hs : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) hi
  let R := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have he : (R : Tangent →L[ℝ] Tangent)=D := by ext u; rfl
  refine ⟨R,he,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have h := hLower (R.symm u)
  rw [← he] at h
  simpa only [ContinuousLinearEquiv.coe_coe,R.apply_symm_apply] using h

private def firstCenterlineIndex (N : ℕ) (hN : 1 ≤ N) : Fin N := ⟨0,by omega⟩

private def longitudinalExponent (N : ℕ) (j : Fin N) : TangentExponent N :=
  ⟨Finsupp.single (0 : Fin 2) (j.val+1),by simpa using Nat.succ_le_of_lt j.isLt⟩

private def stripHigherSeed (N : ℕ) (dir : Fin 4) (a : Fin N → ℝ) (e : GaussSeedIndex N) : ℝ :=
  ∑ j : Fin N, if 1 ≤ j.val ∧ e.1=planarDirectionK dir ∧ e.2=longitudinalExponent N j then a j else 0

/-- One fixed strip chart. The sign, transverse displacement, pure higher
longitudinal terms and fixed graph directions occupy their literal slots. -/
def finiteGaussStripData (N : ℕ) (hN : 1 ≤ N) (dir : Fin 4)
    (a : Fin N → ℝ) (R : GaussDirectionIndex → ℝ) : GaussData N :=
  ((dataOfLinear N hN (stripFirstLinear dir (a (firstCenterlineIndex N hN))) 0).1 + stripHigherSeed N dir a,R)

theorem finiteGaussStripData_reference (N : ℕ) (hN : 1 ≤ N) (dir : Fin 4) (a : Fin N → ℝ)
    (R : GaussDirectionIndex → ℝ) : (finiteGaussStripData N hN dir a R).2 = R := rfl

private theorem stripHigherSeed_eval (N : ℕ) (dir : Fin 4) (a : Fin N → ℝ) (u : Tangent) (i : Fin 2) :
    (∑ e : TangentExponent N, stripHigherSeed N dir a (i,e)*(u 0)^(e.val 0)*(u 1)^(e.val 1)) =
      ∑ j : Fin N, if 1 ≤ j.val ∧ i=planarDirectionK dir then a j*(u 0)^(j.val+1) else 0 := by
  classical
  simp only [stripHigherSeed,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (longitudinalExponent N j)]
  · simp [longitudinalExponent]
  · intro e _ he
    simp [he]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem finiteGaussStripData_seed (k N : ℕ) (hN : 1 ≤ N) (dir : Fin 4) (a : Fin N → ℝ)
    (R : GaussDirectionIndex → ℝ) (u : Tangent) (i : Fin 2) :
    fixedGaussSeed k N (finiteGaussStripData N hN dir a R) u i =
      stripFirstLinear dir (a (firstCenterlineIndex N hN)) u i +
        ∑ j : Fin N, if 1 ≤ j.val ∧ i=planarDirectionK dir then a j*(u 0)^(j.val+1) else 0 := by
  let A := dataOfLinear N hN (stripFirstLinear dir (a (firstCenterlineIndex N hN))) 0
  have hA : fixedGaussSeed k N A u i = stripFirstLinear dir (a (firstCenterlineIndex N hN)) u i :=
    congrFun (congrFun (fixedGaussSeed_dataOfLinear k N hN
      (stripFirstLinear dir (a (firstCenterlineIndex N hN))) 0) u) i
  simp only [fixedGaussSeed,readGaussSeed_eq] at hA ⊢
  change (∑ e : TangentExponent N, (A.1 (i,e)+stripHigherSeed N dir a (i,e))*(u 0)^(e.val 0)*
    (u 1)^(e.val 1)) = _
  simp only [add_mul,Finset.sum_add_distrib,← hA,stripHigherSeed_eval]

theorem finiteGaussStripData_seed_centered (k N : ℕ) (hN : 1 ≤ N) (dir : Fin 4) (a : Fin N → ℝ)
    (R : GaussDirectionIndex → ℝ) : fixedGaussSeed k N (finiteGaussStripData N hN dir a R) 0=0 := by
  funext i
  rw [finiteGaussStripData_seed,map_zero]
  simp only [Pi.zero_apply,zero_add]
  apply Finset.sum_eq_zero
  intro j _
  have hj : j.val+1 ≠ 0 := by omega
  simp [zero_pow hj]

/-- The finite set of all chart data, chosen from the two independent
rectangular grids before any actual phase or endpoint is supplied. -/
def finiteGaussStripCatalogue (N : ℕ) (hN : 1 ≤ N) (Q L W c B ε : ℝ) : Finset (GaussData N) := by
  classical
  exact ((Finset.univ : Finset (Fin 4)).product
    ((stripCenterlineCatalogue N Q L W c).product (stripReferenceCatalogue B ε))).image
      (fun z => finiteGaussStripData N hN z.1 (roundedBoxPoint (stripCenterlineMesh N L W c) z.2.1)
        (roundedBoxPoint (fun _ => ε) z.2.2))

theorem finiteGaussStripCatalogue_card (N : ℕ) (hN : 1 ≤ N) (Q L W c B ε : ℝ)
    (hQ : 0 ≤ Q) (hL : 0 < L) (hW : 0 < W) (hc : 0 < c) (hB : 0 ≤ B) (hε : 0 < ε) :
    ((finiteGaussStripCatalogue N hN Q L W c B ε).card : ℝ) ≤
      4*(2*Q*L/(c*W)+3)^N*(2*B/ε+3)^4 := by
  classical
  have hh : ((finiteGaussStripCatalogue N hN Q L W c B ε).card : ℝ) ≤
      4*((stripCenterlineCatalogue N Q L W c).card : ℝ)*((stripReferenceCatalogue B ε).card : ℝ) := by
    calc
      _ ≤ (((Finset.univ : Finset (Fin 4)).product
          ((stripCenterlineCatalogue N Q L W c).product (stripReferenceCatalogue B ε))).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      _ = _ := by simp [mul_assoc]
  refine hh.trans (mul_le_mul ?_ (stripReferenceCatalogue_card B ε hB hε) (by positivity) (by positivity))
  exact mul_le_mul_of_nonneg_left (stripCenterlineCatalogue_card N Q L W c hQ hL hW hc) (by norm_num)

theorem stripCenterlineTaylor_first (N : ℕ) (hN : 1 ≤ N) (Γ : ℝ → ℝ) (s : ℝ) :
    stripCenterlineTaylor N Γ s (firstCenterlineIndex N hN) = deriv Γ s := by
  simp [stripCenterlineTaylor,firstCenterlineIndex]

private theorem first_linear_data_difference {N : ℕ} (hN : 1 ≤ N) (dir : Fin 4) (x z : ℝ)
    (G : Tangent →L[ℝ] Tangent) (e : GaussSeedIndex N) (ε : ℝ) (hε : 0 ≤ ε) (h : |z-x| ≤ ε) :
    |(dataOfLinear N hN (stripFirstLinear dir z) 0).1 e -
      (dataOfLinear N hN (stripFirstLinear dir x) G).1 e| ≤ 2*ε := by
  classical
  unfold dataOfLinear
  rw [← Finset.sum_sub_distrib]
  have hdiff (j : Fin 2) : |stripFirstLinear dir z (axis j) e.1 - stripFirstLinear dir x (axis j) e.1| ≤ ε := by
    by_cases hr : e.1=planarDirectionI dir
    · simpa [stripFirstLinear_apply,hr] using hε
    · fin_cases j
      · simpa [stripFirstLinear_apply,hr,axis,Pi.single_apply] using h
      · simpa [stripFirstLinear_apply,hr,axis,Pi.single_apply] using hε
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [Fin.sum_univ_two, two_mul] using
    add_le_add (by split_ifs <;> first | exact hdiff 0 | simpa using hε)
      (by split_ifs <;> first | exact hdiff 1 | simpa using hε)

private theorem stripHigherSeed_bound {N : ℕ} (dir : Fin 4) (a : Fin N → ℝ) (e : GaussSeedIndex N)
    (ε : ℝ) (hε : 0 ≤ ε) (hA : ∀ j : Fin N, 1 ≤ j.val → |a j| ≤ ε) :
    |stripHigherSeed N dir a e| ≤ (N:ℝ)*ε := by
  classical
  unfold stripHigherSeed
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin N, ε := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs with h
      · exact hA j h.1
      · simpa only [abs_zero] using hε
    _ = _ := by simp [nsmul_eq_mul]

/-- Control the finite Gauss comparison input against its unrounded model
affine datum. The first slope and higher longitudinal coefficients use their
own estimates, and the four fixed reference entries use another mesh. -/
theorem finiteGaussStripData_near_affine {N : ℕ} (hN : 1 ≤ N) (dir : Fin 4) (slope r b : ℝ)
    (hr : r ≠ 0) (a : Fin N → ℝ) (D : GaussDirectionIndex → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hFirst : |a (firstCenterlineIndex N hN)-slope| ≤ ε)
    (hHigher : ∀ j : Fin N, 1 ≤ j.val → |a j| ≤ ε)
    (hRef : ∀ e : GaussDirectionIndex,
      |D e-matchedGaussStripReference dir slope r b hr (axis e.2) e.1| ≤ ε) :
    ‖finiteGaussStripData N hN dir a D - affineModelData N hN r b (matchedGaussStripReference dir slope r b hr)‖
       ≤ ((N:ℝ)+2)*ε := by
  let G := matchedGaussStripReference dir slope r b hr
  unfold affineModelData
  rw [show affineGaussSeedLinear r b G=stripFirstLinear dir slope from matchedGaussStripReference_exact _ _ _ _ hr]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro e
    rw [Real.norm_eq_abs]
    change |((dataOfLinear N hN (stripFirstLinear dir (a (firstCenterlineIndex N hN))) 0).1 e +
      stripHigherSeed N dir a e) - (dataOfLinear N hN (stripFirstLinear dir slope) G).1 e| ≤ _
    rw [add_sub_right_comm]
    have hLo := first_linear_data_difference hN dir slope (a (firstCenterlineIndex N hN))
      (G : Tangent →L[ℝ] Tangent) e ε hε hFirst
    have hHi := stripHigherSeed_bound dir a e ε hε hHigher
    exact (abs_add_le _ _).trans (by linarith only [hLo,hHi])
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro e
    rw [Real.norm_eq_abs]
    exact (hRef e).trans (le_mul_of_one_le_left hε (by linarith [Nat.cast_nonneg (α := ℝ) N]))

private theorem selectedCenterlineData_atlasInput {k n : ℕ} (hN : 1 ≤ 2*k)
    (dir : Fin 4) (slope r b : ℝ) (hr : r≠0) (Q L W c B ε H ρ : ℝ)
    (hε : 0 < ε) (hB : 0 < B) (hRefMesh : 2*ε ≤ (2*B)⁻¹)
    (hRefNorm : B+2*ε ≤ H) (hRefInv : 2*B ≤ H)
    (F F₀ : FullCoefficients k) (hSlice : F∈physicalGaussSlice k n)
    (hFnear : ‖F-F₀‖ ≤ pivotComparisonRadius k n H) (hFρ : ‖F-F₀‖ ≤ ρ)
    (hDataρ : ((2*k:ℕ)+2 : ℝ)*ε ≤ ρ)
    (z : Fin (2*k) → ℤ) (hz : z ∈ stripCenterlineCatalogue (2*k) Q L W c)
    (hFirst : |roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z (firstCenterlineIndex (2*k) hN)-slope| ≤ ε)
    (hHigh : ∀ j : Fin (2*k), 1 ≤ j.val → |roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z j| ≤ ε) :
    let G := matchedGaussStripReference dir slope r b hr
    let d₀ := affineModelData (2*k) hN r b G
    ‖(G : Tangent →L[ℝ] Tangent)‖ ≤ B → ‖(G.symm : Tangent →L[ℝ] Tangent)‖ ≤ B →
    ‖d₀‖+((2*k:ℕ)+2 : ℝ)*ε ≤ H →
    ∃ d ∈ finiteGaussStripCatalogue (2*k) hN Q L W c B ε, ∃ R : Tangent ≃L[ℝ] Tangent,
      (F,d)∈completeComparisonWindow k n F₀ H ∧ ‖(F,d)-(F₀,d₀)‖ ≤ ρ ∧
      fixedGaussReference (2*k) d = (R : Tangent →L[ℝ] Tangent) ∧
      ‖(R : Tangent →L[ℝ] Tangent)‖ ≤ H ∧ ‖(R.symm : Tangent →L[ℝ] Tangent)‖ ≤ H ∧
      ∃ y ∈ stripReferenceCatalogue B ε,
        d=finiteGaussStripData (2*k) hN dir (roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z)
          (roundedBoxPoint (fun _ => ε) y) := by
  intro G d₀ hG hGi hD₀
  classical
  obtain ⟨y,hy,hRefRound⟩ := stripReferenceCatalogue_select (G : Tangent →L[ℝ] Tangent) B ε hG hε
  let a := roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z
  let M := roundedBoxPoint (fun _ : GaussDirectionIndex => ε) y
  let d := finiteGaussStripData (2*k) hN dir a M
  have hFit : d ∈ finiteGaussStripCatalogue (2*k) hN Q L W c B ε := by
    apply Finset.mem_image.mpr
    exact ⟨(dir,z,y),by simp [hz,hy],rfl⟩
  have hNear : ‖d-d₀‖ ≤ ((2*k:ℕ)+2 : ℝ)*ε :=
    finiteGaussStripData_near_affine hN dir (slope) r b hr a M ε hε.le hFirst hHigh
      (fun e => (hRefRound e).le)
  have hData : ‖d‖ ≤ H := by
    have h := norm_add_le (d-d₀) d₀
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add_right hNear _).trans (by simpa only [add_comm] using hD₀))
  have hCentered := finiteGaussStripData_seed_centered k (2*k) hN dir a M
  have hWindow : (F,d) ∈ completeComparisonWindow k n F₀ H :=
    ⟨⟨by simpa only [mem_closedBall,dist_eq_norm] using hFnear,hSlice⟩,
      (centeredData_mem d).mpr ⟨hData,hCentered⟩⟩
  have hRnear : ‖fixedGaussReference (2*k) d-(G : Tangent →L[ℝ] Tangent)‖ ≤ 2*ε :=
    finiteReference_difference hN d (G : Tangent →L[ℝ] Tangent) ε hε.le (fun i j => (hRefRound (i,j)).le)
  obtain ⟨R,hR,hRI⟩ := nearbyGaussReference_invertible G (fixedGaussReference (2*k) d) B hB hGi
    (hRnear.trans hRefMesh)
  have hRH : ‖(R : Tangent →L[ℝ] Tangent)‖ ≤ H := by
    rw [hR]
    have h := norm_add_le (fixedGaussReference (2*k) d-(G : Tangent →L[ℝ] Tangent))
      (G : Tangent →L[ℝ] Tangent)
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add hRnear hG).trans (by simpa only [add_comm] using hRefNorm))
  have hCompare : ‖(F,d)-(F₀,d₀)‖ ≤ ρ := max_le hFρ (hNear.trans hDataρ)
  exact ⟨d,hFit,R,hWindow,hCompare,hR.symm,hRH,hRI.trans hRefInv,y,hy,rfl⟩

private theorem firstCenterlineMesh_le {N : ℕ} (hN : 1 ≤ N) {L W c : ℝ}
    (hL : 0 < L) (hWL : W ≤ L) (hc : 0 ≤ c) :
    stripCenterlineMesh N L W c (firstCenterlineIndex N hN) ≤ c := by
  change c*W/L^1 ≤ c
  rw [pow_one]
  exact (div_le_iff₀ hL).mpr (mul_le_mul_of_nonneg_left hWL hc)

/-- The model-free finite catalogue contains the selected external and
reference data for every prepared strip which meets the long-strip threshold.
`ρ` is the complete comparison tolerance of the fixed model chart, and the
actual phase closeness is in the full atlas coefficient gauge. -/
theorem preparedGaussStrip_select_atlasInput {k n : ℕ} (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {S : OriginalBorelStripFamily Ω}
    {Q L W c B ε H ρ : ℝ} {ω : Ω}
    (hPrep : S.PhysicalPreparedAt (2*k) Q L ω) (s r b : ℝ) (hr : r≠0)
    (hs : s∈Icc (S.left ω) (S.right ω)) (hQ : 0 ≤ Q) (hW : 1 ≤ W) (hWL : W ≤ L)
    (hc : 0 < c) (hε : 0 < ε) (hB : 0 < B)
    (hMesh : c ≤ ε/2) (hLong : Q ≤ ε/2*L) (hRefMesh : 2*ε ≤ (2*B)⁻¹)
    (hRefNorm : B+2*ε ≤ H) (hRefInv : 2*B ≤ H)
    (F F₀ : FullCoefficients k) (hSlice : F∈physicalGaussSlice k n)
    (hFnear : ‖F-F₀‖ ≤ pivotComparisonRadius k n H) (hFρ : ‖F-F₀‖ ≤ ρ)
    (hDataρ : ((2*k:ℕ)+2 : ℝ)*ε ≤ ρ) :
    let hN : 1 ≤ 2*k := by omega
    let dir := S.direction ω
    let Γ := fun x => S.graph (ω,x)
    let G := matchedGaussStripReference dir (deriv Γ s) r b hr
    let d₀ := affineModelData (2*k) hN r b G
    ‖(G : Tangent →L[ℝ] Tangent)‖ ≤ B → ‖(G.symm : Tangent →L[ℝ] Tangent)‖ ≤ B →
    ‖d₀‖+((2*k:ℕ)+2 : ℝ)*ε ≤ H →
    ∃ d ∈ finiteGaussStripCatalogue (2*k) hN Q L W c B ε, ∃ R : Tangent ≃L[ℝ] Tangent,
      (F,d)∈completeComparisonWindow k n F₀ H ∧ ‖(F,d)-(F₀,d₀)‖ ≤ ρ ∧
      fixedGaussReference (2*k) d = (R : Tangent →L[ℝ] Tangent) ∧
      ‖(R : Tangent →L[ℝ] Tangent)‖ ≤ H ∧ ‖(R.symm : Tangent →L[ℝ] Tangent)‖ ≤ H ∧
      ∃ z ∈ stripCenterlineCatalogue (2*k) Q L W c, ∃ y ∈ stripReferenceCatalogue B ε,
        d=finiteGaussStripData (2*k) hN dir (roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z)
          (roundedBoxPoint (fun _ => ε) y) ∧
        ∀ j : Fin (2*k), |roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z j-
          stripCenterlineTaylor (2*k) Γ s j| < stripCenterlineMesh (2*k) L W c j := by
  intro hN dir Γ G d₀ hG hGi hD₀
  classical
  have hL : 1 ≤ L := hW.trans hWL
  have hL₀ := zero_lt_one.trans_le hL
  have hW₀ := zero_lt_one.trans_le hW
  obtain ⟨z,hz,hRound⟩ := physicalPrepared_round_centerline hPrep s W c hs hL₀ hW₀ hc
  let a := roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z
  have hFirst : |a (firstCenterlineIndex (2*k) hN)-deriv Γ s| ≤ ε := by
    have h := hRound (firstCenterlineIndex (2*k) hN)
    rw [stripCenterlineTaylor_first] at h
    exact (h.le.trans (firstCenterlineMesh_le hN hL₀ hWL hc.le)).trans (hMesh.trans (by linarith))
  have hHigh := roundedStripCenterline_high Q L W c ε hQ hL hWL hc.le hMesh hLong
    (stripCenterlineTaylor (2*k) Γ s) a (physicalPrepared_stripCenterline_bound hPrep s hs)
    (fun j => (hRound j).le)
  obtain ⟨d,hFit,R,hWindow,hCompare,hR,hRH,hRI,y,hy,he⟩ :=
    selectedCenterlineData_atlasInput hN dir (deriv Γ s) r b hr Q L W c B ε H ρ hε hB hRefMesh
      hRefNorm hRefInv F F₀ hSlice hFnear hFρ hDataρ z hz hFirst hHigh hG hGi hD₀
  exact ⟨d,hFit,R,hWindow,hCompare,hR,hRH,hRI,z,hz,y,hy,he,hRound⟩

/-- At bounded strip length, take an affine external representative with
the same first-coordinate rounding. The higher-jet discrepancy has the
original anisotropic scale after an explicit loss `Q*T`. -/
theorem preparedGaussStrip_select_affine_atlasInput {k n : ℕ} (hk : 1 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {S : OriginalBorelStripFamily Ω}
    {Q L W c B ε H ρ T : ℝ} {ω : Ω}
    (hPrep : S.PhysicalPreparedAt (2*k) Q L ω) (s r b : ℝ) (hr : r≠0)
    (hs : s∈Icc (S.left ω) (S.right ω)) (hQ : 0 ≤ Q) (hW : 1 ≤ W) (hWL : W ≤ L) (hShort : L ≤ T)
    (hc : 0 < c) (hε : 0 < ε) (hB : 0 < B)
    (hMesh : c ≤ ε/2) (hRefMesh : 2*ε ≤ (2*B)⁻¹)
    (hRefNorm : B+2*ε ≤ H) (hRefInv : 2*B ≤ H)
    (F F₀ : FullCoefficients k) (hSlice : F∈physicalGaussSlice k n)
    (hFnear : ‖F-F₀‖ ≤ pivotComparisonRadius k n H) (hFρ : ‖F-F₀‖ ≤ ρ)
    (hDataρ : ((2*k:ℕ)+2 : ℝ)*ε ≤ ρ) :
    let hN : 1 ≤ 2*k := by omega
    let dir := S.direction ω
    let Γ := fun x => S.graph (ω,x)
    let G := matchedGaussStripReference dir (deriv Γ s) r b hr
    let d₀ := affineModelData (2*k) hN r b G
    ‖(G : Tangent →L[ℝ] Tangent)‖ ≤ B → ‖(G.symm : Tangent →L[ℝ] Tangent)‖ ≤ B →
    ‖d₀‖+((2*k:ℕ)+2 : ℝ)*ε ≤ H →
    ∃ d ∈ finiteGaussStripCatalogue (2*k) hN Q L W c B ε, ∃ R : Tangent ≃L[ℝ] Tangent, ∃ x : ℝ,
      (F,d)∈completeComparisonWindow k n F₀ H ∧ ‖(F,d)-(F₀,d₀)‖ ≤ ρ ∧
      fixedGaussReference (2*k) d = (R : Tangent →L[ℝ] Tangent) ∧
      ‖(R : Tangent →L[ℝ] Tangent)‖ ≤ H ∧ ‖(R.symm : Tangent →L[ℝ] Tangent)‖ ≤ H ∧
      fixedGaussSeed k (2*k) d = stripFirstLinear dir x ∧
      |x-deriv Γ s| < c*W/L ∧
      ∀ j : Fin (2*k), 1 ≤ j.val → |stripCenterlineTaylor (2*k) Γ s j| ≤ (Q*T)*W/L^(j.val+1) := by
  intro hN dir Γ G d₀ hG hGi hD₀
  classical
  have hL₀ := zero_lt_one.trans_le (hW.trans hWL)
  have hW₀ := zero_lt_one.trans_le hW
  obtain ⟨z₀,hz₀,hRound⟩ := physicalPrepared_round_centerline hPrep s W c hs hL₀ hW₀ hc
  let z : Fin (2*k) → ℤ := fun j => if j.val=0 then z₀ j else 0
  have hz : z ∈ stripCenterlineCatalogue (2*k) Q L W c := by
    rw [stripCenterlineCatalogue,roundedBox,Fintype.mem_piFinset] at hz₀ ⊢
    intro j
    by_cases hj : j.val=0
    · simpa only [z,if_pos hj] using hz₀ j
    · have hn : 0 ≤ ⌈stripCenterlineRange (2*k) Q L j/stripCenterlineMesh (2*k) L W c j⌉ := by
        apply Int.ceil_nonneg
        unfold stripCenterlineRange stripCenterlineMesh
        positivity
      simp only [z,if_neg hj,Finset.mem_Icc]
      exact ⟨neg_nonpos.mpr hn,hn⟩
  let a := roundedBoxPoint (stripCenterlineMesh (2*k) L W c) z
  let x := a (firstCenterlineIndex (2*k) hN)
  have hRound₁ : |x-deriv Γ s| < c*W/L := by
    have h := hRound (firstCenterlineIndex (2*k) hN)
    rw [stripCenterlineTaylor_first] at h
    simpa [x,a,roundedBoxPoint,z,firstCenterlineIndex,stripCenterlineMesh] using h
  have hFirst : |x-deriv Γ s| ≤ ε := by
    have hC : c*W/L ≤ c := (div_le_iff₀ hL₀).mpr (mul_le_mul_of_nonneg_left hWL hc.le)
    exact hRound₁.le.trans (hC.trans (hMesh.trans (by linarith)))
  have hHigh (j : Fin (2*k)) (hj : 1≤j.val) : a j=0 := by
    have hn : j.val≠0 := by omega
    simp [a,roundedBoxPoint,z,hn]
  obtain ⟨d,hFit,R,hWindow,hCompare,hR,hRH,hRI,y,hy,he⟩ :=
    selectedCenterlineData_atlasInput hN dir (deriv Γ s) r b hr Q L W c B ε H ρ hε hB hRefMesh
      hRefNorm hRefInv F F₀ hSlice hFnear hFρ hDataρ z hz hFirst (fun j hj => by
        change |a j| ≤ ε
        simpa only [hHigh j hj,abs_zero] using hε.le) hG hGi hD₀
  have hSeed : fixedGaussSeed k (2*k) d = stripFirstLinear dir x := by
    funext u
    funext i
    rw [he,finiteGaussStripData_seed]
    suffices (∑ j : Fin (2*k), if 1≤j.val ∧ i=planarDirectionK dir then a j*(u 0)^(j.val+1) else 0)=0 by
      rw [this,add_zero]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hj
    · rw [hHigh j hj.1,zero_mul]
    · rfl
  refine ⟨d,hFit,R,x,hWindow,hCompare,hR,hRH,hRI,hSeed,hRound₁,?_⟩
  intro j _
  have h := physicalPrepared_stripCenterline_bound hPrep s hs j
  apply h.trans
  unfold stripCenterlineRange
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    Q*L ≤ Q*T := mul_le_mul_of_nonneg_left hShort hQ
    _ ≤ (Q*T)*W := le_mul_of_one_le_right (mul_nonneg hQ (hL₀.le.trans hShort)) hW

/-- At the complementary short scales, all fixed powers of the strip area
and aspect are bounded by fixed powers of the threshold. -/
theorem shortGaussStrip_absorption (L W T : ℝ) (hW : 1 ≤ W) (hWL : W≤L) (hLT : L≤T)
    (a b : ℕ) : (L*W)^a*(L/W)^b ≤ T^(2*a+b) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans (hW.trans hWL)
  have hW₀ := zero_lt_one.trans_le hW
  have hT₀ := hL₀.trans hLT
  have hArea : L*W ≤ T^2 := by rw [pow_two]; exact mul_le_mul hLT (hWL.trans hLT) hW₀.le hT₀
  have hAspect : L/W ≤ T := (div_le_self hL₀ hW).trans hLT
  have h := mul_le_mul (pow_le_pow_left₀ (by positivity : 0≤L*W) hArea a)
    (pow_le_pow_left₀ (by positivity : 0≤L/W) hAspect b) (by positivity) (by positivity)
  rwa [← pow_mul,← pow_add] at h

private def stripSeedRemainder (Γ : ℝ → ℝ) (s : ℝ) (t : ℝ) : ℝ :=
  Γ (s+t)-Γ s-deriv Γ s*t

private theorem stripSeedRemainder_smooth (Γ : ℝ → ℝ) (s : ℝ) (N : ℕ)
    (hΓ : ContDiffAt ℝ (N : ℕ) Γ s) : ContDiffAt ℝ (N : ℕ) (stripSeedRemainder Γ s) 0 := by
  have hSh : ContDiffAt ℝ (N : ℕ) (fun t : ℝ => s+t) 0 := contDiffAt_const.add contDiffAt_id
  have hG : ContDiffAt ℝ (N : ℕ) Γ (s+(0:ℝ)) := by simpa only [add_zero]
  exact ((hG.comp 0 hSh).sub contDiffAt_const).sub (contDiffAt_const.mul contDiffAt_id)

private theorem stripSeedRemainder_derivatives (Γ : ℝ → ℝ) (s : ℝ) (N j : ℕ)
    (hΓ : ContDiffAt ℝ (N : ℕ) Γ s) (hj : j≤N) :
    iteratedDeriv j (stripSeedRemainder Γ s) 0 = if 2 ≤ j then iteratedDeriv j Γ s else 0 := by
  have hSh : ContDiffAt ℝ (j : ℕ) (fun t : ℝ => s+t) 0 := contDiffAt_const.add contDiffAt_id
  have hG : ContDiffAt ℝ (j : ℕ) Γ (s+(0:ℝ)) := by
    simpa only [add_zero] using hΓ.of_le (coe_order_le hj)
  have hΓ' : ContDiffAt ℝ (j : ℕ) (fun t : ℝ => Γ (s+t)-Γ s) 0 := (hG.comp 0 hSh).sub contDiffAt_const
  have hId : ContDiffAt ℝ (j : ℕ) (id : ℝ → ℝ) 0 := contDiffAt_id
  have hL : ContDiffAt ℝ (j : ℕ) (fun t : ℝ => deriv Γ s*t) 0 := contDiffAt_const.mul contDiffAt_id
  by_cases h0 : j=0
  · subst j
    simp [stripSeedRemainder]
  have hJ : 0 < j := Nat.pos_of_ne_zero h0
  have hD : iteratedDeriv j (fun t => Γ (s+t)-Γ s) 0 = iteratedDeriv j Γ s := by
    rw [show (fun t => Γ (s+t)-Γ s) = (fun t => -Γ s+Γ (s+t)) by funext t; ring,
      iteratedDeriv_const_add hJ (-Γ s)]
    simpa only [add_comm s,zero_add] using congrFun (iteratedDeriv_comp_add_const j Γ s) (0:ℝ)
  change iteratedDeriv j ((fun t => Γ (s+t)-Γ s)-(fun t => deriv Γ s*t)) 0 = _
  rw [iteratedDeriv_sub hΓ' hL,hD]
  change _ - iteratedDeriv j (fun t => deriv Γ s * id t) 0 = _
  rw [iteratedDeriv_const_mul hId]
  by_cases h1 : j=1
  · subst j
    simp
  · have hj₂ : 2 ≤ j := by omega
    have hId0 : iteratedDeriv j (id : ℝ → ℝ) 0 = 0 := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hu : u≠0 := by omega
      rw [iteratedDeriv_succ',show deriv (id : ℝ → ℝ) = fun _=>1 by funext t; simp,
        iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_const_of_ne hu,Pi.zero_apply]
      rfl
    simp [hj₂,hId0]

private theorem stripSeedRemainder_spatialTaylor (Γ : ℝ → ℝ) (s : ℝ) (N i j : ℕ)
    (hΓ : ContDiffAt ℝ (N : ℕ) Γ s) (hij : i+j≤N) :
    spatialTaylorCoeff i j (fun u : Tangent => stripSeedRemainder Γ s (u 0)) =
      if 2 ≤ i ∧ j=0 then iteratedDeriv i Γ s/(i.factorial : ℝ) else 0 := by
  have hFs : ContDiffAt ℝ (N : ℕ) (stripSeedRemainder Γ s) (coordinate 0 (0:Tangent)) :=
    (map_zero (coordinate 0)).symm ▸ stripSeedRemainder_smooth Γ s N hΓ
  unfold spatialTaylorCoeff
  change _ * iteratedFDeriv ℝ (i+j) (stripSeedRemainder Γ s ∘ coordinate 0) 0 (spatialSlots i j) = _
  rw [linear_pre_iterated (coordinate 0) hFs hij,map_zero,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  by_cases hj : j=0
  · subst j
    have hvec : (fun l => coordinate 0 (spatialSlots i 0 l)) = fun _ => (1:ℝ) := by
      funext l
      have hlt : l.val < i := by have := l.isLt; omega
      simp [spatialSlots,hlt]
    rw [hvec]
    simp only [Nat.add_zero,Nat.factorial_zero,Nat.cast_one,mul_one,and_true]
    rw [← iteratedDeriv_eq_iteratedFDeriv,stripSeedRemainder_derivatives Γ s N i hΓ (by omega)]
    by_cases hi : 2 ≤ i <;> simp [hi,div_eq_mul_inv,mul_comm]
  · have hz : (coordinate 0) (spatialSlots i j ⟨i,by omega⟩) = 0 := by simp [spatialSlots]
    rw [(iteratedFDeriv ℝ (i+j) (stripSeedRemainder Γ s) 0).map_coord_zero ⟨i,by omega⟩ hz]
    simp [hj]

private theorem tangent_rowExponent (e : Fin 2 →₀ ℕ) : e=rowExponent (e 0) (e 1) := by
  ext j
  fin_cases j <;> simp [rowExponent,QuadraticGridRestriction.rowExponent]

private theorem finiteSeed_evalJetPolynomial {k N : ℕ} (d : GaussData N) (p : Fin 2) (u : Tangent) :
    fixedGaussSeed k N d u p = MvPolynomial.eval u (tangentJetPolynomial N (fun e => d.1 (p,e))) := by
  rw [fixedGaussSeed,readGaussSeed_eq,tangentJetPolynomial,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two]
  ring

private theorem finiteLinearData_jet {N : ℕ} (hN : 1 ≤ N) (D : Tangent →L[ℝ] Tangent)
    (p : Fin 2) (e : TangentExponent N) :
    (dataOfLinear N hN D 0).1 (p,e) = spatialTaylorCoeff (e.val 0) (e.val 1) (fun u => D u p) := by
  let d := dataOfLinear N hN D 0
  have he : (fun u => D u p) = fun u => MvPolynomial.eval u (tangentJetPolynomial N (fun v => d.1 (p,v))) := by
    funext u
    have h := finiteSeed_evalJetPolynomial (k := 0) d p u
    change fixedGaussSeed 0 N (dataOfLinear N hN D 0) u p = _ at h
    rw [fixedGaussSeed_dataOfLinear] at h
    exact h
  rw [he,spatialTaylorCoeff_eval,← tangent_rowExponent e.val,coeff_tangentJetPolynomial]

private theorem stripHigherSeed_formula (N : ℕ) (dir : Fin 4) (Γ : ℝ → ℝ) (s : ℝ)
    (p : Fin 2) (e : TangentExponent N) :
    stripHigherSeed N dir (stripCenterlineTaylor N Γ s) (p,e) =
      if 2≤e.val 0 ∧ e.val 1=0 ∧ p=planarDirectionK dir
      then iteratedDeriv (e.val 0) Γ s/((e.val 0).factorial : ℝ) else 0 := by
  classical
  have hDegree : e.val 0+e.val 1 ≤ N := by
    have he := e.property
    conv_lhs at he => rw [tangent_rowExponent e.val]
    simpa [rowExponent,QuadraticGridRestriction.rowExponent,Finsupp.degree_add,Finsupp.degree_single] using he
  have hAt (z : Fin N) (hz : e=longitudinalExponent N z) : e.val 0=z.val+1 ∧ e.val 1=0 := by
    rw [hz]
    simp [longitudinalExponent]
  unfold stripHigherSeed
  split_ifs with h
  · let j : Fin N := ⟨e.val 0-1,by omega⟩
    have hj : j.val+1=e.val 0 := by dsimp [j]; omega
    have he : e=longitudinalExponent N j := by
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      fin_cases i <;> simp [longitudinalExponent,hj,h.2.1]
    rw [Finset.sum_eq_single j]
    · have hJ : 1≤j.val := by omega
      simp [hJ,h.2.2,he,stripCenterlineTaylor,hj]
    · intro z _ hz
      have hez : e≠longitudinalExponent N z := by
        intro hh
        exact hz (Fin.ext (by have ho := (hAt z hh).1; omega))
      simp [hez]
    · intro hj'
      exact (hj' (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro z _
    have hz : ¬ (1≤z.val ∧ p=planarDirectionK dir ∧ e=longitudinalExponent N z) := by
      rintro ⟨hz,hp,he⟩
      have hh := hAt z he
      exact h ⟨by omega,hh.2,hp⟩
    simp [hz]

/-- Before rounding, the longitudinal derivative array is exactly the
finite Taylor data of the literal recentered original strip. -/
theorem finiteGaussStripData_original (N : ℕ) (hN : 1 ≤ N) (dir : Fin 4) (Γ : ℝ → ℝ) (s t : ℝ)
    (hΓ : ContDiffAt ℝ (N : ℕ) Γ s) (R : Tangent →L[ℝ] Tangent) :
    finiteGaussStripData N hN dir (stripCenterlineTaylor N Γ s) (fun e => R (axis e.2) e.1) =
      gaussDataOfSeed N (centeredGaussStrip dir Γ s t) R := by
  apply Prod.ext
  · funext a
    rcases a with ⟨p,e⟩
    let D := stripFirstLinear dir (deriv Γ s)
    let E := fun u : Tangent => if p=planarDirectionK dir then stripSeedRemainder Γ s (u 0) else 0
    have hF : ContDiffAt ℝ (N : ℕ) (fun u => D u p) 0 := ((coordinate p).comp D).contDiff.contDiffAt
    have hE : ContDiffAt ℝ (N : ℕ) E 0 := by
      dsimp [E]
      split_ifs
      · exact (stripSeedRemainder_smooth Γ s N hΓ).comp 0 (coordinate 0).contDiff.contDiffAt
      · exact contDiffAt_const
    have hSplit : (fun u => centeredGaussStrip dir Γ s t u p) = (fun u => D u p)+E := by
      funext u
      rw [centeredGaussStrip_coordinate,Pi.add_apply,stripFirstLinear_apply]
      fin_cases p <;> fin_cases dir <;>
        simp [E,stripSeedRemainder,planarDirectionI,planarDirectionK] <;> ring
    let i := e.val 0
    let j := e.val 1
    have hRow : e.val=rowExponent i j := tangent_rowExponent e.val
    have hOrd : i+j≤N := by
      have he := e.property
      rw [hRow] at he
      simpa [rowExponent,QuadraticGridRestriction.rowExponent,Finsupp.degree_add,Finsupp.degree_single] using he
    have hh (f g : Tangent → ℝ) (hf : ContDiffAt ℝ (N : ℕ) f 0) (hg : ContDiffAt ℝ (N : ℕ) g 0) :
        spatialTaylorCoeff i j (f+g) = spatialTaylorCoeff i j f+spatialTaylorCoeff i j g := by
      unfold spatialTaylorCoeff
      change _ * iteratedFDeriv ℝ (i+j) (fun x => f x+g x) 0 (spatialSlots i j) = _
      rw [iteratedFDeriv_add_apply' (hf.of_le (coe_order_le hOrd)) (hg.of_le (coe_order_le hOrd)),
        ContinuousMultilinearMap.add_apply,mul_add]
    have hTaylor : MvPolynomial.coeff (rowExponent i j) (tangentTaylorPolynomial N ((fun u => D u p)+E)) =
          spatialTaylorCoeff i j ((fun u => D u p)+E) :=
      coeff_tangentTaylorPolynomial N _ (hF.add hE) i j hOrd
    change (dataOfLinear N hN (stripFirstLinear dir
      (stripCenterlineTaylor N Γ s (firstCenterlineIndex N hN))) 0).1 (p,e) +
        stripHigherSeed N dir (stripCenterlineTaylor N Γ s) (p,e) =
      MvPolynomial.coeff e.val (tangentTaylorPolynomial N (fun u => centeredGaussStrip dir Γ s t u p))
    rw [stripCenterlineTaylor_first,hSplit,hRow,hTaylor,
      hh _ _ hF hE,finiteLinearData_jet,stripHigherSeed_formula]
    congr 1
    by_cases hp : p=planarDirectionK dir
    · simp only [hp,and_true,E,if_true]
      exact (stripSeedRemainder_spatialTaylor Γ s N i j hΓ hOrd).symm
    · simp only [hp,and_false,E,if_false]
      exact (by simp [spatialTaylorCoeff] : spatialTaylorCoeff i j (fun _ : Tangent => (0:ℝ))=0).symm
  · rfl

end PaperI.GaussAtlas
