import PaperILean.CollarNetWhole

namespace PaperI.CollarNet
open Filter Function Set
open scoped ContDiff Topology
noncomputable section

def atInterpolation (S Δ : Seed) (r : ℝ) : Seed :=
  ⟨fun s => S.a s+r*Δ.a s,fun s => S.b s+r*Δ.b s,
    fun s => S.d s+r*Δ.d s,fun s => S.v s+r*Δ.v s⟩

def horizontalRounding (S : Seed) (x : CollarPlane) : ℝ :=
  S.a x.1+S.d x.1*x.2+S.v x.1*x.2^2/2

def collarVector (S Δ : Seed) (x : CollarPlane) : CollarPlane :=
  let u := (S.jac x)⁻¹*(horizontalRounding Δ x-(S.d x.1+S.v x.1*x.2)*Δ.b x.1)
  (u,Δ.b x.1-deriv S.b x.1*u)

theorem collarVector_centered {S Δ : Seed} (hΔ : Δ.Centered) : collarVector S Δ 0=0 := by
  apply Prod.ext <;> simp [collarVector,horizontalRounding,hΔ.1,hΔ.2]

theorem interpolation_deriv (S Δ : Seed) (x : CollarPlane) (r : ℝ) :
    HasDerivAt (fun r => (atInterpolation S Δ r).map x) (Δ.map x-(0,x.2)) r := by
  let h : CollarPlane := Δ.map x-(0,x.2)
  have hh : (fun r => (atInterpolation S Δ r).map x) = fun r : ℝ => S.map x+r • h := by
    funext r
    apply Prod.ext <;> simp [h,Seed.map,atInterpolation] <;> ring
  rw [hh]
  simpa using ((hasDerivAt_id' r).smul_const h).const_add (S.map x)

theorem collar_map_fderiv {S : Seed} {x v : CollarPlane}
    (ha : DifferentiableAt ℝ S.a x.1) (hb : DifferentiableAt ℝ S.b x.1)
    (hd : DifferentiableAt ℝ S.d x.1) (hv : DifferentiableAt ℝ S.v x.1) :
    fderiv ℝ S.map x v =
      ((deriv S.a x.1+deriv S.d x.1*x.2+deriv S.v x.1*x.2^2/2)*v.1 +
          (S.d x.1+S.v x.1*x.2)*v.2, deriv S.b x.1*v.1+v.2) := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA := ha.hasFDerivAt.comp x X.hasFDerivAt
  have hB := hb.hasFDerivAt.comp x X.hasFDerivAt
  have hD := hd.hasFDerivAt.comp x X.hasFDerivAt
  have hV := hv.hasFDerivAt.comp x X.hasFDerivAt
  have hY : HasFDerivAt (fun x : CollarPlane => x.2) Y x := Y.hasFDerivAt
  have hYsq := hY.mul hY
  have ht := ((hA.add (hD.mul hY)).add ((hV.mul hYsq).mul_const (2:ℝ)⁻¹)).prodMk (hB.add hY)
  have ht' := congrArg (fun U : CollarPlane →L[ℝ] CollarPlane => U v) ht.fderiv
  have heq : S.map = fun x : CollarPlane =>
      (S.a x.1+S.d x.1*x.2+S.v x.1*(x.2*x.2)*(2:ℝ)⁻¹,S.b x.1+x.2) :=
    funext (fun _ => by simp [Seed.map,pow_two,div_eq_mul_inv])
  rw [heq]
  apply ht'.trans
  have hh (f : ℝ → ℝ) : fderiv ℝ f x.1 v.1 = v.1 * deriv f x.1 := by
    nth_rw 1 [show v.1 = v.1 • (1:ℝ) by simp]
    rw [map_smul,smul_eq_mul]
    rfl
  apply Prod.ext <;> simp [X,Y,hh] <;> ring

theorem collarVector_solves {S Δ : Seed} {x : CollarPlane}
    (ha : DifferentiableAt ℝ S.a x.1) (hb : DifferentiableAt ℝ S.b x.1)
    (hd : DifferentiableAt ℝ S.d x.1) (hv : DifferentiableAt ℝ S.v x.1) (hj : S.jac x≠0) :
    fderiv ℝ S.map x (collarVector S Δ x) = Δ.map x-(0,x.2) := by
  rw [collar_map_fderiv ha hb hd hv]
  apply Prod.ext
  · simp only [collarVector,Seed.map,Prod.fst_sub,sub_zero,horizontalRounding]
    have heq : deriv S.a x.1+deriv S.d x.1*x.2+deriv S.v x.1*x.2^2/2 =
        S.jac x+(S.d x.1+S.v x.1*x.2)*deriv S.b x.1 := by
      unfold Seed.jac
      ring
    rw [heq]
    field_simp [hj]
    ring
  · simp only [collarVector,Seed.map,Prod.snd_sub]
    ring

/-- The time derivative in I2635–I2647, using the original scalar at the
actual chart and both components of the manuscript parameter vector field. -/
theorem collar_interpolation_equation (S Δ : Seed) (x : CollarPlane) (r : ℝ)
    {f : CollarPlane→ℝ}
    (hf : DifferentiableAt ℝ f ((atInterpolation S Δ r).map x))
    (ha : DifferentiableAt ℝ (atInterpolation S Δ r).a x.1)
    (hb : DifferentiableAt ℝ (atInterpolation S Δ r).b x.1)
    (hd : DifferentiableAt ℝ (atInterpolation S Δ r).d x.1)
    (hv : DifferentiableAt ℝ (atInterpolation S Δ r).v x.1)
    (hj : (atInterpolation S Δ r).jac x≠0) :
    deriv (fun r => f ((atInterpolation S Δ r).map x)) r =
      fderiv ℝ (f ∘ (atInterpolation S Δ r).map) x
        (collarVector (atInterpolation S Δ r) Δ x) := by
  let T := atInterpolation S Δ r
  have hx : DifferentiableAt ℝ (Prod.fst : CollarPlane→ℝ) x := differentiableAt_fst
  have hy : DifferentiableAt ℝ (Prod.snd : CollarPlane→ℝ) x := differentiableAt_snd
  have hA := ha.comp x hx
  have hB := hb.comp x hx
  have hD := hd.comp x hx
  have hV := hv.comp x hx
  have hV' : DifferentiableAt ℝ (fun y : CollarPlane => T.v y.1*y.2^2) x := hV.mul (hy.pow 2)
  have hV'' : DifferentiableAt ℝ (fun y : CollarPlane => T.v y.1*y.2^2/2) x := by
    simpa only [div_eq_mul_inv] using hV'.mul (differentiableAt_const ((2:ℝ)⁻¹))
  have hT : DifferentiableAt ℝ T.map x :=
    ((hA.add (hD.mul hy)).add hV'').prodMk (hB.add hy)
  have ht := hf.hasFDerivAt.comp_hasDerivAt r (interpolation_deriv S Δ x r)
  change deriv (f ∘ fun r => (atInterpolation S Δ r).map x) r = _
  rw [ht.deriv, fderiv_comp x hf hT,ContinuousLinearMap.comp_apply]
  rw [collarVector_solves ha hb hd hv hj]

/-- The recentered endpoint Jacobian retains the displaced transverse factor.
The input identity is the original collar Jacobian before recentering. -/
theorem recentered_endpoint_pivot (S : Seed) (s₀ t₀ d₀ u₀ : ℝ)
    (ha : DifferentiableAt ℝ S.a s₀) (hb : DifferentiableAt ℝ S.b s₀)
    (hd : DifferentiableAt ℝ S.d s₀) (hv : DifferentiableAt ℝ S.v s₀)
    (hj : S.jac (s₀,t₀) = 1+u₀*t₀+deriv S.v s₀*t₀^2/2) :
    let R : Seed :=
      ⟨fun s => S.a (s₀+s)+S.d (s₀+s)*t₀+S.v (s₀+s)*t₀^2/2-d₀*S.b (s₀+s) -
          (S.a s₀+S.d s₀*t₀+S.v s₀*t₀^2/2-d₀*S.b s₀),
        fun s => S.b (s₀+s)-S.b s₀,
        fun s => S.d (s₀+s)+S.v (s₀+s)*t₀-d₀,
        fun s => S.v (s₀+s)⟩
    R.Centered ∧ R.jac 0=S.jac (s₀,t₀) ∧ R.jac 0=1+u₀*t₀+deriv S.v s₀*t₀^2/2 := by
  dsimp only
  let shift : ℝ → ℝ := fun s => s₀+s
  have hs : HasDerivAt shift 1 0 := (hasDerivAt_id' (0:ℝ)).const_add s₀
  have HA : HasDerivAt (fun s => S.a (s₀+s)) (deriv S.a s₀) 0 := by
    have h : HasDerivAt S.a (deriv S.a s₀) (shift 0) := by simpa [shift] using ha.hasDerivAt
    simpa [shift,comp_def] using h.comp 0 hs
  have HB : HasDerivAt (fun s => S.b (s₀+s)) (deriv S.b s₀) 0 := by
    have h : HasDerivAt S.b (deriv S.b s₀) (shift 0) := by simpa [shift] using hb.hasDerivAt
    simpa [shift,comp_def] using h.comp 0 hs
  have HD : HasDerivAt (fun s => S.d (s₀+s)) (deriv S.d s₀) 0 := by
    have h : HasDerivAt S.d (deriv S.d s₀) (shift 0) := by simpa [shift] using hd.hasDerivAt
    simpa [shift,comp_def] using h.comp 0 hs
  have HV : HasDerivAt (fun s => S.v (s₀+s)) (deriv S.v s₀) 0 := by
    have h : HasDerivAt S.v (deriv S.v s₀) (shift 0) := by simpa [shift] using hv.hasDerivAt
    simpa [shift,comp_def] using h.comp 0 hs
  have he := ((((HA.add (HD.mul_const t₀)).add ((HV.mul_const (t₀^2)).div_const 2)).sub
    (HB.const_mul d₀)).sub_const (S.a s₀+S.d s₀*t₀+S.v s₀*t₀^2/2-d₀*S.b s₀)).deriv
  have hb' := (HB.sub_const (S.b s₀)).deriv
  have hcalc :
    deriv (fun s => S.a (s₀+s)+S.d (s₀+s)*t₀+S.v (s₀+s)*t₀^2/2-d₀*S.b (s₀+s) -
      (S.a s₀+S.d s₀*t₀+S.v s₀*t₀^2/2-d₀*S.b s₀)) 0 -
    (S.d s₀+S.v s₀*t₀-d₀)*deriv (fun s => S.b (s₀+s)-S.b s₀) 0 = S.jac (s₀,t₀) := by
    rw [he,hb']
    unfold Seed.jac
    ring
  refine ⟨by constructor <;> simp [Seed.Centered],?_,?_⟩
  · simpa [Seed.jac] using hcalc
  · exact (by simpa [Seed.jac] using hcalc : _ = S.jac (s₀,t₀)).trans hj

end
end PaperI.CollarNet
