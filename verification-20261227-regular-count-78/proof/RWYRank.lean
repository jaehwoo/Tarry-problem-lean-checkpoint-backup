import RWYPhysicalBudget
import RWData
import PaperILean.GeneralAffineCharacter

/-! Swapping the first two physical coordinates induces an involution
on the nonconstant monomial rows in every degree. -/
noncomputable section
open PaperI PaperI.OriginalNets
open scoped Classical
namespace PaperII.WYChart.Swap

def exchangeMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,0;1,0,0;0,0,1]

def exchangeMap (k : ℕ) : CoefficientSpace k →ₗ[ℝ] CoefficientSpace k :=
  affineCoefficientMap k 0 exchangeMatrix

def exchangeIndex {k : ℕ} (ν : MonomialIndex k) : MonomialIndex k :=
  ⟨![ν.val 1,ν.val 0,ν.val 2],by
    have he : totalDegree ![ν.val 1,ν.val 0,ν.val 2] = totalDegree ν.val := by
      simp [totalDegree,Fin.sum_univ_succ]
      omega
    rw [he]
    exact ν.property⟩

theorem exchangeIndex_twice {k : ℕ} (ν : MonomialIndex k) :
    exchangeIndex (exchangeIndex ν) = ν := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

def exchangePerm (k : ℕ) : Equiv.Perm (MonomialIndex k) :=
  ⟨exchangeIndex,exchangeIndex,exchangeIndex_twice,exchangeIndex_twice⟩

theorem exchange_apply {k : ℕ} (F : CoefficientSpace k) (ν : MonomialIndex k) :
    exchangeMap k F ν = F (exchangeIndex ν) := by
  suffices h : exchangeMap k F = fun i => F (exchangeIndex i) from congrFun h ν
  apply coefficient_ext
  intro x
  rw [exchangeMap,phase_affineCoefficientMap,phase_zero,sub_zero]
  let v := affinePoint 0 exchangeMatrix x
  have hv : v = ![x 1,x 0,x 2] := by
    ext i
    fin_cases i <;> simp [v,affinePoint,exchangeMatrix,Fin.sum_univ_succ]
  change (∑ i, F i * ∏ j, v j ^ (i.val j).val) = _
  rw [← Equiv.sum_comp (exchangePerm k),hv]
  unfold phase
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun y => F (exchangeIndex i)*y)
  rw [Fin.prod_univ_three,Fin.prod_univ_three]
  change x 1 ^ (i.val 1).val * x 0 ^ (i.val 0).val * x 2 ^ (i.val 2).val =
    x 0 ^ (i.val 0).val * x 1 ^ (i.val 1).val * x 2 ^ (i.val 2).val
  rw [mul_comm (x 1 ^ (i.val 1).val)]

theorem exchange_twice {k : ℕ} (F : CoefficientSpace k) :
    exchangeMap k (exchangeMap k F) = F := by
  funext ν
  rw [exchange_apply,exchange_apply,exchangeIndex_twice]

theorem exchange_det (k : ℕ) : |LinearMap.det (exchangeMap k)| = 1 := by
  have h : (exchangeMap k).comp (exchangeMap k) = LinearMap.id :=
    LinearMap.ext exchange_twice
  have ht := congrArg LinearMap.det h
  rw [LinearMap.det_comp,LinearMap.det_id,← sq] at ht
  rcases sq_eq_one_iff.mp ht with h'|h' <;> simp [h']

theorem exchange_norm (k : ℕ) (F : CoefficientSpace k) :
    coefficientEuclideanNorm (exchangeMap k F) = coefficientEuclideanNorm F := by
  simp only [coefficientEuclideanNorm, exchange_apply]
  exact congrArg Real.sqrt (Equiv.sum_comp (exchangePerm k) (fun i => F i ^ 2))

#print axioms exchangeIndex_twice
#print axioms exchange_apply
#print axioms exchange_twice
#print axioms exchange_det
#print axioms exchange_norm

end PaperII.WYChart.Swap
end

/-! I1631–1635. The full interchange as an affine pullback on the
nonconstant coefficient space. The last shear acts on the output
and its parameter has the opposite sign. -/
noncomputable section
open PaperII.WRChart
open PaperI PaperI.OriginalNets
open scoped Classical
namespace PaperII.WYChart.Swap

def fullLinear (r₀ r : ℝ) (g : Gp) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1-r₀*g 0, -r₀ + r*(1-r₀*g 0), g 3 - r₀*g 1;
     g 0, 1+r*g 0, g 1;
     0, 0, 1]

def fullShift (r₀ : ℝ) (g : Gp) : PhysicalSpace :=
  ![g 4-r₀*g 2,g 2,g 5]

def shearGp (r : ℝ) : Gp := ![-r,0,0,0,0,0]

theorem full_row (r₀ r : ℝ) (g : Gp) (x : Row) :
    let y := ![x 0,x 1,x 2]
    let v := Matrix.vecMul y (fullLinear r₀ r g)
    full r₀ r g x = ![v 0,v 1,v 2,x 3+dotProduct y (fullShift r₀ g)] := by
  intro y v
  funext i
  fin_cases i <;> simp [v,y,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,
    fullLinear,fullShift,full,image] <;> ring

theorem full_point (r₀ r : ℝ) (g : Gp) (x : PhysicalSpace) :
    affinePoint (fullShift r₀ g) (fullLinear r₀ r g) x =
      originalUpperAffineEval (shearGp r₀) (affinePoint 0 exchangeMatrix
        (originalUpperAffineEval g (affinePoint 0 exchangeMatrix
          (originalUpperAffineEval (shearGp (-r)) x)))) := by
  funext i
  fin_cases i <;> simp [affinePoint,fullLinear,fullShift,originalUpperAffineEval,shearGp,
    exchangeMatrix,Fin.sum_univ_succ] <;> ring

theorem full_factor {k : ℕ} (r₀ r : ℝ) (g : Gp) (F : CoefficientSpace k) :
    affineCoefficientMap k (fullShift r₀ g) (fullLinear r₀ r g) F =
      originalUpperCoefficientPullback (exchangeMap k
        (originalUpperCoefficientPullback (exchangeMap k
          (originalUpperCoefficientPullback F (shearGp r₀))) g)) (shearGp (-r)) := by
  apply coefficient_ext
  intro x
  have hu (s : ℝ) : (![shearGp s 2,shearGp s 4,shearGp s 5] : PhysicalSpace) = 0 := by
    funext i
    fin_cases i <;> rfl
  have hv : fullShift r₀ g = originalUpperAffineEval (shearGp r₀)
      (affinePoint 0 exchangeMatrix ![g 2,g 4,g 5]) := by
    funext i
    fin_cases i <;> simp [fullShift,originalUpperAffineEval,shearGp,affinePoint,
      exchangeMatrix,Fin.sum_univ_succ]
    ring
  rw [phase_affineCoefficientMap,full_point,hv]
  rw [originalUpperCoefficientPullback_phase,hu,phase_zero,sub_zero]
  rw [exchangeMap,phase_affineCoefficientMap,phase_zero,sub_zero]
  rw [originalUpperCoefficientPullback_phase]
  simp only [exchangeMap,phase_affineCoefficientMap,phase_zero,sub_zero,
    originalUpperCoefficientPullback_phase,hu]

theorem full_entry {k : ℕ} (r₀ r : ℝ) (g : Gp) (ν μ : MonomialIndex k) :
    SamplingScaling.entry k (fullShift r₀ g) (fullLinear r₀ r g) ν μ =
      originalUpperCoefficientPullback (exchangeMap k
        (originalUpperCoefficientPullback (exchangeMap k
          (originalUpperCoefficientPullback (Pi.single μ 1) (shearGp r₀))) g)) (shearGp (-r)) ν := by
  rw [SamplingScaling.entry_eq_coefficientMap,full_factor]

#print axioms full_row
#print axioms full_point
#print axioms full_factor
#print axioms full_entry

end PaperII.WYChart.Swap
end

/-! II1425–1562. Expand complete right changes multilinearly, retaining all
input columns. In each of the original blocks a row may now be chosen
independently, at a cost depending only on dimension and the right bound. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.WYChart.Swap

def loss (ι : Type) [Fintype ι] (B : ℝ) :=
  (Fintype.card (ι → ι) : ℝ)*B^Fintype.card ι

theorem selection {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (A : ι → ι → ι → ℝ) (W : ι → ι → ℝ)
    {B : ℝ} (hw : ∀ i k, |W i k| ≤ B)
    (hm : ∀ i j, M i j = ∑ k, W i k*A i k j) :
    ∃ s : ι → ι, |M.det| ≤ loss ι B * |(Matrix.of fun i j => A i (s i) j).det| := by
  let N (s : ι → ι) := Matrix.of fun i j => A i (s i) j
  let g : ι → ι → ι → ℝ := fun i k => W i k • A i k
  let D := (Matrix.detRowAlternating (n:=ι) (R:=ℝ)).toMultilinearMap
  have he : M = fun i => ∑ k, g i k := by
    funext i j
    simp only [Finset.sum_apply,g,Pi.smul_apply,smul_eq_mul]
    exact hm i j
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ
    (fun s => |(N s).det|) ⟨id,Finset.mem_univ _⟩
  refine ⟨s,?_⟩
  change |D M| ≤ _ * |(N s).det|
  rw [he,D.map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : ι → ι, B^Fintype.card ι * |(N s).det| := by
      apply Finset.sum_le_sum
      intro r hr
      have heq : D (fun i => g i (r i)) = (∏ i, W i (r i))*(N r).det :=
        Matrix.det_mul_column (fun i => W i (r i)) (N r)
      rw [heq,abs_mul,Finset.abs_prod]
      refine mul_le_mul ?_ (hs r hr) (abs_nonneg _) ?_
      · simpa using Finset.prod_le_prod (s:=Finset.univ)
          (fun i _ => abs_nonneg (W i (r i))) (fun i _ => hw i (r i))
      · simpa using Finset.prod_nonneg (s:=Finset.univ)
          (f:=fun _ : ι => B) (fun i _ => (abs_nonneg _).trans (hw i i))
    _ = _ := by simp [loss,mul_assoc]

#print axioms selection
end PaperII.WYChart.Swap
end

noncomputable section
open PaperII.WRChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.WYChart.Swap


attribute [local irreducible] loss
abbrev Index := MonomialIndex 8
abbrev Op := CoefficientSpace 8 →ₗ[ℝ] CoefficientSpace 8
def upperOp (p : Gp) : Op :=
  affineCoefficientMap 8 ![p 2,p 4,p 5] (originalUpperLinearMatrix p)

variable {m : ℕ}

abbrev Operator (ι : Type) := (ι → ℝ) →ₗ[ℝ] (ι → ℝ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def takeRows (p : Fin m → (Operator ι)) (r : ι → Fin m × ι) : (Operator ι) :=
  LinearMap.pi fun i => (LinearMap.proj (r i).2).comp (p (r i).1)

theorem general_minor (h : Fin m → Operator ι) (L : (Operator ι)) (R : Fin m → (Operator ι))
    (r : ι → Fin m × ι) {B : ℝ} (hL : |LinearMap.det L| = 1)
    (hR : ∀ t i k, |LinearMap.toMatrix' (R t) i k| ≤ B) :
    ∃ s : ι → Fin m × ι,
      |LinearMap.det (takeRows (fun t => (R t).comp ((h t).comp L)) r)| ≤
        loss ι B * |LinearMap.det (takeRows h s)| := by
  let E t := (h t).comp L
  let W i := LinearMap.toMatrix' (R (r i).1) (r i).2
  let A i := LinearMap.toMatrix' (E (r i).1)
  let M := LinearMap.toMatrix' (takeRows (fun t => (R t).comp (E t)) r)
  have he (i j : ι) : M i j = ∑ k, W i k * A i k j := by
    have eq : M i j = LinearMap.toMatrix' ((R (r i).1).comp (E (r i).1)) (r i).2 j := by
      simp only [M,LinearMap.toMatrix'_apply]
      rfl
    rw [eq,LinearMap.toMatrix'_comp,Matrix.mul_apply]
  obtain ⟨s,hs⟩ := selection M A W (fun i k => hR (r i).1 (r i).2 k) he
  let rows := fun i => ((r i).1,s i)
  have eq : (Matrix.of fun i j => A i (s i) j) =
      LinearMap.toMatrix' ((takeRows h rows).comp L) := by
    ext i j
    simp only [Matrix.of_apply,A,LinearMap.toMatrix'_apply]
    rfl
  refine ⟨rows,?_⟩
  have hw : |(Matrix.of fun i j => A i (s i) j).det| = |LinearMap.det (takeRows h rows)| := by
    rw [eq,LinearMap.det_toMatrix',LinearMap.det_comp,abs_mul,hL,mul_one]
  have heq : |M.det| = |LinearMap.det (takeRows (fun t => (R t).comp (E t)) r)| :=
    by unfold M; rw [LinearMap.det_toMatrix']
  rw [← heq,← hw]
  exact hs

theorem factor_minor (h : Fin m → Gp) (L : Op) (R : Fin m → Op)
    (r : Index → Fin m × Index) {B : ℝ} (hL : |LinearMap.det L| = 1)
    (hR : ∀ t i k, |LinearMap.toMatrix' (R t) i k| ≤ B) :
    ∃ s : Index → Fin m × Index,
      |LinearMap.det (takeRows (fun t => (R t).comp ((upperOp (h t)).comp L)) r)| ≤
        loss Index B * |LinearMap.det (sampleMinor 8 m h s)| :=

  general_minor (fun i => upperOp (h i)) L R r hL hR

#print axioms general_minor
#print axioms factor_minor
end PaperII.WYChart.Swap
end

noncomputable section
open PaperII.WRChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.WYChart.Swap



def rightOp (r : ℝ) : Op := (upperOp (shearGp (-r))).comp (exchangeMap 8)
def leftOp (r : ℝ) : Op := (exchangeMap 8).comp (upperOp (shearGp r))

theorem left_det (r : ℝ) : |LinearMap.det (leftOp r)| = 1 := by
  have hd : (originalUpperLinearMatrix (shearGp r)).det = 1 := by
    simp [originalUpperLinearMatrix, Matrix.det_fin_three]
  rw [leftOp,LinearMap.det_comp,abs_mul,exchange_det,upperOp,affineCoefficientMap_abs_det,
    hd,abs_one,one_pow,one_mul]

theorem shear_bound {r T : ℝ} (h : |r| ≤ T) : ‖shearGp r‖ ≤ T := by
  have ht := (abs_nonneg r).trans h
  apply (pi_norm_le_iff_of_nonneg ht).mpr
  intro i
  fin_cases i <;> simp [shearGp,ht,h]

theorem right_norm :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T r : ℝ, 1 ≤ T → |r| ≤ T → ∀ F : CoefficientSpace 8,
      let D := C*(6*T)^16
      coefficientEuclideanNorm (rightOp r F) ≤ D * coefficientEuclideanNorm F ∧
      coefficientEuclideanNorm F ≤ D * coefficientEuclideanNorm (rightOp r F) := by
  obtain ⟨C,hC,hc⟩ := originalUpperCoefficient_polynomial_bound 8
  refine ⟨C,hC,?_⟩
  intro T r hT hr F D
  have ht : 0 ≤ T := by linarith
  have h (G : CoefficientSpace 8) (s : ℝ) (hs : |s| ≤ T) :
      coefficientEuclideanNorm (originalUpperCoefficientPullback G (shearGp s)) ≤
      D * coefficientEuclideanNorm G := by
    refine (hc T ht G _ (shear_bound hs)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
      (Real.sqrt_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have heq : originalUpperCoefficientPullback (rightOp r F) (shearGp r) =
      exchangeMap 8 F := by
    change originalUpperCoefficientPullback
      (originalUpperCoefficientPullback (exchangeMap 8 F) (shearGp (-r))) _ = _
    have hz : originalUpperAffineComp (shearGp (-r)) (shearGp r) = 0 := by
      funext i
      fin_cases i <;> simp [shearGp,originalUpperAffineComp]
    rw [originalUpperCoefficientPullback_comp,hz]
    exact congrArg Prod.fst (RegularCorrectionDerivative.augmentedPullback_zero
      (show AugmentedState 8 from (exchangeMap 8 F,0)))
  have hu := h (exchangeMap 8 F) (-r) (by rwa [abs_neg])
  have hv := h (rightOp r F) r hr
  rw [heq,exchange_norm] at hv
  rw [exchange_norm] at hu
  exact ⟨hu,hv⟩

#print axioms left_det
#print axioms shear_bound
#print axioms right_norm
end PaperII.WYChart.Swap
end

/-! II1425–1562. Two-sided comparison of the complete sampled quadratic forms.
The common anchor acts on the input and is kept separate from right changes. -/
noncomputable section
open PaperII.WRChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.WYChart.Swap

open PaperI.OriginalSamplingComparisons

def transformed (r₀ r : ℝ) (g : Gp) : Op :=
  affineCoefficientMap 8 (fullShift r₀ g) (fullLinear r₀ r g)

theorem transformed_eq (r₀ r : ℝ) (g : Gp) :
    transformed r₀ r g = (rightOp r).comp ((upperOp g).comp (leftOp r₀)) :=
  LinearMap.ext (full_factor r₀ r g)

def energy {m : ℕ} (p : Fin m → Op) (F : CoefficientSpace 8) :=
    ∑ i, coefficientEuclideanNorm (p i F)^2

theorem single_column {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) :
    coordinateL2Norm (fun i => if i = j then (1:ℝ) else 0) = 1 := by
  simp [coordinateL2Norm,ite_pow]

theorem unit_column (j : Index) :
    coefficientEuclideanNorm (fun i => if i = j then 1 else 0 : CoefficientSpace 8) = 1 :=
  single_column j

theorem right_entries {r D : ℝ}
    (h : ∀ F, coefficientEuclideanNorm (rightOp r F) ≤ D * coefficientEuclideanNorm F)
    (i j : Index) : |LinearMap.toMatrix' (rightOp r) i j| ≤ D := by
  let v : CoefficientSpace 8 := fun a => if a = j then 1 else 0
  have ht := h v
  have hu : coefficientEuclideanNorm v = 1 := unit_column j
  rw [hu,mul_one] at ht
  rw [LinearMap.toMatrix'_apply]
  have he : |rightOp r v i| ≤ coefficientEuclideanNorm (rightOp r v) :=
    SampleMinorVolume.abs_le_coordinateL2Norm (rightOp r v) i
  exact he.trans ht

#print axioms transformed_eq
#print axioms single_column
#print axioms unit_column
#print axioms right_entries
end PaperII.WYChart.Swap
end

noncomputable section
open PaperII.WRChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.WYChart.Swap

open PaperI.OriginalSamplingComparisons

theorem sum_square {m : ℕ} {x y : Fin m → ℝ} {D : ℝ}
    (hx : ∀ t, 0 ≤ x t) (hb : ∀ t, x t ≤ D*y t) :
    ∑ t, (x t)^2 ≤ D^2*∑ t, (y t)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hx t) (hb t) _

theorem right_comparison :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m : ℕ} (h : Fin m → Op) (r : Fin m → ℝ)
      (T : ℝ), 1 ≤ T → (∀ i, |r i| ≤ T) →
      let D := C*(6*T)^16
      (∀ t i j, |LinearMap.toMatrix' (rightOp (r t)) i j| ≤ D) ∧
      ∀ F : CoefficientSpace 8,
        let E := energy (fun t => (rightOp (r t)).comp (h t)) F
        let A := energy h F
        E ≤ D^2*A ∧ A ≤ D^2*E := by
  obtain ⟨C,hC,hc⟩ := right_norm
  refine ⟨C,hC,?_⟩
  intro m h r T hT hr D
  refine ⟨fun t => right_entries (r:=r t) (D:=D) (fun G => (hc T (r t) hT (hr t) G).1),?_⟩
  intro F E A
  let x t := coefficientEuclideanNorm (rightOp (r t) (h t F))
  let y t := coefficientEuclideanNorm (h t F)
  have hb (i : Fin m) : x i ≤ D*y i ∧ y i ≤ D*x i := hc T (r i) hT (hr i) (h i F)
  have hx : ∀ i, 0 ≤ x i := fun _ => Real.sqrt_nonneg _
  have hy : ∀ i, 0 ≤ y i := fun _ => Real.sqrt_nonneg _
  exact ⟨sum_square (D:=D) (y:=y) hx (fun i => (hb i).1),
    sum_square (D:=D) (y:=x) hy (fun i => (hb i).2)⟩

#print axioms sum_square
#print axioms right_comparison
end PaperII.WYChart.Swap
end

/-! I1660. The reference systems use a=1 (Q) or a=0 (R).
The coefficients are homogeneous rows with the right action. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.WYChart.Swap

def model (a t : ℝ) (x : Row) : Row :=
  ![x 0, x 1+t*a*x 0, x 2+t*x 1+t^2/2*a*x 0,
    x 3+t*x 2+t^2/2*x 1+(t^3/6*a+t*(1-a))*x 0]

theorem inverse (a t : ℝ) (x : Row) : model a t (model a (-t) x) = x := by
  ext i
  fin_cases i <;> simp [model] <;> ring

theorem additive (a t : ℝ) (x y : Row) :
    model a t x - model a t y = model a t (x-y) := by
  ext i
  fin_cases i <;> simp [model] <;> ring

@[simp] theorem at_zero (a : ℝ) (x : Row) : model a 0 x = x := by
  ext i
  fin_cases i <;> simp [model]

theorem comparison_deriv {g : ℝ → Row} {p q u d f y t : ℝ} {I : Set ℝ}
    (a : ℝ) (h : HasDerivWithinAt g (field p q u d f y (g t)) I t) :
    HasDerivWithinAt (fun s => model a (-s) (g s))
      (model a (-t) (field p (q-a) u (d-1) (f-1) (y-(1-a)) (g t))) I t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  have dt := ((hasDerivAt_id' t).neg).hasDerivWithinAt (s:=I)
  have x := hasDerivWithinAt_pi.mp h
  have d1 := (x 1).add ((dt.mul_const a).mul (x 0))
  have d2 := ((x 2).add (dt.mul (x 1))).add
    ((((dt.pow 2).div_const 2).mul_const a).mul (x 0))
  have d3 := (((x 3).add (dt.mul (x 2))).add
    (((dt.pow 2).div_const 2).mul (x 1))).add
    (((((dt.pow 3).div_const 6).mul_const a).add (dt.mul_const (1-a))).mul (x 0))
  fin_cases i
  · exact x 0
  · convert d1 using 1
    simp [field,model]
    ring
  · convert d2 using 1
    simp [field,model]
    ring
  · convert d3 using 1
    simp [field,model]
    ring

#print axioms inverse
#print axioms additive
#print axioms at_zero
#print axioms comparison_deriv
end PaperII.WYChart.Swap
end

noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.WYChart.Swap

variable {p q u d f y a t ε : ℝ}
theorem component (x : Row) (i : Fin 4) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i

theorem pairs {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem matrix_bound (x : Row) (ha : a = 0 ∨ a = 1) (ht : |t| ≤ 4) :
    ‖model a t x‖ ≤ 64*‖x‖ := by
  have ha₁ : |a| ≤ 1 := by rcases ha with rfl|rfl <;> norm_num
  have ha₂ : |1-a| ≤ 1 := by rcases ha with rfl|rfl <;> norm_num
  have hs : |t^2/2| ≤ 8 := by
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) (by norm_num)).trans
      (by norm_num)
  have hc : |t^3/6| ≤ 11 := by
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) (by norm_num)).trans
      (by norm_num)
  have hk : |t^3/6*a+t*(1-a)| ≤ 15 :=
    (abs_add_le _ _).trans ((add_le_add (pairs hc ha₁) (pairs ht ha₂)).trans (by norm_num))
  have hm {u v A B : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ B) : |u+v| ≤ A+B :=
    (abs_add_le _ _).trans (add_le_add hu hv)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hh := norm_nonneg x
  fin_cases i
  · exact (component x 0).trans (by linarith)
  · exact (hm (component x 1) (pairs (pairs ht ha₁) (component x 0))).trans (by linarith)
  · exact (hm (hm (component x 2) (pairs ht (component x 1)))
      (pairs (pairs hs ha₁) (component x 0))).trans (by linarith)
  · exact (hm (hm (hm (component x 3) (pairs ht (component x 2)))
      (pairs hs (component x 1))) (pairs hk (component x 0))).trans (by linarith)

def Errors (ε p q u d f y : ℝ) : Prop :=
  |p| ≤ ε ∧ |q| ≤ ε ∧ |u| ≤ ε ∧ |d| ≤ ε ∧ |f| ≤ ε ∧ |y| ≤ ε

theorem field_bound (x : Row) (h : Errors ε p q u d f y) :
    ‖field p q u d f y x‖ ≤ 2*ε*‖x‖ := by
  obtain ⟨hp,hq,hu,hd,hf,hy⟩ := h
  have hε := (abs_nonneg _).trans hp
  have sum {a b : ℝ} (i j : Fin 4) (ha : |a| ≤ ε) (hb : |b| ≤ ε) :
      |a*x i+b*x j| ≤ 2*ε*‖x‖ :=
    (abs_add_le _ _).trans ((add_le_add (pairs ha (component x i))
      (pairs hb (component x j))).trans_eq (by ring))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact sum 0 1 (by rw [abs_neg];exact hp : |-p| ≤ ε) hu
  · exact sum 0 1 hq hp
  · exact (pairs hd (component x 1)).trans (by nlinarith [mul_nonneg hε (norm_nonneg x)])
  · exact sum 0 2 hy hf

#print axioms component
#print axioms pairs
#print axioms matrix_bound
#print axioms field_bound
end PaperII.WYChart.Swap
end

/-! I1660–1665. Apply the interval estimate to the actual moving
coordinates G G₀⁻¹. For the smallness range used here it suffices
to absorb the uniform maximum of the position into the left side. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.WYChart.Swap

variable {ε a : ℝ} {g : ℝ → Row} {x : Row}

def Compared (a ε : ℝ) (g : ℝ → Row) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 4, ∃ p q u d f y : ℝ,
    HasDerivWithinAt g (field p q u d f y (g t)) (Icc (0:ℝ) 4) t ∧
    Errors ε p (q-a) u (d-1) (f-1) (y-(1-a))

theorem absorb (he : 0 ≤ ε) (hle : 65536*ε ≤ 1)
    (h : ∀ t ∈ Icc (0:ℝ) 4, ∃ v : Row,
      HasDerivWithinAt g v (Icc (0:ℝ) 4) t ∧ ‖v‖ ≤ 8192*ε*‖g t‖) :
    ∀ t ∈ Icc (0:ℝ) 4, ‖g t-g 0‖ ≤ 65536*ε*‖g 0‖ := by
  choose! v hv using h
  have hc : ContinuousOn g (Icc (0:ℝ) 4) := fun t ht => (hv t ht).1.continuousWithinAt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 4))
    hc.norm
  have hder (t : ℝ) (ht : t ∈ Ico (0:ℝ) 4) : ‖v t‖ ≤ 8192*ε*‖g s‖ :=
    (hv t ⟨ht.1,ht.2.le⟩).2.trans
      (mul_le_mul_of_nonneg_left (hm ⟨ht.1,ht.2.le⟩) (by positivity))
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) :
      ‖g t-g 0‖ ≤ 32768*ε*‖g s‖ := by
    have hw := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hv u hu).1) hder t ht
    rw [sub_zero] at hw
    exact (hw.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))).trans_eq (by ring)
  have hmax : ‖g s‖ ≤ 2*‖g 0‖ := by
    have hs' := norm_sub_norm_le (g s) (g 0)
    linarith only [hs',hbound s hs,mul_le_mul_of_nonneg_right hle (norm_nonneg (g s))]
  intro t ht
  exact (hbound t ht).trans
    ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (by ring))

theorem propagator (ha : a = 0 ∨ a = 1) (he : 0 ≤ ε) (hle : 65536*ε ≤ 1)
    (h : Compared a ε g) (hz : g 0 = x) :
    ∀ t ∈ Icc (0:ℝ) 4, ‖g t-model a t x‖ ≤ 4194304*ε*‖x‖ := by
  let Z := fun s => model a (-s) (g s)
  have hz' : Z 0 = x := by simp [Z,hz]
  have ht' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : |t| ≤ 4 := by rw [abs_of_nonneg ht.1];exact ht.2
  have hw (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : ∃ v : Row,
      HasDerivWithinAt Z v (Icc (0:ℝ) 4) t ∧ ‖v‖ ≤ 8192*ε*‖Z t‖ := by
    obtain ⟨p,q,u,d,f,y,hder,hb⟩ := h t ht
    refine ⟨_,comparison_deriv a hder,?_⟩
    have hm : ‖g t‖ ≤ 64*‖Z t‖ := by
      have hm' := matrix_bound (Z t) ha (ht' t ht)
      simpa only [Z,inverse] using hm'
    exact (matrix_bound _ ha (show |-t| ≤ 4 by rw [abs_neg]; exact ht' t ht)).trans
      ((mul_le_mul_of_nonneg_left ((field_bound (g t) hb).trans
        (mul_le_mul_of_nonneg_left hm (by positivity))) (by norm_num)).trans_eq (by ring))
  intro t ht
  have hb := absorb he hle hw t ht
  rw [hz'] at hb
  have hcmp := matrix_bound (Z t-x) ha (ht' t ht)
  rw [← additive] at hcmp
  have heq : model a t (Z t) = g t := inverse _ _ _
  rw [heq] at hcmp
  exact hcmp.trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring))

#print axioms absorb
#print axioms propagator
end PaperII.WYChart.Swap
end

/-! I1643–1658. Explicit polynomial comparison fractions chosen before x.
The two tests include the common endpoint and permit a smaller time
step within a fixed factor by absorbing that factor into conditioning. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.WYChart.Swap

def localX (θ x : ℝ) := max 1 (θ^2*x)
def budget (ρ σ θ : ℝ) := ρ/σ + θ*ρ + θ^2*ρ*(1+ρ)

def thetaQ (B : ℝ) := 1/B^9
def cutoff (B : ℝ) := B^27
def thetaR (B : ℝ) := 1/B^18

variable {B x ρ σ θ : ℝ}

theorem order_Q (hB : 8 ≤ B) (hx : cutoff B ≤ x) :
    0 < thetaQ B ∧ localX (thetaQ B) x = (thetaQ B)^2*x ∧
    1/((thetaQ B)^2*x) ≤ 1/B^9 := by
  have hp : 0 < B := by linarith
  have hpos : 0 < thetaQ B := by unfold thetaQ;positivity
  have hl : B^9 ≤ (thetaQ B)^2*x := by
    calc
      _ = (thetaQ B)^2 * cutoff B := by unfold thetaQ cutoff; field_simp;ring
      _ ≤ _ := by gcongr
  have h1 : 1 ≤ B^9 := one_le_pow₀ (by linarith)
  exact ⟨hpos,max_eq_right (h1.trans hl),one_div_le_one_div_of_le (by positivity) hl⟩

theorem order_R (hB : 8 ≤ B) (hx : x ≤ cutoff B) :
    0 < thetaR B ∧ thetaR B ≤ thetaQ B ∧ localX (thetaR B) x = 1 ∧
    (thetaR B)^2*x ≤ 1/B^9 := by
  have hp : 0 < B := by linarith
  have hpos : 0 < thetaR B := by unfold thetaR;positivity
  have hl : (thetaR B)^2*x ≤ 1/B^9 := by
    calc
      _ ≤ (thetaR B)^2 * cutoff B := by gcongr
      _ = _ := by unfold thetaR cutoff; field_simp;ring
  have h1 : 1 ≤ B^9 := one_le_pow₀ (by linarith)
  have hθ : thetaR B ≤ thetaQ B :=
    one_div_le_one_div_of_le (by positivity : 0 < B^9)
      (pow_le_pow_right₀ (by linarith) (by norm_num : 9 ≤ (18:ℕ)))
  exact ⟨hpos,hθ,max_eq_left (hl.trans (one_div_le_one_div_of_le
    (by norm_num) h1 |>.trans_eq (by norm_num))),hl⟩

theorem order_budget (hB : 8 ≤ B) (hr : 0 ≤ ρ) (hρ : ρ ≤ B)
    (hs : B^9 ≤ σ) (hp : 0 ≤ θ) (ht : θ ≤ thetaQ B) :
    budget ρ σ θ + θ + 1/B^9 ≤ 1/B^6 := by
  have h1 : 1 ≤ B := by linarith
  have h : 0 < B := by linarith
  have h9 : 1 ≤ B^9 := one_le_pow₀ h1
  have hB9 : B ≤ B^9 := le_self_pow₀ h1 (by norm_num)
  have hθ : θ ≤ 1/B^9 := ht
  have hfirst : ρ/σ ≤ B/B^9 := by gcongr
  have hsecond : θ*ρ ≤ B/B^9 :=
    (mul_le_mul hθ hρ hr (by positivity)).trans_eq (by ring)
  have hthird : θ^2*ρ*(1+ρ) ≤ 2*(B/B^9) := by
    calc
      _ ≤ (1/B^9)^2*B*(2*B) := by gcongr;linarith
      _ = 2*(B/B^9)*(B/B^9) := by ring
      _ ≤ 2*(B/B^9)*1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_one (by positivity)).mpr hB9
      _ = _ := mul_one _
  have hother : 1/B^9 ≤ B/B^9 := by gcongr
  calc
    _ ≤ 6*(B/B^9) := by unfold budget;linarith
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have hk : 6 ≤ B^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ B^7)]

#print axioms order_Q
#print axioms order_R
#print axioms order_budget
end PaperII.WYChart.Swap
end

/-! I1649–1653. Account separately for the lower shear and the diagonal.
The scale ratio allows signed axes and conditioning factors. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.WYChart.Swap

variable {B H U V W w θ α D β X Y m : ℝ}

theorem aspect (hH : 0 < H) (hU : 0 ≤ U) (hV : 0 < V) (hW : 0 < W)
    (hB : 1 ≤ B) (hm0 : 0 ≤ m) (hm : m ≤ B*(V/H)*(1+U*V/H)) :
    U*localX θ (m*W)/W ≤ B*(U*V/H/(V*W/H)+θ^2*(U*V/H)*(1+U*V/H)) := by
  have h0 : 0 ≤ U*V/H/(V*W/H) := by positivity
  have h1 : U*localX θ (m*W)/W ≤ U*V/H/(V*W/H)+θ^2*U*m := by
    have hh : localX θ (m*W) ≤ 1+θ^2*(m*W) := by
      unfold localX
      exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by norm_num))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hU) hW.le).trans_eq
      (by field_simp;ring)
  refine h1.trans ?_
  rw [mul_add B]
  apply add_le_add (le_mul_of_one_le_left h0 hB)
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ θ^2*U)).trans_eq (by ring)

theorem nontriangular (hH : 0 < H) (hU : 0 ≤ U) (hV : 0 < V) (hW : 0 < W)
    (hB : 1 ≤ B) (ht : 0 < θ) (hw : |w| ≤ θ*H) (ha : H*|α| ≤ U)
    (hd : H*|D| ≤ V) (hb : 1 ≤ B*|β|) (hm0 : 0 ≤ m)
    (hm : m ≤ B*(V/H)*(1+U*V/H))
    (hxy : |X/Y| ≤ B*localX θ (m*W)/(θ*W)) :
    |w*(D/β)*α| + |w*α*X/Y| ≤ B^2*budget (U*V/H) (V*W/H) θ := by
  have hp : 0 < B := by linarith
  have hβ : 0 < |β| := pos_of_mul_pos_right (by linarith : 0 < B*|β|) hp.le
  have had : |α| ≤ U/H := (le_div_iff₀ hH).mpr (by rwa [mul_comm])
  have hdd : |D/β| ≤ B*(V/H) := by
    rw [abs_div,div_eq_mul_one_div]
    calc
      _ ≤ V/H*B := mul_le_mul ((le_div_iff₀ hH).mpr (by rwa [mul_comm]))
        ((div_le_iff₀ hβ).mpr hb) (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have hdiag : |w*(D/β)*α| ≤ B^2*(θ*(U*V/H)) := by
    calc
      _ ≤ θ*H*(B*(V/H))*(U/H) := pairs (pairs hw hdd) had
      _ = B*(θ*(U*V/H)) := by field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hshear : |w*α*X/Y| ≤ B^2*(U*V/H/(V*W/H)+θ^2*(U*V/H)*(1+U*V/H)) := by
    rw [mul_div_assoc]
    calc
      _ ≤ θ*H*(U/H)*(B*localX θ (m*W)/(θ*W)) := pairs (pairs hw had) hxy
      _ = B*(U*localX θ (m*W)/W) := by field_simp;ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (aspect hH hU hV hW hB hm0 hm) hp.le).trans_eq (by ring)
  unfold budget
  linarith only [hdiag,hshear]

#print axioms aspect
#print axioms nontriangular
end PaperII.WYChart.Swap
end
