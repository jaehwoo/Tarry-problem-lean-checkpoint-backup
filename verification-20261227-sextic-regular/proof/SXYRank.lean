import SXYPhysicalBudget
import SXScale
import SXMinor
import SXVSection
import SXYAnchored

/-! Swapping the first two physical coordinates induces an involution
on the nonconstant monomial rows in every degree. -/
noncomputable section
open PaperI PaperI.OriginalNets
open scoped Classical
namespace PaperII.SYChart.Swap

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

end PaperII.SYChart.Swap
end

/-! I1631–1635. The full interchange as an affine pullback on the
nonconstant coefficient space. The last shear acts on the output
and its parameter has the opposite sign. -/
noncomputable section
open PaperII.SRChart
open PaperI PaperI.OriginalNets
open scoped Classical
namespace PaperII.SYChart.Swap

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

end PaperII.SYChart.Swap
end

/-! II1368–1405. Expand complete right changes multilinearly, retaining all
input columns. In each of the original blocks a row may now be chosen
independently, at a cost depending only on dimension and the right bound. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.SYChart.Swap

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
end PaperII.SYChart.Swap
end

noncomputable section
open PaperII.SRChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.SYChart.Swap


attribute [local irreducible] loss
abbrev Index := MonomialIndex 6
abbrev Op := CoefficientSpace 6 →ₗ[ℝ] CoefficientSpace 6
def upperOp (p : Gp) : Op :=
  affineCoefficientMap 6 ![p 2,p 4,p 5] (originalUpperLinearMatrix p)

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
        loss Index B * |LinearMap.det (sampleMinor 6 m h s)| :=

  general_minor (fun i => upperOp (h i)) L R r hL hR

#print axioms general_minor
#print axioms factor_minor
end PaperII.SYChart.Swap
end

noncomputable section
open PaperII.SRChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.SYChart.Swap



def rightOp (r : ℝ) : Op := (upperOp (shearGp (-r))).comp (exchangeMap 6)
def leftOp (r : ℝ) : Op := (exchangeMap 6).comp (upperOp (shearGp r))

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
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T r : ℝ, 1 ≤ T → |r| ≤ T → ∀ F : CoefficientSpace 6,
      let D := C*(6*T)^12
      coefficientEuclideanNorm (rightOp r F) ≤ D * coefficientEuclideanNorm F ∧
      coefficientEuclideanNorm F ≤ D * coefficientEuclideanNorm (rightOp r F) := by
  obtain ⟨C,hC,hc⟩ := originalUpperCoefficient_polynomial_bound 6
  refine ⟨C,hC,?_⟩
  intro T r hT hr F D
  have ht : 0 ≤ T := by linarith
  have h (G : CoefficientSpace 6) (s : ℝ) (hs : |s| ≤ T) :
      coefficientEuclideanNorm (originalUpperCoefficientPullback G (shearGp s)) ≤
      D * coefficientEuclideanNorm G := by
    refine (hc T ht G _ (shear_bound hs)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
      (Real.sqrt_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have heq : originalUpperCoefficientPullback (rightOp r F) (shearGp r) =
      exchangeMap 6 F := by
    change originalUpperCoefficientPullback
      (originalUpperCoefficientPullback (exchangeMap 6 F) (shearGp (-r))) _ = _
    have hz : originalUpperAffineComp (shearGp (-r)) (shearGp r) = 0 := by
      funext i
      fin_cases i <;> simp [shearGp,originalUpperAffineComp]
    rw [originalUpperCoefficientPullback_comp,hz,SVChart.at_zero]
  have hu := h (exchangeMap 6 F) (-r) (by rwa [abs_neg])
  have hv := h (rightOp r F) r hr
  rw [heq,exchange_norm] at hv
  rw [exchange_norm] at hu
  exact ⟨hu,hv⟩

#print axioms left_det
#print axioms shear_bound
#print axioms right_norm
end PaperII.SYChart.Swap
end

/-! II1368–1405. Two-sided comparison of the complete sampled quadratic forms.
The common anchor acts on the input and is kept separate from right changes. -/
noncomputable section
open PaperII.SRChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.SYChart.Swap

open PaperI.OriginalSamplingComparisons

def transformed (r₀ r : ℝ) (g : Gp) : Op :=
  affineCoefficientMap 6 (fullShift r₀ g) (fullLinear r₀ r g)

theorem transformed_eq (r₀ r : ℝ) (g : Gp) :
    transformed r₀ r g = (rightOp r).comp ((upperOp g).comp (leftOp r₀)) :=
  LinearMap.ext (full_factor r₀ r g)

def energy {m : ℕ} (p : Fin m → Op) (F : CoefficientSpace 6) :=
    ∑ i, coefficientEuclideanNorm (p i F)^2

theorem single_column {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) :
    coordinateL2Norm (fun i => if i = j then (1:ℝ) else 0) = 1 := by
  simp [coordinateL2Norm,ite_pow]

theorem unit_column (j : Index) :
    coefficientEuclideanNorm (fun i => if i = j then 1 else 0 : CoefficientSpace 6) = 1 :=
  single_column j

theorem right_entries {r D : ℝ}
    (h : ∀ F, coefficientEuclideanNorm (rightOp r F) ≤ D * coefficientEuclideanNorm F)
    (i j : Index) : |LinearMap.toMatrix' (rightOp r) i j| ≤ D := by
  let v : CoefficientSpace 6 := fun a => if a = j then 1 else 0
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
end PaperII.SYChart.Swap
end

noncomputable section
open PaperII.SRChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.SYChart.Swap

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
      let D := C*(6*T)^12
      (∀ t i j, |LinearMap.toMatrix' (rightOp (r t)) i j| ≤ D) ∧
      ∀ F : CoefficientSpace 6,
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
end PaperII.SYChart.Swap
end


/-! Evaluation at a parameter commutes with polynomial coefficients over
continuous functions. This works also away from triangular matrices. -/
noncomputable section
open PaperII.SRChart
open PaperI PaperII.SAChart
open PaperII.SVChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.SYChart.Swap

theorem continuous_affine_entry {X : Type} [TopologicalSpace X]
    (L : X → Fin 3 → Fin 3 → ℝ) (b : X → Fin 3 → ℝ)
    (hL : ∀ i j, Continuous (fun x => L x i j))
    (hb : ∀ i, Continuous (fun x => b x i))
    {k : ℕ} (ν μ : MonomialIndex k) :
    Continuous (fun x => entry k (b x) (L x) ν μ) := by
  let u : Fin 3 → C(X,ℝ) := fun i => ⟨_,hb i⟩
  let v : Fin 3 → Fin 3 → C(X,ℝ) := fun i j => ⟨_,hL i j⟩
  let a : Fin 3 → MvPolynomial (Fin 3) C(X,ℝ) := fun i =>
    MvPolynomial.C (u i) + ∑ j, MvPolynomial.C (v i j) * MvPolynomial.X j
  let p := ∏ i : Fin 3, a i ^ (μ.val i).val
  let f := MvPolynomial.coeff (monomialExponent ν) p
  have hf (x : X) : f x = entry k (b x) (L x) ν μ := by
    let ev := (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom
    change ev (MvPolynomial.coeff _ p) = _
    rw [← MvPolynomial.coeff_map]
    simp only [p,a,entry,affineCoordinate,map_prod,map_pow,map_add,map_sum,map_mul,
      MvPolynomial.map_C,MvPolynomial.map_X]
    rfl
  exact (show (fun x => f x) = (fun x => entry k (b x) (L x) ν μ) from funext hf) ▸
    (show Continuous (fun x => f x) from f.continuous)

#print axioms continuous_affine_entry
end PaperII.SYChart.Swap
end

/-! II1368–1405. Unrestricted affine samples in the original monomial basis.
Keep all nine linear entries and all three translation entries. -/
noncomputable section
open PaperII.SRChart
open PaperI PaperII.SAChart
open PaperII.SVChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.SYChart.Swap



def fullMinor (m : Model) (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ) :
    Matrix (Fin 83) (Fin 83) ℝ :=
  fun i j => entry 6 (b (literalRows m i).1) (L (literalRows m i).1)
    (literalRows m i).2 (inputEquiv j)

def FullClose (m : Model) (ε : ℝ) (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ) :=
  (∀ t i j, |L t i j - sourceLinear (modelStates m t) i j| ≤ ε) ∧
  (∀ t i, |b t i - sourceShift (modelStates m t) i| ≤ ε)

theorem full_restrict (m : Model) (h : Fin m.m → Fin 6 → ℝ) :
    fullMinor m (fun t => sourceLinear (h t)) (fun t => sourceShift (h t)) =
      minorMatrix m h := by
  funext i j
  rfl

theorem full_center (hTable : PaperII.SRChart.CorrectTable) (m : Model) :
    |(fullMinor m (fun t => sourceLinear (modelStates m t))
      (fun t => sourceShift (modelStates m t))).det| = expected m := by
  rw [full_restrict]
  exact hTable m

#print axioms full_restrict
#print axioms full_center
end PaperII.SYChart.Swap
end

/-! The same selected rows work for every nearby full affine sample.
The radius controls the lower shear and diagonal entries as well. -/
noncomputable section
open PaperII.SRChart
open PaperI PaperII.SAChart
open PaperII.SVChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.SYChart.Swap

abbrev AffineData (m : Model) :=
  (Fin m.m → Fin 3 → Fin 3 → ℝ) × (Fin m.m → Fin 3 → ℝ)

def affineCenter (m : Model) : AffineData m :=
  (fun t => sourceLinear (modelStates m t),fun t => sourceShift (modelStates m t))

attribute [local irreducible] PaperII.SVChart.inputIndex inputEquiv literalRows modelStatesQ

theorem full_entries_continuous (m : Model) :
    Continuous (fun g : AffineData m => fullMinor m g.1 g.2) := by
  have h : Continuous (fun g : AffineData m => fullMinor m g.1 g.2) := by
    exact continuous_pi fun i => continuous_pi fun j =>
      continuous_affine_entry (fun g : AffineData m => g.1 (literalRows m i).1)
        (fun g => g.2 (literalRows m i).1) (by intros;fun_prop)
        (by intros;fun_prop) (literalRows m i).2 (inputEquiv j)
  exact h

theorem FullClose.norm {m : Model} {δ : ℝ} (hδ : 0 ≤ δ)
    {L : Fin m.m → Fin 3 → Fin 3 → ℝ} {b : Fin m.m → Fin 3 → ℝ}
    (h : FullClose m δ L b) : ‖(L,b)-affineCenter m‖ ≤ δ := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro t
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact h.1 t i j
  · apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro t
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact h.2 t i

private theorem abs_margin {n : ℕ} (m : Model)
    (M : (Fin m.m → Fin 3 → Fin 3 → ℝ) → (Fin m.m → Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hc : Continuous (fun g : AffineData m => M g.1 g.2))
    (h₀ : |(M (fun t => sourceLinear (modelStates m t))
      (fun t => sourceShift (modelStates m t))).det| = expected m) :
    ∃ k : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ L b, FullClose m (P^k)⁻¹ L b →
      expected m/2 ≤ |(M L b).det| := by
  let F := fun g : AffineData m => (M g.1 g.2).det
  have hF : Continuous F := (continuous_det_function n).comp hc
  have he : |F (affineCenter m)| = expected m := h₀
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (hF.continuousAt (x:=affineCenter m)) _ (half_pos (expected_pos m))
  obtain ⟨K,hK⟩ := exists_uniform_inverse_power δ hδ
  refine ⟨K,?_⟩
  intro P hP L b hw
  have hd := hK P hP
  rw [Real.rpow_neg (by linarith),Real.rpow_natCast] at hd
  have hdist : dist (L,b) (affineCenter m) < δ := by
    rw [dist_eq_norm]
    exact (hw.norm (by positivity)).trans_lt hd
  have hv := h hdist
  rw [Real.dist_eq] at hv
  have hr := abs_sub_abs_le_abs_sub (F (affineCenter m)) (F (L,b))
  rw [he,abs_sub_comm] at hr
  change expected m/2 ≤ |F (L,b)|
  linarith only [hv,hr]

attribute [local irreducible] fullMinor
theorem full_margins (hTable : PaperII.SRChart.CorrectTable) :
    ∃ k : Model → ℕ, ∀ (m : Model) (P : ℝ), 2 ≤ P →
      ∀ L b, FullClose m (P^(k m))⁻¹ L b →
        expected m/2 ≤ |(fullMinor m L b).det| := by
  exact Classical.axiomOfChoice fun m =>
    abs_margin m (fullMinor m) (full_entries_continuous m) (full_center hTable m)

#print axioms full_entries_continuous
#print axioms FullClose.norm
#print axioms abs_margin
#print axioms full_margins
end PaperII.SYChart.Swap
end

/-! Full affine conjugation preserves the row and column weights used
for the two explicit mixed and cubic model gains. -/
noncomputable section
open PaperII.SRChart
open PaperI PaperII.SAChart
open PaperII.SVChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.SYChart.Swap

attribute [local irreducible] PaperII.SVChart.inputIndex inputEquiv literalRows modelStatesQ


variable (m : Model) (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ)

theorem full_entries (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    fullMinor m (fun t => conjugateLinear s (L t)) (fun t => conjugateShift s (b t)) =
      fun i j => (rowWeight s (literalRows m i).2)⁻¹ *
        (rowWeight s (inputEquiv j) * fullMinor m L b i j) := by
  funext i j
  simp only [fullMinor,entry_conjugate s hs]
  ring

attribute [local irreducible] fullMinor
theorem full_diagonal (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    (fullMinor m (fun t => conjugateLinear s (L t)) (fun t => conjugateShift s (b t))).det =
      (∏ a : Fin 3, s a ^ ((126:ℤ) - (exponents m a : ℤ))) * (fullMinor m L b).det := by
  exact PaperII.SVChart.det_scale_of_entry_equality (fullMinor m L b)
    (fullMinor m (fun t => conjugateLinear s (L t)) (fun t => conjugateShift s (b t)))
    (fun i => (rowWeight s (literalRows m i).2)⁻¹)
    (fun j => rowWeight s (inputEquiv j))
    (∏ a : Fin 3, s a ^ ((126:ℤ) - (exponents m a : ℤ)))
    (full_entries m L b s hs) (minorMatrix_weight_factor m s hs)

theorem weight_character {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (∏ a : Fin 3, (![x,y,z] : Fin 3 → ℝ) a ^ ((126:ℤ) - (exponents m a : ℤ))) =
      m.factor x y z := by
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  have hq (i : Fin 3) :
      (![x,y,z] : Fin 3 → ℝ) i ^ ((126:ℤ) - (exponents m i : ℤ)) =
        (![x,y,z] : Fin 3 → ℝ) i ^ (126:ℕ) / (![x,y,z] : Fin 3 → ℝ) i ^ exponents m i :=
    zpow_natCast_sub_natCast₀ (hs i) 126 (exponents m i)
  simp only [hq,Fin.prod_univ_three,div_mul_div_comm]
  rfl

#print axioms full_entries
#print axioms full_diagonal
#print axioms weight_character
end PaperII.SYChart.Swap
end

noncomputable section
open PaperII.SRChart
open PaperI PaperII.SAChart
open PaperII.SVChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.SYChart.Swap

theorem conjugate_back (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0)
    (L : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → ℝ) :
    conjugateLinear s (conjugateLinear (fun i => (s i)⁻¹) L) = L ∧
      conjugateShift s (conjugateShift (fun i => (s i)⁻¹) b) = b := by
  constructor
  · ext i j
    simp only [conjugateLinear,Matrix.mul_diagonal,Matrix.diagonal_mul,inv_inv]
    field_simp [hs]
  · ext i
    simp only [conjugateShift,Matrix.mulVec_diagonal]
    field_simp [hs]

private theorem undo_diagonal (m : Model)
    (F : (Fin m.m → Fin 3 → Fin 3 → ℝ) → (Fin m.m → Fin 3 → ℝ) → ℝ)
    (hf : ∀ (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ) (s : Fin 3 → ℝ), (∀ i, s i ≠ 0) →
      F (fun t => conjugateLinear s (L t)) (fun t => conjugateShift s (b t)) =
        (∏ a : Fin 3, s a ^ ((126:ℤ) - (exponents m a : ℤ))) * F L b)
    (L : Fin m.m → Fin 3 → Fin 3 → ℝ)
    (b : Fin m.m → Fin 3 → ℝ) {x y z : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    F L b = m.factor x y z *
      F (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
        (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) := by
  let s : Fin 3 → ℝ := ![x,y,z]
  have hs : ∀ i, s i ≠ 0 := by
    intro i
    fin_cases i <;> simp [s,hx,hy,hz]
  have hi : (![x⁻¹,y⁻¹,z⁻¹] : Fin 3 → ℝ) = fun i => (s i)⁻¹ := by
    ext i
    fin_cases i <;> rfl
  have h := hf (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
    (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) ![x,y,z] hs
  rw [weight_character m hx hy hz] at h
  have hl (t : Fin m.m) : conjugateLinear ![x,y,z] (conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t)) = L t :=
    by rw [hi]; exact (conjugate_back s hs (L t) (b t)).1
  have hb (t : Fin m.m) : conjugateShift ![x,y,z] (conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) = b t :=
    by rw [hi]; exact (conjugate_back s hs (L t) (b t)).2
  rw [funext hl,funext hb] at h
  exact h

attribute [local irreducible] fullMinor
theorem full_minor_factor (m : Model) (L : Fin m.m → Fin 3 → Fin 3 → ℝ)
    (b : Fin m.m → Fin 3 → ℝ) {x y z : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (fullMinor m L b).det = m.factor x y z *
      (fullMinor m (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
        (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t))).det := by
  exact undo_diagonal m (fun a c => (fullMinor m a c).det) (full_diagonal m) L b hx hy hz

private theorem lower_gain {m : Model} {a b g Δ : ℝ} (he : a = g*b)
    (hb : expected m/2 ≤ |b|) (hg : Δ*2^150 ≤ |g|) : Δ ≤ |a| := by
  have h := (half_model m).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [he,abs_mul]
  rcases le_total 0 Δ with hd|hd
  · exact (le_mul_of_one_le_right hd h).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hg (abs_nonneg _))
  exact hd.trans (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem full_sampling (hTable : PaperII.SRChart.CorrectTable) :
    ∃ k : Model → ℕ, ∀ (m : Model) (P : ℝ), 2 ≤ P →
    ∀ (H U V W B x y z Δ : ℝ), 0 < H → 0 < U → 0 < V → 0 < W → 1 ≤ B →
    AxisBounds B (m.first H U W) x → AxisBounds B (m.middle H U W) y →
    AxisBounds B (m.third H V W) z → Δ*2^150*B^700 ≤ m.gain H U V W →
    ∀ (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ),
    FullClose m (P^(k m))⁻¹ (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
      (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) → Δ ≤ |(fullMinor m L b).det| := by
  obtain ⟨k,hk⟩ := full_margins hTable
  refine ⟨k,?_⟩
  intro m P hP H U V W B x y z Δ hH hU hV hW hB hx hy hz hd L b hw
  obtain ⟨hx',hy',hz',hg⟩ := signed_threshold m hH hU hV hW hB hx hy hz hd
  exact lower_gain (full_minor_factor m L b hx' hy' hz') (hk m P hP _ _ hw) hg

#print axioms conjugate_back
#print axioms undo_diagonal
#print axioms full_minor_factor
#print axioms lower_gain
#print axioms full_sampling
end PaperII.SYChart.Swap
end

noncomputable section
open PaperII.SRChart
open PaperI PaperII.SAChart
open PaperII.SVChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.SYChart.Swap

attribute [local irreducible] fullMinor

theorem uniform_sampling (hTable : PaperII.SRChart.CorrectTable) :
    ∃ k : ℕ, ∀ (m : Model) (P : ℝ), 2 ≤ P →
    ∀ (H U V W B x y z Δ : ℝ), 0 < H → 0 < U → 0 < V → 0 < W → 1 ≤ B →
    AxisBounds B (m.first H U W) x → AxisBounds B (m.middle H U W) y →
    AxisBounds B (m.third H V W) z → Δ*2^150*B^700 ≤ m.gain H U V W →
    ∀ (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ),
    FullClose m (P^k)⁻¹ (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
      (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) → Δ ≤ |(fullMinor m L b).det| := by
  obtain ⟨k,hk⟩ := full_sampling hTable
  refine ⟨Finset.univ.sup k,?_⟩
  intro m P hP H U V W B x y z Δ hH hU hV hW hB hx hy hz hd L b hw
  have hi : (P^(Finset.univ.sup k))⁻¹ ≤ (P^(k m))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (Finset.le_sup (Finset.mem_univ m)))
  exact hk m P hP H U V W B x y z Δ hH hU hV hW hB hx hy hz hd L b
    ⟨fun i j l => (hw.1 i j l).trans hi,fun i j => (hw.2 i j).trans hi⟩

#print axioms uniform_sampling
end PaperII.SYChart.Swap
end


noncomputable section
open PaperII.SRChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.SYChart.Swap

open PaperI.OriginalSamplingComparisons
open PaperII.SAChart
open PaperII.SVChart (inputEquiv)
attribute [local irreducible] inputEquiv literalRows modelStatesQ

def swappedMinor (m : Model) (g : Fin m.m → Gp) (r₀ : ℝ) (r : Fin m.m → ℝ) :=
  fullMinor m (fun t => fullLinear r₀ (r t) (g t)) (fun t => fullShift r₀ (g t))

theorem det_identity (m : Model) (g : Fin m.m → Gp) (r₀ : ℝ) (r : Fin m.m → ℝ) :
    LinearMap.det (takeRows (fun t => transformed r₀ (r t) (g t)) (selected m)) =
      (swappedMinor m g r₀ r).det := by
  rw [← LinearMap.det_toMatrix', ← Matrix.det_submatrix_equiv_self inputEquiv]
  apply congrArg Matrix.det
  funext i j
  rw [Matrix.submatrix_apply,LinearMap.toMatrix'_apply]
  change transformed r₀ (r (selected m (inputEquiv i)).1)
    (g (selected m (inputEquiv i)).1) (fun k => if k = inputEquiv j then (1:ℝ) else 0)
    (selected m (inputEquiv i)).2 = SamplingScaling.entry 6 _ _ _ _
  have hsel : selected m (inputEquiv i) = literalRows m i := by
    unfold selected
    rw [Equiv.symm_apply_apply]
  rw [hsel,SamplingScaling.entry_eq_coefficientMap]
  have hsingle : (fun k => if k = inputEquiv j then (1:ℝ) else 0) =
      Pi.single (inputEquiv j) 1 := by
    funext k
    simp only [Pi.single_apply]
  rw [hsingle]
  rfl

#print axioms det_identity
end PaperII.SYChart.Swap
end

/-! II1368–1405. Extract a minor of the original sample map after the two-sided
comparison. This form of the conclusion is suitable for the original nets. -/
noncomputable section
open PaperII.SRChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.SYChart.Swap

open PaperI.OriginalSamplingComparisons
open PaperII.SAChart
open PaperII.SVChart (inputEquiv)
attribute [local irreducible] inputEquiv literalRows modelStatesQ

theorem polynomial_loss (C : ℝ) :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ B : ℝ, d ≤ B → loss Index (C*(6*B)^12) ≤ B^997 := by
  have hc : Fintype.card Index = 83 := (Fintype.card_congr inputEquiv).symm.trans (Fintype.card_fin _)
  let t := (Fintype.card (Index → Index) : ℝ)*(C*6^12)^83
  refine ⟨max 1 t,le_max_left _ _,?_⟩
  intro B hB
  have h := (le_max_right _ _).trans hB
  calc
    _ = t*B^996 := by
      unfold loss
      rw [hc,mul_pow (6:ℝ),← mul_assoc C,mul_pow,← pow_mul,← mul_assoc]
    _ ≤ B*B^996 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_comm,← pow_succ]

attribute [local irreducible] loss
theorem transported :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ (m : Model) (g : Fin m.m → Gp) (r₀ : ℝ) (r : Fin m.m → ℝ)
    {B Δ : ℝ}, d ≤ B → (∀ i, |r i| ≤ B) →
      Δ * B^997 ≤ |(swappedMinor m g r₀ r).det| →
      ∃ s, Δ ≤ |LinearMap.det (sampleMinor 6 m.m g s)| := by
  obtain ⟨C,_,h⟩ := right_comparison
  obtain ⟨d,hd,hD⟩ := polynomial_loss C
  refine ⟨d,hd,?_⟩
  intro m g r₀ r B Δ hB hr hΔ
  obtain ⟨s,hs⟩ := factor_minor g _ (fun i => rightOp (r i)) (selected m)
    (left_det r₀) (h (fun i => (upperOp (g i)).comp (leftOp r₀)) r B (hd.trans hB) hr).1
  have heq : (fun t => (rightOp (r t)).comp ((upperOp (g t)).comp (leftOp r₀))) =
      fun t => transformed r₀ (r t) (g t) := funext fun t => (transformed_eq _ _ _).symm
  rw [heq,det_identity] at hs
  refine ⟨s,le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans_le (hd.trans hB)) 997)⟩
  exact (hΔ.trans hs).trans ((mul_le_mul_of_nonneg_right (hD B hB) (abs_nonneg _)).trans_eq (mul_comm _ _))

#print axioms polynomial_loss
#print axioms transported
end PaperII.SYChart.Swap
end
