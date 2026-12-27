import RQYSSlope
import RQScale
import RQMinor
import VSection

/-! Swapping the first two physical coordinates induces an involution
on the nonconstant monomial rows in every degree. -/
noncomputable section
open PaperI PaperI.OriginalNets
open scoped Classical
namespace PaperII.RYChart.Swap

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

end PaperII.RYChart.Swap
end

/-! I1631–1635. The full interchange as an affine pullback on the
nonconstant coefficient space. The last shear acts on the output
and its parameter has the opposite sign. -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open scoped Classical
namespace PaperII.RYChart.Swap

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

end PaperII.RYChart.Swap
end

/-! II1228–1273. Expand complete right changes multilinearly, retaining all
input columns. In each of the original blocks a row may now be chosen
independently, at a cost depending only on dimension and the right bound. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.RYChart.Swap


attribute [local irreducible] loss
abbrev Index := MonomialIndex 5
abbrev Op := CoefficientSpace 5 →ₗ[ℝ] CoefficientSpace 5
def upperOp (p : Gp) : Op :=
  affineCoefficientMap 5 ![p 2,p 4,p 5] (originalUpperLinearMatrix p)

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
        loss Index B * |LinearMap.det (sampleMinor 5 m h s)| :=

  general_minor (fun i => upperOp (h i)) L R r hL hR

#print axioms general_minor
#print axioms factor_minor
end PaperII.RYChart.Swap
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.RYChart.Swap



def rightOp (r : ℝ) : Op := (upperOp (shearGp (-r))).comp (exchangeMap 5)
def leftOp (r : ℝ) : Op := (exchangeMap 5).comp (upperOp (shearGp r))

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
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T r : ℝ, 1 ≤ T → |r| ≤ T → ∀ F : CoefficientSpace 5,
      let D := C*(6*T)^10
      coefficientEuclideanNorm (rightOp r F) ≤ D * coefficientEuclideanNorm F ∧
      coefficientEuclideanNorm F ≤ D * coefficientEuclideanNorm (rightOp r F) := by
  obtain ⟨C,hC,hc⟩ := originalUpperCoefficient_polynomial_bound 5
  refine ⟨C,hC,?_⟩
  intro T r hT hr F D
  have ht : 0 ≤ T := by linarith
  have h (G : CoefficientSpace 5) (s : ℝ) (hs : |s| ≤ T) :
      coefficientEuclideanNorm (originalUpperCoefficientPullback G (shearGp s)) ≤
      D * coefficientEuclideanNorm G := by
    refine (hc T ht G _ (shear_bound hs)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
      (Real.sqrt_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have heq : originalUpperCoefficientPullback (rightOp r F) (shearGp r) =
      exchangeMap 5 F := by
    change originalUpperCoefficientPullback
      (originalUpperCoefficientPullback (exchangeMap 5 F) (shearGp (-r))) _ = _
    have hz : originalUpperAffineComp (shearGp (-r)) (shearGp r) = 0 := by
      funext i
      fin_cases i <;> simp [shearGp,originalUpperAffineComp]
    rw [originalUpperCoefficientPullback_comp,hz,VChart.at_zero]
  have hu := h (exchangeMap 5 F) (-r) (by rwa [abs_neg])
  have hv := h (rightOp r F) r hr
  rw [heq,exchange_norm] at hv
  rw [exchange_norm] at hu
  exact ⟨hu,hv⟩

#print axioms left_det
#print axioms shear_bound
#print axioms right_norm
end PaperII.RYChart.Swap
end

/-! II1228–1273. Two-sided comparison of the complete sampled quadratic forms.
The common anchor acts on the input and is kept separate from right changes. -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.RYChart.Swap

open PaperI.OriginalSamplingComparisons

def transformed (r₀ r : ℝ) (g : Gp) : Op :=
  affineCoefficientMap 5 (fullShift r₀ g) (fullLinear r₀ r g)

theorem transformed_eq (r₀ r : ℝ) (g : Gp) :
    transformed r₀ r g = (rightOp r).comp ((upperOp g).comp (leftOp r₀)) :=
  LinearMap.ext (full_factor r₀ r g)

def energy {m : ℕ} (p : Fin m → Op) (F : CoefficientSpace 5) :=
    ∑ i, coefficientEuclideanNorm (p i F)^2

theorem single_column {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) :
    coordinateL2Norm (fun i => if i = j then (1:ℝ) else 0) = 1 := by
  simp [coordinateL2Norm,ite_pow]

theorem unit_column (j : Index) :
    coefficientEuclideanNorm (fun i => if i = j then 1 else 0 : CoefficientSpace 5) = 1 :=
  single_column j

theorem right_entries {r D : ℝ}
    (h : ∀ F, coefficientEuclideanNorm (rightOp r F) ≤ D * coefficientEuclideanNorm F)
    (i j : Index) : |LinearMap.toMatrix' (rightOp r) i j| ≤ D := by
  let v : CoefficientSpace 5 := fun a => if a = j then 1 else 0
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
end PaperII.RYChart.Swap
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.RYChart.Swap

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
      let D := C*(6*T)^10
      (∀ t i j, |LinearMap.toMatrix' (rightOp (r t)) i j| ≤ D) ∧
      ∀ F : CoefficientSpace 5,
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
end PaperII.RYChart.Swap
end
