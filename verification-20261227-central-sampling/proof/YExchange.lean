import YSField

/-! Swapping the first two physical coordinates induces an involution
on the nonconstant monomial rows in every degree. -/
noncomputable section
open PaperI PaperI.OriginalNets
open scoped Classical
namespace PaperII.YChart.Swap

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

end PaperII.YChart.Swap
