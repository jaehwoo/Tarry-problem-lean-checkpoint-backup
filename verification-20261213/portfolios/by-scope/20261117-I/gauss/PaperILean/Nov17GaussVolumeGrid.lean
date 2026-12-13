import PaperILean.GaussAtlasPublished
import PaperILean.Nov17GaussLongJetLocality

/-! The literal ordinary chart uses a finite catalogue of only the first k
longitudinal Taylor coefficients. Higher coefficients are set to zero. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Set MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open NormalFiltrationComplete (Orders)
open scoped Topology BigOperators

def restrictLongitudinal {r N : ℕ} (h : r≤N) (a : Fin N → ℤ) : Fin r → ℤ :=
  fun j => a ⟨j.val,j.isLt.trans_le h⟩

def padLongitudinal {r N : ℕ} (a : Fin r → ℝ) (j : Fin N) : ℝ :=
  if h : j.val<r then a ⟨j.val,h⟩ else 0

theorem restrictLongitudinal_mem {r N : ℕ} (h : r≤N) {Q L W c : ℝ}
    {a : Fin N → ℤ} (ha : a∈stripCenterlineCatalogue N Q L W c) :
    restrictLongitudinal h a∈stripCenterlineCatalogue r Q L W c := by
  simp only [stripCenterlineCatalogue, roundedBox, Fintype.mem_piFinset] at ha ⊢
  intro j
  exact ha ⟨j.val,j.isLt.trans_le h⟩

theorem padLongitudinal_round_of_lt {r N : ℕ} (h : r≤N) (L W c : ℝ)
    (a : Fin N → ℤ) (j : Fin N) (hj : j.val<r) :
    padLongitudinal (roundedBoxPoint (stripCenterlineMesh r L W c)
      (restrictLongitudinal h a)) j = roundedBoxPoint (stripCenterlineMesh N L W c) a j := by
  simp only [padLongitudinal,dif_pos hj,roundedBoxPoint,restrictLongitudinal,stripCenterlineMesh]

def finiteGaussPrefixCatalogue (r N : ℕ) (hN : 1≤N) (Q L W c B ε : ℝ) : Finset (GaussData N) := by
  classical
  exact ((Finset.univ : Finset (Fin 4)).product
    ((stripCenterlineCatalogue r Q L W c).product (stripReferenceCatalogue B ε))).image
      (fun z => finiteGaussStripData N hN z.1
        (padLongitudinal (roundedBoxPoint (stripCenterlineMesh r L W c) z.2.1))
        (roundedBoxPoint (fun _ => ε) z.2.2))

theorem finiteGaussPrefixCatalogue_card (r N : ℕ) (hN : 1≤N) (Q L W c B ε : ℝ)
    (hQ : 0≤Q) (hL : 0<L) (hW : 0<W) (hc : 0<c) (hB : 0≤B) (hε : 0<ε) :
    ((finiteGaussPrefixCatalogue r N hN Q L W c B ε).card : ℝ) ≤
      4*(2*Q*L/(c*W)+3)^r*(2*B/ε+3)^4 := by
  classical
  have hCard : ((finiteGaussPrefixCatalogue r N hN Q L W c B ε).card : ℝ) ≤
      4*((stripCenterlineCatalogue r Q L W c).card : ℝ)*((stripReferenceCatalogue B ε).card : ℝ) := by
    calc
      _ ≤ (((Finset.univ : Finset (Fin 4)).product
          ((stripCenterlineCatalogue r Q L W c).product (stripReferenceCatalogue B ε))).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      _ = _ := by simp [mul_assoc]
  refine hCard.trans (mul_le_mul ?_ (stripReferenceCatalogue_card B ε hB hε) (by positivity) (by positivity))
  exact mul_le_mul_of_nonneg_left (stripCenterlineCatalogue_card r Q L W c hQ hL hW hc) (by norm_num)

private def stripSeedPolynomial (N : ℕ) (hN : 1≤N) (dir : Fin 4)
    (a : Fin N → ℝ) (v : Fin 2) : MvPolynomial (Fin 2) ℝ :=
  (if v=planarDirectionI dir then C (planarDirectionSign dir)*X (0 : Fin 2)
    else C (a ⟨0,by omega⟩)*X (0 : Fin 2)+X 1) +
    ∑ j : Fin N, if 1≤j.val ∧ v=planarDirectionK dir then C (a j)*X (0 : Fin 2)^(j.val+1) else 0

private theorem stripSeedPolynomial_eval (k N : ℕ) (hN : 1≤N) (dir : Fin 4)
    (a : Fin N → ℝ) (R : GaussDirectionIndex → ℝ) (u : Tangent) :
    (fun v => eval u (stripSeedPolynomial N hN dir a v)) =
      fixedGaussSeed k N (finiteGaussStripData N hN dir a R) u := by
  funext v
  rw [finiteGaussStripData_seed,stripFirstLinear_apply]
  simp only [stripSeedPolynomial,map_add,map_sum]
  congr 1
  · split_ifs
    · simp
    · simp
      left
      rfl
  · apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp

private theorem stripSeedPolynomial_prefix {r N : ℕ} (hr : 1≤r) (hN : 1≤N)
    (dir : Fin 4) (a b : Fin N → ℝ) (h : ∀ j : Fin N, j.val<r → a j=b j) (v : Fin 2) :
    X (0 : Fin 2)^(r+1) ∣ stripSeedPolynomial N hN dir a v - stripSeedPolynomial N hN dir b v := by
  have h0 : a ⟨0,by omega⟩ = b ⟨0,by omega⟩ := h _ (by simpa using hr)
  have hLinear : (if v=planarDirectionI dir then C (planarDirectionSign dir)*X (0 : Fin 2)
        else C (a ⟨0,by omega⟩)*X 0+X (1 : Fin 2)) =
      (if v=planarDirectionI dir then C (planarDirectionSign dir)*X (0 : Fin 2)
        else C (b ⟨0,by omega⟩)*X 0+X (1 : Fin 2)) := by rw [h0]
  unfold stripSeedPolynomial
  rw [hLinear,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  by_cases hj : j.val < r
  · simp [h j hj]
  · split_ifs with hdir
    · rw [← sub_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    · simp

theorem gridSeedPrefix_equiv_on_coefficient_germ {k m : ℕ} (hk : 1≤k) (dir : Fin 4)
    (a b : Fin (2*k) → ℝ) (R : GaussDirectionIndex → ℝ)
    (h : ∀ j : Fin (2*k), j.val<k → a j=b j) (F : NonconstantCoefficients k)
    (hY0 : selectedGaussInverse k (m-1) (zeroInsert (zeroIndex k) F,0)=0)
    (hY : ContDiffAt ℝ (2*k : ℕ) (selectedGaussInverse k (m-1)) (zeroInsert (zeroIndex k) F,0))
    (hC : ContDiffAt ℝ (2*k : ℕ) (selectedPhysicalGraph k (m-1)) (zeroInsert (zeroIndex k) F,0)) :
    actualGaussOutput k m false (finiteGaussStripData (2*k) (by omega) dir a R) =ᶠ[𝓝 F]
      actualGaussOutput k m false (finiteGaussStripData (2*k) (by omega) dir b R) := by
  let p := stripSeedPolynomial (2*k) (by omega) dir a
  let q := stripSeedPolynomial (2*k) (by omega) dir b
  let A := finiteGaussStripData (2*k) (by omega) dir a R
  let B := finiteGaussStripData (2*k) (by omega) dir b R
  have hp (u : Tangent) : (fun v => eval u (p v)) = fixedGaussSeed k (2*k) A u :=
    stripSeedPolynomial_eval _ _ _ _ _ _ _
  have hq (u : Tangent) : (fun v => eval u (q v)) = fixedGaussSeed k (2*k) B u :=
    stripSeedPolynomial_eval _ _ _ _ _ _ _
  have hp0 : (fun v => eval 0 (p v)) = 0 := by
    rw [hp]
    exact finiteGaussStripData_seed_centered _ _ _ _ _ _
  have hq0 : (fun v => eval 0 (q v)) = 0 := by
    rw [hq]
    exact finiteGaussStripData_seed_centered _ _ _ _ _ _
  have he := fullGaussAtlas_grid_longitudinal_prefix (m := m) (selectedPhysicalGraph k (m-1))
    (selectedGaussInverse k (m-1)) p q (fixedGaussReference (2*k) A) (zeroInsert (zeroIndex k) F)
    hp0 hq0 (stripSeedPolynomial_prefix hk (by omega) dir a b h) hY0 hY hC
  have hT : Tendsto (zeroInsert (zeroIndex k)) (𝓝 F) (𝓝 (zeroInsert (zeroIndex k) F)) := by
    have hI : (zeroInsert (zeroIndex k) : NonconstantCoefficients k → FullCoefficients k) =
        (zeroInsertContinuous k : NonconstantCoefficients k → FullCoefficients k) := by
      funext x
      exact (zeroInsertContinuous_apply k x).symm
    rw [hI]
    exact (zeroInsertContinuous k).continuous.continuousAt
  have hR : fixedGaussReference (2*k) A = fixedGaussReference (2*k) B := rfl
  filter_upwards [hT.eventually he] with J hJ
  funext row
  change fullGaussAtlas k m false (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
      (fixedGaussSeed k (2*k) A) (fixedGaussReference (2*k) A) (zeroInsert (zeroIndex k) J) row.val =
    fullGaussAtlas k m false (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))
      (fixedGaussSeed k (2*k) B) (fixedGaussReference (2*k) B) (zeroInsert (zeroIndex k) J) row.val
  rw [← hR,← funext hp,← funext hq]
  exact congrFun hJ row.val

theorem gridSeedPrefix_preserves_sliceJacobian {k m : ℕ} (n : Orders k)
    (hn : 1≤n.val) (hdeg : n.val+2≤k) (hg : 2≤k-2*n.val)
    (F : NonconstantCoefficients k) (R : Tangent ≃L[ℝ] Tangent)
    (d e : GaussData (2*k)) (w : Bool)
    (hSlice : zeroInsert (zeroIndex k) F ∈ physicalGaussSlice k n.val)
    (hD : DifferentiableAt ℝ (actualGaussOutput k m w d) F)
    (he : actualGaussOutput k m w d =ᶠ[𝓝 F] actualGaussOutput k m w e) :
    actualGaussSliceJacobian (m := m) n hn hdeg hg w F d R =
      actualGaussSliceJacobian (m := m) n hn hdeg hg w F e R := by
  have hD' := hD.congr_of_eventuallyEq he.symm
  rw [actualGaussSliceJacobian_eq_submatrix n hn hdeg hg w F d R hSlice hD,
    actualGaussSliceJacobian_eq_submatrix n hn hdeg hg w F e R hSlice hD']
  apply congrArg (embeddedSliceMatrix _ _)
  have hre : actualRestoredGaussOutput (m := m) n (by omega) hg w d R =ᶠ[𝓝 F]
      actualRestoredGaussOutput (m := m) n (by omega) hg w e R := by
    filter_upwards [he] with u hu
    unfold actualRestoredGaussOutput
    simp only [Function.comp_apply,hu]
  ext i j
  simp only [actualRestoredGaussJacobian,hre.fderiv_eq]

theorem gridPrefix_of_rounded_data {k m : ℕ} (hk : 1≤k) (dir : Fin 4)
    (Q L W c B ε : ℝ) (a : Fin (2*k) → ℤ) (b : GaussDirectionIndex → ℤ)
    (ha : a∈stripCenterlineCatalogue (2*k) Q L W c) (hb : b∈stripReferenceCatalogue B ε)
    (F : NonconstantCoefficients k)
    (hY0 : selectedGaussInverse k (m-1) (zeroInsert (zeroIndex k) F,0)=0)
    (hY : ContDiffAt ℝ (2*k : ℕ) (selectedGaussInverse k (m-1)) (zeroInsert (zeroIndex k) F,0))
    (hC : ContDiffAt ℝ (2*k : ℕ) (selectedPhysicalGraph k (m-1)) (zeroInsert (zeroIndex k) F,0)) :
    let d := finiteGaussStripData (2*k) (by omega) dir
      (roundedBoxPoint (stripCenterlineMesh (2*k) L W c) a) (roundedBoxPoint (fun _ => ε) b)
    ∃ e∈finiteGaussPrefixCatalogue k (2*k) (by omega) Q L W c B ε,
      fixedGaussReference (2*k) e = fixedGaussReference (2*k) d ∧
      actualGaussOutput k m false d =ᶠ[𝓝 F] actualGaussOutput k m false e := by
  classical
  intro d
  let a' := restrictLongitudinal (by omega : k≤2*k) a
  let e := finiteGaussStripData (2*k) (by omega) dir
    (padLongitudinal (roundedBoxPoint (stripCenterlineMesh k L W c) a'))
    (roundedBoxPoint (fun _ => ε) b)
  refine ⟨e,?_,rfl,?_⟩
  · unfold finiteGaussPrefixCatalogue
    exact Finset.mem_image.mpr ⟨(dir,a',b),Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨(show a'∈stripCenterlineCatalogue k Q L W c from
        restrictLongitudinal_mem (r:=k) (N:=2*k) (by omega) ha),hb⟩⟩,rfl⟩
  · apply gridSeedPrefix_equiv_on_coefficient_germ hk dir _ _ _ _ F hY0 hY hC
    intro j hj
    exact (padLongitudinal_round_of_lt (by omega : k≤2*k) L W c a j hj).symm

theorem finiteGaussPrefixCatalogue_centered {r N k : ℕ} {hN : 1≤N} {Q L W c B ε : ℝ}
    {d : GaussData N} (hd : d∈finiteGaussPrefixCatalogue r N hN Q L W c B ε) :
    fixedGaussSeed k N d 0 = 0 := by
  classical
  unfold finiteGaussPrefixCatalogue at hd
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hd
  exact finiteGaussStripData_seed_centered _ _ _ _ _ _

theorem finiteGaussStripCatalogue_centered {N k : ℕ} {hN : 1≤N} {Q L W c B ε : ℝ}
    {d : GaussData N} (hd : d∈finiteGaussStripCatalogue N hN Q L W c B ε) :
    fixedGaussSeed k N d 0 = 0 := by
  classical
  unfold finiteGaussStripCatalogue at hd
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hd
  exact finiteGaussStripData_seed_centered _ _ _ _ _ _

private theorem gaussCatalogue_count_polynomial_base {P Q B L W : ℝ} (b A : ℕ)
    (hP : 2≤P) (hQ : 0≤Q) (hB : 0≤B) (hQP : Q≤P^b) (hBP : B≤P^b)
    (hW : 1≤W) (hWL : W≤L) :
    let ε := (P^A)⁻¹
    let c := ε/2
    2*Q*L/(c*W)+3 ≤ P^(b+A+3)*(L/W) ∧ 2*B/ε+3 ≤ P^(b+A+3) := by
  intro ε c
  have hp : 0<P := by linarith
  have hPa : 0<P^A := by positivity
  have hPba : 1≤P^(b+A) := one_le_pow₀ (by linarith)
  have hw : 0<W := by linarith
  have hK : 1≤L/W := (one_le_div hw).2 hWL
  have hPow : 8≤P^3 := by
    exact (show (8:ℝ)=(2:ℝ)^3 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) hP 3)
  have hcalc : 2*Q*L/(c*W)=4*(Q*P^A)*(L/W) := by
    dsimp [c,ε]
    field_simp [hPa.ne',hw.ne']
    ring
  have hPQ : Q*P^A≤P^(b+A) := by rw [pow_add]; gcongr
  have hPB : B*P^A≤P^(b+A) := by rw [pow_add]; gcongr
  constructor
  · rw [hcalc,pow_add P (b+A) 3]
    have hK' : 0≤L/W := by linarith
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPQ (by norm_num : (0:ℝ)≤4)) hK'
    have h8 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPow (by linarith : 0≤P^(b+A))) hK'
    have hprod : 1≤P^(b+A)*(L/W) := one_le_mul_of_one_le_of_one_le hPba hK
    nlinarith
  · rw [show 2*B/ε=2*(B*P^A) by dsimp [ε]; rw [div_inv_eq_mul]; ring,
      pow_add P (b+A) 3]
    have h8 := mul_le_mul_of_nonneg_left hPow (by linarith : 0≤P^(b+A))
    linarith

private theorem gaussCatalogue_count_multiply (r A b : ℕ) {P L W X Y : ℝ}
    (hP : 2≤P) (hX : 0≤X) (hY : 0≤Y) (hK : 0≤L/W)
    (hXL : X≤P^(b+A+3)*(L/W)) (hYL : Y≤P^(b+A+3)) :
    4*X^r*Y^4 ≤ P^(2+(b+A+3)*(r+4))*(L/W)^r := by
  have hP2 : 4≤P^2 :=
    (show (4:ℝ)=(2:ℝ)^2 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) hP 2)
  calc
    _ ≤ P^2*(P^(b+A+3)*(L/W))^r*(P^(b+A+3))^4 := by gcongr
    _ = _ := by
      rw [mul_pow, ← pow_mul P (b+A+3) r, ← pow_mul P (b+A+3) 4,
        Nat.mul_add, pow_add P 2, pow_add P ((b+A+3)*r) ((b+A+3)*4)]
      ring

theorem finiteGaussPrefixCatalogue_count_power (r N : ℕ) (hN : 1≤N) (b A : ℕ)
    {P Q B L W : ℝ} (hP : 2≤P) (hQ : 0≤Q) (hB : 0≤B) (hQP : Q≤P^b) (hBP : B≤P^b)
    (hW : 1≤W) (hWL : W≤L) :
    let ε := (P^A)⁻¹
    let c := ε/2
    ((finiteGaussPrefixCatalogue r N hN Q L W c B ε).card : ℝ) ≤
      P^(2+(b+A+3)*(r+4))*(L/W)^r := by
  intro ε c
  have hL : 0<L := (by linarith : 0<W).trans_le hWL
  have hε : 0<ε := by dsimp [ε]; positivity
  have hc : 0<c := half_pos hε
  obtain ⟨hX,hY⟩ := gaussCatalogue_count_polynomial_base b A hP hQ hB hQP hBP hW hWL
  exact (finiteGaussPrefixCatalogue_card r N hN Q L W c B ε hQ hL (by linarith) hc hB hε).trans
    (gaussCatalogue_count_multiply r A b hP (by positivity) (by positivity) (by positivity) hX hY)

theorem finiteGaussStripCatalogue_count_power (N : ℕ) (hN : 1≤N) (b A : ℕ)
    {P Q B L W : ℝ} (hP : 2≤P) (hQ : 0≤Q) (hB : 0≤B) (hQP : Q≤P^b) (hBP : B≤P^b)
    (hW : 1≤W) (hWL : W≤L) :
    let ε := (P^A)⁻¹
    let c := ε/2
    ((finiteGaussStripCatalogue N hN Q L W c B ε).card : ℝ) ≤
      P^(2+(b+A+3)*(N+4))*(L/W)^N := by
  intro ε c
  have hL : 0<L := (by linarith : 0<W).trans_le hWL
  have hε : 0<ε := by dsimp [ε]; positivity
  have hc : 0<c := half_pos hε
  obtain ⟨hX,hY⟩ := gaussCatalogue_count_polynomial_base b A hP hQ hB hQP hBP hW hWL
  exact (finiteGaussStripCatalogue_card N hN Q L W c B ε hQ hL (by linarith) hc hB hε).trans
    (gaussCatalogue_count_multiply N A b hP (by positivity) (by positivity) (by positivity) hX hY)

end PaperI.GaussAtlas
