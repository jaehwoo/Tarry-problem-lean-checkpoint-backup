import PaperILean.Nov18SurfaceScaleTransfer

noncomputable section
namespace PaperI.SurfaceAssembly

open MeasureTheory Set WideRibbon SurfaceExponentMargins
open scoped ENNReal BigOperators

private theorem wide_exponents {k m : ℕ} (hk : 10≤k) (hm : 2≤m) (hmk : 2*m≤k) :
    transverseExponent k m=wideA k m ∧ longitudinalExponent k m=wideB k m := by
  let D := derivativeDegree k m
  have hd : 7≤D := derivativeDegree_at_least_seven hk hm (by omega)
  have idD : degree k m=D := rfl
  obtain ⟨ha,hb,_⟩ := GraphIndexSums.graph_index_sums_stage D (by omega)
  have hu := VerticalRibbon.scalarIndexSum_eq_surface_U hm (by omega : m≤k)
  have hμ : (determinantLoss D : ℝ)=mu D := by
    rcases lt_or_ge D 10 with hl|hl
    · interval_cases D <;> norm_num [mu,determinantLoss,FiniteSlopes.sourceMultiplicity]
    · have h := ((surface_exponent_margins_stage.2.2 k m hk hm hmk).2.2.2.2.2).1
      rw [idD] at h
      have hsig : 0≤sigma D := by unfold sigma; positivity
      let n := 3*(D-2)^2+2+∑ r ∈ Finset.Icc 3 (D/2), r*(D-2*r+1)^2
      have hg : graphDegree D=(chi D:ℝ)-(n:ℝ) := by
        unfold graphDegree chiR
        dsimp only [n]; push_cast; ring
      have hle : n≤chi D := by exact_mod_cast (show (n:ℝ)≤(chi D:ℝ) by linarith)
      rw [determinantLoss_general hl,mu,if_neg (by omega),if_neg (by omega),if_neg (by omega),hg]
      change ((chi D-n:ℕ):ℝ)=_
      rw [Nat.cast_sub hle]
  constructor
  · unfold transverseExponent wideA; rw [hu,idD]
    change U k m-c k m-(k:ℝ)+graphCurvatureHorizontalSum D=_
    rw [show graphCurvatureHorizontalSum D=a D from ha.symm]
  · unfold longitudinalExponent wideB; rw [hu,idD]
    change _ + graphCurvatureVerticalSum D - 3*(k:ℝ)-1-(determinantLoss D:ℝ)=_
    rw [hμ,show graphCurvatureVerticalSum D=b D from hb.symm]

/-- Each complete wide endpoint at its own nominal coordinate pair, before
summing across the possible pairs for fixed assigned area. -/
theorem wide_bin_area_margin {k m : ℕ} (hk : 10≤k) (hm : 2≤m) (hmk : 2*m≤k)
    {w H : ℝ} (hH : 1≤H) (hW : H≤w) :
    w^(-transverseExponent k m)*H^(-longitudinalExponent k m)≤(w*H)^(-((chi k:ℝ)+6)) := by
  have hp : 0<H := by linarith
  have hS := one_le_mul_of_one_le_of_one_le (hH.trans hW) hH
  have hs : H≤Real.sqrt (w*H) := (Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_right hW hp.le]))
  obtain ⟨ha,hb⟩ := wide_exponents hk hm hmk
  rw [ha,hb]
  have b := wide_height_weight_le (wideA k m) (wideB k m) hS hH hs
  rw [mul_div_cancel_right₀ _ hp.ne'] at b
  exact b.trans (Real.rpow_le_rpow_of_exponent_le hS (by
    have h := (surface_exponent_margins_stage.2.2 k m hk hm hmk).1; linarith))

/-- All coordinate-bin pairs at one fixed assigned area. This enlarged index
set counts only bins, independently of the number of original pieces. -/
def areaBins (S : ℝ) : Finset (ℕ×ℕ) :=
  ((Finset.range (⌊4*S⌋₊+1)) ×ˢ (Finset.range (⌊4*S⌋₊+1))).filter fun p =>
    S≤4*((2:ℝ)^p.1*2^p.2) ∧ (2:ℝ)^p.1*2^p.2≤4*S

theorem mem_areaBins {S : ℝ} {i j : ℕ} (hl : S≤4*((2:ℝ)^i*2^j)) (hu : (2:ℝ)^i*2^j≤4*S) :
    (i,j)∈areaBins S := by
  have h (a : ℕ) : (a:ℝ)≤(2:ℝ)^a := by exact_mod_cast (Nat.lt_two_pow_self (n:=a)).le
  have hi : (i:ℝ)≤4*S := (h i).trans ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans hu)
  have hj : (j:ℝ)≤4*S := (h j).trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans hu)
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_floor hi; omega),
    Finset.mem_range.mpr (by have := Nat.le_floor hj; omega)⟩,hl,hu⟩

theorem card_areaBins {S : ℝ} (hS : 1≤S) : ((areaBins S).card:ℝ) ≤ 25*S^2 := by
  have h := Finset.card_filter_le (s:=Finset.range (⌊4*S⌋₊+1) ×ˢ Finset.range (⌊4*S⌋₊+1))
    (fun p : ℕ×ℕ => S≤4*((2:ℝ)^p.1*2^p.2) ∧ (2:ℝ)^p.1*2^p.2≤4*S)
  change (areaBins S).card ≤ _ at h
  rw [Finset.card_product,Finset.card_range] at h
  have hc : ((areaBins S).card:ℝ) ≤ ((⌊4*S⌋₊:ℕ)+1:ℝ)^2 := by exact_mod_cast (by simpa only [pow_two] using h)
  have hE := Nat.floor_le (by positivity : 0≤4*S)
  exact hc.trans (by nlinarith [sq_nonneg (5*S-((⌊4*S⌋₊:ℕ):ℝ)-1),
    mul_self_le_mul_self (by positivity : 0≤((⌊4*S⌋₊:ℕ):ℝ)+1) (show ((⌊4*S⌋₊:ℕ):ℝ)+1≤5*S by linarith)])

theorem dyadic_area_union {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Set α) (B : ℕ→ℕ→Set α) (χ c : ℕ) {P S : ℝ} (hP : 2≤P) (hS : 1≤S)
    (hCover : ∀ x∈E, ∃ i j : ℕ, S≤4*((2:ℝ)^i*2^j) ∧ (2:ℝ)^i*2^j≤4*S ∧ x∈B i j)
    (hVol : ∀ i j : ℕ, S≤4*((2:ℝ)^i*2^j) → (2:ℝ)^i*2^j≤4*S →
      μ (B i j) ≤ ENNReal.ofReal (P^c*((2:ℝ)^i*2^j)^(-((χ:ℝ)+6)))) :
    μ E≤ENNReal.ofReal (P^(c+2*(χ+6)+5)*S^(-((χ:ℝ)+4))) := by
  classical
  let a := χ+6
  have ha : (a:ℝ)=(χ:ℝ)+6 := by simp [a]
  have hp : 0<P := by linarith
  have hs : 0<S := by linarith
  let K := P^c*(4:ℝ)^a*S^(-((χ:ℝ)+6))
  have hK : 0≤K := by dsimp [K]; positivity
  have hc (p : ℕ×ℕ) (h : p∈areaBins S) : μ (B p.1 p.2)≤ENNReal.ofReal K := by
    obtain ⟨lo,hi⟩ := (Finset.mem_filter.mp h).2
    apply (hVol _ _ lo hi).trans (ENNReal.ofReal_le_ofReal ?_)
    have hscale := Real.rpow_le_rpow_of_nonpos (by positivity : 0<S/4)
      (show S/4≤(2:ℝ)^p.1*2^p.2 by linarith) (show -((χ:ℝ)+6)≤0 by have := Nat.cast_nonneg (α:=ℝ) χ; linarith)
    apply (mul_le_mul_of_nonneg_left hscale (pow_nonneg hp.le c)).trans_eq
    dsimp only [K]
    rw [Real.div_rpow hs.le (by norm_num),←ha,Real.rpow_neg (by norm_num : 0≤(4:ℝ)), Real.rpow_natCast,div_inv_eq_mul]
    ring
  have hsub : E⊆⋃ p∈areaBins S, B p.1 p.2 := by
    intro x hx; obtain ⟨i,j,hl,hh,hxB⟩ := hCover x hx
    exact mem_iUnion.mpr ⟨(i,j),mem_iUnion.mpr ⟨mem_areaBins hl hh,hxB⟩⟩
  have hconst : (25:ℝ)*4^a ≤ P^(2*a+5) := by
    have h2 : (4:ℝ)≤P^2 := by nlinarith [sq_nonneg (P-2)]
    have h5 : (25:ℝ)≤P^5 := (by norm_num : (25:ℝ)≤2^5).trans (pow_le_pow_left₀ (by norm_num) hP _)
    rw [show P^(2*a+5)=P^5*(P^2)^a by rw [←pow_mul,←pow_add]; congr 1; omega]
    exact mul_le_mul h5 (pow_le_pow_left₀ (by norm_num) h2 _) (by positivity) (by positivity)
  calc
    μ E ≤ ∑ p∈areaBins S,μ (B p.1 p.2) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _∈areaBins S,ENNReal.ofReal K := Finset.sum_le_sum hc
    _ = ENNReal.ofReal (((areaBins S).card:ℝ)*K) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => hK)]; simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul_of_nonneg_right (card_areaBins hS) hK).trans
      have hcancel : S^2*S^(-((χ:ℝ)+6))=S^(-((χ:ℝ)+4)) := by
        rw [←Real.rpow_two,←Real.rpow_add hs]; congr 1; ring
      calc
        25*S^2*K=P^c*(25*4^a)*S^(-((χ:ℝ)+4)) := by dsimp [K]; rw [←hcancel]; ring
        _ ≤ _ := by
          rw [show P^(c+2*(χ+6)+5)=P^c*P^(2*a+5) by rw [←pow_add]; congr 1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst (by positivity : 0≤P^c)) (by positivity)

end PaperI.SurfaceAssembly
