import PaperILean.VerticalRibbonTagFamilies
import PaperILean.VerticalRibbonWeightedCancellation
import PaperILean.VerticalRibbonMajorityVolume
import PaperILean.VerticalRibbonNativeScales

noncomputable section
namespace PaperI.VerticalRibbon

open Filter Set MeasureTheory OrderMSlice OrderMIncidence WideRibbon StrongAtlas
open scoped BigOperators ENNReal

def verticalScalarBoxScale (k m : ℕ) (w : Bool) (L W : ℝ) : ℝ :=
  let D := k-m+2
  let U := SurfaceExponentMargins.U k m
  if w then
    L^(-U-SurfaceExponentMargins.scalarV D+2*SurfaceExponentMargins.p k m) *
      W^(-U+SurfaceExponentMargins.scalarV D+SurfaceExponentMargins.cw k m)
  else L^(-U+2*(k:ℝ))*W^(-U+SurfaceExponentMargins.c k m) *
    (L^(-SurfaceExponentMargins.x D)*W^(-SurfaceExponentMargins.x D+2*SurfaceExponentMargins.e D))

def verticalAreaAspectScale (k m : ℕ) (w : Bool) (L W : ℝ) : ℝ :=
  let a := if w then SurfaceExponentMargins.weightedL k m else SurfaceExponentMargins.gridL k m
  let b := if w then SurfaceExponentMargins.weightedW k m else SurfaceExponentMargins.gridW k m
  (L*W)^(-(a+b)/2)*(L/W)^(-(a-b)/2)

private theorem scale_mul_count (k m : ℕ) (w : Bool) {L W : ℝ} (hL : 0<L) (hW : 0<W) :
    let J := verticalSeedOrder k (k-m+2) w
    verticalScalarBoxScale k m w L W * (L^(2*(J:ℝ)-1)*(L/W)^(J:ℝ)) * (L^2*(L/W)) =
      verticalAreaAspectScale k m w L W := by
  cases w <;> simp only [verticalScalarBoxScale,verticalAreaAspectScale,verticalSeedOrder,Bool.false_eq_true,
    if_false,if_true,Nat.cast_mul,Nat.cast_ofNat,← Real.rpow_two L]
  · simpa only [mul_assoc] using native_vertical_grid_scale_factors k m hL hW
  · rw [show (2:ℝ)*(2*((k-m+2:ℕ):ℝ))-1=4*((k-m+2:ℕ):ℝ)-1 by ring]
    simpa only [mul_assoc] using native_vertical_weighted_scale_factors k m hL hW

private theorem half_denominator {a b : ℝ≥0∞} (ha : a≠0) (ha' : a≠∞) :
    b*a/(a/2)=2*b := by
  have h : (a/2)⁻¹=a⁻¹*2 := by
    rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl ha) (Or.inl ha'),inv_inv]
  rw [div_eq_mul_inv,h]
  calc
    _ = (b*(a*a⁻¹))*2 := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel ha ha',mul_one,mul_comm]

/-- Coefficients whose original good center section has at least half its guaranteed
area inside the indicated finite chart incidence. -/
def verticalChartCoefficients {k : ℕ} (E : Set (CoefficientSpace k))
    (G I : Set (PhysicalCoordinates k)) (a₀ : ℝ≥0∞) : Set (CoefficientSpace k) :=
  E∩{F | a₀/2≤(volume : Measure Center) {v | (F,v)∈G∩I}}

/-- The witnesses retain the original good centers and the finite, chart-dependent
rounded tag images used in the two estimates. -/
def VerticalChartWitness {k m : ℕ} {hm : 2≤m} {hk : m+2≤k} {P W L : ℝ}
    {se wp pp sp ap hp : ℕ} (D : ℕ)
    (G : VerticalGeometricIncidence k m hm hk P W L se wp pp sp ap hp)
    (Eg Ew : Set (CoefficientSpace k)) : Prop :=
  ∃ (hP : 0<P) (hD : 6≤D) (K : ℝ) (d N : ℕ)
    (A : ∀ w : Bool, VerticalTag k D w (P^se*(L/W)) L → VerticalNativeAtlas k D w),
    let I (w : Bool) (i : VerticalTag k D w (P^se*(L/W)) L) :=
      (A w i).tagImage (G.context K d N D w (rounded 1 W L i.val (.inl ())) hP) hD
    G.good⊆(⋃ i,I false i)∪(⋃ i,I true i) ∧
    Eg=verticalChartCoefficients G.phases G.good (⋃ i,I false i) G.a₀ ∧
    Ew=verticalChartCoefficients G.phases G.good (⋃ i,I true i) G.a₀

theorem actual_vertical_assembly {k m D : ℕ} (hDegree : D=k-m+2) (hk : 10≤k) (hm : 2≤m) (hkm : 2*m≤k)
    (hk' : m+2≤k) {P W L : ℝ} (hP : 2≤P) (hW : 1≤W) (hWL : W≤L)
    (se wp pp sp ap hp : ℕ) (G : VerticalGeometricIncidence k m hm hk' P W L se wp pp sp ap hp)
    (K : ℝ) (d N fp bp : ℕ) (hP0 : 0<P) (hD : 6≤D)
    (A : ∀ w : Bool, VerticalTag k (D) w (P^se*(L/W)) L →
      VerticalNativeAtlas k (D) w)
    (hN : (N:ℝ)≤P^fp)
    (hBox : ∀ w (i : VerticalTag k (D) w (P^se*(L/W)) L),
      let e := rounded 1 W L i.val (.inl ())
      let T := G.context K d N (D) w e hP0
      volume ((A w i).box T hD) ≤ ENNReal.ofReal
        (P^bp*verticalScalarBoxScale k m w L W*verticalDetGain w (tD (D)) e))
    (hFib : ∀ w (i : VerticalTag k (D) w (P^se*(L/W)) L) y,
      let e := rounded 1 W L i.val (.inl ())
      let T := G.context K d N (D) w e hP0
      ((zeroNormal (rowIndex .null hm (by omega : m+1≤k)) '' (A w i).domain T hD)
        ∩ (A w i).raw ⁻¹' {y}).encard≤N)
    (hCover : ∀ x∈G.good, ∃ w, ∃ i : VerticalTag k (D) w (P^se*(L/W)) L,
      let e := rounded 1 W L i.val (.inl ())
      let T := G.context K d N (D) w e hP0
      x∈(A w i).tagImage T hD) :
    let C := wideFactorialCost k m+4*pp+hp+fp+4*pp+d+bp+ap+1+(se+3)*(2*(D))
    ∃ Eg Ew : Set (CoefficientSpace k), Eg∪Ew=G.phases ∧
      volume Eg≤ENNReal.ofReal (P^C*verticalAreaAspectScale k m false L W) ∧
      volume Ew≤ENNReal.ofReal (P^C*verticalAreaAspectScale k m true L W) ∧
      ∃ D, D=k-m+2 ∧ VerticalChartWitness D G Eg Ew := by
  let Tag (w : Bool) := VerticalTag k D w (P^se*(L/W)) L
  let E (w : Bool) (i : Tag w) := rounded 1 W L i.val (.inl ())
  let T (w : Bool) (i : Tag w) := G.context K d N D w (E w i) hP0
  let Img (w : Bool) (i : Tag w) := (A w i).tagImage (T w i) hD
  let b := wideFactorialCost k m+4*pp+hp+fp+4*pp+d+bp
  let Q (w : Bool) := verticalScalarBoxScale k m w L W
  let Pt := L^2*(L/W)
  let Mass (w : Bool) := ENNReal.ofReal (P^(b+ap)*(Q w*Pt))*G.a₀
  have hL : 1≤L := hW.trans hWL
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hW0 : 0<W := zero_lt_one.trans_le hW
  have hQ (w : Bool) : 0≤Q w := by
    unfold Q verticalScalarBoxScale
    split <;> positivity
  have hPt : 0≤Pt := by unfold Pt; positivity
  have hImg (w : Bool) (i : Tag w) : volume (Img w i)≤Mass w := by
    have hSingle := fixed_vertical_tag_image_bound (T w i) hD (A w i) (hFib w i)
      hP (hQ w) pp hp fp d bp (tD D) le_rfl le_rfl (by dsimp [T,VerticalGeometricIncidence.context]; positivity)
      le_rfl hN G.haar_cap (hBox w i)
    refine hSingle.trans ?_
    have hArea : (T w i).candidateArea≤G.a₀*ENNReal.ofReal (P^ap*Pt) := by
      simpa only [Pt,mul_assoc] using G.area_ratio
    calc
      _ ≤ ENNReal.ofReal (P^b*Q w)*(G.a₀*ENNReal.ofReal (P^ap*Pt)) :=
        mul_le_mul_left' hArea _
      _ = Mass w := by
        unfold Mass
        rw [show ENNReal.ofReal (P^b*Q w)*(G.a₀*ENNReal.ofReal (P^ap*Pt)) =
          (ENNReal.ofReal (P^b*Q w)*ENNReal.ofReal (P^ap*Pt))*G.a₀ by ac_rfl]
        rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hP0.le _) (hQ w)),pow_add]
        congr 2
        ring
  have hAll : G.good⊆(⋃ i,Img false i)∪(⋃ i,Img true i) := by
    intro x hx
    obtain ⟨w,i,h⟩ := hCover x hx
    cases w
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩)
  obtain ⟨hUnion,hg,hw⟩ := two_chart_fixed_tag_volume_outer G.phases G.good G.a₀ G.a₀_pos
    G.a₀_finite G.good_area (Img false) (Img true) hAll (Mass false) (Mass true) (hImg false) (hImg true)
  let C := b+ap+1+(se+3)*(2*D)
  have hFin (w : Bool) : (Fintype.card (Tag w):ℝ≥0∞)*(Mass w/(G.a₀/2))≤
      ENNReal.ofReal (P^C*verticalAreaAspectScale k m w L W) := by
    let J := verticalSeedOrder k D w
    let Seed := L^(2*(J:ℝ)-1)*(L/W)^(J:ℝ)
    unfold Mass
    rw [half_denominator G.a₀_pos G.a₀_finite]
    have hc := vertical_tag_count hk hD w se hP hW0 hL hWL
    have hJ : J≤2*D := by
      cases w <;> simp [J,verticalSeedOrder] <;> rw [hDegree] <;> omega
    have hSeed : 0≤Seed := by unfold Seed; positivity
    have hBase : (Fintype.card (Tag w):ℝ)≤P^((se+3)*J)*Seed := by
      simpa only [Seed,mul_assoc] using hc
    have hPmono : (P:ℝ)^((se+3)*J)≤P^((se+3)*(2*D)) :=
      pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ hJ)
    have hc' : (Fintype.card (Tag w):ℝ)≤P^((se+3)*(2*D))*Seed :=
      hBase.trans (mul_le_mul_of_nonneg_right hPmono hSeed)
    have hVol : 0≤Q w*Seed*Pt := mul_nonneg (mul_nonneg (hQ w) hSeed) hPt
    have hP1 : 1≤P := by linarith
    rw [← ENNReal.ofReal_natCast]
    calc
      _ ≤ ENNReal.ofReal (P^((se+3)*(2*D))*Seed) *
          (2*ENNReal.ofReal (P^(b+ap)*(Q w*Pt))) :=
        mul_le_mul_right' (ENNReal.ofReal_le_ofReal hc') _
      _ = ENNReal.ofReal ((P^((se+3)*(2*D))*Seed)*(2*(P^(b+ap)*(Q w*Pt)))) := by
        rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num]
        rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (P^C*(Q w*Seed*Pt)) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (2*P^(b+ap)*P^((se+3)*(2*D)))*(Q w*Seed*Pt) := by ring
          _ ≤ (P*P^(b+ap)*P^((se+3)*(2*D)))*(Q w*Seed*Pt) := by gcongr
          _ = _ := by dsimp [C]; simp only [pow_add,pow_one]; ring
      _ = _ := by
        have he : Q w*Seed*Pt=verticalAreaAspectScale k m w L W := by
          unfold Q Seed J Pt
          rw [hDegree]
          exact scale_mul_count k m w hL0 hW0
        rw [he]
  exact ⟨_,_,hUnion,hg.trans (hFin false),hw.trans (hFin true),
    D,hDegree,hP0,hD,K,d,N,A,hAll,rfl,rfl⟩

end PaperI.VerticalRibbon
