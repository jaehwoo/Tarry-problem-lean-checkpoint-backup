import PaperILean.ModerateCorridorFrame
import PaperILean.ModerateCorridorSubdivision
import PaperILean.CorridorBandGraphModelBoxes

/-! Packing counts inside the supplied cell, including every exceptional horizontal fiber. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal BigOperators
namespace PaperI.ModerateCorridor
open PaperI.BoundedCharacteristic PaperI.CorridorBands Classical

private theorem integral_abs_residual_bound {a b w U T h : ℝ} {l r : ℝ → ℝ}
    {E : Set Plane} {d : Plane → ℝ} (F : LocalCorridorBounds a b l r E d w U T)
    (hr : ∀ z ∈ Ioo a b, |corridorResidual d l r z| ≤ 2*h) :
    actualCorridorLength d a b l r ≤ (1+2*h)*(b-a) := by
  let m := corridorMid l r
  let md : ℝ → ℝ := fun z => (deriv l z+deriv r z)/2
  have hm (z : ℝ) (hz : z ∈ Ioo a b) : HasDerivAt m (md z) z :=
    ((F.left_deriv z hz).add (F.right_deriv z hz)).div_const 2
  have hmc : ContinuousOn m (Icc a b) := (F.left_cont.add F.right_cont).div_const 2
  have hi := intervalIntegrable_deriv_of_one_sign F.hab.le hmc hm F.center_sign
  have hcd : ContinuousOn (fun z => d (m z,z)) (Icc a b) := by
    apply F.field_cont.comp (hmc.prodMk continuous_id.continuousOn)
    intro z hz
    have he := F.sides_le z hz
    exact F.in_outer ⟨hz,⟨by dsimp [m,corridorMid]; linarith,by dsimp [m,corridorMid]; linarith⟩⟩
  have hdi := ContinuousOn.intervalIntegrable (μ := volume) (by rwa [uIcc_of_le F.hab.le] :
    ContinuousOn (fun z => d (m z,z)) (uIcc a b))
  have hI : IntervalIntegrable (fun z => |corridorResidual d l r z|) volume a b := by
    have he : (fun z => |md z - d (m z,z)|) =ᵐ[volume.restrict (uIoc a b)]
        (fun z => |corridorResidual d l r z|) := by
      change ∀ᵐ z ∂volume.restrict (uIoc a b), |md z - d (m z,z)| = |corridorResidual d l r z|
      rw [uIoc_of_le F.hab.le,← restrict_Ioo_eq_restrict_Ioc,ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall (fun z hz => by simp [corridorResidual,m,(hm z hz).deriv])
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp ((hi.sub hdi).abs)).congr he
  have hb := intervalIntegral.integral_mono_on_of_le_Ioo F.hab.le hI
    (show IntervalIntegrable (fun _ : ℝ => 2*h) volume a b from continuous_const.intervalIntegrable _ _) hr
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb
  unfold actualCorridorLength
  linarith only [hb]

private theorem piece_bounds {a b u v w A T : ℝ} {l r : ℝ → ℝ} {E : Set Plane}
    {d : Plane → ℝ} (huv : u < v) (hab : Icc u v ⊆ Icc a b)
    (hc : ContinuousOn d E) (hw : 1 ≤ w) (hA : 1 ≤ A) (hT : 2 ≤ T)
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hsides : ∀ z ∈ Icc a b, |l z| ≤ T ∧ |r z| ≤ T ∧ |z| ≤ T)
    (hwidth : ∀ z ∈ Icc a b, w ≤ corridorWidth l r z ∧ corridorWidth l r z ≤ 2*w)
    (houter : closedGraphCorridor a b l r ⊆ E)
    (hd : ∀ p ∈ closedGraphCorridor a b l r, |d p| ≤ T)
    (hD : ∀ p ∈ graphCorridor a b l r, DifferentiableAt ℝ d p ∧ |uRate d p| ≤ A)
    (hLeft : AnalyticOnNhd ℝ l (Ioo u v)) (hRight : AnalyticOnNhd ℝ r (Ioo u v))
    (hls : DerivativeSignOn l (Ioo u v)) (hrs : DerivativeSignOn r (Ioo u v))
    (hms : DerivativeSignOn (corridorMid l r) (Ioo u v))
    (hws : DerivativeSignOn (corridorWidth l r) (Ioo u v)) :
    LocalCorridorBounds u v l r E d w A T := by
  have hclosed : closedGraphCorridor u v l r ⊆ closedGraphCorridor a b l r :=
    fun p hp => ⟨hab hp.1,hp.2⟩
  have hpos (z : ℝ) (hz : z ∈ Icc u v) : l z < r z := by
    have h := (hwidth z (hab hz)).1
    unfold corridorWidth at h
    linarith
  have hLT (z : ℝ) (hz : z ∈ Ioo u v) := (hLeft z hz).differentiableAt.hasDerivAt
  have hRT (z : ℝ) (hz : z ∈ Ioo u v) := (hRight z hz).differentiableAt.hasDerivAt
  have hm (z : ℝ) (hz : z ∈ Ioo u v) :
      deriv (corridorMid l r) z = (deriv l z+deriv r z)/2 :=
    (((hLT z hz).add (hRT z hz)).div_const 2).deriv
  have hww (z : ℝ) (hz : z ∈ Ioo u v) :
      deriv (corridorWidth l r) z = (deriv r z-deriv l z)/2 :=
    (((hRT z hz).sub (hLT z hz)).div_const 2).deriv
  refine ⟨huv,by linarith,by linarith,hT,hl.mono hab,hr.mono hab,
    fun z hz => (hpos z hz).le,fun z hz => hpos z (Ioo_subset_Icc_self hz),
    fun z hz => ⟨(hsides z (hab hz)).1,(hsides z (hab hz)).2.1⟩,
    fun z hz => (hwidth z (hab hz)).2,?_,hclosed.trans houter,hc,
    fun p hp => hd p (hclosed hp),?_,hLT,hRT,
    ordinary_sign_of_derivativeSign hls,ordinary_sign_of_derivativeSign hrs,?_,?_⟩
  · have hu := abs_le.mp ((hsides u (hab ⟨le_rfl,huv.le⟩)).2.2)
    have hv := abs_le.mp ((hsides v (hab ⟨huv.le,le_rfl⟩)).2.2)
    linarith only [hu.1,hv.2]
  · have hcore : graphCorridor u v l r ⊆ graphCorridor a b l r :=
      fun p hp => ⟨Ioo_subset_Ioo (hab ⟨le_rfl,huv.le⟩).1 (hab ⟨huv.le,le_rfl⟩).2 hp.1,hp.2⟩
    have hdr (p : Plane) (hp : p ∈ graphCorridor a b l r) :
        ∃ u : ℝ, HasDerivAt (fun t => d (t,p.2)) u p.1 ∧ |u| ≤ A := by
      obtain ⟨hd,hU⟩ := hD p hp
      exact ⟨uRate d p,hd.hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)),hU⟩
    intro z hz x hx y hy
    exact corridor_horiz_difference_of_core hcore (hclosed.trans houter) hc hdr hz hx hy
  · rcases ordinary_sign_of_derivativeSign hms with hp | hn
    · exact Or.inl fun z hz => hm z hz ▸ hp z hz
    · exact Or.inr fun z hz => hm z hz ▸ hn z hz
  · rcases ordinary_sign_of_derivativeSign hws with hp | hn
    · exact Or.inl fun z hz => hww z hz ▸ hp z hz
    · exact Or.inr fun z hz => hww z hz ▸ hn z hz

def packingFactor (A ρ area : ℝ) (K : ℕ) : ℝ :=
  2*(K+1 : ℝ) * (5 + 4/area + (28+4*A)/ρ)

/-- The actual cardinality bound, using a bounded internal subdivision and
keeping original indices even when two labels have the same location. -/
theorem original_label_count {ι : Type} [DecidableEq ι]
    {a b w h A T ρ area Λ : ℝ} {l r : ℝ → ℝ} {E : Set Plane} {d : Plane → ℝ}
    {K : ℕ} (S : RegularSubdivision a b l r K)
    (hw : 1 ≤ w) (hH : 1 ≤ b-a) (hh : 0 ≤ h) (hhw : h ≤ w)
    (hA : 1 ≤ A) (hT : 2 ≤ T) (hρ : 0 < ρ) (ha : 0 < area) (hΛ : 0 ≤ Λ)
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hsides : ∀ z ∈ Icc a b, |l z| ≤ T ∧ |r z| ≤ T ∧ |z| ≤ T)
    (hwidth : ∀ z ∈ Icc a b, w ≤ corridorWidth l r z ∧ corridorWidth l r z ≤ 2*w)
    (houter : closedGraphCorridor a b l r ⊆ E)
    (hc : ContinuousOn d E) (hd : ∀ p ∈ closedGraphCorridor a b l r, |d p| ≤ T)
    (hD : ∀ p ∈ graphCorridor a b l r, DifferentiableAt ℝ d p ∧ |uRate d p| ≤ A)
    (hα : ∀ z ∈ Ioo a b, |corridorResidual d l r z| ≤ 2*h)
    (center : ι → Plane) (L : Finset ι)
    (hcenter : ∀ i ∈ L, center i ∈ graphCorridor a b l r)
    (boxes : ι → Set Plane) (hbox : ∀ i ∈ L, boxes i ⊆ intrinsicNeighborhood E d (center i) ρ)
    (hball : ∀ i ∈ L, MeasurableSet (boxes i))
    (harea : ∀ i ∈ L, ENNReal.ofReal area ≤ volume (boxes i))
    (hlocal : ∀ i ∈ L, ((L.filter fun j => IntrinsicReach E d (center i) (center j) (4*ρ)).card : ℝ) ≤ Λ) :
    (L.card : ℝ) ≤ Λ * packingFactor A ρ area K * (w*(b-a)) := by
  classical
  let H := b-a
  let s := w*H
  have hs0 : 0 ≤ s := by dsimp [s,H]; positivity
  let band : ℕ → Finset ι := fun j => L.filter (fun i => (center i).2 ∈ Ioo (S.cut j) (S.cut (j+1)))
  let edge : ℕ → Finset ι := fun j => L.filter (fun i => (center i).2 = S.cut j)
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le hw hH
  have hH1 : 1 ≤ H := hH
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  have hw0 : 0 ≤ w := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hlocal' (L' : Finset ι) (hsub : L' ⊆ L) (i : ι) (hi : i ∈ L') :
      ((L'.filter fun j => IntrinsicReach E d (center i) (center j) (4*ρ)).card : ℝ) ≤ Λ := by
    apply le_trans (b := ((L.filter fun j => IntrinsicReach E d (center i) (center j) (4*ρ)).card : ℝ))
    · exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    · exact hlocal i (hsub hi)
  let fixedBudget : ℝ := 4*s/area + 4 + (22+4*A)*s/ρ
  have h_bands (j : ℕ) (hj : j < S.n) : ((band j).card : ℝ) ≤ Λ * fixedBudget := by
    let u := S.cut j
    let v := S.cut (j+1)
    have hu : u < v := S.strict j hj
    have hpiece := piece_bounds hu (S.closed_interval_subset hj) hc hw hA hT hl hr hsides hwidth houter hd hD
      (S.left_analytic _ hj) (S.right_analytic _ hj) (S.left_sign _ hj) (S.right_sign _ hj)
      (S.middle_sign _ hj) (S.width_sign _ hj)
    have hsub : band j ⊆ L := Finset.filter_subset _ _
    have hpCount := graphCorridor_model_box_packing hpiece hρ ha hΛ
      (fun i hi => ⟨(Finset.mem_filter.mp hi).2,(hcenter i (hsub hi)).2⟩)
      boxes (fun i hi => hbox i (hsub hi)) (fun i hi => hball i (hsub hi))
      (fun i hi => harea i (hsub hi)) (hlocal' (band j) hsub)
    have hP := (local_corridor_coframe_bounds hpiece).2.2.2.2
    have hvol := graphCorridor_volume_bound hw0 (hpiece.left_cont.mono Ioo_subset_Icc_self)
      (hpiece.right_cont.mono Ioo_subset_Icc_self) (fun z hz => by linarith [hpiece.width_bound z (Ioo_subset_Icc_self hz)])
    have hV : volume.real (graphCorridor u v l r) ≤ 4*(v-u)*w :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.le)) hw0) hvol
    have hVolNon : 0 ≤ volume.real (graphCorridor u v l r) := ENNReal.toReal_nonneg
    have hLen := integral_abs_residual_bound hpiece (fun z hz => hα z (S.interval_subset hj hz))
    have hΔ : v-u ≤ H := by
      have hl' := (S.cut_mem hj.le).1
      have hr' := (S.cut_mem (Nat.succ_le_of_lt hj)).2
      change a ≤ u at hl'
      change v ≤ b at hr'
      dsimp [H]
      linarith
    have hStep : (v-u)*w ≤ s := by dsimp [s]; simpa only [mul_comm w] using mul_le_mul_of_nonneg_right hΔ hw0
    have h1 : v-u ≤ s := hΔ.trans (by dsimp [s]; nlinarith only [mul_le_mul_of_nonneg_right hw hH0])
    have h2 : w ≤ s := by dsimp [s]; nlinarith only [mul_le_mul_of_nonneg_left hH1 hw0]
    have h3 : h*(v-u) ≤ s := (mul_le_mul_of_nonneg_right hhw (sub_nonneg.mpr hu.le)).trans
      (by simpa only [mul_comm w] using hStep)
    have hPl : actualCorridorPerimeter d u v l r ≤ (22+4*A)*s := by
      have hCo := mul_le_mul_of_nonneg_left hStep (show 0 ≤ 4+4*A by positivity)
      nlinarith only [hP,hVolNon,hLen,h1,h2,h3,hCo]
    have hV' : volume.real (graphCorridor u v l r) ≤ 4*s := by linarith only [hV,hStep]
    apply hpCount.trans
    apply mul_le_mul_of_nonneg_left _ hΛ
    unfold fixedBudget
    linarith only [div_le_div_of_nonneg_right hV' ha.le,div_le_div_of_nonneg_right hPl hρ.le]
  have h_edges (j : ℕ) (hj : j ≤ S.n) : ((edge j).card : ℝ) ≤ Λ * fixedBudget := by
    let z := S.cut j
    have hz : z ∈ Icc a b := S.cut_mem hj
    have hgap : l z < r z := by have h := (hwidth z hz).1; unfold corridorWidth at h; linarith
    have hsub : edge j ⊆ L := Finset.filter_subset _ _
    have hExact := arc_label_count (γ := corridorEnd z (l z)) (T := r z-l z) hρ hΛ
      (corridorEnd_acPath _ _ _) (by
        intro t ht
        apply houter
        refine ⟨hz,?_,?_⟩
        · change l z ≤ l z+t; linarith [ht.1]
        · change l z+t ≤ r z; linarith [ht.2]) (by
        simp only [show coframeSpeed d (corridorEnd z (l z)) = (fun _ => 1) from
          funext (corridorEnd_coframeSpeed d z (l z))]
        exact continuous_const.intervalIntegrable _ _) (sub_nonneg.mpr hgap.le)
      (center := center) (L := edge j) (by
        intro i hi
        let y := (center i).1
        have hei : (center i).2 = z := (Finset.mem_filter.mp hi).2
        have hp := (hcenter i (hsub hi)).2
        have hy : y ∈ Ioo (l z) (r z) := by simpa only [hei] using hp
        refine ⟨y - l z,⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
        exact Prod.ext (by change l z + (y-l z) = y; ring) hei.symm)
      (hlocal' (edge j) hsub)
    have hlen : coframeLength d (corridorEnd z (l z)) (r z-l z) = r z-l z := by
      simp only [coframeLength,corridorEnd_coframeSpeed,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
    rw [hlen] at hExact
    have hlimit : r z-l z ≤ 4*w := by
      have h := (hwidth z hz).2
      unfold corridorWidth at h
      linarith only [h]
    have hws : w ≤ s := by dsimp [s]; nlinarith only [mul_le_mul_of_nonneg_left hH1 hw0]
    apply hExact.trans
    apply mul_le_mul_of_nonneg_left _ hΛ
    unfold fixedBudget
    have hE : r z-l z ≤ (22+4*A)*s := by
      have hs0 : 0 ≤ s := by linarith
      have h4 : 0 ≤ (18+4*A)*s := by positivity
      nlinarith only [hlimit,hws,h4]
    linarith only [div_le_div_of_nonneg_right hE hρ.le, (show 0 ≤ 4*s/area by positivity)]
  have hcover : L ⊆ ((Finset.range S.n).biUnion band ∪ (Finset.range (S.n+1)).biUnion edge) := by
    intro i hi
    rcases S.cover (hcenter i hi).1 with ⟨j,hj,hz⟩ | ⟨j,hj,hz⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,Finset.mem_filter.mpr ⟨hi,hz⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨hi,hz⟩⟩)
  have hn0 : 0 ≤ fixedBudget := by dsimp [fixedBudget]; positivity
  have htotal : (L.card : ℝ) ≤ (2*(K+1) : ℝ) * (Λ*fixedBudget) := by
    calc
      _ ≤ (((Finset.range S.n).biUnion band ∪ (Finset.range (S.n+1)).biUnion edge).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hcover
      _ ≤ (∑ j ∈ Finset.range S.n, ((band j).card : ℝ)) +
          ∑ j ∈ Finset.range (S.n+1), ((edge j).card : ℝ) := by
        exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
      _ ≤ (∑ _j ∈ Finset.range S.n, Λ*fixedBudget) + ∑ _j ∈ Finset.range (S.n+1), Λ*fixedBudget := by
        exact add_le_add (Finset.sum_le_sum (fun j hj => h_bands j (Finset.mem_range.mp hj)))
          (Finset.sum_le_sum (fun j hj => h_edges j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
      _ = (2*(S.n : ℝ)+1) * (Λ*fixedBudget) := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := by
        have hNK : (S.n : ℝ) ≤ K := by exact_mod_cast S.lengths
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hΛ hn0)
        linarith only [hNK]
  unfold packingFactor
  have hbudget : fixedBudget ≤ (4 + 4/area + (22+4*A)/ρ)*s := by
    unfold fixedBudget
    calc
      _ ≤ 4*s/area + 4*s + (22+4*A)*s/ρ := by linarith only [hs]
      _ = _ := by ring
  have hSum : (L.card : ℝ) ≤ Λ * (2*(K+1) : ℝ) * ((4 + 4/area + (22+4*A)/ρ)*s) := by
    calc
      _ ≤ _ := htotal
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ (2*(K+1) : ℝ)*Λ by positivity)
        ring_nf at he ⊢
        exact he
  let B := 4 + 4/area + (22+4*A)/ρ
  change (L.card : ℝ) ≤ Λ * (2*(K+1 : ℝ) * (5 + 4/area + (28+4*A)/ρ)) * (w*(b-a))
  have hB : 2*B ≤ 2*(5 + 4/area + (28+4*A)/ρ) := by
    dsimp [B]
    have he := div_le_div_of_nonneg_right (show 22+4*A ≤ 28+4*A by linarith) hρ.le
    linarith only [he]
  have hnB : B ≤ 5 + 4/area + (28+4*A)/ρ := by linarith only [hB]
  have hpos : 0 ≤ Λ * (2*(K+1) : ℝ) * s := by positivity
  have he := mul_le_mul_of_nonneg_left hnB hpos
  apply hSum.trans
  change Λ * (2*(K+1) : ℝ) * (B*s) ≤ _
  simpa only [s, H, mul_assoc, mul_left_comm, mul_comm] using he

end PaperI.ModerateCorridor
