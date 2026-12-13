import PaperILean.ShortProjectionCapsCollar
import PaperILean.ShortProjectionCapsEndpoint
import PaperILean.ShortProjectionCapsPacking
import PaperILean.DyadicScaleRounding

open Set Filter MeasureTheory MvPolynomial
open scoped Topology ENNReal Matrix.L2OpNorm

noncomputable section

namespace PaperI.ShortProjectionCaps

open BoundedCharacteristic CorridorBands ParabolicCollar

def heights (C : Set Plane) : Set ℝ := Prod.snd '' C

def midheight (C : Set Plane) : ℝ := (sInf (heights C) + sSup (heights C))/2

def heightSpan (C : Set Plane) : ℝ := sSup (heights C)-sInf (heights C)

def project (C : Set Plane) (F : Plane → ℝ → ℝ) (p : Plane) : ℝ :=
  F p (midheight C-p.2)

def leftEnd (I : Set ℝ) (m : ℝ) : ℝ := sInf I-m/2

def rightEnd (I : Set ℝ) (m : ℝ) : ℝ := sSup I+m/2

def horizontalSpan (I : Set ℝ) : ℝ := sSup I-sInf I

def capLength (I : Set ℝ) (m : ℝ) : ℝ :=
  roundedDyadicScale (rightEnd I m-leftEnd I m)

def capWidth (m : ℝ) : ℝ := roundedDyadicScale m

theorem bounded_heights {C : Set Plane} {R : ℝ} (hR : ∀ p∈C, |p.2|≤R) :
    BddBelow (heights C) ∧ BddAbove (heights C) := by
  constructor
  · refine ⟨-R,?_⟩
    rintro x ⟨p,hp,he⟩
    rw [←he]
    exact (abs_le.mp (hR p hp)).1
  · refine ⟨R,?_⟩
    rintro x ⟨p,hp,he⟩
    rw [←he]
    exact (abs_le.mp (hR p hp)).2

theorem midpoint_time_bound {C : Set Plane} {τ : ℝ} (hC : IsConnected C)
    (hlo : BddBelow (heights C)) (hhi : BddAbove (heights C)) (hτ : heightSpan C<τ) :
    midheight C ∈ heights C ∧ ∀ p∈C, |midheight C-p.2|<τ/2 := by
  have hconn : IsConnected (heights C) := hC.image _ continuous_snd.continuousOn
  have hord := isPreconnected_iff_ordConnected.mp hconn.2
  refine ⟨midpoint_mem hconn.1 hord hlo hhi,?_⟩
  intro p hp
  have ha : sInf (heights C) ≤ p.2 := csInf_le hlo ⟨p,hp,rfl⟩
  have hb : p.2 ≤ sSup (heights C) := le_csSup hhi ⟨p,hp,rfl⟩
  change sSup (heights C)-sInf (heights C)<τ at hτ
  exact abs_lt.mpr ⟨by unfold midheight; linarith,by unfold midheight; linarith⟩

private theorem cap_scale_comparison {P m : ℝ} {I : Set ℝ}
    (hP : 2≤P) (hm : 1≤m)
    (hl : max m (horizontalSpan I) ≤ rightEnd I m-leftEnd I m)
    (hu : rightEnd I m-leftEnd I m≤2*max m (horizontalSpan I)) :
    let H := rightEnd I m-leftEnd I m
    let L := capLength I m
    let W := capWidth m
    H≤L ∧ m≤W ∧ W≤L ∧ max m (horizontalSpan I)≤L ∧
      L≤4*max m (horizontalSpan I) ∧ W≤2*m ∧ L*W≤P^2*H*m := by
  dsimp only
  let H := rightEnd I m-leftEnd I m
  have hH : m≤H := (le_max_left _ _).trans hl
  have h₁ : 1≤H := hm.trans hH
  have hL : capLength I m≤2*H := by
    obtain h := roundedDyadicScale_lt_two_max H
    rw [max_eq_right h₁] at h
    exact h.le
  have hW : capWidth m≤2*m := by
    obtain h := roundedDyadicScale_lt_two_max m
    rw [max_eq_right hm] at h
    exact h.le
  have hP4 : (4:ℝ)≤P^2 := by nlinarith
  have hu' : H≤2*max m (horizontalSpan I) := hu
  refine ⟨le_roundedDyadicScale H,le_roundedDyadicScale m,roundedDyadicScale_mono hH,
    hl.trans (le_roundedDyadicScale H),by linarith only [hL,hu'],hW,?_⟩
  calc
    _ ≤ (2*H)*(2*m) := mul_le_mul hL hW (roundedDyadicScale_pos m).le (by linarith)
    _ = 4*H*m := by ring
    _ ≤ P^2*H*m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hP4 (by linarith)) (by linarith)

/-- All single-corridor conclusions with the original positive horizontal
seed formula and original indexed labels. The interval can have excluded endpoints. -/
structure PhaseCap {ι : Type*} [DecidableEq ι]
    (P m τ Λ : ℝ) (K k Cf H sOut DOut N : ℕ)
    (E C : Set Plane) (d v : Plane → ℝ) (retained : Plane → Prop)
    (F : Plane → ℝ → ℝ) (labels : Finset ι) (rep : ι → Plane) : Prop where
  height_mem : midheight C ∈ heights C
  projection : ContinuousOn (project C F) C ∧ OrdConnected (project C F '' C)
  time : ∀ p∈C, |midheight C-p.2|<τ/2 ∧
    F p 0=p.1 ∧ DirectedSolution E d p.2 1 (-τ) τ (F p)
  seed : let I := project C F '' C
    I ⊆ Ioo (leftEnd I m) (rightEnd I m) ∧
    max m (horizontalSpan I) ≤ rightEnd I m-leftEnd I m ∧
      rightEnd I m-leftEnd I m ≤ 2*max m (horizontalSpan I)
  scales : let I := project C F '' C
    1≤capWidth m ∧ capWidth m≤capLength I m ∧
    max m (horizontalSpan I)≤capLength I m ∧ capLength I m≤4*max m (horizontalSpan I) ∧
    m≤capWidth m ∧ capWidth m≤2*m
  actual_reaches : let I := project C F '' C
    ∃ Y : ℝ → ℝ → ℝ,
      (∀ u∈Icc (leftEnd I m) (rightEnd I m), Y u 0=u ∧
        DirectedSolution E d (midheight C) 1 (-τ) τ (Y u)) ∧
      ∀ i∈labels, project C F (rep i)∈Ioo (leftEnd I m) (rightEnd I m) ∧
        rep i=point (Y (project C F (rep i))) (midheight C) ((rep i).2-midheight C) ∧
        |(rep i).2-midheight C|<τ/2
  cap : let I := project C F '' C
    Nonempty (CollarCertificate (P:=P) (m:=m) (c:=(P^K)⁻¹) (a:=leftEnd I m) (b:=rightEnd I m)
      (z:=midheight C) sOut DOut N K E d v retained)
  area : let I := project C F '' C
    (P^(2+(4+K+N)))⁻¹*capLength I m*capWidth m ≤
      volume.real (capPatch (leftEnd I m) (rightEnd I m) (midheight C) ((P^K)⁻¹*m) d v)
  count : (labels.card : ℝ) ≤ P^(4+(1+H+Cf+H)*k)*Λ*capLength (project C F '' C) m*capWidth m

theorem phase_cap
    (hQQE : PublishedQuantitativeRealQE) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (s D K : ℕ) :
    ∃ sOut DOut N : ℕ,
      ∀ {ι : Type} [DecidableEq ι] {P m τ M δ Λ : ℝ} {C Cf H k : ℕ},
      2≤P → 1≤m → 0<τ → τ≤m → (P^K)⁻¹*m≤τ → τ+6*m+1<M → 0≤δ →
      (P^C*δ)*(2*m)≤Real.log 2 → (P^C*δ)*m^3≤1/16 →
      ∀ {E A Ω : Set Plane} {d v : Plane → ℝ} {frame : Plane → Fin 6 → ℝ}
        {retained : Plane → Prop},
      (∀ p∈E, retained p) → (∀ p∈E, ContDiffAt ℝ 1 d p) →
      (∃ R, ∀ p∈E, |p.1|≤R ∧ |p.2|≤R) →
      (∀ p∈A, CertifiedBox P δ M C Cf E d v frame p) →
      Ω⊆A → IsConnected Ω → heightSpan Ω<τ →
      ∀ {F : Plane → ℝ → ℝ},
      (∀ p∈Ω, F p 0=p.1 ∧ DirectedSolution E d p.2 1 (-(2*m)) (2*m) (F p)) →
      ∀ {Afield : Finset (MvPolynomial (Fin 4) ℝ)}, Afield.card≤s →
      (∀ p∈Afield,p.totalDegree≤D) →
      PolynomialSignDetermined Afield (fieldGraph E d v) →
      ∀ (labels : Finset ι) (rep : ι → Plane) (orig r : ι → AffineMatrix),
      (∀ i∈labels,rep i∈Ω) →
      (∀ i∈labels, IsUnit (orig i).det ∧ IsUnit (r i).det) →
      (∀ i∈labels, ‖r i‖≤P^H ∧ ‖(r i)⁻¹‖≤P^H) →
      (∀ i∈labels, originalAffineHomogeneousMatrix (frame (rep i)) = orig i * r i) →
      OriginalPacking labels orig Λ k →
      PhaseCap P m τ Λ K k Cf H sOut DOut N E Ω d v retained F labels rep := by
  obtain ⟨sOut,DOut,N,hcollar⟩ := horizontal_algebraic_collar hQQE hCell hHardt hQE s D K
  refine ⟨sOut,DOut,N,?_⟩
  intro ι _ P m τ M δ Λ C Cf H k hP hm hτ hτm hcτ hM hδ hsmall hsmall₃ E A Ω d v frame
    retained hret hreg hbounded boxbox hΩA hΩ hspan F hF Af hAf hAfD hAfgraph labels rep orig r
    hrep hunit hright hnorm hpack
  let core := CoreBoxes.of_boxes boxbox
  let D' := core.carrier
  have hD : IsOpen D' := core.isOpen_carrier
  have hd (p : Plane) (hp : p∈D') : ContDiffAt ℝ 1 d p := (core.all_rates p hp).1
  have hv (p : Plane) (hp : p∈D') : fderiv ℝ d p (d p,1)=v p := (core.all_rates p hp).2.2.1
  have hV (p : Plane) (hp : p∈D') : |v p|≤P^C := (core.all_rates p hp).2.2.2.2.2.2
  have hY (p : Plane) (hp : p∈D') : |fderiv ℝ d p ((1,0):Plane)|≤P^C*δ :=
    (core.all_rates p hp).2.2.2.1
  obtain ⟨K', hK'⟩ := constant_frame_comparison
  obtain ⟨R,hR⟩ := hbounded
  let z := midheight Ω
  let I := project Ω F '' Ω
  let a := leftEnd I m
  let b := rightEnd I m
  have hwindow : window τ ⊆ window (2*m) := fun _ ht =>
    abs_le.mp ((abs_le.mpr ht).trans (by linarith))
  have hzero : (0:ℝ) ∈ window (2*m) := by constructor <;> linarith
  have hsmallM : 4*m<M := by linarith
  obtain ⟨hlo,hhi⟩ := bounded_heights (fun p hp =>
    (hR p ((boxbox p (hΩA hp)).carrier_subset (boxbox p (hΩA hp)).mem_carrier)).2)
  obtain ⟨hz,hTimes⟩ := midpoint_time_bound hΩ hlo hhi hspan
  have hτtime (p : Plane) (hp : p∈Ω) : z-p.2 ∈ window τ :=
    abs_le.mp ((hTimes p hp).le.trans (by linarith))
  have hLocal (p : Plane) (hp : p∈Ω) :
      let B := boxbox p (hΩA hp)
      DirectedSolution B.carrier d p.2 1 (-(2*m)) (2*m) (F p) ∧
        ∀ t∈window (2*m), HasACBuffer B.carrier d (point (F p) p.2 t) (M-|t|) := by
    dsimp only
    let B := boxbox p (hΩA hp)
    obtain ⟨y,hy₀,hy,hbuf⟩ := B.signed_trajectory hP hm hδ hsmall B.mem_carrier hsmallM B.buffer
    have heq := signed_solution_unique (by linarith : 0≤2*m) hreg
      (solution_mono B.carrier_subset hy) (hF p hp).2 (hy₀.trans (hF p hp).1.symm)
    constructor
    · intro t ht
      have hh := (hy t ht).1
      have he := heq ht
      exact ⟨by simpa [directedPoint,he] using hh,((hF p hp).2 t ht).2⟩
    · intro t ht
      simpa [point,heq ht] using hbuf t ht
  have hFD (p : Plane) (hp : p∈Ω) :
      F p 0=p.1 ∧ DirectedSolution D' d p.2 1 (-(2*m)) (2*m) (F p) :=
    ⟨(hF p hp).1,solution_mono (core.box_subset (hΩA hp)) (hLocal p hp).1⟩
  have hproj : ContinuousOn (project Ω F) Ω :=
    projection_continuous hP hm hδ hD hd hv hV hsmall hY (fun _ _ => 0)
      (fun p _ q _ => hK' hP p q)
      hFD (fun p hp => (hTimes p hp).trans (by linarith))
  have hI : IsConnected I := hΩ.image (project Ω F) hproj
  have hIint : OrdConnected I := isPreconnected_iff_ordConnected.mp hI.2
  have hIbd (x : ℝ) (hx : x∈I) : |x|≤R := by
    obtain ⟨p,hp,rfl⟩ := hx
    exact (hR _ ((hF p hp).2 _ (hwindow (hτtime p hp))).1).1
  have hIlo : BddBelow I := ⟨-R,fun x hx => (abs_le.mp (hIbd x hx)).1⟩
  have hIhi : BddAbove I := ⟨R,fun x hx => (abs_le.mp (hIbd x hx)).2⟩
  obtain ⟨hIab,hablo,habhi,hnear⟩ := padded_interval hI.1 hIint hIlo hIhi (show 0<m by linarith)
  have habm : m≤b-a := (le_max_left _ _).trans hablo
  obtain ⟨hL,hW,hWL,hLm,hLu,hWu,hprod⟩ := cap_scale_comparison hP hm
    (I:=I) hablo habhi
  have hpadM : 4*m < M-τ-m := by linarith
  have hpadded (u : ℝ) (hu : u∈Icc a b) :
      Nonempty (CertifiedBox P δ (M-τ-m) C Cf D' d v frame (horizontalSeed z u)) := by
    obtain ⟨w,hwI,hw⟩ := hnear u hu
    obtain ⟨p,hp,rfl⟩ := hwI
    let B := boxbox p (hΩA hp)
    let t := z-p.2
    have ht := hwindow (hτtime p hp)
    have hs : point (F p) p.2 t = horizontalSeed z (project Ω F p) := by
      refine Prod.ext rfl ?_
      change p.2+(z-p.2)=z
      ring
    have hpIn : horizontalSeed z (project Ω F p) ∈ B.carrier := by
      have h := ((hLocal p hp).1 t ht).1
      have h' : point (F p) p.2 t ∈ B.carrier := by simpa [point,directedPoint,B] using h
      exact hs ▸ h'
    have hbuf : HasACBuffer B.carrier d (horizontalSeed z (project Ω F p)) (M-τ) := by
      intro T γ hγ
      rw [← hs] at hγ
      exact (ENNReal.ofReal_le_ofReal (by have h := abs_le.mpr (hτtime p hp); linarith)).trans
        ((hLocal p hp).2 t ht T γ hγ)
    have hpath : IntrinsicReach univ d (horizontalSeed z (project Ω F p)) (horizontalSeed z u) m :=
      horizontal_reach rfl hw
    obtain ⟨hq,hqbuf⟩ := buffer_after_reach B.isOpen_carrier hpIn hbuf (by linarith)
      (by linarith) hpath
    exact ⟨⟨B.carrier,B.isOpen_carrier,core.box_subset (hΩA hp),hq,hqbuf,B.small_rates,
      B.frame_comparison⟩⟩
  let padded (u : ℝ) (hu : u∈Icc a b) := Classical.choice (hpadded u hu)
  have hcollarbox (t : ℝ) (ht : t∈Ioo a b) :
      CertifiedBox P δ (M-τ-m) C Cf E d v frame (horizontalSeed z t) := by
    let B := padded t (Ioo_subset_Icc_self ht)
    exact ⟨B.carrier,B.isOpen_carrier,B.carrier_subset.trans core.carrier_subset,
      B.mem_carrier,B.buffer,B.small_rates,B.frame_comparison⟩
  have hPonly : 0<P := by linarith
  have hc : 0 < (P^K)⁻¹ := inv_pos.mpr (pow_pos hPonly _)
  have hc₁ : (P^K)⁻¹≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨cert⟩ := hcollar hP hm hδ hc hc₁ le_rfl hpadM C Cf hsmall₃ E d v frame
    retained hret (show a≤b by linarith) hcollarbox Af hAf hAfD hAfgraph
  have hs (u : ℝ) (hu : u∈Icc a b) :
      ∃ Y : ℝ → ℝ, Y 0=u ∧ DirectedSolution D' d z 1 (-(2*m)) (2*m) Y := by
    let B := padded u hu
    obtain ⟨Y,h₁,h₂,_⟩ := B.signed_trajectory hP hm hδ hsmall B.mem_carrier hpadM B.buffer
    exact ⟨Y,h₁,solution_mono B.carrier_subset h₂⟩
  classical
  have hsel (u : ℝ) : ∃ Y : ℝ → ℝ, u∈Icc a b →
      Y 0=u ∧ DirectedSolution D' d z 1 (-(2*m)) (2*m) Y := by
    by_cases h : u∈Icc a b
    · exact let ⟨Y,hY⟩ := hs u h; ⟨Y,fun _ => hY⟩
    · exact ⟨fun _ => 0,fun hi => False.elim (h hi)⟩
  choose Y hY' using hsel
  have hLip (t : ℝ) (ht : t∈window τ) := horizontal_flow_lipschitz
    hP hm hδ hD hd hv hV hsmall hY (fun _ _ => 0) (fun p _ q _ => hK' hP p q)
    hY' (hwindow ht)
  have hparam (p : Plane) (hp : p∈Ω) :
      project Ω F p∈Ioo a b ∧ |p.2-z|<τ/2 ∧
        point (Y (project Ω F p)) z (p.2-z) = p := by
    have ha : project Ω F p∈Ioo a b := hIab ⟨p,hp,rfl⟩
    have htm : |p.2-z|<τ/2 := by rw [abs_sub_comm]; exact hTimes p hp
    have htW : p.2-z ∈ window τ := abs_le.mp (htm.le.trans (by linarith))
    obtain ⟨hy₀,hy⟩ := hY' (project Ω F p) (Ioo_subset_Icc_self ha)
    have heq : F p (p.2-p.2) = Y (project Ω F p) (p.2-z) :=
      rebase_agrees hd (q:=z) (hFD p hp).2 hy (hwindow (hτtime p hp))
        (by simpa using hzero) (by simpa using hzero) (hwindow htW) (by simpa using hy₀.symm)
    simp only [sub_self,(hF p hp).1] at heq
    exact ⟨ha,htm,Prod.ext heq.symm (by change z+(p.2-z)=p.2; ring)⟩
  have hcount := original_label_count hP hm hτ hτm (show 3<M by linarith) habm hd hv hV
    (fun u hu => (hY' u hu).2) hLip labels rep orig r (fun i hi => boxbox _ (hΩA (hrep i hi)))
    hunit hright hnorm hpack (fun i => project Ω F (rep i)) (fun i => (rep i).2-z)
    (fun i hi => by
      obtain ⟨ha,ht,he⟩ := hparam _ (hrep i hi)
      exact ⟨Ioo_subset_Icc_self ha,abs_le.mp (ht.le.trans (by linarith)),he⟩)
  refine ⟨hz,⟨hproj,hIint⟩,?_,⟨hIab,hablo,habhi⟩,
    ⟨one_le_roundedDyadicScale m,hWL,hLm,hLu,hW,hWu⟩,?_,⟨cert⟩,?_,?_⟩
  · intro p hp
    exact ⟨hTimes p hp,(hF p hp).1,fun t ht =>
      ⟨((hF p hp).2 t (hwindow ht)).1,((hF p hp).2 t (hwindow ht)).2.mono hwindow⟩⟩
  · refine ⟨Y,?_,?_⟩
    · intro u hu
      exact ⟨(hY' u hu).1,fun t ht => ⟨core.carrier_subset ((hY' u hu).2 t (hwindow ht)).1,
        ((hY' u hu).2 t (hwindow ht)).2.mono hwindow⟩⟩
    · intro i hi
      obtain ⟨ha,hb,he⟩ := hparam _ (hrep i hi)
      exact ⟨ha,he.symm,hb⟩
  · dsimp only
    have harea := cert.area_lower
    have hh := mul_le_mul_of_nonneg_left hprod (by positivity : 0≤(P^(2+(4+K+N)))⁻¹)
    rw [pow_add P 2,mul_inv] at hh
    have hP₂ : P^2 ≠ 0 := pow_ne_zero _ hPonly.ne'
    calc
      _ ≤ ((P^2)⁻¹*(P^(4+K+N))⁻¹)*(P^2*(b-a)*m) := by
        simpa only [pow_add P 2,mul_inv,← mul_assoc] using hh
      _ = (P^(4+K+N))⁻¹*m*(b-a) := by field_simp; ring
      _ ≤ _ := harea
  · calc
      _ ≤ P^(4+(1+H+Cf+H)*k)*Λ*(b-a)*m := hcount
      _ ≤ _ := by
        have hnon := hpack.nonnegative
        have hcoef : 0≤P^(4+(1+H+Cf+H)*k)*Λ := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hL hcoef) hW (by linarith)
          (mul_nonneg hcoef (roundedDyadicScale_pos _).le)

end PaperI.ShortProjectionCaps
