import PaperILean.CommonNullCapPreparation

/-! Retain the same phase cap after adding scalar preparation, original
fixed-frame ranges and the path to every actual patch point. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory MvPolynomial
open scoped ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.GoodStrips PaperI.Preparation PaperI.ParabolicCollar PaperII.EndpointRangesWhole
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

structure PreparedCapResult {ι κ : Type} [DecidableEq ι] [Fintype κ]
    (a b z w m P Λ : ℝ) (c d v : Plane → ℝ) (N e : ℕ)
    (E : Set Plane) (retained : Plane → Prop)
    (F : κ → Plane → ℝ) (B : κ → ℝ) (labels : Finset ι) (rep : ι → Plane) (fixed : ι → Fin 6 → ℝ) where
  scale : NullScale
  long_eq : scale.L = roundedDyadicScale (b-a)
  wide_eq : scale.W = roundedDyadicScale m
  certificate : IndexedPreparedPatch d v c N P Λ e E retained scale F B labels rep fixed
  patch_eq : certificate.prepared.patch = .cap a b z w
  fixed_ranges : ∀ i∈labels,∀ q∈certificate.prepared.patch.region,
    let g := fixedEndpointFrame (fixed i) c d q
    |g 5|≤P^e*scale.L ∧ |g 3|≤P^e*scale.L ∧ |g 4|+|g 4-g 3*g 5|≤P^e*scale.L^2
  format : HasPolynomialSignDescription (originalCollarGraph a b w (horizontalSeed z) d v)

private theorem sampled_parabolic_slope_defect_le_one {P m δ M : ℝ} {C Cf : ℕ} {E : Set Plane}
    {d v : Plane → ℝ} {frame : Plane → Fin 6 → ℝ} {p : Plane}
    (box : CertifiedBox P δ M C Cf E d v frame p) (hP : 2≤P) (hm : 1≤m) (hδ : 0≤δ)
    (hSmall : P^C*δ*(2*m)≤Real.log 2) (hSmall₃ : P^C*δ*m^3≤1/16)
    (hM : 4*m<M) {t : ℝ} (ht : |t|≤m) :
    |d p+v p*t-d (p.1+d p*t+v p*t^2/2,p.2+t)|≤1 := by
  let A := P^C*δ
  have hA : 0≤A := by dsimp [A]; positivity
  have hSmall' : A*m^3≤1/16 := hSmall₃
  have h₃ : A*|t|^3≤1/16 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) ht 3) hA).trans hSmall₃
  have h₂ : A*|t|^2≤1/16 := (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (abs_nonneg _) ht 2).trans (pow_le_pow_right₀ hm (by omega : 2≤3))) hA).trans hSmall₃
  have hA₁ : A≤1 := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hm (n:=3)) hA
    linarith only [h,hSmall']
  have h₄ : A^2*|t|^3≤1/16 := by
    have h := mul_le_mul_of_nonneg_right hA₁ (show 0≤A*|t|^3 by positivity)
    rw [one_mul,← mul_assoc,← pow_two] at h
    exact h.trans h₃
  have h := (buffered_parabolic_slope_defect box hP hm hδ hSmall hSmall₃ hM ht).2
  change _ ≤ A*|t|^2+A^2*|t|^3 at h
  exact h.trans (by linarith only [h₂,h₄])

theorem prepare_original_cap_certificate
    (hDD : PublishedEquispacedDividedDifferenceMeanValue) (hQQE : PublishedQuantitativeRealQE)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) {σ ι κ : Type} [Finite σ] [DecidableEq ι] [Fintype κ]
    (N K s D ratePow compPow framePow normPow packPow sCap DCap nCap : ℕ)
    (J : κ → Set ((σ ⊕ Fin 3) → ℝ)) (hJ : ∀ i,RD (J i)) :
    ∃ e : ℕ, ∀ {P m τ δ M Λ : ℝ}, 2≤P → 1≤m → 0<τ → τ≤m → 0≤δ → δ≤1 → 0≤Λ →
      τ+6*m+1<M → P^ratePow*δ*(2*m)≤Real.log 2 → P^ratePow*δ*m^3≤1/16 →
      ∀ {A E Ω : Set Plane} {d v c : Plane → ℝ} {keep : Plane → Prop} {Frame : Plane → Fin 6 → ℝ},
      (∀ p∈E,keep p) → (∀ p∈E,ContDiffAt ℝ 1 d p) → (∃ R, ∀ p∈E,|p.1|≤R ∧ |p.2|≤R) →
      (∀ p∈A,CertifiedBox P δ M ratePow framePow E d v Frame p) →
      Ω⊆A → IsConnected Ω →
      ∀ (labels : Finset ι) (rep : ι → Plane) (fixed : ι → Fin 6 → ℝ) (flow : Plane → ℝ → ℝ),
      (∀ i∈labels,rep i∈Ω) →
      (∀ i∈labels,∀ j,|fixedEndpointFrame (fixed i) c d (rep i) j|≤P^compPow) →
      PhaseCap P m τ Λ K packPow framePow normPow sCap DCap nCap E Ω d v keep flow labels rep →
      ∀ Afield : Finset (MvPolynomial (Fin 4) ℝ), Afield.card≤s →
        (∀ p∈Afield,p.totalDegree≤D) → PolynomialSignDetermined Afield (ShortProjectionCaps.fieldGraph E d v) →
      ∀ (p : σ → ℝ) (F : κ → Plane → ℝ) (B : κ → ℝ),
      let I := project Ω flow '' Ω
      let a := leftEnd I m
      let b := rightEnd I m
      let z := midheight Ω
      let w := (P^K)⁻¹*m
      let R := Ioo a b ×ˢ Ioo (-w) w
      let F' i := F i ∘ parabolicEval (horizontalSeed z) d v
      (∀ i,0≤B i) → (∀ i,ContDiffOn ℝ ∞ (F' i) R) →
      (∀ i,RealizesOn (J i) p (F' i) R) → (∀ i q,q∈R → |F' i q|≤B i) →
      Nonempty (PreparedCapResult a b z w m P Λ c d v N e E keep F B labels rep fixed) := by
  obtain ⟨sOut,DOut,n,hGeom⟩ := horizontal_cap_differential hQQE hCell hHardt hQE s D K
  obtain ⟨C,hC,hPrepare⟩ := prepare_cap_parameter_fields hDD hCell hHardt hQE N J hJ
  obtain ⟨q,hq⟩ := uniform_constant_le_power (max C (max 50 (max 6 (8*n))))
  let rate := max (ratePow+1) compPow
  let countPow := 4+(1+normPow+framePow+normPow)*packPow
  let e := q+2*rate+K+countPow
  refine ⟨e,?_⟩
  intro P m τ δ M Λ hP hm hτ hτm hδ hδ₁ hΛ hM hSmall hSmall₃
    A E Ω d v c keep Frame hkeep hreg hBound box hsub hConn labels rep fixed flow hRep hComp Cap
    Afield hfieldC hfieldD hField p F B
  dsimp only
  intro hB hSm hRead hAmp
  let I := project Ω flow '' Ω
  let a := leftEnd I m
  let b := rightEnd I m
  let z := midheight Ω
  let w := (P^K)⁻¹*m
  let B₀ := P^rate
  let γ := horizontalSeed z
  have hP₁ : 1≤P := by linarith
  have hP₀ : 0<P := by linarith
  have hp (k : ℕ) : 0<P^k := pow_pos hP₀ k
  have h₀ : 1≤B₀ := one_le_pow₀ hP₁
  have hB₀ : 0≤B₀ := by linarith
  have hRate : P^ratePow≤B₀ := pow_le_pow_right₀ hP₁ (by dsimp [rate]; omega)
  have hRate' : 2*P^ratePow≤B₀ := by
    calc
      _ ≤ P^ratePow*P := by nlinarith only [mul_le_mul_of_nonneg_right hP (hp ratePow).le]
      _ = P^(ratePow+1) := (pow_succ _ _).symm
      _ ≤ B₀ := pow_le_pow_right₀ hP₁ (le_max_left _ _)
  have hComp' : P^compPow≤B₀ := pow_le_pow_right₀ hP₁ (le_max_right _ _)
  have hw : 0<w := by dsimp [w]; positivity
  have hwm : w≤m := by
    dsimp [w]
    nlinarith only [mul_le_mul_of_nonneg_right
      (inv_le_one_of_one_le₀ (one_le_pow₀ hP₁) : (P^K)⁻¹≤1) (show 0≤m by linarith)]
  have hLraw : m≤b-a := (le_max_left _ _).trans Cap.seed.2.1
  have hab : a<b := by linarith
  let X := roundedNullScale (b-a) m hLraw
  let L := X.L
  let W := X.W
  have hL : 1≤L := X.L_one
  have hWidth := X.W_one
  have hLong : b-a≤L := le_roundedDyadicScale _
  have hmL : m≤L := hLraw.trans hLong
  have hwL : w≤L := hwm.trans hmL
  have hML : 4*m<M-τ-m := by linarith
  have hBox (s : ℝ) (hs : s∈Ioo a b) : Nonempty (CertifiedBox P δ (M-τ-m) ratePow framePow E d v Frame (γ s)) :=
    cap_horizontal_seed_boxes hP hm hτ hτm hM hδ hSmall hreg hsub hConn hBound box Cap s (Ioo_subset_Icc_self hs)
  let Bx (s : ℝ) (hs : s∈Ioo a b) := Classical.choice (hBox s hs)
  obtain ⟨V⟩ := hGeom hP hm hδ hML _ _ hSmall₃ E d v Frame keep hkeep hab.le Bx Afield hfieldC hfieldD hField
  obtain ⟨G,hGm,hGR,hIm,hGA,hJets⟩ := hPrepare V hab hw p (fun i => F i ∘ parabolicEval γ d v) B hSm hRead hAmp
  let patch : NullPatch d v := .cap a b z w
  let image := parabolicEval γ d v '' G
  have hPatch : patch.region⊆E := by
    rintro _ ⟨u,hu,rfl⟩
    exact (V.inside u hu).1
  have hIm' : image⊆patch.region := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨![u.1,u.2],hGR hu,rfl⟩
  have hFin : volume image≠⊤ := by
    obtain ⟨hMeas,_,_,hUpper⟩ := flux_rectangle_image_area _ a b w hab.le
      V.differential V.derivative (fun u hu => ⟨V.det_lower u hu,V.det_upper u hu⟩) n V.multiplicity
    let pl : Coordinates ≃ᵐ Plane := MeasurableEquiv.finTwoArrow
    let R := collarMap γ d v '' fluxRectangle a b w
    have hR : MeasurableSet (pl '' R) := pl.measurableEmbedding.measurableSet_image.mpr hMeas
    have hE := (volume_preserving_finTwoArrow ℝ).measure_preimage hR.nullMeasurableSet
    change volume (pl ⁻¹' (pl '' R)) = volume (pl '' R) at hE
    rw [preimage_image_eq _ pl.injective] at hE
    apply ne_top_of_le_ne_top (show volume (pl '' R)≠⊤ by
      rw [← hE]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUpper)
    apply measure_mono
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨collarMap γ d v ![u.1,u.2],⟨![u.1,u.2],hGR hu,rfl⟩,rfl⟩
  have hQR := hq P hP
  have hCq : C≤P^q := (le_max_left _ _).trans hQR
  have h50 : (50:ℝ)≤P^q := (le_max_left _ _).trans ((le_max_right _ _).trans hQR)
  have h6 : (6:ℝ)≤P^q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQR))
  have hn : (8*(n:ℝ))≤P^q := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQR))
  have hq' : P^q≤P^e := pow_le_pow_right₀ hP₁ (by dsimp [e]; omega)
  have h50' : 50*B₀^2≤P^e := by
    calc
      _ ≤ P^q*B₀^2 := mul_le_mul_of_nonneg_right h50 (sq_nonneg _)
      _ = P^(q+2*rate) := by simp only [B₀,pow_add,pow_mul,Nat.mul_comm 2 rate]
      _ ≤ P^e := pow_le_pow_right₀ hP₁ (by dsimp [e]; omega)
  have hArea : (P^e)⁻¹*X.S≤volume.real image := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n)) hFin) hGA
    simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat] at h
    rw [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab.le) hw.le)] at h
    have hL₂ : L≤2*(b-a) := by
      change roundedDyadicScale (b-a)≤_
      simpa only [max_eq_right (hm.trans hLraw)] using (roundedDyadicScale_lt_two_max (b-a)).le
    have hW₂ : W≤2*m := by
      change roundedDyadicScale m≤_
      simpa only [max_eq_right hm] using (roundedDyadicScale_lt_two_max m).le
    have hS : X.S≤4*((b-a)*m) := by
      change L*W≤_
      exact (mul_le_mul hL₂ hW₂ (by linarith) (by linarith)).trans_eq (by ring)
    have he' : m=P^K*w := by dsimp [w]; rw [←mul_assoc,mul_inv_cancel₀ (hp _).ne',one_mul]
    have he₀ : (8*(n:ℝ))*P^K≤P^e := by
      calc
        _ ≤ P^q*P^K := mul_le_mul_of_nonneg_right hn (hp K).le
        _ = P^(q+K) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ hP₁ (by dsimp [e]; omega)
    apply (inv_mul_le_iff₀ (hp e)).2
    calc
      _ ≤ 4*((b-a)*m) := hS
      _ = 4*P^K*((b-a)*w) := by rw [he']; ring
      _ ≤ 4*P^K*(2*(n:ℝ)*volume.real image) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (8*(n:ℝ))*P^K*volume.real image := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he₀ ENNReal.toReal_nonneg
  let prep : PreparedPhysicalPatch d v N P e E keep X F B :=
    ⟨patch,hPatch,fun u hu => hkeep u (hPatch hu),G,hGm,hGR,image,rfl,hIm,hIm',hArea,b-a,2*w,
      sub_pos.mpr hab,by positivity,fun u hu i j k hj => (hJets u hu i j k hj).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hCq.trans hq') (hB i))
          (mul_nonneg (pow_nonneg (sub_nonneg.mpr hab.le) _) (pow_nonneg (by positivity) _)))⟩
  have hSlope (s t : ℝ) (hs : s∈Ioo a b) (ht : t∈Ioo (-w) w) :
      |d (γ s)+v (γ s)*t-d (parabolicEval γ d v (s,t))|≤1 :=
    sampled_parabolic_slope_defect_le_one (Bx s hs) hP hm hδ hSmall hSmall₃ hML
      ((abs_le.mpr ⟨ht.1.le,ht.2.le⟩).trans hwm)
  have hPath : ∀ i∈labels,∀ q∈patch.region,IntrinsicReach E d (rep i) q (P^e*L) := by
    intro i hi y hy
    obtain ⟨u,hu,rfl⟩ := hy
    have hu' : ![u 0,u 1] = u := by ext j; fin_cases j <;> rfl
    have hA := local_cap_anchor_to_section Cap hP hm hτ hτm hM hδ hSmall hreg box hsub (hRep i hi)
    have hRepI : project Ω flow (rep i)∈Ioo a b := Cap.seed.1 ⟨rep i,hRep i hi,rfl⟩
    have h := cap_section_and_end (v:=v) hA hτ.le (hτm.trans hmL) hL hRepI hu.1
      (fun s hs => (Bx s hs).carrier_subset (Bx s hs).mem_carrier) hLong hw hwL (abs_lt.mpr hu.2)
      (fun t ht => (V.inside ![u 0,t] ⟨hu.1,ht⟩).1) (fun t ht => hSlope (u 0) t hu.1 ht)
    change IntrinsicReach E d (rep i) (collarPoint γ d v ![u 0,u 1]) (6*L) at h
    rw [hu'] at h
    exact h.mono (mul_le_mul_of_nonneg_right (h6.trans hq') (by linarith))
  have hFixed : ∀ i∈labels,∀ q∈patch.region,
      let g := fixedEndpointFrame (fixed i) c d q
      |g 5|≤P^e*L ∧ |g 3|≤P^e*L ∧ |g 4|+|g 4-g 3*g 5|≤P^e*L^2 := by
    intro i hi y hy
    obtain ⟨u,hu,rfl⟩ := hy
    let p := rep i
    let s₀ := project Ω flow p
    have hs₀ : s₀∈Ioo a b := Cap.seed.1 ⟨p,hRep i hi,rfl⟩
    obtain ⟨hZ,hD,hY⟩ := actual_cap_anchor_comparisons Cap hP hm hτ hτm (by linarith)
      hδ hSmall hSmall₃ hreg box hsub hL (hτm.trans hmL) (hRep i hi)
    have hD' : |d (γ s₀)-d p|≤B₀*L := hD.trans (mul_le_mul_of_nonneg_right hRate' (by linarith))
    have hY' : |(γ s₀).1-p.1-d p*((γ s₀).2-p.2)|≤B₀*L^2 :=
      hY.trans (mul_le_mul_of_nonneg_right hRate' (sq_nonneg _))
    have hFields (s : ℝ) (hs : s∈Ioo a b) : DifferentiableAt ℝ d (γ s) ∧
        fderiv ℝ d (γ s) (d (γ s),1)=v (γ s) ∧ |fderiv ℝ d (γ s) (1,0)|≤B₀ ∧ |v (γ s)|≤B₀ := by
      obtain ⟨hd,_,hv,hu,_,_,hV⟩ := (Bx s hs).small_rates (γ s) (Bx s hs).mem_carrier
      exact ⟨hd.differentiableAt (by simp),hv,
        hu.trans ((mul_le_of_le_one_right (hp _).le hδ₁).trans hRate),hV.trans hRate⟩
    have hSeed (s : ℝ) (hs : s∈Ioo a b) : HasDerivAt (fun r => (γ r).1) 1 s ∧
        HasDerivAt (fun r => (γ r).2) 0 s ∧ (1:ℝ)-d (γ s)*0=1 ∧ |(0:ℝ)|≤1 :=
      ⟨hasDerivAt_id s,hasDerivAt_const s z,by ring,by norm_num⟩
    have hRange := anchored_collar_ranges h₀ hL hLong
      ((abs_le.mpr ⟨hu.2.1.le,hu.2.2.le⟩).trans hwL) hs₀ hu.1 hSeed hFields hZ hD' hY'
      (hSlope (u 0) (u 1) hu.1 hu.2)
    have h := fixed_collar_ranges (c:=c) (fixed:=fixed i) h₀ hL hRange.1 hRange.2.1 hRange.2.2
      (fun j => (hComp i hi j).trans hComp')
    have hCoeff : 6*B₀≤50*B₀^2 := by
      nlinarith only [hB₀,mul_nonneg hB₀ (sub_nonneg.mpr h₀)]
    have h6' := hCoeff.trans h50'
    have h4' : 4*B₀≤P^e := (show 4*B₀≤6*B₀ by linarith).trans h6'
    have he : ![u 0,u 1]=u := by ext j; fin_cases j <;> rfl
    rw [he] at h
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right h4' (by linarith)),
      h.2.1.trans (mul_le_mul_of_nonneg_right h6' (by linarith)),
      h.2.2.trans (mul_le_mul_of_nonneg_right h50' (sq_nonneg _))⟩
  have hCountRaw : (labels.card:ℝ)≤P^countPow*Λ*X.S := by
    change (_:ℝ)≤P^countPow*Λ*(capLength I m*capWidth m)
    rw [← mul_assoc]
    exact Cap.count
  have hCount : (labels.card:ℝ)≤P^e*Λ*X.S := hCountRaw.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hP₁ (show countPow≤e by dsimp [e]; omega)) hΛ) (zero_le_one.trans X.S_one))
  let output : IndexedPreparedPatch d v c N P Λ e E keep X F B labels rep fixed :=
    ⟨prep,hCount,hPath,fun i _ => by
      obtain ⟨hMeas,hEq⟩ := ModerateCorridor.physical_fixed_area (fixed i) c d hIm
      exact ⟨hMeas,congrArg ENNReal.toReal hEq⟩⟩
  obtain ⟨Fmt,_,_,hFmt⟩ := V.original_format
  exact ⟨⟨X,rfl,rfl,output,rfl,hFixed,Fmt,hFmt⟩⟩

end

end PaperI.CommonNullAssignment
