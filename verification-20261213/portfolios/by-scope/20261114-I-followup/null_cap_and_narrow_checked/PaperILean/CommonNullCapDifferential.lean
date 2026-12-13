import PaperILean.CommonNullCapPaths

/-! The padded cap has an ordinary, positive unit-flux seed. Preserve the
derivative and finite-fiber data of I980 for preparation on its actual image. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory MvPolynomial
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps PaperI.ParabolicCollar

noncomputable section

theorem horizontal_cap_differential
    (hQQE : PublishedQuantitativeRealQE) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (s D K : ℕ) :
    ∃ sOut DOut N : ℕ, ∀ {P m δ M : ℝ}, 2≤P → 1≤m → 0≤δ → 4*m<M →
      ∀ C Cf : ℕ, (P^C*δ)*m^3≤1/16 →
      ∀ (E : Set Plane) (d v : Plane → ℝ) (frame : Plane → Fin 6 → ℝ)
        (retained : Plane → Prop), (∀ p∈E,retained p) →
      ∀ {a b z : ℝ}, a≤b →
      (∀ t∈Ioo a b, CertifiedBox P δ M C Cf E d v frame (horizontalSeed z t)) →
      ∀ A : Finset (MvPolynomial (Fin 4) ℝ), A.card≤s →
        (∀ p∈A,p.totalDegree≤D) → PolynomialSignDetermined A (ShortProjectionCaps.fieldGraph E d v) →
        Nonempty (TransverseCollarGeometry (horizontalSeed z) (horizontalSeed z) d v E retained a b a b
          ((P^K)⁻¹*m) sOut DOut N) := by
  obtain ⟨sOut,DOut,N,h⟩ := parabolic_collars_local_boxes hQQE hCell hHardt hQE (s+4) (max D 1) K
  refine ⟨sOut,DOut,N,?_⟩
  intro P m δ M hP hm hδ hM C Cf hsm E d v frame retained hret a b z hab box A hA hAD hG
  let w := (P^K)⁻¹*m
  have h₀ : 0≤P := by linarith
  have hCP : 0<(P^K)⁻¹ := by positivity
  have hCP' : (P^K)⁻¹≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hw : w≤m := by
    dsimp [w]
    nlinarith only [mul_le_mul_of_nonneg_right hCP' (show 0≤m by linarith)]
  have hseed (t : ℝ) (ht : t∈Ioo a b) : horizontalSeed z t∈E :=
    (box t ht).carrier_subset (box t ht).mem_carrier
  obtain ⟨B,hB,hBD,hBS⟩ := horizontal_seed_graph_format A hA hAD hG hseed
  let box' (t : ℝ) : Set Plane := if ht : t∈Ioo a b then (box t ht).carrier else ∅
  have hbox (t : ℝ) (ht : t∈Ioo a b) :
      IsOpen (box' t) ∧ box' t⊆E ∧ horizontalSeed z t∈box' t ∧ HasACBuffer (box' t) d (horizontalSeed z t) M ∧
      (∀ p∈box' t, ContDiffAt ℝ 1 d p ∧ DifferentiableAt ℝ v p ∧ fderiv ℝ d p (d p,1)=v p ∧
          |fderiv ℝ d p (1,0)|≤P^C*δ ∧ |fderiv ℝ v p (1,0)|≤P^C*δ ∧
          |fderiv ℝ v p (d p,1)|≤P^C*δ ∧ |v p|≤P^C) ∧
      HasDerivAt (fun t => (horizontalSeed z t).1) 1 t ∧
      HasDerivAt (fun t => (horizontalSeed z t).2) 0 t ∧ 1-d (horizontalSeed z t)*0=1 ∧ |(0:ℝ)|≤1 := by
    rw [show box' t=(box t ht).carrier by exact dif_pos ht]
    exact ⟨(box t ht).isOpen_carrier,(box t ht).carrier_subset,(box t ht).mem_carrier,
      (box t ht).buffer,(box t ht).small_rates,hasDerivAt_id t,hasDerivAt_const t z,by ring,by norm_num⟩
  obtain ⟨hGeom,hFib,_,_,_,hFormat⟩ := h hP hm hδ hCP hCP' le_rfl hM C hsm E d v retained hret
    a b a b hab (horizontalSeed z) (horizontalSeed z) (fun _ => 1) (fun _ => 0)
    id continuous_id.continuousOn (bijOn_id _) (fun _ _ => rfl) box' hbox B hB hBD hBS
  let L (q : Coordinates) :=
    let p := horizontalSeed z (q 0)
    matrixMap (collarJac 1 0 (d p) (v p) (fderiv ℝ d p (1,0)) (fderiv ℝ v p (1,0)) (q 1))
  have hDet (q : Coordinates) (hq : q∈fluxRectangle a b w) :
      (1/2 : ℝ)≤(L q).det ∧ (L q).det≤3/2 := by
    let p := horizontalSeed z (q 0)
    have hX := (hGeom q hq).2.2.2.1
    simp only [zero_mul,add_zero] at hX
    change (L q).det = _ at hX
    rw [hX]
    let B := box (q 0) hq.1
    have hU := (B.small_rates p B.mem_carrier).2.2.2.1
    have hV := (B.small_rates p B.mem_carrier).2.2.2.2.1
    have hV' : |fderiv ℝ v p (1,0)|≤2*(P^C*δ) := by linarith [mul_nonneg (pow_nonneg h₀ C) hδ]
    have ht : |q 1|≤m := (abs_le.mpr ⟨hq.2.1.le,hq.2.2.le⟩).trans hw
    exact collar_det_bounds hm (by positivity) hsm hU hV' ht
  refine ⟨⟨L,fun q hq => ⟨(hGeom q hq).1,(hGeom q hq).2.1⟩,
    ?_,fun q hq => (hDet q hq).1,fun q hq => (hDet q hq).2,hFib,hFormat⟩⟩
  intro q hq
  simpa only [L,zero_mul,add_zero] using (hGeom q hq).2.2.1

theorem actual_cap_anchor_comparisons {P m τ M δ Λ L : ℝ} {K k Cf H so do' N C : ℕ}
    {ι : Type} [DecidableEq ι] {E A Ω : Set Plane} {d v : Plane → ℝ} {retained : Plane → Prop}
    {F : Plane → ℝ → ℝ} {labels : Finset ι} {rep : ι → Plane} {frame : Plane → Fin 6 → ℝ}
    (cap : PhaseCap P m τ Λ K k Cf H so do' N E Ω d v retained F labels rep)
    (hP : 2≤P) (hm : 1≤m) (hτ : 0<τ) (hτm : τ≤m) (hM : 4*m<M) (hδ : 0≤δ)
    (hSmall : P^C*δ*(2*m)≤Real.log 2) (hSmall₃ : P^C*δ*m^3≤1/16)
    (hreg : ∀ q∈E,ContDiffAt ℝ 1 d q)
    (box : ∀ q∈A,CertifiedBox P δ M C Cf E d v frame q) (hΩ : Ω⊆A)
    (hL : 1≤L) (hτL : τ≤L) {p : Plane} (hp : p∈Ω) :
    let q := horizontalSeed (midheight Ω) (project Ω F p)
    |q.2-p.2|≤L ∧ |d q-d p|≤2*P^C*L ∧ |q.1-p.1-d p*(q.2-p.2)|≤2*P^C*L^2 := by
  dsimp only
  let x := box p (hΩ hp)
  let t := midheight Ω-p.2
  obtain ⟨y,hy₀,hy,_⟩ := x.signed_trajectory hP hm hδ hSmall x.mem_carrier hM x.buffer
  obtain ⟨hTime,hF₀,hSol⟩ := cap.time p hp
  have ht : t∈window τ := abs_le.mp (hTime.le.trans (by linarith))
  have hWin : window τ⊆window (2*m) := fun _ ht => abs_le.mp ((abs_le.mpr ht).trans (by linarith))
  have hY : DirectedSolution E d p.2 1 (-τ) τ y :=
    fun u hu => ⟨x.carrier_subset (hy _ (hWin hu)).1,(hy _ (hWin hu)).2.mono hWin⟩
  have hEq := signed_solution_unique hτ.le hreg hY hSol (hy₀.trans hF₀.symm) ht
  have hPoint : point y p.2 t = horizontalSeed (midheight Ω) (project Ω F p) := by
    apply Prod.ext
    · exact hEq
    · change p.2+(midheight Ω-p.2)=midheight Ω
      ring
  have hZero : point y p.2 0=p := by simp [point,hy₀]
  have hPow : 1≤P^C := one_le_pow₀ (by linarith)
  have hNon : 0≤P^C*δ := by positivity
  obtain ⟨hSlope,hYpos⟩ := characteristic_taylor hNon
    (fun q hq => ((x.small_rates q hq).1).differentiableAt (by simp))
    (fun q hq => (x.small_rates q hq).2.1) (fun q hq => (x.small_rates q hq).2.2.1)
    (fun q hq => (x.small_rates q hq).2.2.2.2.2.1) hy t (hWin ht)
  rw [hPoint,hZero] at hSlope
  rw [hZero,hy₀,hEq] at hYpos
  have htM : |t|≤m := (abs_le.mpr ht).trans hτm
  have htL : |t|≤L := (abs_le.mpr ht).trans hτL
  have hSmall₂ : P^C*δ*|t|^2≤1/16 := by
    apply le_trans _ hSmall₃
    apply mul_le_mul_of_nonneg_left _ hNon
    exact (pow_le_pow_left₀ (abs_nonneg _) htM 2).trans
      (pow_le_pow_right₀ hm (by omega : 2≤3))
  have hSmall₄ : P^C*δ*|t|^3≤1/16 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) htM 3) hNon).trans hSmall₃
  let q := horizontalSeed (midheight Ω) (project Ω F p)
  have hZ : q.2-p.2=t := rfl
  have hV := (x.small_rates p x.mem_carrier).2.2.2.2.2.2
  have hVt : |v p*t|≤P^C*L := by
    rw [abs_mul]
    exact mul_le_mul hV htL (abs_nonneg _) (by positivity)
  have hVt₂ : |v p*t^2/2|≤P^C*L^2/2 := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hV (pow_le_pow_left₀ (abs_nonneg _) htL _) (by positivity) (by positivity)) (by norm_num)
  have h₁ := one_le_mul_of_one_le_of_one_le hPow hL
  have h₂ := one_le_mul_of_one_le_of_one_le hPow (one_le_pow₀ hL (n:=2))
  change |q.2-p.2|≤L ∧ |d q-d p|≤2*P^C*L ∧ |q.1-p.1-d p*(q.2-p.2)|≤2*P^C*L^2
  rw [hZ]
  refine ⟨htL,?_,?_⟩
  · have h := abs_add (d q-(d p+v p*t)) (v p*t)
    rw [show d q-(d p+v p*t)+v p*t=d q-d p by ring] at h
    linarith only [h,hSlope,hSmall₂,hVt,h₁]
  · have h := abs_add (q.1-(p.1+d p*t+v p*t^2/2)) (v p*t^2/2)
    rw [show q.1-(p.1+d p*t+v p*t^2/2)+v p*t^2/2=q.1-p.1-d p*t by ring] at h
    change |q.1-(p.1+d p*t+v p*t^2/2)|≤P^C*δ*|t|^3 at hYpos
    linarith only [h,hYpos,hSmall₄,hVt₂,h₂]

end

end PaperI.CommonNullAssignment
