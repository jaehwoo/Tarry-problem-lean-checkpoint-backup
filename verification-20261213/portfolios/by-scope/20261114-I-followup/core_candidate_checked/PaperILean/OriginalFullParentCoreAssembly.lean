import PaperILean.OriginalFullParentCoreChart
import PaperILean.OriginalFullParentCoreCentered
import PaperILean.OriginalFullParentCoreWitness

/-! The exact pointwise outer tests and the analytic model witness at any
centered original label. Reference data and thresholds are chosen before
taking the box, and all moving frames stay on one analytic root lift. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Metric Filter PaperI.BoundedCharacteristic
open scoped Matrix Topology Classical

structure CoreModelDatum (k : ℕ) where
  phase : CoefficientSpace k
  r : ℝ
  B : ℝ
  gamma : ℝ
  lam : ℝ
  mu : ℝ

def CoreModelDatum.conditioned {k : ℕ} (D : CoreModelDatum k) (n : ℕ) (H : ℝ) : Prop :=
  D.r*D.gamma=0 ∧ |D.r|≤H ∧ |D.B|≤H ∧ |D.gamma|≤H ∧ 1/H≤|D.B| ∧
  isOriginalProfileModel D.phase D.r D.B D.gamma D.lam D.mu ∧ coefficientEuclideanNorm D.phase≤H ∧
  originalNormalPhase D.phase n 0=0 ∧ 1/H≤|originalNormalPhase D.phase (n+1) 0|

def CoreInnerModelAt {k : ℕ} (D : CoreModelDatum k) (F : CoefficientSpace k) (n : ℕ) (H δ : ℝ)
    (g : Fin 6 → ℝ) : Prop :=
  let J := originalUpperCoefficientPullback F g
  ‖g‖ ≤ H ∧ originalNullFrameRows F n g ∧ D.conditioned n H ∧
  coefficientEuclideanNorm (J-D.phase) ≤ δ ∧ originalNormalPhase J (n+1) 0 ≠ 0 ∧
  normalSecondForm J n 0 ![0,0,1] ![0,1,0] ≠ 0

def CoreLocalBox {k : ℕ} (D : CoreModelDatum k) (F : CoefficientSpace k) (n : ℕ) (H M Cp a τ : ℝ)
    (q : PhysicalSpace) (C : PositiveFrame) (e : Fin 3 → ℝ) (g : Fin 6 → ℝ) : Prop :=
  let J := originalUpperCoefficientPullback F g
  let R := 20*(1+M)
  let ρ := originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H (1+M))
  let σ := originalModelBoxSlopeRadius H
  ∀ p : Plane, p ∈ ball 0 R → ∃ u : Fin 6 → ℝ,
    algebraicBoxRoot J n D.r D.B D.gamma ρ σ p u ∧
    coefficientEuclideanNorm (originalUpperCoefficientPullback J u-D.phase) ≤ τ/2 ∧
    originalModelBoxOuterPhysicalCondition q C e J u H (1+M) Cp a ∧
    AugmentedTranslationStopped
      (1+H+τ+(1+2*originalModelBoxPhysicalFactor H (1+M))*H+
        (originalModelBoxCoefficientFactor k Cp H (1+M)*originalModelBoxPhysicalFactor H (1+M))/a)
      (originalUpperCoefficientPullback J u,originalModelBoxPhysicalCenter q C u,(originalModelBoxPhysicalFrame C u).val)

structure CoreOuterThresholds where
  defect : ℝ
  slope : ℝ
  pivot : ℝ
  center : ℝ
  matrix : ℝ
  stop : ℝ
  additionalStop : ℝ
  determinant : ℝ
  lo : Fin 3 → ℝ
  hi : Fin 3 → ℝ

def CoreOuterFrame {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H : ℝ) (g : Fin 6 → ℝ) : Prop :=
  let J := originalUpperCoefficientPullback F g
  let p := originalModelBoxPhysicalCenter q C g
  let B := originalModelBoxPhysicalFrame C g
  originalNullFrameRows F n g ∧ |g 3| ≤ W.slope ∧
  W.pivot ≤ |originalNormalPhase J (n+1) 0| ∧
  W.pivot*|originalNormalPhase J (n+1) 0| ≤ |normalSecondForm J n 0 ![0,0,1] ![0,1,0]| ∧
  (∃ D : CoreModelDatum k, D.conditioned n H ∧ coefficientEuclideanNorm (J-D.phase) ≤ W.defect) ∧
  physicalEuclideanNorm p≤W.center ∧ matrixFullHSNorm B.val≤W.matrix ∧ B.val.det=W.determinant ∧
  (∃ e : Fin 3 → ℝ, HasFrameSingularValues B e ∧ e 0≤e 1 ∧ e 1≤e 2 ∧ ∀ i, W.lo i≤e i ∧ e i≤W.hi i) ∧
  AugmentedTranslationStopped W.stop (J,p,B.val) ∧
  (∀ u : PhysicalSpace, W.additionalStop^2*physicalEuclideanNorm u^2 ≤
    coefficientEuclideanNorm (directionalCoefficientMap k u J)^2+physicalEuclideanNorm (B.val*ᵥu)^2)

def originalFrameRateControl (g : Fin 6 → ℝ) (γ : ℝ) (d : OriginalComplexNullParameters → ℂ)
    (p : Plane) (L V : ℝ) : Prop :=
  let p' := modelCenterChart (g 3) (tangentPoint g) p
  let d' := actualSlope γ (originalNullRealRestriction d)
  let v := actualZ d' d'
  |originalNullRealDs d' p'|+|originalNullRealDs v p'|+|actualZ d' v p'| ≤ L ∧ |v p'| ≤ V

theorem original_model_box_actual_outer_frame {k : ℕ} {F : CoefficientSpace k} {n N : ℕ}
    (D : CoreModelDatum k) (g : Fin 6 → ℝ) (q : PhysicalSpace) (C : PositiveFrame)
    (e : Fin 3 → ℝ) (H M δ Ca Cp τ a : ℝ) (b d : OriginalComplexNullParameters → ℂ)
    (h : OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n N D.r D.B D.gamma
      H M δ Ca Cp (τ/2) (originalModelBoxPhysicalCenter q C g) (originalModelBoxPhysicalFrame C g) e a b d)
    (hD : D.conditioned n H) (hH : 1 ≤ H) (hM : 0 < M) (hn : 1≤n) (hτ : 0 < τ)
    (W : CoreOuterThresholds) (p : Plane) (hp : p ∈ ball 0 (20*M))
    (hFull : originalModelBoxCompleteOuter (originalUpperCoefficientPullback F g) D.phase n D.r D.B D.gamma
      H M Cp τ a (originalModelBoxPhysicalCenter q C g) (originalModelBoxPhysicalFrame C g) e b d p)
    (hWin :
      τ/2 ≤ W.defect ∧ |g 3|+originalModelBoxOuterSlope H M ≤ W.slope ∧ W.pivot≤1/(2*H) ∧
      (1+originalModelBoxPhysicalFactor H M)*H≤W.center ∧ originalModelBoxPhysicalFactor H M*H≤W.matrix ∧
      C.val.det=W.determinant ∧
      (∀ i, W.lo i ≤ e i/originalModelBoxPhysicalFactor H M ∧ originalModelBoxPhysicalFactor H M*e i≤W.hi i) ∧
      W.stop=1+H+τ+(1+2*originalModelBoxPhysicalFactor H M)*H+
        originalModelBoxCoefficientFactor k Cp H M*originalModelBoxPhysicalFactor H M/a ∧
      W.additionalStop=a/(originalModelBoxCoefficientFactor k Cp H M*originalModelBoxPhysicalFactor H M))
    (hq : physicalEuclideanNorm (originalModelBoxPhysicalCenter q C g)≤H)
    (hC : matrixFullHSNorm (originalModelBoxPhysicalFrame C g).val≤H) :
    CoreOuterFrame F n q C W H (originalUpperAffineComp g (originalModelBoxActualFrame D.r D.B D.gamma b d p)) := by
  let u := originalModelBoxActualFrame D.r D.B D.gamma b d p
  let G := originalUpperCoefficientPullback F g
  let J := originalUpperCoefficientPullback G u
  let ga := originalUpperAffineComp g u
  let c := originalNullCartesianGraph D.r D.B D.gamma b
  let v := originalNullModelParameters D.gamma p
  let C' := originalModelBoxPhysicalFrame C g
  let q' := originalModelBoxPhysicalCenter q C g
  let L := originalModelBoxPhysicalFactor H M
  obtain ⟨hDef,hSl,hP,hQ,hA,hDet,hSV,hStop,ha⟩ := hWin
  have huBase : tangentPoint u = v := by
    have ht := originalModelBoxActualFrame_center D.r D.B D.gamma b d p
    exact Prod.ext (congrFun ht 1) (congrFun ht 2)
  have hr := (original_model_box_iff_frame_in_root_discs h hH hM hD.1 p hp u
    ⟨congrArg Prod.fst huBase,congrArg Prod.snd huBase⟩).mpr rfl
  have hEq : originalUpperCoefficientPullback F ga = J := (originalUpperCoefficientPullback_comp _ _ _).symm
  have hMat : (originalModelBoxPhysicalFrame C ga).val = (originalModelBoxPhysicalFrame C' u).val := by
    change C.val * originalUpperLinearMatrix ga = (C.val * originalUpperLinearMatrix g) * originalUpperLinearMatrix u
    rw [Matrix.mul_assoc]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [ga,originalUpperAffineComp,originalUpperLinearMatrix,
      Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
  have hCen : originalModelBoxPhysicalCenter q C ga = originalModelBoxPhysicalCenter q' C' u := by
    change q + C.val *ᵥ frameCenter ga = q + C.val *ᵥ frameCenter g +
      (C.val*originalUpperLinearMatrix g) *ᵥ frameCenter u
    rw [show frameCenter ga = originalUpperAffineEval g (frameCenter u) from originalComp_frameCenter g u,
      originalUpperAffineEval_eq_affinePoint,affinePoint_eq_frame,frameLinearMap_apply,Matrix.mulVec_add,
      Matrix.mulVec_mulVec,add_assoc]
    rfl
  have hPhysEq : originalModelBoxPhysicalFrame C ga = originalModelBoxPhysicalFrame C' u := Subtype.ext hMat
  have hPiv := (h.real_sheet_coframe_admissibility p (ball_subset_closedBall hp)).2.2.2.1
  obtain ⟨hCenter,hY,hZ,hD',hN0,hSlope,hMix,hdiff,hPhys,hStop'⟩ := hFull
  change u 3 = D.gamma*p.2+originalNullRealRestriction d p at hD'
  have hK : 1/(2*H) ≤ |originalNormalPhase J (n+1) 0| := by
    change 1/(2*H) ≤ |originalNormalPhase (originalUpperCoefficientPullback G u) (n+1) 0|
    rw [originalUpperCoefficientPullback_normal G u (n+1) (by omega),hCenter]
    exact hPiv
  obtain ⟨hCen',hMat',hDet',hSig',hSt⟩ := hPhys
  unfold CoreOuterFrame
  dsimp only
  change originalNullFrameRows F n ga ∧ _
  rw [hEq,hCen,hPhysEq]
  refine ⟨(originalNullFrameRows_pullback F n hn g u).mp hr.1,?_,hP.trans hK,?_,⟨D,hD,hdiff.trans hDef⟩,
    ?_,?_,?_,?_,?_,?_⟩
  · change |g 3+u 3| ≤ W.slope
    have hU : |u 3| ≤ originalModelBoxOuterSlope H M := by rwa [hD']
    exact (abs_add _ _).trans ((add_le_add_left hU _).trans hSl)
  · let R := originalModelBoxMiddleRadius M
    have hpR : p ∈ ball (0 : Plane) R := ball_subset_ball (by dsimp [R,originalModelBoxMiddleRadius]; linarith) hp
    have hCt : ContDiffAt ℝ 2 c v := modelBox_graph_contDiffAt _ _ _ R _ h.normal_analytic_middle p hpR
    have hroot : ∀ᶠ w in 𝓝 v, originalNormalPhase G n ![c w,w.1,w.2] = 0 := by
      have hV : originalNullCartesianParameters D.gamma v ∈ ball (0 : Plane) (20*M) := by
        change originalNullCartesianParameters D.gamma (originalNullModelParameters D.gamma p) ∈ _
        rwa [originalNullCartesianParameters_model]
      filter_upwards [(originalNullCartesian_hasFDerivAt D.gamma v).continuousAt.eventually
        (isOpen_ball.mem_nhds hV)] with w hw
      have hroot := (h.real_sheet_coframe_admissibility (originalNullCartesianParameters D.gamma w)
        (ball_subset_closedBall hw)).2.2.1
      rwa [cartesian_modelParameters_inverse] at hroot
    have hY₁ : frameLinearMap (originalUpperLinearMatrix u) (![0,1,0] : PhysicalSpace) = frameY u := by
      ext i; fin_cases i <;> simp [frameLinearMap_apply,originalUpperLinearMatrix,Matrix.mulVec,dotProduct,
        Fin.sum_univ_succ,frameY]
    have hZ₁ : frameLinearMap (originalUpperLinearMatrix u) (![0,0,1] : PhysicalSpace) = frameZ u := by
      ext i; fin_cases i <;> simp [frameLinearMap_apply,originalUpperLinearMatrix,Matrix.mulVec,dotProduct,
        Fin.sum_univ_succ,frameZ]
    have hC' : frameCenter u = ![c v,v.1,v.2] := by
      have h₁ : originalUpperAffineEval u 0 = frameCenter u := by
        ext i; fin_cases i <;> simp [originalUpperAffineEval,frameCenter]
      exact h₁.symm.trans hCenter
    have hm := originalNullFrame_mixed_graph G n c v u hCt hroot hC' hY (by rw [hD']; exact hZ)
    have hVal : originalUpperAffineEval u 0 = frameCenter u := by
      ext i; fin_cases i <;> simp [originalUpperAffineEval,frameCenter]
    change W.pivot*|originalNormalPhase (originalUpperCoefficientPullback G u) (n+1) 0| ≤ _
    rw [originalUpperCoefficientPullback_normal G u (n+1) (by omega),normalSecondForm_pullback G n hn,
      hVal,hZ₁,hY₁,hm,abs_mul,abs_neg]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [hD']
    exact hP.trans hMix
  · have hB : physicalEuclideanNorm (originalModelBoxPhysicalCenter q C g)+
        originalModelBoxPhysicalFactor H M*matrixFullHSNorm (originalModelBoxPhysicalFrame C g).val ≤
        H+originalModelBoxPhysicalFactor H M*H := add_le_add hq (mul_le_mul_of_nonneg_left hC
          (zero_le_one.trans (originalModelBoxPhysicalFactor_one _ _ hH hM.le)))
    rw [show H+originalModelBoxPhysicalFactor H M*H=(1+originalModelBoxPhysicalFactor H M)*H by ring] at hB
    exact hCen'.trans (hB.trans hQ)
  · exact hMat'.trans ((mul_le_mul_of_nonneg_left hC
      (zero_le_one.trans (originalModelBoxPhysicalFactor_one _ _ hH hM.le))).trans hA)
  · exact hDet'.trans (by
      change (C.val*originalUpperLinearMatrix g).det=W.determinant
      simpa [Matrix.det_mul,originalUpperLinearMatrix,Matrix.det_fin_three] using hDet)
  · obtain ⟨e',he',h01,h12,hS⟩ := hSig'
    exact ⟨e',he',h01,h12,fun i => ⟨(hSV i).1.trans (hS i).1,(hS i).2.trans (hSV i).2⟩⟩
  · rwa [hStop]
  · rwa [ha]

theorem model_box_produces_full_local_certificate (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (hCauchy : PublishedPolydiscCauchyEstimates) (k m : ℕ) :
    ∃ Ca Cp Cc : ℝ, 1 ≤ Ca ∧ 1 ≤ Cp ∧ 1 ≤ Cc ∧
    ∀ (D : CoreModelDatum k) (F : CoefficientSpace k) (g : Fin 6 → ℝ)
      (H M δ τ a : ℝ) (q : PhysicalSpace) (C : PositiveFrame) (e : Fin 3 → ℝ),
      2 ≤ m → m ≤ k/2 → 1 ≤ H → 0 ≤ M → 0 < τ → 0 < a →
      CoreInnerModelAt D F (m-1) H δ g → physicalEuclideanNorm q ≤ H → matrixFullHSNorm C.val ≤ H →
      HasFrameSingularValues C e → e 0 ≤ e 1 → e 1 ≤ e 2 →
      (∀ u : PhysicalSpace, a^2*physicalEuclideanNorm u^2 ≤ coefficientEuclideanNorm
        (directionalCoefficientMap k u (originalUpperCoefficientPullback F g))^2+physicalEuclideanNorm (C.val *ᵥ u)^2) →
      let T := originalModelBoxThreshold k (m-1) Ca Cp Cc H (1+M) (τ/2)
      0 < T ∧ (δ ≤ T →
        ∃ b d : OriginalComplexNullParameters → ℂ,
          OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase (m-1) 2 D.r D.B D.gamma
            H (1+M) δ Ca Cp (τ/2) q C e a b d ∧
          CoreLocalBox D F (m-1) H M Cp a τ q C e g ∧
          ∀ p ∈ closedBall (0 : Plane) (20*(1+M)),
            originalModelBoxCompleteOuter (originalUpperCoefficientPullback F g) D.phase (m-1)
              D.r D.B D.gamma H (1+M) Cp τ a q C e b d p) := by
  obtain ⟨Ca,Cp,Cc,hCa,hCp,hCc,hbox⟩ := original_null_model_box hIFT hCauchy k m 2
  refine ⟨Ca,Cp,Cc,hCa,hCp,hCc,?_⟩
  intro D F g H M δ τ a q C e hm hmK hH hM hτ ha hI hq hC he hE₀ hE₁ hs
  let n := m-1
  let J := originalUpperCoefficientPullback F g
  obtain ⟨_,hRows,hCond,hDef,hJn,hJm⟩ := hI
  obtain ⟨hRG,hR,hB,hγ,hBN,hProfile,hDF,hDzero,hDN⟩ := hCond
  have hZero : J = originalUpperCoefficientPullback F g := rfl
  have h0 : originalUpperAffineComp g 0 = g := by ext i; fin_cases i <;> simp [originalUpperAffineComp]
  have hJ : originalNullFrameRows J n 0 := by
    rw [hZero,originalNullFrameRows_pullback F n (by dsimp [n];omega) g,h0]
    exact hRows
  obtain ⟨c,d,hcs,hd,hc0,hd0,hc,hD⟩ := centered_model_box_germs J n hJ hJn hJm
  obtain ⟨hT,hbox'⟩ := hbox J D.phase (polyProfile D.phase) D.r D.B D.gamma D.lam D.mu 0 H (1+M) δ τ a q C e c d
    hm hmK hH (by linarith) hτ ha hRG hR hB hγ hBN (fun x => by simpa using hProfile x) hDF hDzero
    (by convert hDN using 3; dsimp [n];omega) hq hC he hE₀ hE₁ hs hcs.continuousAt hd hc0 hd0 hc hD
  refine ⟨hT,?_⟩
  intro hδ
  obtain ⟨b,d,hbd,_,_,hFull⟩ := hbox' hDef hδ
  refine ⟨b,d,hbd,?_,fun p hp => (hFull p hp).1⟩
  intro p hp
  let u := originalModelBoxActualFrame D.r D.B D.gamma b d p
  have ht : tangentPoint u = originalNullModelParameters D.gamma p := by
    have h := originalModelBoxActualFrame_center D.r D.B D.gamma b d p
    exact Prod.ext (congrFun h 1) (congrFun h 2)
  have hh := (original_model_box_iff_frame_in_root_discs hbd hH (by linarith) hRG p hp u
    ⟨congrArg Prod.fst ht,congrArg Prod.snd ht⟩).mpr rfl
  have hOut := (hFull p (ball_subset_closedBall hp)).1
  refine ⟨u,⟨congrArg Prod.fst ht,congrArg Prod.snd ht,hh.1,hh.2.1,hh.2.2⟩,?_⟩
  exact hOut.2.2.2.2.2.2.2

theorem original_core_frame_rows_closed {k : ℕ} (F : CoefficientSpace k) (n : ℕ) :
    IsClosed {g | originalNullFrameRows F n g} := by
  let Fp : MonomialIndex k → MvPolynomial (Fin 6) ℝ := fun i => MvPolynomial.C (F i)
  let x : Fin 3 → MvPolynomial (Fin 6) ℝ := ![MvPolynomial.X 2,MvPolynomial.X 4,MvPolynomial.X 5]
  let y : Fin 3 → MvPolynomial (Fin 6) ℝ := ![MvPolynomial.X 0,1,0]
  let z : Fin 3 → MvPolynomial (Fin 6) ℝ := ![MvPolynomial.X 1,MvPolynomial.X 3,1]
  let P := fun i : Fin 4 => (![originalNormalValuePolynomial Fp x n,originalNormalFirstPolynomial Fp x y n,
    originalNormalFirstPolynomial Fp x z n,originalNormalSecondPolynomial Fp x z z n] :
      Fin 4 → MvPolynomial (Fin 6) ℝ) i
  have h : IsClosed (⋂ i : Fin 4, {g | MvPolynomial.eval g (P i)=0}) := by
    apply isClosed_iInter
    intro i
    exact isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  convert h using 1
  ext g
  have hx : (fun i => MvPolynomial.eval g (x i)) = frameCenter g := by
    ext i; fin_cases i <;> simp [x,frameCenter]
  have hy : (fun i => MvPolynomial.eval g (y i)) = frameY g := by
    ext i; fin_cases i <;> simp [y,frameY]
  have hz : (fun i => MvPolynomial.eval g (z i)) = frameZ g := by
    ext i; fin_cases i <;> simp [z,frameZ]
  simp [P,Fp,originalNullFrameRows,originalNormalFirstPolynomial_eval,originalNormalSecondPolynomial_eval,
    originalNormalValuePolynomial_eval,Fin.forall_fin_succ,hx,hy,hz]

theorem model_box_derives_lifted_core_buffer {k : ℕ} {n N : ℕ}
    (F : CoefficientSpace k) (A E : Set (Fin 6 → ℝ)) (H M δ Ca : ℝ) (hn : 1 ≤ n)
    (hH : 1 ≤ H) (hM : 0 ≤ M) (hδ : modelBoxRateFactor k n Ca H (1+M)*δ ≤ 1)
    (hA : ∀ g ∈ A, originalNullFrameRows F n g ∧ ‖g‖ ≤ H ∧
      ∃ (D : CoreModelDatum k) (Cp τ a : ℝ) (q : PhysicalSpace) (C : PositiveFrame) (e : Fin 3 → ℝ)
        (b d : OriginalComplexNullParameters → ℂ),
        D.conditioned n H ∧ OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n N
          D.r D.B D.gamma H (1+M) δ Ca Cp τ q C e a b d ∧
          ∀ p, originalFrameModelParameters D.gamma g p ∈ ball 0 (20*(1+M)) →
            originalFrameModelChart g D.r D.B D.gamma b d p ∈ E) :
    ∀ p ∈ closure A, p ∈ E ∧ HasLiftedACBuffer {g | originalNullFrameRows F n g} E p M := by
  let ρ := originalModelBoxNormalRadius H (originalModelBoxNormalBound k n H (1+M))
  let σ := originalModelBoxSlopeRadius H
  let ε := min 1 (min (ρ/(1+3*H+H^2)) (σ/(1+H)))
  have hρ : 0 < ρ := by
    have hL : 1 ≤ originalModelBoxNormalBound k n H (1+M) :=
      originalModelBoxPolynomialBound_one_le k (n+2) H _ hH (by unfold originalModelBoxOuterRadius; linarith)
    unfold ρ originalModelBoxNormalRadius
    positivity
  have hσ : 0 < σ := by unfold σ originalModelBoxSlopeRadius; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  apply lifted_closure_buffer_from_open_witnesses
  refine ⟨ε/(1+2*H+H^2),by positivity,?_⟩
  intro g hg p hp
  obtain ⟨_,hgH,D,Cp,τ,a,q,C,e,b,d,hCond,hData,hOuter⟩ := hA g hg
  obtain ⟨hrγ,hr,hB,hγ,_⟩ := hCond
  have hRow : originalNullFrameRows F n p :=
    closure_minimal (fun t ht => (hA t ht).1) (original_core_frame_rows_closed F n) hp.2
  obtain ⟨hEnter,hLift⟩ := originalFrameModelChart_uniform_entry F g p hData hn hH hM hrγ hr hB hγ hgH hRow hp.1
  let E' := originalFrameModelParameters D.gamma g ⁻¹' ball 0 (20*(1+M))
  have hp' : tangentPoint p ∈ E' := by
    change dist (originalFrameModelParameters D.gamma g (tangentPoint p)) 0 < _
    rw [dist_zero_right]
    linarith only [hEnter,hM]
  refine ⟨hLift ▸ hOuter (tangentPoint p) hp',?_⟩
  have hb : AnalyticOnNhd ℂ b (ball 0 (20*(1+M))) := hData.normal_analytic_middle.mono
    (ball_subset_ball (by unfold originalModelBoxMiddleRadius; linarith))
  have hd : AnalyticOnNhd ℂ d (ball 0 (20*(1+M))) := by
    have hγt : AnalyticOnNhd ℂ (fun p : OriginalComplexNullParameters => (D.gamma : ℂ)*p.2) (ball 0 (20*(1+M))) :=
      analyticOnNhd_const.mul analyticOnNhd_snd
    convert hData.analytic_slope.sub hγt using 1
    funext t
    simp only [Pi.sub_apply,originalModelBoxComplexD]
    ring
  have hη (q : Plane) (hq : q ∈ ball (0 : Plane) (20*(1+M))) : |originalNullRealRestriction d q| ≤ 1 := by
    have hh := original_model_box_rate_bounds hData hγ hδ (originalNullModelParameters D.gamma q)
    rw [originalNullCartesianParameters_model] at hh
    exact (hh hq).1
  exact lifted_model_chart_buffer D.gamma (20*(1+M)) M (g 3) hM (originalNullRealRestriction d) hη
    (tangentPoint g) (originalFrameModelChart g D.r D.B D.gamma b d)
    (originalFrameModelChart_continuousOn _ _ _ _ _ _ _ hb hd) (fun q hq => hOuter q hq)
    (originalFrameModelChart_local_uniqueness F g hData hn hH (by linarith) hrγ)
    (fun q _ => originalFrameModelChart_slope _ _ _ _ _ _ q) hLift hEnter.le

theorem actual_core_boxes_and_closure {k : ℕ} (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (hCauchy : PublishedPolydiscCauchyEstimates) (m : ℕ) (hm : 2 ≤ m) (hmK : m ≤ k/2) :
    ∃ Ca Cp Cc : ℝ, 1 ≤ Ca ∧ 1 ≤ Cp ∧ 1 ≤ Cc ∧
    ∀ (F : CoefficientSpace k) (S : Set (Fin 6 → ℝ)) (q : PhysicalSpace) (C : PositiveFrame)
      (W : CoreOuterThresholds) (H M δ τ a : ℝ),
      1 ≤ H → 0 ≤ M → 0 < τ → 0 < a →
      δ ≤ originalModelBoxThreshold k (m-1) Ca Cp Cc H (1+M) (τ/2) →
      modelBoxRateFactor k (m-1) Ca H (1+M)*δ ≤ 1 →
      (∀ g ∈ S, physicalEuclideanNorm (originalModelBoxPhysicalCenter q C g)≤H ∧
        matrixFullHSNorm (originalModelBoxPhysicalFrame C g).val≤H ∧
        (∀ u : PhysicalSpace, a^2*physicalEuclideanNorm u^2 ≤
          coefficientEuclideanNorm (directionalCoefficientMap k u (originalUpperCoefficientPullback F g))^2+
          physicalEuclideanNorm ((originalModelBoxPhysicalFrame C g).val *ᵥ u)^2) ∧
        ∃ e : Fin 3 → ℝ, HasFrameSingularValues (originalModelBoxPhysicalFrame C g) e ∧ e 0 ≤ e 1 ∧ e 1 ≤ e 2 ∧
        τ/2 ≤ W.defect ∧ |g 3|+originalModelBoxOuterSlope H (1+M) ≤ W.slope ∧ W.pivot≤1/(2*H) ∧
        (1+originalModelBoxPhysicalFactor H (1+M))*H≤W.center ∧ originalModelBoxPhysicalFactor H (1+M)*H≤W.matrix ∧
        C.val.det=W.determinant ∧ (∀ i, W.lo i ≤ e i/originalModelBoxPhysicalFactor H (1+M) ∧
          originalModelBoxPhysicalFactor H (1+M)*e i≤W.hi i) ∧
        W.stop=1+H+τ+(1+2*originalModelBoxPhysicalFactor H (1+M))*H+
          originalModelBoxCoefficientFactor k Cp H (1+M)*originalModelBoxPhysicalFactor H (1+M)/a ∧
        W.additionalStop=a/(originalModelBoxCoefficientFactor k Cp H (1+M)*originalModelBoxPhysicalFactor H (1+M))) →
      let A := {g | g ∈ S ∧ ∃ D : CoreModelDatum k, CoreInnerModelAt D F (m-1) H δ g}
      let E := {g | CoreOuterFrame F (m-1) q C W H g}
      (∀ p ∈ closure A, p ∈ E ∧ HasLiftedACBuffer {g | originalNullFrameRows F (m-1) g} E p M) ∧
      (∀ g ∈ A, ∀ (D : CoreModelDatum k), CoreInnerModelAt D F (m-1) H δ g →
        ∃ e : Fin 3 → ℝ, ∃ b d : OriginalComplexNullParameters → ℂ,
          OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase (m-1) 2 D.r D.B D.gamma
            H (1+M) δ Ca Cp (τ/2) (originalModelBoxPhysicalCenter q C g) (originalModelBoxPhysicalFrame C g) e a b d ∧
          ∀ p : Plane, originalFrameModelParameters D.gamma g p ∈ ball 0 (20*(1+M)) →
            originalFrameModelChart g D.r D.B D.gamma b d p ∈ E ∧
            originalFrameRateControl g D.gamma d p (10*(modelBoxRateFactor k (m-1) Ca H (1+M)*δ)) (H+2)) := by
  obtain ⟨Ca,Cp,Cc,hCa,hCp,hCc,hmain⟩ := model_box_produces_full_local_certificate hIFT hCauchy k m
  refine ⟨Ca,Cp,Cc,hCa,hCp,hCc,?_⟩
  intro F S q C W H M δ τ a hH hM hτ ha hδ hSmall hWin
  dsimp only
  let A := {g | g ∈ S ∧ ∃ D : CoreModelDatum k, CoreInnerModelAt D F (m-1) H δ g}
  let E := {g | CoreOuterFrame F (m-1) q C W H g}
  let n := m-1
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hw (g : Fin 6 → ℝ) (hg : g ∈ S) (D : CoreModelDatum k) (hD : CoreInnerModelAt D F n H δ g) :
      ∃ e : Fin 3 → ℝ, ∃ b d : OriginalComplexNullParameters → ℂ,
        OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n 2 D.r D.B D.gamma
          H (1+M) δ Ca Cp (τ/2) (originalModelBoxPhysicalCenter q C g)
          (originalModelBoxPhysicalFrame C g) e a b d ∧
        ∀ p, originalFrameModelParameters D.gamma g p ∈ ball 0 (20*(1+M)) →
          originalFrameModelChart g D.r D.B D.gamma b d p ∈ E := by
    obtain ⟨hq,hC,hs,e,he,hE₀,hE₁,hW⟩ := hWin g hg
    obtain ⟨b,d,hDbox,hLocal,hFull⟩ := (hmain D F g H M δ τ a _ _ e
      hm hmK hH hM hτ ha hD hq hC he hE₀ hE₁ hs).2 hδ
    refine ⟨e,b,d,hDbox,?_⟩
    intro p hp
    exact original_model_box_actual_outer_frame D g q C e H (1+M) δ Ca Cp τ a b d hDbox hD.2.2.1
      hH (by linarith) hn hτ W _ hp (hFull _ (ball_subset_closedBall hp)) hW hq hC
  constructor
  · apply model_box_derives_lifted_core_buffer (n := n) (N := 2) F A E H M δ Ca hn hH hM hSmall
    rintro g ⟨hg,D,hD⟩
    obtain ⟨e,b,d,hbox,hOut⟩ := hw g hg D hD
    exact ⟨hD.2.1,hD.1,D,Cp,τ/2,a,originalModelBoxPhysicalCenter q C g,originalModelBoxPhysicalFrame C g,
      e,b,d,hD.2.2.1,hbox,hOut⟩
  · rintro g ⟨hg,_⟩ D hD
    obtain ⟨e,b,d,hd,hOut⟩ := hw g hg D hD
    refine ⟨e,b,d,hd,fun p hp => ⟨hOut p hp,?_⟩⟩
    exact (original_model_box_rate_bounds hd hD.2.2.1.2.2.2.1 hSmall
      (modelCenterChart (g 3) (tangentPoint g) p) hp).2

structure ChosenCoreWindows {k : ℕ} (F : CoefficientSpace k) (q : PhysicalSpace) (C : PositiveFrame)
    (g : Fin 6 → ℝ) (H R τ a Cp : ℝ) (W : CoreOuterThresholds) : Prop where
  center : physicalEuclideanNorm (originalModelBoxPhysicalCenter q C g)≤H
  matrix : matrixFullHSNorm (originalModelBoxPhysicalFrame C g).val≤H
  stop : ∀ u : PhysicalSpace, a^2*physicalEuclideanNorm u^2 ≤
    coefficientEuclideanNorm (directionalCoefficientMap k u (originalUpperCoefficientPullback F g))^2+
    physicalEuclideanNorm ((originalModelBoxPhysicalFrame C g).val *ᵥ u)^2
  shape : ∃ e : Fin 3 → ℝ, HasFrameSingularValues (originalModelBoxPhysicalFrame C g) e ∧ e 0≤e 1 ∧ e 1≤e 2 ∧
    τ/2≤W.defect ∧ |g 3|+originalModelBoxOuterSlope H R≤W.slope ∧ W.pivot≤1/(2*H) ∧
    (1+originalModelBoxPhysicalFactor H R)*H≤W.center ∧ originalModelBoxPhysicalFactor H R*H≤W.matrix ∧
    C.val.det=W.determinant ∧ (∀ i, W.lo i≤e i/originalModelBoxPhysicalFactor H R ∧
      originalModelBoxPhysicalFactor H R*e i≤W.hi i) ∧
    W.stop=1+H+τ+(1+2*originalModelBoxPhysicalFactor H R)*H+
      originalModelBoxCoefficientFactor k Cp H R*originalModelBoxPhysicalFactor H R/a ∧
    W.additionalStop=a/(originalModelBoxCoefficientFactor k Cp H R*originalModelBoxPhysicalFactor H R)

theorem actual_core_with_packing {k : ℕ} (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (hCauchy : PublishedPolydiscCauchyEstimates) (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) :
    ∃ Ca Cp Cc : ℝ, 1≤Ca ∧ 1≤Cp ∧ 1≤Cc ∧
    ∀ (F : CoefficientSpace k) (S : Set (Fin 6 → ℝ)) (q : PhysicalSpace) (C : PositiveFrame)
      (W : CoreOuterThresholds) (H m₀ M δ τ a : ℝ),
      1≤H → 1≤m₀ → m₀≤M → 0<τ → 0<a →
      δ≤originalModelBoxThreshold k (m-1) Ca Cp Cc H (1+M) (τ/2) →
      modelBoxRateFactor k (m-1) Ca H (1+M)*δ≤1 →
      (∀ g ∈ S, ChosenCoreWindows F q C g H (1+M) τ a Cp W) →
      let A := {g | g ∈ S ∧ ∃ D : CoreModelDatum k, CoreInnerModelAt D F (m-1) H δ g}
      let E := {g | CoreOuterFrame F (m-1) q C W H g}
      (∀ p ∈ closure A, p∈E ∧ HasLiftedACBuffer {g | originalNullFrameRows F (m-1) g} E p M) ∧
      (∀ j ∈ A, ∀ D : CoreModelDatum k, CoreInnerModelAt D F (m-1) H δ j →
        ∃ e : Fin 3 → ℝ, ∃ b d : OriginalComplexNullParameters → ℂ,
          OriginalModelBoxResult (originalUpperCoefficientPullback F j) D.phase (m-1) 2 D.r D.B D.gamma
            H (1+M) δ Ca Cp (τ/2) (originalModelBoxPhysicalCenter q C j) (originalModelBoxPhysicalFrame C j) e a b d ∧
          ∀ p : Plane, originalFrameModelParameters D.gamma j p ∈ ball 0 (20*(1+M)) →
            originalFrameModelChart j D.r D.B D.gamma b d p ∈ E ∧
            originalFrameRateControl j D.gamma d p (10*(modelBoxRateFactor k (m-1) Ca H (1+M)*δ)) (H+2)) ∧
      ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (g r : ι → Fin 6 → ℝ) (w : ι → ℝ)
        (T Λ : ℝ) (Cpack : ℕ), 0≤T →
        (∀ j ∈ I, ‖originalUpperAffineInv (r j)‖≤T) →
        (∀ j ∈ I, originalUpperAffineComp (g j) (r j)∈S ∧
          ∃ D, CoreInnerModelAt D F (m-1) H δ (originalUpperAffineComp (g j) (r j))) →
        (∀ b L, 2≤L → ((I.filter fun j => relativeRegion b (g j) L).card : ℝ) ≤ Λ*L^Cpack) →
        (∀ j ∈ I, originalUpperAffineComp (g j) (r j)∈A ∧ (j,w j)∈I.image (fun i => (i,w i))) ∧
        ∀ b R, 0≤R →
          ((I.filter fun j => relativeRegion b (originalUpperAffineComp (g j) (r j)) R).card : ℝ) ≤
            Λ*(3*(1+R+T+2*R*T)^3)^Cpack := by
  classical
  obtain ⟨Ca,Cp,Cc,hCa,hCp,hCc,hmain⟩ := actual_core_boxes_and_closure (k := k) hIFT hCauchy m hm hmK
  refine ⟨Ca,Cp,Cc,hCa,hCp,hCc,?_⟩
  intro F S q C W H m₀ M δ τ a hH hm₀ hM hτ ha hδ hE hW
  have h := hmain F S q C W H M δ τ a hH (by linarith) hτ ha hδ hE
    (fun g hg => ⟨(hW g hg).center,(hW g hg).matrix,(hW g hg).stop,(hW g hg).shape⟩)
  refine ⟨h.1,h.2,?_⟩
  intro ι _ I g r w T Λ Cpack hT hr hElig hpack
  refine ⟨fun j hj => ⟨hElig j hj,Finset.mem_image_of_mem _ hj⟩,?_⟩
  intro b R hR
  exact (normalizedLabel_subset_original_pack I g r b w hR hT hr hpack).1

end PaperI.FullParentCore
