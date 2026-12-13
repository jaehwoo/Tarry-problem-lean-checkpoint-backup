import PaperILean.OriginalFullParentCoreSplitAssembly
import PaperILean.OriginalFullParentCoreQuantitativeWindows
import PaperILean.OriginalFullParentCoreRootSelection

/-! Paper I, I906–918. The selected branch stays on the original RQ orbit.
The absolute coordinate ceiling in its ambient closure is derived from the
physical window, while the defect and the local rate constants are independent
of the least physical scale. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Metric FirstOrder PaperI.BoundedCharacteristic
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

theorem core_split_rate_power {k n K A : ℕ} {P H M Ca δ : ℝ}
    (hP : 2≤P) (hH : H≤P^A) (hδ : 0≤δ)
    (hF : modelBoxRateFactor k n Ca H (1+M)≤P^K)
    {g : Fin 6 → ℝ} {γ : ℝ} {d : OriginalComplexNullParameters → ℂ} {p : Plane}
    (h : originalFrameRateControl g γ d p (10*(modelBoxRateFactor k n Ca H (1+M)*δ)) (H+2)) :
    originalFrameRateControl g γ d p (P^(K+4)*δ) (P^(A+2)) := by
  have hP' : 0<P := by linarith
  have h10 : (10:ℝ)≤P^4 := (show (10:ℝ)≤2^4 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hP 4)
  have hUpper : 10*(modelBoxRateFactor k n Ca H (1+M)*δ)≤P^(K+4)*δ := by
    calc
      _ ≤ 10*(P^K*δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF hδ) (by norm_num)
      _ ≤ P^4*(P^K*δ) := mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = _ := by rw [pow_add]; ring
  have hAP : 1≤P^A := one_le_pow₀ (by linarith)
  have hi : (4:ℝ)≤P^2 := (show (4:ℝ)=2^2 by norm_num).le.trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hP 2)
  have hV : H+2≤P^(A+2) := by
    rw [pow_add]
    calc
      H+2 ≤ 4*P^A := by linarith
      _ ≤ P^2*P^A := mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := mul_comm _ _
  exact ⟨h.1.trans hUpper,h.2.trans hV⟩

theorem core_relative_slope_power {P H R : ℝ} (A : ℕ)
    (hP : 2≤P) (hR : 0≤R) (hHb : H≤P^A) (hRb : R≤P^A) :
    originalModelBoxOuterSlope H R≤P^(2*A+5) := by
  let X := P^A
  have hX : 1≤X := one_le_pow₀ (by linarith)
  have h32 : (32:ℝ)≤P^5 := (show (32:ℝ)=2^5 by norm_num).le.trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hP 5)
  have hX2 : 1≤X^2 := one_le_pow₀ hX
  simp only [originalModelBoxOuterSlope]
  calc
    H*(20*R)+1 ≤ 20*X^2+1 := by
      have h := mul_le_mul hHb hRb hR (by linarith : 0≤X)
      nlinarith only [h]
    _ ≤ 32*X^2 := by linarith
    _ ≤ P^5*X^2 := mul_le_mul_of_nonneg_right h32 (sq_nonneg X)
    _ = P^(2*A+5) := by rw [pow_add,Nat.mul_comm 2 A,pow_mul]; dsimp [X]; ring

theorem core_relative_pack_power {ι : Type} [DecidableEq ι]
    (I : Finset ι) (g r : ι → Fin 6 → ℝ) (w : ι → ℝ) (A : Set (Fin 6 → ℝ))
    {P U Λ : ℝ} {Ppack L : ℕ} (hP : 2≤P) (hU : 0≤U) (hUb : U≤P^L)
    (hOrig : ∀ b R, 2≤R → ((I.filter fun j => relativeRegion b (g j) R).card : ℝ)≤Λ*R^Ppack)
    (hPack : OriginalIndexedCorePacking A I g r w U Λ Ppack) (b : Fin 6 → ℝ)
    {R : ℝ} (hR : 0≤R) (hRb : R≤P^L) :
    ((I.filter fun j => relativeRegion b (originalUpperAffineComp (g j) (r j)) R).card : ℝ)≤
      Λ*P^((6*L+11)*Ppack) := by
  have hP' : 0<P := by linarith
  let X := P^L
  have hX : 1≤X := one_le_pow₀ (by linarith)
  have hX2 : 1≤X^2 := one_le_pow₀ hX
  have hX₂ : X≤X^2 := by nlinarith only [hX,mul_nonneg (by linarith : 0≤X) (by linarith : 0≤X-1)]
  have hRU : R*U≤X*X := mul_le_mul hRb hUb hU (by linarith)
  have hB : 1+R+U+2*R*U ≤ 5*X^2 := by
    nlinarith only [hRb,hUb,hX2,hX₂,hRU]
  have h8 : (5:ℝ)≤P^3 := (show (5:ℝ)≤2^3 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hP 3)
  have h4 : (3:ℝ)≤P^2 := (show (3:ℝ)≤2^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hP 2)
  have hB' : 1+R+U+2*R*U ≤ P^(2*L+3) := by
    calc
      _ ≤ 5*X^2 := hB
      _ ≤ P^3*X^2 := mul_le_mul_of_nonneg_right h8 (sq_nonneg X)
      _ = _ := by rw [pow_add,Nat.mul_comm 2 L,pow_mul]; dsimp [X]; ring
  have hBpos : 0≤1+R+U+2*R*U := by positivity
  have hBound : 3*(1+R+U+2*R*U)^3≤P^(6*L+11) := by
    calc
      _ ≤ P^2*(P^(2*L+3))^3 := mul_le_mul h4 (pow_le_pow_left₀ hBpos hB' 3) (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hΛ : 0≤Λ := nonneg_of_mul_nonneg_right
    (by rw [mul_comm]; exact (Nat.cast_nonneg _).trans (hOrig 0 2 le_rfl))
    (by positivity : 0<(2:ℝ)^Ppack)
  refine (hPack.2 b R hR).trans ?_
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBound _) hΛ

/-- The complete original normalized null core at one fixed, selected
first-order family of inner branches. The branch parameterization and the
original indexed family are retained on their fixed RQ base orbit. -/
theorem original_null_admissible_core_rq {k : ℕ} {param : Type} [Fintype param]
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    (m : ℕ) (hm : 2≤m) (hmK : m≤k/2)
    (S : Set ((param ⊕ (MonomialIndex k ⊕ Fin 6)) → ℝ))
    (hS : (univ : Set ℝ).Definable Language.ring S) :
    ∃ Ca Cp Cc : ℝ, 1≤Ca ∧ 1≤Cp ∧ 1≤Cc ∧
    ∃ s d : ℕ, ∀ A B : ℕ, ∃ K Cgap : ℕ,
    ∀ (a₀ : param → ℝ) (Dphys : Fin 3 → ℝ) (hDphys : ∀ i, 0<Dphys i)
      (P d₁ H m₀ M τ a : ℝ) (lo hi : Fin 3 → ℝ),
      2≤P → 0<d₁ → d₁≤1 → (∀ i, (Dphys i)⁻¹≤2*d₁⁻¹) →
      1≤H → 1≤m₀ → m₀≤M → H≤P^A → 1+M≤P^A →
      0<τ → (P^B)⁻¹≤τ/2 → 0<a → (P^B)⁻¹≤a → (∀ i, 0<lo i) →
      let C := coreRQPositiveFrame Dphys hDphys
      let S' := {x | Sum.elim a₀ x ∈ S}
      (∀ F g, Sum.elim F g ∈ S' → CoreInitialPhysical F 0 C g H a lo hi) →
      ∀ extra : ℕ,
      let n := m-1
      let δ := (P^(K+extra))⁻¹
      let T := coreRQCoordinateCeiling P d₁ A
      let Ws := coreSafeThresholds k C H T (1+M) τ a Cp lo hi
      let ε := (P^Cgap)⁻¹
        let Wo := coreOuterEnlargement Ws ε lo
        let Q := quantifiedSplitCoreRelation n 0 C Ws H T M δ S'
        let Aall := projectionDomain Q
        0<ε ∧ 0<δ ∧ CoreWindowSlack Ws Wo ε lo ∧ 0<Wo.pivot ∧ 0<Wo.additionalStop ∧
        Wo.defect≤τ ∧ (∀ i, 0<Wo.lo i) ∧
        (univ : Set ℝ).Definable Language.ring Aall ∧
        (∃ select : Aall → (ModelDatumIndex k → ℝ), Measurable select ∧
          ∀ p : Aall, Sum.elim p.val (select p) ∈ Q) ∧
        HasCoreBorelRoots Q n 0 C Ws H M ∧
        ∀ F : CoefficientSpace k,
          let Af := projectionFiber Aall F
          let E := {g | CoreOuterFrame F n 0 C Wo H g}
          (univ : Set ℝ).Definable Language.ring E ∧
          Af = {g | Sum.elim F g ∈ S' ∧ ∃ D, CoreOriginalInnerAt D F n H δ g} ∧
          (∃ U : Finset (MvPolynomial (Fin 6) ℝ), U.card≤s ∧
            (∀ f ∈ U, f.totalDegree≤d) ∧ PolynomialSignDetermined U Af) ∧
          (∀ p ∈ closure Af, p∈E ∧ HasLiftedACBuffer {g | originalNullFrameRows F n g} E p M) ∧
          (∀ g ∈ Af, ∀ D : CoreModelDatum k, CoreOriginalInnerAt D F n H δ g →
            anchoredOuterBoxCertificate D F n 0 C Ws H M g ∧
            ∃ e : Fin 3 → ℝ, ∃ (b d : OriginalComplexNullParameters → ℂ),
              OriginalModelBoxResult (originalUpperCoefficientPullback F g) D.phase n 2 D.r D.B D.gamma
                H (1+M) δ Ca Cp (τ/2) (originalModelBoxPhysicalCenter 0 C g)
                (originalModelBoxPhysicalFrame C g) e a b d ∧
              ∀ p : Plane, originalFrameModelParameters D.gamma g p ∈ ball 0 (20*(1+M)) →
                originalFrameModelChart g D.r D.B D.gamma b d p ∈ E ∧
                |originalFrameModelChart g D.r D.B D.gamma b d p 3-g 3|≤P^(2*A+5) ∧
                originalFrameRateControl g D.gamma d p (P^(K+4)*δ) (P^(A+2))) ∧
          ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (g r : ι → Fin 6 → ℝ) (w : ι → ℝ)
            (U Λ : ℝ) (Ppack L : ℕ), 0≤U → U≤P^L →
            (∀ j ∈ I, ‖originalUpperAffineInv (r j)‖≤U) →
            (∀ j ∈ I, let z := originalUpperAffineComp (g j) (r j)
              Sum.elim F z ∈ S' ∧ ∃ D, CoreOriginalInnerAt D F n H δ z) →
            (∀ b R, 2≤R → ((I.filter fun j => relativeRegion b (g j) R).card : ℝ)≤Λ*R^Ppack) →
            OriginalIndexedCorePacking Af I g r w U Λ Ppack ∧
            ∀ b R, 0≤R → R≤P^L → ((I.filter fun j =>
              relativeRegion b (originalUpperAffineComp (g j) (r j)) R).card : ℝ)≤Λ*P^((6*L+11)*Ppack) := by
  obtain ⟨Ca,Cp,Cc,hCa,hCp,hCc,hMain⟩ := original_null_core_split_assemble (k:=k) hIFT hCauchy hQE hHardt m hm hmK
  obtain ⟨s,d,hFormat⟩ := original_core_uniform_split_format hQE (m-1) S hS
  refine ⟨Ca,Cp,Cc,hCa,hCp,hCc,s,d,?_⟩
  intro A B
  obtain ⟨K,hK⟩ := original_model_box_rate_tolerance (k:=k) (n:=m-1) Ca Cp Cc hCa hCp hCc A B
  obtain ⟨Cgap,hGap⟩ := core_quantitative_window_gap k Cp hCp A B
  refine ⟨K,Cgap,?_⟩
  intro a₀ Dphys hDphys P d₁ H m₀ M τ a lo hi hP hd₁ hdThin hInv hH hm₀ hM hHpow hMpow hτ hτPow ha haPow hLo
  intro C S' hS' extra
  let n := m-1
  let δ := (P^(K+extra))⁻¹
  let T := coreRQCoordinateCeiling P d₁ A
  let Ws := coreSafeThresholds k C H T (1+M) τ a Cp lo hi
  let ε := (P^Cgap)⁻¹
  have hM' : 0≤M := by linarith
  have hP' : 0<P := by linarith
  have hTp : 0≤T := by dsimp [T,coreRQCoordinateCeiling]; positivity
  obtain ⟨_,hδ₀,hSmall₀⟩ := hK P H M τ hP hH hM' hHpow hMpow hτPow
  have hPK : 0<P^K := by positivity
  have hdPos : 0<δ := by dsimp [δ]; positivity
  have hδle : δ≤(P^K)⁻¹ := inv_anti₀ hPK
    (pow_le_pow_right₀ (by linarith : 1≤P) (Nat.le_add_right K extra))
  have hδ := hδle.trans hδ₀
  have hF : modelBoxRateFactor k n Ca H (1+M)≤P^K := by
    rw [← div_eq_mul_inv] at hSmall₀
    simpa only [one_mul] using (div_le_iff₀ hPK).mp hSmall₀
  have hSmall : modelBoxRateFactor k n Ca H (1+M)*δ≤1 := by
    refine (mul_le_mul_of_nonneg_right hF hdPos.le).trans ?_
    exact (mul_le_mul_of_nonneg_left hδle hPK.le).trans_eq (mul_inv_cancel₀ hPK.ne')
  obtain ⟨hε,hετ,hεp,hεs,hεL⟩ := hGap P H (1+M) τ a hP hH (by linarith) hHpow hMpow hτPow haPow
  obtain ⟨hStop,hMargin,hPivot,hOS,hOuterDefect,hOuterShape⟩ := core_fixed_windows_of_margin k C H T (1+M) τ a Cp
    lo hi hH (by linarith) hτ ha hCp hLo hετ hεp hεs hεL
  let Wo := coreOuterEnlargement Ws ε lo
  have hWp : 0≤Ws.pivot := by change 0≤1/(2*H); positivity
  have hW (F : CoefficientSpace k) (g : Fin 6 → ℝ) (hg : Sum.elim F g ∈ S') :
      ‖g‖≤T ∧ ChosenCoreWindows F 0 C g H (1+M) τ a Cp Ws := by
    have hInit := hS' F g hg
    obtain ⟨_,hgT,hg3⟩ := core_rq_coordinate_ceiling Dphys hDphys A hP hd₁ hdThin hInv hHpow g
      hInit.center hInit.matrix
    exact ⟨hgT,core_safe_thresholds_contain_from_inner hH (by linarith) hg3 hInit⟩
  obtain ⟨hDef,hSelect,hAux⟩ := hMain 0 C Ws Wo H T m₀ M δ τ a ε lo S'
    hH hTp hm₀ hM hτ ha hStop hWp hε hMargin hOS.le hδ hSmall
    (coreSplit_parameter_definable hS a₀) hW
  have hOuterStop : 2≤Wo.stop := by linarith only [hStop,hMargin.stop,hε]
  have hOuter := coreOuterFrame_definable (k:=k) n 0 C Wo H hOuterStop hPivot.le
  have hRootChoice := quantifiedSplitCore_borel_roots hQE hHardt n 0 C Ws H T M δ hStop hWp S'
  refine ⟨hε,hdPos,hMargin,hPivot,hOS,hOuterDefect,hOuterShape,hDef,hSelect,hRootChoice,?_⟩
  intro F
  obtain ⟨hEq,hClos,hBox,hFamily⟩ := hAux F
  refine ⟨coreSplit_parameter_definable hOuter F,hEq,?_,hClos,?_,?_⟩
  · have hEq' : {g | Sum.elim F g ∈ S' ∧ ∃ D, CoreOriginalInnerAt D F n H δ g} =
        {g | Sum.elim a₀ (Sum.elim F g) ∈ S ∧
          ∃ D, CoreInnerModelWithAbsoluteBound D F n H T δ g} := by
      ext g
      constructor
      · rintro ⟨hg,D,hD⟩
        exact ⟨hg,D,coreInner_split_iff.mpr ⟨(hW F g hg).1,hD⟩⟩
      · rintro ⟨hg,D,hD⟩
        exact ⟨hg,D,(coreInner_split_iff.mp hD).2⟩
    have hFiber : projectionFiber (projectionDomain (quantifiedSplitCoreRelation n 0 C Ws H T M δ S')) F = _ :=
      hEq.trans hEq'
    change ∃ U : Finset (MvPolynomial (Fin 6) ℝ), U.card≤s ∧ (∀ f ∈ U, f.totalDegree≤d) ∧
      PolynomialSignDetermined U (projectionFiber (projectionDomain (quantifiedSplitCoreRelation n 0 C Ws H T M δ S')) F)
    rw [hFiber]
    exact hFormat a₀ H T δ hH hTp F
  · intro g hg D hD
    obtain ⟨hCert,e,b,d,hResult,hOut⟩ := hBox g hg D hD
    refine ⟨hCert,e,b,d,hResult,?_⟩
    intro p hp
    obtain ⟨hE,hSlope,hRate⟩ := hOut p hp
    exact ⟨coreOuterFrame_preannounced_margin hε hMargin (by linarith) hOS.le hE,
      hSlope.trans (core_relative_slope_power A hP (by linarith) hHpow hMpow),
      core_split_rate_power hP hHpow hdPos.le hF hRate⟩
  · intro ι _ I g r w U Λ Ppack L hU hUb hr hElig hOrig
    have hPack := hFamily I g r w U Λ Ppack hU hr hElig hOrig
    exact ⟨hPack,fun b R hR hRb => core_relative_pack_power _ _ _ _ _ hP hU hUb hOrig hPack b hR hRb⟩

end PaperI.FullParentCore
