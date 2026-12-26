import ThinUnionInner
import ThinSourceFrame
import ThinNullPhysical
import ThinUnionScale

/- ThinNullLaunch -/
/-! I759–862 and I906–918. A small-curvature witness enters the actual
lifted core with arbitrary inverse-power accuracy. The scalar envelope,
the normal order range and both shapes precede the accuracy. -/
noncomputable section
namespace PaperI.Incidence
open GaussNull FullParentCore OriginalNets ThinSource RegularSectionDifferential

def nullStart (k L J : ℕ) (d : Fin 3 → ℝ) (Q : PositiveFrame) (P : ℝ)
    (F : CoefficientSpace k) (g : Gp) (m : ℕ) (r : Gp) : Prop :=
  2 ≤ m ∧ m ≤ k/2 ∧ ‖r‖ ≤ P^L ∧
    CoreInitialPhysical F 0 Q (originalUpperAffineComp g r) (P^L) (P^L)⁻¹
      (fun i => (P^L)⁻¹*d i) (fun i => P^L*d i) ∧
    ∃ T, CoreOriginalInnerAt T F (m-1) (P^L) (P^J)⁻¹ (originalUpperAffineComp g r)

theorem null_start_uniform (k B e b D : ℕ) (hB : 2 ≤ B) :
    ∃ L : ℕ, ∀ {J N C : ℕ}, L+J ≤ N →
    ∀ {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}
      (X : BinDomain d ℓ labels P Λ fixed) (F : CoefficientSpace k) (i : ↥labels)
      (w : ChartWitness e b D C B N P (normalizedState ℓ F (fixed i.val))),
      NullChartAt w.actual.graph 0 (P^b) ((P^e)⁻¹) →
      nullStart k L J d X.frame P F (fixed i.val) w.root.m w.nullLift := by
  obtain ⟨u,inner⟩ := entry_null_inner k B e b D hB
  obtain ⟨n,norm⟩ := chart_transport_power k B e b hB
  obtain ⟨m,move⟩ := right_control k n
  let L := max (max n u) (max (m+1) (7+n*3))
  refine ⟨L,?_⟩
  intro J N C hN d ℓ labels P Λ fixed X F i w hnull
  have hp := X.base
  have h1 : 1 ≤ P := by linarith
  have hr : ‖w.nullLift‖ ≤ P^n := norm w hp _ hnull.2.1
  obtain ⟨Q,f,hQ,hf,h01,h12,hrel⟩ := X.shape i
  obtain ⟨Q',f',hphys⟩ := move.transfer (g:=fixed i.val) (H:=F) (ℓ:=ℓ) (L:=L) hp
    (by unfold L; omega) (by unfold L; omega) X.pos w.stopped hQ hf h01 h12 hrel hr
  have hu : u ≤ L := by unfold L; omega
  exact ⟨w.root.lower,w.root.upper,hr.trans (pow_le_pow_right₀ h1 (by unfold L; omega)),
    X.initial_physical hphys,inner (L:=J) w hp (by omega) hnull (P^L)
      (pow_le_pow_right₀ h1 hu) F (fixed i.val) rfl⟩

#print axioms nullStart
#print axioms null_start_uniform
end PaperI.Incidence
end

/- ThinNullAt -/
/-! I906–918. At a conditioned inner model and its original RQ frame,
the projected fiber includes this frame, its closure has the lifted buffer,
and the actual inner model admits the certified outer box. -/
noncomputable section
namespace PaperI.FullParentCore
open Set Metric FirstOrder PaperI.BoundedCharacteristic
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

theorem physical_null_admissible_core_at {k : ℕ}
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) :
    ∃ Ca Cp Cc : ℝ, 1≤Ca ∧ 1≤Cp ∧ 1≤Cc ∧
    ∃ s d : ℕ, ∀ A B : ℕ, ∃ K Cgap : ℕ, ∀ L : ℕ, L≤A → L≤B →
    ∀ (Dphys : Fin 3 → ℝ) (hDphys : ∀ i, 0<Dphys i)
      (P d₁ m₀ M τ : ℝ) (d₀ : Fin 3 → ℝ),
      2≤P → 0<d₁ → d₁≤1 → (∀ i, (Dphys i)⁻¹≤2*d₁⁻¹) →
      1≤m₀ → m₀≤M → 1+M≤P^A →
      0<τ → (P^B)⁻¹≤τ/2 → (∀ i, 0<d₀ i) →
      let H := P^L
      let a := H⁻¹
      let lo := fun i => a*d₀ i
      let hi := fun i => H*d₀ i
      let C := coreRQPositiveFrame Dphys hDphys
      let S' := rqCoreSource k C H a lo hi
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
          Af = {g | CoreInitialPhysical F 0 C g H a lo hi ∧ ∃ D, CoreOriginalInnerAt D F n H δ g} ∧
          (∃ U : Finset (MvPolynomial (Fin 6) ℝ), U.card≤s ∧
            (∀ f ∈ U, f.totalDegree≤d) ∧ PolynomialSignDetermined U Af) ∧
          (∀ p ∈ closure Af, p∈E ∧ HasLiftedACBuffer {g | originalNullFrameRows F n g} E p M) ∧
          (∀ g, CoreInitialPhysical F 0 C g H a lo hi →
            ∀ D : CoreModelDatum k, CoreOriginalInnerAt D F n H δ g →
            g ∈ Af ∧ g ∈ E ∧ HasLiftedACBuffer {z | originalNullFrameRows F n z} E g M ∧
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
              CoreInitialPhysical F 0 C z H a lo hi ∧ ∃ D, CoreOriginalInnerAt D F n H δ z) →
            (∀ b R, 2≤R → ((I.filter fun j => relativeRegion b (g j) R).card : ℝ)≤Λ*R^Ppack) →
            OriginalIndexedCorePacking Af I g r w U Λ Ppack ∧
            ∀ b R, 0≤R → R≤P^L → ((I.filter fun j =>
              relativeRegion b (originalUpperAffineComp (g j) (r j)) R).card : ℝ)≤Λ*P^((6*L+11)*Ppack) := by
  obtain ⟨Ca,Cp,Cc,ha,hp,hc,s,d,h⟩ :=
    physical_null_admissible_core_rq (k:=k) hIFT hCauchy hQE hHardt m hm hmK
  refine ⟨Ca,Cp,Cc,ha,hp,hc,s,d,?_⟩
  intro A B
  obtain ⟨K,G,hk⟩ := h A B
  refine ⟨K,G,?_⟩
  intro L hLA hLB Dphys hDphys P d₁ m₀ M τ d₀ hP hd hd1 hInv hm₀ hm₀M hMA hτ hτB hd₀
  intro H a lo hi C S' extra n δ T Ws ε Wo Q Aall
  have hP1 : 1≤P := one_le_two.trans hP
  have hH : 1≤H := one_le_pow₀ hP1
  have hH0 := zero_lt_one.trans_le hH
  have hHA : H≤P^A := pow_le_pow_right₀ hP1 hLA
  have ha0 : 0<a := inv_pos.mpr hH0
  have haB : (P^B)⁻¹ ≤ a := inv_anti₀ hH0 (pow_le_pow_right₀ hP1 hLB)
  have hlo (i : Fin 3) : 0<lo i := mul_pos ha0 (hd₀ i)
  obtain ⟨hε,hδ,hsl,hw,ht,hdw,hlo',hAll,hsel,hroot,hf⟩ :=
    hk Dphys hDphys P d₁ H m₀ M τ a lo hi hP hd hd1 hInv hH hm₀ hm₀M hHA hMA hτ hτB ha0 haB hlo extra
  refine ⟨hε,hδ,hsl,hw,ht,hdw,hlo',hAll,hsel,hroot,?_⟩
  intro F Af E
  obtain ⟨hE,hAf,hfmt,hcl,hbox,hpack⟩ := hf F
  refine ⟨hE,hAf,hfmt,hcl,?_,hpack⟩
  intro g hphys D hinner
  have hg : g ∈ Af := (Set.ext_iff.mp hAf g).mpr ⟨hphys,D,hinner⟩
  have hz := hcl g (subset_closure hg)
  exact ⟨hg,hz.1,hz.2,hbox g hg D hinner⟩

#print axioms physical_null_admissible_core_at
end PaperI.FullParentCore
end

/- ThinBoxes -/
/-! I906–918. Simultaneous lifted entry at one prescribed normal order.
The physical parameters and keys are chosen after the accuracy. The box
bounds are on the whole chart. No injectivity of an outer projection is
asserted here. -/
noncomputable section
namespace PaperI.Incidence
open Set Metric FullParentCore BoundedCharacteristic GaussNull OriginalNets CommonNullAssignment
open scoped Classical

theorem null_lifted_boxes {k B e b D : ℕ} (hB : 2 ≤ B)
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality) :
    ∃ L : ℕ, ∀ m : ℕ, 2 ≤ m → m ≤ k/2 →
    ∃ Ca Cp : ℝ, 1 ≤ Ca ∧ 1 ≤ Cp ∧ ∃ K G : ℕ, ∀ defect : ℕ, ∃ M : ℕ,
    ∀ {N C : ℕ}, M ≤ N →
    ∀ {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}
      (X : BinDomain d ℓ labels P Λ fixed),
      let H := P^L
      let a := H⁻¹
      let lo := fun i => a*d i
      let hi := fun i => H*d i
      let n := m-1
      let δ := (P^(K+(defect+11)))⁻¹
      let T := coreRQCoordinateCeiling P (d 0/4) (L+6)
      let Ws := coreSafeThresholds k X.frame H T (1+P^5) 1 a Cp lo hi
      let Wo := coreOuterEnlargement Ws (P^G)⁻¹ lo
      let Q := quantifiedSplitCoreRelation n 0 X.frame Ws H T (P^5) δ (rqCoreSource k X.frame H a lo hi)
      δ ≤ (P^defect)⁻¹ ∧ 0 < Wo.pivot ∧
      OriginalNullLocalScaleInput P P 1 (P^5) δ (1/4) 2 (1/4) 0 3 1 1 0 (K+4) 2 1 ∧
      HasCoreBorelRoots Q n 0 X.frame Ws H (P^5) ∧
      ∀ F : CoefficientSpace k,
        let E := {g | CoreOuterFrame F n 0 X.frame Wo H g}
        let A := projectionFiber (projectionDomain Q) F
        (∀ g ∈ closure A, g ∈ E ∧ HasLiftedACBuffer {z | originalNullFrameRows F n z} E g (P^5)) ∧
        ∀ (j : ↥labels) (w : ChartWitness e b D C B N P (normalizedState ℓ F (fixed j.val))),
        w.root.m = m → NullChartAt w.actual.graph 0 (P^b) ((P^e)⁻¹) →
        let g := originalUpperAffineComp (fixed j.val) w.nullLift
        ‖w.nullLift‖ ≤ H ∧ g ∈ A ∧ g ∈ E ∧
        ∃ V : CoreModelDatum k, CoreOriginalInnerAt V F n H δ g ∧
          anchoredOuterBoxCertificate V F n 0 X.frame Ws H (P^5) g ∧
          ∃ f : Fin 3 → ℝ, ∃ (β d' : OriginalComplexNullParameters → ℂ),
            OriginalModelBoxResult (originalUpperCoefficientPullback F g) V.phase n 2 V.r V.B V.gamma
              H (1+P^5) δ Ca Cp (1/2) (originalModelBoxPhysicalCenter 0 X.frame g)
              (originalModelBoxPhysicalFrame X.frame g) f a β d' ∧
            ∀ p : Plane, originalFrameModelParameters V.gamma g p ∈ ball 0 (20*(1+P^5)) →
              originalFrameModelChart g V.r V.B V.gamma β d' p ∈ E ∧
              |originalFrameModelChart g V.r V.B V.gamma β d' p 3-g 3| ≤ P^(2*(L+6)+5) ∧
              originalFrameRateControl g V.gamma d' p (P^(K+4)*δ) (P^((L+6)+2)) := by
  obtain ⟨L,enter⟩ := null_start_uniform k B e b D hB
  refine ⟨L,?_⟩
  intro m hm hmK
  obtain ⟨Ca,Cp,_,ha,hp,_,_,_,run⟩ :=
    physical_null_admissible_core_at (k:=k) hIFT hCauchy hQE hHardt m hm hmK
  obtain ⟨K,G,hK⟩ := run (L+6) (L+1)
  refine ⟨Ca,Cp,ha,hp,K,G,?_⟩
  intro defect
  refine ⟨L+(K+(defect+11)),?_⟩
  intro N C hN d ℓ labels P Λ fixed X H a lo hi n δ T Ws Wo Q
  have hP := X.base
  have h1 := one_le_two.trans hP
  have h0 := zero_lt_one.trans_le h1
  have hd := X.pos 0
  have h5 : P ≤ P^5 := le_self_pow₀ h1 (by norm_num)
  have h6 : 1+P^5 ≤ P^(L+6) := by
    apply le_trans _ (pow_le_pow_right₀ h1 (by omega : 6 ≤ L+6))
    rw [show (6:ℕ) = 5+1 by rfl,pow_succ P 5]
    linarith only [h5,hP,mul_le_mul_of_nonneg_left hP (pow_nonneg h0.le 5)]
  have ht : (P^(L+1))⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (hP.trans (le_self_pow₀ h1 (by omega)))
  obtain ⟨_,hdp,_,hwp,_,_,_,_,_,hr,hf⟩ :=
    hK L (by omega) (by omega) ℓ X.diagonal_pos P (d 0/4) P (P^5) 1 d hP
      (by positivity) (by linarith [X.upper 0]) X.inverse h1 h5 h6 zero_lt_one ht X.pos (defect+11)
  have hδ (i : ℕ) (hi : i ≤ K+(defect+11)) : δ ≤ (P^i)⁻¹ :=
    inv_anti₀ (pow_pos h0 i) (pow_le_pow_right₀ h1 hi)
  refine ⟨hδ _ (by omega),hwp,null_local_scale (K+4) hP hdp.le (hδ _ (by omega)),hr,?_⟩
  intro F E A
  obtain ⟨_,_,_,hc,hbox,_⟩ := hf F
  refine ⟨hc,?_⟩
  intro j w he hnull g
  obtain ⟨_,_,hn,hs,V,hV⟩ := enter hN X F j w hnull
  rw [he] at hV
  obtain ⟨hg,hg',_,hb,hv⟩ := hbox g hs V hV
  exact ⟨hn,hg,hg',V,hV,hb,hv⟩

#print axioms null_lifted_boxes
end PaperI.Incidence
end
