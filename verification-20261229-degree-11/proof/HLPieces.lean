import HLVLong
import QuarticLog
import HLFResidual
import HLVAnchor

/-! II1592–1632. Transfer each restricted representative image to the
original affine frame, keeping the same coefficient subset. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
namespace PaperII.LRChart

theorem original_frame {P d H : ℝ} {decay : ℝ} {s : ℕ} {ℓ : Fin 3 → ℝ} {z : Gp}
    {c : PhysicalSpace} {B M : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) (hH : 0 < H)
    (hf : IncFrame.Data ℓ c B z M) (U : Set (CoefficientSpace 11))
    (hv : coefficientMeasure 11 (FollowLabel.representative ℓ z '' U) ≤
      ENNReal.ofReal ((budget P d)^s * H^(-decay))) :
    coefficientMeasure 11 (affineCoefficientMap 11 c B '' U) ≤
      ENNReal.ofReal (P^(s+3*chi 11) * H^(-decay) *
        (1+Real.log P+Real.log d⁻¹)^(s+3*chi 11)) := by
  have hb := budget_ge hP hd hd'
  have hq : 2 ≤ budget P d := hP.trans hb
  have h8 : (8:ℝ) ≤ (budget P d)^3 :=
    (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hq _)
  refine (DChart.restricted_anchor hf U).trans ?_
  refine (mul_le_mul_of_nonneg_left hv (zero_le _)).trans ?_
  have hq0 : 0 < budget P d := by linarith
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc,mul_comm _ ((budget P d)^s)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (budget P d)^(s+3*chi 11) * H^(-decay) := by
      rw [pow_add,pow_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h8 _) (by positivity))
        (by positivity)
    _ = _ := by unfold budget lg; rw [mul_pow,mul_right_comm]

#print axioms original_frame
end PaperII.LRChart
end

/-! II1592–1632. The length in the count is the length in the event.
Both an unscaled piece and a piece with dyadic exponent zero have
length one. We pay for both when bounding the original image. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.LVChart (phasePart rqPart)
open MeasureTheory
namespace PaperII.LRChart

variable {κ ρ : Type} {r a : ℕ} {P δ d : ℝ} {T : Parameters 11}
  {F : Charts T r a P δ} (A : Universal F (P^a)) (q : κ → ρ)
  (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp) (S : Set (CoefficientSpace 11))
  (sel : CoefficientSpace 11 → κ → Prop) (j : κ)

def receivedAt (H : ℝ) : Set (CoefficientSpace 11) :=
  {Y | Y ∈ S ∧ sel Y j ∧ ∃ i, receiveBin A q
    (fun w => input (FollowLabel.diagonalState (ℓ (q w)) Y) (g w)) i j ∧
    GlobalChart.length i.2 = H}

/-- A lower threshold alone suffices. This includes every length
comparable to R with comparison factor at most L. -/
def receivedAbove (L R : ℝ) : Set (CoefficientSpace 11) :=
  {Y | Y ∈ S ∧ sel Y j ∧ ∃ i, receiveBin A q
    (fun w => input (FollowLabel.diagonalState (ℓ (q w)) Y) (g w)) i j ∧
    R ≤ L * GlobalChart.length i.2}

theorem no_scale (hP : 2 ≤ P) :
    coefficientMeasure 11 (FollowLabel.representative (ℓ (q j)) (g j) ''
      FollowLabel.phases A q ℓ g j none) ≤
      ENNReal.ofReal (P^((a+1)*dimension 11)) := by
  refine (measure_mono ?_).trans
    ((FollowLabel.fixed A (ℓ (q j)) (g j) none).2.2.trans (SharpUnion.bounded hP A (g j) _))
  rintro _ ⟨Y,hY,rfl⟩
  rw [FollowLabel.phase_eq] at hY
  exact hY

theorem at_length {decay : ℝ} {s : ℕ} {H : ℝ} (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1)
    (ht : ∀ n : ℕ, coefficientMeasure 11 (rqPart A q ℓ g S sel j n) ≤
      ENNReal.ofReal ((budget P d)^s * ((2:ℝ)^n)^(-decay))) :
    coefficientMeasure 11 (FollowLabel.representative (ℓ (q j)) (g j) ''
      receivedAt A q ℓ g S sel j H) ≤
    ENNReal.ofReal ((budget P d)^(max s ((a+1)*dimension 11)+1) * H^(-decay)) := by
  let V := receivedAt A q ℓ g S sel j H
  let f := FollowLabel.representative (k := 11) (ℓ (q j)) (g j)
  let N := {Y | Y ∈ FollowLabel.phases A q ℓ g j none ∧ H = 1}
  let t := max s ((a+1)*dimension 11)
  have hp := hP.trans (budget_ge hP hd hd')
  have h1 : 1 ≤ budget P d := by linarith
  by_cases hne : V.Nonempty
  · have hex : ∃ n : ℕ, (2:ℝ)^n = H := by
      obtain ⟨Y,_,_,i,_,hi⟩ := hne
      unfold GlobalChart.length at hi
      cases he : level i.2 with
      | none => exact ⟨0, by simpa [he] using hi⟩
      | some n => exact ⟨n, by simpa [he] using hi⟩
    obtain ⟨n,rfl⟩ := hex
    have hsub : f '' V ⊆ rqPart A q ℓ g S sel j n ∪ f '' (V ∩ N) := by
      rintro _ ⟨Y,hY,rfl⟩
      obtain ⟨hS,hj,i,hi,hl⟩ := hY
      unfold GlobalChart.length at hl
      cases he : level i.2 with
      | none => exact Or.inr ⟨Y,⟨⟨hS,hj,i,hi,hl⟩,⟨⟨i,hi,he⟩,by simpa [he] using hl.symm⟩⟩,rfl⟩
      | some m =>
        have hmn : m = n := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
          (by simpa [he] using hl)
        subst m
        exact Or.inl ⟨Y,⟨hS,hj,i,hi,he⟩,rfl⟩
    have ht' : coefficientMeasure 11 (f '' (V ∩ N)) ≤
        ENNReal.ofReal ((budget P d)^t * ((2:ℝ)^n)^(-decay)) := by
      by_cases hn : (V ∩ N).Nonempty
      · obtain ⟨_,_,_,hu⟩ := hn
        rw [hu,Real.one_rpow,mul_one]
        exact (measure_mono (Set.image_mono (show V ∩ N ⊆ FollowLabel.phases A q ℓ g j none from fun _ h => h.2.1))).trans
          ((no_scale A q ℓ g j hP).trans (ENNReal.ofReal_le_ofReal
            ((pow_le_pow_left₀ (by linarith) (budget_ge hP hd hd') _).trans
              (pow_le_pow_right₀ h1 (le_max_right _ _)))))
      · rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.image_empty,measure_empty]
        exact bot_le
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add (ht n) ht').trans ?_))
    have h0 : 0 < budget P d := by linarith
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← add_mul,pow_succ]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hst := pow_le_pow_right₀ h1 (show s ≤ t from le_max_left _ _)
    exact (add_le_add hst le_rfl).trans (by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left hp (by positivity))
  · change coefficientMeasure 11 (f '' V) ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hne,Set.image_empty,measure_empty]
    exact bot_le

theorem original_tail {decay : ℝ} {s : ℕ} {H : ℝ} {c : PhysicalSpace} {B M : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) (hH : 1 ≤ H)
    (hf : IncFrame.Data (ℓ (q j)) c B (g j) M)
    (ht : ∀ n : ℕ, coefficientMeasure 11 (rqPart A q ℓ g S sel j n) ≤
      ENNReal.ofReal ((budget P d)^s * ((2:ℝ)^n)^(-decay))) :
    let C := max s ((a+1)*dimension 11)+1+3*chi 11
    coefficientMeasure 11 (affineCoefficientMap 11 c B '' receivedAt A q ℓ g S sel j H) ≤
      ENNReal.ofReal (P^C * H^(-decay) * (1+Real.log P+Real.log d⁻¹)^C) := by
  exact original_frame hP hd hd' (zero_lt_one.trans_le hH) hf _
    (at_length A q ℓ g S sel j hP hd hd' ht)

theorem original_above {R : ℝ} {s : ℕ} (w : ℕ)
    (phase : CoefficientSpace 11 → CoefficientSpace 11)
    (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) (hR : 1 ≤ R)
    (ht : ∀ H : ℝ, 1 ≤ H →
      coefficientMeasure 11 (phase '' receivedAt A q ℓ g S sel j H) ≤
      ENNReal.ofReal (P^s * H^(-(1139:ℝ)) * (1+Real.log P+Real.log d⁻¹)^s)) :
    coefficientMeasure 11 (phase '' receivedAbove A q ℓ g S sel j (P^w) R) ≤
      ENNReal.ofReal (P^(s+w*1139+1) * R^(-(1139:ℝ)) *
        (1+Real.log P+Real.log d⁻¹)^(s+w*1139+1)) := by
  refine LVChart.length_union _ (fun n => phase '' receivedAt A q ℓ g S sel j ((2:ℝ)^n))
    (s:=s) (w:=w) hP hR (lg_one hP hd hd')
    (fun n => ht ((2:ℝ)^n) (one_le_pow₀ (by norm_num))) _ ?_
  rintro _ ⟨Y,⟨hS,hsel,i,hi,h⟩,rfl⟩
  have hdya : ∃ n : ℕ, GlobalChart.length i.2 = (2:ℝ)^n := by
    unfold GlobalChart.length
    cases level i.2 with
    | none => exact ⟨0,by simp⟩
    | some n => exact ⟨n,rfl⟩
  obtain ⟨n,hn⟩ := hdya
  exact ⟨n,⟨Y,⟨hS,hsel,i,hi,hn⟩,rfl⟩,by rw [← hn]; exact h⟩

#print axioms original_above
#print axioms no_scale
#print axioms at_length
#print axioms original_tail
end PaperII.LRChart
end

/-! II1592–1632. Fibers of each receiving label are Borel.
For every original label the two estimates use the same physical frame.
The event records length itself, including both sources of length one. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.LRChart (receivedAt receivedAbove original_tail original_above)
open scoped Classical ENNReal
namespace PaperII.LVChart

theorem input_borel (ℓ : Fin 3 → ℝ) (z : Gp) :
    Measurable (fun Y : CoefficientSpace 11 => input (FollowLabel.diagonalState ℓ Y) z) := by
  have hc : Continuous (fun Y : CoefficientSpace 11 =>
      augmentedStateCoordinates 11 (FollowLabel.diagonalState ℓ Y)) := by
    refine continuous_pi ?_
    rintro (i|i|i)
    · exact (continuous_apply i).comp
        (affineCoefficientMap 11 0 (Matrix.diagonal ℓ)).continuous_of_finiteDimensional
    · exact (continuous_const : Continuous (fun _ : CoefficientSpace 11 => (0:ℝ)))
    · exact (continuous_const : Continuous (fun _ : CoefficientSpace 11 => Matrix.diagonal ℓ i.1 i.2))
  exact hc.measurable.prodMk measurable_const

theorem assigned_implies_mode {κ ρ : Type} {r N : ℕ} {K M W D : ℝ}
    {F : ∀ z : Five 11, Family z K M r N W}
    {A : Universal F D} {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {Y : CoefficientSpace 11} {i : ρ × Piece F} {j : κ}
    (h : assigned A q ℓ g Y i j) : regularBranch A (ℓ (q j)) (g j) Y := by
  obtain ⟨u,b,l⟩ := i
  exact ⟨b,A.valid_mode b l _ h.2⟩

def fixedPower (a s : ℕ) := max s ((a+1)*dimension 11)+1+3*chi 11

def PreparedRegular (m r a b v : ℕ) (τ β : ℝ) : Prop :=
  ∃ T : Parameters 11, ∃ l E s t : ℕ,
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 11)) (sel : CoefficientSpace 11 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T (PaperII.LYChart.Swap.jointAgenda 11) r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        BinCounts (ρ := RQBins.Bin ε) A P (d.val 0) 24 T.piecePower l ∧
        (∀ Y i j, assigned A q ℓ g Y i j → GlobalChart.length i.2 ≤ P^E / d.val 1) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          AugmentedTranslationStopped P (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) ∧
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 →
            ∃! i, assigned A q ℓ g Y i j)) ∧
        (∀ j i, MeasurableSet {Y | assigned A q ℓ g Y i j}) ∧
        (∀ Y i, ((Finset.univ.filter (assigned A q ℓ g Y i)).card : ℝ) ≤
          P^T.piecePower * Λ * GlobalChart.length i.2) ∧
        (∀ Y ∈ S, ∀ j : ↥J, sel Y ⟨d,j.val⟩ →
          ((P^a)⁻¹ ≤ augmentedOrbitSingularValues 11
            (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4 ↔
            ∃! i, assigned A q ℓ g Y i j)) ∧
        ∀ (j : ↥J) (R : ℝ), 1 ≤ R →
          let sel₀ := fun Y (w : ↥J) => sel Y ⟨d,w.val⟩
          let good := fun Y w => sel₀ Y w ∧ dBranch A (ℓ (q w)) (g w) Y
          let phase := affineCoefficientMap 11 (c j) (B j)
          let lg₁ := 1+Real.log P+Real.log (d.val 0)⁻¹
          coefficientMeasure 11 (phase '' receivedAt A q ℓ g S sel₀ j R) ≤
            ENNReal.ofReal (P^(fixedPower a s)*R^(-(1139:ℝ))*lg₁^(fixedPower a s)) ∧
          coefficientMeasure 11 (phase '' receivedAt A q ℓ g S good j R) ≤
            ENNReal.ofReal (P^(fixedPower a t)*R^(-(1139:ℝ))*lg₁^(fixedPower a t)) ∧
          ∀ w : ℕ,
            coefficientMeasure 11 (phase '' receivedAbove A q ℓ g S sel₀ j (P^w) R) ≤
              ENNReal.ofReal (P^(fixedPower a s+w*1139+1)*R^(-(1139:ℝ))*lg₁^(fixedPower a s+w*1139+1))

theorem prepared_regular {m r a b v : ℕ} {τ β : ℝ}
    (tail : AnchorEstimate m r a b v τ β) : PreparedRegular m r a b v τ β := by
  obtain ⟨T,l,E,s,t,hcat⟩ := tail
  refine ⟨T,l,E,s,t,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hsel J ε ℓ c B
  obtain ⟨F,A,q,g,H,hR,hf,hpack,hcnt,hcut,hcov,hvol,hgood⟩ :=
    hcat d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hsel
  refine ⟨F,A,q,g,H,hR,hf,hpack,hcnt,hcut,hcov,?_,?_,?_,?_⟩
  · intro j i
    exact hcnt.measurable q
      (fun Y w => input (FollowLabel.diagonalState (ℓ (q w)) Y) (g w)) j
      (input_borel _ _) i
  · intro Y i
    exact hcnt.count q (fun x => FollowLabel.diagonalState (ℓ x) Y) g
      Finset.univ Λ hΛ hpack i
  · intro Y hY j hj
    refine ⟨(hcov Y hY j hj).2,?_⟩
    rintro ⟨i,hi,_⟩
    obtain ⟨z,hz⟩ := assigned_implies_mode hi
    have ht := (A.legal _ _ hz).1.2.2
    simpa only [input,current,state,LinearEquiv.symm_apply_apply] using ht
  · intro j R hR' sel₀ good phase lg₁
    obtain ⟨_,_,hw⟩ := coarseDyadicShapes_admissible L hL d.val d.property
    refine ⟨original_tail A q ℓ g S sel₀ j (s:=s) (decay:=1139) hP (hw 0).1 (hw 0).2.2
      hR' (hf j) (hvol sel₀ j), original_tail A q ℓ g S good j (s:=t) (decay:=1139)
      hP (hw 0).1 (hw 0).2.2 hR' (hf j) (hgood good j (fun _ _ h => h.2)),?_⟩
    intro w
    apply original_above A q ℓ g S sel₀ j (s:=fixedPower a s) w phase hP (hw 0).1 (hw 0).2.2 hR'
    intro R' hR''
    exact original_tail A q ℓ g S sel₀ j (s:=s) (decay:=1139) hP (hw 0).1 (hw 0).2.2
      hR'' (hf j) (hvol sel₀ j)

#print axioms input_borel
#print axioms assigned_implies_mode
#print axioms prepared_regular
end PaperII.LVChart
end
