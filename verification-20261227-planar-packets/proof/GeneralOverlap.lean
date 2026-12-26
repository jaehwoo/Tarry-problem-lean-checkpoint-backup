import WindowCount

/-! Supplement S595–602. The seven intervals can have any endpoint
conventions. Constants precede the scales, intervals and frequency.
The mixed pair of the quadratic midpoint and the first cubic block
is tested directly in the given product box. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open Set Retained

abbrev CoordinateBox := Fin 7 → Set ℝ

def inBox (box : CoordinateBox) (J : Raw) : Prop :=
  ∀ i, entry J i ∈ box i

def boxControl (box : CoordinateBox) (A c b : ℝ) : Prop :=
  ∀ J : Raw, sym J → inBox box J →
    highSize J.2 ≤ A ∧ (b ≤ 1/4 → c ≤ rankFull J.2) ∧
      (1/4 < b → c ≤ rankShort J.2)

def boxWindow (ann : Set (Fin 9 → ℝ)) (x : BinaryVec) (B : BinaryQuad)
    (L K : ℝ) (box : CoordinateBox) : Set (Fin 9 → ℝ) :=
  ann ∩ {ξ | let J := planarRawBinaryJetCoordinates ξ x B
             coordinateL2Norm J.1 ≤ L*K ∧ inBox box J}

theorem box_midpoint {box : CoordinateBox} {A c δ τ : ℝ} (hc : 0 < c)
    (hv : ∀ i, Convex ℝ (box i)) (he : boxControl box A c (δ/τ))
    {J J' : Raw} (hj : sym J) (hj' : sym J')
    (hu : inBox box J) (hw : inBox box J') : midpointStop (c/2) δ τ J J' := by
  let X : Raw := (J.1,midQ J J',J.2.2)
  have hs : sym X := by
    refine ⟨?_,hj.2⟩
    apply Matrix.IsSymm.ext
    intro i j
    simp only [X,midQ,hj.1.apply i j,hj'.1.apply i j]
  have hmean {S : Set ℝ} (hs : Convex ℝ S) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
      (x+y)/2 ∈ S := by
    have h := hs hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    rw [smul_eq_mul,smul_eq_mul,show (1:ℝ)/2*x+1/2*y=(x+y)/2 by ring] at h
    exact h
  have hx : inBox box X := by
    intro i
    have h := hmean (hv i) (hu i) (hw i)
    have h' := hu i
    fin_cases i <;> simp [entry,X,planarHigherJetEncode,midQ] at h h' ⊢ <;> assumption
  obtain ⟨_,hf,ht⟩ := he X hs hx
  exact ⟨fun h => (half_lt_self hc).le.trans (hf h),
    fun h => (half_lt_self hc).le.trans (ht h)⟩

theorem rank_buffer {c : ℝ} (hc : 0 < c) (A : ℝ)
    {f : High → ℝ} (hf : Continuous f) :
    ∃ d : ℝ, 0 < d ∧ ∀ X Y : High, highSize X ≤ A → highSize Y ≤ A+1 →
      ‖Y-X‖ ≤ d → c ≤ f X → c/2 ≤ f Y := by
  obtain ⟨d,hd,hs⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : High) (A+1)).uniformContinuousOn_of_continuous
      hf.continuousOn) (c/2) (half_pos hc)
  refine ⟨d/2,half_pos hd,?_⟩
  intro X Y hx hy hxy hx'
  have hball (Z : High) (hz : highSize Z ≤ A+1) : Z ∈ Metric.closedBall (0 : High) (A+1) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (high_le Z).trans hz
  have e := hs Y (hball Y hy) X (hball X (by linarith))
    (by rw [dist_eq_norm]; exact hxy.trans_lt (half_lt_self hd))
  rw [Real.dist_eq,abs_lt] at e
  linarith

def generalStop (c H K b : ℝ) : Set Raw :=
  {J | Window H K J ∧ (b ≤ 1/4 → FullStop (c/2) J) ∧
    (1/4 < b → ShortStop (c/2) J)}

theorem box_thickening (c A L B : ℝ) (hc : 0 < c) (ha : 0 < A) :
    ∃ d H : ℝ, 0 < d ∧ 0 < H ∧ 4*B+1 ≤ H/4 ∧
    ∀ {box : CoordinateBox} {b K : ℝ}, boxControl box A c b → 2 ≤ K →
      ∀ J : Raw, sym J → coordinateL2Norm J.1 ≤ L*K ∧ inBox box J →
      ‖J‖ ≤ max A L * K ∧ ‖J.2‖ ≤ max A L ∧
      ∀ Y : Raw, ‖Y-J‖ ≤ d → Y ∈ generalStop c H K b := by
  obtain ⟨s,hsp,hs1,hbuf⟩ := uniform_buffer A
  obtain ⟨f,hfp,hF⟩ := rank_buffer hc A controls_cont.2.1
  obtain ⟨t,htp,hT⟩ := rank_buffer hc A controls_cont.2.2
  let d := min s (min f t)
  have hd : 0 < d := lt_min hsp (lt_min hfp htp)
  have hd' : d ≤ 1 := (min_le_left _ _).trans hs1
  let C := max A L
  let H := max (4*(4*B+1)) (max (A+1) (Real.sqrt 2*(C+1)))
  have hC : A ≤ C := le_max_left _ _
  have hH : A+1 ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
  have hH' : Real.sqrt 2*(C+1) ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨d,H,hd,by linarith,?_,?_⟩
  · have e : 4*(4*B+1) ≤ H := le_max_left _ _
    linarith
  intro box b K he hK J hj hi
  have hp : 0 < K := by linarith
  obtain ⟨hn,hf,hs⟩ := he J hj hi.2
  have hh : ‖J.2‖ ≤ C := (high_le _).trans (hn.trans hC)
  have hl : ‖J.1‖ ≤ C*K := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (ha.le.trans hC) hp.le)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_le_sqrt_sum_sq J.1 i).trans (hi.1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le))
  refine ⟨max_le hl (hh.trans (le_mul_of_one_le_right (ha.le.trans hC) (by linarith))),hh,?_⟩
  intro Y hy
  have hdist : ‖Y.2-J.2‖ ≤ d := (le_max_right ‖(Y-J).1‖ ‖(Y-J).2‖).trans hy
  have hy₀ := (hbuf J.2 Y.2 hn (hdist.trans (min_le_left _ _))).1
  have hdt := le_min_iff.mp (hdist.trans (min_le_right s (min f t)))
  refine ⟨⟨?_,hy₀.trans hH⟩,fun u => hF _ _ hn hy₀ hdt.1 (hf u),
    fun u => hT _ _ hn hy₀ hdt.2 (hs u)⟩
  have hlin : ‖Y.1-J.1‖ ≤ d := (le_max_left ‖(Y-J).1‖ ‖(Y-J).2‖).trans hy
  have hy' : ‖Y.1‖ ≤ (C+1)*K := by
    have hh' : ‖Y.1‖ ≤ ‖J.1‖ + ‖Y.1-J.1‖ := by simpa using norm_add_le J.1 (Y.1-J.1)
    linarith
  have h := coordinateL2Norm_le_of_component_bound Y.1 ((C+1)*K)
    ((norm_nonneg _).trans hy') (fun i => by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm Y.1 i).trans hy')
  rw [Fintype.card_fin,Nat.cast_ofNat,← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right hH' hp.le)

theorem box_overlap
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    (c L A B σ : ℝ) (hc₀ : 0 < c) (ha : 0 < A) (hb : 0 ≤ B) (hσ : 0 < σ) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧
    ∀ {ι : Type} [Fintype ι]
      (δ τ K ζ : ℝ) (box : CoordinateBox) (ann : Set (Fin 9 → ℝ)) (ξ : Fin 9 → ℝ)
      (θ : ι → ℝ) (m : ι → Fin 2 → ℤ),
      (∀ i, Convex ℝ (box i)) → boxControl box A c (δ/τ) →
      0 < τ → τ ≤ 1 → δ ≤ τ → 2 ≤ K → 0 < ζ → ζ ≤ 1 →
      (∀ i, θ i ∈ Icc 0 (2*Real.pi)) →
      (∀ i j, θ i ≠ θ j → σ*τ ≤ |θ i - θ j|) →
      (∀ i j, θ i = θ j → m i = m j → i = j) →
      (∀ i, ‖actualCenter δ τ (θ i) ζ (m i)‖ ≤ B) →
      (∀ i, ξ ∈ boxWindow ann (actualCenter δ τ (θ i) ζ (m i))
        (actualFrame δ τ (θ i)) L K box) →
      (Fintype.card ι : ℝ) ≤ D * K^E / ζ^3 := by
  obtain ⟨d,H,hd,hH,hM,hth⟩ := box_thickening c A L (2*B) hc₀ ha
  obtain ⟨t,D,E,_,_,hD,hE,hc⟩ := coupled_uniform qe pc
    (ha.trans_le (le_max_left A L)) (show 0 ≤ 2*B by positivity)
    (half_pos hc₀) hH hM hσ hd
  refine ⟨D,E,hD,hE,?_⟩
  intro ι _ δ τ K ζ box ann ξ θ m hv he ht ht' hδ hK hζ hζ' hθ hs hi hp hw
  let s (i : ι) := θ i / τ
  let J (i : ι) := jet ξ τ (planarOrbitDiagonal δ τ) (state τ (s i) (mesh ζ (m i))) (s i)
  have hj (i) : sym (J i) := orbit_symmetry ξ τ (planarOrbitDiagonal δ τ) _ _
  have hu (i) : coordinateL2Norm (J i).1 ≤ L*K ∧ inBox box (J i) := by
    unfold J s
    rw [actual_jet _ _ _ _ _ _ ht]
    exact (hw i).2
  refine hc ξ (planarOrbitDiagonal δ τ) δ τ K ζ (generalStop c H K (δ/τ)) s m
    ht ht' hδ hK hζ hζ' (fun i => actual_period ht (hθ i))
    (fun i j hij => actual_separation ht (hs i j (mt (actual_eq ht).mpr hij)))
    (fun i j hij => hi i j ((actual_eq ht).mp hij))
    (fun i => actual_ranges (hp i)) (fun i => hth he hK _ (hj i) (hu i))
    (fun _ i j _ => box_midpoint hc₀ hv he (hj i) (hj j) (hu i).2 (hu j).2)
    (fun _ hfull _ hy => ⟨hy.1,hy.2.1 hfull⟩)
    (fun _ hshort _ hy => ⟨hy.1,hy.2.2 hshort⟩)

#print axioms box_midpoint
#print axioms rank_buffer
#print axioms box_thickening
#print axioms box_overlap
end PaperI.PlanarPacket.Projected
