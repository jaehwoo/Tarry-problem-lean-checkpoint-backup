import SXVThreshold

/-! I1502–1514 and II1339–1360. Use the actual closed ordinary slot for the
suprema, and evaluate the normalized rates at any point of that slot. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.OriginalPiecePacking PaperI.ShellAssembly PaperI.RegularSectionDifferential
open PaperI.RegularArcExpressions PaperI.CorrectionMotion PaperI.RegularJointOrbit
open scoped Topology
namespace PaperII.SVChart

variable {K M : ℝ} {b : Five 6} {q : Fin 5 → ℝ}

def rateSpan (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 6) (e : ℕ) (I : Set ℝ) (i : Fin 6) :=
  (2:ℝ)^e * sSup ((fun y => |slotRate A j h x y i|) '' I)

def mixedSpan (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 6) (e : ℕ) (I : Set ℝ) (i : Fin 3) :=
  (2:ℝ)^e * sSup ((fun y => |extrasAt A j h x y i|) '' I)

private theorem span_of_bound {g : ℝ → ℝ} {y B H : ℝ} {I : Set ℝ} (hy : y ∈ I)
    (hH : 0 ≤ H) (hg : ∀ s ∈ I, |g s| ≤ B*|g y|) :
    Span B H (g y) (H*sSup ((fun s => |g s|) '' I)) := by
  let S := (fun s => |g s|) '' I
  have hu : B*|g y| ∈ upperBounds S := by
    rintro _ ⟨s,hs,rfl⟩
    exact hg s hs
  have hm : |g y| ∈ S := ⟨y,hy,rfl⟩
  refine ⟨mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ hm) hH,?_⟩
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (csSup_le ⟨_,hm⟩ hu) hH

variable {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count} {t : Fin ((A.T j h).n+1)}
    {x : Base 6} {r e : ℕ} {U B : ℝ} {I : Set ℝ}

theorem AllJets.rate_span (ha : AllJets A j h x r U e I) (hU : U ≤ B)
    (y : ℝ) (hy : y ∈ I) (i : Fin 6) :
    Span B ((2:ℝ)^e) (slotRate A j h x y i) (rateSpan A j h x e I i) := by
  apply span_of_bound (g:=fun s => slotRate A j h x s i) hy (by positivity)
  intro s hs
  have hb := ha.rates i y hy 0 (Nat.zero_le _) s hs
  rw [pow_zero,one_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))

theorem AllJets.mixed_span (ha : AllJets A j h x r U e I) (hU : U ≤ B)
    (y : ℝ) (hy : y ∈ I) (i : Fin 3) :
    Span B ((2:ℝ)^e) (extrasAt A j h x y i) (mixedSpan A j h x e I i) := by
  apply span_of_bound (g:=fun s => extrasAt A j h x s i) hy (by positivity)
  intro s hs
  have hb := ha.mixed i y hy 0 (Nat.zero_le _) s hs
  rw [pow_zero,one_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))

private theorem controlled_sheet (A : Sheet b K M q) (x : Base 6) (j : Fin 6)
    (hK : 1 ≤ K) : Controlled (A.F j) x (Wbound 6 b.1 K) := by
  intro g hg
  have hi : Inside b.2 b.1.index.succAbove (2*K) (atFrame (Sum.elim x g)) :=
    (A.sub j hg).1.2
  have hs : Inside b.2 b.1.index.succAbove (2*K)
      (augmentedPullback ((augmentedStateCoordinates 6).symm x) g) := by
    simpa only [atFrame,Function.comp_def,Sum.elim_inl,Sum.elim_inr] using hi
  have hk := zero_lt_one.trans_le hK
  unfold Wbound
  rw [add_mul,one_mul]
  exact ⟨fun i l => (inverse_entry hs i l).trans (le_add_of_nonneg_right (by positivity)),
    fun i => (omitted_entry hs.1 (b.2 i) b.1.index).trans (le_add_of_nonneg_left (by positivity))⟩

theorem signed_rate_bound (hest : SlotEstimate A j h t x r U e I) (hK : 1 ≤ K)
    (y : ℝ) (hy : y ∈ I) (i : Fin 6) : |slotRate A j h x y i| ≤ 1+5*(Wbound 6 b.1 K)^2 := by
  let g := path (A.F j) h x
  have hm := hest.gap hy
  have he : g =ᶠ[𝓝 y] sheetPath A j h x := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with s hs
    exact indicator_of_mem (((A.T j h).range t (A.F j).hM x).2.2 s hs) _
  have hh := sheet_body_bound (A.F j) h (A.T j h) t x (wbound_ge 6 b.1 hK)
    (controlled_sheet A x j hK) hm
  have h1 := (norm_le_pi_norm (originalAffineBodyCoordinates (g y) (deriv g y)) i).trans hh
  rw [Real.norm_eq_abs,he.self_of_nhds,he.deriv_eq] at h1
  rw [slotRate,hest.rate y hy,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr (hest.clock y hy))).mpr h1

theorem AllJets.stopped_point (ha : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (hb : b.1.index = 3) (hK : 1 ≤ K)
    (hr : 1 ≤ r) (hU0 : 0 ≤ U)
    (hB : let C := 1+5*(Wbound 6 b.1 K)^2
          C + C^2 + 2*U^2*C ≤ B)
    (y : ℝ) (hy : y ∈ I)
    (hsig : 1 ≤ B*|slotRate A j h x y 0| ∨ 1 ≤ B*|slotRate A j h x y 5| ∨
      1 ≤ B*|extrasAt A j h x y 2|) :
    StoppedPoint B ((2:ℝ)^e) (slotRate A j h x y) (extrasAt A j h x y) := by
  let a := slotRate A j h x y
  let v := extrasAt A j h x y
  let p := ratePrime A j h x y
  let C := 1+5*(Wbound 6 b.1 K)^2
  let H := (2:ℝ)^e
  have hC : 0 ≤ C := by unfold C; positivity
  have h0 : 1 ≤ H := one_le_pow₀ (by norm_num)
  have h1 : 0 < H := zero_lt_one.trans_le h0
  have h2 : 0 ≤ 2*U^2*C := by positivity
  have h3 : C + C^2 + 2*U^2*C ≤ B := hB
  have h4 : 0 ≤ C^2 := sq_nonneg C
  have haz (i : Fin 6) : |a i| ≤ C := signed_rate_bound hest hK y hy i
  have hp (i : Fin 6) : H * |p i| ≤ 2*U^2*C := by
    have hpi := ha.rates i y hy 1 hr y hy
    rw [pow_one] at hpi
    calc
      _ ≤ H * ((2*U/H)*(U*C)) := mul_le_mul_of_nonneg_left
        (hpi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (haz i) hU0)
          (by positivity))) h1.le
      _ = _ := by field_simp; ring
  have hp' (i : Fin 6) : |p i| ≤ 2*U^2*C :=
    (le_mul_of_one_le_left (abs_nonneg _) h0).trans (hp i)
  have hv0 : v 0 = a 0 + p 1 := rfl
  have hv1 : v 1 = a 5 - p 4 := rfl
  have hv2 : v 2 = a 2 - a 1*a 4 := rfl
  refine ⟨?_,fun i => (haz i).trans (by linarith only [h3,h4,h2]),?_,?_,?_,hsig⟩
  · rw [← hb]
    exact hest.normalized y hy
  · intro i
    change |v i| ≤ B
    fin_cases i
    · change |v 0| ≤ B
      rw [hv0]
      exact (abs_add_le _ _).trans (by linarith only [haz 0,hp' 1,h3,h4])
    · change |v 1| ≤ B
      rw [hv1]
      exact (abs_sub _ _).trans (by linarith only [haz 5,hp' 4,h3,h4])
    · change |v 2| ≤ B
      rw [hv2]
      have hm : |a 1*a 4| ≤ C^2 := by
        rw [abs_mul,sq]
        exact mul_le_mul (haz 1) (haz 4) (abs_nonneg _) hC
      exact (abs_sub _ _).trans (by linarith only [haz 2,hm,h3,h2])
  · change H*|a 0 - v 0| ≤ B
    rw [hv0,sub_add_cancel_left,abs_neg]
    linarith only [hp 1,hC,h3,h4]
  · change H*|a 5 - v 1| ≤ B
    rw [hv1,sub_sub_cancel]
    linarith only [hp 4,hC,h3,h4]

#print axioms AllJets.rate_span
#print axioms AllJets.mixed_span
#print axioms signed_rate_bound
#print axioms AllJets.stopped_point
#print axioms span_of_bound
#print axioms controlled_sheet
end PaperII.SVChart
end

/-! I1510–1514. Isolate the translated shear by deleting exactly the three
significant components of the field. All powers are fixed before the scale. -/
noncomputable section
open Set PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.OriginalPiecePacking
open PaperI.RegularSectionDifferential PaperI.ShellAssembly
open scoped Matrix
namespace PaperII.SVChart

def ShearLower : Prop :=
  ∀ {K : ℝ} {S : AugmentedState 6}, 0 < K → AugmentedTranslationStopped K S →
    ∀ b e : ℝ, K⁻¹ ≤ 10*(1+|e|)^6 *
      coordinateL2Norm (augmentedOrbitMatrix 6 S *ᵥ ![0,b,b*e,1,e,0])

private def sensors : ℝ :=
  1 + ‖observation 6 0‖ + ‖observation 6 2‖ + ‖observation 6 5‖

private theorem sensors_pos : 0 < sensors := by unfold sensors; positivity

private def loss : ℝ := 640 * dim 6 * sensors

private theorem loss_nonneg : 0 ≤ loss :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) sensors_pos.le

def significantExponent (g : ℕ) := ⌈loss⌉₊ + 2 + 8*g

private theorem large_power {g n : ℕ} {P : ℝ} (hP : 2 ≤ P)
    (hn : significantExponent g ≤ n) :
    loss * (P^g)^8 < P^n ∧ 4*(P^g)^3 ≤ P^n := by
  have hP1 : 1 ≤ P := by linarith
  unfold significantExponent at hn
  constructor
  · have ha : loss < (2:ℝ)^⌈loss⌉₊ := (Nat.le_ceil _).trans_lt
      (by exact_mod_cast (show ⌈loss⌉₊ < 2^⌈loss⌉₊ from Nat.lt_two_pow_self))
    have hb := ha.trans_le (pow_le_pow_left₀ (by norm_num) hP _)
    refine (mul_lt_mul_of_pos_right hb (by positivity : 0 < (P^g)^8)).trans_le ?_
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hP1 (by omega)
  · have hb : (4:ℝ) ≤ P^2 := (show (4:ℝ) ≤ 2^2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hP _)
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (P^g)^3)).trans ?_
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hP1 (by omega)

private theorem translated_shear {S : AugmentedState 6} {K V B : ℝ} {a : Gp}
    (hs : AugmentedTranslationStopped K S) (hK : K ≤ V) (hV : 1 ≤ V) (hB : 0 < B)
    (ha : a 3 = 1) (h0 : B*|a 0| ≤ 1) (h5 : B*|a 5| ≤ 1)
    (h2 : B*|a 2-a 1*a 4| ≤ 1)
    (hv : coordinateL2Norm (augmentedOrbitMatrix 6 S *ᵥ a) ≤ V / B) :
    coordinateL2Norm (augmentedOrbitMatrix 6 S *ᵥ ![0,a 1,a 1*a 4,1,a 4,0]) ≤
      dim 6 * (sensors * (V / B)) := by
  let R := augmentedOrbitMatrix 6 S
  have hV0 := zero_lt_one.trans_le hV
  apply vector_bound _ (mul_nonneg sensors_pos.le (by positivity))
  intro i
  have hcol (j : Fin 6) (d : ℝ) (hd : B*|d| ≤ 1) :
      |R i j * d| ≤ ‖observation 6 j‖ * (V/B) := by
    have hd' : |d| ≤ 1/B := (le_div_iff₀' hB).mpr hd
    rw [abs_mul]
    refine (mul_le_mul ((omitted_entry hs i j).trans
      (mul_le_mul_of_nonneg_left hK (norm_nonneg _))) hd' (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have hj : |(R *ᵥ a) i| ≤ V/B := (SampleMinorVolume.abs_le_coordinateL2Norm _ i).trans hv
  have he : (R *ᵥ ![0,a 1,a 1*a 4,1,a 4,0]) i =
      (R *ᵥ a) i - R i 0*a 0 - R i 2*(a 2-a 1*a 4) - R i 5*a 5 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,ha]
    ring
  change |(R *ᵥ ![0,a 1,a 1*a 4,1,a 4,0]) i| ≤ _
  rw [he]
  have hu := (abs_sub _ _).trans (add_le_add hj (hcol 0 _ h0))
  have ht := (abs_sub _ _).trans (add_le_add hu (hcol 2 _ h2))
  refine ((abs_sub _ _).trans (add_le_add ht (hcol 5 _ h5))).trans_eq ?_
  unfold sensors
  ring

private theorem significant_of_lower (hlow : ShearLower)
    {S : AugmentedState 6} {K V B : ℝ} {a : Gp}
    (hk : 0 < K) (hs : AugmentedTranslationStopped K S) (hK : K ≤ V)
    (hV : 1 ≤ V) (hB : loss * V^8 < B)
    (ha : a 3 = 1) (h4 : |a 4| ≤ V)
    (hv : coordinateL2Norm (augmentedOrbitMatrix 6 S *ᵥ a) ≤ V/B) :
    1 ≤ B*|a 0| ∨ 1 ≤ B*|a 5| ∨ 1 ≤ B*|a 2-a 1*a 4| := by
  by_contra! hn
  obtain ⟨h0,h5,h2⟩ := hn
  have hB' := (mul_nonneg loss_nonneg (pow_nonneg (zero_le_one.trans hV) 8)).trans_lt hB
  have h := translated_shear hs hK hV hB' ha h0.le h5.le h2.le hv
  have h1 := hlow hk hs (a 1) (a 4)
  have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity : 0 ≤ 1+|a 4|) (by linarith : 1+|a 4| ≤ 2*V) 6) (by norm_num : (0:ℝ) ≤ 10)
  have h2' := h1.trans (mul_le_mul hmul h (coordinateL2Norm_nonneg _) (by positivity))
  have h3 := (inv_anti₀ hk hK).trans h2'
  have hV' := hk.trans_le hK
  have h4' := (inv_le_iff_one_le_mul₀ hV').mp h3
  have h5' : 1 ≤ loss * V^8 / B := h4'.trans_eq (by unfold loss; ring)
  exact (not_le_of_gt hB) ((one_le_div hB').mp h5')

variable {K M U P : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {r e g n : ℕ} {I : Set ℝ}
    {C : Five 6 → ℝ}

theorem slot_significant (hest : SlotEstimate A j h t x r U e I)
    (hlow : ShearLower) (hc : ComparisonBound 6 r K U C (P^g))
    (hb : b.1.index = 3) (hK : 1 ≤ K) (hP : 2 ≤ P) (hr : 1 ≤ r)
    (hn : significantExponent g ≤ n) (hl : (P^n)^24 ≤ (2:ℝ)^e)
    (y : ℝ) (hy : y ∈ I) :
    1 ≤ P^n * |slotRate A j h x y 0| ∨ 1 ≤ P^n * |slotRate A j h x y 5| ∨
      1 ≤ P^n * |extrasAt A j h x y 2| := by
  have hs := (sheet_inside A j h t x y (hest.gap hy)).1
  have h1 : 1 ≤ P := by linarith
  have ha := hest.normalized y hy
  rw [hb] at ha
  have h4 := (signed_rate_bound hest hK y hy 4).trans (hc.speed b)
  apply significant_of_lower hlow (by linarith : 0 < 2*K) hs hc.pivot (one_le_pow₀ h1)
    (large_power hP hn).1 ha h4
  rw [hest.orbit y hy]
  have hJ := hest.output 1 hr y hy
  refine hJ.trans ?_
  have hH : P^n ≤ (2:ℝ)^e :=
    (pow_le_pow_right₀ (one_le_pow₀ h1 : 1 ≤ P^n) (by decide : 1 ≤ 24) |>.trans hl)
      |> (fun h => by simpa only [pow_one] using h)
  calc
    _ = 2*dim 6*K*(2*U)^1 / 2^e := by ring
    _ ≤ P^g / 2^e := div_le_div_of_nonneg_right (hc.output 1 hr) (by positivity)
    _ ≤ P^g / P^n := div_le_div_of_nonneg_left (by positivity) (by positivity) hH

theorem significant_width (hc : ComparisonBound 6 r K U C (P^g))
    (hP : 2 ≤ P) (hn : significantExponent g ≤ n) : U ≤ P^n := by
  have hg : g ≤ n := by unfold significantExponent at hn; omega
  exact (show U ≤ P^g by linarith [hc.comparison,show (0:ℝ) ≤ P^g by positivity]).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ P) hg)

theorem AllJets.long_stopped (ha : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I)
    (hlow : ShearLower) (hc : ComparisonBound 6 r K U C (P^g))
    (hb : b.1.index = 3) (hK : 1 ≤ K) (hP : 2 ≤ P) (hr : 1 ≤ r)
    (hU : 0 ≤ U) (hn : significantExponent g ≤ n) (hl : (P^n)^24 ≤ (2:ℝ)^e)
    (y : ℝ) (hy : y ∈ I) :
    StoppedPoint (P^n) ((2:ℝ)^e) (slotRate A j h x y) (extrasAt A j h x y) := by
  apply ha.stopped_point hest hb hK hr hU _ y hy
    (slot_significant hest hlow hc hb hK hP hr hn hl y hy)
  let L := 1 + 5*(Wbound 6 b.1 K)^2
  have hL : 0 ≤ L := by unfold L; positivity
  have h0 : L ≤ P^g := hc.speed b
  have h1 : 1 ≤ P^g := one_le_pow₀ (by linarith)
  have h2 : U ≤ P^g := by linarith [hc.comparison]
  have h3 := pow_le_pow_right₀ h1 (show 2 ≤ 3 by decide)
  have h4 := (show P^g ≤ (P^g)^2 by nlinarith only [h1])
  have h5 := pow_le_pow_left₀ hL h0 2
  have h6 : U^2*L ≤ (P^g)^3 :=
    (mul_le_mul (pow_le_pow_left₀ hU h2 2) h0 hL (by positivity)).trans_eq (by ring)
  change L + L^2 + 2*U^2*L ≤ P^n
  exact (show _ ≤ 4*(P^g)^3 by linarith only [h0,h3,h4,h5,h6]).trans (large_power hP hn).2

#print axioms slot_significant
#print axioms significant_width
#print axioms AllJets.long_stopped
#print axioms sensors_pos
#print axioms loss_nonneg
#print axioms large_power
#print axioms translated_shear
#print axioms significant_of_lower
end PaperII.SVChart
end
