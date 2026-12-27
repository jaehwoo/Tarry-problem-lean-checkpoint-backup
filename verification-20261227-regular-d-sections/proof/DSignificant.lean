import DStoppedPoint

/-! I1510–1514. Isolate the translated shear by deleting exactly the three
significant components of the field. All powers are fixed before the scale. -/
noncomputable section
open Set PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.OriginalPiecePacking
open PaperI.RegularSectionDifferential PaperI.ShellAssembly
open scoped Matrix
namespace PaperII.DChart

def ShearLower : Prop :=
  ∀ {K : ℝ} {S : AugmentedState 4}, 0 < K → AugmentedTranslationStopped K S →
    ∀ b e : ℝ, K⁻¹ ≤ 7*(1+|e|)^4 *
      coordinateL2Norm (augmentedOrbitMatrix 4 S *ᵥ ![0,b,b*e,1,e,0])

private def sensors : ℝ :=
  1 + ‖observation 4 0‖ + ‖observation 4 2‖ + ‖observation 4 5‖

private theorem sensors_pos : 0 < sensors := by unfold sensors; positivity

private def loss : ℝ := 112 * dim 4 * sensors

private theorem loss_nonneg : 0 ≤ loss :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) sensors_pos.le

def significantExponent (g : ℕ) := ⌈loss⌉₊ + 2 + 6*g

private theorem large_power {g n : ℕ} {P : ℝ} (hP : 2 ≤ P)
    (hn : significantExponent g ≤ n) :
    loss * (P^g)^6 < P^n ∧ 4*(P^g)^3 ≤ P^n := by
  have hP1 : 1 ≤ P := by linarith
  unfold significantExponent at hn
  constructor
  · have ha : loss < (2:ℝ)^⌈loss⌉₊ := (Nat.le_ceil _).trans_lt
      (by exact_mod_cast (show ⌈loss⌉₊ < 2^⌈loss⌉₊ from Nat.lt_two_pow_self))
    have hb := ha.trans_le (pow_le_pow_left₀ (by norm_num) hP _)
    refine (mul_lt_mul_of_pos_right hb (by positivity : 0 < (P^g)^6)).trans_le ?_
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hP1 (by omega)
  · have hb : (4:ℝ) ≤ P^2 := (show (4:ℝ) ≤ 2^2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hP _)
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (P^g)^3)).trans ?_
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hP1 (by omega)

private theorem translated_shear {S : AugmentedState 4} {K V B : ℝ} {a : Gp}
    (hs : AugmentedTranslationStopped K S) (hK : K ≤ V) (hV : 1 ≤ V) (hB : 0 < B)
    (ha : a 3 = 1) (h0 : B*|a 0| ≤ 1) (h5 : B*|a 5| ≤ 1)
    (h2 : B*|a 2-a 1*a 4| ≤ 1)
    (hv : coordinateL2Norm (augmentedOrbitMatrix 4 S *ᵥ a) ≤ V / B) :
    coordinateL2Norm (augmentedOrbitMatrix 4 S *ᵥ ![0,a 1,a 1*a 4,1,a 4,0]) ≤
      dim 4 * (sensors * (V / B)) := by
  let R := augmentedOrbitMatrix 4 S
  have hV0 := zero_lt_one.trans_le hV
  apply vector_bound _ (mul_nonneg sensors_pos.le (by positivity))
  intro i
  have hcol (j : Fin 6) (d : ℝ) (hd : B*|d| ≤ 1) :
      |R i j * d| ≤ ‖observation 4 j‖ * (V/B) := by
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
    {S : AugmentedState 4} {K V B : ℝ} {a : Gp}
    (hk : 0 < K) (hs : AugmentedTranslationStopped K S) (hK : K ≤ V)
    (hV : 1 ≤ V) (hB : loss * V^6 < B)
    (ha : a 3 = 1) (h4 : |a 4| ≤ V)
    (hv : coordinateL2Norm (augmentedOrbitMatrix 4 S *ᵥ a) ≤ V/B) :
    1 ≤ B*|a 0| ∨ 1 ≤ B*|a 5| ∨ 1 ≤ B*|a 2-a 1*a 4| := by
  by_contra! hn
  obtain ⟨h0,h5,h2⟩ := hn
  have hB' := (mul_nonneg loss_nonneg (pow_nonneg (zero_le_one.trans hV) 6)).trans_lt hB
  have h := translated_shear hs hK hV hB' ha h0.le h5.le h2.le hv
  have h1 := hlow hk hs (a 1) (a 4)
  have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity : 0 ≤ 1+|a 4|) (by linarith : 1+|a 4| ≤ 2*V) 4) (by norm_num : (0:ℝ) ≤ 7)
  have h2' := h1.trans (mul_le_mul hmul h (coordinateL2Norm_nonneg _) (by positivity))
  have h3 := (inv_anti₀ hk hK).trans h2'
  have hV' := hk.trans_le hK
  have h4' := (inv_le_iff_one_le_mul₀ hV').mp h3
  have h5' : 1 ≤ loss * V^6 / B := h4'.trans_eq (by unfold loss; ring)
  exact (not_le_of_gt hB) ((one_le_div hB').mp h5')

variable {K M U P : ℝ} {b : Five 4} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 4} {r e g n : ℕ} {I : Set ℝ}
    {C : Five 4 → ℝ}

theorem slot_significant (hest : SlotEstimate A j h t x r U e I)
    (hlow : ShearLower) (hc : ComparisonBound 4 r K U C (P^g))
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
    _ = 2*dim 4*K*(2*U)^1 / 2^e := by ring
    _ ≤ P^g / 2^e := div_le_div_of_nonneg_right (hc.output 1 hr) (by positivity)
    _ ≤ P^g / P^n := div_le_div_of_nonneg_left (by positivity) (by positivity) hH

theorem significant_width (hc : ComparisonBound 4 r K U C (P^g))
    (hP : 2 ≤ P) (hn : significantExponent g ≤ n) : U ≤ P^n := by
  have hg : g ≤ n := by unfold significantExponent at hn; omega
  exact (show U ≤ P^g by linarith [hc.comparison,show (0:ℝ) ≤ P^g by positivity]).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ P) hg)

theorem AllJets.long_stopped (ha : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I)
    (hlow : ShearLower) (hc : ComparisonBound 4 r K U C (P^g))
    (hb : b.1.index = 3) (hK : 1 ≤ K) (hP : 2 ≤ P) (hr : 1 ≤ r)
    (hU : 0 ≤ U) (hn : significantExponent g ≤ n) (hl : (P^n)^24 ≤ (2:ℝ)^e)
    (y : ℝ) (hy : y ∈ I) :
    StoppedPoint (P^n) ((2:ℝ)^e) (slotRate A j h x y) (extrasAt A j h x y) := by
  apply ha.stopped_point hest hb hK hr hU _ y hy
    (slot_significant hest hlow hc hb hK hP hr hn hl y hy)
  let L := 1 + 5*(Wbound 4 b.1 K)^2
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
end PaperII.DChart
