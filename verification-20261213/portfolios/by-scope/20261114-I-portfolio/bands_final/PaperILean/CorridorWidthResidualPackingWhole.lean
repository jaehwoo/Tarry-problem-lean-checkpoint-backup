import PaperILean.CorridorBandModelPacking

/-! Paper I `geo:bands-packing`, lines 1113–1138.

The only independent qualitative inputs are the four named published
semialgebraic interfaces. The selected regular field is jointly semialgebraic
and continuous on the original outer branch. Its size and horizontal
derivative need only be bounded on the actual original core. Local model-box
area and original affine packing are explicit source hypotheses.
-/

namespace PaperI.CorridorBands

open Set MeasureTheory Classical
open PaperI.BoundedCharacteristic PaperI.ShortProjectionCaps

noncomputable section

def AssignedBandLabels {ι : Type*} [DecidableEq ι] (L : Finset ι)
    (center : ι → Plane) (C : Set Plane) : Finset ι := L.filter fun i => center i ∈ C

def BandCorridorEstimates {ι : Type} [DecidableEq ι] {C E : Set Plane} {d : Plane → ℝ}
    {wstar c CP τ T U : ℝ} (W : ActualBandedCorridor C E d wstar c CP τ T U)
    (L : Finset ι) (center : ι → Plane) (P Λ : ℝ) (k : ℕ) : Prop :=
  let H := W.b-W.a
  let ℓ := actualCorridorLength d W.a W.b W.left W.right
  let perimeter := actualCorridorPerimeter d W.a W.b W.left W.right
  coframeLength d (corridorSide W.a (corridorMid W.left W.right)) H = ℓ ∧
    ℓ ≤ P^k*T^2 ∧
    volume.real C + perimeter ≤ P^k*(ℓ + W.w₀ + H*W.w₀) ∧
    ((AssignedBandLabels L center C).card : ℝ) ≤ P^k*Λ*(1+volume.real C+perimeter)

def BandArcEstimates {ι : Type} [DecidableEq ι] {C E : Set Plane} {d : Plane → ℝ}
    (W : ActualBandArc C E d) (L : Finset ι) (center : ι → Plane) (P Λ : ℝ) (k : ℕ) : Prop :=
  ((AssignedBandLabels L center C).card : ℝ) ≤ P^k*Λ*(1+coframeLength d W.path W.duration)

private theorem closed_core_field_bound {A E : Set Plane} {d : Plane → ℝ} {T : ℝ}
    (hAE : closure A ⊆ E) (hd : ContinuousOn d E) (h : ∀ p ∈ A, |d p| ≤ T) :
    ∀ p ∈ closure A, |d p| ≤ T := by
  have hm : MapsTo d A (Icc (-T) T) := fun p hp => abs_le.mp (h p hp)
  have hc := hm.closure_of_continuousOn (hd.mono hAE)
  rw [isClosed_Icc.closure_eq] at hc
  exact fun p hp => abs_le.mpr (hc hp)

private theorem fixed_factor_absorb (K : ℝ) : ∃ n : ℕ, K ≤ (2:ℝ)^n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt K (show (1:ℝ) < 2 by norm_num)
  exact ⟨n,hn.le⟩

private theorem polynomial_corridor_bounds {ι : Type} [DecidableEq ι] {C E : Set Plane}
    {d : Plane → ℝ} {wstar c CP τ T P Λ : ℝ} {L : Finset ι}
    {center : ι → Plane} {orig : ι → AffineMatrix} {u r a f k n : ℕ}
    (hP : 2 ≤ P) (h₁ : u+4 ≤ n) (h₂ : f*k+max r a+2 ≤ n)
    (model : BandModelNeighborhoods L center orig E d P r a f)
    (original : OriginalPacking L orig Λ k)
    (W : ActualBandedCorridor C E d wstar c CP τ T (P^u)) :
    BandCorridorEstimates W L center P Λ n := by
  have hp : 0 ≤ P := by linarith
  have hp' : 1 ≤ P := by linarith
  have hP₁ : (4 : ℝ) ≤ P^n := (show (4:ℝ) = 2^2 by norm_num) ▸
    (pow_le_pow_left₀ (by norm_num) hP 2).trans (pow_le_pow_right₀ hp' (by omega))
  have hP₂ : (12 : ℝ) ≤ P^n := by
    have hh : (16 : ℝ) ≤ P^4 := by
      simpa only [show (2 : ℝ)^4 = 16 by norm_num] using pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hP 4
    exact (show (12:ℝ) ≤ 16 by norm_num).trans (hh.trans (pow_le_pow_right₀ hp' (by omega)))
  have hP₃ : 4+4*P^u ≤ P^n := by
    have hu : 1 ≤ P^u := one_le_pow₀ hp'
    have hs : (8:ℝ) ≤ P^4 := by
      calc
        (8:ℝ) ≤ 2^4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hP _
    calc
      _ ≤ 8*P^u := by linarith
      _ ≤ P^4*P^u := mul_le_mul_of_nonneg_right hs (pow_nonneg hp _)
      _ = P^(u+4) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ hp' h₁
  let H := W.b-W.a
  let ℓ := actualCorridorLength d W.a W.b W.left W.right
  let Q := actualCorridorPerimeter d W.a W.b W.left W.right
  have hgeom := local_corridor_coframe_bounds W.geometry
  have hℓ : 0 ≤ ℓ := actualCorridorLength_nonneg W.geometry.hab.le
  have hH : 0 ≤ H := sub_nonneg.mpr W.geometry.hab.le
  have hw := W.geometry.hw₀
  have hRoad : volume.real C + Q ≤ P^n*(ℓ + W.w₀ + H*W.w₀) := by
    have he := congrArg volume.real W.represented
    rw [he]
    apply hgeom.2.2.2.2.trans
    have hA := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ P^n by linarith) hℓ
    have hB := mul_le_mul_of_nonneg_right hP₂ hw
    have hC := mul_le_mul_of_nonneg_right hP₃ (mul_nonneg hH hw)
    change 2*ℓ+12*W.w₀+(4+4*P^u)*H*W.w₀ ≤ _
    rw [mul_assoc (4+4*P^u)]
    linarith [add_le_add (add_le_add hA hB) hC]
  let M := AssignedBandLabels L center C
  have hM : M ⊆ L := Finset.filter_subset _ _
  have hcenter : ∀ i ∈ M, center i ∈ graphCorridor W.a W.b W.left W.right := by
    intro i hi
    exact W.represented ▸ (Finset.mem_filter.mp hi).2
  have hcount := bandModel_corridor_count hP model original W.geometry hM hcenter
  have hQ : 0 ≤ Q := actualCorridorPerimeter_nonneg W.geometry.hab.le
    (W.geometry.sides_le W.a ⟨le_rfl,W.geometry.hab.le⟩)
    (W.geometry.sides_le W.b ⟨W.geometry.hab.le,le_rfl⟩)
  have hpos : 0 ≤ 1+volume.real C+Q := by
    have hv : 0 ≤ volume.real C := ENNReal.toReal_nonneg
    linarith
  refine ⟨hgeom.2.2.1,hgeom.2.2.2.1.trans (mul_le_mul_of_nonneg_right hP₁ (sq_nonneg _)),hRoad,?_⟩
  have hCeq := congrArg volume.real W.represented
  rw [← hCeq] at hcount
  exact hcount.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp' h₂) original.nonnegative) hpos)

private theorem polynomial_arc_bounds {ι : Type} [DecidableEq ι] {C E : Set Plane}
    {d : Plane → ℝ} {P Λ : ℝ} {L : Finset ι} {center : ι → Plane} {orig : ι → AffineMatrix}
    {r a f k n : ℕ} (hP : 2 ≤ P) (hn : f*k+r ≤ n)
    (model : BandModelNeighborhoods L center orig E d P r a f) (original : OriginalPacking L orig Λ k)
    (W : ActualBandArc C E d) : BandArcEstimates W L center P Λ n := by
  let M := AssignedBandLabels L center C
  have hM : M ⊆ L := Finset.filter_subset _ _
  have hcenter : ∀ i ∈ M, center i ∈ C := fun i hi => (Finset.mem_filter.mp hi).2
  have h := bandModel_arc_count hP model original W hM hcenter
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hn) original.nonnegative)
    (add_nonneg zero_le_one (coframeLength_nonneg W.time_pos.le)))

/-- The exact original fixed-format corridor statement. The family and its
four accepted published analytic inputs precede all scale/phase choices. -/
theorem paperI_width_residual_bands_and_corridor_packing
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    {α : Type} [Fintype α] (A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)) (hA : HasPolynomialSignDescription A)
    (E : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)) (_hE : HasPolynomialSignDescription E)
    (d : (α → ℝ) → Plane → ℝ) (hD : HasPolynomialSignDescription (fieldGraph d))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (cutoffPower derivativePower radiusPower areaPower framePower packingPower : ℕ) :
    ∃ k : ℕ, ∀ (P T τ c CP : ℝ), 2 ≤ P → 2 ≤ T → 1 ≤ τ → τ ≤ P^cutoffPower →
      0 < c → c ≤ 1/4 → 2 ≤ CP → c⁻¹+CP ≤ P^cutoffPower →
      ∃ B : JointBandTemplate (α ⊕ Unit), (B.count : ℝ) ≤ P^k*(1+Real.log T)^k ∧
        ∀ (p : α → ℝ) (Λ : ℝ) {ι : Type} [DecidableEq ι]
          (L : Finset ι) (center : ι → Plane) (orig : ι → AffineMatrix),
          (∀ q ∈ planeFiber A p, |q.1|+|q.2|+|d p q| ≤ T) →
          (∀ q ∈ closure (planeFiber A p), HasACBuffer (planeFiber E p) (d p) q 1) →
          ContinuousOn (d p) (planeFiber E p) →
          (∀ q ∈ planeFiber A p, ∃ u : ℝ,
            HasDerivAt (fun t => d p (t,q.2)) u q.1 ∧ |u| ≤ P^derivativePower) →
          (∀ i ∈ L, center i ∈ planeFiber A p) →
          BandModelNeighborhoods L center orig (planeFiber E p) (d p) P radiusPower areaPower framePower →
          OriginalPacking L orig Λ packingPower →
          JointBandCertification B (Sum.elim p (fun _ => T)) (planeFiber A p) (planeFiber E p)
            (d p) (widthCutoff P τ C₀) c CP τ T (P^derivativePower) ∧
          (∀ i, ∀ W : ActualBandedCorridor (B.piece (Sum.elim p (fun _ => T)) i)
            (planeFiber E p) (d p) (widthCutoff P τ C₀) c CP τ T (P^derivativePower),
            BandCorridorEstimates W L center P Λ k) ∧
          (∀ i, ∀ W : ActualBandArc (B.piece (Sum.elim p (fun _ => T)) i)
            (planeFiber E p) (d p), BandArcEstimates W L center P Λ k) := by
  obtain ⟨K,_,hcut⟩ := scale_box_uniform_band_partition hCell hHardt hQE hNash A hA d hD C₀
    (cutoffPower : ℝ) hC₀.le
  obtain ⟨n,hn⟩ := fixed_factor_absorb K
  let k := n+2+(derivativePower+4)+(framePower*packingPower+max radiusPower areaPower+2)
  refine ⟨k,?_⟩
  intro P T τ c CP hP hT hτ _hτP hc hc' hCP hCP'
  have hp : 1 ≤ P := by linarith
  have hCP'' : c⁻¹+CP ≤ P^(cutoffPower : ℝ) := by rwa [Real.rpow_natCast]
  obtain ⟨B,hB,hPart⟩ := hcut P τ c CP T hp hτ hc hc' hCP hT hCP''
  refine ⟨B,?_,?_⟩
  · let x := 1+Real.log T
    have hx : 1 ≤ x := by dsimp [x]; linarith [Real.log_nonneg (show (1:ℝ) ≤ T by linarith)]
    have hKp : K ≤ P^n := hn.trans (pow_le_pow_left₀ (by norm_num) hP n)
    calc
      _ ≤ K*(P*x)^2 := hB
      _ ≤ P^n*(P*x)^2 := mul_le_mul_of_nonneg_right hKp (sq_nonneg _)
      _ = P^(n+2)*x^2 := by rw [pow_add,mul_pow]; ring
      _ ≤ P^k*x^k := mul_le_mul (pow_le_pow_right₀ hp (by dsimp [k]; omega))
        (pow_le_pow_right₀ hx (by dsimp [k]; omega)) (sq_nonneg _) (pow_nonneg (by linarith) _)
  · intro p Λ ι hι L center orig hsize hbuf hcont hu _hCenters hmodel horig
    have hxy : ∀ q ∈ planeFiber A p, |q.1| ≤ T ∧ |q.2| ≤ T := by
      intro q hq
      have h := hsize q hq
      constructor <;> linarith [abs_nonneg q.1,abs_nonneg q.2,abs_nonneg (d p q)]
    have hClosure := closure_subset_outer_of_ACBuffer (show (0:ℝ) < 1 by norm_num) hbuf
    have hfield : ∀ q ∈ closure (planeFiber A p), |d p q| ≤ T := closed_core_field_bound hClosure hcont fun q hq => by
      linarith [hsize q hq,abs_nonneg q.1,abs_nonneg q.2]
    refine ⟨hPart p _ _ (pow_nonneg (by linarith) _) hxy hClosure hcont hfield hu,?_,?_⟩
    · intro i W
      exact polynomial_corridor_bounds hP (by dsimp [k]; omega) (by dsimp [k]; omega) hmodel horig W
    · intro i W
      exact polynomial_arc_bounds hP (by dsimp [k]; omega) hmodel horig W

end

end PaperI.CorridorBands
