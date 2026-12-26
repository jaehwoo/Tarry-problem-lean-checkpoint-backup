import PacketOrbit

/-! Supplement S659. Work in the real lift, using an enlarged interval
when the centre angle lies on the seam of a fundamental interval.
The small neighbourhood is a left translate, never an ambient axis box. -/
noncomputable section
open MeasureTheory Matrix Set
open scoped ENNReal
namespace PaperI.PlanarPacket

abbrev Space := BinaryVec × ℝ
def μ : Measure Space := (volume : Measure BinaryVec).prod (volume : Measure ℝ)
def cube (r : ℝ) : Set Space :=
  (Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (-r) r)) ×ˢ Set.Ioo (-r) r

/-- g=(G_s m,s). Its inverse is (-m,-s). -/
def hood (τ r : ℝ) (m : BinaryVec) (s : ℝ) : Set Space :=
  planarOrbitRealLeft τ (-m) (-s) ⁻¹' cube r

theorem cube_measurable (r : ℝ) : MeasurableSet (cube r) :=
  (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)).prod measurableSet_Ioo

theorem hood_measurable {τ : ℝ} (hτ : 0 < τ) (r : ℝ) (m : BinaryVec) (s : ℝ) :
    MeasurableSet (hood τ r m s) :=
  (cube_measurable r).preimage (planarOrbitRealLeft_measurePreserving τ (-m) (-s) hτ.ne').measurable

theorem hood_volume {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (m : BinaryVec) (s : ℝ) :
    μ (hood τ r m s) = ENNReal.ofReal (8*r^3) := by
  unfold μ hood
  rw [(planarOrbitRealLeft_measurePreserving τ (-m) (-s) hτ.ne').measure_preimage
    (cube_measurable r).nullMeasurableSet]
  unfold cube
  rw [Measure.prod_prod,Real.volume_pi_Ioo (a := fun _ : Fin 2 => -r) (b := fun _ => r),
    Fin.prod_univ_two,Real.volume_Ioo]
  have hp : 0 ≤ r - -r := by linarith
  rw [← ENNReal.ofReal_mul hp,← ENNReal.ofReal_mul (mul_nonneg hp hp)]
  congr 1
  ring

theorem mem_hood {τ r : ℝ} {m : BinaryVec} {s : ℝ} {p : Space} :
    p ∈ hood τ r m s ↔ (∀ i, |(planarNormalizedOrbitMatrix τ (-s) *ᵥ p.1) i - m i| < r)
      ∧ |p.2 - s| < r := by
  simp [hood,planarOrbitRealLeft,cube, Set.mem_pi,abs_lt,sub_eq_add_neg,add_comm]

theorem near_same {x a b r : ℝ} (ha : |x-a| < r) (hb : |x-b| < r) :
    |a-b| < 2*r := by
  rw [abs_lt] at *
  constructor <;> linarith

/-- Exact integer mesh separation, including negative indices. -/
theorem lattice_eq {a b : ℤ} {ζ : ℝ} (hζ : 0 < ζ)
    (h : |ζ * a - ζ * b| < ζ) : a = b := by
  by_contra ne
  have hab : (1:ℝ) ≤ |(a:ℝ)-b| := by
    have t : (1:ℤ) ≤ |a-b| := Int.one_le_abs (sub_ne_zero.mpr ne)
    exact_mod_cast t
  rw [← mul_sub,abs_mul,abs_of_pos hζ] at h
  exact not_le_of_gt h (le_mul_of_one_le_right hζ.le hab)

def mesh (ζ : ℝ) (m : Fin 2 → ℤ) : BinaryVec := fun i => ζ * (m i : ℝ)

theorem hood_disjoint {τ r ζ : ℝ} (hζ : 0 < ζ) (hr : 2*r ≤ ζ)
    {m n : Fin 2 → ℤ} {s t : ℝ} (hs : s ≠ t → 2*r ≤ |s - t|)
    (h : s = t → m ≠ n) :
    Disjoint (hood τ r (mesh ζ m) s) (hood τ r (mesh ζ n) t) := by
  apply Set.disjoint_left.mpr
  intro p ha hb
  obtain ⟨ha',ha''⟩ := mem_hood.mp ha
  obtain ⟨hb',hb''⟩ := mem_hood.mp hb
  have he : s = t := by
    by_contra ne
    exact not_le_of_gt (near_same ha'' hb'') (hs ne)
  apply h he
  subst t
  funext i
  exact lattice_eq hζ ((near_same (ha' i) (hb' i)).trans_le hr)

theorem parametrise {τ r : ℝ} (hτ : 0 < τ)
    {m : BinaryVec} {s : ℝ} {p : Space} (hp : p ∈ hood τ r m s) :
    ∃ v : BinaryVec, ∃ ω : ℝ, (∀ i, |v i| < r) ∧ |ω| < r ∧
      p = (planarNormalizedOrbitMatrix τ s *ᵥ m +
           planarNormalizedOrbitMatrix τ s *ᵥ v, s+ω) := by
  obtain ⟨hv,hw⟩ := mem_hood.mp hp
  refine ⟨planarNormalizedOrbitMatrix τ (-s) *ᵥ p.1 - m,p.2-s,hv,hw,?_⟩
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← planarNormalizedOrbitMatrix_add τ s (-s) hτ.ne',
      add_neg_cancel,planarNormalizedOrbitMatrix_zero,Matrix.one_mulVec,
      show ∀ x y : BinaryVec, x + (y-x) = y from by intros; abel,
      show s + (p.2 - s) = p.2 from by ring]

theorem count_from_volume {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (ν : Measure α) (H : ι → Set α) (W : Set α)
    {u b : ℝ} (hu : 0 < u) (hb : 0 ≤ b)
    (hm : ∀ i, MeasurableSet (H i)) (hd : Pairwise (fun i j => Disjoint (H i) (H j)))
    (hsize : ∀ i, ν (H i) = ENNReal.ofReal u)
    (hsub : ∀ i, H i ⊆ W) (hvol : ν W ≤ ENNReal.ofReal b) :
    (Fintype.card ι : ℝ) * u ≤ b := by
  have h : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint H :=
    fun i _ j _ hij => hd hij
  have hle : (⋃ i ∈ (Finset.univ : Finset ι), H i) ⊆ W :=
    Set.iUnion₂_subset (fun i _ => hsub i)
  have htot := (measure_mono (μ := ν) hle).trans hvol
  rw [measure_biUnion_finset h (fun i _ => hm i)] at htot
  simp only [hsize,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at htot
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact htot

theorem translated_boxes_count {ι : Type*} [Fintype ι] {τ r ζ b : ℝ}
    (s : ι → ℝ) (m : ι → Fin 2 → ℤ)
    (hτ : 0 < τ) (hr : 0 < r) (hζ : 0 < ζ) (hmesh : 2*r ≤ ζ)
    (hangle : ∀ i j, s i ≠ s j → 2*r ≤ |s i - s j|)
    (hlabel : ∀ i j, s i = s j → m i = m j → i = j)
    (W : Set Space) (hb : 0 ≤ b)
    (hsub : ∀ i v ω, (∀ k, |v k| < r) → |ω| < r →
      (planarNormalizedOrbitMatrix τ (s i) *ᵥ mesh ζ (m i) +
       planarNormalizedOrbitMatrix τ (s i) *ᵥ v, s i + ω) ∈ W)
    (hvol : μ W ≤ ENNReal.ofReal b) :
    (Fintype.card ι : ℝ) * (8*r^3) ≤ b := by
  apply count_from_volume μ (fun i => hood τ r (mesh ζ (m i)) (s i)) W
    (by positivity) hb (fun _ => hood_measurable hτ _ _ _) ?_
    (fun _ => hood_volume hτ hr _ _) ?_ hvol
  · exact fun i j hij => hood_disjoint hζ hmesh (hangle i j)
      (fun hs hm => hij (hlabel i j hs hm))
  · intro i p h
    obtain ⟨v,ω,hv,hω,rfl⟩ := parametrise hτ h
    exact hsub i v ω hv hω
end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.translated_boxes_count
