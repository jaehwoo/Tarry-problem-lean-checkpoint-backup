import PacketBoxes

noncomputable section
open MeasureTheory Matrix Set
open scoped ENNReal
namespace PaperI.PlanarPacket

/-- Enlarging a lifted fundamental interval at the seam costs at most
three copies of a one-period volume estimate. -/
theorem seam {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (s : α → ℝ) (W : Set α) {P b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a : ℝ, ν {x | x ∈ W ∧ s x ∈ Icc a (a+P)} ≤ ENNReal.ofReal b) :
    ν {x | x ∈ W ∧ s x ∈ Icc (-P) (2*P)} ≤ ENNReal.ofReal (3*b) := by
  let V := fun a : ℝ => {x | x ∈ W ∧ s x ∈ Icc a (a+P)}
  have hi : {x | x ∈ W ∧ s x ∈ Icc (-P) (2*P)} ⊆ V (-P) ∪ V 0 ∪ V P := by
    rintro x ⟨hx,ha,hb'⟩
    by_cases ht : s x ≤ 0
    · exact Or.inl (Or.inl ⟨hx,ha,by linarith⟩)
    by_cases hu : s x ≤ P
    · exact Or.inl (Or.inr ⟨hx,by linarith,by linarith⟩)
    exact Or.inr ⟨hx,by linarith,by linarith⟩
  have hu : ν (V (-P) ∪ V 0) ≤ ENNReal.ofReal b + ENNReal.ofReal b :=
    (measure_union_le _ _).trans (add_le_add (h _) (h _))
  refine (measure_mono hi).trans ((measure_union_le _ _).trans
      ((add_le_add hu (h P)).trans ?_))
  rw [← ENNReal.ofReal_add hb hb,← ENNReal.ofReal_add (add_nonneg hb hb) hb]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- The cap has an ordinary product parameter box for each long layer. -/
def rect (r m s : ℝ) : Set (ℝ × ℝ) := Ioo (m-r) (m+r) ×ˢ Ioo (s-r) (s+r)

theorem rect_volume {r : ℝ} (hr : 0 < r) (m s : ℝ) :
    volume (rect r m s) = ENNReal.ofReal (4*r^2) := by
  rw [Measure.volume_eq_prod, rect, Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem mem_rect {r m s : ℝ} {x : ℝ × ℝ} :
    x ∈ rect r m s ↔ |x.1-m| < r ∧ |x.2-s| < r := by
  simp only [rect,Set.mem_prod, Set.mem_Ioo,abs_lt]
  constructor <;> rintro ⟨⟨h,k⟩,l,m⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem layer_boxes_count {ι : Type*} [Fintype ι] {r ζ b : ℝ}
    (s : ι → ℝ) (m : ι → ℤ)
    (hr : 0 < r) (hζ : 0 < ζ) (hmesh : 2*r ≤ ζ)
    (hangle : ∀ i j, s i ≠ s j → 2*r ≤ |s i - s j|)
    (hlabel : ∀ i j, s i = s j → m i = m j → i = j)
    (W : Set (ℝ × ℝ)) (hb : 0 ≤ b)
    (hsub : ∀ i u ω, |u| < r → |ω| < r → (ζ * m i + u, s i + ω) ∈ W)
    (hvol : volume W ≤ ENNReal.ofReal b) :
    (Fintype.card ι : ℝ) * (4*r^2) ≤ b := by
  apply count_from_volume volume (fun i => rect r (ζ*m i) (s i)) W
    (by positivity) hb (fun _ => measurableSet_Ioo.prod measurableSet_Ioo) ?_
    (fun _ => rect_volume hr _ _) ?_ hvol
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x ha hb'
    obtain ⟨hmi,hsi⟩ := mem_rect.mp ha
    obtain ⟨hmj,hsj⟩ := mem_rect.mp hb'
    have hs : s i = s j := by
      by_contra ne
      exact not_le_of_gt (near_same hsi hsj) (hangle i j ne)
    exact hij (hlabel i j hs (lattice_eq hζ ((near_same hmi hmj).trans_le hmesh)))
  · intro i p h
    obtain ⟨hv,hω⟩ := mem_rect.mp h
    have hh := hsub i _ _ hv hω
    rw [show ζ * m i + (p.1 - ζ*m i) = p.1 by ring,show s i + (p.2-s i) = p.2 by ring] at hh
    exact hh

/-- A fixed cap bound on the second coordinate gives O(ζ⁻¹) layers.
The statement counts the actual signed lattice indices. -/
theorem layer_count (s : Finset ℤ) {ζ M : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hM : 0 ≤ M) (hb : ∀ i ∈ s, |ζ * (i:ℝ)| ≤ M) :
    (s.card:ℝ) ≤ (2*M+1) / ζ := by
  let N := ⌊M/ζ⌋
  have hN : 0 ≤ N := Int.floor_nonneg.mpr (by positivity)
  have hi : s ⊆ Finset.Icc (-N) N := by
    intro i h
    have h' := hb i h
    rw [abs_mul,abs_of_pos hζ,mul_comm] at h'
    have h'' : |i| ≤ N := by
      apply Int.le_floor.mpr
      rw [Int.cast_abs]
      exact (le_div_iff₀ hζ).mpr h'
    exact Finset.mem_Icc.mpr (abs_le.mp h'')
  have hn : ((Finset.Icc (-N) N).card : ℝ) = 2*(N:ℝ)+1 := by
    have hc : ((Finset.Icc (-N) N).card : ℤ) = 2*N+1 := by
      rw [Int.card_Icc]
      omega
    exact_mod_cast hc
  have hs : (s.card:ℝ) ≤ ((Finset.Icc (-N) N).card : ℝ) := by exact_mod_cast Finset.card_le_card hi
  rw [hn] at hs
  have hq : (N:ℝ)*ζ ≤ M := (le_div_iff₀ hζ).mp (Int.floor_le _)
  apply (le_div_iff₀ hζ).mpr
  nlinarith [mul_le_mul_of_nonneg_right hs hζ.le]

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.layer_boxes_count
#print axioms PaperI.PlanarPacket.layer_count
