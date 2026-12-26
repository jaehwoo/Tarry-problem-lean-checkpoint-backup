import PacketPacking
import PacketVariation

noncomputable section
open MeasureTheory Matrix Set
namespace PaperI.PlanarPacket

def jet (ξ : Fin 9 → ℝ) (τ : ℝ) (D : BinaryQuad) (z : BinaryVec) (s : ℝ) : Raw :=
  planarRawOrbitMap ξ τ D (z,s)

def state (τ s : ℝ) (m : BinaryVec) : BinaryVec := planarNormalizedOrbitMatrix τ s *ᵥ m

/-- Uniform over the entire orbit. ℓ may have size C K, but the Q,C
variation does not carry K. -/
theorem orbit_variation :
    ∃ L : ℝ, 1 ≤ L ∧
    ∀ (C K τ r : ℝ) (ξ : Fin 9 → ℝ) (D : BinaryQuad) (z v : BinaryVec) (s ω : ℝ),
      0 < C → 1 ≤ K → 0 < τ → τ ≤ 1 → 0 ≤ r → r ≤ 1 →
      (∀ i, |v i| ≤ r) → |ω| ≤ r →
      let J := jet ξ τ D z s
      let J' := jet ξ τ D (z+planarNormalizedOrbitMatrix τ s *ᵥ v) (s+ω)
      ‖J‖ ≤ C*K → ‖J.2‖ ≤ C →
      ‖J'-J‖ ≤ L*C*K*r ∧ ‖J'.2-J.2‖ ≤ L*C*r := by
  obtain ⟨L,hL,hmove⟩ := move_variation
  refine ⟨L,hL,?_⟩
  intro C K τ r ξ D z v s ω hC hK hτ hτ1 hr hr1 hv hω J J' hJ hH
  let w := rightShift τ v ω
  have hs : ‖w‖ ≤ r := rightShift_norm hτ hτ1 hr hr1 hv hω
  have hKp : 0 < K := by linarith
  have hLp : 0 < L := by linarith
  have h' : J' = move J w := orbit_right ξ τ hτ D z v s ω
  rw [h']
  constructor
  · refine (hmove J w _ (by positivity) hJ (hs.trans hr1)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  · let H : Raw := (0,J.2)
    have hH' : ‖H‖ ≤ C := max_le (by simp [H,hC.le]) hH
    have hl := (hmove H w C hC hH' (hs.trans hr1)).trans (mul_le_mul_of_nonneg_left hs
        (show 0 ≤ L*C by positivity))
    exact (le_max_right ‖(move H w - H).1‖ ‖(move H w - H).2‖).trans hl

/-- S659–661. The one-period bound is the specific upstream S654–656 input.
The angle lives in a real lift, and the argument explicitly counts across
the two endpoints by using three periods. -/
theorem below_cap_from_volume {C σ d : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ι : Type} [Fintype ι]
      (ξ : Fin 9 → ℝ) (D : BinaryQuad) (τ K ζ b : ℝ) (W : Set Raw)
      (s : ι → ℝ) (m : ι → Fin 2 → ℤ),
      0 < τ → τ ≤ 1 → 1 ≤ K → 0 < ζ → ζ ≤ 1 → 0 ≤ b →
      (∀ i, s i ∈ Icc 0 (planarOrbitPeriod τ)) →
      (∀ i j, s i ≠ s j → σ ≤ |s i - s j|) →
      (∀ i j, s i = s j → m i = m j → i = j) →
      (∀ i, let J := jet ξ τ D (state τ (s i) (mesh ζ (m i))) (s i)
            ‖J‖ ≤ C*K ∧ ‖J.2‖ ≤ C ∧ ∀ y : Raw, ‖y-J‖ ≤ d → y ∈ W) →
      (∀ a : ℝ, μ {p | jet ξ τ D p.1 p.2 ∈ W ∧
        p.2 ∈ Icc a (a + planarOrbitPeriod τ)} ≤ ENNReal.ofReal b) →
      (Fintype.card ι : ℝ) ≤ (3*b)*K^3/(c*ζ)^3 := by
  obtain ⟨L,hL,hv⟩ := orbit_variation
  have hLp : 0 < L := by linarith
  let c := min (1/2:ℝ) (min (σ/2) (d/(L*C)))
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1/2 := min_le_left _ _
  have hc2 : c ≤ σ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c * (L*C) ≤ d :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c,hc,?_⟩
  intro ι _ ξ D τ K ζ b W s m ht hu hK hζ hζ1 hb ha hsep hinj hJ hvol
  have hkp : 0 < K := by linarith
  let r := c*ζ/(1+K)
  have hr : 0 < r := by unfold r; positivity
  have hr0 : r*(1+K)=c*ζ := div_mul_cancel₀ _ (by positivity)
  have hz : r ≤ c*ζ := by nlinarith
  have hrz : 2*r ≤ ζ := by nlinarith [mul_le_mul_of_nonneg_right hc1 hζ.le]
  have hrc : r ≤ c := hz.trans (mul_le_of_le_one_right hc.le hζ1)
  have hr1 : r ≤ 1 := by linarith
  have hk : L*C*K*r ≤ d := by
    have hkr : K*r ≤ c := by nlinarith [mul_le_of_le_one_right hc.le hζ1]
    calc
      L*C*K*r = (K*r)*(L*C) := by ring
      _ ≤ c*(L*C) := mul_le_mul_of_nonneg_right hkr (by positivity)
      _ ≤ d := hc3
  have hp : 1 ≤ planarOrbitPeriod τ := by
    rw [planarOrbitPeriod,le_div_iff₀ ht]
    linarith [Real.two_le_pi]
  have hv3 := seam μ Prod.snd {p | jet ξ τ D p.1 p.2 ∈ W}
    (P := planarOrbitPeriod τ) hb hvol
  have hcard : (Fintype.card ι:ℝ)*(8*r^3) ≤ 3*b := by
    apply translated_boxes_count s m ht hr hζ hrz
      (fun i j hij => le_trans (by linarith) (hsep i j hij)) hinj _ (by positivity) _ hv3
    intro i v ω h1 h2
    obtain ⟨ha1,ha2⟩ := ha i
    obtain ⟨hj1,hj2,hmargin⟩ := hJ i
    have hshift := hv C K τ r ξ D (state τ (s i) (mesh ζ (m i))) v (s i) ω
      hC hK ht hu hr.le hr1 (fun k => (h1 k).le) h2.le hj1 hj2
    refine ⟨hmargin _ (hshift.1.trans hk),?_⟩
    change s i + ω ∈ Icc (-planarOrbitPeriod τ) (2*planarOrbitPeriod τ)
    rw [abs_lt] at h2
    constructor <;> linarith
  have hdil : c*ζ ≤ 2*r*K := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (Fintype.card ι:ℝ)*(2*r*K)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdil 3) (by positivity)
    _ = (Fintype.card ι:ℝ)*(8*r^3)*K^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.below_cap_from_volume
