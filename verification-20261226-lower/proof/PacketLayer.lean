import PacketCap
import PacketBound

noncomputable section
open MeasureTheory Matrix Set
namespace PaperI.PlanarPacket

def layerJet (ξ : Fin 9 → ℝ) (τ : ℝ) (D : BinaryQuad) (b a s : ℝ) : Raw :=
  jet ξ τ D (state τ s ![a,b]) s

/-- S673, comparison on the whole rectangle with its centre. A small
angular increment acts on m₁ through τm₁, even when m₁ is unbounded. -/
theorem cap_variation :
    ∃ L : ℝ, 1 ≤ L ∧
    ∀ (C K τ B r : ℝ) (ξ : Fin 9 → ℝ) (D : BinaryQuad) (a b s u ω : ℝ),
      0 < C → 1 ≤ K → 0 < τ → τ ≤ 1 → 0 ≤ B → 0 ≤ r → (2*B+1)*r ≤ 1 →
      |τ*a| ≤ B → |b| ≤ B → |u| ≤ r → |ω| ≤ r →
      let J := layerJet ξ τ D b a s
      let J' := layerJet ξ τ D b (a+u) (s+ω)
      ‖J‖ ≤ C*K → ‖J.2‖ ≤ C →
      ‖J'-J‖ ≤ L*C*K*((2*B+1)*r) ∧ ‖J'.2-J.2‖ ≤ L*C*((2*B+1)*r) := by
  obtain ⟨L,hL,hv⟩ := orbit_variation
  refine ⟨L,hL,?_⟩
  intro C K τ B r ξ D a b s u ω hC hK hτ ht hB hr h1 ha hb hu hω J J' hj hh
  let v := planarNormalizedOrbitMatrix τ ω *ᵥ ![a+u,b] - ![a,b]
  have hst : state τ (s+ω) ![a+u,b] =
      state τ s ![a,b] + planarNormalizedOrbitMatrix τ s *ᵥ v := by
    unfold state v
    rw [planarNormalizedOrbitMatrix_add τ s ω hτ.ne', Matrix.mulVec_sub,Matrix.mulVec_mulVec]
    abel
  have hrr : r ≤ (2*B+1)*r := by nlinarith
  have hw := hv C K τ ((2*B+1)*r) ξ D (state τ s ![a,b]) v s ω hC hK hτ ht
    (by positivity) h1 (cap_increment hτ ht hB hr (hrr.trans h1) ha hb hu hω)
    (hω.trans hrr) hj hh
  unfold J' layerJet
  rw [hst]
  exact hw

/-- A single cap layer after the two-dimensional parameter-area estimate.
Only the actual enlarged stopped window is used in the area premise. -/
theorem cap_layer_from_volume {C B σ d : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (hσ : 0 < σ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ι : Type} [Fintype ι]
      (ξ : Fin 9 → ℝ) (D : BinaryQuad) (τ K ζ A b : ℝ) (W : Set Raw)
      (s : ι → ℝ) (m : ι → ℤ),
      0 < τ → τ ≤ 1 → 1 ≤ K → 0 < ζ → ζ ≤ 1 → 0 ≤ A → |b| ≤ B →
      (∀ i, s i ∈ Icc 0 (planarOrbitPeriod τ)) →
      (∀ i j, s i ≠ s j → σ ≤ |s i - s j|) →
      (∀ i j, s i = s j → m i = m j → i = j) →
      (∀ i, let J := layerJet ξ τ D b (ζ*m i) (s i)
            |τ*(ζ*m i)| ≤ B ∧ ‖J‖ ≤ C*K ∧ ‖J.2‖ ≤ C ∧ ∀ y : Raw, ‖y-J‖ ≤ d → y ∈ W) →
      (∀ a : ℝ, volume {p : ℝ × ℝ | (|τ*p.1| ≤ B+1 ∧ layerJet ξ τ D b p.1 p.2 ∈ W) ∧
        p.2 ∈ Icc a (a + planarOrbitPeriod τ)} ≤ ENNReal.ofReal A) →
      (Fintype.card ι : ℝ) ≤ (3*A)*K^2/(c*ζ)^2 := by
  obtain ⟨L,hL,hv⟩ := cap_variation
  have hLp : 0 < L := by linarith
  let F := 2*B+1
  have hF : 0 < F := by unfold F; positivity
  let c := min (min (1/2:ℝ) (1/F)) (min (σ/2) (d/(L*C*F)))
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ σ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c * (L*C*F) ≤ d :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hc4 : c*F ≤ 1 := (le_div_iff₀ hF).mp ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨c,hc,?_⟩
  intro ι _ ξ D τ K ζ A b W s m ht hu hK hζ hζ1 hA hb ha hsep hinj hJ hvol
  have hkp : 0 < K := by linarith
  let r := c*ζ/(1+K)
  have hr : 0 < r := by unfold r; positivity
  have hr0 : r*(1+K)=c*ζ := div_mul_cancel₀ _ (by positivity)
  have hz : r ≤ c*ζ := by nlinarith
  have hrz : 2*r ≤ ζ := by nlinarith [mul_le_mul_of_nonneg_right hc1 hζ.le]
  have hrc : r ≤ c := hz.trans (mul_le_of_le_one_right hc.le hζ1)
  have hr1 : r ≤ 1 := by linarith
  have hrF : F*r ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hrc hF.le]
  have hk : L*C*K*(F*r) ≤ d := by
    have hkr : K*r ≤ c := by nlinarith [mul_le_of_le_one_right hc.le hζ1]
    calc
      L*C*K*(F*r) = (K*r)*(L*C*F) := by ring
      _ ≤ c*(L*C*F) := mul_le_mul_of_nonneg_right hkr (by positivity)
      _ ≤ d := hc3
  have hp : 1 ≤ planarOrbitPeriod τ := by
    rw [planarOrbitPeriod,le_div_iff₀ ht]
    linarith [Real.two_le_pi]
  have hv3 := seam (volume : Measure (ℝ × ℝ)) Prod.snd
    {p | |τ*p.1| ≤ B+1 ∧ layerJet ξ τ D b p.1 p.2 ∈ W}
    (P := planarOrbitPeriod τ) hA hvol
  have hcard : (Fintype.card ι:ℝ)*(4*r^2) ≤ 3*A := by
    apply layer_boxes_count s m hr hζ hrz
      (fun i j hij => le_trans (by linarith) (hsep i j hij)) hinj _ (by positivity) _ hv3
    intro i u ω h1 h2
    obtain ⟨ha1,ha2⟩ := ha i
    obtain ⟨hj0,hj1,hj2,hmargin⟩ := hJ i
    have hshift := hv C K τ B r ξ D (ζ*m i) b (s i) u ω
      hC hK ht hu hB hr.le hrF hj0 hb h1.le h2.le hj1 hj2
    refine ⟨⟨?_,hmargin _ (hshift.1.trans hk)⟩,?_⟩
    · change |τ*(ζ*m i+u)| ≤ B+1
      rw [mul_add]
      apply (abs_add_le _ _).trans
      refine add_le_add hj0 ?_
      rw [abs_mul,abs_of_pos ht]
      exact mul_le_one₀ hu (abs_nonneg _) (h1.le.trans hr1)
    · change s i + ω ∈ Icc (-planarOrbitPeriod τ) (2*planarOrbitPeriod τ)
      rw [abs_lt] at h2
      constructor <;> linarith
  have hdil : c*ζ ≤ 2*r*K := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (Fintype.card ι:ℝ)*(2*r*K)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdil 2) (by positivity)
    _ = (Fintype.card ι:ℝ)*(4*r^2)*K^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.cap_layer_from_volume
