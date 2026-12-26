import Relative
import PhaseExpansion
import LocalControl
noncomputable section
namespace PaperII.Regular

/-- II158, at the given physical frame. -/
def Realizes (P : Vec → ℝ) (F : Frame) (f : Jet) : Prop :=
  Symmetric f ∧ ∀ v, phase f v = P (act F.fw v) - P (act F.fw 0)

theorem moved {P : Vec → ℝ} {F : Frame} {f : Jet} (h : Realizes P F f)
    (G : Frame) : Realizes P G (pull f (rel F G)) := by
  refine ⟨pull_symmetric _ h.1 _, fun v => ?_⟩
  have h0 : (rel F G).1 = act (rel F G) 0 := by
    ext i
    simp [act_formula]
  rw [pull_phase _ h.1]
  change phase f (act (rel F G) v) - phase f (rel F G).1 = _
  rw [h0,h.2,h.2,rel_action,rel_action]
  ring

/-- The two conclusions from II518 that concern the actual states and separation.
No count or volume estimate enters. -/
theorem disjoint_stable_neighborhoods (K : ℝ) (hK : 1 ≤ K) :
    ∃ c A : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ A ∧
    ∀ (d : I → ℝ) (r : I → I → ℝ), (∀ i j, i < j → |r i j| ≤ 1) →
    ∀ (P : Vec → ℝ) (S : Set Frame) (f : Frame → Jet) (H σ a : ℝ),
      1 ≤ H → 0 < σ → σ ≤ 1 → 0 < a → a ≤ 1 →
      (∀ F ∈ S, ∀ G ∈ S, F ≠ G → a ≤ ‖rel F G‖) →
      (∀ F ∈ S, Realizes P F (f F) ∧ ‖(f F).1‖ ≤ H ∧ ‖(f F).2‖ ≤ K ∧
        (Lower (J d r (f F)) σ ∨ Lower (higherJ r (f F)) σ)) →
      (∀ F ∈ S, ∀ G ∈ S, F ≠ G →
        Disjoint (neighborhood F (c*a*σ/H)) (neighborhood G (c*a*σ/H))) ∧
      ∀ F ∈ S, ∀ G ∈ neighborhood F (c*a*σ/H),
        let g := pull (f F) (rel F G)
        Realizes P G g ∧ ‖g‖ ≤ A*K*H ∧ ‖g.2‖ ≤ A*K ∧ Lower (J d r g) (σ/2) := by
  obtain ⟨c,hc,hc',hc0⟩ := stable_lower K hK
  obtain ⟨A,hA,ha⟩ := local_control
  have hp : 0 < c/12 := by linarith
  refine ⟨c/12,A,hp,by linarith,hA,fun d r hr P S f H σ a hH hσ hσ' h₀ h₁ sep data => ?_⟩
  have hh : 0 < H := by linarith
  have hs : c/12*a*σ/H ≤ a/12 := by
    apply (div_le_iff₀ hh).mpr
    have x := mul_le_mul_of_nonneg_right hc' h₀.le
    have y := mul_le_of_le_one_right (show 0 ≤ c/12*a by positivity) hσ'
    nlinarith [mul_le_mul_of_nonneg_left hH h₀.le]
  constructor
  · exact fun F hF G hG hne => separated_disjoint (by linarith) (by linarith) (sep F hF G hG hne)
  intro F hF G hG
  obtain ⟨hp',hl,hq,lo⟩ := data F hF
  have hz : ‖rel F G‖ ≤ c/12*a*σ/H := hG
  obtain ⟨hb,ht,_⟩ := ha d r hr (f F) (rel F G) H K _ hH hK hl hq hz (by linarith)
  refine ⟨moved hp' G,hb,ht,hc0 d r hr _ _ H σ a hH hσ hσ' h₀ h₁ hl hq (hz.trans ?_) lo⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : c/12 ≤ c) h₀.le) hσ.le) hh.le

#print axioms disjoint_stable_neighborhoods
