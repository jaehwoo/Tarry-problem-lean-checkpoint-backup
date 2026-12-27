import VRateNodes
import VMotion
import VSlotTrace
import VOriginalBox
import VTagCover

/-! II1106–1152. In sample time the velocity includes the signed spacing.
The section is measured from the unchanged original frame, even at time
zero. Only the determinant comparison is made on the moved relative path. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.VChart

def gridChoice (r : Row) (u w σ δ : ℝ) : Choice :=
  ⟨r,u,w,fun i => σ*((i.val:ℝ)+1)*δ⟩

def SampleRates (K c : ℕ) (A P H : ℝ) (r : Row) (u w : ℝ) (x : ℝ → Gp) : Prop :=
  ∃ (v : ℝ → Gp) (b e db de : ℝ → ℝ),
    (∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt x
      (originalUpperBodyVelocity (x t) (v t)) (Set.Icc (0:ℝ) 4) t) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 4,
      |v t 0| ≤ P^c*max 1 u ∧ |v t 1| ≤ P^c*H ∧ |v t 2| ≤ P^c*H ∧
      |v t 3| ≤ P^c*H ∧ |v t 4| ≤ P^c*H ∧ |v t 5| ≤ P^c*max 1 w) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 4, |b t| ≤ P^c ∧ |e t| ≤ P^c ∧
      HasDerivWithinAt b (db t) (Set.Icc (0:ℝ) 4) t ∧
      HasDerivWithinAt e (de t) (Set.Icc (0:ℝ) 4) t) ∧
    RateClose r K P A H (r.band u w) (max 1 w)
      (fun t => movedRate (v t) (b t) (e t) (db t) (de t))

def ShortRates (K c : ℕ) (A P H : ℝ) (spacing : Row → ℝ) (f : ℝ → Gp) : Prop :=
  ∃ (r : Row) (u w : ℝ), 0 < spacing r ∧ spacing r * 4 ≤ H/2 ∧
    0 ≤ u ∧ 0 ≤ w ∧ u ≤ P^c*H ∧ w ≤ P^c*H ∧ r.regime (P^c) H u w ∧
    SampleRates K c A P H r u w (fun t => f (spacing r * t))

theorem node_room (r : Row) (i : Fin (r.cert.m - 1)) :
    (i.val:ℝ)+1 ∈ Set.Icc (0:ℝ) 4 := by
  have h := Cert.arities r.cert
  exact ⟨by positivity,by exact_mod_cast (show i.val+1 ≤ 4 by omega)⟩

theorem gauge_bound {b e C : ℝ} (hb : |b| ≤ C) (he : |e| ≤ C) : ‖gauge b e‖ ≤ C := by
  have hc := (abs_nonneg _).trans hb
  apply (pi_norm_le_iff_of_nonneg hc).mpr
  intro i
  fin_cases i <;> simp [gauge,Real.norm_eq_abs,hb,he,hc]

theorem moving_bound {b e P : ℝ} {c : ℕ} {z : Gp} (hP : 2 ≤ P)
    (hz : ‖z‖ ≤ 1/2) (hb : |b| ≤ P^c) (he : |e| ≤ P^c) : ‖moving z b e‖ ≤ P^(c+2) := by
  have h1 : 1 ≤ P^c := one_le_pow₀ (by linarith)
  have h2 : 4*P^c ≤ P^(c+2) := by
    rw [pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hg := gauge_bound (b:=-b) (e:=-e) ((abs_neg b).le.trans hb) ((abs_neg e).le.trans he)
  exact (prod_bound hz hg).trans (by linarith)

theorem at_zero (Z : CoefficientSpace 5) : originalUpperCoefficientPullback Z 0 = Z := by
  exact congrArg Prod.fst (RegularCorrectionDerivative.augmentedPullback_zero
    (show AugmentedState 5 from (Z,0)))

def originalGrid (r : Row) (x : ℝ → Gp) : Tuple (r.cert.m - 1) :=
  Fin.cases 0 (fun i => x ((i.val:ℝ)+1))

theorem original_window {Z : CoefficientSpace 5} {f : ℝ → Gp} {R H σ δ : ℝ}
    (h : DTrace R H Z σ f) (r : Row) (hd : 0 < δ) (hroom : δ*4 ≤ H/2) :
    Window R Z (originalGrid r (fun t => f (δ*t))) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · change ∀ α, |originalUpperCoefficientPullback Z 0 α| ≤ 2*R
    rw [at_zero]
    exact h.fixed
  · intro j
    have hj := node_room r j
    exact h.window _ ⟨mul_nonneg hd.le hj.1,(mul_le_mul_of_nonneg_left hj.2 hd.le).trans hroom⟩

#print axioms node_room
#print axioms gauge_bound
#print axioms moving_bound
#print axioms at_zero
#print axioms original_window
end PaperII.VChart
