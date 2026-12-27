import FTerminal

/-! II914–945. Keep the common label for both estimates in the
parabolic overlap, and record the lower bound on the product in the
ordered cubic range. The parameter U denotes max 1 u. -/
noncomputable section
open PaperII.DChart
namespace PaperII.FChart

inductive Branch | bounded | shortC | longC | paired | shortP | longP | terminal
  deriving DecidableEq, Fintype

def Branch.weight (q : Branch) (H U v r : ℝ) : ℝ :=
  match q with
  | .bounded => (H^45)⁻¹
  | .shortC => (H^44)⁻¹ * (U^2)⁻¹
  | .longC => (H^32)⁻¹ * (U^23)⁻¹
  | .paired => min ((H^45)⁻¹ * v^9 * U^3) ((H^27)⁻¹ * (v^24)⁻¹ * U^2)
  | .shortP => (H^27)⁻¹ * (v^24)⁻¹ * U^2
  | .longP => (H^32)⁻¹ * (v^25)⁻¹ * U^6
  | .terminal => (H^12)⁻¹ * (r^20)⁻¹ * (U^23)⁻¹

def Branch.key (q : Branch) (U v r : ℝ) : Branch × ℕ × ℕ :=
  (q,match q with
    | .bounded => (0,0)
    | .paired => (index U,index v)
    | .terminal => (index r,index U)
    | _ => (index U,0))

structure Branch.Allowed (q : Branch) (H B U v r : ℝ) : Prop where
  one : 1 ≤ U
  v_nonneg : 0 ≤ v
  r_nonneg : 0 ≤ r
  U_cap : U ≤ B * H^2
  v_cap : v ≤ B * H
  r_cap : r ≤ B * H
  regime : match q with
    | .bounded => H / B ≤ r ∧ U ≤ B ∧ v ≤ B
    | .shortC => H / B ≤ r ∧ U ≤ B * H ∧ v ≤ B * U
    | .longC => H / B ≤ r ∧ H / B ≤ U ∧ v ≤ B * U
    | .paired => H / B ≤ r ∧ 1 ≤ v ∧ U ≤ B * v
    | .shortP => H / B ≤ v ∧ U ≤ B * H
    | .longP => H / B ≤ v ∧ H / B ≤ U ∧ r * U ≤ B * H * v
    | .terminal => H / B ≤ v ∧ H / B ≤ U ∧ H^2 / B ≤ r * U

theorem branch_card : (Finset.univ : Finset Branch).card = 7 := by decide

#print axioms branch_card
end PaperII.FChart
