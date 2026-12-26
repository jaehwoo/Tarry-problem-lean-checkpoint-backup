import AnchorCompact
import PaidPhysical

/-! II5172–5188. The powers precede the families. For any fixed a
the only remaining geometric premise is a large active fiber in the
strict range d₁ < P^(-a). The positivity and summation retain q−36. -/
noncomputable section
open PaperI PaperI.MainAssemblyDecember PaperII.LowDegrees
namespace PaperII.Anchors

theorem from_residual (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 13) (p η : ℝ)
    (hp : (chi k : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent k)
    (hr : 5 ≤ k → (1+η)*(p-1) < regularExponent k) (a : ℕ) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∃ Ap Bp : ℝ,
      ∀ {Cnet : ℝ} (D : Family k p Ap Bp Cnet), Residual D t a →
        physicalIncidence D (middleLoss k ((1+η)*(p-1))) := by
  obtain ⟨u,h⟩ := prepared k hk hk' p η hp hη hs hr
  refine ⟨max u (compactPower a),?_⟩
  intro t ht
  obtain ⟨hu,ha⟩ := max_le_iff.mp ht
  obtain ⟨C,m,n,hC,hp'⟩ := h t hu
  refine ⟨physicalA m n p,physicalB n p,?_⟩
  intro Cnet D H
  exact physical_transfer (m:=m) (n:=n) (physical_powers k p η hp hη hs).1 hC.le
    D (hp' D (actual ha H))

theorem reduce_four_thirteen :
    ∃ Cnet : ℝ, 0 < Cnet ∧
    ∀ k : ℕ, 4 ≤ k → k ≤ 13 →
    ∃ η : ℕ → ℝ,
      (∀ n, 0 < η n ∧ (1+η n)*(exponent k n-1) < surfaceExponent k ∧
        (5 ≤ k → (1+η n)*(exponent k n-1) < regularExponent k)) ∧
    ∀ a : ℕ → ℕ, ∃ u : ℕ → ℕ, ∀ t : ℕ → ℕ, (∀ n, u n ≤ t n) →
    ∃ Ap Bp : ℕ → ℝ, ∃ D : ∀ n, Family k (exponent k n) (Ap n) (Bp n) Cnet,
      (∀ n, Residual (D n) (t n) (a n)) →
      NecessityAnalyticDLMF.PublishedDLMFMonomial →
      ∀ p : ℝ, 0 < p → Conclusion k p := by
  obtain ⟨Cnet,hC,h⟩ := four_thirteen_reduction
  refine ⟨Cnet,hC,?_⟩
  intro k hk hk'
  obtain ⟨η,hη,hd⟩ := h k hk hk'
  refine ⟨η,hη,?_⟩
  intro a
  have hstep (n : ℕ) := from_residual k hk hk' (exponent k n) (η n)
    (exponent_range k n).1 (hη n).1 (hη n).2.1 (hη n).2.2 (a n)
  choose u hu using hstep
  refine ⟨u,?_⟩
  intro t ht
  choose Ap Bp hbound using fun n => hu n (t n) (ht n)
  obtain ⟨D,hD⟩ := hd Ap Bp
  exact ⟨Ap,Bp,D,fun H => hD (fun n => hbound n (D n) (H n))⟩

#print axioms from_residual
#print axioms reduce_four_thirteen
end PaperII.Anchors
