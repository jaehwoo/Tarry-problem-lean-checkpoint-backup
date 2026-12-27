import YWitness
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
open PaperII.AChart.Central
open scoped Classical
namespace PaperII.YChart

namespace Actual

variable {H K B L P : ℝ} {Y : Set (CoefficientSpace 4)}

theorem spacing_constant {d d' : ℝ} (he : GridSign d = GridSign d')
    (B L H V σ : ℝ) (r : Regime) :
    spacing B L H V σ d r = spacing B L H V σ d' r := by
  cases r <;> simp only [spacing,he]

theorem arity (r : Regime) : additional r = (recipe r).m-1 := by cases r <;> rfl

theorem Witness.frames (z : Witness Y H K B L)
    {k : Model → ℕ} {a n : ℕ} (hsam : Sampling k a n)
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hL : B^60 ≤ L) (hH : 1 ≤ H) (hb : B = P^a)
    (hk : ∀ m, B⁻¹ ≤ (P^(k m))⁻¹/2^24) :
    let r := branch B L H z.p
    Frames (additional r) P K n (L^2000) (gain H z.u z.v z.w 0 r) H z.u z.v z.w
      (L^10) (cutAxis r) z.part := by
  intro r
  have hth : B^20 ≤ B^60 := pow_le_pow_right₀ (by linarith) (by decide)
  have ha : Allowed (B^20) (B^60) L 1 H z.u z.v z.w 0 r :=
    select_allowed hH hth (hth.trans hL) 1 z.u z.v z.w 0
  rw [arity]
  refine ⟨fun i => spacing B L H z.v z.σ (z.p 3) r*((i.val:ℝ)+1),?_⟩
  rintro J ⟨y,he,hm⟩
  change J = y.J at hm
  subst J
  obtain ⟨hs,hd,hu,hv,hw⟩ := z.match_label y he
  have c : Control B L H z.u z.v z.w y.p :=
    ⟨hB,hL,hH,y.data.upper,y.data.significant,y.data.terminal,hu,hv,hw⟩
  have hy := on_path hsam hP c hb hk y.data.path z.ordinary ha
  rw [hs,spacing_constant hd] at hy
  exact hy

theorem decompose (hB : 8 ≤ B) (hL : B^60 ≤ L) (hH : 1 ≤ H)
    (hY : ∀ J ∈ Y, ∃ p σ, Data H K B J p σ) :
    Y ⊆ (⋃ z : Witness Y H K B L, z.singleton) ∪ Remainder Y H K B L := by
  intro J hj
  by_cases hx : ∃ p σ, Data H K B J p σ ∧ Ordinary (branch B L H p)
  · obtain ⟨p,σ,hp,ho⟩ := hx
    exact Or.inl (Set.mem_iUnion.mpr ⟨⟨J,p,σ,hj,hp,ho⟩,rfl⟩)
  refine Or.inr ⟨hj,hY J hj,?_⟩
  intro p σ hp
  have ht : B^20 ≤ B^60 := pow_le_pow_right₀ (by linarith) (by decide)
  have hh := select_allowed hH ht (ht.trans hL) 1 (width H (p 0)) (width H (p 3))
    (width H (p 5)) 0
  have hn : ¬ Ordinary (branch B L H p) := fun ho => hx ⟨p,σ,hp,ho⟩
  unfold branch at hn
  generalize select _ _ _ _ _ _ _ _ _ = r at hn hh
  cases r <;> simp only [Ordinary,not_true_eq_false,Allowed] at hn hh <;>
    first | contradiction | exact ⟨hh.2.1,hh.1⟩

#print axioms spacing_constant
#print axioms arity
#print axioms Witness.frames
#print axioms decompose
end Actual
end PaperII.YChart

