import ACubic
import AParab
import ASigned
import TRescale
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState diagonal_deriv diagonalState_inverse_reverse)
namespace PaperII.AChart

def Centre (c : Model) (δ a d e f : ℝ) : Prop :=
  (c = .Pa ∧ a = 2 ∧ |d| ≤ δ ∧ e = 1 ∧ |f| ≤ 1) ∨
  (c = .Ce ∧ a = 1 ∧ d = 1 ∧ |e| ≤ δ ∧ f = 1)

theorem node_mem (c : Model) (i : Fin c.m) : (i.val:ℝ) ∈ Set.Icc (0:ℝ) 4 := by
  have hm : c.m ≤ 5 := by cases c <;> decide
  have hi : i.val ≤ 4 := by omega
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast hi⟩

theorem normalize (c : Model) {a D E F δ ε : ℝ} {g : ℝ → Gp} {d e f : ℝ → ℝ}
    (he : 0 < ε) (h1 : ε ≤ 1) (hδ : 0 < δ) (hsmall : δ ≤ ε^2/16384)
    (hz : g 0 = 0) (hg : System g a d e f) (hc : Centre c δ a D E F)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 4, Rel δ (d t) D ∧ Rel δ (e t) E ∧ Rel δ (f t) F) :
    Close c ε 8 (fun i => g i.val) := by
  have h2 : 544*δ ≤ ε := by nlinarith only [hsmall,h1,he,hδ]
  have hd : δ ≤ 1 := by linarith
  have hone {x : ℝ} (hx : Rel δ x 1) : |x-1| ≤ δ := by
    simpa only [DChart.Rel,abs_one,mul_one] using hx
  rcases hc with ⟨rfl,rfl,hD,rfl,hF⟩ | ⟨rfl,rfl,rfl,hE,rfl⟩
  · intro i
    obtain ⟨h0,hb',hc',hd',he',hf⟩ := parab_flow hδ hz hg (by
      intro t ht
      obtain ⟨x,y,z⟩ := hb t ht
      exact ⟨(x.bound hd).trans (by linarith only [hD]),hone y,
        (z.bound hd).trans (by linarith only [hF])⟩) _ (node_mem .Pa i)
    exact ⟨by simpa only [h0,sub_self,abs_zero] using he.le,
      hb'.trans (by linarith only [hsmall,hδ]),hc'.trans h2,
      hd'.trans (by linarith only [hsmall,hδ]),he'.trans (by linarith only [h2,hδ]),hf⟩
  · intro i j
    obtain ⟨h0,hb',hc',hd',he',hf⟩ := cubic_flow hδ hd hz hg (by
      intro t ht
      obtain ⟨x,y,z⟩ := hb t ht
      exact ⟨hone x,(y.bound hd).trans (by linarith only [hE]),hone z⟩) _ (node_mem .Ce i)
    fin_cases j <;> simp [modelStates,modelStatesQ,normalizedStateQ,h0] <;>
      linarith only [he,h2,hδ,hb',hc',hd',he',hf]

#print axioms node_mem
#print axioms normalize
end PaperII.AChart

