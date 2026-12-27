import TPrice
import TChoice

/-! All elements of a band share the sign and the prescribed levels
for a given model. Neither the nodes nor the left factor need be shared. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (diagonalState RightMove common_left_minor moved_gram Rel)
namespace PaperII.FChart

variable {P K t B H U v r σ : ℝ} {k : Model → ℕ} {n : ℕ} {Y : Set (CoefficientSpace 4)}

theorem produce_band {q : Branch} {C : ℝ}
    (hr : ∀ c G, Request H U v r q c G →
      SignedFrames k n c P K t C G (q.N H U v r) (q.Q H U v r) Y) :
    q.SGeometry k n P K t C H U v r Y := by
  cases q
  · exact hr _ _ .bounded
  · exact hr _ _ .shortC
  · exact hr _ _ .longC
  · exact ⟨hr _ _ .first,hr _ _ .second⟩
  · exact hr _ _ .shortP
  · exact hr _ _ .longP
  · exact hr _ _ .terminal

def Realized (H K B : ℝ) (p : RefRates) (s : ℝ) (J : CoefficientSpace 4) :=
  PathInput H K B p s J ∧ s*s = 1 ∧ Valid B p

def band (H K B : ℝ) (g : RefRates) (σ : ℝ) :=
  {J | ∃ p, Realized H K B p σ J ∧ tag H (pick H B) p = tag H (pick H B) g}

theorem band_geometry (g : RefRates) (hP : 2 ≤ P) (hB : 8 ≤ B) (hb : B = P^n)
    (hH : B ≤ H) (hg : Valid B g) (hs : σ*σ = 1)
    (hk : ∀ c, B⁻¹ ≤ ((P^(k c))⁻¹)^2/16384)
    (hf : let q := pick H B g
          let U := g.U H
          let v := g.v H
          let r := g.r H
          NetFit P t B (100*(B^40)^3) H (q.R H U v r) (q.V H U v r) (q.W H U v r)
            (q.N H U v r) (q.Q H U v r)) :
    (pick H B g).SGeometry k n P K t (B^20000) H (g.U H) (g.v H) (g.r H) (band H K B g σ) := by
  have b : 1 ≤ B := by linarith
  have h := (zero_lt_one.trans_le b).trans_le hH
  have hu : 0 < g.U H := zero_lt_one.trans_le (le_max_left _ _)
  have hD := one_le_pow₀ (n:=40) b
  have hBD := le_self_pow₀ b (by decide : 40 ≠ 0)
  have hw : B ≤ 100*(B^40)^3 :=
    (hBD.trans (le_self_pow₀ hD (by decide : 3 ≠ 0))).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hg' := pick_limits hB hH hg
  obtain ⟨hN,hQ⟩ := budgets_nonneg (pick H B g) h hu hg'.1.v_nonneg hg'.1.r_nonneg
  obtain ⟨hR,hV,hW,hcap,D,hd,hbox⟩ := hf
  apply produce_band
  intro c G req
  have hG := gain_pos h hu (terminal_one hB hH hg) (fun hv => (hg'.2.2.1 hv).1) req
  obtain ⟨_,hpos,hroom,hst,_⟩ := signed_spacing c hB hH hs
  refine ⟨hG,hN,hQ,fun i => σ*(H/stretch c B)*((i.val:ℝ)+1),_,D,b.trans hw,hd,?_⟩
  rintro J ⟨p,⟨hp,_,hval⟩,ht⟩
  obtain ⟨hr,hv,hu',_⟩ := same_size hB hH hval hg ht
  obtain ⟨Z,htest,hpay⟩ := request_price hB hH hval hg ht hs rfl req
  obtain ⟨l,x,hwin,hcomp,hl,hx,hy⟩ := convert_path c (k c) n hp hP b hb.le (hk c)
    hpos hroom hst h htest hpay hR hV hW hD hBD hcap hr hv hu'
  refine ⟨l,x,hwin,hcomp,hl.trans hw,hx.trans hw,?_⟩
  intro i
  obtain ⟨z,y,hz,hy',he⟩ := hy i
  exact ⟨z,y,hbox _ z hz,hy'.trans hw,he⟩

#print axioms produce_band
#print axioms band_geometry
end PaperII.FChart

