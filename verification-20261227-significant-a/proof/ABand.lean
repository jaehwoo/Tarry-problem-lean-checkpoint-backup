import ACubicReady
import AConvert
import AChoice
import AGrouping
import ATransport
import DTagScale

noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.AChart

open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)

def Realized (H K B : ℝ) (p : RefRates) (σ : ℝ) (J : CoefficientSpace 4) :=
  PathInput H K B p σ J ∧ σ*σ = 1 ∧ Valid B p

def band (H K B : ℝ) (g : RefRates) (σ : ℝ) : Set (CoefficientSpace 4) :=
  {J | ∃ p, Realized H K B p σ J ∧ large H B p = large H B g ∧
    index (p.U H) = index (g.U H) ∧ index (p.W H) = index (g.W H)}

variable {H K B P σ β : ℝ} {n : ℕ}

def Transfers (n : ℕ) (P β : ℝ) (k : Model → ℕ) :=
  ∀ (c : Model) (Δ : ℝ) (p : Tuple (c.m-1)), Signed c (k c) n P Δ p → Alternative 4 P Δ β p

theorem make_frames (c : Model) (k : Model → ℕ) (g : RefRates) (L G : ℝ)
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hn : B = P^n) (hH : B ≤ H)
    (hs : σ*σ = 1) (hl : B^5 ≤ L)
    (hk : ∀ c, B⁻¹ ≤ ((P^(k c))⁻¹)^2/16384) (ht : Transfers n P β k)
    (hready : ∀ p, Valid B p → large H B p = large H B g →
      g.U H ≤ 2*p.U H → g.W H ≤ 2*p.W H → Ready c p (σ*(H/L)) B (G/B^2400)) :
    Frames (c.m-1) P K β (B^2400) G H (g.U H) (g.W H) (B^6) (band H K B g σ) := by
  obtain ⟨_,h1,h2,h3,_⟩ := signed_spacing hl hB hH hs
  refine ⟨fun i => σ*(H/L)*((i.val:ℝ)+1),?_⟩
  rintro J ⟨p,⟨hp,_,hv⟩,he,hu,hw⟩
  have u (r : RefRates) : 1 ≤ r.U H := le_max_left _ _
  have v (r : RefRates) : 1 ≤ r.W H := le_max_left _ _
  have ready := hready p hv he (twice (u g) (u p) hu.symm) (twice (v g) (v p) hw.symm)
  obtain ⟨l,h,hw',hd,hh⟩ := convert_path c (k c) n hP hB (by linarith : 1 ≤ H) hn (hk c)
    (u g) (v g) (twice (u p) (u g) hu) (twice (v p) (v g) hw) h1 h2 h3 hp hv ready
  exact ⟨l,h,hw',ht c _ _ hd,hh⟩

theorem band_frames (k : Model → ℕ) (g : RefRates)
    (hP : 2 ≤ P) (hB : 8 ≤ B) (hn : B = P^n) (hH : B ≤ H) (hs : σ*σ = 1)
    (hk : ∀ c, B⁻¹ ≤ ((P^(k c))⁻¹)^2/16384) (ht : Transfers n P β k) :
    Frames (if large H B g then 2 else 3) P K β (B^2400)
      (if large H B g then H^29*(g.U H)^43*(g.W H)^27 else H^66)
      H (g.U H) (g.W H) (B^6) (band H K B g σ) := by
  have h : 1 ≤ H := by linarith
  cases he : large H B g
  · have hl : B^5 ≤ B^24 := pow_le_pow_right₀ (by linarith) (by decide)
    refine make_frames .Pa k g (B^24) (H^66) hP hB hn hH hs hl hk ht ?_
    intro p hv hq _ _
    exact parabolic_ready hB h hv (hq.trans he) (signed_spacing hl hB hH hs).2.2.2.2
  · refine make_frames .Ce k g (B^5) (H^29*(g.U H)^43*(g.W H)^27)
      hP hB hn hH hs le_rfl hk ht ?_
    intro p hv hq hu hw
    exact cubic_ready hB h hv (hq.trans he) (signed_spacing le_rfl hB hH hs).2.2.2.2
      (le_max_left _ _) (le_max_left _ _) hu hw

#print axioms make_frames
#print axioms band_frames
end PaperII.AChart

