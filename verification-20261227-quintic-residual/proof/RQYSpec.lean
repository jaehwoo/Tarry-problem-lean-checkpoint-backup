import RQAPathBound
import RQAYExtract
import RQYFrames

/-! II1228–1273. From normalized rates to the actual samples of a
triangular path. The hypotheses here concern the six rates, the
dilation lengths, and bounded right moves. They do not assume a
sampling determinant. The nontriangular error in the coordinate
interchange is outside this result. -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.VChart (diagonalState diagonalState_inverse_reverse RightMove)
namespace PaperII.RAChart.Triangular

def RateWindow (m : Model) (ε E : ℝ) (r : ℝ → Gp) :=
  ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ i, |diagonalState (trim m (ε/E)) (r t) i-field m i| ≤ ε/2048

theorem flow_window (m : Model) {ε E : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (hE : 0 < E)
    {g r : ℝ → Gp} (hg : Flow g r) (hr : RateWindow m ε E r) :
    TyWindow m ε E (fun i => g i.val) := by
  have hf := hg.diagonal _ (trim_ne m (div_pos hε hE))
  have hs := hf.compare (constant_flow (field m)) (δ:=ε/2048) (by positivity)
    (by linarith only [h1]) hr (fun _ _ => field_le m)
  apply untrim m hε hE
  intro i j
  have h := hs _ (node m i) j
  rw [samples] at h
  exact h.trans (by linarith only [hε])

def inverseAxes (x y z : ℝ) : Fin 3 → ℝ := fun j => ((![x,y,z] : Fin 3 → ℝ) j)⁻¹

def pathNodes (m : Model) (g : ℝ → Gp) (l : Gp) : Tuple (m.m-1) :=
  fun i => originalUpperAffineComp l (g i.val)

theorem flow_sampling (hTable : PaperII.RChart.CorrectTable) (a : ℕ) :
    ∃ (k : Model → ℕ) (n : ℕ), ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ (m : Model) (H U V W B E x y z Δ : ℝ) (g r : ℝ → Gp) (l : Gp),
      0 < H → 0 < U → 0 < V → 0 < W → 1 ≤ B → 0 < E →
      AxisBounds B (m.first H U W) x → AxisBounds B (m.middle H U W) y →
      AxisBounds B (m.third H V W) z → Flow g r →
      RateWindow m (P^(k m))⁻¹ E (fun t => diagonalState (inverseAxes x y z) (r t)) →
      Δ*2^90*B^370 ≤ m.gain H U V W →
      Minor 5 Δ (pathNodes m g l) ∧
      ∀ p : Tuple (m.m-1), (∀ i, RightMove (P^a) (p i) (pathNodes m g l i)) →
        Alternative 5 P Δ β p := by
  obtain ⟨k,n,hn⟩ := stable_sampling hTable a
  refine ⟨k,n,?_⟩
  intro P β hP hβ m H U V W B E x y z Δ g r l hH hU hV hW hB hE hx hy hz hg hr hΔ
  obtain ⟨hx',hy',hz',_⟩ := signed_threshold m hH hU hV hW hB hx hy hz hΔ
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx',hy',hz']
  have hnorm := hg.diagonal (inverseAxes x y z) (fun i => inv_ne_zero (hs i))
  have h0 : 0 < P := by linarith
  have hw := flow_window m (ε:=(P^(k m))⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hP]))) hE hnorm hr
  let h : Fin m.m → Gp := fun i => diagonalState (inverseAxes x y z) (g i.val)
  have he : signedNodes m x y z h l = pathNodes m g l := by
    funext i
    exact congrArg (originalUpperAffineComp l) (diagonalState_inverse_reverse _ hs (g i.val))
  rw [← he]
  exact hn P β hP hβ m H U V W B E x y z Δ h l hH hU hV hW hB hE hx hy hz hw hΔ

#print axioms flow_window
#print axioms flow_sampling
end PaperII.RAChart.Triangular
end

/-! I1609 and the triangular part of I1633. Each clock s is signed.
Capital letters denote the frozen nonzero rates. In the swapped
field T denotes the frozen Tx rate (1/β). -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.VChart (diagonalState)
namespace PaperII.RAChart.Triangular

def centralRate (s a b d f : ℝ) : Gp := ![s*a,s*b,0,s*d,s,s*f]

def swappedRate (s a u f : ℝ) : Gp := ![s*a,0,s*u,s,0,s*f]

variable {s A B D F T M : ℝ}

theorem mixed_rates (hs : s ≠ 0) (hB : B ≠ 0) (hM : M ≠ 0) (a b d f : ℝ) :
    diagonalState (inverseAxes (s*M*B) s M) (centralRate s a b d f) =
      ![s*a/(M*B),b/B,0,M*d,1,s*f/M] := by
  ext j
  fin_cases j <;> simp [diagonalState,inverseAxes,centralRate] <;> field_simp <;> ring

theorem linear_rates (hs : s ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0) (a b d f : ℝ) :
    diagonalState (inverseAxes (s^2*A) s (1/D)) (centralRate s a b d f) =
      ![a/A,b/(s*A*D),0,d/D,1,s*D*f] := by
  ext j
  fin_cases j <;> simp [diagonalState,inverseAxes,centralRate] <;> (try field_simp) <;> ring

theorem chain_rates (hs : s ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0) (hF : F ≠ 0) (a b d f : ℝ) :
    diagonalState (inverseAxes (s^3*A*D*F) (s^2*D*F) (s*F)) (centralRate s a b d f) =
      ![a/A,b/(s*A*D),0,d/D,1/(s*D*F),f/F] := by
  ext j
  fin_cases j <;> simp [diagonalState,inverseAxes,centralRate] <;> field_simp <;> ring

theorem swapped_mixed_rates (hs : s ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (a u f : ℝ) :
    diagonalState (inverseAxes (s*T) (s^2*F) (s*F)) (swappedRate s a u f) =
      ![s^2*F*a/T,0,u/T,1,0,f/F] := by
  ext j
  fin_cases j <;> simp [diagonalState,inverseAxes,swappedRate] <;> field_simp <;> ring

theorem swapped_chain_rates (hs : s ≠ 0) (hA : A ≠ 0) (hF : F ≠ 0) (a u f : ℝ) :
    diagonalState (inverseAxes (s^3*A*F) (s^2*F) (s*F)) (swappedRate s a u f) =
      ![a/A,0,u/(s^2*A*F),1,0,f/F] := by
  ext j
  fin_cases j <;> simp [diagonalState,inverseAxes,swappedRate] <;> field_simp <;> ring

#print axioms mixed_rates
#print axioms linear_rates
#print axioms chain_rates
#print axioms swapped_mixed_rates
#print axioms swapped_chain_rates
end PaperII.RAChart.Triangular
end

/-! Sufficient scalar conditions for the five normalized rate windows.
The first case does not use a lower bound on α+βγ. For the last two
cases these are only tests of the triangular comparison system. -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.VChart (diagonalState)
namespace PaperII.RAChart.Triangular

variable {s A B D F T M ε E : ℝ} {a b d f u : ℝ → ℝ}

theorem central_mixed (hs : s ≠ 0) (hB : B ≠ 0) (hM : M ≠ 0)
    (hε : 0 < ε) (hE : 0 < E)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 4, |s*a t/(M*B)| ≤ E/2048 ∧ |b t/B-1| ≤ ε/2048 ∧
      |M*d t| ≤ ε^2/(2048*E) ∧ |s*f t/M| ≤ E/2048) :
    RateWindow .Me ε E (fun t => diagonalState (inverseAxes (s*M*B) s M)
      (centralRate s (a t) (b t) (d t) (f t))) := by
  intro t ht i
  dsimp only
  obtain ⟨ha,hb,hd,hf⟩ := h t ht
  have h0 : 0 ≤ ε/2048 := by positivity
  have hs' := div_pos hε hE
  have shrink' {x : ℝ} (hx : |x| ≤ E/2048) : |ε/E*x| ≤ ε/2048 := by
    rw [abs_mul,abs_of_pos hs']
    exact (mul_le_mul_of_nonneg_left hx hs'.le).trans_eq (by field_simp)
  have hd' : |1/(ε/E)*(M*d t)| ≤ ε/2048 := by
    rw [abs_mul,abs_of_pos (show 0 < 1/(ε/E) by positivity)]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by field_simp; ring)
  rw [mixed_rates hs hB hM]
  fin_cases i
  · simpa [trim,diagonalState,field] using shrink' ha
  · simpa [trim,diagonalState,field,hs'.ne'] using hb
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hd'
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using shrink' hf

theorem central_linear (hs : s ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0) (hε : 0 < ε)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 4, |a t/A-1| ≤ ε/2048 ∧ |b t/(s*A*D)| ≤ ε/2048 ∧
      |d t/D-1| ≤ ε/2048 ∧ |s*D*f t| ≤ ε/2048) :
    RateWindow .Le ε E (fun t => diagonalState (inverseAxes (s^2*A) s (1/D))
      (centralRate s (a t) (b t) (d t) (f t))) := by
  intro t ht i
  dsimp only
  obtain ⟨ha,hb,hd,hf⟩ := h t ht
  have h0 : 0 ≤ ε/2048 := by positivity
  rw [linear_rates hs hA hD]
  fin_cases i
  · simpa [trim,diagonalState,field] using ha
  · simpa [trim,diagonalState,field] using hb
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hd
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hf

theorem central_chain (hs : s ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0) (hF : F ≠ 0) (hε : 0 < ε)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 4, |a t/A-1| ≤ ε/2048 ∧ |b t/(s*A*D)| ≤ ε/2048 ∧
      |d t/D-1| ≤ ε/2048 ∧ |1/(s*D*F)| ≤ ε/2048 ∧ |f t/F-1| ≤ ε/2048) :
    RateWindow .Ce ε E (fun t => diagonalState (inverseAxes (s^3*A*D*F) (s^2*D*F) (s*F))
      (centralRate s (a t) (b t) (d t) (f t))) := by
  intro t ht i
  dsimp only
  obtain ⟨ha,hb,hd,he,hf⟩ := h t ht
  have h0 : 0 ≤ ε/2048 := by positivity
  rw [chain_rates hs hA hD hF]
  fin_cases i
  · simpa [trim,diagonalState,field] using ha
  · simpa [trim,diagonalState,field] using hb
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hd
  · simpa [trim,diagonalState,field] using he
  · simpa [trim,diagonalState,field] using hf

theorem swapped_mixed (hs : s ≠ 0) (hT : T ≠ 0) (hF : F ≠ 0) (hε : 0 < ε)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |s^2*F*a t/T| ≤ ε/2048 ∧ |u t/T-1| ≤ ε/2048 ∧ |f t/F-1| ≤ ε/2048) :
    RateWindow .Md ε E (fun t => diagonalState (inverseAxes (s*T) (s^2*F) (s*F))
      (swappedRate s (a t) (u t) (f t))) := by
  intro t ht i
  dsimp only
  obtain ⟨ha,hu,hf⟩ := h t ht
  have h0 : 0 ≤ ε/2048 := by positivity
  rw [swapped_mixed_rates hs hT hF]
  fin_cases i
  · simpa [trim,diagonalState,field] using ha
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hu
  · simp [trim,diagonalState,field,h0]
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hf

theorem swapped_chain (hs : s ≠ 0) (hA : A ≠ 0) (hF : F ≠ 0) (hε : 0 < ε)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 4,
      |a t/A-1| ≤ ε/2048 ∧ |u t/(s^2*A*F)| ≤ ε/2048 ∧ |f t/F-1| ≤ ε/2048) :
    RateWindow .Cd ε E (fun t => diagonalState (inverseAxes (s^3*A*F) (s^2*F) (s*F))
      (swappedRate s (a t) (u t) (f t))) := by
  intro t ht i
  dsimp only
  obtain ⟨ha,hu,hf⟩ := h t ht
  have h0 : 0 ≤ ε/2048 := by positivity
  rw [swapped_chain_rates hs hA hF]
  fin_cases i
  · simpa [trim,diagonalState,field] using ha
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hu
  · simp [trim,diagonalState,field,h0]
  · simp [trim,diagonalState,field,h0]
  · simpa [trim,diagonalState,field] using hf

#print axioms central_mixed
#print axioms central_linear
#print axioms central_chain
#print axioms swapped_mixed
#print axioms swapped_chain
end PaperII.RAChart.Triangular
end

/-! I1611–1614 for each retained portion, including the relative path
before the gauge. The reference scales can be replaced by upper bounds
from the same slot, without discarding zero rates. -/
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.RAChart.Triangular (Flow)
open PaperII.DChart (Rel)
namespace PaperII.RYChart

theorem Portion.boxes {p : Gp} {f : ℝ → Gp} {s w B ε H U V W : ℝ}
    (hp : Portion p f s w B ε)
    (hB : 1 ≤ B) (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hε : ε ≤ 1) (hω : |w| ≤ H)
    (h₀ : H*|p 0| ≤ U) (h₁ : |p 1| ≤ B) (h₃ : H*|p 3| ≤ V) (h₅ : H*|p 5| ≤ W) :
    ∃ (g r : ℝ → Gp) (l : Gp), ‖l‖ ≤ B ∧
      Flow g (fun t => ![w*r t 0,w*r t 1,0,w*r t 3,w,w*r t 5]) ∧
      ∀ t ∈ Icc (0:ℝ) 4,
        (∀ i, Rel ε (r t i) (p i)) ∧
        Inside H U V W (512*B) (g t) ∧
        Inside H U V W (4*(512*B)^2) (originalUpperRelativeFrame (f 0) (f (s*t))) ∧
        ∃ u : Gp, ‖u‖ ≤ B ∧ f (s*t) = originalUpperAffineComp (originalUpperAffineComp l (g t)) u := by
  obtain ⟨g,r,τ,l,hz,hl,hl',hg⟩ := hp
  have hsys : System g (fun t => w*r t 0) (fun t => w*r t 1)
      (fun t => w*r t 3) (fun t => w*r t 5) w := by
    intro t ht
    obtain ⟨hd,h2,h4,_⟩ := hg t ht
    have he : ![w*r t 0,w*r t 1,0,w*r t 3,w,w*r t 5] = w • r t := by
      ext i
      fin_cases i <;> simp [h2,h4]
    rw [he]
    exact hd
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) (i : Fin 6) :
      |w*r t i| ≤ 2*(H*|p i|) := by
    have hr := ((hg t ht).2.2.2.1 i).bound hε
    rw [abs_mul,mul_left_comm (2:ℝ)]
    exact mul_le_mul hω hr (abs_nonneg _) (by positivity)
  have hbox := physical_box hz hsys hB hH hu hv hw hω (by
    intro t ht
    have h := hbound t ht
    refine ⟨(h 0).trans (by linarith only [h₀]),(h 1).trans ?_,
      (h 3).trans (by linarith only [h₃]),(h 5).trans (by linarith only [h₅])⟩
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ H by positivity)])
  refine ⟨g,r,l,hl,⟨hz,hsys⟩,?_⟩
  intro t ht
  obtain ⟨_,_,_,hr,hτ,hs,hf⟩ := hg t ht
  have hτ₀ : |τ 0| ≤ B := (hg 0 ⟨le_rfl,by norm_num⟩).2.2.2.2.1
  have hh : B ≤ 512*B := by linarith
  exact ⟨hr,hbox t ht,original_box (hB.trans hh) hH hu hv hw (hbox t ht)
    (hτ₀.trans hh) (hτ.trans hh) hl' hf,shearFrame (-τ t),hs,hf⟩

#print axioms Portion.boxes
end PaperII.RYChart
end

noncomputable section
open PaperII.RChart
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart

def Sampling (k : Model → ℕ) (a n : ℕ) : Prop :=
  ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
  ∀ (m : Model) (h₁ u₁ v₁ w₁ B E x y z Δ : ℝ),
    0 < h₁ → 0 < u₁ → 0 < v₁ → 0 < w₁ → 1 ≤ B → 0 < E →
    AxisBounds B (m.first h₁ u₁ w₁) x → AxisBounds B (m.middle h₁ u₁ w₁) y →
    AxisBounds B (m.third h₁ v₁ w₁) z → Δ*2^90*B^370 ≤ m.gain h₁ u₁ v₁ w₁ →
    ∀ {H U V W K : ℝ} {J : CoefficientSpace 5} {p : Gp} {f : ℝ → Gp}
      {s σ R δ q : ℝ} {i : Fin 6},
    let ε := (P^(k m))⁻¹
    YTrace K H J σ f → Portion p f s (σ*s) R δ →
    0 < s → s*4 ≤ H/2 → 8 ≤ R → R ≤ P^a →
    1 ≤ H → 1 ≤ U → 1 ≤ V → 1 ≤ W →
    H*|p 0| ≤ U → |p 1| ≤ R → H*|p 3| ≤ V → H*|p 5| ≤ W →
    0 ≤ δ → δ ≤ ε/2^24 →
    ((i = 4 ∧ q = σ*s*(1+f 0 3*p 5) ∧ |p 5| ≤ 1/4 ∧ |σ*s| * |p 3| * |p 5| ≤ ε/2^24) ∨
     (i = 3 ∧ q = σ*s*p 3 ∧ p 3 ≠ 0)) →
    (∀ r : ℝ → Gp, (∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j)) →
      RateWindow m ε E (fun t => diagonalState (inverseAxes x y z)
        (centralRate (σ*s) (r t 0) (r t 1) (r t 3) (r t 5)))) →
    ∃ h : Tuple (m.m-1), PaperI.OriginalNets.Window K J h ∧ Alternative 5 P Δ β h ∧ h 0 = 0 ∧
      ∀ j : Fin (m.m-1), Inside H U V W (R^10) (h j.succ) ∧
        |h j.succ i - q*((j.val:ℝ)+1)| ≤ 1/2

end PaperII.RYChart
end
